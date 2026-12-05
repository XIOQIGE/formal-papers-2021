module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. H. Bingham, Tasmin L. Symons, "Integral
   Representations of Ultraspherical Polynomials II", arXiv:2101.11809 (v1),
   https://arxiv.org/abs/2101.11809v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_2101_11809.DimensionWalks

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerGenerating
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.ProjIcc

/-!
# Closedness, Continuity, and Counterexample Witnesses for Schoenberg Classes

Formalizes the inclusion $\mathcal{P}_\infty \subseteq \mathcal{P}_\nu$, uniform-norm closedness
of $\mathcal{P}_\nu$ ($\nu > 0$), left and right continuity of $\nu \mapsto \mathcal{P}_\nu$ in
$C([-1, 1], \mathbb{R})$, and explicit Lean counterexample witnesses for the source discrepancies
in §1 and §4 of N. H. Bingham and Tasmin L. Symons, "Integral Representations of Ultraspherical
Polynomials II" (`arXiv:2101.11809v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.11809».schoenbergClassInfty_subset`: inclusion $\mathcal{P}_\infty \subseteq
  \mathcal{P}_\nu$ for $0 \le \nu$.
* `Papers.«arxiv-2101.11809».isClosed_schoenbergClass`: uniform-norm closedness of
  $\mathcal{P}_\nu$ for $\\nu > 0$.
* `Papers.«arxiv-2101.11809».iInter_schoenbergClass_eq`,
  `Papers.«arxiv-2101.11809».closure_iUnion_schoenbergClass_eq`,
  `Papers.«arxiv-2101.11809».closure_iUnion_schoenbergClass_union_infty_eq`: left and right
  continuity of $\mathcal{P}_\nu$.
* `Papers.«arxiv-2101.11809».binghamMeasure_endpoint_not_absolutelyContinuous`,
  `Papers.«arxiv-2101.11809».dimWalks_printed_lhs_counterexample`,
  `Papers.«arxiv-2101.11809».schoenbergClass_iUnion_not_eq_without_closure`: explicit
  counterexamples for source discrepancies in §1 and §4.

## Source correspondence

* `intrep_new.tex` (`arXiv:2101.11809v1`, §1, §4).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology

namespace Papers.arxiv_2101_11809


private lemma exists_convex_pow_ultrasphericalW {ν : ℝ} (hν : 0 ≤ ν) (n : ℕ) :
    ∃ c : ℕ → ℝ, (∀ k, 0 ≤ c k) ∧ (∀ k > n, c k = 0) ∧
      (∑ k ∈ range (n + 1), c k = 1) ∧
      ∀ x : ℝ, x ^ n = ∑ k ∈ range (n + 1), c k * (ultrasphericalW ν k).eval x := by
  rcases hν.eq_or_lt with rfl | hν_pos
  · let a : ℕ → ℝ := fun k ↦ (n.choose k : ℝ) / (2 : ℝ) ^ n
    have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ div_nonneg (Nat.cast_nonneg _) (by positivity)
    let c : ℕ → ℝ := fun m ↦
      ∑ k ∈ range (n + 1), if (n : ℤ) - 2 * (k : ℤ) = (m : ℤ) ∨
        (n : ℤ) - 2 * (k : ℤ) = -(m : ℤ) then a k else 0
    have hc_nn : ∀ m, 0 ≤ c m := fun m ↦
      Finset.sum_nonneg fun k _ ↦ by split_ifs; exacts [ha_nn k, le_rfl]
    have hc_zero : ∀ m > n, c m = 0 := fun m hm ↦ Finset.sum_eq_zero fun k hk ↦ by
      have hkn := Finset.mem_range.mp hk
      rw [ite_eq_right_iff.mpr fun h ↦ by omega]
    have hc_cos : ∀ θ : ℝ, (Real.cos θ) ^ n =
        ∑ m ∈ range (n + 1), c m * (ultrasphericalW 0 m).eval (Real.cos θ) := by
      intro θ
      have hpow_c : ((Real.cos θ : ℂ)) ^ n =
          ((1 / 2 : ℂ) * (Complex.exp (θ * Complex.I) + Complex.exp (-θ * Complex.I))) ^ n := by
        congr 1; rw [Complex.ofReal_cos, Complex.cos]; ring
      rw [mul_pow, add_pow] at hpow_c
      have hre := congrArg Complex.re hpow_c
      simp only [← Complex.ofReal_pow, Complex.ofReal_re] at hre
      have hre_rhs : (((1 / 2 : ℂ) ^ n * ∑ k ∈ range (n + 1),
            Complex.exp (θ * Complex.I) ^ k * Complex.exp (-θ * Complex.I) ^ (n - k) *
              (n.choose k : ℂ))).re =
          ∑ k ∈ range (n + 1), a k * Real.cos (((n : ℤ) - 2 * (k : ℤ)) * θ) := by
        rw [Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have h12 : (1 / 2 : ℂ) ^ n = (((2 : ℝ) ^ n)⁻¹ : ℝ) := by
          push_cast; rw [one_div, inv_pow]
        let psi : ℝ := (((2 : ℤ) * (k : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ
        have hexp : Complex.exp (θ * Complex.I) ^ k * Complex.exp (-θ * Complex.I) ^ (n - k) =
            Complex.exp ((psi : ℂ) * Complex.I) := by
          rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
          congr 1
          have hcast : ((n - k : ℕ) : ℂ) = (n : ℂ) - (k : ℂ) := Nat.cast_sub hk_le
          dsimp only [psi]
          push_cast [hcast]; ring
        rw [h12, hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          ← Complex.ofReal_natCast]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
          Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero,
          mul_one]
        have hcos_sym : Real.cos psi = Real.cos (((n : ℤ) - 2 * (k : ℤ)) * θ) := by
          dsimp only [psi]
          rw [← Real.cos_neg]; congr 1; push_cast; ring
        rw [hcos_sym]
        dsimp only [a]; ring
      rw [hre_rhs] at hre
      rw [hre]
      simp_rw [c, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn := Finset.mem_range.mp hk
      set m₀ := Int.natAbs ((n : ℤ) - 2 * (k : ℤ))
      have hm₀_le : m₀ ≤ n := by omega
      have hcos_eq : Real.cos (((n : ℤ) - 2 * (k : ℤ)) * θ) =
          (ultrasphericalW 0 m₀).eval (Real.cos θ) := by
        rw [eval_cos_ultrasphericalW_zero]
        rcases le_or_gt (0 : ℤ) ((n : ℤ) - 2 * (k : ℤ)) with hnonneg | hneg
        · rw [show (((n : ℤ) : ℝ) - 2 * ((k : ℤ) : ℝ)) = (m₀ : ℝ) by
            exact_mod_cast (by omega : (n : ℤ) - 2 * k = m₀)]
        · rw [show (((n : ℤ) : ℝ) - 2 * ((k : ℤ) : ℝ)) = -(m₀ : ℝ) by
            exact_mod_cast (by omega : (n : ℤ) - 2 * k = -m₀), neg_mul, Real.cos_neg]
      rw [hcos_eq, Finset.sum_eq_single m₀]
      · have hcond : (n : ℤ) - 2 * (k : ℤ) = (m₀ : ℤ) ∨
            (n : ℤ) - 2 * (k : ℤ) = -(m₀ : ℤ) := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      · intro m _ hm; rw [ite_eq_right_iff.mpr fun h ↦ by omega, zero_mul]
      · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
    have hc_poly : (Polynomial.X : ℝ[X]) ^ n =
        ∑ m ∈ range (n + 1), C (c m) * ultrasphericalW 0 m := by
      set D : ℝ[X] := Polynomial.X ^ n - ∑ m ∈ range (n + 1), C (c m) * ultrasphericalW 0 m
      by_contra hne
      have hfin : (Icc (-1 : ℝ) 1).Finite := by
        refine (D.roots.toFinset.finite_toSet).subset fun x hx ↦ ?_
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr hne)]
        change D.eval x = 0
        dsimp only [D]
        rw [eval_sub, eval_pow, eval_X, eval_finsetSum, ← Real.cos_arccos hx.1 hx.2,
          hc_cos (Real.arccos x)]
        simp only [eval_mul, eval_C, sub_self]
      exact (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)) hfin
    refine ⟨c, hc_nn, hc_zero, ?_, fun x ↦ ?_⟩
    · have h1 := congrArg (Polynomial.eval (1 : ℝ)) hc_poly
      rw [eval_pow, eval_X, one_pow, eval_finsetSum] at h1
      simpa only [eval_mul, eval_C, eval_one_ultrasphericalW (by norm_num : (-1 / 2 : ℝ) < 0),
        mul_one] using h1.symm
    · have hx := congrArg (Polynomial.eval x) hc_poly
      simpa only [eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C] using hx
  · let a : ℕ → ℝ := fun j ↦
      if j ≤ n / 2 then
        (n ! : ℝ) / (2 : ℝ) ^ n *
          ((((n - 2 * j : ℕ) : ℝ) + ν) * Real.Gamma ν /
            ((j ! : ℝ) * Real.Gamma (ν + (n : ℝ) - (j : ℝ) + 1))) *
          (Polynomial.gegenbauerPoly ℝ ν (n - 2 * j)).eval 1
      else 0
    have ha_nn : ∀ j, 0 ≤ a j := fun j ↦ by
      dsimp only [a]
      split_ifs with hjn
      · have hj_le_n : j ≤ n := hjn.trans (Nat.div_le_self n 2)
        have hjn_nn : (0 : ℝ) ≤ (n : ℝ) - (j : ℝ) := by
          have : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hj_le_n
          linarith
        have hG1 := Real.Gamma_pos_of_pos hν_pos
        have hG2 := Real.Gamma_pos_of_pos (by linarith : 0 < ν + (n : ℝ) - (j : ℝ) + 1)
        have hGe := (Polynomial.eval_one_gegenbauerPoly_pos hν_pos (n - 2 * j)).le
        positivity
      · rfl
    let c : ℕ → ℝ := fun k ↦
      if h : k ≤ n ∧ Even (n - k) then a ((n - k) / 2) else 0
    have hc_nn : ∀ k, 0 ≤ c k := fun k ↦ by dsimp only [c]; split_ifs; exacts [ha_nn _, le_rfl]
    have hc_zero : ∀ k > n, c k = 0 := fun k hk ↦ by
      dsimp only [c]; rw [dite_eq_right_iff.mpr (fun h ↦ absurd h.1 (not_le.mpr hk))]
    have hc_eval : ∀ x : ℝ, x ^ n = ∑ k ∈ range (n + 1), c k * (ultrasphericalW ν k).eval x := by
      intro x
      rw [Polynomial.pow_eq_sum_gegenbauerPoly hν_pos n x, Finset.mul_sum]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not (range (n + 1)) (fun k ↦ Even (n - k))]
      have hodd0 : ∑ k ∈ (range (n + 1)).filter (fun k ↦ ¬Even (n - k)),
          c k * (ultrasphericalW ν k).eval x = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hnot := (Finset.mem_filter.mp hk).2
        dsimp only [c]
        rw [dite_eq_right_iff.mpr (fun h ↦ absurd h.2 hnot), zero_mul]
      rw [hodd0, add_zero]
      refine Finset.sum_nbij' (fun k ↦ (n - k) / 2) (fun j ↦ n - 2 * j) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        have hk1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        exact Finset.mem_range.mpr (by omega)
      · intro j hj
        have hj1 := Finset.mem_range.mp hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨j, by omega⟩⟩
      · intro k hk
        rcases (Finset.mem_filter.mp hk).2 with ⟨j, hj⟩
        have hk1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        omega
      · intro j hj
        have hj1 := Finset.mem_range.mp hj
        omega
      · intro k hk
        have hk1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        have hke := (Finset.mem_filter.mp hk).2
        have hj_le : (n - k) / 2 ≤ n / 2 := by omega
        have hsub_eq : n - 2 * ((n - k) / 2) = k := by
          rcases hke with ⟨j, hj⟩; omega
        dsimp only [c, a]
        rw [dite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, hke⟩ h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hj_le h), hsub_eq,
          eval_ultrasphericalW_eq_div_gegenbauerPoly hν_pos k x]
        have hge1 : (Polynomial.gegenbauerPoly ℝ ν k).eval 1 ≠ 0 :=
          (Polynomial.eval_one_gegenbauerPoly_pos hν_pos k).ne'
        field_simp [hge1]
    refine ⟨c, hc_nn, hc_zero, ?_, hc_eval⟩
    have h1 := (hc_eval 1).symm
    rw [one_pow] at h1
    simpa only [eval_one_ultrasphericalW (by linarith : (-1 / 2 : ℝ) < ν), mul_one] using h1

/-- Inclusion $\mathcal{P}_\infty \subseteq \mathcal{P}_\nu$ for every $0 \le \nu$. -/
theorem schoenbergClassInfty_subset {ν : ℝ} (hν : 0 ≤ ν) :
    schoenbergClassInfty ⊆ schoenbergClass ν := by
  intro f hf
  rw [schoenbergClassInfty_def] at hf
  rcases hf with ⟨a, ha_nn, ha_sum, hfa⟩
  rw [schoenbergClass_def]
  have hc : ∀ n : ℕ, ∃ c : ℕ → ℝ, (∀ k, 0 ≤ c k) ∧ (∀ k > n, c k = 0) ∧
      (∑ k ∈ range (n + 1), c k = 1) ∧
      ∀ x : ℝ, x ^ n = ∑ k ∈ range (n + 1), c k * (ultrasphericalW ν k).eval x :=
    fun n ↦ exists_convex_pow_ultrasphericalW hν n
  choose c hc_nn hc_zero hc_sum hc_eval using hc
  let b : ℕ → ℝ := fun k ↦ ∑' n : ℕ, a n * c n k
  have hrow_sum : ∀ n, HasSum (fun k ↦ a n * c n k) (a n) := fun n ↦ by
    have hfin : ∑ k ∈ range (n + 1), a n * c n k = a n := by
      rw [← Finset.mul_sum, hc_sum n, mul_one]
    have hs : HasSum (fun k ↦ a n * c n k) (∑ k ∈ range (n + 1), a n * c n k) :=
      hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) fun k hk ↦ by
        rw [hc_zero n k (not_lt.mp (Finset.mem_range.not.mp hk)), mul_zero]
    rwa [hfin] at hs
  have hprod_summable : Summable (fun p : ℕ × ℕ ↦ a p.1 * c p.1 p.2) := by
    rw [summable_prod_of_nonneg (fun p ↦ mul_nonneg (ha_nn p.1) (hc_nn p.1 p.2))]
    refine ⟨fun n ↦ (hrow_sum n).summable, ?_⟩
    exact ha_sum.summable.congr fun n ↦ (hrow_sum n).tsum_eq.symm
  have hb_nn : ∀ k, 0 ≤ b k := fun k ↦ tsum_nonneg fun n ↦ mul_nonneg (ha_nn n) (hc_nn n k)
  have hprod_hasSum : HasSum (fun p : ℕ × ℕ ↦ a p.1 * c p.1 p.2) 1 := by
    have hs := HasSum.sigma_of_hasSum (f := fun p : Σ _ : ℕ, ℕ ↦ a p.1 * c p.1 p.2)
      ha_sum (fun n ↦ hrow_sum n)
      ((Equiv.sigmaEquivProd ℕ ℕ).summable_iff.mpr hprod_summable)
    exact (Equiv.sigmaEquivProd ℕ ℕ).symm.hasSum_iff.mpr hs
  have hb_sum : HasSum b 1 := by
    have hswap : HasSum (fun p : ℕ × ℕ ↦ a p.2 * c p.2 p.1) 1 :=
      (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hprod_hasSum
    exact hswap.prod_fiberwise fun k ↦ by
      have hinj : Function.Injective (fun n : ℕ ↦ (n, k)) := fun _ _ h ↦ (Prod.ext_iff.mp h).1
      exact (hprod_summable.comp_injective hinj).hasSum
  refine ⟨b, hb_nn, hb_sum, fun x ↦ ?_⟩
  have hterm_abs : Summable
      (fun p : ℕ × ℕ ↦ ‖a p.1 * c p.1 p.2 * (ultrasphericalW ν p.2).eval (x : ℝ)‖) := by
    refine hprod_summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (ha_nn p.1), abs_of_nonneg (hc_nn p.1 p.2)]
    exact mul_le_of_le_one_right (mul_nonneg (ha_nn p.1) (hc_nn p.1 p.2))
      (abs_eval_ultrasphericalW_le_one hν p.2 x.2)
  have hterm_summable : Summable
      (fun p : ℕ × ℕ ↦ a p.1 * c p.1 p.2 * (ultrasphericalW ν p.2).eval (x : ℝ)) :=
    hterm_abs.of_norm
  have hrow_x : ∀ n, HasSum (fun k ↦ a n * c n k * (ultrasphericalW ν k).eval (x : ℝ))
      (a n * (x : ℝ) ^ n) := fun n ↦ by
    have hfin : ∑ k ∈ range (n + 1), a n * c n k * (ultrasphericalW ν k).eval (x : ℝ) =
        a n * (x : ℝ) ^ n := by
      rw [hc_eval n (x : ℝ), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hs : HasSum (fun k ↦ a n * c n k * (ultrasphericalW ν k).eval (x : ℝ))
        (∑ k ∈ range (n + 1), a n * c n k * (ultrasphericalW ν k).eval (x : ℝ)) :=
      hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) fun k hk ↦ by
        rw [hc_zero n k (not_lt.mp (Finset.mem_range.not.mp hk)), mul_zero, zero_mul]
    rwa [hfin] at hs
  have hprod_x : HasSum
      (fun p : ℕ × ℕ ↦ a p.1 * c p.1 p.2 * (ultrasphericalW ν p.2).eval (x : ℝ)) (f x) := by
    have hs := HasSum.sigma_of_hasSum
      (f := fun p : Σ _ : ℕ, ℕ ↦ a p.1 * c p.1 p.2 * (ultrasphericalW ν p.2).eval (x : ℝ))
      (hfa x) hrow_x ((Equiv.sigmaEquivProd ℕ ℕ).summable_iff.mpr hterm_summable)
    exact (Equiv.sigmaEquivProd ℕ ℕ).symm.hasSum_iff.mpr hs
  have hswap_x : HasSum
      (fun p : ℕ × ℕ ↦ a p.2 * c p.2 p.1 * (ultrasphericalW ν p.1).eval (x : ℝ)) (f x) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hprod_x
  refine hswap_x.prod_fiberwise fun k ↦ ?_
  have hinj : Function.Injective (fun n : ℕ ↦ (n, k)) := fun _ _ h ↦ (Prod.ext_iff.mp h).1
  exact ((hprod_summable.comp_injective hinj).hasSum.mul_right
    ((ultrasphericalW ν k).eval (x : ℝ))).congr_fun fun n ↦ rfl

private lemma schoenbergClass_coeff_eq {ν : ℝ} (hν : 0 < ν) {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n)
    (ha_sum : HasSum a 1) {f : C(Set.Icc (-1 : ℝ) 1, ℝ)}
    (hf : ∀ x : Set.Icc (-1 : ℝ) 1,
      HasSum (fun n ↦ a n * (ultrasphericalW ν n).eval (x : ℝ)) (f x)) (k : ℕ) :
    a k = ultrasphericalWeight ν k *
      ∫ y, Set.IccExtend (by norm_num : (-1 : ℝ) ≤ 1) f y * (ultrasphericalW ν k).eval y
        ∂ultrasphericalMeasure ν := by
  have hprob : IsProbabilityMeasure (ultrasphericalMeasure ν) :=
    isProbabilityMeasure_ultrasphericalMeasure (by linarith)
  have hae : ∀ᵐ y ∂ultrasphericalMeasure ν, y ∈ Icc (-1 : ℝ) 1 := by
    rw [ae_iff]; exact ultrasphericalMeasure_compl_Icc ν
  let F : ℕ → ℝ → ℝ := fun n y ↦ a n * (ultrasphericalW ν n).eval y * (ultrasphericalW ν k).eval y
  let bnd : ℕ → ℝ → ℝ := fun n _ ↦ a n
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (ultrasphericalMeasure ν) := fun n ↦
    ((continuous_const.mul (ultrasphericalW ν n).continuous).mul
      (ultrasphericalW ν k).continuous).aestronglyMeasurable
  have hF_le : ∀ n : ℕ, ∀ᵐ y ∂ultrasphericalMeasure ν, ‖F n y‖ ≤ bnd n y := fun n ↦ by
    filter_upwards [hae] with y hy
    dsimp only [F, bnd]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (ha_nn n)]
    calc a n * |(ultrasphericalW ν n).eval y| * |(ultrasphericalW ν k).eval y|
        ≤ a n * 1 * 1 := by
          have h1 := abs_eval_ultrasphericalW_le_one hν.le n hy
          have h2 := abs_eval_ultrasphericalW_le_one hν.le k hy
          have := ha_nn n
          gcongr
      _ = a n := by ring
  have hF_lim : ∀ᵐ y ∂ultrasphericalMeasure ν,
      HasSum (fun n ↦ F n y)
        (Set.IccExtend (by norm_num : (-1 : ℝ) ≤ 1) f y * (ultrasphericalW ν k).eval y) := by
    filter_upwards [hae] with y hy
    rw [Set.IccExtend_of_mem (by norm_num) f hy]
    exact (hf ⟨y, hy⟩).mul_right ((ultrasphericalW ν k).eval y)
  have hdom := hasSum_integral_of_dominated_convergence bnd hF_meas hF_le
    (Eventually.of_forall fun _ ↦ ha_sum.summable)
    (integrable_const (∑' n, a n)) hF_lim
  have hsingle : HasSum (fun n ↦ ∫ y, F n y ∂ultrasphericalMeasure ν)
      (a k * (ultrasphericalWeight ν k)⁻¹) := by
    refine (hasSum_single k (f := fun n ↦ ∫ y, F n y ∂ultrasphericalMeasure ν)
      fun n hn ↦ ?_).trans_eq ?_
    · dsimp only [F]
      have hcongr : (fun y ↦ a n * (ultrasphericalW ν n).eval y * (ultrasphericalW ν k).eval y) =
          fun y ↦ a n * ((ultrasphericalW ν n).eval y * (ultrasphericalW ν k).eval y) := by
        ext y; ring
      rw [hcongr, integral_const_mul, integral_ultrasphericalW_mul hν n k,
        ite_eq_right_iff.mpr fun h ↦ absurd h hn, mul_zero]
    · dsimp only [F]
      have hcongr : (fun y ↦ a k * (ultrasphericalW ν k).eval y * (ultrasphericalW ν k).eval y) =
          fun y ↦ a k * ((ultrasphericalW ν k).eval y * (ultrasphericalW ν k).eval y) := by
        ext y; ring
      rw [hcongr, integral_const_mul, integral_ultrasphericalW_mul hν k k]
      simp only [↓reduceIte]
  have heq_int : ∫ y, Set.IccExtend (by norm_num : (-1 : ℝ) ≤ 1) f y *
        (ultrasphericalW ν k).eval y ∂ultrasphericalMeasure ν =
      a k * (ultrasphericalWeight ν k)⁻¹ := hdom.unique hsingle
  rw [heq_int, mul_left_comm, mul_inv_cancel₀ (ultrasphericalWeight_pos hν k).ne', mul_one]

private lemma integral_poissonKernel_abel_mul_ultrasphericalW {ν r : ℝ} (hν : 0 < ν)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) (n : ℕ) :
    ∫ y, (∫ v, (1 - r ^ 2) / (1 - 2 * r * (x * y + v * Real.sqrt (1 - x ^ 2) *
          Real.sqrt (1 - y ^ 2)) + r ^ 2) ^ (ν + 1) ∂ultrasphericalMeasure (ν - 1 / 2)) *
        (ultrasphericalW ν n).eval y ∂ultrasphericalMeasure ν =
      r ^ n * (ultrasphericalW ν n).eval x := by
  have hprob_v : IsProbabilityMeasure (ultrasphericalMeasure (ν - 1 / 2)) :=
    isProbabilityMeasure_ultrasphericalMeasure (by linarith)
  have hprob_y : IsProbabilityMeasure (ultrasphericalMeasure ν) :=
    isProbabilityMeasure_ultrasphericalMeasure (by linarith)
  have hae_v : ∀ᵐ v ∂ultrasphericalMeasure (ν - 1 / 2), v ∈ Icc (-1 : ℝ) 1 := by
    rw [ae_iff]; exact ultrasphericalMeasure_compl_Icc (ν - 1 / 2)
  have hae_y : ∀ᵐ y ∂ultrasphericalMeasure ν, y ∈ Icc (-1 : ℝ) 1 := by
    rw [ae_iff]; exact ultrasphericalMeasure_compl_Icc ν
  let P_r : ℝ → ℝ → ℝ := fun y v ↦
    (1 - r ^ 2) / (1 - 2 * r * (x * y + v * Real.sqrt (1 - x ^ 2) *
      Real.sqrt (1 - y ^ 2)) + r ^ 2) ^ (ν + 1)
  have hinner : ∀ y ∈ Icc (-1 : ℝ) 1,
      HasSum (fun k ↦ ultrasphericalWeight ν k * r ^ k * (ultrasphericalW ν k).eval x *
          (ultrasphericalW ν k).eval y)
        (∫ v, P_r y v ∂ultrasphericalMeasure (ν - 1 / 2)) := by
    intro y hy
    let G : ℕ → ℝ → ℝ := fun k v ↦
      ultrasphericalWeight ν k * r ^ k *
        (ultrasphericalW ν k).eval (x * y + v * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2))
    let bnd_v : ℕ → ℝ → ℝ := fun k _ ↦ ultrasphericalWeight ν k * r ^ k
    have hbnd_sum : Summable (fun k : ℕ ↦ ultrasphericalWeight ν k * r ^ k) :=
      summable_ultrasphericalWeight_mul_pow hν hr.1.le hr.2
    have hG_meas : ∀ k : ℕ,
        AEStronglyMeasurable (G k) (ultrasphericalMeasure (ν - 1 / 2)) := fun k ↦
      (continuous_const.mul ((ultrasphericalW ν k).continuous.comp
        (continuous_const.add ((continuous_id.mul continuous_const).mul
          continuous_const)))).aestronglyMeasurable
    have hw_mem : ∀ v ∈ Icc (-1 : ℝ) 1,
        x * y + v * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) ∈ Icc (-1 : ℝ) 1 := by
      intro v hv
      have hcs : (x * y + v * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) ^ 2 ≤ 1 := by
        have hx2 : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith [hx.1, hx.2])
        have hy2 : Real.sqrt (1 - y ^ 2) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by nlinarith [hy.1, hy.2])
        have hv2 : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
        have h2 : (x * y + v * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) ^ 2 +
            (x * (v * Real.sqrt (1 - y ^ 2)) - y * Real.sqrt (1 - x ^ 2)) ^ 2 =
            (x ^ 2 + Real.sqrt (1 - x ^ 2) ^ 2) * (y ^ 2 + v ^ 2 * Real.sqrt (1 - y ^ 2) ^ 2) := by
          ring
        rw [hx2, hy2] at h2
        have hy1 : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
        nlinarith [sq_nonneg (x * (v * Real.sqrt (1 - y ^ 2)) - y * Real.sqrt (1 - x ^ 2))]
      rw [Set.mem_Icc, ← abs_le]
      nlinarith [sq_abs (x * y + v * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)),
        abs_nonneg (x * y + v * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2))]
    have hG_le : ∀ k : ℕ, ∀ᵐ v ∂ultrasphericalMeasure (ν - 1 / 2), ‖G k v‖ ≤ bnd_v k v := by
      intro k
      filter_upwards [hae_v] with v hv
      dsimp only [G, bnd_v]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (ultrasphericalWeight_pos hν k).le,
        abs_of_nonneg (pow_nonneg hr.1.le k)]
      exact mul_le_of_le_one_right
        (mul_nonneg (ultrasphericalWeight_pos hν k).le (pow_nonneg hr.1.le k))
        (abs_eval_ultrasphericalW_le_one hν.le k (hw_mem v hv))
    have hG_lim : ∀ᵐ v ∂ultrasphericalMeasure (ν - 1 / 2),
        HasSum (fun k ↦ G k v) (P_r y v) := by
      filter_upwards [hae_v] with v hv
      exact hasSum_ultraspherical_poissonKernel hν (hw_mem v hv) ⟨by linarith [hr.1], hr.2⟩
    have hdom := hasSum_integral_of_dominated_convergence bnd_v hG_meas hG_le
      (Eventually.of_forall fun _ ↦ hbnd_sum)
      (integrable_const (∑' k, ultrasphericalWeight ν k * r ^ k)) hG_lim
    refine hdom.congr_fun fun k ↦ ?_
    dsimp only [G]
    rw [integral_const_mul, ← ultrasphericalW_mul_eq_integral hν k hx hy]
    ring
  let H : ℕ → ℝ → ℝ := fun k y ↦
    (ultrasphericalWeight ν k * r ^ k * (ultrasphericalW ν k).eval x *
      (ultrasphericalW ν k).eval y) * (ultrasphericalW ν n).eval y
  let bnd : ℕ → ℝ → ℝ := fun k _ ↦ ultrasphericalWeight ν k * r ^ k
  have hbnd_sum : Summable (fun k : ℕ ↦ ultrasphericalWeight ν k * r ^ k) :=
    summable_ultrasphericalWeight_mul_pow hν hr.1.le hr.2
  have hH_meas : ∀ k : ℕ, AEStronglyMeasurable (H k) (ultrasphericalMeasure ν) := fun k ↦
    ((continuous_const.mul (ultrasphericalW ν k).continuous).mul
      (ultrasphericalW ν n).continuous).aestronglyMeasurable
  have hH_le : ∀ k : ℕ, ∀ᵐ y ∂ultrasphericalMeasure ν, ‖H k y‖ ≤ bnd k y := by
    intro k
    filter_upwards [hae_y] with y hy
    dsimp only [H, bnd]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (ultrasphericalWeight_pos hν k).le, abs_of_nonneg (pow_nonneg hr.1.le k)]
    have hWx := abs_eval_ultrasphericalW_le_one hν.le k hx
    have hWy := abs_eval_ultrasphericalW_le_one hν.le k hy
    have hWn := abs_eval_ultrasphericalW_le_one hν.le n hy
    have hnn := mul_nonneg (ultrasphericalWeight_pos hν k).le (pow_nonneg hr.1.le k)
    calc ultrasphericalWeight ν k * r ^ k * |(ultrasphericalW ν k).eval x| *
          |(ultrasphericalW ν k).eval y| * |(ultrasphericalW ν n).eval y|
        ≤ ultrasphericalWeight ν k * r ^ k * 1 * 1 * 1 := by gcongr
      _ = ultrasphericalWeight ν k * r ^ k := by ring
  have hH_lim : ∀ᵐ y ∂ultrasphericalMeasure ν,
      HasSum (fun k ↦ H k y)
        ((∫ v, P_r y v ∂ultrasphericalMeasure (ν - 1 / 2)) * (ultrasphericalW ν n).eval y) := by
    filter_upwards [hae_y] with y hy
    exact (hinner y hy).mul_right ((ultrasphericalW ν n).eval y)
  have hdom := hasSum_integral_of_dominated_convergence bnd hH_meas hH_le
    (Eventually.of_forall fun _ ↦ hbnd_sum)
    (integrable_const (∑' k, ultrasphericalWeight ν k * r ^ k)) hH_lim
  have hsum_single : HasSum (fun k ↦ ∫ y, H k y ∂ultrasphericalMeasure ν)
      (r ^ n * (ultrasphericalW ν n).eval x) := by
    refine (hasSum_single n (f := fun k ↦ ∫ y, H k y ∂ultrasphericalMeasure ν)
      fun k hk ↦ ?_).trans_eq ?_
    · dsimp only [H]
      have hcongr : (fun y ↦ ultrasphericalWeight ν k * r ^ k * (ultrasphericalW ν k).eval x *
            (ultrasphericalW ν k).eval y * (ultrasphericalW ν n).eval y) =
          fun y ↦ (ultrasphericalWeight ν k * r ^ k * (ultrasphericalW ν k).eval x) *
            ((ultrasphericalW ν k).eval y * (ultrasphericalW ν n).eval y) := by ext y; ring
      rw [hcongr, integral_const_mul, integral_ultrasphericalW_mul hν k n,
        ite_eq_right_iff.mpr fun h ↦ absurd h hk, mul_zero]
    · dsimp only [H]
      have hcongr : (fun y ↦ ultrasphericalWeight ν n * r ^ n * (ultrasphericalW ν n).eval x *
            (ultrasphericalW ν n).eval y * (ultrasphericalW ν n).eval y) =
          fun y ↦ (ultrasphericalWeight ν n * r ^ n * (ultrasphericalW ν n).eval x) *
            ((ultrasphericalW ν n).eval y * (ultrasphericalW ν n).eval y) := by ext y; ring
      rw [hcongr, integral_const_mul, integral_ultrasphericalW_mul hν n n]
      simp only [↓reduceIte]
      have hw : ultrasphericalWeight ν n ≠ 0 := (ultrasphericalWeight_pos hν n).ne'
      congr 1
      calc ultrasphericalWeight ν n * r ^ n * (ultrasphericalW ν n).eval x *
            (ultrasphericalWeight ν n)⁻¹
          = (ultrasphericalWeight ν n * (ultrasphericalWeight ν n)⁻¹) *
              (r ^ n * (ultrasphericalW ν n).eval x) := by ring
        _ = r ^ n * (ultrasphericalW ν n).eval x := by rw [mul_inv_cancel₀ hw, one_mul]
  exact hdom.unique hsum_single

/-- **Closedness of Schoenberg classes**: for every $0 < \nu$, `schoenbergClass ν` is a closed
subset of $C([-1, 1], \mathbb{R})$ in the uniform norm. -/
theorem isClosed_schoenbergClass {ν : ℝ} (hν : 0 < ν) :
    IsClosed (schoenbergClass ν) := by
  have hprob_v : IsProbabilityMeasure (ultrasphericalMeasure (ν - 1 / 2)) :=
    isProbabilityMeasure_ultrasphericalMeasure (by linarith)
  have hprob_y : IsProbabilityMeasure (ultrasphericalMeasure ν) :=
    isProbabilityMeasure_ultrasphericalMeasure (by linarith)
  rw [← isSeqClosed_iff_isClosed]
  intro f_seq f hf_mem hf_tend
  simp only [schoenbergClass_def] at hf_mem
  choose a ha_nn ha_sum hf_sum using hf_mem
  have h_unif_bound : ∃ C : ℝ, ∀ k : ℕ, ‖f_seq k‖ ≤ C := by
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto f_seq hf_tend).exists_norm_le
    exact ⟨C, fun k ↦ hC (f_seq k) (Set.mem_range_self k)⟩
  have hpt_eval : ∀ z : Icc (-1 : ℝ) 1, Tendsto (fun k ↦ f_seq k z) atTop (𝓝 (f z)) := by
    intro z
    rw [Metric.tendsto_atTop] at hf_tend ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hf_tend ε hε
    exact ⟨N, fun k hk ↦ (ContinuousMap.dist_apply_le_dist z).trans_lt (hN k hk)⟩
  let b : ℕ → ℝ := fun n ↦
    ultrasphericalWeight ν n *
      ∫ y, Set.IccExtend (by norm_num : (-1 : ℝ) ≤ 1) f y * (ultrasphericalW ν n).eval y
        ∂ultrasphericalMeasure ν
  have hb_lim : ∀ n : ℕ, Tendsto (fun k ↦ a k n) atTop (𝓝 (b n)) := by
    intro n
    have ha_eq : ∀ k, a k n = ultrasphericalWeight ν n *
        ∫ y, Set.IccExtend (by norm_num : (-1 : ℝ) ≤ 1) (f_seq k) y *
          (ultrasphericalW ν n).eval y ∂ultrasphericalMeasure ν :=
      fun k ↦ schoenbergClass_coeff_eq hν (ha_nn k) (ha_sum k) (hf_sum k) n
    simp_rw [ha_eq]
    refine tendsto_const_nhds.mul ?_
    have hae : ∀ᵐ y ∂ultrasphericalMeasure ν, y ∈ Icc (-1 : ℝ) 1 := by
      rw [ae_iff]; exact ultrasphericalMeasure_compl_Icc ν
    have hpt : ∀ᵐ y ∂ultrasphericalMeasure ν,
        Tendsto (fun k ↦ Set.IccExtend (by norm_num : (-1 : ℝ) ≤ 1) (f_seq k) y *
            (ultrasphericalW ν n).eval y) atTop
          (𝓝 (Set.IccExtend (by norm_num : (-1 : ℝ) ≤ 1) f y *
            (ultrasphericalW ν n).eval y)) := by
      filter_upwards [hae] with y hy
      rw [Set.IccExtend_of_mem (by norm_num) f hy]
      simpa only [Set.IccExtend_of_mem (by norm_num) _ hy] using
        (hpt_eval ⟨y, hy⟩).mul tendsto_const_nhds
    obtain ⟨C, hC⟩ := h_unif_bound
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun k ↦ (((f_seq k).continuous.comp
        (continuous_projIcc (h := (by norm_num : (-1 : ℝ) ≤ 1)))).mul
        (ultrasphericalW ν n).continuous).aestronglyMeasurable)
      (integrable_const C) (fun k ↦ by
        filter_upwards [hae] with y hy
        rw [Real.norm_eq_abs, abs_mul, Set.IccExtend_of_mem (by norm_num) (f_seq k) hy]
        have h1 : |f_seq k ⟨y, hy⟩| ≤ C :=
          (ContinuousMap.norm_coe_le_norm (f_seq k) ⟨y, hy⟩).trans (hC k)
        have h2 := abs_eval_ultrasphericalW_le_one hν.le n hy
        exact mul_le_of_le_one_right (abs_nonneg _) h2 |>.trans h1)
      hpt
  have hb_nn : ∀ n, 0 ≤ b n := fun n ↦
    ge_of_tendsto (hb_lim n) (Eventually.of_forall fun k ↦ ha_nn k n)
  have hsum_le_one : ∀ N : ℕ, ∑ n ∈ range N, b n ≤ 1 := fun N ↦ by
    have hfin : Tendsto (fun k ↦ ∑ n ∈ range N, a k n) atTop (𝓝 (∑ n ∈ range N, b n)) :=
      tendsto_finsetSum _ fun n _ ↦ hb_lim n
    refine le_of_tendsto hfin (Eventually.of_forall fun k ↦ ?_)
    exact (ha_sum k).summable.sum_le_tsum (range N) (fun n _ ↦ ha_nn k n) |>.trans_eq
      (ha_sum k).tsum_eq
  have hb_summable : Summable b := summable_of_sum_range_le hb_nn hsum_le_one
  have hae_y : ∀ᵐ y ∂ultrasphericalMeasure ν, y ∈ Icc (-1 : ℝ) 1 := by
    rw [ae_iff]; exact ultrasphericalMeasure_compl_Icc ν
  have hae_v : ∀ᵐ v ∂ultrasphericalMeasure (ν - 1 / 2), v ∈ Icc (-1 : ℝ) 1 := by
    rw [ae_iff]; exact ultrasphericalMeasure_compl_Icc (ν - 1 / 2)
  have habel : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ x : Icc (-1 : ℝ) 1,
      ∑' n : ℕ, b n * r ^ n * (ultrasphericalW ν n).eval (x : ℝ) =
        ∫ y, (∫ v, (1 - r ^ 2) / (1 - 2 * r * ((x : ℝ) * y + v * Real.sqrt (1 - (x : ℝ) ^ 2) *
          Real.sqrt (1 - y ^ 2)) + r ^ 2) ^ (ν + 1) ∂ultrasphericalMeasure (ν - 1 / 2)) *
          Set.IccExtend (by norm_num : (-1 : ℝ) ≤ 1) f y ∂ultrasphericalMeasure ν := by
    intro r hr x
    let K_r : ℝ → ℝ := fun y ↦ ∫ v, (1 - r ^ 2) / (1 - 2 * r * ((x : ℝ) * y +
      v * Real.sqrt (1 - (x : ℝ) ^ 2) * Real.sqrt (1 - y ^ 2)) + r ^ 2) ^ (ν + 1)
      ∂ultrasphericalMeasure (ν - 1 / 2)
    have hw_arg : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ v ∈ Icc (-1 : ℝ) 1,
        (x : ℝ) * y + v * Real.sqrt (1 - (x : ℝ) ^ 2) * Real.sqrt (1 - y ^ 2) ∈
          Icc (-1 : ℝ) 1 := by
      intro y hy v hv
      have hcs :
          ((x : ℝ) * y + v * Real.sqrt (1 - (x : ℝ) ^ 2) * Real.sqrt (1 - y ^ 2)) ^ 2 ≤ 1 := by
        have hx2 : Real.sqrt (1 - (x : ℝ) ^ 2) ^ 2 = 1 - (x : ℝ) ^ 2 :=
          Real.sq_sqrt (by nlinarith [x.2.1, x.2.2])
        have hy2 : Real.sqrt (1 - y ^ 2) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by nlinarith [hy.1, hy.2])
        have hv2 : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
        have h2 : ((x : ℝ) * y + v * Real.sqrt (1 - (x : ℝ) ^ 2) * Real.sqrt (1 - y ^ 2)) ^ 2 +
            ((x : ℝ) * (v * Real.sqrt (1 - y ^ 2)) - y * Real.sqrt (1 - (x : ℝ) ^ 2)) ^ 2 =
            ((x : ℝ) ^ 2 + Real.sqrt (1 - (x : ℝ) ^ 2) ^ 2) *
              (y ^ 2 + v ^ 2 * Real.sqrt (1 - y ^ 2) ^ 2) := by ring
        rw [hx2, hy2] at h2
        have hy1 : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
        nlinarith [sq_nonneg
          ((x : ℝ) * (v * Real.sqrt (1 - y ^ 2)) - y * Real.sqrt (1 - (x : ℝ) ^ 2))]
      rw [Set.mem_Icc, ← abs_le]
      nlinarith [sq_abs ((x : ℝ) * y + v * Real.sqrt (1 - (x : ℝ) ^ 2) * Real.sqrt (1 - y ^ 2)),
        abs_nonneg ((x : ℝ) * y + v * Real.sqrt (1 - (x : ℝ) ^ 2) * Real.sqrt (1 - y ^ 2))]
    have hKr_nn : ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ K_r y := fun y hy ↦ by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hae_v] with v hv
      have hden_pos : 0 < 1 - 2 * r * ((x : ℝ) * y + v * Real.sqrt (1 - (x : ℝ) ^ 2) *
          Real.sqrt (1 - y ^ 2)) + r ^ 2 := by
        have hprod := mul_le_of_le_one_right hr.1.le (hw_arg y hy v hv).2
        nlinarith [sq_pos_of_pos (sub_pos.mpr hr.2)]
      exact div_nonneg (sub_nonneg.mpr (by nlinarith [hr.1, hr.2])) (Real.rpow_nonneg hden_pos.le _)
    set M := (1 - r ^ 2) / ((1 - r) ^ 2) ^ (ν + 1)
    have hKr_bd : ∀ y ∈ Icc (-1 : ℝ) 1, K_r y ≤ M := fun y hy ↦ by
      have hden_lb : ∀ v ∈ Icc (-1 : ℝ) 1,
          (1 - r) ^ 2 ≤ 1 - 2 * r * ((x : ℝ) * y + v * Real.sqrt (1 - (x : ℝ) ^ 2) *
            Real.sqrt (1 - y ^ 2)) + r ^ 2 := fun v hv ↦ by
        have hprod := mul_le_of_le_one_right hr.1.le (hw_arg y hy v hv).2
        nlinarith
      have hle_pt : ∀ v ∈ Icc (-1 : ℝ) 1,
          (1 - r ^ 2) / (1 - 2 * r * ((x : ℝ) * y + v * Real.sqrt (1 - (x : ℝ) ^ 2) *
            Real.sqrt (1 - y ^ 2)) + r ^ 2) ^ (ν + 1) ≤ M := fun v hv ↦
        div_le_div_of_nonneg_left (sub_nonneg.mpr (by nlinarith [hr.1, hr.2]))
          (Real.rpow_pos_of_pos (sq_pos_of_pos (sub_pos.mpr hr.2)) _)
          (Real.rpow_le_rpow (sq_nonneg _) (hden_lb v hv) (by linarith))
      have hmeas_v : AEStronglyMeasurable (fun v : ℝ ↦ (1 - r ^ 2) / (1 - 2 * r * ((x : ℝ) * y +
          v * Real.sqrt (1 - (x : ℝ) ^ 2) * Real.sqrt (1 - y ^ 2)) + r ^ 2) ^ (ν + 1))
          (ultrasphericalMeasure (ν - 1 / 2)) := by
        have hm : Measurable (fun v : ℝ ↦ (1 - r ^ 2) / (1 - 2 * r * ((x : ℝ) * y +
            v * Real.sqrt (1 - (x : ℝ) ^ 2) * Real.sqrt (1 - y ^ 2)) + r ^ 2) ^ (ν + 1)) := by
          fun_prop
        exact hm.aestronglyMeasurable
      have hint_v : Integrable (fun v : ℝ ↦ (1 - r ^ 2) / (1 - 2 * r * ((x : ℝ) * y +
          v * Real.sqrt (1 - (x : ℝ) ^ 2) * Real.sqrt (1 - y ^ 2)) + r ^ 2) ^ (ν + 1))
          (ultrasphericalMeasure (ν - 1 / 2)) := by
        refine Integrable.of_bound hmeas_v M ?_
        filter_upwards [hae_v] with v hv
        have hden_pos : 0 < 1 - 2 * r * ((x : ℝ) * y + v * Real.sqrt (1 - (x : ℝ) ^ 2) *
            Real.sqrt (1 - y ^ 2)) + r ^ 2 := by
          have hprod := mul_le_of_le_one_right hr.1.le (hw_arg y hy v hv).2
          nlinarith [sq_pos_of_pos (sub_pos.mpr hr.2)]
        have hnn : 0 ≤ (1 - r ^ 2) / (1 - 2 * r * ((x : ℝ) * y + v * Real.sqrt (1 - (x : ℝ) ^ 2) *
            Real.sqrt (1 - y ^ 2)) + r ^ 2) ^ (ν + 1) :=
          div_nonneg (sub_nonneg.mpr (by nlinarith [hr.1, hr.2])) (Real.rpow_nonneg hden_pos.le _)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        exact hle_pt v hv
      have hmono := integral_mono_ae hint_v (integrable_const M)
        (by filter_upwards [hae_v] with v hv; exact hle_pt v hv)
      simpa only [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
        one_mul] using hmono
    have hKr_meas : Measurable K_r := by
      have hm : Measurable (fun p : ℝ × ℝ ↦ (1 - r ^ 2) / (1 - 2 * r * ((x : ℝ) * p.1 +
          p.2 * Real.sqrt (1 - (x : ℝ) ^ 2) * Real.sqrt (1 - p.1 ^ 2)) + r ^ 2) ^ (ν + 1)) := by
        fun_prop
      exact hm.stronglyMeasurable.integral_prod_right'.measurable
    have hRHS_lim : Tendsto (fun k ↦ ∫ y, K_r y *
          Set.IccExtend (by norm_num : (-1 : ℝ) ≤ 1) (f_seq k) y ∂ultrasphericalMeasure ν)
        atTop (𝓝 (∫ y, K_r y * Set.IccExtend (by norm_num : (-1 : ℝ) ≤ 1) f y
          ∂ultrasphericalMeasure ν)) := by
      obtain ⟨C, hC⟩ := h_unif_bound
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ M * C)
        (fun k ↦ (hKr_meas.mul ((f_seq k).continuous.comp (continuous_projIcc
          (h := (by norm_num : (-1 : ℝ) ≤ 1)))).measurable).aestronglyMeasurable)
        (integrable_const (M * C)) (fun k ↦ by
          filter_upwards [hae_y] with y hy
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hKr_nn y hy),
            Set.IccExtend_of_mem (by norm_num) (f_seq k) hy]
          exact mul_le_mul (hKr_bd y hy)
            ((ContinuousMap.norm_coe_le_norm (f_seq k) ⟨y, hy⟩).trans (hC k))
            (abs_nonneg _) (le_trans (hKr_nn y hy) (hKr_bd y hy)))
        (by
          filter_upwards [hae_y] with y hy
          rw [Set.IccExtend_of_mem (by norm_num) f hy]
          exact (tendsto_const_nhds.mul (hpt_eval ⟨y, hy⟩)).congr fun k ↦ by
            rw [Set.IccExtend_of_mem (by norm_num) (f_seq k) hy])
    have hfk_eq : ∀ k : ℕ, ∫ y, K_r y *
          Set.IccExtend (by norm_num : (-1 : ℝ) ≤ 1) (f_seq k) y ∂ultrasphericalMeasure ν =
        ∑' n : ℕ, a k n * r ^ n * (ultrasphericalW ν n).eval (x : ℝ) := by
      intro k
      let F : ℕ → ℝ → ℝ := fun n y ↦ K_r y * (a k n * (ultrasphericalW ν n).eval y)
      let bnd : ℕ → ℝ → ℝ := fun n _ ↦ M * a k n
      have hbnd_sum : Summable (fun n ↦ M * a k n) := (ha_sum k).summable.mul_left M
      have hF_meas : ∀ n, AEStronglyMeasurable (F n) (ultrasphericalMeasure ν) := fun n ↦
        (hKr_meas.mul
          (continuous_const.mul (ultrasphericalW ν n).continuous).measurable).aestronglyMeasurable
      have hF_le : ∀ n, ∀ᵐ y ∂ultrasphericalMeasure ν, ‖F n y‖ ≤ bnd n y := fun n ↦ by
        filter_upwards [hae_y] with y hy
        dsimp only [F, bnd]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hKr_nn y hy),
          abs_of_nonneg (ha_nn k n)]
        exact mul_le_mul (hKr_bd y hy)
          (mul_le_of_le_one_right (ha_nn k n) (abs_eval_ultrasphericalW_le_one hν.le n hy))
          (mul_nonneg (ha_nn k n) (abs_nonneg _)) (le_trans (hKr_nn y hy) (hKr_bd y hy))
      have hF_lim : ∀ᵐ y ∂ultrasphericalMeasure ν,
          HasSum (fun n ↦ F n y)
            (K_r y * Set.IccExtend (by norm_num : (-1 : ℝ) ≤ 1) (f_seq k) y) := by
        filter_upwards [hae_y] with y hy
        rw [Set.IccExtend_of_mem (by norm_num) (f_seq k) hy]
        exact (hf_sum k ⟨y, hy⟩).mul_left (K_r y)
      have hdom := hasSum_integral_of_dominated_convergence bnd hF_meas hF_le
        (Eventually.of_forall fun _ ↦ hbnd_sum)
        (integrable_const (∑' n, M * a k n)) hF_lim
      refine hdom.tsum_eq.symm.trans (tsum_congr fun n ↦ ?_)
      dsimp only [F]
      have hcongr : (fun y ↦ K_r y * (a k n * (ultrasphericalW ν n).eval y)) =
          fun y ↦ a k n * (K_r y * (ultrasphericalW ν n).eval y) := by ext y; ring
      rw [hcongr, integral_const_mul,
        integral_poissonKernel_abel_mul_ultrasphericalW hν hr (x : ℝ) x.2 n]
      ring
    have hLHS_lim : Tendsto (fun k ↦ ∑' n : ℕ, a k n * r ^ n * (ultrasphericalW ν n).eval (x : ℝ))
        atTop (𝓝 (∑' n : ℕ, b n * r ^ n * (ultrasphericalW ν n).eval (x : ℝ))) := by
      let u : ℕ → ℝ := fun n ↦ r ^ n
      have hu : Summable u := summable_geometric_of_lt_one hr.1.le hr.2
      refine tendsto_tsum_of_dominated_convergence hu
        (fun n ↦ ((hb_lim n).mul_const (r ^ n)).mul_const ((ultrasphericalW ν n).eval (x : ℝ)))
        (Eventually.of_forall fun k n ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (ha_nn k n),
        abs_of_nonneg (pow_nonneg hr.1.le n)]
      have ha_le : a k n ≤ 1 :=
        (ha_sum k).summable.le_tsum n (fun m _ ↦ ha_nn k m) |>.trans_eq (ha_sum k).tsum_eq
      have hW_le := abs_eval_ultrasphericalW_le_one hν.le n x.2
      dsimp only [u]
      have hrn_nn : 0 ≤ r ^ n := pow_nonneg hr.1.le n
      calc a k n * r ^ n * |(ultrasphericalW ν n).eval (x : ℝ)|
          ≤ 1 * r ^ n * 1 := by gcongr
        _ = r ^ n := by ring
    simp_rw [hfk_eq] at hRHS_lim
    exact tendsto_nhds_unique hLHS_lim hRHS_lim
  have hkernel_tend : ∀ x : Icc (-1 : ℝ) 1,
      Tendsto (fun r : ℝ ↦ ∫ y, (∫ v, (1 - r ^ 2) / (1 - 2 * r * ((x : ℝ) * y +
          v * Real.sqrt (1 - (x : ℝ) ^ 2) * Real.sqrt (1 - y ^ 2)) + r ^ 2) ^ (ν + 1)
          ∂ultrasphericalMeasure (ν - 1 / 2)) *
          Set.IccExtend (by norm_num : (-1 : ℝ) ≤ 1) f y ∂ultrasphericalMeasure ν)
        (𝓝[<] 1) (𝓝 (f x)) := by
    intro x
    let K_r : ℝ → ℝ → ℝ := fun r y ↦ ∫ v, (1 - r ^ 2) / (1 - 2 * r * ((x : ℝ) * y +
      v * Real.sqrt (1 - (x : ℝ) ^ 2) * Real.sqrt (1 - y ^ 2)) + r ^ 2) ^ (ν + 1)
      ∂ultrasphericalMeasure (ν - 1 / 2)
    have hw_arg : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ v ∈ Icc (-1 : ℝ) 1,
        (x : ℝ) * y + v * Real.sqrt (1 - (x : ℝ) ^ 2) * Real.sqrt (1 - y ^ 2) ∈
          Icc (-1 : ℝ) 1 := by
      intro y hy v hv
      have hcs :
          ((x : ℝ) * y + v * Real.sqrt (1 - (x : ℝ) ^ 2) * Real.sqrt (1 - y ^ 2)) ^ 2 ≤ 1 := by
        have hx2 : Real.sqrt (1 - (x : ℝ) ^ 2) ^ 2 = 1 - (x : ℝ) ^ 2 :=
          Real.sq_sqrt (by nlinarith [x.2.1, x.2.2])
        have hy2 : Real.sqrt (1 - y ^ 2) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by nlinarith [hy.1, hy.2])
        have hv2 : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
        have h2 : ((x : ℝ) * y + v * Real.sqrt (1 - (x : ℝ) ^ 2) * Real.sqrt (1 - y ^ 2)) ^ 2 +
            ((x : ℝ) * (v * Real.sqrt (1 - y ^ 2)) - y * Real.sqrt (1 - (x : ℝ) ^ 2)) ^ 2 =
            ((x : ℝ) ^ 2 + Real.sqrt (1 - (x : ℝ) ^ 2) ^ 2) *
              (y ^ 2 + v ^ 2 * Real.sqrt (1 - y ^ 2) ^ 2) := by ring
        rw [hx2, hy2] at h2
        have hy1 : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
        nlinarith [sq_nonneg
          ((x : ℝ) * (v * Real.sqrt (1 - y ^ 2)) - y * Real.sqrt (1 - (x : ℝ) ^ 2))]
      rw [Set.mem_Icc, ← abs_le]
      nlinarith [sq_abs ((x : ℝ) * y + v * Real.sqrt (1 - (x : ℝ) ^ 2) * Real.sqrt (1 - y ^ 2)),
        abs_nonneg ((x : ℝ) * y + v * Real.sqrt (1 - (x : ℝ) ^ 2) * Real.sqrt (1 - y ^ 2))]
    have hK_nn : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ K_r r y := fun r hr y hy ↦ by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hae_v] with v hv
      have hden_pos : 0 < 1 - 2 * r * ((x : ℝ) * y + v * Real.sqrt (1 - (x : ℝ) ^ 2) *
          Real.sqrt (1 - y ^ 2)) + r ^ 2 := by
        have hprod := mul_le_of_le_one_right hr.1.le (hw_arg y hy v hv).2
        nlinarith [sq_pos_of_pos (sub_pos.mpr hr.2)]
      exact div_nonneg (sub_nonneg.mpr (by nlinarith [hr.1, hr.2])) (Real.rpow_nonneg hden_pos.le _)
    have hK_meas : ∀ r : ℝ, Measurable (K_r r) := fun r ↦ by
      have hm : Measurable (fun p : ℝ × ℝ ↦ (1 - r ^ 2) / (1 - 2 * r * ((x : ℝ) * p.1 +
          p.2 * Real.sqrt (1 - (x : ℝ) ^ 2) * Real.sqrt (1 - p.1 ^ 2)) + r ^ 2) ^ (ν + 1)) := by
        fun_prop
      exact hm.stronglyMeasurable.integral_prod_right'.measurable
    have hK_bd : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ M : ℝ, ∀ y ∈ Icc (-1 : ℝ) 1, K_r r y ≤ M := fun r hr ↦ by
      set M := (1 - r ^ 2) / ((1 - r) ^ 2) ^ (ν + 1)
      refine ⟨M, fun y hy ↦ ?_⟩
      have hden_lb : ∀ v ∈ Icc (-1 : ℝ) 1,
          (1 - r) ^ 2 ≤ 1 - 2 * r * ((x : ℝ) * y + v * Real.sqrt (1 - (x : ℝ) ^ 2) *
            Real.sqrt (1 - y ^ 2)) + r ^ 2 := fun v hv ↦ by
        have hprod := mul_le_of_le_one_right hr.1.le (hw_arg y hy v hv).2
        nlinarith
      have hle_pt : ∀ v ∈ Icc (-1 : ℝ) 1,
          (1 - r ^ 2) / (1 - 2 * r * ((x : ℝ) * y + v * Real.sqrt (1 - (x : ℝ) ^ 2) *
            Real.sqrt (1 - y ^ 2)) + r ^ 2) ^ (ν + 1) ≤ M := fun v hv ↦
        div_le_div_of_nonneg_left (sub_nonneg.mpr (by nlinarith [hr.1, hr.2]))
          (Real.rpow_pos_of_pos (sq_pos_of_pos (sub_pos.mpr hr.2)) _)
          (Real.rpow_le_rpow (sq_nonneg _) (hden_lb v hv) (by linarith))
      have hmeas_v : AEStronglyMeasurable (fun v : ℝ ↦ (1 - r ^ 2) / (1 - 2 * r * ((x : ℝ) * y +
          v * Real.sqrt (1 - (x : ℝ) ^ 2) * Real.sqrt (1 - y ^ 2)) + r ^ 2) ^ (ν + 1))
          (ultrasphericalMeasure (ν - 1 / 2)) := by
        have hm : Measurable (fun v : ℝ ↦ (1 - r ^ 2) / (1 - 2 * r * ((x : ℝ) * y +
            v * Real.sqrt (1 - (x : ℝ) ^ 2) * Real.sqrt (1 - y ^ 2)) + r ^ 2) ^ (ν + 1)) := by
          fun_prop
        exact hm.aestronglyMeasurable
      have hint_v : Integrable (fun v : ℝ ↦ (1 - r ^ 2) / (1 - 2 * r * ((x : ℝ) * y +
          v * Real.sqrt (1 - (x : ℝ) ^ 2) * Real.sqrt (1 - y ^ 2)) + r ^ 2) ^ (ν + 1))
          (ultrasphericalMeasure (ν - 1 / 2)) := by
        refine Integrable.of_bound hmeas_v M ?_
        filter_upwards [hae_v] with v hv
        have hden_pos : 0 < 1 - 2 * r * ((x : ℝ) * y + v * Real.sqrt (1 - (x : ℝ) ^ 2) *
            Real.sqrt (1 - y ^ 2)) + r ^ 2 := by
          have hprod := mul_le_of_le_one_right hr.1.le (hw_arg y hy v hv).2
          nlinarith [sq_pos_of_pos (sub_pos.mpr hr.2)]
        have hnn : 0 ≤ (1 - r ^ 2) / (1 - 2 * r * ((x : ℝ) * y + v * Real.sqrt (1 - (x : ℝ) ^ 2) *
            Real.sqrt (1 - y ^ 2)) + r ^ 2) ^ (ν + 1) :=
          div_nonneg (sub_nonneg.mpr (by nlinarith [hr.1, hr.2])) (Real.rpow_nonneg hden_pos.le _)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        exact hle_pt v hv
      have hmono := integral_mono_ae hint_v (integrable_const M)
        (by filter_upwards [hae_v] with v hv; exact hle_pt v hv)
      simpa only [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
        one_mul] using hmono
    have hK_int_one : ∀ r ∈ Ioo (0 : ℝ) 1,
        ∫ y, K_r r y ∂ultrasphericalMeasure ν = 1 := fun r hr ↦ by
      have h0 := integral_poissonKernel_abel_mul_ultrasphericalW hν hr (x : ℝ) x.2 0
      simpa only [ultrasphericalW_zero, eval_one, mul_one, pow_zero] using h0
    have hK_int_y : ∀ r ∈ Ioo (0 : ℝ) 1,
        ∫ y, K_r r y * y ∂ultrasphericalMeasure ν = r * (x : ℝ) := fun r hr ↦ by
      have h1 := integral_poissonKernel_abel_mul_ultrasphericalW hν hr (x : ℝ) x.2 1
      simpa only [ultrasphericalW_one (by linarith : -1 / 2 < ν), eval_X, pow_one] using h1
    have hK_int_y2 : ∀ r ∈ Ioo (0 : ℝ) 1,
        ∫ y, K_r r y * y ^ 2 ∂ultrasphericalMeasure ν =
          (r ^ 2 * ((2 * ν + 2) * (x : ℝ) ^ 2 - 1) + 1) / (2 * ν + 2) := fun r hr ↦ by
      have h2 := integral_poissonKernel_abel_mul_ultrasphericalW hν hr (x : ℝ) x.2 2
      rw [ultrasphericalW_two (by linarith)] at h2
      simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at h2
      obtain ⟨M, hM⟩ := hK_bd r hr
      have hKi : Integrable (K_r r) (ultrasphericalMeasure ν) := by
        refine Integrable.of_bound (hK_meas r).aestronglyMeasurable M ?_
        filter_upwards [hae_y] with y hy
        rw [Real.norm_eq_abs, abs_of_nonneg (hK_nn r hr y hy)]; exact hM y hy
      have hKy2i : Integrable (fun y ↦ K_r r y * y ^ 2) (ultrasphericalMeasure ν) := by
        refine Integrable.of_bound
          ((hK_meas r).mul (continuous_pow 2).measurable).aestronglyMeasurable M ?_
        filter_upwards [hae_y] with y hy
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn r hr y hy), abs_pow]
        have hy2 : |y| ^ 2 ≤ 1 := by nlinarith [sq_abs y, hy.1, hy.2]
        exact mul_le_of_le_one_right (hK_nn r hr y hy) hy2 |>.trans (hM y hy)
      have hcongr : (fun y ↦ K_r r y * ((2 * ν + 2) / (2 * ν + 1) * y ^ 2 - 1 / (2 * ν + 1))) =
          fun y ↦ (2 * ν + 2) / (2 * ν + 1) * (K_r r y * y ^ 2) - 1 / (2 * ν + 1) * K_r r y := by
        ext y; ring
      rw [hcongr, integral_sub (hKy2i.const_mul _) (hKi.const_mul _),
        integral_const_mul, integral_const_mul, hK_int_one r hr, mul_one] at h2
      have h1 : 2 * ν + 1 ≠ 0 := by linarith
      have h2' : 2 * ν + 2 ≠ 0 := by linarith
      field_simp [h1, h2'] at h2 ⊢
      linarith
    have hK_var_bound : ∀ r ∈ Ioo (0 : ℝ) 1,
        ∫ y, K_r r y * (y - (x : ℝ)) ^ 2 ∂ultrasphericalMeasure ν ≤ 4 * (1 - r) := fun r hr ↦ by
      obtain ⟨M, hM⟩ := hK_bd r hr
      have hKi : Integrable (K_r r) (ultrasphericalMeasure ν) := by
        refine Integrable.of_bound (hK_meas r).aestronglyMeasurable M ?_
        filter_upwards [hae_y] with y hy
        rw [Real.norm_eq_abs, abs_of_nonneg (hK_nn r hr y hy)]; exact hM y hy
      have hKyi : Integrable (fun y ↦ K_r r y * y) (ultrasphericalMeasure ν) := by
        refine Integrable.of_bound ((hK_meas r).mul measurable_id).aestronglyMeasurable M ?_
        filter_upwards [hae_y] with y hy
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn r hr y hy)]
        exact mul_le_of_le_one_right (hK_nn r hr y hy) (abs_le.mpr hy) |>.trans (hM y hy)
      have hKy2i : Integrable (fun y ↦ K_r r y * y ^ 2) (ultrasphericalMeasure ν) := by
        refine Integrable.of_bound
          ((hK_meas r).mul (continuous_pow 2).measurable).aestronglyMeasurable M ?_
        filter_upwards [hae_y] with y hy
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn r hr y hy), abs_pow]
        have hy2 : |y| ^ 2 ≤ 1 := by nlinarith [sq_abs y, hy.1, hy.2]
        exact mul_le_of_le_one_right (hK_nn r hr y hy) hy2 |>.trans (hM y hy)
      have hcongr : (fun y ↦ K_r r y * (y - (x : ℝ)) ^ 2) =
          fun y ↦ K_r r y * y ^ 2 - 2 * (x : ℝ) * (K_r r y * y) + (x : ℝ) ^ 2 * K_r r y := by
        ext y; ring
      have hsub : ∫ y, (K_r r y * y ^ 2 - 2 * (x : ℝ) * (K_r r y * y)) ∂ultrasphericalMeasure ν =
          (∫ y, K_r r y * y ^ 2 ∂ultrasphericalMeasure ν) -
            2 * (x : ℝ) * (∫ y, K_r r y * y ∂ultrasphericalMeasure ν) := by
        rw [integral_sub hKy2i (hKyi.const_mul (2 * (x : ℝ))), integral_const_mul]
      rw [hcongr, integral_add (f := fun y ↦ K_r r y * y ^ 2 - 2 * (x : ℝ) * (K_r r y * y))
        (g := fun y ↦ (x : ℝ) ^ 2 * K_r r y)
        (hKy2i.sub (hKyi.const_mul (2 * (x : ℝ)))) (hKi.const_mul ((x : ℝ) ^ 2)),
        hsub, integral_const_mul, hK_int_y2 r hr, hK_int_y r hr, hK_int_one r hr]
      have hx2_le : (x : ℝ) ^ 2 ≤ 1 := by nlinarith [x.2.1, x.2.2]
      have hx2_nn : 0 ≤ (x : ℝ) ^ 2 := sq_nonneg _
      have hr2_le : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
      have hnum : (r ^ 2 * ((2 * ν + 2) * (x : ℝ) ^ 2 - 1) + 1) / (2 * ν + 2) -
          2 * (x : ℝ) * (r * (x : ℝ)) + (x : ℝ) ^ 2 * 1 =
          (1 - r) * ((1 - r) * (x : ℝ) ^ 2 + (1 + r) / (2 * ν + 2)) := by
        have h2ν : 2 * ν + 2 ≠ 0 := by linarith
        field_simp [h2ν]; ring
      rw [hnum]
      have hfac : (1 - r) * (x : ℝ) ^ 2 + (1 + r) / (2 * ν + 2) ≤ 4 := by
        have h1r : 1 - r ≤ 1 := by linarith [hr.1]
        have hx2_1 : (1 - r) * (x : ℝ) ^ 2 ≤ 1 * 1 :=
          mul_le_mul h1r hx2_le hx2_nn zero_le_one
        have hdiv : (1 + r) / (2 * ν + 2) ≤ 2 / 2 :=
          div_le_div₀ zero_le_two (by linarith [hr.2]) zero_lt_two (by linarith)
        linarith
      exact (mul_le_mul_of_nonneg_left hfac (sub_nonneg.mpr hr.2.le)).trans_eq (mul_comm _ _)
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp f.continuous x (ε / 2) (by linarith)
    set C := ‖f‖ + 1
    have hC_pos : 0 < C := by dsimp only [C]; positivity
    set δr := min (1 / 2) (ε * δ ^ 2 / (16 * C))
    have hδr_pos : 0 < δr := lt_min (by norm_num) (by positivity)
    refine ⟨δr, hδr_pos, fun r hr_mem hr_dist ↦ ?_⟩
    have hr_lt : r < 1 := hr_mem
    have hr_pos : 0 < r := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr_lt), neg_sub] at hr_dist
      have : δr ≤ 1 / 2 := min_le_left _ _
      linarith
    have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨hr_pos, hr_lt⟩
    obtain ⟨M, hM⟩ := hK_bd r hr
    have hKi : Integrable (K_r r) (ultrasphericalMeasure ν) := by
      refine Integrable.of_bound (hK_meas r).aestronglyMeasurable M ?_
      filter_upwards [hae_y] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (hK_nn r hr y hy)]; exact hM y hy
    have hKfx_int : Integrable (fun y ↦ K_r r y * f x) (ultrasphericalMeasure ν) :=
      hKi.mul_const (f x)
    have hKf_int : Integrable (fun y ↦ K_r r y * Set.IccExtend (by norm_num : (-1 : ℝ) ≤ 1) f y)
        (ultrasphericalMeasure ν) := by
      refine Integrable.of_bound (((hK_meas r).mul (f.continuous.comp
        (continuous_projIcc (h := (by norm_num : (-1 : ℝ) ≤ 1)))).measurable).aestronglyMeasurable)
        (M * ‖f‖) ?_
      filter_upwards [hae_y] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn r hr y hy),
        Set.IccExtend_of_mem (by norm_num) f hy]
      exact mul_le_mul (hM y hy) (ContinuousMap.norm_coe_le_norm f ⟨y, hy⟩) (abs_nonneg _)
        (le_trans (hK_nn r hr y hy) (hM y hy))
    have hK_sub_sq : Integrable
        (fun y ↦ K_r r y * (y - (x : ℝ)) ^ 2) (ultrasphericalMeasure ν) := by
      refine Integrable.of_bound ((hK_meas r).mul
        ((continuous_id.sub continuous_const).pow 2).measurable).aestronglyMeasurable (4 * M) ?_
      filter_upwards [hae_y] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn r hr y hy), abs_pow]
      have hyx : |y - (x : ℝ)| ≤ 2 := by
        have := abs_sub y (x : ℝ)
        have hy1 : |y| ≤ 1 := abs_le.mpr hy
        have hx1 : |(x : ℝ)| ≤ 1 := abs_le.mpr x.2
        linarith
      have hyx2 : |y - (x : ℝ)| ^ 2 ≤ 4 := by nlinarith [abs_nonneg (y - (x : ℝ))]
      have := mul_le_mul (hM y hy) hyx2 (by positivity) (le_trans (hK_nn r hr y hy) (hM y hy))
      linarith
    have hmaj_int : Integrable (fun y ↦ K_r r y * (ε / 2 + 2 * C / δ ^ 2 * (y - (x : ℝ)) ^ 2))
        (ultrasphericalMeasure ν) := by
      have hcongr : (fun y ↦ K_r r y * (ε / 2 + 2 * C / δ ^ 2 * (y - (x : ℝ)) ^ 2)) =
          fun y ↦ (ε / 2) * K_r r y + (2 * C / δ ^ 2) * (K_r r y * (y - (x : ℝ)) ^ 2) := by
        ext y; ring
      rw [hcongr]
      exact (hKi.const_mul _).add (hK_sub_sq.const_mul _)
    rw [Real.dist_eq, show f x = ∫ y, K_r r y * f x ∂ultrasphericalMeasure ν by
      rw [integral_mul_const, hK_int_one r hr, one_mul], ← integral_sub hKf_int hKfx_int,
      ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_lt ?_
    have hle_maj : ∫ y, ‖K_r r y * Set.IccExtend (by norm_num : (-1 : ℝ) ≤ 1) f y -
          K_r r y * f x‖ ∂ultrasphericalMeasure ν ≤
        ∫ y, K_r r y * (ε / 2 + 2 * C / δ ^ 2 * (y - (x : ℝ)) ^ 2)
          ∂ultrasphericalMeasure ν := by
      refine integral_mono_ae (hKf_int.sub hKfx_int).norm hmaj_int ?_
      filter_upwards [hae_y] with y hy
      rw [Set.IccExtend_of_mem (by norm_num) f hy, ← mul_sub, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (hK_nn r hr y hy)]
      refine mul_le_mul_of_nonneg_left ?_ (hK_nn r hr y hy)
      by_cases hyd : |y - (x : ℝ)| < δ
      · have hfy := hδ ⟨y, hy⟩ (by simpa [Subtype.dist_eq, Real.dist_eq] using hyd)
        rw [Real.dist_eq] at hfy
        have h2 := mul_nonneg (div_nonneg (mul_nonneg zero_le_two hC_pos.le) (sq_nonneg δ))
          (sq_nonneg (y - (x : ℝ)))
        linarith
      · rw [not_lt] at hyd
        have hfy : |f ⟨y, hy⟩ - f x| ≤ 2 * C := by
          have h1 : |f ⟨y, hy⟩| ≤ C :=
            (ContinuousMap.norm_coe_le_norm f ⟨y, hy⟩).trans (by linarith)
          have h2 : |f x| ≤ C := (ContinuousMap.norm_coe_le_norm f x).trans (by linarith)
          linarith [abs_sub (f ⟨y, hy⟩) (f x)]
        have hsq : 1 ≤ (y - (x : ℝ)) ^ 2 / δ ^ 2 := by
          rw [one_le_div (sq_pos_of_pos hδ_pos)]
          nlinarith [sq_abs (y - (x : ℝ))]
        calc |f ⟨y, hy⟩ - f x| ≤ 2 * C := hfy
          _ = 2 * C * 1 := by ring
          _ ≤ 2 * C * ((y - (x : ℝ)) ^ 2 / δ ^ 2) := by gcongr
          _ = 2 * C / δ ^ 2 * (y - (x : ℝ)) ^ 2 := by ring
          _ ≤ ε / 2 + 2 * C / δ ^ 2 * (y - (x : ℝ)) ^ 2 := le_add_of_nonneg_left (by linarith)
    refine hle_maj.trans_lt ?_
    have hcongr_maj : (fun y ↦ K_r r y * (ε / 2 + 2 * C / δ ^ 2 * (y - (x : ℝ)) ^ 2)) =
        fun y ↦ (ε / 2) * K_r r y + (2 * C / δ ^ 2) * (K_r r y * (y - (x : ℝ)) ^ 2) := by
      ext y; ring
    rw [hcongr_maj, integral_add (hKi.const_mul _) (hK_sub_sq.const_mul _),
      integral_const_mul, integral_const_mul, hK_int_one r hr, mul_one]
    have hvar_bd := hK_var_bound r hr
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr_lt), neg_sub] at hr_dist
    have hdr_le : δr ≤ ε * δ ^ 2 / (16 * C) := min_le_right _ _
    have h1r : 1 - r < ε * δ ^ 2 / (16 * C) := hr_dist.trans_le hdr_le
    have h2 : 2 * C / δ ^ 2 * ∫ y, K_r r y * (y - (x : ℝ)) ^ 2 ∂ultrasphericalMeasure ν ≤
        2 * C / δ ^ 2 * (4 * (1 - r)) :=
      mul_le_mul_of_nonneg_left hvar_bd (by positivity)
    have h3 : 2 * C / δ ^ 2 * (4 * (1 - r)) < ε / 2 := by
      have hpos : 0 < 2 * C / δ ^ 2 * 4 := by positivity
      calc 2 * C / δ ^ 2 * (4 * (1 - r))
          = (2 * C / δ ^ 2 * 4) * (1 - r) := by ring
        _ < (2 * C / δ ^ 2 * 4) * (ε * δ ^ 2 / (16 * C)) :=
            mul_lt_mul_of_pos_left h1r hpos
        _ = ε / 2 := by field_simp [hC_pos.ne', hδ_pos.ne']; ring
    linarith
  have hb_sum : HasSum b 1 := by
    have hf1_eq : f ⟨1, ⟨by norm_num, le_rfl⟩⟩ = 1 := by
      have hlim_1 : Tendsto (fun k ↦ f_seq k ⟨1, ⟨by norm_num, le_rfl⟩⟩) atTop
          (𝓝 (f ⟨1, ⟨by norm_num, le_rfl⟩⟩)) :=
        hpt_eval ⟨1, ⟨by norm_num, le_rfl⟩⟩
      have h1_eq : ∀ k, f_seq k ⟨1, ⟨by norm_num, le_rfl⟩⟩ = 1 := fun k ↦ by
        have h := hf_sum k ⟨1, ⟨by norm_num, le_rfl⟩⟩
        simp only [eval_one_ultrasphericalW (by linarith : -1 / 2 < ν)] at h
        exact (h.congr_fun fun n ↦ (mul_one (a k n)).symm).unique (ha_sum k)
      simp_rw [h1_eq] at hlim_1
      exact tendsto_nhds_unique hlim_1 tendsto_const_nhds
    have hlim_r : Tendsto (fun r : ℝ ↦ ∑' n : ℕ, b n * r ^ n) (𝓝[<] 1) (𝓝 1) := by
      have hcongr : Set.EqOn (fun r : ℝ ↦ ∑' n : ℕ, b n * r ^ n)
          (fun r : ℝ ↦ ∫ y, (∫ v, (1 - r ^ 2) / (1 - 2 * r * ((1 : ℝ) * y +
              v * Real.sqrt (1 - (1 : ℝ) ^ 2) * Real.sqrt (1 - y ^ 2)) + r ^ 2) ^ (ν + 1)
              ∂ultrasphericalMeasure (ν - 1 / 2)) *
              Set.IccExtend (by norm_num : (-1 : ℝ) ≤ 1) f y ∂ultrasphericalMeasure ν)
          (Ioo 0 1) := by
        intro r hr
        have h := habel r hr ⟨1, ⟨by norm_num, le_rfl⟩⟩
        simpa only [eval_one_ultrasphericalW (by linarith : -1 / 2 < ν), mul_one] using h
      have hev : (fun r : ℝ ↦ ∫ y, (∫ v, (1 - r ^ 2) / (1 - 2 * r * (((⟨1, ⟨by norm_num,
                le_rfl⟩⟩ : Icc (-1 : ℝ) 1) : ℝ) * y +
              v * Real.sqrt (1 - (((⟨1, ⟨by norm_num, le_rfl⟩⟩ : Icc (-1 : ℝ) 1) : ℝ) ^ 2)) *
                Real.sqrt (1 - y ^ 2)) + r ^ 2) ^ (ν + 1)
              ∂ultrasphericalMeasure (ν - 1 / 2)) *
              Set.IccExtend (by norm_num : (-1 : ℝ) ≤ 1) f y ∂ultrasphericalMeasure ν) =ᶠ[𝓝[<] 1]
          fun r : ℝ ↦ ∑' n : ℕ, b n * r ^ n := by
        refine Filter.EventuallyEq.symm (eventually_nhdsWithin_iff.mpr ?_)
        filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with r hr0 hr1
        exact hcongr ⟨hr0, hr1⟩
      have h1 := (hkernel_tend ⟨1, ⟨by norm_num, le_rfl⟩⟩).congr' hev
      rwa [hf1_eq] at h1
    have hle_tsum : ∑' n : ℕ, b n ≤ 1 :=
      le_of_tendsto hb_summable.hasSum.tendsto_sum_nat (Eventually.of_forall hsum_le_one)
    have hge_tsum : 1 ≤ ∑' n : ℕ, b n := by
      refine le_of_tendsto hlim_r ?_
      filter_upwards [eventually_nhdsWithin_of_forall fun _ h ↦ h,
        nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with r hr1 hr0
      have hbr_sum : Summable (fun n : ℕ ↦ b n * r ^ n) :=
        hb_summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hb_nn n) (pow_nonneg hr0.le n))
          (fun n ↦ mul_le_of_le_one_right (hb_nn n) (pow_le_one₀ hr0.le hr1.le))
      exact hbr_sum.tsum_le_tsum
        (fun n ↦ mul_le_of_le_one_right (hb_nn n) (pow_le_one₀ hr0.le hr1.le)) hb_summable
    have heq_tsum : ∑' n : ℕ, b n = 1 := le_antisymm hle_tsum hge_tsum
    rw [← heq_tsum]
    exact hb_summable.hasSum
  rw [schoenbergClass_def]
  refine ⟨b, hb_nn, hb_sum, fun x ↦ ?_⟩
  have hsumm_x : Summable (fun n ↦ b n * (ultrasphericalW ν n).eval (x : ℝ)) := by
    refine hb_summable.of_norm_bounded fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb_nn n)]
    exact mul_le_of_le_one_right (hb_nn n) (abs_eval_ultrasphericalW_le_one hν.le n x.2)
  have hlim_abel : Tendsto (fun r : ℝ ↦ ∑' n : ℕ, b n * r ^ n * (ultrasphericalW ν n).eval (x : ℝ))
      (𝓝[<] 1) (𝓝 (∑' n : ℕ, b n * (ultrasphericalW ν n).eval (x : ℝ))) := by
    let u : ℕ → ℝ := b
    refine tendsto_tsum_of_dominated_convergence hb_summable
      (fun n ↦ by
        have h1 : Tendsto (fun r : ℝ ↦ r ^ n) (𝓝[<] 1) (𝓝 ((1 : ℝ) ^ n)) :=
          tendsto_nhdsWithin_of_tendsto_nhds ((continuous_pow n).continuousAt.tendsto)
        have h2 : Tendsto (fun r : ℝ ↦ b n * r ^ n * (ultrasphericalW ν n).eval (x : ℝ))
            (𝓝[<] 1) (𝓝 (b n * (1 : ℝ) ^ n * (ultrasphericalW ν n).eval (x : ℝ))) :=
          ((tendsto_const_nhds.mul h1).mul tendsto_const_nhds)
        simpa only [one_pow, mul_one] using h2)
      ?_
    filter_upwards [eventually_nhdsWithin_of_forall fun _ h ↦ h,
      nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with r hr1 hr0 n
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hb_nn n),
      abs_of_nonneg (pow_nonneg hr0.le n)]
    have hrn : r ^ n ≤ 1 := pow_le_one₀ hr0.le hr1.le
    have hWn := abs_eval_ultrasphericalW_le_one hν.le n x.2
    have := hb_nn n
    calc b n * r ^ n * |(ultrasphericalW ν n).eval (x : ℝ)|
        ≤ b n * 1 * 1 := by gcongr
      _ = b n := by ring
  have hlim_f : Tendsto (fun r : ℝ ↦ ∑' n : ℕ, b n * r ^ n * (ultrasphericalW ν n).eval (x : ℝ))
      (𝓝[<] 1) (𝓝 (f x)) := by
    refine (hkernel_tend x).congr' (eventually_nhdsWithin_iff.mpr ?_)
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with r hr0 hr1
    exact (habel r ⟨hr0, hr1⟩ x).symm
  rw [← tendsto_nhds_unique hlim_abel hlim_f]
  exact hsumm_x.hasSum

private lemma norm_dimWalkOp_sub_le {μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : μ ≤ lam)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) {ε : ℝ} (hε : 0 < ε)
    {δ : ℝ} (hδ : 0 < δ)
    (hf_uc : ∀ x y : Set.Icc (-1 : ℝ) 1, dist x y < δ → dist (f x) (f y) < ε / 2)
    (hvar : (lam - μ) / ((μ + 1) * (2 * lam + 1)) * (4 * (‖f‖ + 1) / δ ^ 2) < ε / 2) :
    ‖dimWalkOp μ lam f - f‖ ≤ ε := by
  rw [ContinuousMap.norm_le _ hε.le]
  intro x
  have hprob : IsProbabilityMeasure (binghamMeasure μ lam (x : ℝ)) :=
    isProbabilityMeasure_binghamMeasure hμ hlam x.2
  have hae : ∀ᵐ y ∂binghamMeasure μ lam (x : ℝ), y ∈ Icc (-1 : ℝ) 1 := by
    rw [ae_iff]; exact binghamMeasure_compl_Icc x.2
  have hf_int : Integrable (Set.IccExtend (by norm_num : (-1 : ℝ) ≤ 1) f)
      (binghamMeasure μ lam (x : ℝ)) :=
    integrable_binghamMeasure_of_continuousOn hμ hlam x.2
      (f.continuous.comp (continuous_projIcc (h := (by norm_num : (-1 : ℝ) ≤ 1)))).continuousOn
  have hfx_int : Integrable (fun _ : ℝ ↦ f x) (binghamMeasure μ lam (x : ℝ)) :=
    integrable_const (f x)
  have hsub_sq_int : Integrable (fun y : ℝ ↦ (y - (x : ℝ)) ^ 2) (binghamMeasure μ lam (x : ℝ)) :=
    integrable_binghamMeasure_of_continuousOn hμ hlam x.2
      ((continuous_id.sub continuous_const).pow 2).continuousOn
  set C := ‖f‖ + 1
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hmaj_int : Integrable (fun y : ℝ ↦ ε / 2 + 2 * C / δ ^ 2 * (y - (x : ℝ)) ^ 2)
      (binghamMeasure μ lam (x : ℝ)) :=
    (integrable_const (ε / 2)).add (hsub_sq_int.const_mul (2 * C / δ ^ 2))
  rw [ContinuousMap.sub_apply, dimWalkOp_apply hμ hlam f x]
  have hfx_eq : f x = ∫ _ : ℝ, f x ∂binghamMeasure μ lam (x : ℝ) := by simp
  rw [hfx_eq, ← integral_sub hf_int hfx_int]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle_maj : ∫ y, ‖Set.IccExtend (by norm_num : (-1 : ℝ) ≤ 1) f y - f x‖
        ∂binghamMeasure μ lam (x : ℝ) ≤
      ∫ y, (ε / 2 + 2 * C / δ ^ 2 * (y - (x : ℝ)) ^ 2) ∂binghamMeasure μ lam (x : ℝ) := by
    refine integral_mono_ae (hf_int.sub hfx_int).norm hmaj_int ?_
    filter_upwards [hae] with y hy
    rw [Set.IccExtend_of_mem (by norm_num) f hy, Real.norm_eq_abs]
    by_cases hyd : |y - (x : ℝ)| < δ
    · have hfy := hf_uc ⟨y, hy⟩ x (by simpa [Subtype.dist_eq, Real.dist_eq] using hyd)
      rw [Real.dist_eq] at hfy
      have h2 := mul_nonneg (div_nonneg (mul_nonneg zero_le_two hC_pos.le) (sq_nonneg δ))
        (sq_nonneg (y - (x : ℝ)))
      linarith
    · rw [not_lt] at hyd
      have hfy : |f ⟨y, hy⟩ - f x| ≤ 2 * C := by
        have h1 : |f ⟨y, hy⟩| ≤ C := (ContinuousMap.norm_coe_le_norm f ⟨y, hy⟩).trans (by linarith)
        have h2 : |f x| ≤ C := (ContinuousMap.norm_coe_le_norm f x).trans (by linarith)
        linarith [abs_sub (f ⟨y, hy⟩) (f x)]
      have hsq : 1 ≤ (y - (x : ℝ)) ^ 2 / δ ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hδ)]
        nlinarith [sq_abs (y - (x : ℝ))]
      calc |f ⟨y, hy⟩ - f x| ≤ 2 * C := hfy
        _ = 2 * C * 1 := by ring
        _ ≤ 2 * C * ((y - (x : ℝ)) ^ 2 / δ ^ 2) := by gcongr
        _ = 2 * C / δ ^ 2 * (y - (x : ℝ)) ^ 2 := by ring
        _ ≤ ε / 2 + 2 * C / δ ^ 2 * (y - (x : ℝ)) ^ 2 := le_add_of_nonneg_left (by linarith)
  refine hle_maj.trans ?_
  rw [integral_add (integrable_const _) (hsub_sq_int.const_mul _), integral_const_mul,
    integral_sub_sq_binghamMeasure hμ hlam x.2]
  simp only [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
  have h1x : 1 - (x : ℝ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x : ℝ)]
  have hden_pos : 0 < (μ + 1) * (2 * lam + 1) := mul_pos (by linarith) (by linarith)
  have hvar_x : (lam - μ) * (1 - (x : ℝ) ^ 2) / ((μ + 1) * (2 * lam + 1)) ≤
      (lam - μ) / ((μ + 1) * (2 * lam + 1)) := by
    have hnn : 0 ≤ lam - μ := sub_nonneg.mpr hlam
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hnn h1x) hden_pos.le
  have hmul : 2 * C / δ ^ 2 * ((lam - μ) * (1 - (x : ℝ) ^ 2) / ((μ + 1) * (2 * lam + 1))) ≤
      (lam - μ) / ((μ + 1) * (2 * lam + 1)) * (4 * C / δ ^ 2) := by
    calc 2 * C / δ ^ 2 * ((lam - μ) * (1 - (x : ℝ) ^ 2) / ((μ + 1) * (2 * lam + 1)))
        ≤ 2 * C / δ ^ 2 * ((lam - μ) / ((μ + 1) * (2 * lam + 1))) :=
          mul_le_mul_of_nonneg_left hvar_x (by positivity)
      _ ≤ (lam - μ) / ((μ + 1) * (2 * lam + 1)) * (4 * C / δ ^ 2) := by
          have hle : 2 * C / δ ^ 2 ≤ 4 * C / δ ^ 2 := by gcongr; norm_num
          have hnn : 0 ≤ (lam - μ) / ((μ + 1) * (2 * lam + 1)) :=
            div_nonneg (sub_nonneg.mpr hlam) hden_pos.le
          nlinarith
  linarith

/-- Left continuity of Schoenberg classes:
$\bigcap_{0 \le \mu < \nu} \mathcal{P}_\mu = \mathcal{P}_\nu$ for $0 < \nu$. -/
theorem iInter_schoenbergClass_eq {ν : ℝ} (hν : 0 < ν) :
    (⋂ μ ∈ Set.Ico (0 : ℝ) ν, schoenbergClass μ) = schoenbergClass ν := by
  refine Set.Subset.antisymm ?_ ?_
  · intro f hf
    rw [Set.mem_iInter₂] at hf
    rw [← (isClosed_schoenbergClass hν).closure_eq, Metric.mem_closure_iff]
    intro ε hε
    have hf_uc : UniformContinuous f :=
      CompactSpace.uniformContinuous_of_continuous f.continuous
    rw [Metric.uniformContinuous_iff] at hf_uc
    obtain ⟨δ, hδ_pos, hδ⟩ := hf_uc (ε / 4) (by linarith)
    set M := 4 * (‖f‖ + 1) / δ ^ 2
    have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
    set η := min (ν / 2) (ε / (4 * (M + 1)))
    have hη_pos : 0 < η := lt_min (by linarith) (by positivity)
    have hη_le1 : η ≤ ν / 2 := min_le_left _ _
    have hη_le2 : η ≤ ε / (4 * (M + 1)) := min_le_right _ _
    set μ := ν - η
    have hμ_nonneg : 0 ≤ μ := by dsimp only [μ]; linarith
    have hμ_lt : μ < ν := by dsimp only [μ]; linarith
    have hfμ : f ∈ schoenbergClass μ := hf μ ⟨hμ_nonneg, hμ_lt⟩
    refine ⟨dimWalkOp μ ν f, dimWalkOp_mem_schoenbergClass hμ_nonneg hμ_lt.le hfμ, ?_⟩
    rw [dist_comm, dist_eq_norm]
    have huc_half : ∀ x y : Set.Icc (-1 : ℝ) 1, dist x y < δ → dist (f x) (f y) < (ε / 2) / 2 :=
      fun x y hxy ↦ by linarith [hδ hxy]
    have hvar : (ν - μ) / ((μ + 1) * (2 * ν + 1)) * M < (ε / 2) / 2 := by
      have hdiff : ν - μ = η := by dsimp only [μ]; ring
      have hden : 1 ≤ (μ + 1) * (2 * ν + 1) := by nlinarith
      have h1 : (ν - μ) / ((μ + 1) * (2 * ν + 1)) * M ≤ η * M := by
        rw [hdiff]
        exact mul_le_mul_of_nonneg_right (div_le_self hη_pos.le hden) hM_nn
      have h2 : η * M ≤ (ε / (4 * (M + 1))) * M := mul_le_mul_of_nonneg_right hη_le2 hM_nn
      have h3 : (ε / (4 * (M + 1))) * M < ε / 4 := by
        have hM1 : 0 < M + 1 := by linarith
        have hlt : M / (M + 1) < 1 := (div_lt_one hM1).mpr (by linarith)
        calc (ε / (4 * (M + 1))) * M = (ε / 4) * (M / (M + 1)) := by
              have hM1' : M + 1 ≠ 0 := by positivity
              field_simp [hM1']
          _ < (ε / 4) * 1 := mul_lt_mul_of_pos_left hlt (by linarith)
          _ = ε / 4 := mul_one _
      linarith
    exact (norm_dimWalkOp_sub_le hμ_nonneg hμ_lt.le f (by linarith : 0 < ε / 2)
      hδ_pos huc_half hvar).trans_lt (by linarith)
  · intro f hf
    rw [Set.mem_iInter₂]
    intro μ hμ
    exact schoenbergClass_antitone hμ.1 hμ.2.le hf

/-- Right continuity of Schoenberg classes:
$\overline{\bigcup_{\mu > \nu} \mathcal{P}_\mu} = \mathcal{P}_\nu$ for $0 < \nu$. -/
theorem closure_iUnion_schoenbergClass_eq {ν : ℝ} (hν : 0 < ν) :
    closure (⋃ μ ∈ Set.Ioi ν, schoenbergClass μ) = schoenbergClass ν := by
  refine Set.Subset.antisymm ?_ ?_
  · refine (isClosed_schoenbergClass hν).closure_subset_iff.mpr ?_
    rw [Set.iUnion₂_subset_iff]
    intro μ hμ
    exact schoenbergClass_antitone hν.le hμ.le
  · intro f hf
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hf_uc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
    rw [Metric.uniformContinuous_iff] at hf_uc
    obtain ⟨δ, hδ_pos, hδ⟩ := hf_uc (ε / 4) (by linarith)
    set M := 4 * (‖f‖ + 1) / δ ^ 2
    have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
    set η := ε / (4 * (M + 1))
    have hη_pos : 0 < η := by positivity
    set μ := ν + η
    have hμ_gt : ν < μ := by dsimp only [μ]; linarith
    refine ⟨dimWalkOp ν μ f, Set.mem_iUnion₂.mpr ⟨μ, hμ_gt,
      dimWalkOp_mem_schoenbergClass hν.le hμ_gt.le hf⟩, ?_⟩
    rw [dist_comm, dist_eq_norm]
    have huc_half : ∀ x y : Set.Icc (-1 : ℝ) 1, dist x y < δ → dist (f x) (f y) < (ε / 2) / 2 :=
      fun x y hxy ↦ by linarith [hδ hxy]
    have hvar : (μ - ν) / ((ν + 1) * (2 * μ + 1)) * M < (ε / 2) / 2 := by
      have hdiff : μ - ν = η := by dsimp only [μ]; ring
      have hden : 1 ≤ (ν + 1) * (2 * μ + 1) := by nlinarith
      have h1 : (μ - ν) / ((ν + 1) * (2 * μ + 1)) * M ≤ η * M := by
        rw [hdiff]
        exact mul_le_mul_of_nonneg_right (div_le_self hη_pos.le hden) hM_nn
      have h2 : η * M < ε / 4 := by
        have hM1 : 0 < M + 1 := by linarith
        have hlt : M / (M + 1) < 1 := (div_lt_one hM1).mpr (by linarith)
        have hM1' : M + 1 ≠ 0 := by positivity
        calc η * M = (ε / 4) * (M / (M + 1)) := by dsimp only [η]; field_simp [hM1']
          _ < (ε / 4) * 1 := mul_lt_mul_of_pos_left hlt (by linarith)
          _ = ε / 4 := mul_one _
      linarith
    exact (norm_dimWalkOp_sub_le hν.le hμ_gt.le f (by linarith : 0 < ε / 2)
      hδ_pos huc_half hvar).trans_lt (by linarith)

/-- Right continuity with $\mathcal{P}_\infty$ included:
$\overline{(\bigcup_{\mu > \nu} \mathcal{P}_\mu) \cup \mathcal{P}_\infty} = \mathcal{P}_\nu$
for $0 < \nu$. -/
theorem closure_iUnion_schoenbergClass_union_infty_eq {ν : ℝ} (hν : 0 < ν) :
    closure ((⋃ μ ∈ Set.Ioi ν, schoenbergClass μ) ∪ schoenbergClassInfty) = schoenbergClass ν := by
  refine Set.Subset.antisymm ?_ ?_
  · refine (isClosed_schoenbergClass hν).closure_subset_iff.mpr (Set.union_subset ?_ ?_)
    · rw [Set.iUnion₂_subset_iff]
      intro μ hμ
      exact schoenbergClass_antitone hν.le hμ.le
    · exact schoenbergClassInfty_subset hν.le
  · exact (closure_iUnion_schoenbergClass_eq hν).symm.subset.trans
      (closure_mono Set.subset_union_left)

/-! ### 4. Source Discrepancy Counterexample Witnesses -/

/-- Counterexample witness for endpoint absolute continuity (§1): for $0 < \nu < \lambda$, any
probability measure $M$ supported on $[-1, 1]$ satisfying the projection moment identities at
$x = 1$ must equal $\delta_1$ and therefore cannot be absolutely continuous with respect to
$G_\nu$. -/
theorem binghamMeasure_endpoint_not_absolutelyContinuous {ν lam : ℝ} (hν : 0 < ν)
    (hlam : ν < lam) (M : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure M]
    (hsupp : M (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (hmom : ∀ n : ℕ, (ultrasphericalW lam n).eval 1 =
      ∫ y, (ultrasphericalW ν n).eval y ∂M) :
    ¬ (M ≪ ultrasphericalMeasure ν) := by
  intro hac
  have h1 := hmom 1
  rw [eval_one_ultrasphericalW (by linarith), ultrasphericalW_one (by linarith)] at h1
  simp only [eval_X] at h1
  have hint_id : Integrable (fun y : ℝ ↦ y) M := by
    have hae : ∀ᵐ y ∂M, y ∈ Icc (-1 : ℝ) 1 := by rw [ae_iff]; exact hsupp
    refine Integrable.of_bound continuous_id.aestronglyMeasurable 1 ?_
    filter_upwards [hae] with y hy
    rw [Real.norm_eq_abs, abs_le]; exact hy
  have hint_sub : Integrable (fun y : ℝ ↦ 1 - y) M := (integrable_const 1).sub hint_id
  have h_sub_zero : ∫ y : ℝ, (1 - y) ∂M = 0 := by
    rw [integral_sub (integrable_const 1) hint_id, integral_const, smul_eq_mul, Measure.real,
      measure_univ, ENNReal.toReal_one, one_mul, ← h1, sub_self]
  have hae : ∀ᵐ y ∂M, y ∈ Icc (-1 : ℝ) 1 := by rw [ae_iff]; exact hsupp
  have hnn : 0 ≤ᵐ[M] fun y : ℝ ↦ 1 - y := by
    filter_upwards [hae] with y hy
    exact sub_nonneg.mpr hy.2
  have h_ae_zero := (integral_eq_zero_iff_of_nonneg_ae hnn hint_sub).mp h_sub_zero
  have h_ae_one : ∀ᵐ y ∂M, y = 1 := by
    filter_upwards [h_ae_zero] with y hy
    linarith [show (1 - y : ℝ) = 0 from hy]
  have hcompl_zero : M ({1} : Set ℝ)ᶜ = 0 := by
    change M {y : ℝ | ¬ y = 1} = 0
    rw [← ae_iff]; exact h_ae_one
  have hM1 : M {1} = 1 := by
    have hadd := measure_add_measure_compl (μ := M) (measurableSet_singleton (1 : ℝ))
    rw [hcompl_zero, add_zero, measure_univ] at hadd
    exact hadd
  have hG1 : ultrasphericalMeasure ν {1} = 0 := ultrasphericalMeasure_singleton ν 1
  have hzero := hac hG1
  rw [hM1] at hzero
  exact one_ne_zero hzero

/-- Counterexample witness for the printed left-hand side of the dimension-walk theorem (§4):
for $\nu = 1/2$, $\lambda = 1$, and $f(x) = W_2^{1/2}(x) \in \mathcal{P}_{1/2}$, evaluating $f$ at
$x = 0$ gives $-1/2 \ne -1/3 = W_2^1(0)$. -/
theorem dimWalks_printed_lhs_counterexample :
    ∃ (ν lam : ℝ) (a : ℕ → ℝ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)),
      0 < ν ∧ ν < lam ∧ f ∈ schoenbergClass ν ∧ (∀ n, 0 ≤ a n) ∧ HasSum a 1 ∧
      (∀ x : Set.Icc (-1 : ℝ) 1,
        HasSum (fun n ↦ a n * (ultrasphericalW ν n).eval (x : ℝ)) (f x)) ∧
      f ⟨0, ⟨by norm_num, by norm_num⟩⟩ ≠
        ∑' n : ℕ, a n * (ultrasphericalW lam n).eval 0 := by
  let a : ℕ → ℝ := fun n ↦ if n = 2 then 1 else 0
  let f : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ (ultrasphericalW (1 / 2) 2).eval (x : ℝ),
      (ultrasphericalW (1 / 2) 2).continuous.comp continuous_subtype_val⟩
  have ha_nn : ∀ n, 0 ≤ a n := fun n ↦ by dsimp only [a]; split_ifs <;> norm_num
  have ha_sum : HasSum a 1 := by
    have h := hasSum_single (2 : ℕ) (f := a) fun n hn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hn
    simpa only [a, ↓reduceIte] using h
  have hfa : ∀ x : Set.Icc (-1 : ℝ) 1,
      HasSum (fun n ↦ a n * (ultrasphericalW (1 / 2) n).eval (x : ℝ)) (f x) := fun x ↦ by
    have h := hasSum_single (2 : ℕ) (f := fun n ↦ a n * (ultrasphericalW (1 / 2) n).eval (x : ℝ))
      fun n hn ↦ by dsimp only [a]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, zero_mul]
    change HasSum (fun n ↦ a n * (ultrasphericalW (1 / 2) n).eval (x : ℝ))
      ((ultrasphericalW (1 / 2) 2).eval (x : ℝ))
    simpa only [a, ↓reduceIte, one_mul] using h
  have hf_mem : f ∈ schoenbergClass (1 / 2) := by
    rw [schoenbergClass_def]
    exact ⟨a, ha_nn, ha_sum, hfa⟩
  refine ⟨1 / 2, 1, a, f, by norm_num, by norm_num, hf_mem, ha_nn, ha_sum, hfa, ?_⟩
  have hf0 : f ⟨0, ⟨by norm_num, by norm_num⟩⟩ = -1 / 2 := by
    change (ultrasphericalW (1 / 2) 2).eval 0 = -1 / 2
    rw [ultrasphericalW_two (by norm_num)]
    norm_num
  have hts : ∑' n : ℕ, a n * (ultrasphericalW 1 n).eval 0 = -1 / 3 := by
    have h := hasSum_single (2 : ℕ) (f := fun n ↦ a n * (ultrasphericalW 1 n).eval 0)
      fun n hn ↦ by dsimp only [a]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, zero_mul]
    rw [h.tsum_eq]
    simp only [a, ↓reduceIte, one_mul, ultrasphericalW_two (by norm_num : (-1 / 2 : ℝ) < 1)]
    norm_num
  rw [hf0, hts]
  norm_num

/-- Counterexample witness showing that norm closure is strictly necessary in the right-hand
continuity identity for Schoenberg classes (§4): for every $0 < \nu$, the polynomial
$f(x) = W_2^\nu(x)$ lies in $\mathcal{P}_\nu$ but not in
$(\bigcup_{\mu > \nu} \mathcal{P}_\mu) \cup \mathcal{P}_\infty$. -/
theorem schoenbergClass_iUnion_not_eq_without_closure {ν : ℝ} (hν : 0 < ν) :
    ∃ f : C(Set.Icc (-1 : ℝ) 1, ℝ),
      f ∈ schoenbergClass ν ∧
      f ∉ (⋃ μ ∈ Set.Ioi ν, schoenbergClass μ) ∪ schoenbergClassInfty := by
  let f : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ (ultrasphericalW ν 2).eval (x : ℝ),
      (ultrasphericalW ν 2).continuous.comp continuous_subtype_val⟩
  refine ⟨f, ?_, ?_⟩
  · rw [schoenbergClass_def]
    refine ⟨fun n ↦ if n = 2 then 1 else 0, fun n ↦ by dsimp only; split_ifs <;> norm_num,
      ?_, fun x ↦ ?_⟩
    · simpa only [↓reduceIte] using
        (hasSum_single (2 : ℕ) (f := fun n : ℕ ↦ if n = 2 then (1 : ℝ) else 0)
          fun _ hn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hn)
    · have h := hasSum_single (2 : ℕ)
        (f := fun n ↦ (if n = 2 then (1 : ℝ) else 0) * (ultrasphericalW ν n).eval (x : ℝ))
        fun _ hn ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, zero_mul]
      change HasSum _ ((ultrasphericalW ν 2).eval (x : ℝ))
      simpa only [↓reduceIte, one_mul] using h
  · rintro (hunion | hinfty)
    · rw [Set.mem_iUnion₂] at hunion
      obtain ⟨μ, hμ, hmem⟩ := hunion
      rw [schoenbergClass_def] at hmem
      obtain ⟨a, ha_nn, ha_sum, hfa⟩ := hmem
      have hμ_pos : 0 < μ := lt_trans hν hμ
      have ha0 : a 0 =
          ∫ y, Set.IccExtend (by norm_num : (-1 : ℝ) ≤ 1) f y ∂ultrasphericalMeasure μ := by
        have hc := schoenbergClass_coeff_eq hμ_pos ha_nn ha_sum hfa 0
        simpa only [ultrasphericalWeight_zero hμ_pos, one_mul, ultrasphericalW_zero, eval_one,
          mul_one] using hc
      have hprob_μ : IsProbabilityMeasure (ultrasphericalMeasure μ) :=
        isProbabilityMeasure_ultrasphericalMeasure (by linarith)
      have hae : ∀ᵐ y ∂ultrasphericalMeasure μ, y ∈ Icc (-1 : ℝ) 1 := by
        rw [ae_iff]; exact ultrasphericalMeasure_compl_Icc μ
      have h_int_eq : ∫ y, Set.IccExtend (by norm_num : (-1 : ℝ) ≤ 1) f y
            ∂ultrasphericalMeasure μ =
          (ν - μ) / ((2 * ν + 1) * (μ + 1)) := by
        have hcongr : ∫ y, Set.IccExtend (by norm_num : (-1 : ℝ) ≤ 1) f y
              ∂ultrasphericalMeasure μ =
            ∫ y, (ultrasphericalW ν 2).eval y ∂ultrasphericalMeasure μ := by
          refine integral_congr_ae ?_
          filter_upwards [hae] with y hy
          rw [Set.IccExtend_of_mem (by norm_num) f hy]
          rfl
        have hW_exp : ∀ y : ℝ, (ultrasphericalW ν 2).eval y =
            ((ν + 1) * (2 * μ + 1)) / ((2 * ν + 1) * (μ + 1)) * (ultrasphericalW μ 2).eval y +
              (ν - μ) / ((2 * ν + 1) * (μ + 1)) * (ultrasphericalW μ 0).eval y := by
          intro y
          rw [ultrasphericalW_two (by linarith), ultrasphericalW_two (by linarith),
            ultrasphericalW_zero]
          simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one]
          have h1 : 2 * ν + 1 ≠ 0 := by linarith
          have h2 : 2 * μ + 1 ≠ 0 := by linarith
          have h3 : μ + 1 ≠ 0 := by linarith
          field_simp [h1, h2, h3]; ring
        have h0_2 : ∫ y, (ultrasphericalW μ 2).eval y ∂ultrasphericalMeasure μ = 0 := by
          have h := integral_ultrasphericalW_mul hμ_pos 2 0
          simp only [ultrasphericalW_zero, eval_one, mul_one, show (2 : ℕ) ≠ 0 by omega,
            ↓reduceIte] at h
          exact h
        have h0_0 : ∫ y, (ultrasphericalW μ 0).eval y ∂ultrasphericalMeasure μ = 1 := by
          simp [ultrasphericalW_zero]
        have hint2 : Integrable (fun y ↦ ((ν + 1) * (2 * μ + 1)) / ((2 * ν + 1) * (μ + 1)) *
              (ultrasphericalW μ 2).eval y) (ultrasphericalMeasure μ) :=
          integrable_ultrasphericalMeasure_of_continuousOn (by linarith)
            ((continuous_const.mul (ultrasphericalW μ 2).continuous).continuousOn)
        have hint0 : Integrable (fun y ↦ (ν - μ) / ((2 * ν + 1) * (μ + 1)) *
              (ultrasphericalW μ 0).eval y) (ultrasphericalMeasure μ) :=
          integrable_ultrasphericalMeasure_of_continuousOn (by linarith)
            ((continuous_const.mul (ultrasphericalW μ 0).continuous).continuousOn)
        rw [hcongr, show (fun y ↦ (ultrasphericalW ν 2).eval y) = _ from funext hW_exp,
          integral_add hint2 hint0, integral_const_mul, integral_const_mul, h0_2, h0_0,
          mul_zero, zero_add, mul_one]
      have hneg : (ν - μ) / ((2 * ν + 1) * (μ + 1)) < 0 :=
        div_neg_of_neg_of_pos (sub_neg.mpr hμ) (by positivity)
      rw [h_int_eq] at ha0
      linarith [ha_nn 0]
    · rw [schoenbergClassInfty_def] at hinfty
      obtain ⟨a, ha_nn, _, hfa⟩ := hinfty
      have h0 := hfa ⟨0, ⟨by norm_num, by norm_num⟩⟩
      have ha0_eq : HasSum (fun n ↦ a n * (0 : ℝ) ^ n) (a 0) :=
        (hasSum_single 0 (f := fun n ↦ a n * (0 : ℝ) ^ n) fun n hn ↦ by
          rw [zero_pow hn, mul_zero]).trans_eq (by simp)
      have hf0_eq : f ⟨0, ⟨by norm_num, by norm_num⟩⟩ = -1 / (2 * ν + 1) := by
        change (ultrasphericalW ν 2).eval 0 = -1 / (2 * ν + 1)
        rw [ultrasphericalW_two (by linarith)]
        simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, mul_zero, zero_sub]
        ring
      have heq := h0.unique ha0_eq
      rw [hf0_eq] at heq
      have hneg : (-1 : ℝ) / (2 * ν + 1) < 0 := div_neg_of_neg_of_pos (by norm_num) (by linarith)
      linarith [ha_nn 0]

end Papers.arxiv_2101_11809


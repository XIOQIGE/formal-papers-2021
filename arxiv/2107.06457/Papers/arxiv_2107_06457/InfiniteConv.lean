module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parth Chavan, Sarth Chavan, Christophe
   Vignat, Tanay Wakhare, "Dirichlet Series Under Standard Convolutions: Variations on
   Ramanujan's Identity for Odd Zeta Values", arXiv:2107.06457,
   https://arxiv.org/abs/2107.06457, DOI: https://doi.org/10.1007/s11139-022-00624-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2107_06457.Defs

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Papers.arxiv_2107_06457.FiniteConv

/-!
# Infinite-Series Dirichlet Convolution Linearization

Infinite-series (`tsum`) convergence and linearization theorems (`lem:Lemma`, `eq:psi`,
`eq:2terms`, `eq:3terms`, `main_theorem`) of `arXiv:2107.06457`. All theorems hold under
standard Lean axioms.
-/

open scoped BigOperators

public section

namespace Papers.arxiv_2107_06457

/-- Geometric-series expansion `(gf)` = `(notation2)`:
`ψ_{x,a}(z) = ∑' N : ℕ+, ζ_{x,a}(N) * z^N` whenever the double array
`(n, N) ↦ ‖a n * (z / x n) ^ (N : ℕ)‖` is summable and `‖z‖ < ‖x n‖` for all `n`. -/
theorem zetaGenFun_eq_tsum_dirichletSeries {ι : Type*} (x a : ι → ℂ) {z : ℂ}
    (hx : ∀ n, ‖z‖ < ‖x n‖)
    (hsum : Summable (fun p : ι × ℕ+ ↦ a p.1 * (z / x p.1) ^ (p.2 : ℕ))) :
    zetaGenFun x a z = ∑' N : ℕ+, dirichletSeries x a N * z ^ (N : ℕ) := by
  simp only [zetaGenFun_apply, dirichletSeries_apply]
  have h1 : ∑' n : ι, a n * (z / (x n - z)) =
      ∑' n : ι, ∑' N : ℕ+, a n * (z / x n) ^ (N : ℕ) := by
    refine tsum_congr fun n ↦ ?_
    have hxn0 : x n ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg z) (hx n))
    have hr : ‖z / x n‖ < 1 := by
      rw [norm_div]
      exact (div_lt_one (norm_pos_iff.mpr hxn0)).mpr (hx n)
    have hgeom : HasSum (fun k : ℕ ↦ (z / x n) ^ (k + 1)) ((z / x n) / (1 - z / x n)) := by
      have h0 := (hasSum_geometric_of_norm_lt_one hr).mul_left (z / x n)
      rw [← div_eq_mul_inv] at h0
      exact h0.congr_fun fun k ↦ by rw [pow_succ']
    have hpnat_aux :
        HasSum ((fun N : ℕ+ ↦ (z / x n) ^ (N : ℕ)) ∘ ⇑Equiv.pnatEquivNat.symm)
          ((z / x n) / (1 - z / x n)) :=
      hgeom.congr_fun fun k ↦ by
        dsimp [Function.comp]
        rw [Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe]
    have hpnat : HasSum (fun N : ℕ+ ↦ (z / x n) ^ (N : ℕ)) ((z / x n) / (1 - z / x n)) :=
      (Equiv.pnatEquivNat.symm.hasSum_iff (f := fun N : ℕ+ ↦ (z / x n) ^ (N : ℕ))).mp hpnat_aux
    have hpnat2 := hpnat.mul_left (a n)
    have hrat : a n * ((z / x n) / (1 - z / x n)) = a n * (z / (x n - z)) := by
      have hsub : x n - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
        have := hx n; rw [h] at this; exact lt_irrefl _ this
      have h1sub : 1 - z / x n ≠ 0 := fun h ↦ hsub (by
        have h1 := sub_eq_zero.mp h
        rw [eq_div_iff hxn0, one_mul] at h1
        exact sub_eq_zero.mpr h1)
      field_simp [hxn0, hsub, h1sub]
    exact (hrat ▸ hpnat2).tsum_eq.symm
  have hsum' :
      Summable (Function.uncurry fun (N : ℕ+) (n : ι) ↦ a n * (z / x n) ^ (N : ℕ)) :=
    hsum.prod_symm
  have hcomm :
      ∑' n : ι, ∑' N : ℕ+, a n * (z / x n) ^ (N : ℕ) =
      ∑' N : ℕ+, ∑' n : ι, a n * (z / x n) ^ (N : ℕ) :=
    Summable.tsum_comm hsum'
  rw [h1, hcomm]
  refine tsum_congr fun N ↦ ?_
  have hterm : (fun n : ι ↦ a n * (z / x n) ^ (N : ℕ)) =
      fun n ↦ (a n / x n ^ (N : ℕ)) * z ^ (N : ℕ) := by
    ext n; rw [div_pow]; ring
  rw [hterm, tsum_mul_right]

/-- Infinite-series composition rule (`Prop 4.1` / `lem:Lemma`):
`ψ_{x, a·ψ_{y,b}}(z) + ψ_{y, b·ψ_{x,a}}(z) = ψ_{x,a}(z) * ψ_{y,b}(z)`. -/
theorem zetaGenFun_sum_prod {ι κ : Type*} (x a : ι → ℂ) (y b : κ → ℂ) {z : ℂ}
    (hx : ∀ p, x p ≠ z) (hy : ∀ q, y q ≠ z) (hxy : ∀ p q, x p ≠ y q)
    (hx_sum : Summable (fun p ↦ a p * (z / (x p - z))))
    (hy_sum : Summable (fun q ↦ b q * (z / (y q - z))))
    (hprod1 : Summable (fun pq : ι × κ ↦
      a pq.1 * b pq.2 * ((z / (y pq.2 - z)) * (y pq.2 / (x pq.1 - y pq.2)))))
    (hprod2 : Summable (fun pq : ι × κ ↦
      a pq.1 * b pq.2 * ((z / (x pq.1 - z)) * (x pq.1 / (y pq.2 - x pq.1)))))
    (hprod_rhs : Summable (fun pq : ι × κ ↦
      (a pq.1 * (z / (x pq.1 - z))) * (b pq.2 * (z / (y pq.2 - z))))) :
    zetaGenFun x (fun p ↦ a p * zetaGenFun y b (x p)) z +
      zetaGenFun y (fun q ↦ b q * zetaGenFun x a (y q)) z =
      zetaGenFun x a z * zetaGenFun y b z := by
  simp only [zetaGenFun_apply]
  have h_lhs1 :
      ∑' p : ι, a p * (∑' q : κ, b q * (x p / (y q - x p))) * (z / (x p - z)) =
      ∑' pq : ι × κ, a pq.1 * b pq.2 * ((z / (x pq.1 - z)) * (x pq.1 / (y pq.2 - x pq.1))) := by
    rw [hprod2.tsum_prod]
    refine tsum_congr fun p ↦ ?_
    let c : ℂ := a p * (z / (x p - z))
    have hfac : Summable (fun q ↦ c * (b q * (x p / (y q - x p)))) := by
      simpa [c, mul_assoc, mul_left_comm, mul_comm] using hprod2.prod_factor p
    by_cases hc : c = 0
    · have h0' : (fun q : κ ↦ a p * b q * ((z / (x p - z)) * (x p / (y q - x p)))) =
          fun _ ↦ 0 := funext fun q ↦ by
        calc a p * b q * ((z / (x p - z)) * (x p / (y q - x p)))
          _ = c * (b q * (x p / (y q - x p))) := by dsimp [c]; ring
          _ = 0 := by rw [hc, zero_mul]
      calc a p * (∑' q : κ, b q * (x p / (y q - x p))) * (z / (x p - z))
        _ = c * ∑' q : κ, b q * (x p / (y q - x p)) := by dsimp [c]; ring
        _ = 0 := by rw [hc, zero_mul]
        _ = ∑' q : κ, a p * b q * ((z / (x p - z)) * (x p / (y q - x p))) := by rw [h0', tsum_zero]
    · have hinner : Summable (fun q ↦ b q * (x p / (y q - x p))) := by
        simpa [mul_assoc, inv_mul_cancel_left₀ hc] using hfac.mul_left c⁻¹
      calc a p * (∑' q : κ, b q * (x p / (y q - x p))) * (z / (x p - z))
        _ = c * ∑' q : κ, b q * (x p / (y q - x p)) := by dsimp [c]; ring
        _ = ∑' q : κ, c * (b q * (x p / (y q - x p))) := (hinner.tsum_mul_left c).symm
        _ = ∑' q : κ, a p * b q * ((z / (x p - z)) * (x p / (y q - x p))) :=
            tsum_congr fun q ↦ by dsimp [c]; ring
  have h_lhs2 :
      ∑' q : κ, b q * (∑' p : ι, a p * (y q / (x p - y q))) * (z / (y q - z)) =
      ∑' pq : ι × κ, a pq.1 * b pq.2 * ((z / (y pq.2 - z)) * (y pq.2 / (x pq.1 - y pq.2))) := by
    rw [← (Equiv.prodComm κ ι).tsum_eq]
    simp only [Equiv.prodComm_apply]
    rw [hprod1.prod_symm.tsum_prod]
    refine tsum_congr fun q ↦ ?_
    let c : ℂ := b q * (z / (y q - z))
    have hfac : Summable (fun p ↦ c * (a p * (y q / (x p - y q)))) := by
      simpa [c, mul_assoc, mul_left_comm, mul_comm] using hprod1.prod_symm.prod_factor q
    by_cases hc : c = 0
    · have h0' : (fun p : ι ↦ a p * b q * ((z / (y q - z)) * (y q / (x p - y q)))) =
          fun _ ↦ 0 := funext fun p ↦ by
        calc a p * b q * ((z / (y q - z)) * (y q / (x p - y q)))
          _ = c * (a p * (y q / (x p - y q))) := by dsimp [c]; ring
          _ = 0 := by rw [hc, zero_mul]
      calc b q * (∑' p : ι, a p * (y q / (x p - y q))) * (z / (y q - z))
        _ = c * ∑' p : ι, a p * (y q / (x p - y q)) := by dsimp [c]; ring
        _ = 0 := by rw [hc, zero_mul]
        _ = ∑' p : ι, a p * b q * ((z / (y q - z)) * (y q / (x p - y q))) := by rw [h0', tsum_zero]
    · have hinner : Summable (fun p ↦ a p * (y q / (x p - y q))) := by
        simpa [mul_assoc, inv_mul_cancel_left₀ hc] using hfac.mul_left c⁻¹
      calc b q * (∑' p : ι, a p * (y q / (x p - y q))) * (z / (y q - z))
        _ = c * ∑' p : ι, a p * (y q / (x p - y q)) := by dsimp [c]; ring
        _ = ∑' p : ι, c * (a p * (y q / (x p - y q))) := (hinner.tsum_mul_left c).symm
        _ = ∑' p : ι, a p * b q * ((z / (y q - z)) * (y q / (x p - y q))) :=
            tsum_congr fun p ↦ by dsimp [c]; ring
  rw [h_lhs1, h_lhs2, add_comm, ← hprod1.tsum_add hprod2,
    hx_sum.tsum_mul_tsum hy_sum hprod_rhs]
  refine tsum_congr fun ⟨p, q⟩ ↦ ?_
  have hid := sum_to_product_rat (hx p) (hy q) (hxy p q)
  calc a p * b q * ((z / (y q - z)) * (y q / (x p - y q))) +
        a p * b q * ((z / (x p - z)) * (x p / (y q - x p)))
    _ = a p * b q * ((z / (y q - z)) * (y q / (x p - y q)) +
          (z / (x p - z)) * (x p / (y q - x p))) := by ring
    _ = a p * b q * ((z / (y q - z)) * (z / (x p - z))) := by rw [hid]
    _ = (a p * (z / (x p - z))) * (b q * (z / (y q - z))) := by ring

/-- Norm-domination helper: if `x p ≠ 0`, `∑' p, ‖a p / x p‖ < ∞`, `∑' q, ‖b q / y q ^ N‖ < ∞`,
and `‖x p‖ ≤ C * ‖x p - y q‖` for all `(p, q)`, then
`(p, q) ↦ a p * b q / (y q ^ N * (x p - y q))` is summable. -/
theorem summable_conv_pair_of_bound {ι κ : Type*} (x a : ι → ℂ) (y b : κ → ℂ) (N : ℕ)
    (C : ℝ) (hC : 0 ≤ C) (hx0 : ∀ p, x p ≠ 0)
    (hx_sum : Summable (fun p ↦ ‖a p / x p‖))
    (hy_sum : Summable (fun q ↦ ‖b q / y q ^ N‖))
    (hbound : ∀ p q, ‖x p‖ ≤ C * ‖x p - y q‖) :
    Summable (fun pq : ι × κ ↦ a pq.1 * b pq.2 / (y pq.2 ^ N * (x pq.1 - y pq.2))) := by
  have hprod : Summable (fun pq : ι × κ ↦ C * ‖a pq.1 / x pq.1‖ * ‖b pq.2 / y pq.2 ^ N‖) := by
    have h1 := (hx_sum.mul_left C).mul_of_nonneg hy_sum
      (fun p ↦ mul_nonneg hC (norm_nonneg _)) (fun q ↦ norm_nonneg _)
    simpa [mul_assoc] using h1
  refine Summable.of_norm_bounded hprod fun ⟨p, q⟩ ↦ ?_
  have hxp_pos : 0 < ‖x p‖ := norm_pos_iff.mpr (hx0 p)
  have hxy_pos : 0 < ‖x p - y q‖ := by
    by_contra hle
    have hle' : ‖x p - y q‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    have hle'' := hbound p q
    rw [hle', mul_zero] at hle''
    linarith
  have hinv_le : ‖x p - y q‖⁻¹ ≤ C / ‖x p‖ := by
    rw [inv_le_iff_one_le_mul₀ hxy_pos, div_mul_eq_mul_div,
      le_div_iff₀ hxp_pos, one_mul]
    exact hbound p q
  calc ‖a p * b q / (y q ^ N * (x p - y q))‖
    _ = ‖a p‖ * ‖b q / y q ^ N‖ * ‖x p - y q‖⁻¹ := by
        rw [norm_div, norm_mul, norm_mul, norm_div]
        ring
    _ ≤ ‖a p‖ * ‖b q / y q ^ N‖ * (C / ‖x p‖) := by gcongr
    _ = C * ‖a p / x p‖ * ‖b q / y q ^ N‖ := by rw [norm_div (a p)]; ring

/-- Infinite-series two-fold Dirichlet convolution theorem (`eq:2terms`). -/
theorem dirichletConv_tsum_two {ι κ : Type*} (x a : ι → ℂ) (y b : κ → ℂ) (N : ℕ)
    (hx0 : ∀ p, x p ≠ 0) (hy0 : ∀ q, y q ≠ 0) (hxy : ∀ p q, x p ≠ y q)
    (hx_sum : ∀ k ∈ Finset.Icc 1 N, Summable (fun p ↦ a p / x p ^ k))
    (hy_sum : ∀ k ∈ Finset.Icc 1 N, Summable (fun q ↦ b q / y q ^ k))
    (hprod_k : ∀ k ∈ Finset.Icc 1 N, Summable (fun pq : ι × κ ↦
      (a pq.1 / x pq.1 ^ k) * (b pq.2 / y pq.2 ^ (N + 1 - k))))
    (hpair_y : Summable (fun pq : ι × κ ↦ a pq.1 * b pq.2 / (y pq.2 ^ N * (x pq.1 - y pq.2))))
    (hpair_x : Summable (fun pq : ι × κ ↦ a pq.1 * b pq.2 / (x pq.1 ^ N * (x pq.1 - y pq.2)))) :
    dirichletConv (dirichletSeries x a) (dirichletSeries y b) N =
      dirichletSeries x (fun p ↦ a p * zetaGenFun y b (x p)) (N + 1) +
        dirichletSeries y (fun q ↦ b q * zetaGenFun x a (y q)) (N + 1) := by
  simp only [dirichletConv_apply, dirichletSeries_apply, zetaGenFun_apply]
  have hstep1 :
      ∑ k ∈ Finset.Icc 1 N,
        (∑' p : ι, a p / x p ^ k) * (∑' q : κ, b q / y q ^ (N + 1 - k)) =
      ∑ k ∈ Finset.Icc 1 N, ∑' pq : ι × κ,
        (a pq.1 / x pq.1 ^ k) * (b pq.2 / y pq.2 ^ (N + 1 - k)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk' : N + 1 - k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact (hx_sum k (Finset.mem_Icc.mpr hk)).tsum_mul_tsum (hy_sum (N + 1 - k) hk')
      (hprod_k k (Finset.mem_Icc.mpr hk))
  have hlhs_swap :
      ∑ k ∈ Finset.Icc 1 N, ∑' pq : ι × κ,
        (a pq.1 / x pq.1 ^ k) * (b pq.2 / y pq.2 ^ (N + 1 - k)) =
      ∑' pq : ι × κ, ∑ k ∈ Finset.Icc 1 N,
        (a pq.1 / x pq.1 ^ k) * (b pq.2 / y pq.2 ^ (N + 1 - k)) :=
    (Summable.tsum_finsetSum fun k hk ↦ hprod_k k hk).symm
  have hgeom_eq :
      (fun pq : ι × κ ↦ ∑ k ∈ Finset.Icc 1 N,
        (a pq.1 / x pq.1 ^ k) * (b pq.2 / y pq.2 ^ (N + 1 - k))) =
      fun pq : ι × κ ↦
        a pq.1 * b pq.2 / (y pq.2 ^ N * (x pq.1 - y pq.2)) -
          a pq.1 * b pq.2 / (x pq.1 ^ N * (x pq.1 - y pq.2)) := by
    ext ⟨p, q⟩
    have hsum_k :
        ∑ k ∈ Finset.Icc 1 N, (a p / x p ^ k) * (b q / y q ^ (N + 1 - k)) =
        (a p * b q) * ∑ k ∈ Finset.Icc 1 N, (1 / x p ^ k) * (1 / y q ^ (N + 1 - k)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_k, geom_sum_two_terms (hx0 p) (hy0 q) (hxy p q)]; ring
  have hrhs1 :
      ∑' p : ι, a p * (∑' q : κ, b q * (x p / (y q - x p))) / x p ^ (N + 1) =
      -∑' pq : ι × κ, a pq.1 * b pq.2 / (x pq.1 ^ N * (x pq.1 - y pq.2)) := by
    rw [← tsum_neg, hpair_x.neg.tsum_prod]
    refine tsum_congr fun p ↦ ?_
    let c : ℂ := a p / x p ^ (N + 1)
    have hterm_eq : ∀ q : κ,
        c * (b q * (x p / (y q - x p))) = -(a p * b q / (x p ^ N * (x p - y q))) := fun q ↦ by
      have hxp := hx0 p
      have hxy' : x p - y q ≠ 0 := sub_ne_zero.mpr (hxy p q)
      have hyx' : y q - x p ≠ 0 := sub_ne_zero.mpr (hxy p q).symm
      dsimp [c]; rw [pow_succ']; field_simp [hxp, hxy', hyx']; ring
    have hfac : Summable (fun q ↦ c * (b q * (x p / (y q - x p)))) :=
      (hpair_x.neg.prod_factor p).congr fun q ↦ (hterm_eq q).symm
    by_cases hc : c = 0
    · have hap : a p = 0 :=
        (div_eq_zero_iff.mp hc).resolve_right (pow_ne_zero (N + 1) (hx0 p))
      calc a p * (∑' q : κ, b q * (x p / (y q - x p))) / x p ^ (N + 1)
        _ = c * ∑' q : κ, b q * (x p / (y q - x p)) := by dsimp [c]; ring
        _ = 0 := by rw [hc, zero_mul]
        _ = ∑' q : κ, -(a p * b q / (x p ^ N * (x p - y q))) := by simp [hap]
    · have hinner : Summable (fun q ↦ b q * (x p / (y q - x p))) := by
        simpa [mul_assoc, inv_mul_cancel_left₀ hc] using hfac.mul_left c⁻¹
      calc a p * (∑' q : κ, b q * (x p / (y q - x p))) / x p ^ (N + 1)
        _ = c * ∑' q : κ, b q * (x p / (y q - x p)) := by dsimp [c]; ring
        _ = ∑' q : κ, c * (b q * (x p / (y q - x p))) := (hinner.tsum_mul_left c).symm
        _ = ∑' q : κ, -(a p * b q / (x p ^ N * (x p - y q))) := tsum_congr hterm_eq
  have hrhs2 :
      ∑' q : κ, b q * (∑' p : ι, a p * (y q / (x p - y q))) / y q ^ (N + 1) =
      ∑' pq : ι × κ, a pq.1 * b pq.2 / (y pq.2 ^ N * (x pq.1 - y pq.2)) := by
    rw [← (Equiv.prodComm κ ι).tsum_eq]
    simp only [Equiv.prodComm_apply]
    rw [hpair_y.prod_symm.tsum_prod]
    refine tsum_congr fun q ↦ ?_
    let c : ℂ := b q / y q ^ (N + 1)
    have hterm_eq : ∀ p : ι,
        c * (a p * (y q / (x p - y q))) = a p * b q / (y q ^ N * (x p - y q)) := fun p ↦ by
      have hyq := hy0 q
      have hxy' : x p - y q ≠ 0 := sub_ne_zero.mpr (hxy p q)
      dsimp [c]; rw [pow_succ']; field_simp [hyq, hxy']
    have hfac : Summable (fun p ↦ c * (a p * (y q / (x p - y q)))) :=
      (hpair_y.prod_symm.prod_factor q).congr fun p ↦ (hterm_eq p).symm
    by_cases hc : c = 0
    · have hbq : b q = 0 :=
        (div_eq_zero_iff.mp hc).resolve_right (pow_ne_zero (N + 1) (hy0 q))
      calc b q * (∑' p : ι, a p * (y q / (x p - y q))) / y q ^ (N + 1)
        _ = c * ∑' p : ι, a p * (y q / (x p - y q)) := by dsimp [c]; ring
        _ = 0 := by rw [hc, zero_mul]
        _ = ∑' p : ι, a p * b q / (y q ^ N * (x p - y q)) := by simp [hbq]
    · have hinner : Summable (fun p ↦ a p * (y q / (x p - y q))) := by
        simpa [mul_assoc, inv_mul_cancel_left₀ hc] using hfac.mul_left c⁻¹
      calc b q * (∑' p : ι, a p * (y q / (x p - y q))) / y q ^ (N + 1)
        _ = c * ∑' p : ι, a p * (y q / (x p - y q)) := by dsimp [c]; ring
        _ = ∑' p : ι, c * (a p * (y q / (x p - y q))) := (hinner.tsum_mul_left c).symm
        _ = ∑' p : ι, a p * b q / (y q ^ N * (x p - y q)) := tsum_congr hterm_eq
  rw [hstep1, hlhs_swap, hgeom_eq, hpair_y.tsum_sub hpair_x, hrhs1, hrhs2]
  ring

/-- Ergonomic norm-bound specialization of `dirichletConv_tsum_two`. -/
theorem dirichletConv_tsum_two_of_bound {ι κ : Type*} (x a : ι → ℂ) (y b : κ → ℂ) {N : ℕ}
    (hN : 1 ≤ N) (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hx0 : ∀ p, x p ≠ 0) (hy0 : ∀ q, y q ≠ 0) (hxy : ∀ p q, x p ≠ y q)
    (hx_norm : ∀ k ∈ Finset.Icc 1 N, Summable (fun p ↦ ‖a p / x p ^ k‖))
    (hy_norm : ∀ k ∈ Finset.Icc 1 N, Summable (fun q ↦ ‖b q / y q ^ k‖))
    (hbx : ∀ p q, ‖x p‖ ≤ C₁ * ‖x p - y q‖)
    (hby : ∀ p q, ‖y q‖ ≤ C₂ * ‖y q - x p‖) :
    dirichletConv (dirichletSeries x a) (dirichletSeries y b) N =
      dirichletSeries x (fun p ↦ a p * zetaGenFun y b (x p)) (N + 1) +
        dirichletSeries y (fun q ↦ b q * zetaGenFun x a (y q)) (N + 1) := by
  have h1mem : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  have hNmem : N ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hN, le_rfl⟩
  have hprod_k : ∀ k ∈ Finset.Icc 1 N, Summable (fun pq : ι × κ ↦
      (a pq.1 / x pq.1 ^ k) * (b pq.2 / y pq.2 ^ (N + 1 - k))) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    have hk' : N + 1 - k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hmul := (hx_norm k (Finset.mem_Icc.mpr hk)).mul_of_nonneg (hy_norm (N + 1 - k) hk')
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    refine Summable.of_norm_bounded hmul fun ⟨p, q⟩ ↦ by rw [norm_mul]
  have hpair_y :
      Summable (fun pq : ι × κ ↦ a pq.1 * b pq.2 / (y pq.2 ^ N * (x pq.1 - y pq.2))) :=
    summable_conv_pair_of_bound x a y b N C₁ hC₁ hx0
      (by simpa using hx_norm 1 h1mem) (hy_norm N hNmem) hbx
  have hpair_x_sym :
      Summable (fun qp : κ × ι ↦ b qp.1 * a qp.2 / (x qp.2 ^ N * (y qp.1 - x qp.2))) :=
    summable_conv_pair_of_bound y b x a N C₂ hC₂ hy0
      (by simpa using hy_norm 1 h1mem) (hx_norm N hNmem) (fun q p ↦ hby p q)
  have hpair_x :
      Summable (fun pq : ι × κ ↦ a pq.1 * b pq.2 / (x pq.1 ^ N * (x pq.1 - y pq.2))) := by
    have hneg := ((Equiv.prodComm ι κ).summable_iff.mpr hpair_x_sym).neg
    refine hneg.congr fun ⟨p, q⟩ ↦ ?_
    dsimp [Equiv.prodComm]
    have hsub : y q - x p = -(x p - y q) := by ring
    rw [hsub, mul_neg, div_neg, neg_neg, mul_comm (b q) (a p)]
  exact dirichletConv_tsum_two x a y b N hx0 hy0 hxy
    (fun k hk ↦ (hx_norm k hk).of_norm) (fun k hk ↦ (hy_norm k hk).of_norm)
    hprod_k hpair_y hpair_x

private lemma tsum_pi_prod_of_summable_norm {n : ℕ} {ι : Type*} (f : Fin n → ι → ℂ)
    (hf : ∀ i, Summable (fun q ↦ ‖f i q‖)) :
    Summable (fun p : Fin n → ι ↦ ‖∏ i : Fin n, f i (p i)‖) ∧
      (∑' p : Fin n → ι, ∏ i : Fin n, f i (p i)) = ∏ i : Fin n, ∑' q : ι, f i q := by
  induction n with
  | zero => exact ⟨Summable.of_finite, by simp⟩
  | succ m ih =>
    have hf_succ : ∀ i : Fin m, Summable (fun q ↦ ‖f i.succ q‖) := fun i ↦ hf i.succ
    obtain ⟨ih_norm, ih_eq⟩ := ih (fun i ↦ f i.succ) hf_succ
    let e : ι × (Fin m → ι) ≃ (Fin (m + 1) → ι) := Fin.insertNthEquiv (fun _ ↦ ι) 0
    have he_term : ∀ qr : ι × (Fin m → ι),
        (∏ i : Fin (m + 1), f i (e qr i)) = f 0 qr.1 * ∏ i : Fin m, f i.succ (qr.2 i) := by
      intro ⟨q, r⟩
      dsimp [e]
      rw [Fin.prod_univ_succ]
      simp only [Fin.insertNth_apply_same]
      congr 1
    have hpair_norm :
        Summable (fun qr : ι × (Fin m → ι) ↦ ‖∏ i : Fin (m + 1), f i (e qr i)‖) := by
      have hmul := (hf 0).mul_of_nonneg ih_norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      exact hmul.congr fun qr ↦ by rw [he_term qr, norm_mul]
    have hsum_norm : Summable (fun p : Fin (m + 1) → ι ↦ ‖∏ i : Fin (m + 1), f i (p i)‖) :=
      e.summable_iff.mp hpair_norm
    have htsum_eq :
        (∑' p : Fin (m + 1) → ι, ∏ i : Fin (m + 1), f i (p i)) =
        ∏ i : Fin (m + 1), ∑' q : ι, f i q := by
      rw [← e.tsum_eq]
      simp_rw [he_term]
      rw [← tsum_mul_tsum_of_summable_norm (hf 0) ih_norm, ih_eq, Fin.prod_univ_succ]
    exact ⟨hsum_norm, htsum_eq⟩

private lemma prod_univ_erase_eq_succAbove {m : ℕ} {M : Type*} [CommMonoid M]
    (i : Fin (m + 1)) (g : Fin (m + 1) → M) :
    (∏ j ∈ Finset.univ.erase i, g j) = ∏ j : Fin m, g (i.succAbove j) := by
  have herase : Finset.univ.erase i = Finset.univ.map (Fin.succAboveEmb i) := by
    have hu := Fin.univ_succAbove m i
    rw [hu, Finset.erase_cons]
  rw [herase, Finset.prod_map]
  rfl

/-- Infinite-series $n$-fold generating-function product rule (`eq:psi`). -/
theorem zetaGenFun_n_prod {n : ℕ} (hn : 1 ≤ n) {ι : Type*}
    (x a : Fin n → ι → ℂ) {z : ℂ}
    (hx0 : ∀ i p, x i p ≠ 0) (hx_ne : ∀ i p, x i p ≠ z)
    (hdisj : ∀ i j, i ≠ j → ∀ p q, x i p ≠ x j q)
    (hx_norm : ∀ i, Summable (fun p ↦ ‖a i p * (z / (x i p - z))‖))
    (hinner_norm : ∀ i p, ∀ j ≠ i, Summable (fun q ↦ ‖a j q * (x i p / (x j q - x i p))‖))
    (hprod_lhs : ∀ i : Fin n, Summable (fun p : Fin n → ι ↦
      (∏ j : Fin n, a j (p j)) * ((z / (x i (p i) - z)) *
        ∏ j ∈ Finset.univ.erase i, (x i (p i) / (x j (p j) - x i (p i)))))) :
    ∑ i : Fin n,
      zetaGenFun (x i)
        (fun p ↦ a i p * ∏ j ∈ Finset.univ.erase i, zetaGenFun (x j) (a j) (x i p)) z =
      ∏ i : Fin n, zetaGenFun (x i) (a i) z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [zetaGenFun_apply]
  have hlhs_i : ∀ i : Fin (m + 1),
      ∑' q : ι, a i q *
        (∏ j ∈ Finset.univ.erase i, ∑' r : ι, a j r * (x i q / (x j r - x i q))) *
        (z / (x i q - z)) =
      ∑' p : Fin (m + 1) → ι,
        (∏ j : Fin (m + 1), a j (p j)) * ((z / (x i (p i) - z)) *
          ∏ j ∈ Finset.univ.erase i, (x i (p i) / (x j (p j) - x i (p i)))) := by
    intro i
    let e : ι × (Fin m → ι) ≃ (Fin (m + 1) → ι) := Fin.insertNthEquiv (fun _ ↦ ι) i
    have he_sum : Summable (fun c : ι × (Fin m → ι) ↦
        (∏ j : Fin (m + 1), a j (e c j)) * ((z / (x i (e c i) - z)) *
          ∏ j ∈ Finset.univ.erase i, (x i (e c i) / (x j (e c j) - x i (e c i))))) :=
      e.summable_iff.mpr (hprod_lhs i)
    rw [← e.tsum_eq, he_sum.tsum_prod]
    refine tsum_congr fun q ↦ ?_
    have hpi := tsum_pi_prod_of_summable_norm
      (fun j : Fin m ↦ fun r : ι ↦ a (i.succAbove j) r * (x i q / (x (i.succAbove j) r - x i q)))
      (fun j ↦ hinner_norm i q (i.succAbove j) (Fin.succAbove_ne i j))
    rw [prod_univ_erase_eq_succAbove i, ← hpi.2]
    have hmul_sum :
        a i q * (∑' r : Fin m → ι, ∏ j : Fin m,
          a (i.succAbove j) (r j) * (x i q / (x (i.succAbove j) (r j) - x i q))) *
          (z / (x i q - z)) =
        ∑' r : Fin m → ι, (a i q * (z / (x i q - z))) *
          ∏ j : Fin m,
            a (i.succAbove j) (r j) * (x i q / (x (i.succAbove j) (r j) - x i q)) := by
      calc a i q * _ * (z / (x i q - z))
        _ = (a i q * (z / (x i q - z))) * _ := by ring
        _ = _ := (hpi.1.of_norm.tsum_mul_left _).symm
    rw [hmul_sum]
    refine tsum_congr fun r ↦ ?_
    dsimp [e]
    rw [Fin.insertNth_apply_same]
    have hprod_a : (∏ j : Fin (m + 1), a j (Fin.insertNth (α := fun _ ↦ ι) i q r j)) =
        a i q * ∏ j : Fin m, a (i.succAbove j) (r j) := by
      rw [Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same]
      congr 1
      exact Finset.prod_congr rfl fun j _ ↦ by rw [Fin.insertNth_apply_succAbove]
    have hprod_frac :
        (∏ j ∈ Finset.univ.erase i,
          x i q / (x j (Fin.insertNth (α := fun _ ↦ ι) i q r j) - x i q)) =
        ∏ j : Fin m, x i q / (x (i.succAbove j) (r j) - x i q) := by
      rw [prod_univ_erase_eq_succAbove i]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [Fin.insertNth_apply_succAbove]
    rw [hprod_a, hprod_frac, Finset.prod_mul_distrib]; ring
  simp_rw [hlhs_i]
  rw [← Summable.tsum_finsetSum fun i _ ↦ hprod_lhs i]
  have hrhs := tsum_pi_prod_of_summable_norm (fun j : Fin (m + 1) ↦ fun q : ι ↦
    a j q * (z / (x j q - z))) hx_norm
  rw [← hrhs.2]
  refine tsum_congr fun p ↦ ?_
  rw [← Finset.mul_sum, Finset.prod_mul_distrib]
  congr 1
  refine partial_fraction_sum_to_prod hn (fun i ↦ hx0 i (p i)) ?_ (fun i ↦ hx_ne i (p i))
  intro i j hij
  by_contra hne
  exact absurd hij (hdisj i j hne (p i) (p j))

/-- Infinite-series three-fold Dirichlet convolution theorem (`eq:3terms`). -/
theorem dirichletConv_tsum_three {ι₁ ι₂ ι₃ : Type*}
    (x a : ι₁ → ℂ) (y b : ι₂ → ℂ) (z c : ι₃ → ℂ) (N : ℕ)
    (hx0 : ∀ p, x p ≠ 0) (hy0 : ∀ q, y q ≠ 0) (hz0 : ∀ r, z r ≠ 0)
    (hxy : ∀ p q, x p ≠ y q) (hxz : ∀ p r, x p ≠ z r) (hyz : ∀ q r, y q ≠ z r)
    (hx_sum : ∀ k ∈ Finset.Icc 1 N, Summable (fun p ↦ a p / x p ^ k))
    (hy_sum : ∀ k ∈ Finset.Icc 1 N, Summable (fun q ↦ b q / y q ^ k))
    (hz_sum : ∀ k ∈ Finset.Icc 1 N, Summable (fun r ↦ c r / z r ^ k))
    (h12_sum : ∀ k ∈ Finset.Icc 1 N,
      Summable (fun p ↦ a p * zetaGenFun y b (x p) / x p ^ k) ∧
        Summable (fun q ↦ b q * zetaGenFun x a (y q) / y q ^ k))
    (hprod12 : ∀ m ∈ Finset.Icc 1 N, ∀ k ∈ Finset.Icc 1 (m - 1), Summable (fun pq : ι₁ × ι₂ ↦
      (a pq.1 / x pq.1 ^ k) * (b pq.2 / y pq.2 ^ (m - k))))
    (hpair12_y : ∀ m ∈ Finset.Icc 1 N, Summable (fun pq : ι₁ × ι₂ ↦
      a pq.1 * b pq.2 / (y pq.2 ^ (m - 1) * (x pq.1 - y pq.2))))
    (hpair12_x : ∀ m ∈ Finset.Icc 1 N, Summable (fun pq : ι₁ × ι₂ ↦
      a pq.1 * b pq.2 / (x pq.1 ^ (m - 1) * (x pq.1 - y pq.2))))
    (hprod31 : ∀ k ∈ Finset.Icc 1 N, Summable (fun rp : ι₃ × ι₁ ↦
      (c rp.1 / z rp.1 ^ k) * (a rp.2 * zetaGenFun y b (x rp.2) / x rp.2 ^ (N + 1 - k))))
    (hprod32 : ∀ k ∈ Finset.Icc 1 N, Summable (fun rq : ι₃ × ι₂ ↦
      (c rq.1 / z rq.1 ^ k) * (b rq.2 * zetaGenFun x a (y rq.2) / y rq.2 ^ (N + 1 - k))))
    (hpair31_x : Summable (fun rp : ι₃ × ι₁ ↦
      c rp.1 * (a rp.2 * zetaGenFun y b (x rp.2)) / (x rp.2 ^ N * (z rp.1 - x rp.2))))
    (hpair31_z : Summable (fun rp : ι₃ × ι₁ ↦
      c rp.1 * (a rp.2 * zetaGenFun y b (x rp.2)) / (z rp.1 ^ N * (z rp.1 - x rp.2))))
    (hpair32_y : Summable (fun rq : ι₃ × ι₂ ↦
      c rq.1 * (b rq.2 * zetaGenFun x a (y rq.2)) / (y rq.2 ^ N * (z rq.1 - y rq.2))))
    (hpair32_z : Summable (fun rq : ι₃ × ι₂ ↦
      c rq.1 * (b rq.2 * zetaGenFun x a (y rq.2)) / (z rq.1 ^ N * (z rq.1 - y rq.2))))
    (hx_gf_z : ∀ r, Summable (fun p ↦ a p * (z r / (x p - z r))))
    (hy_gf_z : ∀ r, Summable (fun q ↦ b q * (z r / (y q - z r))))
    (hprod12_gf1 : ∀ r, Summable (fun pq : ι₁ × ι₂ ↦
      a pq.1 * b pq.2 * ((z r / (y pq.2 - z r)) * (y pq.2 / (x pq.1 - y pq.2)))))
    (hprod12_gf2 : ∀ r, Summable (fun pq : ι₁ × ι₂ ↦
      a pq.1 * b pq.2 * ((z r / (x pq.1 - z r)) * (x pq.1 / (y pq.2 - x pq.1)))))
    (hprod12_gf_rhs : ∀ r, Summable (fun pq : ι₁ × ι₂ ↦
      (a pq.1 * (z r / (x pq.1 - z r))) * (b pq.2 * (z r / (y pq.2 - z r)))))
    (hs31 : Summable (fun r ↦
      c r * zetaGenFun x (fun p ↦ a p * zetaGenFun y b (x p)) (z r) / z r ^ (N + 1)))
    (hs32 : Summable (fun r ↦
      c r * zetaGenFun y (fun q ↦ b q * zetaGenFun x a (y q)) (z r) / z r ^ (N + 1))) :
    dirichletConv (dirichletSeries z c)
        (fun m ↦ if m = 0 then 0 else
          dirichletConv (dirichletSeries y b) (dirichletSeries x a) (m - 1)) N =
      dirichletSeries x (fun p ↦ a p * zetaGenFun y b (x p) * zetaGenFun z c (x p)) (N + 1) +
        dirichletSeries y (fun q ↦ b q * zetaGenFun x a (y q) * zetaGenFun z c (y q)) (N + 1) +
        dirichletSeries z (fun r ↦ c r * zetaGenFun x a (z r) * zetaGenFun y b (z r)) (N + 1) := by
  have h12_conv : ∀ m ∈ Finset.Icc 1 N,
      dirichletConv (dirichletSeries y b) (dirichletSeries x a) (m - 1) =
        dirichletSeries x (fun p ↦ a p * zetaGenFun y b (x p)) m +
          dirichletSeries y (fun q ↦ b q * zetaGenFun x a (y q)) m := fun m hm ↦ by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
    rw [dirichletConv_comm]
    have h2 := dirichletConv_tsum_two x a y b (m - 1) hx0 hy0 hxy
      (fun k hk ↦ hx_sum k (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hk).1, by have := (Finset.mem_Icc.mp hk).2; omega⟩))
      (fun k hk ↦ hy_sum k (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hk).1, by have := (Finset.mem_Icc.mp hk).2; omega⟩))
      (fun k hk ↦ by
        have hk' := Finset.mem_Icc.mp hk
        simpa [show m - 1 + 1 - k = m - k by omega] using hprod12 m hm k hk)
      (hpair12_y m hm) (hpair12_x m hm)
    simpa [Nat.sub_add_cancel hm1] using h2
  have hconv_eq :
      dirichletConv (dirichletSeries z c)
          (fun m ↦ if m = 0 then 0 else
            dirichletConv (dirichletSeries y b) (dirichletSeries x a) (m - 1)) N =
      dirichletConv (dirichletSeries z c)
          (dirichletSeries x (fun p ↦ a p * zetaGenFun y b (x p))) N +
        dirichletConv (dirichletSeries z c)
          (dirichletSeries y (fun q ↦ b q * zetaGenFun x a (y q))) N := by
    rw [dirichletConv_apply (dirichletSeries z c), dirichletConv_apply (dirichletSeries z c),
      dirichletConv_apply (dirichletSeries z c), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hm : N + 1 - k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [ite_eq_right (by omega : N + 1 - k ≠ 0), h12_conv (N + 1 - k) hm, mul_add]
  have h31 := dirichletConv_tsum_two z c x (fun p ↦ a p * zetaGenFun y b (x p)) N hz0 hx0
    (fun r p ↦ (hxz p r).symm) hz_sum (fun k hk ↦ (h12_sum k hk).1)
    hprod31 hpair31_x hpair31_z
  have h32 := dirichletConv_tsum_two z c y (fun q ↦ b q * zetaGenFun x a (y q)) N hz0 hy0
    (fun r q ↦ (hyz q r).symm) hz_sum (fun k hk ↦ (h12_sum k hk).2)
    hprod32 hpair32_y hpair32_z
  have hcomp_z : ∀ r,
      zetaGenFun x (fun p ↦ a p * zetaGenFun y b (x p)) (z r) +
        zetaGenFun y (fun q ↦ b q * zetaGenFun x a (y q)) (z r) =
        zetaGenFun x a (z r) * zetaGenFun y b (z r) := fun r ↦
    zetaGenFun_sum_prod x a y b (fun p ↦ hxz p r) (fun q ↦ hyz q r) hxy
      (hx_gf_z r) (hy_gf_z r) (hprod12_gf1 r) (hprod12_gf2 r) (hprod12_gf_rhs r)
  have hcomp :
      dirichletSeries z
          (fun r ↦ c r * zetaGenFun x (fun p ↦ a p * zetaGenFun y b (x p)) (z r)) (N + 1) +
        dirichletSeries z
          (fun r ↦ c r * zetaGenFun y (fun q ↦ b q * zetaGenFun x a (y q)) (z r)) (N + 1) =
      dirichletSeries z (fun r ↦ c r * zetaGenFun x a (z r) * zetaGenFun y b (z r)) (N + 1) := by
    simp only [dirichletSeries_apply, ← hs31.tsum_add hs32]
    refine tsum_congr fun r ↦ ?_
    rw [← add_div, ← mul_add, hcomp_z r, mul_assoc]
  rw [hconv_eq, h31, h32, add_add_add_comm, hcomp, add_comm]

/-- Infinite-series $n$-fold Dirichlet convolution theorem (`main_theorem`). -/
theorem iteratedDirichletConv_tsum {n : ℕ} (hn : 2 ≤ n) {ι : Type*}
    (x a : Fin n → ι → ℂ) (N : ℕ)
    (hx0 : ∀ i p, x i p ≠ 0)
    (hdisj : ∀ i j, i ≠ j → ∀ p q, x i p ≠ x j q)
    (hx_norm : ∀ i, ∀ k ∈ Finset.Icc 1 N, Summable (fun p ↦ ‖a i p / x i p ^ k‖))
    (hinner_norm : ∀ i p, ∀ j ≠ i, Summable (fun q ↦ ‖a j q * (x i p / (x j q - x i p))‖))
    (hprod_rhs : ∀ i : Fin n, Summable (fun p : Fin n → ι ↦
      a i (p i) *
        (∏ j ∈ Finset.univ.erase i, a j (p j) * (x i (p i) / (x j (p j) - x i (p i)))) /
        x i (p i) ^ (N + 1))) :
    iteratedDirichletConv n (fun i ↦ dirichletSeries (x i) (a i)) N =
      ∑ i : Fin n,
        dirichletSeries (x i)
          (fun p ↦ a i p * ∏ j ∈ Finset.univ.erase i, zetaGenFun (x j) (a j) (x i p)) (N + 1) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [iteratedDirichletConv_apply, dirichletSeries_apply, zetaGenFun_apply]
  have hk_prod : ∀ k ∈ convIndexSet (m + 1) N,
      Summable (fun p : Fin (m + 1) → ι ↦ ∏ i : Fin (m + 1), a i (p i) / x i (p i) ^ k i) ∧
        (∏ i : Fin (m + 1), ∑' q : ι, a i q / x i q ^ k i) =
          ∑' p : Fin (m + 1) → ι, ∏ i : Fin (m + 1), a i (p i) / x i (p i) ^ k i := by
    intro k hk
    rw [mem_convIndexSet] at hk
    have hpi := tsum_pi_prod_of_summable_norm (fun i q ↦ a i q / x i q ^ k i)
      fun i ↦ hx_norm i (k i) (Finset.mem_Icc.mpr (hk.1 i))
    exact ⟨hpi.1.of_norm, hpi.2.symm⟩
  have hlhs_expand :
      ∑ k ∈ convIndexSet (m + 1) N, ∏ i : Fin (m + 1), ∑' q : ι, a i q / x i q ^ k i =
      ∑ k ∈ convIndexSet (m + 1) N, ∑' p : Fin (m + 1) → ι,
        ∏ i : Fin (m + 1), a i (p i) / x i (p i) ^ k i :=
    Finset.sum_congr rfl fun k hk ↦ (hk_prod k hk).2
  rw [hlhs_expand, ← Summable.tsum_finsetSum fun k hk ↦ (hk_prod k hk).1]
  have hpointwise : ∀ p : Fin (m + 1) → ι,
      (∑ k ∈ convIndexSet (m + 1) N, ∏ i : Fin (m + 1), a i (p i) / x i (p i) ^ k i) =
      ∑ i : Fin (m + 1),
        a i (p i) *
          (∏ j ∈ Finset.univ.erase i, a j (p j) * (x i (p i) / (x j (p j) - x i (p i)))) /
          x i (p i) ^ (N + 1) := fun p ↦ by
    simpa [iteratedDirichletConv_apply, dirichletFiniteSum_apply, zetaGenFunFinite_apply] using
      iteratedDirichletConv_finite hn (fun i ↦ ({p i} : Finset ι)) x a N
        (fun i q hq ↦ by rw [Finset.mem_singleton] at hq; rw [hq]; exact hx0 i (p i))
        (fun i j hij q hq r hr ↦ by
          rw [Finset.mem_singleton] at hq hr; rw [hq, hr]; exact hdisj i j hij (p i) (p j))
  simp_rw [hpointwise]
  rw [Summable.tsum_finsetSum fun i _ ↦ hprod_rhs i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let e : ι × (Fin m → ι) ≃ (Fin (m + 1) → ι) := Fin.insertNthEquiv (fun _ ↦ ι) i
  have he_sum : Summable (fun c : ι × (Fin m → ι) ↦
      a i (e c i) * (∏ j ∈ Finset.univ.erase i,
        a j (e c j) * (x i (e c i) / (x j (e c j) - x i (e c i)))) / x i (e c i) ^ (N + 1)) :=
    e.summable_iff.mpr (hprod_rhs i)
  rw [← e.tsum_eq, he_sum.tsum_prod]
  refine tsum_congr fun q ↦ ?_
  have hpi := tsum_pi_prod_of_summable_norm
    (fun j : Fin m ↦ fun r : ι ↦ a (i.succAbove j) r * (x i q / (x (i.succAbove j) r - x i q)))
    (fun j ↦ hinner_norm i q (i.succAbove j) (Fin.succAbove_ne i j))
  rw [prod_univ_erase_eq_succAbove i, ← hpi.2]
  calc ∑' r : Fin m → ι,
        a i (e (q, r) i) * (∏ j ∈ Finset.univ.erase i,
          a j (e (q, r) j) * (x i (e (q, r) i) / (x j (e (q, r) j) - x i (e (q, r) i)))) /
        x i (e (q, r) i) ^ (N + 1)
    _ = ∑' r : Fin m → ι, (a i q / x i q ^ (N + 1)) *
          ∏ j : Fin m,
            a (i.succAbove j) (r j) * (x i q / (x (i.succAbove j) (r j) - x i q)) := by
        refine tsum_congr fun r ↦ ?_
        dsimp [e]
        rw [Fin.insertNth_apply_same, prod_univ_erase_eq_succAbove i]
        have hpr :
            (∏ j : Fin m, a (i.succAbove j) (Fin.insertNth (α := fun _ ↦ ι) i q r
                (i.succAbove j)) *
              (x i q / (x (i.succAbove j) (Fin.insertNth (α := fun _ ↦ ι) i q r
                (i.succAbove j)) - x i q))) =
            ∏ j : Fin m, a (i.succAbove j) (r j) *
              (x i q / (x (i.succAbove j) (r j) - x i q)) :=
          Finset.prod_congr rfl fun j _ ↦ by rw [Fin.insertNth_apply_succAbove]
        rw [hpr]; ring
    _ = (a i q / x i q ^ (N + 1)) *
          ∑' r : Fin m → ι, ∏ j : Fin m,
            a (i.succAbove j) (r j) * (x i q / (x (i.succAbove j) (r j) - x i q)) :=
        hpi.1.of_norm.tsum_mul_left _
    _ = _ := by ring

end Papers.arxiv_2107_06457

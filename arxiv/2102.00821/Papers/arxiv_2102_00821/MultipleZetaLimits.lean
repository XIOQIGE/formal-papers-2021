module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roudy El Haddad, "Multiple Sums and
   Partition Identities", arXiv:2102.00821, https://arxiv.org/abs/2102.00821, DOI:
   https://doi.org/10.7546/nntdm.2022.28.2.200-233. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.Basic
public import PaperLib.NumberTheory.MultipleZeta.FiniteBernoulli
public import PaperLib.NumberTheory.MultipleZeta.HarmonicRegularization
public import PaperLib.NumberTheory.MultipleZeta.MultipleHarmonic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2102_00821.Defs

import PaperLib.NumberTheory.Harmonic.OddHarmonic
import PaperLib.NumberTheory.MultipleZeta.EvenTwoProduct
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Multiple Harmonic Partial-Sum Bridges and Infinite-Weight Limits

This module establishes the bridges between `MultipleZeta.intervalMultipleHarmonicSum`,
`MultipleZeta.multipleHarmonic`, `MultipleZeta.mzv`, `MultipleZeta.multipleZeta`, and
`symmMultipleSum`, together with the finite and infinite MZV sum-product identities and limits
from Section 4.3 (`` and ``) of Roudy El Haddad,
*Multiple Sums and Partition Identities* (`arXiv:2102.00821v1`), all proved unconditionally under
standard Lean axioms.

## Main declarations

- **Partial-sum and convergence bridges**:
  `intervalMultipleHarmonicSum_replicate_eq_symmMultipleSum`,
  `multipleHarmonic_replicate_eq_symmMultipleSum`, `mzv_replicate_eq_multipleZeta`,
  `tendsto_intervalMultipleHarmonicSum_replicate`, `tendsto_sum_Icc_one_div_pow`.
- **Section 4.3 MZV corollaries**: `zeta_sum_finite`, `zeta_sum_infinite`,
  `limit_zeta_sum_finite`, `limit_zeta_sum_infinite`.

## Source correspondence

Source file: `Multiple_Sums_Arxiv.tex` (`arXiv:2102.00821v1`),
Section 4.3 (`lines 1164–1192`):

- ``: `zeta_sum_finite`, `zeta_sum_infinite`.
- ``: `limit_zeta_sum_finite`, `limit_zeta_sum_infinite`.

## Formalization Notes

None in the results formalized in this module. Note that `limit_zeta_sum_finite` makes explicit the
tacit nondegeneracy condition `1 ≤ n` ensuring the $N = 1$ Euler-type factor $(1 + 1 / 1^p) = 2$
appears in $\prod_{N=1}^n (1 + N^{-p})$.
-/

public section

namespace Papers.arxiv_2102_00821

open Filter Finset MultipleZeta
open scoped Nat Topology

/-! ### Partial sum and convergence bridges -/

private lemma sum_finStrictAnti_eq_symmMultipleSum (n m p : ℕ) :
    (∑ u : {u : Fin m → Fin n // StrictAnti u},
        ∏ i : Fin m, 1 / (((u.1 i : ℕ) + 1 : ℝ) ^ p)) =
      symmMultipleSum m 1 n (fun N ↦ (1 : ℝ) / (N : ℝ) ^ p) := by
  rw [symmMultipleSum_eq_sum_strictMono]
  let e : {u : Fin m → Fin n // StrictAnti u} ≃
      {N : Fin m → ℕ // StrictMono N ∧ ∀ i, 1 ≤ N i ∧ N i ≤ n} :=
    { toFun := fun u ↦
        ⟨fun i ↦ (u.1 i.rev : ℕ) + 1,
          fun _ _ hij ↦ Nat.add_lt_add_right (u.2 (Fin.rev_lt_rev.mpr hij)) 1,
          fun i ↦ ⟨Nat.le_add_left 1 _, (u.1 i.rev).2⟩⟩
      invFun := fun N ↦
        ⟨fun i ↦ ⟨N.1 i.rev - 1, by
            have h1 := (N.2.2 i.rev).1
            have h2 := (N.2.2 i.rev).2
            omega⟩,
          fun i j hij ↦ Fin.mk_lt_mk.mpr (by
            have hlt := N.2.1 (Fin.rev_lt_rev.mpr hij)
            have h1 := (N.2.2 i.rev).1
            have h2 := (N.2.2 j.rev).1
            omega)⟩
      left_inv := fun u ↦ Subtype.ext (funext fun i ↦ Fin.ext (by simp))
      right_inv := fun N ↦ Subtype.ext (funext fun i ↦ by
        dsimp only
        rw [Fin.rev_rev]
        exact Nat.sub_add_cancel (N.2.2 i).1) }
  rw [← Fintype.sum_equiv e _ (fun N ↦ ∏ i : Fin m, (1 : ℝ) / (N.1 i : ℝ) ^ p) fun u ↦ ?_]
  refine Fintype.prod_equiv Fin.revPerm _ _ fun i ↦ ?_
  simp [e, Fin.revPerm_apply]

/-- Equivalence between `MultipleZeta.intervalMultipleHarmonicSum ℝ 0 (n + 1)` on a constant
exponent list `{p}^m` and `symmMultipleSum m 1 n (fun N ↦ 1 / (N : ℝ) ^ p)`. -/
theorem intervalMultipleHarmonicSum_replicate_eq_symmMultipleSum (n m p : ℕ) :
    MultipleZeta.intervalMultipleHarmonicSum ℝ 0 (n + 1) (List.replicate m p) =
      symmMultipleSum m 1 n (fun N ↦ (1 : ℝ) / (N : ℝ) ^ p) := by
  rw [intervalMultipleHarmonicSum_zero_succ_eq_sum_finStrictAnti]
  have hlen : (List.replicate m p).reverse.length = m := by simp
  let e : {u : Fin (List.replicate m p).reverse.length → Fin n // StrictAnti u} ≃
      {u : Fin m → Fin n // StrictAnti u} :=
    { toFun := fun u ↦ ⟨fun i ↦ u.1 (i.cast hlen.symm), fun _ _ hij ↦ u.2 hij⟩
      invFun := fun u ↦ ⟨fun i ↦ u.1 (i.cast hlen), fun _ _ hij ↦ u.2 hij⟩
      left_inv := fun u ↦ Subtype.ext (funext fun i ↦ by simp)
      right_inv := fun u ↦ Subtype.ext (funext fun i ↦ by simp) }
  rw [← sum_finStrictAnti_eq_symmMultipleSum]
  refine Fintype.sum_equiv e _ _ fun u ↦ ?_
  refine Fintype.prod_equiv (finCongr hlen) _ _ fun i ↦ ?_
  simp [e]

/-- Equivalence between `MultipleZeta.multipleHarmonic n` on a constant positive signed-index
block `{s}^m` and `symmMultipleSum m 1 n (fun N ↦ 1 / (N : ℝ) ^ s.val)`. -/
theorem multipleHarmonic_replicate_eq_symmMultipleSum (n m : ℕ) (s : ℕ+) :
    MultipleZeta.multipleHarmonic n (List.replicate m (MultipleZeta.SignedIndex.pos s)) =
      symmMultipleSum m 1 n (fun N ↦ (1 : ℝ) / (N : ℝ) ^ s.val) := by
  rw [multipleHarmonic_def]
  have hlen : (List.replicate m (SignedIndex.pos s)).length = m := List.length_replicate
  let e : {k : Fin (List.replicate m (SignedIndex.pos s)).length → Fin n // StrictAnti k} ≃
      {u : Fin m → Fin n // StrictAnti u} :=
    { toFun := fun k ↦ ⟨fun i ↦ k.1 (i.cast hlen.symm), fun _ _ hij ↦ k.2 hij⟩
      invFun := fun u ↦ ⟨fun i ↦ u.1 (i.cast hlen), fun _ _ hij ↦ u.2 hij⟩
      left_inv := fun k ↦ Subtype.ext (funext fun i ↦ by simp)
      right_inv := fun u ↦ Subtype.ext (funext fun i ↦ by simp) }
  rw [← sum_finStrictAnti_eq_symmMultipleSum]
  refine Fintype.sum_equiv e _ _ fun k ↦ ?_
  refine Fintype.prod_equiv (finCongr hlen) _ _ fun i ↦ ?_
  simp [e]

/-- On constant lists `{p}^m`, the ascending multiple zeta value `MultipleZeta.mzv` equals
`MultipleZeta.multipleZeta`. -/
theorem mzv_replicate_eq_multipleZeta (m p : ℕ) :
    MultipleZeta.mzv (List.replicate m p) = MultipleZeta.multipleZeta (List.replicate m p) := by
  rw [mzv_def, List.reverse_replicate]

/-- Convergence of the finite partial sums `intervalMultipleHarmonicSum ℝ 0 (n + 1)` on the
constant exponent block `{p}^m` (`2 ≤ p`) to `MultipleZeta.multipleZeta (List.replicate m p)`. -/
theorem tendsto_intervalMultipleHarmonicSum_replicate (m : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    Tendsto
      (fun n : ℕ ↦ MultipleZeta.intervalMultipleHarmonicSum ℝ 0 (n + 1) (List.replicate m p))
      atTop (𝓝 (MultipleZeta.multipleZeta (List.replicate m p))) := by
  have hk : ∀ c ∈ List.replicate m p, 1 ≤ c := fun c hc ↦ by
    rw [List.eq_of_mem_replicate hc]; omega
  have hlast : ∀ hne : List.replicate m p ≠ [], 2 ≤ (List.replicate m p).getLast hne :=
    fun hne ↦ by rw [List.eq_of_mem_replicate (List.getLast_mem hne)]; exact hp
  have h := (tendsto_add_atTop_iff_nat 1).mpr
    (MultipleZeta.tendsto_intervalMultipleHarmonicSum_mzv hk hlast)
  rwa [mzv_replicate_eq_multipleZeta] at h

/-- Convergence of the finite partial power-reciprocal sums $\sum_{N=1}^n N^{-k}$ (`2 ≤ k`) to
$\mathrm{Re}\,\zeta(k)$. -/
theorem tendsto_sum_Icc_one_div_pow {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ ↦ ∑ N ∈ Finset.Icc 1 n, (1 : ℝ) / (N : ℝ) ^ k)
      atTop (𝓝 (riemannZeta (k : ℂ)).re) := by
  have ht := (Harmonic.hasSum_one_div_nat_add_one_pow hk).tendsto_sum_nat
  refine ht.congr fun n ↦ ?_
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.cast_add, Nat.cast_one, add_comm 1 (j : ℝ)]

/-! ### Finite and infinite MZV sum-product identities and limits -/

/-- Finite MZV sum-product identity: summing partial MZV blocks $\zeta_n(\{p\}^m)$ over
$0 \le m \le n$ equals $\prod_{N=1}^n (1 + N^{-p})$. -/
theorem zeta_sum_finite (n p : ℕ) :
    ∑ m ∈ Finset.range (n + 1),
        MultipleZeta.intervalMultipleHarmonicSum ℝ 0 (n + 1) (List.replicate m p) =
      ∏ N ∈ Finset.Icc 1 n, (1 + 1 / (N : ℝ) ^ p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ'
      (fun m ↦ intervalMultipleHarmonicSum ℝ 0 (n + 2) (List.replicate m p)) (n + 1),
      List.replicate_zero, intervalMultipleHarmonicSum_nil]
    have hstep :
        (∑ m ∈ Finset.range (n + 1),
            intervalMultipleHarmonicSum ℝ 0 (n + 2) (List.replicate (m + 1) p)) =
          (∑ m ∈ Finset.range (n + 1),
              intervalMultipleHarmonicSum ℝ 0 (n + 1) (List.replicate (m + 1) p)) +
            (∑ m ∈ Finset.range (n + 1),
              intervalMultipleHarmonicSum ℝ 0 (n + 1) (List.replicate m p)) *
              ((n + 1 : ℝ) ^ p)⁻¹ := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [List.replicate_succ',
        intervalMultipleHarmonicSum_succ_append_singleton ℝ (Nat.succ_pos n)]
      push_cast; rfl
    have hhead :
        (∑ m ∈ Finset.range (n + 1),
            intervalMultipleHarmonicSum ℝ 0 (n + 1) (List.replicate (m + 1) p)) + 1 =
          ∑ m ∈ Finset.range (n + 1),
            intervalMultipleHarmonicSum ℝ 0 (n + 1) (List.replicate m p) := by
      have hvanish :
          intervalMultipleHarmonicSum ℝ 0 (n + 1) (List.replicate (n + 1) p) = 0 := by
        refine intervalMultipleHarmonicSum_of_card_lt ℝ ?_
        rw [Nat.card_Ioo, List.length_replicate]
        omega
      rw [Finset.sum_range_succ, hvanish, add_zero]
      symm
      rw [Finset.sum_range_succ'
        (fun m ↦ intervalMultipleHarmonicSum ℝ 0 (n + 1) (List.replicate m p)) n,
        List.replicate_zero, intervalMultipleHarmonicSum_nil]
    have hprod :
        ∏ N ∈ Finset.Icc 1 (n + 1), (1 + 1 / (N : ℝ) ^ p) =
          (∏ N ∈ Finset.Icc 1 n, (1 + 1 / (N : ℝ) ^ p)) *
            (1 + 1 / ((n + 1 : ℕ) : ℝ) ^ p) := by
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have hsum_eq :
        (∑ m ∈ Finset.range (n + 1),
            intervalMultipleHarmonicSum ℝ 0 (n + 2) (List.replicate (m + 1) p)) + 1 =
          (∏ N ∈ Finset.Icc 1 n, (1 + 1 / (N : ℝ) ^ p)) *
            (1 + ((n + 1 : ℝ) ^ p)⁻¹) := by
      rw [hstep, add_right_comm _ _ (1 : ℝ), hhead, ih]
      ring
    rw [hsum_eq, hprod]
    push_cast
    rw [one_div]

private lemma summable_pi_pow_div_two_mul_add_one_factorial :
    Summable (fun m : ℕ ↦ Real.pi ^ (2 * m) / ((2 * m + 1)! : ℝ)) := by
  have hbase : Summable (fun m : ℕ ↦ (Real.pi ^ 2) ^ m / (m ! : ℝ)) :=
    Real.summable_pow_div_factorial (Real.pi ^ 2)
  refine hbase.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
  rw [← pow_mul]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  exact_mod_cast Nat.factorial_le (by omega : m ≤ 2 * m + 1)

private lemma intervalMultipleHarmonicSum_replicate_nonneg (n m p : ℕ) :
    0 ≤ MultipleZeta.intervalMultipleHarmonicSum ℝ 0 (n + 1) (List.replicate m p) := by
  rw [intervalMultipleHarmonicSum_zero_succ_eq_sum_finStrictAnti]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity

private lemma intervalMultipleHarmonicSum_replicate_le_two {p : ℕ} (hp : 2 ≤ p) (n m : ℕ) :
    MultipleZeta.intervalMultipleHarmonicSum ℝ 0 (n + 1) (List.replicate m p) ≤
      MultipleZeta.intervalMultipleHarmonicSum ℝ 0 (n + 1) (List.replicate m 2) := by
  rw [intervalMultipleHarmonicSum_zero_succ_eq_sum_finStrictAnti,
    intervalMultipleHarmonicSum_zero_succ_eq_sum_finStrictAnti]
  have hlen : (List.replicate m p).reverse.length = (List.replicate m 2).reverse.length := by simp
  let e : {u : Fin (List.replicate m p).reverse.length → Fin n // StrictAnti u} ≃
      {u : Fin (List.replicate m 2).reverse.length → Fin n // StrictAnti u} :=
    { toFun := fun u ↦ ⟨fun i ↦ u.1 (i.cast hlen.symm), fun _ _ hij ↦ u.2 hij⟩
      invFun := fun u ↦ ⟨fun i ↦ u.1 (i.cast hlen), fun _ _ hij ↦ u.2 hij⟩
      left_inv := fun u ↦ Subtype.ext (funext fun i ↦ by simp)
      right_inv := fun u ↦ Subtype.ext (funext fun i ↦ by simp) }
  rw [← Fintype.sum_equiv e _ _ fun u ↦ rfl]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  rw [← Fintype.prod_equiv (finCongr hlen) _ _ fun i ↦ rfl]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
  have hcast : ((finCongr hlen) i).cast hlen.symm = i := by ext; rfl
  have hu_eq : (e u).1 ((finCongr hlen) i) = u.1 i := by dsimp [e]; rw [hcast]
  rw [hu_eq]
  simp only [Fin.getElem_fin, List.getElem_reverse, List.getElem_replicate]
  have hbase : (1 : ℝ) ≤ ((u.1 i : ℕ) : ℝ) + 1 := by
    exact_mod_cast Nat.le_add_left 1 _
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hbase hp)

private lemma intervalMultipleHarmonicSum_replicate_two_le_zeta (n m : ℕ) :
    MultipleZeta.intervalMultipleHarmonicSum ℝ 0 (n + 1) (List.replicate m 2) ≤
      MultipleZeta.multipleZeta (List.replicate m 2) := by
  have hmono : Monotone (fun k : ℕ ↦
      MultipleZeta.intervalMultipleHarmonicSum ℝ 0 (k + 1) (List.replicate m 2)) := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    cases m with
    | zero => simp
    | succ m =>
      rw [List.replicate_succ',
        intervalMultipleHarmonicSum_succ_append_singleton ℝ (Nat.succ_pos k)]
      exact le_add_of_nonneg_right (mul_nonneg (intervalMultipleHarmonicSum_replicate_nonneg k m 2)
        (by positivity))
  exact ge_of_tendsto (tendsto_intervalMultipleHarmonicSum_replicate m le_rfl)
    (eventually_atTop.mpr ⟨n, fun k hk ↦ hmono hk⟩)

/-- Infinite MZV sum-product identity for `p ≥ 2`: `multipleZeta (List.replicate m p)` is
summable in `m`, `1 + 1 / (k + 1)^p` is multipliable in `k`, and the series sum equals the
infinite product `∏' k, (1 + 1 / (k + 1)^p)`. -/
theorem zeta_sum_infinite {p : ℕ} (hp : 2 ≤ p) :
    Summable (fun m : ℕ ↦ MultipleZeta.multipleZeta (List.replicate m p)) ∧
      Multipliable (fun k : ℕ ↦ 1 + 1 / ((k + 1 : ℕ) : ℝ) ^ p) ∧
      HasSum (fun m : ℕ ↦ MultipleZeta.multipleZeta (List.replicate m p))
        (∏' k : ℕ, (1 + 1 / ((k + 1 : ℕ) : ℝ) ^ p)) := by
  have hdom : Summable (fun m : ℕ ↦ MultipleZeta.multipleZeta (List.replicate m 2)) := by
    simp_rw [multipleZeta_replicate_two]
    exact summable_pi_pow_div_two_mul_add_one_factorial
  have hle_dom : ∀ n m : ℕ,
      MultipleZeta.intervalMultipleHarmonicSum ℝ 0 (n + 1) (List.replicate m p) ≤
        MultipleZeta.multipleZeta (List.replicate m 2) := fun n m ↦
    (intervalMultipleHarmonicSum_replicate_le_two hp n m).trans
      (intervalMultipleHarmonicSum_replicate_two_le_zeta n m)
  have hzeta_bounds : ∀ m : ℕ,
      0 ≤ MultipleZeta.multipleZeta (List.replicate m p) ∧
        MultipleZeta.multipleZeta (List.replicate m p) ≤
          MultipleZeta.multipleZeta (List.replicate m 2) := fun m ↦
    ⟨ge_of_tendsto' (tendsto_intervalMultipleHarmonicSum_replicate m hp)
        fun n ↦ intervalMultipleHarmonicSum_replicate_nonneg n m p,
      le_of_tendsto' (tendsto_intervalMultipleHarmonicSum_replicate m hp) (fun n ↦ hle_dom n m)⟩
  have hsum_zeta : Summable (fun m : ℕ ↦ MultipleZeta.multipleZeta (List.replicate m p)) :=
    hdom.of_nonneg_of_le (fun m ↦ (hzeta_bounds m).1) (fun m ↦ (hzeta_bounds m).2)
  have hsum_inv : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ p) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by omega : 1 < p))).congr
      fun k ↦ by simp [one_div]
  have hmult : Multipliable (fun k : ℕ ↦ 1 + 1 / ((k + 1 : ℕ) : ℝ) ^ p) :=
    Real.multipliable_one_add_of_summable hsum_inv
  have htannery : Tendsto
      (fun n : ℕ ↦
        ∑' m : ℕ, MultipleZeta.intervalMultipleHarmonicSum ℝ 0 (n + 1) (List.replicate m p))
      atTop (𝓝 (∑' m : ℕ, MultipleZeta.multipleZeta (List.replicate m p))) := by
    refine tendsto_tsum_of_dominated_convergence hdom
      (fun m ↦ tendsto_intervalMultipleHarmonicSum_replicate m hp) ?_
    filter_upwards with n m
    rw [Real.norm_eq_abs, abs_of_nonneg (intervalMultipleHarmonicSum_replicate_nonneg n m p)]
    exact hle_dom n m
  have htsum_fin : ∀ n : ℕ,
      (∑' m : ℕ, MultipleZeta.intervalMultipleHarmonicSum ℝ 0 (n + 1) (List.replicate m p)) =
        ∏ k ∈ Finset.range n, (1 + 1 / ((k + 1 : ℕ) : ℝ) ^ p) := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · rw [zeta_sum_finite, ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range,
        Nat.add_sub_cancel]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [add_comm 1 k]
    · intro m hm
      have hlt : n < m := Nat.lt_of_not_ge fun hle ↦ hm (Finset.mem_range.mpr (by omega))
      refine intervalMultipleHarmonicSum_of_card_lt ℝ ?_
      rw [Nat.card_Ioo, List.length_replicate]
      omega
  have hval := tendsto_nhds_unique (htannery.congr htsum_fin) hmult.tendsto_prod_tprod_nat
  exact ⟨hsum_zeta, hmult, hval ▸ hsum_zeta.hasSum⟩

/-- Finite MZV limit: for any `1 ≤ n`, the finite sum $\sum_{m=0}^n \zeta_n(\{p\}^m)$
converges to `2` as `p → ∞`. -/
theorem limit_zeta_sum_finite {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun p : ℕ ↦ ∑ m ∈ Finset.range (n + 1),
        MultipleZeta.intervalMultipleHarmonicSum ℝ 0 (n + 1) (List.replicate m p))
      atTop (𝓝 2) := by
  simp_rw [zeta_sum_finite]
  have hins : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
  simp_rw [hins, Finset.prod_insert hnot1]
  have hfirst : ∀ p : ℕ, (1 + 1 / ((1 : ℕ) : ℝ) ^ p) = 2 := fun p ↦ by norm_num
  simp_rw [hfirst]
  have htail : Tendsto (fun p : ℕ ↦ ∏ N ∈ Finset.Icc 2 n, (1 + 1 / (N : ℝ) ^ p))
      atTop (𝓝 1) := by
    have h1 : (1 : ℝ) = ∏ _N ∈ Finset.Icc 2 n, (1 : ℝ) := by simp
    conv_rhs => rw [h1]
    refine tendsto_finsetProd _ fun N hN ↦ ?_
    have hN2 : 2 ≤ N := (Finset.mem_Icc.mp hN).1
    have hlt : 1 / (N : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hN2)
    have hpow : Tendsto (fun p : ℕ ↦ (1 / (N : ℝ)) ^ p) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt
    have hpow' : Tendsto (fun p : ℕ ↦ 1 + 1 / (N : ℝ) ^ p) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (hpow.congr fun p ↦ by rw [one_div, inv_pow, ← one_div])
    simpa only [add_zero] using hpow'
  simpa using tendsto_const_nhds.mul htail

/-- Infinite MZV limit: $\sum_{m=0}^\infty \zeta(\{p\}^m)$ converges to `2` as `p → ∞`. -/
theorem limit_zeta_sum_infinite :
    Tendsto (fun p : ℕ ↦ ∑' m : ℕ, MultipleZeta.multipleZeta (List.replicate m p))
      atTop (𝓝 2) := by
  have heq : ∀ᶠ p in atTop,
      (∑' m : ℕ, MultipleZeta.multipleZeta (List.replicate m p)) =
        2 * ∏' k : ℕ, (1 + 1 / ((k + 2 : ℕ) : ℝ) ^ p) := by
    filter_upwards [eventually_ge_atTop 2] with p hp
    obtain ⟨_, _, hhas⟩ := zeta_sum_infinite hp
    have hsum_tail : Summable (fun k : ℕ ↦ 1 / ((k + 2 : ℕ) : ℝ) ^ p) :=
      ((summable_nat_add_iff 2).mpr (Real.summable_nat_pow_inv.mpr (by omega : 1 < p))).congr
        fun k ↦ by simp [one_div]
    have hmult_tail : Multipliable (fun k : ℕ ↦ 1 + 1 / ((k + 1 + 1 : ℕ) : ℝ) ^ p) :=
      (Real.multipliable_one_add_of_summable hsum_tail).congr fun k ↦ by
        simp [Nat.add_assoc]
    rw [hhas.tsum_eq, tprod_eq_zero_mul' hmult_tail]
    have h0 : (1 + 1 / ((0 + 1 : ℕ) : ℝ) ^ p) = 2 := by norm_num
    rw [h0]
  rw [tendsto_congr' heq]
  have htail : Tendsto (fun p : ℕ ↦ ∏' k : ℕ, (1 + 1 / ((k + 2 : ℕ) : ℝ) ^ p))
      atTop (𝓝 1) := by
    set C : ℝ := ∑' k : ℕ, 1 / ((k + 2 : ℕ) : ℝ) ^ 2
    have hC_sum : Summable (fun k : ℕ ↦ 1 / ((k + 2 : ℕ) : ℝ) ^ 2) :=
      ((summable_nat_add_iff 2).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).congr
        fun k ↦ by simp [one_div]
    have hlower : ∀ᶠ p in atTop, (1 : ℝ) ≤ ∏' k : ℕ, (1 + 1 / ((k + 2 : ℕ) : ℝ) ^ p) := by
      filter_upwards [eventually_ge_atTop 2] with p hp
      have hsum_p : Summable (fun k : ℕ ↦ 1 / ((k + 2 : ℕ) : ℝ) ^ p) :=
        ((summable_nat_add_iff 2).mpr
          (Real.summable_nat_pow_inv.mpr (by omega : 1 < p))).congr fun k ↦ by simp [one_div]
      have hmult_p : Multipliable (fun k : ℕ ↦ 1 + 1 / ((k + 2 : ℕ) : ℝ) ^ p) :=
        Real.multipliable_one_add_of_summable hsum_p
      refine ge_of_tendsto' hmult_p.tendsto_prod_tprod_nat fun N ↦ ?_
      refine Finset.prod_induction _ (fun x ↦ (1 : ℝ) ≤ x)
        (fun a b ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun k _ ↦ ?_
      linarith [show (0 : ℝ) ≤ 1 / ((k + 2 : ℕ) : ℝ) ^ p by positivity]
    have hupper : ∀ᶠ p in atTop,
        (∏' k : ℕ, (1 + 1 / ((k + 2 : ℕ) : ℝ) ^ p)) ≤
          Real.exp ((1 / (2 : ℝ) ^ (p - 2)) * C) := by
      filter_upwards [eventually_ge_atTop 2] with p hp
      have hsum_p : Summable (fun k : ℕ ↦ 1 / ((k + 2 : ℕ) : ℝ) ^ p) :=
        ((summable_nat_add_iff 2).mpr
          (Real.summable_nat_pow_inv.mpr (by omega : 1 < p))).congr fun k ↦ by simp [one_div]
      have hmult_p : Multipliable (fun k : ℕ ↦ 1 + 1 / ((k + 2 : ℕ) : ℝ) ^ p) :=
        Real.multipliable_one_add_of_summable hsum_p
      have hle_exp : (∏' k : ℕ, (1 + 1 / ((k + 2 : ℕ) : ℝ) ^ p)) ≤
          Real.exp (∑' k : ℕ, 1 / ((k + 2 : ℕ) : ℝ) ^ p) := by
        refine hmult_p.tprod_le_of_prod_range_le fun N ↦ ?_
        refine (Real.prod_one_add_le_exp_sum _ fun _ ↦ by positivity).trans ?_
        exact Real.exp_le_exp.mpr (hsum_p.sum_le_tsum _ fun _ _ ↦ by positivity)
      refine hle_exp.trans (Real.exp_le_exp.mpr ?_)
      have hterm_le : ∀ k : ℕ,
          1 / ((k + 2 : ℕ) : ℝ) ^ p ≤
            (1 / (2 : ℝ) ^ (p - 2)) * (1 / ((k + 2 : ℕ) : ℝ) ^ 2) := by
        intro k
        have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
        have hpow : (2 : ℝ) ^ (p - 2) * ((k + 2 : ℕ) : ℝ) ^ 2 ≤ ((k + 2 : ℕ) : ℝ) ^ p := by
          calc (2 : ℝ) ^ (p - 2) * ((k + 2 : ℕ) : ℝ) ^ 2
              ≤ ((k + 2 : ℕ) : ℝ) ^ (p - 2) * ((k + 2 : ℕ) : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hk2 _) (by positivity)
            _ = ((k + 2 : ℕ) : ℝ) ^ (p - 2 + 2) := (pow_add _ _ _).symm
            _ = ((k + 2 : ℕ) : ℝ) ^ p := by rw [Nat.sub_add_cancel hp]
        rw [one_div_mul_one_div]
        exact one_div_le_one_div_of_le (by positivity) hpow
      exact (hsum_p.tsum_le_tsum hterm_le (hC_sum.mul_left _)).trans_eq tsum_mul_left
    have hlim_upper : Tendsto (fun p : ℕ ↦ Real.exp ((1 / (2 : ℝ) ^ (p - 2)) * C))
        atTop (𝓝 1) := by
      have hpow : Tendsto (fun p : ℕ ↦ 1 / (2 : ℝ) ^ (p - 2)) atTop (𝓝 0) := by
        have h2 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        exact (h2.comp (tendsto_sub_atTop_nat 2)).congr fun p ↦ by simp [one_div]
      have hmul : Tendsto (fun p : ℕ ↦ (1 / (2 : ℝ) ^ (p - 2)) * C) atTop (𝓝 0) := by
        simpa using hpow.mul_const C
      simpa using hmul.rexp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_upper hlower hupper
  simpa using tendsto_const_nhds.mul htail

end Papers.arxiv_2102_00821

end

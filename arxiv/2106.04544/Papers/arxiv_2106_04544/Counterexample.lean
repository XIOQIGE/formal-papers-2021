module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Barrett, Isaac Goldbring,
   "Everettian mechanics with hyperfinitely many worlds", arXiv:2106.04544 (v1),
   https://arxiv.org/abs/2106.04544. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04544.HyperfiniteHilbert
public import Papers.arxiv_2106_04544.LoebSpectral
import PaperLib.Analysis.UnboundedOperator.WeylSpectrum
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Counterexamples for Source Discrepancies in `arXiv:2106.04544v1`

Provides concrete compiling counterexamples on genuine carriers for the three source discrepancies
documented under `## Formalization Notes` in `Papers/arxiv_2106_04544/README.md`:

1. `Papers.arxiv_2106_04544.counterexample_appev_without_core`: self-adjoint diagonal operator `T`
   on `ℓ²(ℕ, ℂ)` with `0 ∈ σ(T)` and a dense subspace `M ≤ D(T)` (not a core of `T`) such that
   every internal eigenvalue `λ'` of `T_{H_hyp}` satisfies `λ' ≥ 1` and hence is not infinitely
   close to `0` (`main.tex:368-370`).
2. `Papers.arxiv_2106_04544.counterexample_spin_alpha_sq`: complex spin-1/2 amplitudes
   `α = I / √2`, `β = 1 / √2` with `‖α‖^2 + ‖β‖^2 = 1` where `α^2 = -1/2` cannot be infinitely
   close to any relative frequency `i_x / K ∈ [0, 1]` (`main.tex:471`).
3. `Papers.arxiv_2106_04544.counterexample_stdPartPreimage_open_set`: open Borel set
   `F = (0, 1) ⊆ ℝ` where `0 ∈ *ℝ` lies in `⋂ m, {r ∈ *ℝ : dist(r, *F) < 1/(m+1)}` yet
   `0 ∉ st⁻¹(F)` (`main.tex:487`).
-/

@[expose] public section

open Filter Set Submodule TopologicalSpace
open scoped Topology ENNReal InnerProductSpace LinearPMap

namespace Papers.arxiv_2106_04544

private abbrev SeqHilbert : Type := lp (fun _ : ℕ ↦ ℂ) 2

private def counterexampleWeight (n : ℕ) : ℝ :=
  if n = 0 then 0 else (2 : ℝ) ^ (n + 1)

private noncomputable def counterexampleDomain : Submodule ℂ SeqHilbert where
  carrier := {x | Memℓp (fun n : ℕ ↦ (counterexampleWeight n : ℂ) * x n) 2}
  zero_mem' := by
    have h0 : (fun n : ℕ ↦ (counterexampleWeight n : ℂ) * (0 : SeqHilbert) n) = 0 := by
      ext n; simp
    rw [Set.mem_ofPred_eq, h0]; exact lp.memℓp (0 : SeqHilbert)
  add_mem' {x y} hx hy := by
    have hadd : (fun n : ℕ ↦ (counterexampleWeight n : ℂ) * (x + y) n) =
        (fun n : ℕ ↦ (counterexampleWeight n : ℂ) * x n) +
        (fun n : ℕ ↦ (counterexampleWeight n : ℂ) * y n) := by
      ext n; simp [mul_add]
    rw [Set.mem_ofPred_eq, hadd]; exact hx.add hy
  smul_mem' c {x} hx := by
    have hsmul : (fun n : ℕ ↦ (counterexampleWeight n : ℂ) * (c • x) n) =
        c • (fun n : ℕ ↦ (counterexampleWeight n : ℂ) * x n) := by
      ext n; simp [mul_left_comm]
    rw [Set.mem_ofPred_eq, hsmul]; exact hx.const_smul c

private noncomputable def counterexampleOp : SeqHilbert →ₗ.[ℂ] SeqHilbert where
  domain := counterexampleDomain
  toFun :=
    { toFun := fun x ↦ ⟨fun n : ℕ ↦ (counterexampleWeight n : ℂ) * (x : SeqHilbert) n, x.2⟩
      map_add' := fun x y ↦ by ext n; simp [mul_add]; rfl
      map_smul' := fun c x ↦ by ext n; simp [mul_left_comm] }

private noncomputable def counterexampleDenseSubspace : Submodule ℂ SeqHilbert :=
  Submodule.span ℂ (Set.range fun k : ℕ ↦
    lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1 - lp.single (E := fun _ : ℕ ↦ ℂ) 2 (k + 1) 1)

private lemma single_mem_counterexampleDomain (n : ℕ) :
    lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1 ∈ counterexampleDomain := by
  rw [counterexampleDomain, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, memℓp_gen_iff (by simp only [ENNReal.toReal_ofNat]; norm_num)]
  refine summable_of_ne_finset_zero (s := {n}) fun m hm ↦ ?_
  rw [Finset.mem_singleton] at hm
  simp [lp.single_apply, hm]

private lemma counterexampleOp_single (n : ℕ) :
    counterexampleOp ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1, single_mem_counterexampleDomain n⟩ =
      (counterexampleWeight n : ℂ) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1 := by
  ext m
  by_cases hmn : m = n
  · subst hmn
    rfl
  · change (counterexampleWeight m : ℂ) * (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1) m =
      (counterexampleWeight n : ℂ) * (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1) m
    simp [lp.single_apply, hmn]

private lemma counterexampleDenseSubspace_le_domain :
    counterexampleDenseSubspace ≤ counterexampleOp.domain := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k, rfl⟩
  exact counterexampleDomain.sub_mem (single_mem_counterexampleDomain 0)
    (single_mem_counterexampleDomain (k + 1))

private lemma counterexampleDenseSubspace_dense :
    Dense (counterexampleDenseSubspace : Set SeqHilbert) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  have horth_diff : ∀ k : ℕ, ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1 -
      lp.single (E := fun _ : ℕ ↦ ℂ) 2 (k + 1) 1, y⟫_ℂ = 0 := fun k ↦
    (Submodule.mem_orthogonal _ y).mp hy _ (Submodule.subset_span ⟨k, rfl⟩)
  have hy_eq : ∀ k : ℕ, y (k + 1) = y 0 := by
    intro k
    have h1 := horth_diff k
    rw [inner_sub_left, lp.inner_single_left, lp.inner_single_left] at h1
    simp only [map_one, mul_one, RCLike.inner_apply, sub_eq_zero] at h1
    exact h1.symm
  have hy0 : y 0 = 0 := by
    by_contra hne
    have hsum := (lp.memℓp y).summable (by simp only [ENNReal.toReal_ofNat]; norm_num)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsum
    have hnot : ¬ Summable (fun _ : ℕ ↦ ‖y 0‖ ^ 2) := by
      rw [summable_const_iff]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    have hshift : Summable (fun k : ℕ ↦ ‖y (k + 1)‖ ^ 2) :=
      (summable_nat_add_iff 1).mpr hsum
    simp_rw [hy_eq] at hshift
    exact hnot hshift
  ext n
  cases n with
  | zero => exact hy0
  | succ k => rw [hy_eq k, hy0]; rfl

private lemma counterexampleOp_isSelfAdjoint : IsSelfAdjoint counterexampleOp := by
  have hdense : Dense (counterexampleOp.domain : Set SeqHilbert) :=
    counterexampleDenseSubspace_dense.mono counterexampleDenseSubspace_le_domain
  have hsym : counterexampleOp.IsFormalAdjoint counterexampleOp := by
    intro x y
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    congr 1; ext n
    change (y : SeqHilbert) n * star ((counterexampleWeight n : ℂ) * (x : SeqHilbert) n) =
      ((counterexampleWeight n : ℂ) * (y : SeqHilbert) n) * star ((x : SeqHilbert) n)
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm ?_ (hsym.le_adjoint hdense)
  have hAdj_apply : ∀ (y : SeqHilbert) (hy_adj : y ∈ counterexampleOp.adjoint.domain) (n : ℕ),
      (counterexampleOp.adjoint ⟨y, hy_adj⟩ : SeqHilbert) n =
        (counterexampleWeight n : ℂ) * y n := by
    intro y hy_adj n
    have h1 := LinearPMap.adjointAux_inner (hT := hdense) ⟨y, hy_adj⟩
      ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1, single_mem_counterexampleDomain n⟩
    have h1' : ⟪(counterexampleOp.adjoint ⟨y, hy_adj⟩ : SeqHilbert),
        (⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1, single_mem_counterexampleDomain n⟩ :
          counterexampleOp.domain)⟫_ℂ =
        ⟪y, (counterexampleOp ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1,
          single_mem_counterexampleDomain n⟩ : SeqHilbert)⟫_ℂ := by
      rw [LinearPMap.adjoint_apply_of_dense (hT := hdense)]
      exact h1
    rw [counterexampleOp_single n, inner_smul_right, lp.inner_single_right,
      lp.inner_single_right] at h1'
    have h2 := congrArg star h1'
    simpa [mul_comm] using h2
  refine ⟨fun y hy_adj ↦ ?_, ?_⟩
  · change Memℓp (fun n : ℕ ↦ (counterexampleWeight n : ℂ) * y n) 2
    rw [memℓp_gen_iff (by simp only [ENNReal.toReal_ofNat]; norm_num)]
    have hsumm := (lp.memℓp (counterexampleOp.adjoint ⟨y, hy_adj⟩)).summable
      (by simp only [ENNReal.toReal_ofNat]; norm_num)
    exact hsumm.congr fun n ↦ by rw [hAdj_apply y hy_adj n]
  · rintro x y hxy
    have hxy' : (x : SeqHilbert) = (y : SeqHilbert) := hxy
    ext n
    rw [hAdj_apply x.1 x.2 n, hxy']
    rfl

private lemma counterexample_lower_bound {x : SeqHilbert} (hx : x ∈ counterexampleDenseSubspace) :
    ‖x‖ ^ 2 ≤ RCLike.re ⟪x, counterexampleOp ⟨x, counterexampleDenseSubspace_le_domain hx⟩⟫_ℂ := by
  classical
  rw [counterexampleDenseSubspace, Finsupp.mem_span_range_iff_exists_finsupp] at hx
  obtain ⟨f, rfl⟩ := hx
  let S : Finset ℕ := insert 0 (f.support.image (· + 1))
  have hx0 : (f.sum fun k c ↦ c • (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1 -
      lp.single (E := fun _ : ℕ ↦ ℂ) 2 (k + 1) 1)) 0 = ∑ k ∈ f.support, f k := by
    rw [Finsupp.sum, lp.coeFn_sum]
    simp only [Finset.sum_apply, lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply,
      lp.single_apply, Pi.single_apply, ↓reduceIte, Nat.zero_ne_add_one, sub_zero, smul_eq_mul,
      mul_one]
  have hx_succ : ∀ k : ℕ, (f.sum fun j c ↦ c • (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1 -
      lp.single (E := fun _ : ℕ ↦ ℂ) 2 (j + 1) 1)) (k + 1) =
      if k ∈ f.support then -f k else 0 := by
    intro k
    rw [Finsupp.sum, lp.coeFn_sum]
    simp only [Finset.sum_apply, lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply,
      lp.single_apply, Pi.single_apply]
    have hsimp : ∀ c ∈ f.support,
        f c • ((if (k + 1 : ℕ) = 0 then (1 : ℂ) else 0) -
          if (k + 1 : ℕ) = c + 1 then (1 : ℂ) else 0) =
        if k = c then -f c else 0 := by
      intro c _
      by_cases hkc : k = c
      · subst hkc; simp
      · simp [hkc]
    rw [Finset.sum_congr rfl hsimp]
    exact Finset.sum_ite_eq f.support k (fun c ↦ -f c)
  have hx_out : ∀ n : ℕ, n ∉ S →
      (f.sum fun j c ↦ c • (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1 -
        lp.single (E := fun _ : ℕ ↦ ℂ) 2 (j + 1) 1)) n = 0 := by
    intro n hnS
    cases n with
    | zero => exact False.elim (hnS (Finset.mem_insert_self 0 _))
    | succ k =>
      rw [hx_succ, ite_eq_right]
      intro hk
      exact False.elim (hnS (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk)))
  have hnorm_sq : ‖f.sum fun j c ↦ c • (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1 -
      lp.single (E := fun _ : ℕ ↦ ℂ) 2 (j + 1) 1)‖ ^ 2 =
      ‖∑ k ∈ f.support, f k‖ ^ 2 + ∑ k ∈ f.support, ‖f k‖ ^ 2 := by
    have hsum := lp.hasSum_norm (by simp only [ENNReal.toReal_ofNat]; norm_num)
      (f.sum fun j c ↦ c • (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1 -
        lp.single (E := fun _ : ℕ ↦ ℂ) 2 (j + 1) 1))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsum
    rw [hsum.tsum_eq.symm, tsum_eq_sum (s := S) (fun n hn ↦ by simp [hx_out n hn])]
    rw [Finset.sum_insert (by simp)]
    rw [Finset.sum_image (fun a _ b _ h ↦ Nat.succ.inj h)]
    rw [hx0]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [hx_succ, hk, ↓reduceIte, norm_neg]
  have hinner_eq : RCLike.re ⟪(f.sum fun j c ↦ c • (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1 -
      lp.single (E := fun _ : ℕ ↦ ℂ) 2 (j + 1) 1)),
      counterexampleOp ⟨_, counterexampleDenseSubspace_le_domain
        (Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨f, rfl⟩)⟩⟫_ℂ =
      ∑ k ∈ f.support, (2 : ℝ) ^ (k + 2) * ‖f k‖ ^ 2 := by
    rw [lp.inner_eq_tsum, tsum_eq_sum (s := S)]
    · rw [Finset.sum_insert (by simp), Finset.sum_image (fun a _ b _ h ↦ Nat.succ.inj h)]
      have h0_term : ⟪(f.sum fun j c ↦ c • (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1 -
          lp.single (E := fun _ : ℕ ↦ ℂ) 2 (j + 1) 1)) 0,
          (counterexampleOp ⟨_, counterexampleDenseSubspace_le_domain
            (Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨f, rfl⟩)⟩ : SeqHilbert) 0⟫_ℂ = 0 := by
        change (counterexampleWeight 0 : ℂ) * _ * _ = 0
        simp [counterexampleWeight]
      rw [h0_term, zero_add, map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk0 : (k + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero k
      have hterm : RCLike.re ⟪(f.sum fun j c ↦ c • (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1 -
          lp.single (E := fun _ : ℕ ↦ ℂ) 2 (j + 1) 1)) (k + 1),
          (counterexampleOp ⟨_, counterexampleDenseSubspace_le_domain
            (Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨f, rfl⟩)⟩ : SeqHilbert) (k + 1)⟫_ℂ =
          (2 : ℝ) ^ (k + 2) * ‖f k‖ ^ 2 := by
        change RCLike.re (((counterexampleWeight (k + 1) : ℂ) *
          (f.sum fun j c ↦ c • (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1 -
            lp.single (E := fun _ : ℕ ↦ ℂ) 2 (j + 1) 1)) (k + 1)) *
          star ((f.sum fun j c ↦ c • (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1 -
            lp.single (E := fun _ : ℕ ↦ ℂ) 2 (j + 1) 1)) (k + 1))) = _
        simp only [hx_succ, hk, counterexampleWeight, hk0, ↓reduceIte, star_neg, mul_neg,
          neg_mul, neg_neg, mul_assoc, Complex.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, RCLike.re_to_complex, Complex.re_ofReal_mul,
          Complex.ofReal_re]
      exact hterm
    · intro n hnS
      have h0 : (f.sum fun j c ↦ c • (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1 -
          lp.single (E := fun _ : ℕ ↦ ℂ) 2 (j + 1) 1)) n = 0 := hx_out n hnS
      simp [h0]
  have hgeom_sum : ∑ k ∈ f.support, ((1 / 2 : ℝ) ^ (k + 1)) ≤ 1 := by
    by_cases hemp : f.support = ∅
    · simp [hemp]
    · let M := f.support.max' (Finset.nonempty_iff_ne_empty.mpr hemp) + 1
      have hsub : f.support ⊆ Finset.range M := fun k hk ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' _ k hk))
      calc ∑ k ∈ f.support, ((1 / 2 : ℝ) ^ (k + 1))
          ≤ ∑ k ∈ Finset.range M, ((1 / 2 : ℝ) ^ (k + 1)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ = (1 / 2 : ℝ) * ∑ k ∈ Finset.range M, ((1 / 2 : ℝ) ^ k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ M - 1) / ((1 / 2 : ℝ) - 1)) := by
            rw [geom_sum_eq (by norm_num)]
        _ = 1 - (1 / 2 : ℝ) ^ M := by ring
        _ ≤ 1 := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) M]
  have hweighted_cs : ‖∑ k ∈ f.support, f k‖ ^ 2 ≤
      ∑ k ∈ f.support, (2 : ℝ) ^ (k + 1) * ‖f k‖ ^ 2 := by
    have hcs_fin := Finset.sum_mul_sq_le_sq_mul_sq f.support
      (fun k ↦ (1 / 2 : ℝ) ^ (k + 1) * Real.sqrt ((2 : ℝ) ^ (k + 1)))
      (fun k ↦ Real.sqrt ((2 : ℝ) ^ (k + 1)) * ‖f k‖)
    have hsq1 : ∑ k ∈ f.support,
        ((1 / 2 : ℝ) ^ (k + 1) * Real.sqrt ((2 : ℝ) ^ (k + 1))) ^ 2 =
        ∑ k ∈ f.support, (1 / 2 : ℝ) ^ (k + 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hhalf : ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 * (2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ (k + 1) := by
        have h1 : ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 =
            (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1) := sq _
        rw [h1, mul_assoc, ← mul_pow]
        norm_num
      exact hhalf
    have hsq2 : ∑ k ∈ f.support, (Real.sqrt ((2 : ℝ) ^ (k + 1)) * ‖f k‖) ^ 2 =
        ∑ k ∈ f.support, (2 : ℝ) ^ (k + 1) * ‖f k‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hprod : ∑ k ∈ f.support,
        ((1 / 2 : ℝ) ^ (k + 1) * Real.sqrt ((2 : ℝ) ^ (k + 1))) *
        (Real.sqrt ((2 : ℝ) ^ (k + 1)) * ‖f k‖) = ∑ k ∈ f.support, ‖f k‖ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      calc ((1 / 2 : ℝ) ^ (k + 1) * Real.sqrt ((2 : ℝ) ^ (k + 1))) *
              (Real.sqrt ((2 : ℝ) ^ (k + 1)) * ‖f k‖)
          = (1 / 2 : ℝ) ^ (k + 1) * (Real.sqrt ((2 : ℝ) ^ (k + 1)) *
              Real.sqrt ((2 : ℝ) ^ (k + 1))) * ‖f k‖ := by ring
        _ = (1 / 2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) * ‖f k‖ := by
              rw [Real.mul_self_sqrt (by positivity)]
        _ = ((1 / 2 : ℝ) * 2) ^ (k + 1) * ‖f k‖ := by rw [mul_pow]
        _ = ‖f k‖ := by norm_num
    rw [hsq1, hsq2, hprod] at hcs_fin
    calc ‖∑ k ∈ f.support, f k‖ ^ 2
        ≤ (∑ k ∈ f.support, ‖f k‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (∑ k ∈ f.support, (1 / 2 : ℝ) ^ (k + 1)) *
            ∑ k ∈ f.support, (2 : ℝ) ^ (k + 1) * ‖f k‖ ^ 2 := hcs_fin
      _ ≤ 1 * ∑ k ∈ f.support, (2 : ℝ) ^ (k + 1) * ‖f k‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hgeom_sum (Finset.sum_nonneg fun _ _ ↦ by positivity)
      _ = ∑ k ∈ f.support, (2 : ℝ) ^ (k + 1) * ‖f k‖ ^ 2 := one_mul _
  rw [hnorm_sq, hinner_eq]
  calc ‖∑ k ∈ f.support, f k‖ ^ 2 + ∑ k ∈ f.support, ‖f k‖ ^ 2
      ≤ ∑ k ∈ f.support, (2 : ℝ) ^ (k + 1) * ‖f k‖ ^ 2 +
          ∑ k ∈ f.support, ‖f k‖ ^ 2 := by linarith
    _ = ∑ k ∈ f.support, ((2 : ℝ) ^ (k + 1) + 1) * ‖f k‖ ^ 2 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ ∑ k ∈ f.support, (2 : ℝ) ^ (k + 2) * ‖f k‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
          have h2 : (2 : ℝ) ^ (k + 2) = (2 : ℝ) ^ (k + 1) + (2 : ℝ) ^ (k + 1) := by ring
          linarith

/-- Concrete counterexample showing that the core hypothesis `T.HasCore M` is necessary in
Proposition `` (`main.tex:368-370`): there exist a self-adjoint operator `T` on
`ℓ²(ℕ, ℂ)` with `0 ∈ σ(T)`, a dense subspace `M ≤ D(T)`, and an adapted hyperfinite-dimensional
subspace `H_hyp` such that every internal eigenvalue `λ'` of `T_{H_hyp}` satisfies `λ' ≥ 1`, hence
no internal eigenvalue is infinitely close to `0`. -/
theorem counterexample_appev_without_core :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (T : H →ₗ.[ℂ] H) (M : Submodule ℂ H)
      (J : Type) (U₀ : Ultrafilter J) (H_hyp : HyperfiniteSubspace U₀ H),
      IsSelfAdjoint T ∧
      Dense (M : Set H) ∧
      M ≤ T.domain ∧
      H_hyp.IsAdaptedTo M ∧
      ((0 : ℝ) : ℂ) ∈ T.spectrum ∧
      ∀ lam' : Germ U₀.toFilter ℝ,
        H_hyp.IsInternalEigenvalue T lam' →
        ¬ U₀.InfinitesimallyClose lam' ((0 : ℝ) : Germ U₀.toFilter ℝ) := by
  obtain ⟨J, U₀, H_hyp, hadapt⟩ := exists_adapted_hyperfiniteSubspace counterexampleDenseSubspace
  refine ⟨SeqHilbert, inferInstance, inferInstance, inferInstance,
    counterexampleOp, counterexampleDenseSubspace, J, U₀, H_hyp,
    counterexampleOp_isSelfAdjoint, counterexampleDenseSubspace_dense,
    counterexampleDenseSubspace_le_domain, hadapt, ?_, ?_⟩
  · apply LinearPMap.pointSpectrum_subset_spectrum counterexampleOp
    refine ⟨⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1, single_mem_counterexampleDomain 0⟩, ?_, ?_⟩
    · intro h
      have h0 : (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)) 0 = (0 : SeqHilbert) 0 :=
        congrArg (fun x : SeqHilbert ↦ x 0) h
      simp [lp.single_apply] at h0
    · rw [counterexampleOp_single 0]
      simp [counterexampleWeight]
  · intro lam' heig hclose
    obtain ⟨g, hg_mem⟩ := U₀.infinitesimallyClose_iff.mp hclose
    have hg0 : g = 0 := U₀.eq_of_mem_monadSet hg_mem.2 (U₀.const_mem_monadSet (0 : ℝ))
    subst hg0
    have hlt1 : lam' ∈ U₀.starSet (Set.Iio (1 : ℝ)) :=
      U₀.mem_monadSet_iff.mp hg_mem.1 (Set.Iio (1 : ℝ)) isOpen_Iio (by norm_num)
    revert heig hadapt hlt1
    refine Germ.inductionOn lam' fun r hadapt heig hlt1 ↦ ?_
    have hev_lt : ∀ᶠ j in U₀.toFilter, r j < 1 :=
      (U₀.coe_mem_starSet r).mp hlt1
    have hev_ge : ∀ᶠ j in U₀.toFilter, 1 ≤ r j := by
      filter_upwards [H_hyp.eventually_finiteDimensional, hadapt.2, heig] with j hfd hjM
        ⟨v, hv0, hveig⟩
      have hv_ne : (v : SeqHilbert) ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
      have hv_norm_pos : 0 < ‖(v : SeqHilbert)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
      have hlb := counterexample_lower_bound (hjM v.2)
      have hproj : RCLike.re ⟪(v : SeqHilbert),
          counterexampleOp ⟨(v : SeqHilbert), counterexampleDenseSubspace_le_domain (hjM v.2)⟩⟫_ℂ =
          RCLike.re ⟪(v : SeqHilbert),
            (stageNaturalExt counterexampleOp (H_hyp.stage j) v : SeqHilbert)⟫_ℂ := by
        have : FiniteDimensional ℂ (H_hyp.stage j) := hfd
        rw [stageNaturalExt_apply hfd (hjM.trans counterexampleDenseSubspace_le_domain)]
        congr 1
        exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left v _).symm
      have hinner_eig : RCLike.re ⟪(v : SeqHilbert),
          counterexampleOp ⟨(v : SeqHilbert), counterexampleDenseSubspace_le_domain (hjM v.2)⟩⟫_ℂ =
          r j * ‖(v : SeqHilbert)‖ ^ 2 := by
        rw [hproj, hveig, Submodule.coe_smul, inner_smul_right,
          RCLike.re_to_complex, Complex.re_ofReal_mul]
        change r j * RCLike.re ⟪(v : SeqHilbert), (v : SeqHilbert)⟫_ℂ = r j * ‖(v : SeqHilbert)‖ ^ 2
        rw [← InnerProductSpace.norm_sq_eq_re_inner]
      have hmul_le : ‖(v : SeqHilbert)‖ ^ 2 ≤ r j * ‖(v : SeqHilbert)‖ ^ 2 := by linarith
      exact le_of_mul_le_mul_right (by linarith) hv_norm_pos
    obtain ⟨j, hj1, hj2⟩ := (hev_lt.and hev_ge).exists
    linarith

/-- **Counterexample to `α^2` in Section 5, Theorem (`main.tex:471`)**:
for the normalized spin-1/2 state `α = I / √2`, `β = 1 / √2` (`‖α‖^2 + ‖β‖^2 = 1`),
`α^2 = -1/2` is negative and therefore cannot be infinitely close to any relative frequency
`i_x / K ∈ [0, 1]` (`0 ≤ i_x ≤ K`, `K ≥ 1`). -/
theorem counterexample_spin_alpha_sq {I : Type*} (U : Ultrafilter I)
    (i_x K : I → ℕ) (hK : ∀ᶠ j in U.toFilter, 1 ≤ K j) (hle : ∀ᶠ j in U.toFilter, i_x j ≤ K j) :
    let α : ℂ := Complex.I / (Real.sqrt 2 : ℂ)
    let β : ℂ := 1 / (Real.sqrt 2 : ℂ)
    ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 ∧
      α ^ 2 = (-(1 / 2 : ℝ) : ℂ) ∧
      ¬ U.InfinitesimallyClose
        (((fun j ↦ (i_x j : ℝ) / (K j : ℝ)) : Germ U.toFilter ℝ))
        (((-(1 / 2 : ℝ)) : Germ U.toFilter ℝ)) := by
  intro α β
  have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hα_norm : ‖α‖ ^ 2 = 1 / 2 := by
    dsimp only [α]
    rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      div_pow, one_pow, hsqrt2]
  have hβ_norm : ‖β‖ ^ 2 = 1 / 2 := by
    dsimp only [β]
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      div_pow, one_pow, hsqrt2]
  refine ⟨by linarith, ?_, ?_⟩
  · dsimp only [α]
    rw [div_pow, Complex.I_sq, ← Complex.ofReal_pow, hsqrt2]
    norm_num
  · intro hclose
    obtain ⟨g, hg1, hg2⟩ := U.infinitesimallyClose_iff.mp hclose
    have hg : g = -(1 / 2 : ℝ) := U.eq_of_mem_monadSet hg2 (U.const_mem_monadSet _)
    subst hg
    have hlt0 : ((fun j ↦ (i_x j : ℝ) / (K j : ℝ)) : Germ U.toFilter ℝ) ∈
        U.starSet (Set.Iio (0 : ℝ)) :=
      U.mem_monadSet_iff.mp hg1 (Set.Iio (0 : ℝ)) isOpen_Iio (by norm_num)
    have hev_lt : ∀ᶠ j in U.toFilter, (i_x j : ℝ) / (K j : ℝ) < 0 :=
      (U.coe_mem_starSet _).mp hlt0
    obtain ⟨j, h1, h2, h3⟩ := (hev_lt.and (hK.and hle)).exists
    have hnonneg : 0 ≤ (i_x j : ℝ) / (K j : ℝ) := by positivity
    linarith

/-- **Counterexample to `st⁻¹(F) = ⋂ m, {λ ∈ *ℝ : dist(λ, *F) < 1/m}` (`main.tex:487`)**:
for the open Borel set `F = (0, 1) ⊆ ℝ`, `0 ∈ *ℝ` lies in the countable intersection of
`1/(m+1)`-thickenings of `*F`, yet `0 ∉ st⁻¹(F)` since `st(0) = 0 ∉ (0, 1)`. -/
theorem counterexample_stdPartPreimage_open_set {I : Type*} (U : Ultrafilter I) :
    let F : Set ℝ := Set.Ioo 0 1
    ((0 : ℝ) : Germ U.toFilter ℝ) ∈
      ⋂ m : ℕ, Ultrafilter.InternalSet.toSet U
        ((fun _ : I ↦ Metric.thickening (1 / ((m + 1 : ℕ) : ℝ)) F) : U.InternalSet ℝ) ∧
    ((0 : ℝ) : Germ U.toFilter ℝ) ∉ stdPartPreimage U F := by
  intro F
  refine ⟨Set.mem_iInter.mpr fun m ↦ ?_, ?_⟩
  · rw [Ultrafilter.InternalSet.mem_toSet_iff]
    change U.InternalMem ((fun _ : I ↦ (0 : ℝ)) : Germ U.toFilter ℝ) _
    rw [Ultrafilter.internalMem_coe]
    refine Eventually.of_forall fun _ ↦ Metric.mem_thickening_iff.mpr ?_
    have hm_pos : (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) := by positivity
    let x : ℝ := min (1 / 2) (1 / (2 * ((m + 1 : ℕ) : ℝ)))
    refine ⟨x, ⟨?_, ?_⟩, ?_⟩
    · positivity
    · exact (min_le_left _ _).trans_lt (by norm_num)
    · rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by positivity)]
      exact (min_le_right _ _).trans_lt (by
        have h1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
        linarith [show 1 / (2 * ((m + 1 : ℕ) : ℝ)) < 1 / ((m + 1 : ℕ) : ℝ) by
          exact one_div_lt_one_div_of_lt h1 (by linarith)])
  · rintro ⟨t, htF, hclose⟩
    obtain ⟨g, hg1, hg2⟩ := U.infinitesimallyClose_iff.mp hclose
    have hg0 : g = 0 := U.eq_of_mem_monadSet hg1 (U.const_mem_monadSet 0)
    subst hg0
    have ht0 : t = 0 := U.eq_of_mem_monadSet (U.const_mem_monadSet t) hg2
    subst ht0
    exact lt_irrefl 0 htF.1

end Papers.arxiv_2106_04544

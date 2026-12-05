module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Karanasos, A. Paraskevopoulos,
   T. Magdalinos, and A. Canepa, "A unified theory for ARMA models with varying coefficients:
   One solution fits all", arXiv:2110.06168 (v1), https://arxiv.org/abs/2110.06168. Original
   paper copyright (c) 2021 M. Karanasos, A. Paraskevopoulos, T. Magdalinos, and A. Canepa,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Papers.arxiv_2110_06168.Hessenberg
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Time-Invariant Stability Root Characterization

Formalizes the time-invariant characteristic-root stability equivalence (arXiv:2110.06168v1,
Section 4.1, line 526): for an AR($p$) characteristic polynomial factored over any normed field
(and in particular over $\mathbb{C}$ for real AR coefficients) with arbitrary root multiplicities,
$\lim_{k \to \infty} \xi_k = 0$ holds if and only if every root lies strictly inside the unit disc.
-/

public section

namespace Papers.arxiv_2110_06168

open Filter
open scoped BigOperators Topology

private def lagOp (K : Type*) [CommRing K] : Module.End K (ℤ → K) where
  toFun a k := a (k - 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma lagOp_pow_apply {K : Type*} [CommRing K] (n : ℕ) (a : ℤ → K) (k : ℤ) :
    ((lagOp K) ^ n) a k = a (k - (n : ℤ)) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change ((lagOp K) ^ n) a (k - 1) = _
    rw [ih]
    congr 1
    omega

private def shiftT {K : Type*} [Ring K] (μ : K) (a : ℤ → K) (k : ℤ) : K :=
  if k < 0 then 0 else ∑ i ∈ Finset.range (k.toNat + 1), μ ^ i * a (k - (i : ℤ))

private lemma shiftT_lin {K : Type*} [CommRing K] (μ : K) {a : ℤ → K}
    (ha : ∀ k : ℤ, k < 0 → a k = 0) :
    shiftT μ (Polynomial.aeval (lagOp K) (1 - Polynomial.C μ * Polynomial.X) a) = a := by
  have hlin : ∀ k : ℤ, Polynomial.aeval (lagOp K) (1 - Polynomial.C μ * Polynomial.X) a k =
      a k - μ * a (k - 1) := fun k ↦ by
    simp [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Module.algebraMap_end_apply, lagOp]
  ext k
  simp only [shiftT, hlin]
  split_ifs with hk
  · exact (ha k hk).symm
  · have haux : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1),
        μ ^ i * (a (n - (i : ℤ)) - μ * a (n - (i : ℤ) - 1)) = a (n : ℤ) := fun n ↦ by
      induction n with
      | zero => simp [ha (-1) (by omega)]
      | succ n ih =>
        rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.cast_zero, sub_zero]
        have htail : ∑ i ∈ Finset.range (n + 1),
            μ ^ (i + 1) * (a ((n + 1 : ℕ) - ((i + 1 : ℕ) : ℤ)) -
              μ * a ((n + 1 : ℕ) - ((i + 1 : ℕ) : ℤ) - 1)) = μ * a (n : ℤ) := by
          rw [← ih, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pow_succ', mul_assoc,
            show ((n + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) = (n : ℤ) - (i : ℤ) by omega]
        rw [htail, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega]
        abel
    simpa only [Int.toNat_of_nonneg (not_lt.mp hk)] using haux k.toNat

private lemma aeval_lagOp_eq_zero_of_lt {K : Type*} [CommRing K] (P : Polynomial K) {a : ℤ → K}
    (ha : ∀ k : ℤ, k < 0 → a k = 0) {k : ℤ} (hk : k < 0) :
    Polynomial.aeval (lagOp K) P a k = 0 := by
  rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, lagOp_pow_apply,
      ha _ (by omega), mul_zero]

private lemma norm_foldr_shiftT_delta {K : Type*} [NormedField K] (ls : List K) {M : ℝ}
    (hM : 0 ≤ M) (hbound : ∀ μ ∈ ls, ‖μ‖ ≤ M) (k : ℕ) :
    ‖ls.foldr shiftT (fun z : ℤ ↦ if z = 0 then (1 : K) else 0) (k : ℤ)‖ ≤
      ((k : ℝ) + 1) ^ ls.length * M ^ k := by
  induction ls generalizing k with
  | nil =>
    cases k with
    | zero => simp
    | succ _ =>
      rw [List.foldr_nil, ite_eq_right_iff.mpr (fun _ ↦ by omega), norm_zero]
      positivity
  | cons μ tl ih =>
    rw [List.foldr_cons, shiftT, ite_eq_right_iff.mpr (fun _ ↦ by omega), Int.toNat_natCast]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun _ ↦ ((k : ℝ) + 1) ^ tl.length * M ^ k) fun i hi ↦ ?_).trans ?_)
    · have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [show (k : ℤ) - (i : ℤ) = ((k - i : ℕ) : ℤ) by omega, norm_mul, norm_pow]
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hbound μ List.mem_cons_self) i
      have h2 := (ih (fun ν hν ↦ hbound ν (List.mem_cons_of_mem μ hν)) (k - i)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (add_le_add_left (Nat.cast_le.mpr (Nat.sub_le k i)) 1) _) (pow_nonneg hM _))
      refine (mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg hM i)).trans_eq ?_
      rw [← mul_assoc, mul_comm (M ^ i), mul_assoc, ← pow_add, Nat.add_sub_cancel' hik]
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, List.length_cons, pow_succ']
      push_cast
      linarith

/-- **Time-invariant stability root characterization** over any normed field `K`: for $p \ge 1$
and roots $\lambda_m$ (with arbitrary multiplicities) of
$1 - \sum_{m=1}^p c_m X^m = \prod_{m=1}^p (1 - \lambda_m X)$, $\lim_{k \to \infty} \xi_k = 0$
holds if and only if $\|\lambda_m\| < 1$ for all $m$. -/
theorem tendsto_principalDet_const_iff_norm_lt_one {K : Type*} [NormedField K] {p : ℕ} (hp : 1 ≤ p)
    (c : ℕ → K) (lam : Fin p → K)
    (hfac : (1 : Polynomial K) - ∑ m ∈ Finset.Icc 1 p, Polynomial.C (c m) * Polynomial.X ^ m =
      ∏ m : Fin p, (1 - Polynomial.C (lam m) * Polynomial.X)) :
    Tendsto (fun k : ℕ ↦ principalDet p (fun m _ ↦ c m) (k : ℤ) 0) atTop (nhds 0) ↔
      ∀ m : Fin p, ‖lam m‖ < 1 := by
  let ξ : ℤ → K := fun z ↦ principalDet p (fun m _ ↦ c m) z 0
  let δ₀ : ℤ → K := fun z ↦ if z = 0 then 1 else 0
  have hξ0 : ∀ k : ℤ, k < 0 → ξ k = 0 := fun k hk ↦ principalDet_of_lt p _ hk
  have hchar : Polynomial.aeval (lagOp K) ((1 : Polynomial K) -
      ∑ m ∈ Finset.Icc 1 p, Polynomial.C (c m) * Polynomial.X ^ m) ξ = δ₀ := by
    ext k
    have hval : Polynomial.aeval (lagOp K) ((1 : Polynomial K) -
        ∑ m ∈ Finset.Icc 1 p, Polynomial.C (c m) * Polynomial.X ^ m) ξ k =
        ξ k - ∑ m ∈ Finset.Icc 1 p, c m * ξ (k - (m : ℤ)) := by
      simp [map_sub, map_one, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Module.algebraMap_end_apply, lagOp_pow_apply]
    rw [hval]
    dsimp only [ξ, δ₀]
    by_cases hgt : 0 < k
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hgt.ne' h).elim),
        principalDet_forward_rec p _ hgt, sub_self]
    · rw [Finset.sum_eq_zero fun m hm ↦ by
          rw [principalDet_of_lt _ _ (by have := (Finset.mem_Icc.mp hm).1; omega), mul_zero],
        sub_zero]
      rcases eq_or_lt_of_le (not_lt.mp hgt) with rfl | hlt
      · simp [principalDet_self]
      · simp [hlt.ne, principalDet_of_lt _ _ hlt]
  constructor
  · intro hlim m
    let Q : Polynomial K := ∏ n ∈ Finset.univ.erase m, (1 - Polynomial.C (lam n) * Polynomial.X)
    have hsplit : (1 - Polynomial.C (lam m) * Polynomial.X) * Q =
        (1 : Polynomial K) - ∑ r ∈ Finset.Icc 1 p, Polynomial.C (c r) * Polynomial.X ^ r := by
      rw [hfac]
      exact Finset.mul_prod_erase Finset.univ
        (fun n ↦ (1 : Polynomial K) - Polynomial.C (lam n) * Polynomial.X) (Finset.mem_univ m)
    have hQeq : Polynomial.aeval (lagOp K) Q ξ = shiftT (lam m) δ₀ := by
      rw [← hchar, ← hsplit, map_mul, mul_apply_eq_comp,
        shiftT_lin _ (fun _ hk ↦ aeval_lagOp_eq_zero_of_lt Q hξ0 hk)]
    have hpow_eq : ∀ k : ℕ, lam m ^ k = Polynomial.aeval (lagOp K) Q ξ (k : ℤ) := fun k ↦ by
      rw [hQeq, shiftT, ite_eq_right_iff.mpr (fun _ ↦ by omega), Int.toNat_natCast,
        Finset.sum_eq_single k]
      · simp [δ₀]
      · intro i _ hik; simp [δ₀, show ((k : ℤ) - (i : ℤ) ≠ 0) by omega]
      · intro h; exact False.elim (h (Finset.mem_range.mpr (Nat.lt_succ_self k)))
    have hpow_lim : Tendsto (fun k : ℕ ↦ lam m ^ k) atTop (nhds 0) := by
      simp_rw [hpow_eq, Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply,
        LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, lagOp_pow_apply]
      rw [← show ∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * (0 : K) = 0 by simp]
      refine tendsto_finsetSum _ fun j _ ↦
        ((hlim.comp (tendsto_sub_atTop_nat j)).congr' ?_).const_mul _
      filter_upwards [eventually_ge_atTop j] with k hk
      change ξ ((k - j : ℕ) : ℤ) = ξ ((k : ℤ) - (j : ℤ))
      congr 1
      omega
    have hnorm : Tendsto (fun k : ℕ ↦ ‖lam m‖ ^ k) atTop (nhds 0) := by
      simpa only [Function.comp_def, norm_pow, norm_zero] using
        (continuous_norm.tendsto 0).comp hpow_lim
    by_contra hge
    linarith [ge_of_tendsto' hnorm fun k ↦ one_le_pow₀ (not_lt.mp hge)]
  · intro hlt
    have hinv : ∀ (ls : List K) (b : ℤ → K), Polynomial.aeval (lagOp K)
        (ls.map fun μ ↦ (1 : Polynomial K) - Polynomial.C μ * Polynomial.X).prod ξ = b →
        ξ = ls.reverse.foldr shiftT b := fun ls ↦ by
      induction ls with
      | nil => intro b hb; simpa using hb
      | cons μ tl ih =>
        intro b hb
        rw [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp] at hb
        rw [List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil]
        exact ih _ (by rw [← hb, shiftT_lin _ (fun _ hk ↦ aeval_lagOp_eq_zero_of_lt _ hξ0 hk)])
    have hξ_eq : ξ = (List.ofFn lam).reverse.foldr shiftT δ₀ := hinv (List.ofFn lam) δ₀ <| by
      rw [← List.ofFn_comp', List.prod_ofFn, ← hfac, hchar]
    let M : ℝ := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ (fun m : Fin p ↦ ‖lam m‖)
    have hM0 : 0 ≤ M := (norm_nonneg (lam ⟨0, hp⟩)).trans
      (Finset.le_sup' (fun m : Fin p ↦ ‖lam m‖) (Finset.mem_univ ⟨0, hp⟩))
    have hMlt : M < 1 := (Finset.sup'_lt_iff _).mpr fun m _ ↦ hlt m
    have hMbnd : ∀ μ ∈ (List.ofFn lam).reverse, ‖μ‖ ≤ M := fun μ hμ ↦ by
      obtain ⟨m, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hμ)
      exact Finset.le_sup' (fun j : Fin p ↦ ‖lam j‖) (Finset.mem_univ m)
    have hupper : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (List.ofFn lam).reverse.length * M ^ k)
        atTop (nhds 0) := by
      rcases eq_or_lt_of_le hM0 with hM0' | hMpos
      · rw [← hM0']
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with k hk
        rw [zero_pow (by omega), mul_zero]
      · have h2 : Tendsto (fun k : ℕ ↦ M⁻¹ * (((k + 1 : ℕ) : ℝ) ^ (List.ofFn lam).reverse.length *
            M ^ (k + 1))) atTop (nhds 0) := by
          simpa only [Function.comp_def, mul_zero] using ((tendsto_pow_const_mul_const_pow_of_lt_one
            (List.ofFn lam).reverse.length hM0 hMlt).comp (tendsto_add_atTop_nat 1)).const_mul M⁻¹
        refine h2.congr fun k ↦ ?_
        push_cast
        rw [pow_succ', ← mul_assoc, mul_comm M⁻¹, mul_assoc, inv_mul_cancel_left₀ hMpos.ne']
    refine squeeze_zero_norm (fun k ↦ ?_) hupper
    change ‖ξ (k : ℤ)‖ ≤ _
    rw [hξ_eq]
    exact norm_foldr_shiftT_delta _ hM0 hMbnd k

/-- Real-coefficient specialization of `tendsto_principalDet_const_iff_norm_lt_one` for complex
characteristic roots $\lambda : \mathrm{Fin}\,p \to \mathbb{C}$. -/
theorem tendsto_principalDet_const_real_iff_norm_lt_one {p : ℕ} (hp : 1 ≤ p) (c : ℕ → ℝ)
    (lam : Fin p → ℂ)
    (hfac : (1 : Polynomial ℂ) -
        ∑ m ∈ Finset.Icc 1 p, Polynomial.C (c m : ℂ) * Polynomial.X ^ m =
      ∏ m : Fin p, (1 - Polynomial.C (lam m) * Polynomial.X)) :
    Tendsto (fun k : ℕ ↦ principalDet p (fun m _ ↦ c m) (k : ℤ) 0) atTop (nhds 0) ↔
      ∀ m : Fin p, ‖lam m‖ < 1 := by
  rw [← tendsto_principalDet_const_iff_norm_lt_one hp (fun m ↦ (c m : ℂ)) lam hfac]
  have hcoe : (fun k : ℕ ↦ principalDet p (fun m _ ↦ (c m : ℂ)) (k : ℤ) 0) =
      fun k : ℕ ↦ ((principalDet p (fun m _ ↦ c m) (k : ℤ) 0 : ℝ) : ℂ) :=
    funext fun k ↦ (map_principalDet Complex.ofRealHom p (fun m _ ↦ c m) (k : ℤ) 0).symm
  rw [hcoe]
  exact ⟨fun h ↦ by simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp h,
    fun h ↦ by simpa only [Function.comp_def, Complex.zero_re, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto 0).comp h⟩

end Papers.arxiv_2110_06168

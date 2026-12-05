module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Guccione, Juan José Guccione,
   Christian Valqui, "Cocommutative q-cycle coalgebra structures on the dual of the truncated
   polynomial algebra", arXiv:2107.08340 (v1), https://arxiv.org/abs/2107.08340. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2107_08340.DegreeOneClassification

/-!
# Explicit Degree-One Standard Cycle Coalgebras and Dual Parameter Determination

Following Section 4 (lines 1791–1880) of Guccione, Guccione, and Valqui (`arXiv:2107.08340v1`),
this module formalizes the two explicit families of degree-one standard cycle coalgebras and the
dual parameter-determination remark:

1. **All-ones parameters**: closed-form structure constants
   `p_{ij}^k = δ_{ik} * C(j + k - 1, k - 1)` for `k > 0` (and `δ_{i0} δ_{j0}` for `k = 0`),
   proved via Chu–Vandermonde comultiplicativity, hockey-stick braid symmetry, and uniqueness
   from `{p_{1k}^1}`.
2. **Vanishing higher parameters (`f = 1 + X`)**: explicit computations
   `sccSmallG (1 + X) 1 = X ^ 2 + X`, `sccGSeq (1 + X) 1 k = X ^ (k + 1) + X ^ k`, and
   `sccCoeff (1 + X) 1 i j k = C(i - 1, k - 1) * C(k, i - j)` (with explicit `j ≤ i` guard
   against truncated `ℕ`-subtraction).
3. **Dual parameter determination**: recursive recovery of `{f_j}` (`= p_{1j}^1`) from
   `{g_k}` (`= p_{k1}^1`) via `g(x) f'(x) = f(x) (f(x) - 1)`, showing that `{p_{k1}^1}_{2 ≤ k < n}`
   uniquely determines `f` modulo `X^n` and hence `sccCoalgHom n f 1`.

## Main declarations

* `Papers.arxiv_2107_08340.allOnesParamCoeff`
* `Papers.arxiv_2107_08340.allOnesParamCoeff_zero`
* `Papers.arxiv_2107_08340.allOnesParamCoeff_add`
* `Papers.arxiv_2107_08340.ternarySumLHS_allOnesParamCoeff_symm`
* `Papers.arxiv_2107_08340.structCoeff_sccCoalgHom_allOnes`
* `Papers.arxiv_2107_08340.sccSmallG_one_add_X`
* `Papers.arxiv_2107_08340.sccGSeq_one_add_X`
* `Papers.arxiv_2107_08340.sccCoeff_one_add_X_one`
* `Papers.arxiv_2107_08340.sccCoeff_one_add_X`
* `Papers.arxiv_2107_08340.structCoeff_sccCoalgHom_one_add_X`
* `Papers.arxiv_2107_08340.coeff_f_rec_of_sccSmallG_one`
* `Papers.arxiv_2107_08340.eq_of_sccSmallG_eq_one`

## Source correspondence

* `main.tex` (`arXiv:2107.08340v1`, Section 4, lines 1791–1880):
  * `` (Example 4.7, lines 1791–1812):
    `allOnesParamCoeff`, `allOnesParamCoeff_zero`, `allOnesParamCoeff_add`,
    `ternarySumLHS_allOnesParamCoeff_symm`, `structCoeff_sccCoalgHom_allOnes`.
  * `` (Example 4.8, lines 1814–1862):
    `sccSmallG_one_add_X`, `sccGSeq_one_add_X`, `sccCoeff_one_add_X_one`,
    `sccCoeff_one_add_X`, `structCoeff_sccCoalgHom_one_add_X`.
  * Remark 4.9 (lines 1864–1880):
    `coeff_f_rec_of_sccSmallG_one`, `eq_of_sccSmallG_eq_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08340

open PowerSeries
open scoped TensorProduct Coalgebra

/-! ### 1. Combinatorial Binomial Helpers -/

section BinomialHelpers

private lemma sum_range_choose_add (k j : ℕ) :
    ∑ b ∈ Finset.range (j + 1), Nat.choose (b + k) k = Nat.choose (j + k + 1) (k + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, show j + 1 + k = j + k + 1 by omega, add_comm,
      ← Nat.choose_succ_succ]

private lemma sum_range_choose_eq (m r : ℕ) :
    ∑ l ∈ Finset.range m, Nat.choose l r = Nat.choose m (r + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

private lemma sum_antidiagonal_choose_add (l h j : ℕ) :
    ∑ ab ∈ Finset.antidiagonal j, Nat.choose (ab.1 + l) l * Nat.choose (ab.2 + h) h =
      Nat.choose (j + l + h + 1) (l + h + 1) := by
  induction l generalizing j with
  | zero =>
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have h1 : ∑ x ∈ Finset.range (j + 1),
        Nat.choose (x + 0) 0 * Nat.choose (j - x + h) h =
          ∑ b ∈ Finset.range (j + 1), Nat.choose (b + h) h := by
      refine Finset.sum_bij (fun x _ ↦ j - x) (fun x hx ↦ ?_) (fun a ha b hb hab ↦ ?_)
        (fun b hb ↦ ⟨j - b, ?_, ?_⟩) (fun x _ ↦ by simp)
      · rw [Finset.mem_range] at hx ⊢; omega
      · rw [Finset.mem_range] at ha hb; omega
      · rw [Finset.mem_range] at hb ⊢; omega
      · rw [Finset.mem_range] at hb; omega
    rw [h1, sum_range_choose_add, add_zero, zero_add]
  | succ l ihl =>
    induction j with
    | zero => simp
    | succ j ihj =>
      rw [Finset.Nat.sum_antidiagonal_succ]
      have hterm : ∑ ab ∈ Finset.antidiagonal j,
          Nat.choose (ab.1 + 1 + (l + 1)) (l + 1) * Nat.choose (ab.2 + h) h =
            ∑ ab ∈ Finset.antidiagonal j,
              Nat.choose (ab.1 + 1 + l) l * Nat.choose (ab.2 + h) h +
            ∑ ab ∈ Finset.antidiagonal j,
              Nat.choose (ab.1 + (l + 1)) (l + 1) * Nat.choose (ab.2 + h) h := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ab _ ↦ ?_
        have hstep : Nat.choose (ab.1 + 1 + (l + 1)) (l + 1) =
            Nat.choose (ab.1 + 1 + l) l + Nat.choose (ab.1 + (l + 1)) (l + 1) := by
          rw [show ab.1 + 1 + (l + 1) = (ab.1 + l + 1) + 1 by omega,
            show ab.1 + 1 + l = ab.1 + l + 1 by omega,
            show ab.1 + (l + 1) = ab.1 + l + 1 by omega, Nat.choose_succ_succ]
        rw [hstep, add_mul]
      rw [hterm, ihj]
      have hl_succ := ihl (j + 1)
      rw [Finset.Nat.sum_antidiagonal_succ] at hl_succ
      simp only [zero_add, Nat.choose_self, one_mul] at hl_succ ⊢
      have hcomb : Nat.choose (j + 1 + h) h +
          ∑ ab ∈ Finset.antidiagonal j,
            Nat.choose (ab.1 + 1 + l) l * Nat.choose (ab.2 + h) h =
          Nat.choose (j + 1 + l + h + 1) (l + h + 1) := hl_succ
      rw [← add_assoc, hcomb, show j + (l + 1) + h + 1 = j + 1 + l + h + 1 by omega,
        show l + 1 + h + 1 = (l + h + 1) + 1 by omega, ← Nat.choose_succ_succ,
        show j + 1 + (l + 1) + h + 1 = j + 1 + l + h + 1 + 1 by omega]

end BinomialHelpers

/-! ### 2. All-Ones Parameter Standard Cycle Coalgebra -/

section AllOnesExample

variable {K : Type*} [Field K]

/-- Closed-form structure constants for the degree-one standard cycle coalgebra with all
parameters `p_{1j}^1 = 1`: `δ_{ik} * C(j + k - 1, k - 1)` for `k > 0` and `δ_{i0} δ_{j0}` for
`k = 0`. -/
def allOnesParamCoeff (i j k : ℕ) : K :=
  if i = k then
    if k = 0 then (if j = 0 then 1 else 0) else (Nat.choose (j + k - 1) (k - 1) : K)
  else 0

theorem allOnesParamCoeff_def (i j k : ℕ) :
    allOnesParamCoeff (K := K) i j k =
      if i = k then
        if k = 0 then (if j = 0 then 1 else 0) else (Nat.choose (j + k - 1) (k - 1) : K)
      else 0 := by rfl

@[simp] theorem allOnesParamCoeff_zero (i j : ℕ) :
    allOnesParamCoeff (K := K) i j 0 = if i + j = 0 then 1 else 0 := by
  rw [allOnesParamCoeff_def]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · simp [Nat.ne_of_gt hi]

@[simp] theorem allOnesParamCoeff_one (j : ℕ) :
    allOnesParamCoeff (K := K) 1 j 1 = 1 := by
  simp [allOnesParamCoeff_def]

@[simp] theorem allOnesParamCoeff_of_ne {i j k : ℕ} (h : i ≠ k) :
    allOnesParamCoeff (K := K) i j k = 0 := by
  rw [allOnesParamCoeff_def, ite_eq_right_iff.mpr fun heq ↦ absurd heq h]

/-- Comultiplicative Cauchy convolution identity for `allOnesParamCoeff`. -/
theorem allOnesParamCoeff_add (i j l h : ℕ) :
    allOnesParamCoeff (K := K) i j (l + h) =
      ∑ ab ∈ Finset.antidiagonal i, ∑ cd ∈ Finset.antidiagonal j,
        allOnesParamCoeff ab.1 cd.1 l * allOnesParamCoeff ab.2 cd.2 h := by
  by_cases hi : i = l + h
  · subst hi
    rw [Finset.sum_eq_single (l, h)]
    · rcases l with _ | l'
      · simp only [zero_add]
        rw [Finset.sum_eq_single (0, j)]
        · simp
        · intro cd hcd hne
          have hcd' := Finset.mem_antidiagonal.mp hcd
          have hc0 : cd.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by omega))
          rw [allOnesParamCoeff_zero, ite_eq_right_iff.mpr (by omega), zero_mul]
        · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (zero_add j)) hm
      · rcases h with _ | h'
        · simp only [add_zero]
          rw [Finset.sum_eq_single (j, 0)]
          · simp
          · intro cd hcd hne
            have hcd' := Finset.mem_antidiagonal.mp hcd
            have hd0 : cd.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by omega) h0)
            rw [allOnesParamCoeff_zero, ite_eq_right_iff.mpr (by omega), mul_zero]
          · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (add_zero j)) hm
        · simp only [allOnesParamCoeff_def, ↓reduceIte, Nat.succ_ne_zero, Nat.add_eq_zero_iff,
            false_and, Nat.add_sub_cancel]
          have hcast := congrArg (Nat.cast (R := K)) (sum_antidiagonal_choose_add l' h' j)
          push_cast at hcast
          rw [show j + (l' + 1 + (h' + 1)) - 1 = j + l' + h' + 1 by omega,
            show l' + 1 + (h' + 1) - 1 = l' + h' + 1 by omega, ← hcast]
          refine Finset.sum_congr rfl fun cd _ ↦ ?_
          rw [show cd.1 + (l' + 1) - 1 = cd.1 + l' by omega,
            show cd.2 + (h' + 1) - 1 = cd.2 + h' by omega]
    · intro ab hab hne
      have hab' := Finset.mem_antidiagonal.mp hab
      refine Finset.sum_eq_zero fun cd _ ↦ ?_
      by_cases ha : ab.1 = l
      · have hb : ab.2 ≠ h := fun h2 ↦ hne (Prod.ext ha h2)
        rw [allOnesParamCoeff_of_ne hb, mul_zero]
      · rw [allOnesParamCoeff_of_ne ha, zero_mul]
    · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (rfl : (l, h).1 + (l, h).2 = l + h)) hm
  · rw [allOnesParamCoeff_of_ne hi]
    symm
    refine Finset.sum_eq_zero fun ab hab ↦ Finset.sum_eq_zero fun cd _ ↦ ?_
    have hab' := Finset.mem_antidiagonal.mp hab
    by_cases ha : ab.1 = l
    · have hb : ab.2 ≠ h := fun h2 ↦ hi (by omega)
      rw [allOnesParamCoeff_of_ne hb, mul_zero]
    · rw [allOnesParamCoeff_of_ne ha, zero_mul]

private lemma ternarySumLHS_allOnesParamCoeff_eval (i j k : ℕ) :
    ternarySumLHS (allOnesParamCoeff (K := K)) (allOnesParamCoeff (K := K))
        (allOnesParamCoeff (K := K)) i j k 1 =
      if i = 1 then
        if k = 0 ∨ j = 0 then 1 else (Nat.choose (j + k) j : K)
      else 0 := by
  rw [ternarySumLHS_def]
  have hcollapse : ∀ ab ∈ Finset.antidiagonal j,
      ∑ h ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (k + 1),
          allOnesParamCoeff (K := K) i ab.1 h * allOnesParamCoeff k ab.2 l *
            allOnesParamCoeff h l 1 =
        allOnesParamCoeff (K := K) i ab.1 i * allOnesParamCoeff k ab.2 k *
          allOnesParamCoeff i k 1 := by
    intro ab _
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single k]
      · intro l _ hlk; rw [allOnesParamCoeff_of_ne hlk.symm, mul_zero, zero_mul]
      · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hm
    · intro h _ hhi
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [allOnesParamCoeff_of_ne hhi.symm, zero_mul, zero_mul]
    · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self i)) hm
  rw [Finset.sum_congr rfl hcollapse]
  by_cases hi : i = 1
  · subst hi
    simp only [↓reduceIte, allOnesParamCoeff_one, one_mul, mul_one]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hreindex :
        ∑ x ∈ Finset.range (j + 1), allOnesParamCoeff (K := K) k (j - x) k =
          ∑ b ∈ Finset.range (j + 1), allOnesParamCoeff (K := K) k b k := by
      refine Finset.sum_bij (fun x _ ↦ j - x) (fun x hx ↦ ?_) (fun a ha b hb hab ↦ ?_)
        (fun b hb ↦ ⟨j - b, ?_, ?_⟩) (fun _ _ ↦ rfl)
      · rw [Finset.mem_range] at hx ⊢; omega
      · rw [Finset.mem_range] at ha hb; omega
      · rw [Finset.mem_range] at hb ⊢; omega
      · rw [Finset.mem_range] at hb; omega
    rw [hreindex]
    rcases k with _ | k'
    · simp only [true_or, ↓reduceIte]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb0; simp [allOnesParamCoeff_def, hb0]
      · intro hm; exact absurd (Finset.mem_range.mpr (Nat.succ_pos j)) hm
    · rcases j with _ | j'
      · simp [allOnesParamCoeff_def]
      · simp only [Nat.succ_ne_zero, or_self, ↓reduceIte]
        have hcast := congrArg (Nat.cast (R := K)) (sum_range_choose_add k' (j' + 1))
        push_cast at hcast
        have hsymm : Nat.choose (j' + 1 + k' + 1) (k' + 1) =
            Nat.choose (j' + 1 + (k' + 1)) (j' + 1) := by
          rw [show j' + 1 + k' + 1 = j' + 1 + (k' + 1) by omega,
            ← Nat.choose_symm_add]
        rw [← hsymm, ← hcast]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [allOnesParamCoeff_def, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
        rw [show b + (k' + 1) - 1 = b + k' by omega]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    exact Finset.sum_eq_zero fun ab _ ↦ by rw [allOnesParamCoeff_of_ne hi, mul_zero]

/-- Involutive braid symmetry for `allOnesParamCoeff` via the hockey-stick identity. -/
theorem ternarySumLHS_allOnesParamCoeff_symm (i j k : ℕ) :
    ternarySumLHS (allOnesParamCoeff (K := K)) (allOnesParamCoeff (K := K))
        (allOnesParamCoeff (K := K)) i j k 1 =
      ternarySumRHS (allOnesParamCoeff (K := K)) (allOnesParamCoeff (K := K))
        (allOnesParamCoeff (K := K)) i j k 1 := by
  rw [ternarySumRHS_eq_ternarySumLHS, ternarySumLHS_allOnesParamCoeff_eval,
    ternarySumLHS_allOnesParamCoeff_eval]
  split_ifs with hi h1 h2 h2
  · rfl
  · exfalso; exact h2 h1.symm
  · exfalso; exact h1 h2.symm
  · congr 1; rw [add_comm j k, Nat.choose_symm_add]
  · rfl

/-- Closed-form identification of the structure constants of the degree-one standard cycle
coalgebra with all parameters `p_{1j}^1 = 1`. -/
theorem structCoeff_sccCoalgHom_allOnes [CharZero K] {n : ℕ} (hn : 2 ≤ n)
    {i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) :
    structCoeff (sccCoalgHom n (sccParamPoly n 1 (fun _ ↦ (1 : K))) 1).toLinearMap i j k =
      allOnesParamCoeff i j k := by
  let q : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n :=
    coalgHomOfStructCoeff n (allOnesParamCoeff (K := K))
      (fun u _ v _ ↦ allOnesParamCoeff_zero u v)
      (fun u hu v _ l _ h _ ↦ by
        rw [← allOnesParamCoeff_add]
        split_ifs with hlt
        · rfl
        · exact (allOnesParamCoeff_of_ne (by omega)).symm)
  have hqcoeff : ∀ u < n, ∀ v < n, ∀ w < n,
      structCoeff q.toLinearMap u v w = allOnesParamCoeff u v w :=
    fun _ hu _ hv _ hw ↦ structCoeff_coalgHomOfStructCoeff n _ _ _ hu hv hw
  have hq10 : structCoeff q.toLinearMap 1 0 1 ≠ 0 := by
    rw [hqcoeff 1 (by omega) 0 (by omega) 1 (by omega), allOnesParamCoeff_one]
    exact one_ne_zero
  have hqcyc : IsCycleCoalgebra q := by
    rw [isCycleCoalgebra_iff_structCoeff_one hn hq10]
    intro a ha b hb c hc
    have hlhs : ∀ x < n, ∀ y < n, ∀ z < n,
        ternarySumLHS (structCoeff q.toLinearMap) (structCoeff q.toLinearMap)
            (structCoeff q.toLinearMap) x y z 1 =
          ternarySumLHS (allOnesParamCoeff (K := K)) (allOnesParamCoeff (K := K))
            (allOnesParamCoeff (K := K)) x y z 1 := by
      intro x hx y hy z hz
      rw [ternarySumLHS_def, ternarySumLHS_def]
      refine Finset.sum_congr rfl fun ab hab ↦ Finset.sum_congr rfl fun h hh ↦
        Finset.sum_congr rfl fun l hl ↦ ?_
      have hab' := Finset.mem_antidiagonal.mp hab
      have hh' := Finset.mem_range.mp hh
      have hl' := Finset.mem_range.mp hl
      rw [hqcoeff x hx ab.1 (by omega) h (by omega), hqcoeff z hz ab.2 (by omega) l (by omega),
        hqcoeff h (by omega) l (by omega) 1 (by omega)]
    rw [hlhs a ha b hb c hc, ternarySumRHS_eq_ternarySumLHS, hlhs a ha c hc b hb]
    simpa only [ternarySumRHS_eq_ternarySumLHS] using
      ternarySumLHS_allOnesParamCoeff_symm (K := K) a b c
  have hstd : IsStandardParamSeries (sccParamPoly n 1 (fun _ ↦ (1 : K))) 1 :=
    isStandardParamSeries_sccParamPoly le_rfl (by omega) rfl
  have hscyc : IsCycleCoalgebra (sccCoalgHom n (sccParamPoly n 1 (fun _ ↦ (1 : K))) 1) :=
    isCycleCoalgebra_sccCoalgHom hn hstd
  have h11 : structCoeff (sccCoalgHom n (sccParamPoly n 1 (fun _ ↦ (1 : K))) 1).toLinearMap
      1 1 1 ≠ 0 := by
    rw [structCoeff_sccCoalgHom_one_one hn hstd (by omega), coeff_sccParamPoly]
    simp [show 1 < n by omega]
  have heq := (eq_of_structCoeff_one_eq_of_one_one_ne_zero hn
    ((isCycleCoalgebra_iff_isQCycleCoalgebra _).mp hscyc)
    ((isCycleCoalgebra_iff_isQCycleCoalgebra _).mp hqcyc) h11 fun v hv1 hvn ↦ by
      rw [structCoeff_sccCoalgHom_one_one hn hstd hvn, coeff_sccParamPoly,
        hqcoeff 1 (by omega) v hvn 1 (by omega), allOnesParamCoeff_one]
      simp [show v ≠ 0 by omega, hv1, hvn]).1
  rw [heq, hqcoeff i hi j hj k hk]

end AllOnesExample

/-! ### 3. Vanishing Higher Parameters (`f = 1 + X`) -/

section VanishingParamsExample

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private lemma isStandardParamSeries_one_add_X :
    IsStandardParamSeries (1 + X : PowerSeries K) 1 := by
  simpa only [pow_one] using isStandardParamSeries_one_add_X_pow (K := K) (v₀ := 1) le_rfl

/-- Explicit computation `sccSmallG (1 + X) 1 = X ^ 2 + X`. -/
theorem sccSmallG_one_add_X :
    sccSmallG (1 + X : PowerSeries K) 1 = X ^ 2 + X := by
  have h := isStandardParamSeries_one_add_X (K := K) |>.sccSmallG_mul_derivative
  have hderiv : derivative (1 + X : PowerSeries K) = 1 := by
    rw [map_add, derivative_one, derivative_X, zero_add]
  rw [hderiv, mul_one, pow_one, add_sub_cancel_left] at h
  rw [h]; ring

/-- Explicit formula `sccGSeq (1 + X) 1 k = X ^ (k + 1) + X ^ k` for `k ≥ 1`. -/
theorem sccGSeq_one_add_X {k : ℕ} (hk : 1 ≤ k) :
    sccGSeq (1 + X : PowerSeries K) 1 k = X ^ (k + 1) + X ^ k := by
  induction k with
  | zero => omega
  | succ v ih =>
    rcases v with _ | v'
    · rw [isStandardParamSeries_one_add_X (K := K) |>.sccGSeq_self, sccSmallG_one_add_X]; simp
    · set m := v' + 1
      have hm1 : 1 ≤ m := by omega
      have hrec := nsmul_sccGSeq_succ (1 + X : PowerSeries K) 1 m
      have hcoeff_one_add_X :
          ∀ t ≥ 1, coeff t (1 + X : PowerSeries K) = if t = 1 then 1 else 0 := by
        intro t ht
        rw [map_add, coeff_one, ite_eq_right_iff.mpr (by omega), zero_add, coeff_X]
      have hsum1 :
          ∑ l ∈ Finset.Iic m,
              (((m - l + 1 : ℕ) : K) * coeff (m - l + 1) (1 + X)) •
                derivative (sccGSeq (1 + X : PowerSeries K) 1 l) =
            derivative (X ^ (m + 1) + X ^ m : PowerSeries K) := by
        rw [Finset.sum_eq_single m]
        · rw [Nat.sub_self, zero_add, hcoeff_one_add_X 1 le_rfl, ih hm1]; simp
        · intro l hl hne
          rw [Finset.mem_Iic] at hl
          rw [hcoeff_one_add_X (m - l + 1) (by omega),
            ite_eq_right_iff.mpr (by omega), mul_zero, zero_smul]
        · intro hm; exact absurd (Finset.mem_Iic.mpr le_rfl) hm
      have hsum2 :
          ∑ l ∈ Finset.Icc 1 m,
              (coeff (m - l + 1) (1 + X) * (l : K)) • sccGSeq (1 + X : PowerSeries K) 1 l =
            (m : K) • (X ^ (m + 1) + X ^ m : PowerSeries K) := by
        rw [Finset.sum_eq_single m]
        · rw [Nat.sub_self, zero_add, hcoeff_one_add_X 1 le_rfl, ih hm1]; simp
        · intro l hl hne
          rw [Finset.mem_Icc] at hl
          rw [hcoeff_one_add_X (m - l + 1) (by omega),
            ite_eq_right_iff.mpr (by omega), zero_mul, zero_smul]
        · intro hm; exact absurd (Finset.mem_Icc.mpr ⟨hm1, le_rfl⟩) hm
      rw [hsum1, hsum2, sccSmallG_one_add_X] at hrec
      have hderiv :
          derivative (X ^ (m + 1) + X ^ m : PowerSeries K) =
            ((m + 1 : ℕ) : K) • X ^ m + (m : K) • X ^ (m - 1) := by
        ext d
        simp only [map_add, coeff_derivative, coeff_X_pow, coeff_smul, smul_eq_mul]
        rcases m with _ | m'
        · omega
        · simp only [Nat.add_sub_cancel]
          split_ifs <;> first | omega | (subst_vars; push_cast; ring)
      have hcalc :
          (X ^ 2 + X : PowerSeries K) *
              (((m + 1 : ℕ) : K) • X ^ m + (m : K) • X ^ (m - 1)) -
            (m : K) • (X ^ (m + 1) + X ^ m) =
          ((m + 1 : ℕ) : K) • (X ^ (m + 2) + X ^ (m + 1)) := by
        have hX1 : (X : PowerSeries K) ^ 2 * X ^ (m - 1) = X ^ (m + 1) := by
          rw [← pow_add, show 2 + (m - 1) = m + 1 by omega]
        have hX2 : (X : PowerSeries K) * X ^ (m - 1) = X ^ m := by
          rw [← pow_succ', show m - 1 + 1 = m by omega]
        ext d
        simp only [map_sub, map_add, coeff_smul, smul_eq_mul, mul_add, add_mul, mul_smul_comm,
          hX1, hX2, ← pow_add, show 2 + m = m + 2 by omega,
          show (X : PowerSeries K) * X ^ m = X ^ (m + 1) by rw [← pow_succ']]
        push_cast; ring
      rw [hderiv, hcalc] at hrec
      have hm_ne : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hinv := congrArg (((m + 1 : ℕ) : K)⁻¹ • ·) hrec
      simpa only [inv_smul_smul₀ hm_ne] using hinv

/-- Degree-one output coefficients for `f = 1 + X`: `sccCoeff (1 + X) 1 i j 1 = C(1, i - j)`
when `j ≤ i` and `0` otherwise (`i + j > 0`). -/
theorem sccCoeff_one_add_X_one {i j : ℕ} (hij : 0 < i + j) :
    sccCoeff (1 + X : PowerSeries K) 1 i j 1 =
      if j ≤ i then (Nat.choose 1 (i - j) : K) else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simp only [sccCoeff_zero_mid, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    rcases i with _ | _ | i'
    · omega
    · simp
    · simp [Nat.choose_eq_zero_of_lt (by omega : 1 < i' + 2)]
  · rw [sccCoeff_one, bivarCoeff_sccBigG, sccGSeq_one_add_X hjpos, map_add, coeff_X_pow,
      coeff_X_pow]
    by_cases hji : j ≤ i
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hji h]
      rcases show i - j = 0 ∨ i - j = 1 ∨ 2 ≤ i - j by omega with h0 | h1 | h2
      · have hij_eq : i = j := by omega
        subst hij_eq; simp
      · have hij_eq : i = j + 1 := by omega
        subst hij_eq; simp
      · rw [Nat.choose_eq_zero_of_lt (by omega : 1 < i - j), Nat.cast_zero,
          ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), add_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji, ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega), add_zero]

private lemma sccCoeff_one_add_X_aux :
    ∀ k, 1 ≤ k → ∀ i, 1 ≤ i → ∀ j,
      sccCoeff (1 + X : PowerSeries K) 1 i j k =
        if j ≤ i then ((Nat.choose (i - 1) (k - 1) * Nat.choose k (i - j) : ℕ) : K) else 0 := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ i hi j
    rcases k with _ | k'
    · simpa using sccCoeff_one_add_X_one (K := K) (i := i) (j := j) (by omega)
    · set m := k' + 1
      have hm1 : 1 ≤ m := by omega
      rw [sccCoeff_succ]
      have hterm : ∀ ab ∈ Finset.antidiagonal i,
          ∑ cd ∈ Finset.antidiagonal j,
              sccCoeff (1 + X : PowerSeries K) 1 ab.1 cd.1 1 *
                sccCoeff (1 + X : PowerSeries K) 1 ab.2 cd.2 m =
            if 1 ≤ ab.1 ∧ 1 ≤ ab.2 then
              if j ≤ i then
                ((Nat.choose (ab.2 - 1) (m - 1) *
                  (Nat.choose m (i - j) +
                    if j < i then Nat.choose m (i - j - 1) else 0) : ℕ) : K)
              else 0
            else 0 := by
        intro ab hab
        have hab' := Finset.mem_antidiagonal.mp hab
        by_cases hpos : 1 ≤ ab.1 ∧ 1 ≤ ab.2
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
          have hcd_zero : ∀ cd ∈ Finset.antidiagonal j,
              cd.1 ≠ ab.1 → cd.1 ≠ ab.1 - 1 →
                sccCoeff (1 + X : PowerSeries K) 1 ab.1 cd.1 1 *
                  sccCoeff (1 + X : PowerSeries K) 1 ab.2 cd.2 m = 0 := by
            intro cd _ h1 h2
            rw [sccCoeff_one_add_X_one (by omega)]
            split_ifs with hle
            · rw [Nat.choose_eq_zero_of_lt (by omega : 1 < ab.1 - cd.1), Nat.cast_zero, zero_mul]
            · rw [zero_mul]
          have hpair :
              ∑ cd ∈ Finset.antidiagonal j,
                  sccCoeff (1 + X : PowerSeries K) 1 ab.1 cd.1 1 *
                    sccCoeff (1 + X : PowerSeries K) 1 ab.2 cd.2 m =
                (if ab.1 ≤ j then sccCoeff (1 + X : PowerSeries K) 1 ab.2 (j - ab.1) m else 0) +
                (if ab.1 - 1 ≤ j then
                  sccCoeff (1 + X : PowerSeries K) 1 ab.2 (j - (ab.1 - 1)) m else 0) := by
            have h1val : sccCoeff (1 + X : PowerSeries K) 1 ab.1 ab.1 1 = 1 := by
              rw [sccCoeff_one_add_X_one (by omega)]; simp
            have h2val : sccCoeff (1 + X : PowerSeries K) 1 ab.1 (ab.1 - 1) 1 = 1 := by
              rw [sccCoeff_one_add_X_one (by omega), ite_eq_left_iff.mpr (by omega),
                show ab.1 - (ab.1 - 1) = 1 by omega]; simp
            let S : Finset (ℕ × ℕ) :=
              (if ab.1 ≤ j then {(ab.1, j - ab.1)} else ∅) ∪
                (if ab.1 - 1 ≤ j then {(ab.1 - 1, j - (ab.1 - 1))} else ∅)
            have hSsub : S ⊆ Finset.antidiagonal j := by
              intro cd hcd
              simp only [S, Finset.mem_union] at hcd
              rcases hcd with h1 | h2
              · split_ifs at h1 with hle
                · rw [Finset.mem_singleton] at h1; subst h1
                  exact Finset.mem_antidiagonal.mpr (by omega)
                · simp at h1
              · split_ifs at h2 with hle
                · rw [Finset.mem_singleton] at h2; subst h2
                  exact Finset.mem_antidiagonal.mpr (by omega)
                · simp at h2
            rw [← Finset.sum_subset hSsub]
            · have hdisj : Disjoint
                  (if ab.1 ≤ j then ({(ab.1, j - ab.1)} : Finset (ℕ × ℕ)) else ∅)
                  (if ab.1 - 1 ≤ j then {(ab.1 - 1, j - (ab.1 - 1))} else ∅) := by
                split_ifs <;> simp [show ab.1 ≠ ab.1 - 1 by omega]
              rw [Finset.sum_union hdisj]
              congr 1
              · split_ifs with hle
                · rw [Finset.sum_singleton, h1val, one_mul]
                · rw [Finset.sum_empty]
              · split_ifs with hle
                · rw [Finset.sum_singleton, h2val, one_mul]
                · rw [Finset.sum_empty]
            · intro cd hcd hnot
              have hcd' := Finset.mem_antidiagonal.mp hcd
              refine hcd_zero cd hcd ?_ ?_
              · intro heq; apply hnot
                simp only [S, Finset.mem_union]
                have hcd_eq : cd = (ab.1, j - ab.1) := Prod.ext heq (by omega)
                exact Or.inl (by simp [show ab.1 ≤ j by omega, hcd_eq])
              · intro heq; apply hnot
                simp only [S, Finset.mem_union]
                have hcd_eq : cd = (ab.1 - 1, j - (ab.1 - 1)) := Prod.ext heq (by omega)
                exact Or.inr (by simp [show ab.1 - 1 ≤ j by omega, hcd_eq])
          rw [hpair]
          by_cases hji : j ≤ i
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hji h]
            have ht1 :
                (if ab.1 ≤ j then sccCoeff (1 + X : PowerSeries K) 1 ab.2 (j - ab.1) m else 0) =
                  ((Nat.choose (ab.2 - 1) (m - 1) * Nat.choose m (i - j) : ℕ) : K) := by
              split_ifs with hle
              · rw [ih hm1 ab.2 hpos.2 (j - ab.1), ite_eq_left_iff.mpr (by omega),
                  show ab.2 - (j - ab.1) = i - j by omega]
              · symm
                by_cases hbm : ab.2 < m
                · rw [Nat.choose_eq_zero_of_lt (by omega : ab.2 - 1 < m - 1), zero_mul,
                    Nat.cast_zero]
                · rw [Nat.choose_eq_zero_of_lt (by omega : m < i - j), mul_zero, Nat.cast_zero]
            have ht2 :
                (if ab.1 - 1 ≤ j then
                    sccCoeff (1 + X : PowerSeries K) 1 ab.2 (j - (ab.1 - 1)) m else 0) =
                  if j < i then
                    ((Nat.choose (ab.2 - 1) (m - 1) * Nat.choose m (i - j - 1) : ℕ) : K)
                  else 0 := by
              by_cases hlt : j < i
              · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
                split_ifs with hle
                · rw [ih hm1 ab.2 hpos.2 (j - (ab.1 - 1)), ite_eq_left_iff.mpr (by omega),
                    show ab.2 - (j - (ab.1 - 1)) = i - j - 1 by omega]
                · symm
                  by_cases hbm : ab.2 < m
                  · rw [Nat.choose_eq_zero_of_lt (by omega : ab.2 - 1 < m - 1), zero_mul,
                      Nat.cast_zero]
                  · rw [Nat.choose_eq_zero_of_lt (by omega : m < i - j - 1), mul_zero,
                      Nat.cast_zero]
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
                split_ifs with hle
                · rw [ih hm1 ab.2 hpos.2 (j - (ab.1 - 1)), ite_eq_right_iff.mpr (by omega)]
                · rfl
            rw [ht1, ht2]
            split_ifs <;> push_cast <;> ring
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji]
            have h1 : (if ab.1 ≤ j then
                sccCoeff (1 + X : PowerSeries K) 1 ab.2 (j - ab.1) m else 0) = 0 := by
              split_ifs with hle
              · rw [ih hm1 ab.2 hpos.2 (j - ab.1), ite_eq_right_iff.mpr (by omega)]
              · rfl
            have h2 : (if ab.1 - 1 ≤ j then
                sccCoeff (1 + X : PowerSeries K) 1 ab.2 (j - (ab.1 - 1)) m else 0) = 0 := by
              split_ifs with hle
              · rw [ih hm1 ab.2 hpos.2 (j - (ab.1 - 1)), ite_eq_right_iff.mpr (by omega)]
              · rfl
            rw [h1, h2, add_zero]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpos]
          refine Finset.sum_eq_zero fun cd _ ↦ ?_
          by_cases ha1 : ab.1 = 0
          · rw [ha1, sccCoeff_zero_left, zero_mul]
          · have ha2 : ab.2 = 0 := by omega
            rw [ha2, sccCoeff_eq_zero_of_lt _ _ (by omega : 0 < m), mul_zero]
      rw [Finset.sum_congr rfl hterm]
      by_cases hji : j ≤ i
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hji h]
        have hsum_range :
            ∑ ab ∈ Finset.antidiagonal i,
                (if 1 ≤ ab.1 ∧ 1 ≤ ab.2 then
                  if j ≤ i then
                    ((Nat.choose (ab.2 - 1) (m - 1) *
                      (Nat.choose m (i - j) +
                        if j < i then Nat.choose m (i - j - 1) else 0) : ℕ) : K)
                  else 0
                else 0) =
              ((Nat.choose (i - 1) m *
                (Nat.choose m (i - j) +
                  if j < i then Nat.choose m (i - j - 1) else 0) : ℕ) : K) := by
          simp only [hji, ↓reduceIte]
          have hfilt :
              ∑ ab ∈ Finset.antidiagonal i,
                  (if 1 ≤ ab.1 ∧ 1 ≤ ab.2 then
                    ((Nat.choose (ab.2 - 1) (m - 1) *
                      (Nat.choose m (i - j) +
                        if j < i then Nat.choose m (i - j - 1) else 0) : ℕ) : K)
                  else 0) =
                ∑ l ∈ Finset.range (i - 1),
                  ((Nat.choose l (m - 1) *
                    (Nat.choose m (i - j) +
                      if j < i then Nat.choose m (i - j - 1) else 0) : ℕ) : K) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun ab _ ↦ ab.2 - 1) (fun ab hab ↦ ?_) (fun a ha b hb h ↦ ?_)
              (fun l hl ↦ ⟨(i - (l + 1), l + 1), ?_, ?_⟩) (fun _ _ ↦ rfl)
            · simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hab
              rw [Finset.mem_range]; omega
            · simp only [Finset.mem_filter, Finset.mem_antidiagonal] at ha hb
              exact Prod.ext (by omega) (by omega)
            · rw [Finset.mem_range] at hl
              simp only [Finset.mem_filter, Finset.mem_antidiagonal]; omega
            · rfl
          rw [hfilt]
          have hhs := congrArg (Nat.cast (R := K)) (sum_range_choose_eq (i - 1) (m - 1))
          rw [show m - 1 + 1 = m by omega] at hhs
          push_cast at hhs ⊢
          rw [← Finset.sum_mul, hhs]
        rw [hsum_range]
        congr 1
        rw [Nat.add_sub_cancel]
        by_cases hlt : j < i
        · set d := i - j - 1
          have hd : i - j = d + 1 := by omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, hd, add_comm, ← Nat.choose_succ_succ]
        · have hij_eq : i = j := by omega
          subst hij_eq; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji]
        refine Finset.sum_eq_zero fun ab _ ↦ ?_
        simp [hji]

/-- Closed-form structure constants for `f = 1 + X`:
`sccCoeff (1 + X) 1 i j k = C(i - 1, k - 1) * C(k, i - j)` when `j ≤ i` and `0` otherwise
(`i, k ≥ 1`, any `j : ℕ`). -/
theorem sccCoeff_one_add_X {i j k : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k) :
    sccCoeff (1 + X : PowerSeries K) 1 i j k =
      if j ≤ i then ((Nat.choose (i - 1) (k - 1) * Nat.choose k (i - j) : ℕ) : K) else 0 :=
  sccCoeff_one_add_X_aux k hk i hi j

/-- Structure constants of `sccCoalgHom n (1 + X) 1` on indices `< n` with `1 ≤ i, k`. -/
theorem structCoeff_sccCoalgHom_one_add_X {n i j k : ℕ}
    (hi : 1 ≤ i) (hin : i < n) (hjn : j < n) (hk : 1 ≤ k) (hkn : k < n) :
    structCoeff (sccCoalgHom n (1 + X : PowerSeries K) 1).toLinearMap i j k =
      if j ≤ i then ((Nat.choose (i - 1) (k - 1) * Nat.choose k (i - j) : ℕ) : K) else 0 := by
  rw [structCoeff_sccCoalgHom n (1 + X) 1 hin hjn hkn]
  exact sccCoeff_one_add_X hi hk

end VanishingParamsExample

/-! ### 4. Dual Parameter Determination from `{p_{k1}^1}` -/

section DualParameterDetermination

variable {K : Type*} [Field K] [CharZero K]

/-- Inductive recovery of `f_j` (`= p_{1j}^1`) from lower coefficients of `f` and
`g = sccSmallG f 1` (`g_k = p_{k1}^1`) for `j ≥ 2`. -/
theorem coeff_f_rec_of_sccSmallG_one {f : PowerSeries K} (hf : IsStandardParamSeries f 1)
    {j : ℕ} (hj : 2 ≤ j) :
    ((j - 1 : ℕ) : K) * coeff j f =
      (∑ i ∈ Finset.Ico 1 j, coeff i f * coeff (j - i) f) -
        ∑ h ∈ Finset.Ico 1 j, (h : K) * coeff (j - h + 1) (sccSmallG f 1) * coeff h f := by
  have hrel := congrArg (coeff j) hf.sccSmallG_mul_derivative
  rw [pow_one, mul_sub_one, coeff_mul, map_sub, coeff_mul] at hrel
  have hRHS :
      (∑ ab ∈ Finset.antidiagonal j, coeff ab.1 f * coeff ab.2 f) - coeff j f =
        coeff j f + ∑ i ∈ Finset.Ico 1 j, coeff i f * coeff (j - i) f := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ coeff a f * coeff b f),
      Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ (by omega : 0 < j),
      Nat.sub_zero, Nat.sub_self, hf.coeff_zero, one_mul, mul_one]
    ring
  have hLHS :
      ∑ ab ∈ Finset.antidiagonal j, coeff ab.1 (sccSmallG f 1) * coeff ab.2 (derivative f) =
        (j : K) * coeff j f +
          ∑ h ∈ Finset.Ico 1 j, (h : K) * coeff (j - h + 1) (sccSmallG f 1) * coeff h f := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ coeff a (sccSmallG f 1) * coeff b (derivative f)),
      Finset.sum_range_eq_add_Ico _ (by omega : 0 < j + 1),
      coeff_zero_sccSmallG, zero_mul, zero_add]
    have hsplit : Finset.Ico 1 (j + 1) = insert 1 (Finset.Ico 2 (j + 1)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hj_cast : ((j - 1 : ℕ) : K) + 1 = (j : K) := by
      rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]; ring
    rw [hsplit, Finset.sum_insert (by simp), hf.coeff_one_sccSmallG, one_mul,
      coeff_derivative, show j - 1 + 1 = j by omega, hj_cast, mul_comm (coeff j f) (j : K)]
    congr 1
    refine Finset.sum_bij (fun a _ ↦ j - a + 1) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ h ↦ ?_)
      (fun h hh ↦ ⟨j - h + 1, ?_, ?_⟩) (fun a ha ↦ ?_)
    · rw [Finset.mem_Ico] at ha ⊢; omega
    · rw [Finset.mem_Ico] at ha₁ ha₂; omega
    · rw [Finset.mem_Ico] at hh ⊢; omega
    · rw [Finset.mem_Ico] at hh; omega
    · rw [Finset.mem_Ico] at ha
      rw [coeff_derivative, show j - (j - a + 1) + 1 = a by omega]
      push_cast; ring
  rw [hLHS, hRHS] at hrel
  rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
  linear_combination hrel

/-- The dual parameters `{p_{k1}^1}_{2 ≤ k < n}` (`= coeff k (sccSmallG f 1)`) uniquely determine
all coefficients `coeff k f` for `k < n` and hence the standard cycle coalgebra
`sccCoalgHom n f 1`. -/
theorem eq_of_sccSmallG_eq_one {n : ℕ} {f₁ f₂ : PowerSeries K}
    (hf₁ : IsStandardParamSeries f₁ 1) (hf₂ : IsStandardParamSeries f₂ 1)
    (hg : ∀ k, 2 ≤ k → k < n → coeff k (sccSmallG f₁ 1) = coeff k (sccSmallG f₂ 1)) :
    (∀ k < n, coeff k f₁ = coeff k f₂) ∧ sccCoalgHom n f₁ 1 = sccCoalgHom n f₂ 1 := by
  have hcoeff : ∀ k < n, coeff k f₁ = coeff k f₂ := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hkn
      rcases k with _ | _ | k'
      · rw [hf₁.coeff_zero, hf₂.coeff_zero]
      · rw [hf₁.coeff_self, hf₂.coeff_self]
      · set j := k' + 2
        have hj2 : 2 ≤ j := by omega
        have h1 := coeff_f_rec_of_sccSmallG_one hf₁ hj2
        have h2 := coeff_f_rec_of_sccSmallG_one hf₂ hj2
        have hRHS :
            (∑ i ∈ Finset.Ico 1 j, coeff i f₁ * coeff (j - i) f₁) -
                ∑ h ∈ Finset.Ico 1 j,
                  (h : K) * coeff (j - h + 1) (sccSmallG f₁ 1) * coeff h f₁ =
              (∑ i ∈ Finset.Ico 1 j, coeff i f₂ * coeff (j - i) f₂) -
                ∑ h ∈ Finset.Ico 1 j,
                  (h : K) * coeff (j - h + 1) (sccSmallG f₂ 1) * coeff h f₂ := by
          congr 1
          · refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Finset.mem_Ico] at hi
            rw [ih i hi.2 (by omega), ih (j - i) (by omega) (by omega)]
          · refine Finset.sum_congr rfl fun h hh ↦ ?_
            rw [Finset.mem_Ico] at hh
            rw [hg (j - h + 1) (by omega) (by omega), ih h hh.2 (by omega)]
        rw [hRHS, ← h2] at h1
        exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega : j - 1 ≠ 0)) h1
  exact ⟨hcoeff, sccCoalgHom_one_congr_of_coeff_eq hf₁ hcoeff⟩

end DualParameterDetermination

end Papers.arxiv_2107_08340

end

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tania Biswas, Sayantan Maity, Abhijit
   Banerjee, "On transcendental meromorphic solutions of certain types of differential
   equations", arXiv:2103.14893, https://arxiv.org/abs/2103.14893. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14893.Defs
public import Papers.arxiv_2103_14893.Lemmas

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Papers.arxiv_2103_14893.Growth

/-!
# Theorem 2.1 (II): Case `a ≠ 0` for `arXiv:2103.14893`

Formalization of the nonzero-parameter branch (`a ≠ 0`) of Theorem 2.1 from
Tania Biswas, Sayantan Maity, and Abhijit Banerjee, *"On transcendental meromorphic solutions of
certain types of differential equations"*, `arXiv:2103.14893` (2021), proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2103_14893.theorem21_IIA`: nonexistence of meromorphic solutions with finitely
  many poles for `k = 1`, `n ≥ 5`, `deg P_d ≤ n - 4`, `a ≠ 0`.
* `Papers.arxiv_2103_14893.theorem21_IIB`: classification for `k = 2`, `n ≥ 6`,
  `deg P_d ≤ n - 5`, `a ≠ 0` (with repaired `p_1, p_2` swap in branch `(ii)`).
* `Papers.arxiv_2103_14893.theorem21_IIC`: classification for `k ≥ 3`, `n ≥ k + 4`,
  `deg P_d ≤ n - k - 3`, `a ≠ 0` (with repaired permutation indexing).

## Source correspondence

* `main.tex` (`arXiv:2103.14893`):
  - Theorem `2.1` `(IIA)`: `theorem21_IIA`.
  - Theorem `2.1` `(IIB)`: `theorem21_IIB`.
  - Theorem `2.1` `(IIC)`: `theorem21_IIC`.

## Formalization notes

See `README.md ## Formalization Notes` regarding Theorem `2.1` `(IIB)(ii)` (missing `p₁ ↔ p₂`
swap) and Theorem `2.1` `(IIC)` (identity-indexing clash corrected via a permutation `τ`).
-/

public noncomputable section

open Filter MeromorphicOn Polynomial ValueDistribution

namespace Papers.arxiv_2103_14893

private def leadingCoeff21 (a : ℂ) (n : ℕ) (q : RatFunc ℂ) (Q : ℂ[X]) : RatFunc ℂ :=
  RatFunc.C a * q ^ (n - 2) *
    (ratFuncDeriv q + q * algebraMap ℂ[X] (RatFunc ℂ) Q.derivative)

private lemma leadingCoeff21_ne_zero {a : ℂ} (ha : a ≠ 0) (n : ℕ) {q : RatFunc ℂ} (hq : q ≠ 0)
    {Q : ℂ[X]} (hQ : 1 ≤ Q.natDegree) :
    leadingCoeff21 a n q Q ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ hq))
    (ratFuncDeriv_add_mul_poly_deriv_ne_zero hq hQ)
  rw [← RatFunc.C.map_zero]
  exact RatFunc.C_injective.ne ha

private def expIdx21 (d n : ℕ) (j : Fin (d + 3)) : ℕ :=
  if j.val ≤ d then j.val else if j.val = d + 1 then n - 1 else n

private def coeffArr21 (a : ℂ) (n d : ℕ) (q : RatFunc ℂ) (Q : ℂ[X])
    (β : Fin (d + 1) → RatFunc ℂ) (j : Fin (d + 3)) : RatFunc ℂ :=
  if h : j.val ≤ d then β ⟨j.val, Nat.lt_succ_of_le h⟩
  else if j.val = d + 1 then leadingCoeff21 a n q Q
  else q ^ n

private lemma expIdx21_le {d n : ℕ} {j : Fin (d + 3)} (hj : j.val ≤ d) :
    expIdx21 d n j = j.val := by
  simp [expIdx21, hj]

private lemma expIdx21_mid (d n : ℕ) : expIdx21 d n ⟨d + 1, by omega⟩ = n - 1 := by
  simp [expIdx21]

private lemma expIdx21_top (d n : ℕ) : expIdx21 d n ⟨d + 2, by omega⟩ = n := by
  simp [expIdx21]

private lemma coeffArr21_le (a : ℂ) (n d : ℕ) (q : RatFunc ℂ) (Q : ℂ[X])
    (β : Fin (d + 1) → RatFunc ℂ) (j : Fin (d + 1)) :
    coeffArr21 a n d q Q β ⟨j.val, by omega⟩ = β j := by
  have hj : j.val ≤ d := Nat.lt_succ_iff.mp j.isLt
  simp [coeffArr21, hj]

private lemma coeffArr21_mid (a : ℂ) (n d : ℕ) (q : RatFunc ℂ) (Q : ℂ[X])
    (β : Fin (d + 1) → RatFunc ℂ) :
    coeffArr21 a n d q Q β ⟨d + 1, by omega⟩ = leadingCoeff21 a n q Q := by
  simp [coeffArr21]

private lemma coeffArr21_top (a : ℂ) (n d : ℕ) (q : RatFunc ℂ) (Q : ℂ[X])
    (β : Fin (d + 1) → RatFunc ℂ) :
    coeffArr21 a n d q Q β ⟨d + 2, by omega⟩ = q ^ n := by
  simp [coeffArr21]

private lemma nat_smul_sub_nat_smul_natDegree {c₁ c₂ : ℕ} (hne : c₁ ≠ c₂) {Q : ℂ[X]}
    (hQ : 1 ≤ Q.natDegree) :
    1 ≤ ((c₁ : ℂ) • Q - (c₂ : ℂ) • Q).natDegree := by
  have hdiff_ne : ((c₁ : ℂ) - (c₂ : ℂ)) ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_injective.ne hne)
  have heq : (c₁ : ℂ) • Q - (c₂ : ℂ) • Q = Polynomial.C ((c₁ : ℂ) - (c₂ : ℂ)) * Q := by
    rw [← sub_smul, Polynomial.smul_eq_C_mul]
  rw [heq, Polynomial.natDegree_C_mul hdiff_ne]
  exact hQ

private lemma derivative_nat_smul_add_C (c : ℕ) (d : ℂ) (Q : ℂ[X]) :
    ((c : ℂ) • Q + Polynomial.C d).derivative = (c : ℂ) • Q.derivative := by
  rw [Polynomial.derivative_add, Polynomial.derivative_C, add_zero, Polynomial.smul_eq_C_mul,
    Polynomial.derivative_C_mul, Polynomial.smul_eq_C_mul]

private lemma eq_ratFunc_C_exp_mul_of_eq {c : ℂ} {p r : RatFunc ℂ}
    (h : p = RatFunc.C (Complex.exp (-c)) * r) :
    r = RatFunc.C (Complex.exp (-(-c))) * p := by
  rw [neg_neg, h, ← mul_assoc, ← map_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
    map_one, one_mul]

private lemma exists_matching_of_satisfiesEq21 {a : ℂ} (ha : a ≠ 0)
    {P : MvPolynomial ℕ (RatFunc ℂ)} {k : ℕ} (hk : 1 ≤ k) {p : Fin k → RatFunc ℂ}
    {α : Fin k → ℂ[X]} {n : ℕ} (hn : k + 4 ≤ n) (hdeg : P.totalDegree ≤ n - k - 3)
    {f : ℂ → ℂ} (hRHS : HasNonConstDistinctExps p α) (hpoles : HasFinitePoles f)
    (hsat : satisfiesEq21 a P p α n f) :
    ∃ (q : RatFunc ℂ) (Q : ℂ[X]) (β : Fin (P.totalDegree + 1) → RatFunc ℂ)
      (inj : Fin k ↪ Fin (P.totalDegree + 3)),
      q ≠ 0 ∧ 1 ≤ Q.natDegree ∧
      (f =ᶠ[codiscrete ℂ] fun z ↦ evalRatFunc q z * Complex.exp (Q.eval z)) ∧
      (evalRatDiffPoly P f =ᶠ[codiscrete ℂ] fun z ↦
        ∑ j : Fin (P.totalDegree + 1),
          evalRatFunc (β j) z * Complex.exp (((j.val : ℂ) • Q).eval z)) ∧
      (∀ i : Fin k,
        coeffArr21 a n P.totalDegree q Q β (inj i) ≠ 0 ∧ ∃ c : ℂ,
          α i = (expIdx21 P.totalDegree n (inj i) : ℂ) • Q + Polynomial.C c ∧
          p i = RatFunc.C (Complex.exp (-c)) * coeffArr21 a n P.totalDegree q Q β (inj i)) ∧
      (∀ j : Fin (P.totalDegree + 3),
        j ∉ Set.range inj → coeffArr21 a n P.totalDegree q Q β j = 0) := by
  obtain ⟨q, Q, hq, hQ, hfg⟩ :=
    exists_evalRatFunc_mul_cexp_poly_of_satisfiesEq21 hk hRHS hpoles hsat
      (Or.inr ⟨ha, hn, hdeg⟩)
  set d := P.totalDegree
  obtain ⟨β, hP_sum, h_exp_eq⟩ :=
    exists_exp_poly_eq_of_eq_evalRatFunc_mul_cexp_poly (fun _ ↦ by omega)
      (le_rfl : P.totalDegree ≤ d) hsat hfg
  let γ : Fin (d + 3) → ℂ[X] := fun j ↦ (expIdx21 d n j : ℂ) • Q
  have hexpIdx_inj : ∀ j₁ j₂ : Fin (d + 3), j₁ ≠ j₂ → expIdx21 d n j₁ ≠ expIdx21 d n j₂ := by
    intro j₁ j₂ hj
    have hjval : j₁.val ≠ j₂.val := fun h ↦ hj (Fin.ext h)
    have hd_lt : d < n - 1 := by omega
    have hnm1_lt : n - 1 < n := by omega
    dsimp only [expIdx21]
    split_ifs <;> omega
  have hγ_diff : ∀ j₁ j₂ : Fin (d + 3), j₁ ≠ j₂ → 1 ≤ (γ j₁ - γ j₂).natDegree :=
    fun j₁ j₂ hj ↦ nat_smul_sub_nat_smul_natDegree (hexpIdx_inj j₁ j₂ hj) hQ
  have hsum_pt : ∀ z : ℂ,
      (∑ j : Fin (d + 3), evalRatFunc (coeffArr21 a n d q Q β j) z *
          Complex.exp ((γ j).eval z)) =
        evalRatFunc (q ^ n) z * Complex.exp (((n : ℂ) • Q).eval z) +
          evalRatFunc (leadingCoeff21 a n q Q) z *
            Complex.exp ((((n - 1 : ℕ) : ℂ) • Q).eval z) +
          ∑ j : Fin (d + 1),
            evalRatFunc (β j) z * Complex.exp (((j.val : ℂ) • Q).eval z) := by
    intro z
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hlast2_eq : Fin.last (d + 2) = ⟨d + 2, by omega⟩ := rfl
    have hlast1_eq : (Fin.last (d + 1)).castSucc = ⟨d + 1, by omega⟩ := rfl
    have hinit : ∀ j : Fin (d + 1),
        coeffArr21 a n d q Q β j.castSucc.castSucc = β j ∧
          expIdx21 d n j.castSucc.castSucc = j.val := by
      intro j
      have hj : j.val ≤ d := Nat.lt_succ_iff.mp j.isLt
      exact ⟨coeffArr21_le a n d q Q β j, expIdx21_le (by simpa using hj)⟩
    have hsum_init : (∑ j : Fin (d + 1),
        evalRatFunc (coeffArr21 a n d q Q β j.castSucc.castSucc) z *
          Complex.exp ((γ j.castSucc.castSucc).eval z)) =
        ∑ j : Fin (d + 1), evalRatFunc (β j) z * Complex.exp (((j.val : ℂ) • Q).eval z) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [γ]
      rw [(hinit j).1, (hinit j).2]
    rw [hsum_init]
    dsimp only [γ]
    rw [hlast2_eq, hlast1_eq, coeffArr21_top, expIdx21_top, coeffArr21_mid, expIdx21_mid]
    ring
  have heq : (fun z ↦ ∑ i : Fin k, evalRatFunc (p i) z * Complex.exp ((α i).eval z))
      =ᶠ[codiscrete ℂ]
      fun z ↦ ∑ j : Fin (d + 3),
        evalRatFunc (coeffArr21 a n d q Q β j) z * Complex.exp ((γ j).eval z) := by
    filter_upwards [h_exp_eq] with z hz
    rw [hsum_pt z, ← expRatSum_def]
    exact hz.symm
  obtain ⟨hp_ne, hα_deg, hα_diff⟩ := (hasNonConstDistinctExps_iff p α).mp hRHS
  obtain ⟨inj, hmatch, hzero⟩ := ratFunc_exp_poly_matching hp_ne hα_deg hα_diff hγ_diff heq
  exact ⟨q, Q, β, inj, hq, hQ, hfg, hP_sum, hmatch, hzero⟩

/-- **Theorem 2.1 `(IIA)`**: when `a ≠ 0`, `k = 1`, `n ≥ 5`, and `P.totalDegree ≤ n - 4`,
Equation (2.1) admits no meromorphic solution with finitely many poles. -/
theorem theorem21_IIA {a : ℂ} (ha : a ≠ 0) {P : MvPolynomial ℕ (RatFunc ℂ)}
    {p : Fin 1 → RatFunc ℂ} {α : Fin 1 → ℂ[X]} {n : ℕ} (hn : 5 ≤ n)
    (hdeg : P.totalDegree ≤ n - 4) {f : ℂ → ℂ}
    (hRHS : HasNonConstDistinctExps p α) (hpoles : HasFinitePoles f)
    (hsat : satisfiesEq21 a P p α n f) :
    False := by
  obtain ⟨q, Q, β, inj, hq, hQ, _, _, _, hzero⟩ :=
    exists_matching_of_satisfiesEq21 ha (le_rfl : 1 ≤ 1) (by omega) hdeg hRHS hpoles hsat
  let j₁ : Fin (P.totalDegree + 3) := ⟨P.totalDegree + 1, by omega⟩
  let j₂ : Fin (P.totalDegree + 3) := ⟨P.totalDegree + 2, by omega⟩
  have hj₁_ne : leadingCoeff21 a n q Q ≠ 0 := leadingCoeff21_ne_zero ha n hq hQ
  have hj₂_ne : q ^ n ≠ 0 := pow_ne_zero n hq
  obtain ⟨i₁, hi₁⟩ : j₁ ∈ Set.range inj := by
    by_contra hnot
    have hz := hzero j₁ hnot
    rw [coeffArr21_mid] at hz
    exact hj₁_ne hz
  obtain ⟨i₂, hi₂⟩ : j₂ ∈ Set.range inj := by
    by_contra hnot
    have hz := hzero j₂ hnot
    rw [coeffArr21_top] at hz
    exact hj₂_ne hz
  have hi_eq : i₁ = i₂ := Subsingleton.elim i₁ i₂
  have hj_eq : j₁ = j₂ := by rw [← hi₁, ← hi₂, hi_eq]
  have hval := congrArg Fin.val hj_eq
  simp [j₁, j₂] at hval

/-- **Theorem 2.1 `(IIB)`** (repaired): when `a ≠ 0`, `k = 2`, `n ≥ 6`, and
`P.totalDegree ≤ n - 5`, any meromorphic solution `f` with finitely many poles satisfies
`HasRationalDerivRatio (α 0) (α 1)`, `f = q * exp ∘ Q`, `P[f] = 0`, and one of the two matched
coefficient/exponent branches `(i)` or `(ii)` (with `p 0` and `p 1` properly swapped in
branch `(ii)`). -/
theorem theorem21_IIB {a : ℂ} (ha : a ≠ 0) {P : MvPolynomial ℕ (RatFunc ℂ)}
    {p : Fin 2 → RatFunc ℂ} {α : Fin 2 → ℂ[X]} {n : ℕ} (hn : 6 ≤ n)
    (hdeg : P.totalDegree ≤ n - 5) {f : ℂ → ℂ}
    (hRHS : HasNonConstDistinctExps p α) (hpoles : HasFinitePoles f)
    (hsat : satisfiesEq21 a P p α n f) :
    HasRationalDerivRatio (α 0) (α 1) ∧
    ∃ (q : RatFunc ℂ) (Q : ℂ[X]),
      q ≠ 0 ∧ 1 ≤ Q.natDegree ∧
      (f =ᶠ[codiscrete ℂ] fun z ↦ evalRatFunc q z * Complex.exp (Q.eval z)) ∧
      evalRatDiffPoly P f =ᶠ[codiscrete ℂ] 0 ∧
      ((∃ B₁ B₂ : ℂ,
          q ^ n = RatFunc.C (Complex.exp (-B₁)) * p 0 ∧
          RatFunc.C a * q ^ (n - 2) *
            (ratFuncDeriv q + q * algebraMap ℂ[X] (RatFunc ℂ) Q.derivative) =
            RatFunc.C (Complex.exp (-B₂)) * p 1 ∧
          ((n - 1 : ℕ) : ℂ) • (α 0).derivative = (n : ℂ) • (α 1).derivative ∧
          (n : ℂ) • Q.derivative = (α 0).derivative) ∨
       (∃ B₁ B₂ : ℂ,
          q ^ n = RatFunc.C (Complex.exp (-B₁)) * p 1 ∧
          RatFunc.C a * q ^ (n - 2) *
            (ratFuncDeriv q + q * algebraMap ℂ[X] (RatFunc ℂ) Q.derivative) =
            RatFunc.C (Complex.exp (-B₂)) * p 0 ∧
          (n : ℂ) • (α 0).derivative = ((n - 1 : ℕ) : ℂ) • (α 1).derivative ∧
          (n : ℂ) • Q.derivative = (α 1).derivative)) := by
  obtain ⟨q, Q, β, inj, hq, hQ, hfg, hP_sum, hmatch, hzero⟩ :=
    exists_matching_of_satisfiesEq21 ha (by omega : 1 ≤ 2) (by omega) hdeg hRHS hpoles hsat
  let j₁ : Fin (P.totalDegree + 3) := ⟨P.totalDegree + 1, by omega⟩
  let j₂ : Fin (P.totalDegree + 3) := ⟨P.totalDegree + 2, by omega⟩
  have hj₁_ne : leadingCoeff21 a n q Q ≠ 0 := leadingCoeff21_ne_zero ha n hq hQ
  have hj₂_ne : q ^ n ≠ 0 := pow_ne_zero n hq
  obtain ⟨i₁, hi₁⟩ : j₁ ∈ Set.range inj := by
    by_contra hnot
    have hz := hzero j₁ hnot
    rw [coeffArr21_mid] at hz
    exact hj₁_ne hz
  obtain ⟨i₂, hi₂⟩ : j₂ ∈ Set.range inj := by
    by_contra hnot
    have hz := hzero j₂ hnot
    rw [coeffArr21_top] at hz
    exact hj₂_ne hz
  have hi_ne : i₁ ≠ i₂ := by
    intro h
    have hj_eq : j₁ = j₂ := by rw [← hi₁, ← hi₂, h]
    have hval := congrArg Fin.val hj_eq
    simp [j₁, j₂] at hval
  have hi₁_cases : i₁ = 0 ∨ i₁ = 1 := by fin_cases i₁ <;> simp
  have hi₂_cases : i₂ = 0 ∨ i₂ = 1 := by fin_cases i₂ <;> simp
  have hβ_zero : ∀ j : Fin (P.totalDegree + 1), β j = 0 := by
    intro j
    let j' : Fin (P.totalDegree + 3) := ⟨j.val, by omega⟩
    have hj'_not : j' ∉ Set.range inj := by
      rintro ⟨i, hi⟩
      have hi_cases : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi_cases with rfl | rfl <;>
        rcases hi₁_cases with rfl | rfl <;>
        rcases hi₂_cases with rfl | rfl
      all_goals try exact absurd rfl hi_ne
      all_goals
        first
        | exact absurd (congrArg Fin.val (hi₁.symm.trans hi)) (by simp [j₁, j']; omega)
        | exact absurd (congrArg Fin.val (hi₂.symm.trans hi)) (by simp [j₂, j']; omega)
    have hz := hzero j' hj'_not
    rw [coeffArr21_le] at hz
    exact hz
  have hP_zero : evalRatDiffPoly P f =ᶠ[codiscrete ℂ] 0 := by
    filter_upwards [hP_sum] with z hz
    simp only [Pi.zero_apply]
    rw [hz]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hβ_zero j]
  have hbranch :
      HasRationalDerivRatio (α 0) (α 1) ∧
      ((∃ B₁ B₂ : ℂ,
          q ^ n = RatFunc.C (Complex.exp (-B₁)) * p 0 ∧
          leadingCoeff21 a n q Q = RatFunc.C (Complex.exp (-B₂)) * p 1 ∧
          ((n - 1 : ℕ) : ℂ) • (α 0).derivative = (n : ℂ) • (α 1).derivative ∧
          (n : ℂ) • Q.derivative = (α 0).derivative) ∨
       (∃ B₁ B₂ : ℂ,
          q ^ n = RatFunc.C (Complex.exp (-B₁)) * p 1 ∧
          leadingCoeff21 a n q Q = RatFunc.C (Complex.exp (-B₂)) * p 0 ∧
          (n : ℂ) • (α 0).derivative = ((n - 1 : ℕ) : ℂ) • (α 1).derivative ∧
          (n : ℂ) • Q.derivative = (α 1).derivative)) := by
    rcases hi₁_cases with rfl | rfl <;> rcases hi₂_cases with rfl | rfl
    · exact absurd rfl hi_ne
    · obtain ⟨_, c₀, hα₀, hp₀⟩ := hmatch 0
      obtain ⟨_, c₁, hα₁, hp₁⟩ := hmatch 1
      rw [hi₁, expIdx21_mid] at hα₀
      rw [hi₁, coeffArr21_mid] at hp₀
      rw [hi₂, expIdx21_top] at hα₁
      rw [hi₂, coeffArr21_top] at hp₁
      have hd₀ : ((n - 1 : ℕ) : ℂ) • Q.derivative = (α 0).derivative :=
        (derivative_nat_smul_add_C (n - 1) c₀ Q).symm.trans
          (congrArg Polynomial.derivative hα₀).symm
      have hd₁ : (n : ℂ) • Q.derivative = (α 1).derivative :=
        (derivative_nat_smul_add_C n c₁ Q).symm.trans
          (congrArg Polynomial.derivative hα₁).symm
      refine ⟨hasRationalDerivRatio_of_nat_mul_eq (by omega) hd₀ hd₁, Or.inr ⟨-c₁, -c₀, ?_⟩⟩
      refine ⟨eq_ratFunc_C_exp_mul_of_eq hp₁, eq_ratFunc_C_exp_mul_of_eq hp₀, ?_, hd₁⟩
      rw [← hd₀, ← hd₁, smul_smul, smul_smul, mul_comm]
    · obtain ⟨_, c₀, hα₀, hp₀⟩ := hmatch 0
      obtain ⟨_, c₁, hα₁, hp₁⟩ := hmatch 1
      rw [hi₂, expIdx21_top] at hα₀
      rw [hi₂, coeffArr21_top] at hp₀
      rw [hi₁, expIdx21_mid] at hα₁
      rw [hi₁, coeffArr21_mid] at hp₁
      have hd₀ : (n : ℂ) • Q.derivative = (α 0).derivative :=
        (derivative_nat_smul_add_C n c₀ Q).symm.trans
          (congrArg Polynomial.derivative hα₀).symm
      have hd₁ : ((n - 1 : ℕ) : ℂ) • Q.derivative = (α 1).derivative :=
        (derivative_nat_smul_add_C (n - 1) c₁ Q).symm.trans
          (congrArg Polynomial.derivative hα₁).symm
      refine ⟨hasRationalDerivRatio_of_nat_mul_eq (by omega) hd₀ hd₁, Or.inl ⟨-c₀, -c₁, ?_⟩⟩
      refine ⟨eq_ratFunc_C_exp_mul_of_eq hp₀, eq_ratFunc_C_exp_mul_of_eq hp₁, ?_, hd₀⟩
      rw [← hd₀, ← hd₁, smul_smul, smul_smul, mul_comm]
    · exact absurd rfl hi_ne
  exact ⟨hbranch.1, q, Q, hq, hQ, hfg, hP_zero, hbranch.2⟩

/-- **Theorem 2.1 `(IIC)`** (repaired): when `a ≠ 0`, `k ≥ 3`, `n ≥ k + 4`, and
`P.totalDegree ≤ n - k - 3`, any meromorphic solution `f` with finitely many poles satisfies
pairwise rational derivative ratios on `α`, `f = q * exp ∘ Q`, and there exists a permutation
`τ : Equiv.Perm (Fin k)` matching `(n, n - 1)` to `(τ ⟨0, _⟩, τ ⟨1, _⟩)` and the remaining
`k - 2` terms to `P[f]`. -/
theorem theorem21_IIC {a : ℂ} (ha : a ≠ 0) {P : MvPolynomial ℕ (RatFunc ℂ)}
    {k : ℕ} (hk : 3 ≤ k) {p : Fin k → RatFunc ℂ} {α : Fin k → ℂ[X]} {n : ℕ}
    (hn : k + 4 ≤ n) (hdeg : P.totalDegree ≤ n - k - 3) {f : ℂ → ℂ}
    (hRHS : HasNonConstDistinctExps p α) (hpoles : HasFinitePoles f)
    (hsat : satisfiesEq21 a P p α n f) :
    (∀ i j : Fin k, i ≠ j → HasRationalDerivRatio (α i) (α j)) ∧
    ∃ (q : RatFunc ℂ) (Q : ℂ[X]),
      q ≠ 0 ∧ 1 ≤ Q.natDegree ∧
      (f =ᶠ[codiscrete ℂ] fun z ↦ evalRatFunc q z * Complex.exp (Q.eval z)) ∧
      ∃ (τ : Equiv.Perm (Fin k)) (Cμ Cν : ℂ),
        q ^ n = RatFunc.C (Complex.exp (-Cμ)) * p (τ ⟨0, by omega⟩) ∧
        RatFunc.C a * q ^ (n - 2) *
          (ratFuncDeriv q + q * algebraMap ℂ[X] (RatFunc ℂ) Q.derivative) =
          RatFunc.C (Complex.exp (-Cν)) * p (τ ⟨1, by omega⟩) ∧
        (n : ℂ) • Q.derivative = (α (τ ⟨0, by omega⟩)).derivative ∧
        ((n - 1 : ℕ) : ℂ) • Q.derivative = (α (τ ⟨1, by omega⟩)).derivative ∧
        evalRatDiffPoly P f =ᶠ[codiscrete ℂ]
          (fun z ↦ ∑ i : Fin (k - 2),
            evalRatFunc (p (τ ⟨i.val + 2, by omega⟩)) z *
              Complex.exp ((α (τ ⟨i.val + 2, by omega⟩)).eval z)) := by
  obtain ⟨q, Q, β, inj, hq, hQ, hfg, hP_sum, hmatch, hzero⟩ :=
    exists_matching_of_satisfiesEq21 ha (by omega : 1 ≤ k) hn hdeg hRHS hpoles hsat
  have hexp_pos : ∀ i : Fin k, expIdx21 P.totalDegree n (inj i) ≠ 0 := by
    intro i h0
    obtain ⟨_, c, hα, _⟩ := hmatch i
    rw [h0, Nat.cast_zero, zero_smul, zero_add] at hα
    have hdeg0 : (α i).natDegree = 0 := by
      rw [hα, Polynomial.natDegree_C]
    have hdeg1 := (hasNonConstDistinctExps_iff p α).mp hRHS |>.2.1 i
    omega
  have hderiv_all : ∀ i : Fin k,
      (expIdx21 P.totalDegree n (inj i) : ℂ) • Q.derivative = (α i).derivative := by
    intro i
    obtain ⟨_, c, hα, _⟩ := hmatch i
    exact (derivative_nat_smul_add_C _ c Q).symm.trans (congrArg Polynomial.derivative hα).symm
  have hratio_all : ∀ i j : Fin k, i ≠ j → HasRationalDerivRatio (α i) (α j) := by
    intro i j _
    exact hasRationalDerivRatio_of_nat_mul_eq (hexp_pos j) (hderiv_all i) (hderiv_all j)
  let jμ : Fin (P.totalDegree + 3) := ⟨P.totalDegree + 2, by omega⟩
  let jν : Fin (P.totalDegree + 3) := ⟨P.totalDegree + 1, by omega⟩
  have hjμ_ne : q ^ n ≠ 0 := pow_ne_zero n hq
  have hjν_ne : leadingCoeff21 a n q Q ≠ 0 := leadingCoeff21_ne_zero ha n hq hQ
  obtain ⟨iμ, hiμ⟩ : jμ ∈ Set.range inj := by
    by_contra hnot
    have hz := hzero jμ hnot
    rw [coeffArr21_top] at hz
    exact hjμ_ne hz
  obtain ⟨iν, hiν⟩ : jν ∈ Set.range inj := by
    by_contra hnot
    have hz := hzero jν hnot
    rw [coeffArr21_mid] at hz
    exact hjν_ne hz
  have hi_ne : iμ ≠ iν := by
    intro h
    have hj_eq : jμ = jν := by rw [← hiμ, ← hiν, h]
    have hval := congrArg Fin.val hj_eq
    simp [jμ, jν] at hval
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  let τ₁ : Equiv.Perm (Fin k) := Equiv.swap i₀ iμ
  let τ : Equiv.Perm (Fin k) := τ₁ * Equiv.swap i₁ (τ₁.symm iν)
  have h01_ne : i₀ ≠ i₁ := by
    intro h
    have hv := congrArg Fin.val h
    simp [i₀, i₁] at hv
  have hτ_symm_ne : i₀ ≠ τ₁.symm iν := by
    intro h
    have h1 := congrArg τ₁ h
    rw [Equiv.apply_symm_apply] at h1
    dsimp only [τ₁] at h1
    rw [Equiv.swap_apply_left] at h1
    exact hi_ne h1
  have hτ0 : τ i₀ = iμ := by
    change τ₁ (Equiv.swap i₁ (τ₁.symm iν) i₀) = iμ
    rw [Equiv.swap_apply_of_ne_of_ne h01_ne hτ_symm_ne]
    dsimp only [τ₁]
    exact Equiv.swap_apply_left i₀ iμ
  have hτ1 : τ i₁ = iν := by
    change τ₁ (Equiv.swap i₁ (τ₁.symm iν) i₁) = iν
    rw [Equiv.swap_apply_left, Equiv.apply_symm_apply]
  have hinj0 : inj (τ i₀) = jμ := by rw [hτ0, hiμ]
  have hinj1 : inj (τ i₁) = jν := by rw [hτ1, hiν]
  obtain ⟨_, cμ, hαμ, hpμ⟩ := hmatch (τ i₀)
  obtain ⟨_, cν, hαν, hpν⟩ := hmatch (τ i₁)
  rw [hinj0, expIdx21_top] at hαμ
  rw [hinj0, coeffArr21_top] at hpμ
  rw [hinj1, expIdx21_mid] at hαν
  rw [hinj1, coeffArr21_mid] at hpν
  have hdμ : (n : ℂ) • Q.derivative = (α (τ i₀)).derivative :=
    (derivative_nat_smul_add_C n cμ Q).symm.trans (congrArg Polynomial.derivative hαμ).symm
  have hdν : ((n - 1 : ℕ) : ℂ) • Q.derivative = (α (τ i₁)).derivative :=
    (derivative_nat_smul_add_C (n - 1) cν Q).symm.trans (congrArg Polynomial.derivative hαν).symm
  have hP_rem : evalRatDiffPoly P f =ᶠ[codiscrete ℂ]
      (fun z ↦ ∑ i : Fin (k - 2),
        evalRatFunc (p (τ ⟨i.val + 2, by omega⟩)) z *
          Complex.exp ((α (τ ⟨i.val + 2, by omega⟩)).eval z)) := by
    have hlt_d1 : ∀ t : Fin (k - 2),
        (inj (τ ⟨t.val + 2, by omega⟩)).val < P.totalDegree + 1 := by
      intro t
      have hne_μ : inj (τ ⟨t.val + 2, by omega⟩) ≠ jμ := by
        rw [← hiμ, ← hτ0]
        intro h
        have h1 := τ.injective (inj.injective h)
        have hv := congrArg Fin.val h1
        simp [i₀] at hv
      have hne_ν : inj (τ ⟨t.val + 2, by omega⟩) ≠ jν := by
        rw [← hiν, ← hτ1]
        intro h
        have h1 := τ.injective (inj.injective h)
        have hv := congrArg Fin.val h1
        simp [i₁] at hv
      have hlt3 := (inj (τ ⟨t.val + 2, by omega⟩)).isLt
      have hv_μ : (inj (τ ⟨t.val + 2, by omega⟩)).val ≠ P.totalDegree + 2 := fun h ↦
        hne_μ (Fin.ext h)
      have hv_ν : (inj (τ ⟨t.val + 2, by omega⟩)).val ≠ P.totalDegree + 1 := fun h ↦
        hne_ν (Fin.ext h)
      omega
    let σ : Fin (k - 2) → Fin (P.totalDegree + 1) :=
      fun t ↦ ⟨(inj (τ ⟨t.val + 2, by omega⟩)).val, hlt_d1 t⟩
    have hσ_inj : Function.Injective σ := by
      intro t₁ t₂ h
      have hval : (inj (τ ⟨t₁.val + 2, by omega⟩)).val =
          (inj (τ ⟨t₂.val + 2, by omega⟩)).val := by
        simpa [σ] using congrArg Fin.val h
      have h1 := τ.injective (inj.injective (Fin.ext hval))
      have hv : (⟨t₁.val + 2, by omega⟩ : Fin k).val = (⟨t₂.val + 2, by omega⟩ : Fin k).val :=
        congrArg Fin.val h1
      simp only at hv
      exact Fin.ext (by omega)
    have hβ_not_mem : ∀ j : Fin (P.totalDegree + 1), j ∉ Set.range σ → β j = 0 := by
      intro j hj
      let j' : Fin (P.totalDegree + 3) := ⟨j.val, by omega⟩
      have hj'_not : j' ∉ Set.range inj := by
        rintro ⟨i, hi⟩
        let s : Fin k := τ.symm i
        have hi' : inj (τ s) = j' := by simpa [s] using hi
        have hs0 : s.val ≠ 0 := by
          intro h0
          have hs_eq : s = i₀ := Fin.ext h0
          rw [hs_eq, hτ0, hiμ] at hi'
          have hv := congrArg Fin.val hi'
          simp [jμ, j'] at hv
          omega
        have hs1 : s.val ≠ 1 := by
          intro h1
          have hs_eq : s = i₁ := Fin.ext h1
          rw [hs_eq, hτ1, hiν] at hi'
          have hv := congrArg Fin.val hi'
          simp [jν, j'] at hv
          omega
        let t : Fin (k - 2) := ⟨s.val - 2, by omega⟩
        have ht_eq : (⟨t.val + 2, by omega⟩ : Fin k) = s := Fin.ext (by simp [t]; omega)
        apply hj
        refine ⟨t, Fin.ext ?_⟩
        simp only [σ, ht_eq, hi', j']
      have hz := hzero j' hj'_not
      rw [coeffArr21_le] at hz
      exact hz
    have hterm_cod : ∀ t : Fin (k - 2),
        (fun z ↦ evalRatFunc (β (σ t)) z * Complex.exp ((((σ t).val : ℂ) • Q).eval z))
          =ᶠ[codiscrete ℂ]
        (fun z ↦ evalRatFunc (p (τ ⟨t.val + 2, by omega⟩)) z *
          Complex.exp ((α (τ ⟨t.val + 2, by omega⟩)).eval z)) := by
      intro t
      obtain ⟨_, c_t, hαt, hpt⟩ := hmatch (τ ⟨t.val + 2, by omega⟩)
      have hj_eq : inj (τ ⟨t.val + 2, by omega⟩) = ⟨(σ t).val, by omega⟩ := rfl
      have hle : (inj (τ ⟨t.val + 2, by omega⟩)).val ≤ P.totalDegree :=
        Nat.lt_succ_iff.mp (hlt_d1 t)
      rw [hj_eq, coeffArr21_le] at hpt
      rw [hj_eq, expIdx21_le (by simpa [σ] using hle)] at hαt
      filter_upwards [evalRatFunc_mul_eventuallyEq (RatFunc.C (Complex.exp (-c_t))) (β (σ t))]
        with z hmul
      rw [hpt, hmul, evalRatFunc_C, hαt, Polynomial.eval_add, Polynomial.eval_C, Complex.exp_add]
      calc evalRatFunc (β (σ t)) z * Complex.exp ((((σ t).val : ℂ) • Q).eval z)
          = (Complex.exp (-c_t) * Complex.exp c_t) *
              (evalRatFunc (β (σ t)) z * Complex.exp ((((σ t).val : ℂ) • Q).eval z)) := by
            rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
        _ = (Complex.exp (-c_t) * evalRatFunc (β (σ t)) z) *
              (Complex.exp ((((σ t).val : ℂ) • Q).eval z) * Complex.exp c_t) := by ring
    filter_upwards [hP_sum, (eventually_all_finset Finset.univ).mpr fun t _ ↦ hterm_cod t]
      with z hz hterms
    rw [hz]
    have hsum_img : (∑ j : Fin (P.totalDegree + 1),
        evalRatFunc (β j) z * Complex.exp (((j.val : ℂ) • Q).eval z)) =
        ∑ j ∈ Finset.image σ Finset.univ,
          evalRatFunc (β j) z * Complex.exp (((j.val : ℂ) • Q).eval z) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_).symm
      have hj_range : j ∉ Set.range σ := fun ⟨t, ht⟩ ↦
        hj_not (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩)
      simp [hβ_not_mem j hj_range]
    rw [hsum_img, Finset.sum_image (fun t₁ _ t₂ _ h ↦ hσ_inj h)]
    exact Finset.sum_congr rfl fun t ht ↦ hterms t ht
  exact ⟨hratio_all, q, Q, hq, hQ, hfg, τ, -cμ, -cν,
    eq_ratFunc_C_exp_mul_of_eq hpμ, eq_ratFunc_C_exp_mul_of_eq hpν, hdμ, hdν, hP_rem⟩

end Papers.arxiv_2103_14893

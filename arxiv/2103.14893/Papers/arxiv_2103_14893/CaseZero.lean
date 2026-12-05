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
# Case `a = 0` of Theorem 2.1 and Corollary (Theorem F) for `arXiv:2103.14893`

Proofs of Theorem 2.1 `(IA)`, the repaired Theorem 2.1 `(IB)`, and the `k = 3` corollary
recovering Theorem F of Chen--Lian, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_14893.theorem21_IA`: Theorem 2.1 `(IA)` (`a = 0`, `k = 1`, `n ≥ 2`).
* `Papers.arxiv_2103_14893.theorem21_IB`: Theorem 2.1 `(IB)` (`a = 0`, `k ≥ 2`, `n ≥ k + 2`).
* `Papers.arxiv_2103_14893.corollary_theoremF`: `k = 3` specialization yielding Theorem F.

## Source correspondence

* `main.tex` (`arXiv:2103.14893`):
  - Theorem 2.1 `(IA)` (lines 132--133): `theorem21_IA`.
  - Theorem 2.1 `(IB)` (lines 135--139): `theorem21_IB`.
  - Corollary (lines 161--163) & Theorem F (lines 110--112): `corollary_theoremF`.

## Formalization notes

See `README.md ## Formalization Notes` for the repaired permutation condition in Theorem 2.1
`(IB)` (disjointness/injectivity of `σ : Fin (k - 1) → ℕ` and the exact degree bound
`1 ≤ σ i ≤ deg P_d`).
-/

public noncomputable section

namespace Papers.arxiv_2103_14893

open Filter MeromorphicOn Polynomial ValueDistribution

private lemma natDegree_complex_smul_eq {c : ℂ} (hc : c ≠ 0) (Q : ℂ[X]) :
    (c • Q).natDegree = Q.natDegree := by
  rw [Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul hc]

private lemma expRatPoly_matching_caseZero {P : MvPolynomial ℕ (RatFunc ℂ)} {k : ℕ}
    (hk : 1 ≤ k) {p : Fin k → RatFunc ℂ} {α : Fin k → ℂ[X]} {n : ℕ}
    (hn : k + 1 ≤ n) (hdeg : P.totalDegree ≤ n - k - 1) {f : ℂ → ℂ}
    (hRHS : HasNonConstDistinctExps p α) (hpoles : HasFinitePoles f)
    (hsat : satisfiesEq21 0 P p α n f) :
    ∃ (q₀ : RatFunc ℂ) (Q₀ : ℂ[X]) (β : Fin (P.totalDegree + 1) → RatFunc ℂ)
      (inj : Fin k ↪ Fin (P.totalDegree + 2)),
      q₀ ≠ 0 ∧ 1 ≤ Q₀.natDegree ∧
      (f =ᶠ[codiscrete ℂ] fun z ↦ evalRatFunc q₀ z * Complex.exp (Q₀.eval z)) ∧
      (evalRatDiffPoly P f =ᶠ[codiscrete ℂ] fun z ↦
        ∑ j : Fin (P.totalDegree + 1),
          evalRatFunc (β j) z * Complex.exp (((j.val : ℂ) • Q₀).eval z)) ∧
      (∀ i : Fin k,
        (Fin.lastCases (q₀ ^ n) β (inj i) : RatFunc ℂ) ≠ 0 ∧
        ∃ c : ℂ,
          α i = Fin.lastCases ((n : ℂ) • Q₀)
            (fun j : Fin (P.totalDegree + 1) ↦ (j.val : ℂ) • Q₀) (inj i) + Polynomial.C c ∧
          p i = RatFunc.C (Complex.exp (-c)) * Fin.lastCases (q₀ ^ n) β (inj i)) ∧
      (∀ j : Fin (P.totalDegree + 2), j ∉ Set.range inj →
        (Fin.lastCases (q₀ ^ n) β j : RatFunc ℂ) = 0) := by
  obtain ⟨q₀, Q₀, hq₀, hQ₀, hf_eq⟩ := exists_evalRatFunc_mul_cexp_poly_of_satisfiesEq21 hk hRHS
    hpoles hsat (Or.inl ⟨rfl, hn, hdeg⟩)
  let d : ℕ := P.totalDegree
  have hdn : d < n := by dsimp only [d]; omega
  obtain ⟨β, hP_eq, hfull⟩ := exists_exp_poly_eq_of_eq_evalRatFunc_mul_cexp_poly
    (fun h ↦ absurd rfl h) (le_rfl : P.totalDegree ≤ d) hsat hf_eq
  let r : Fin (d + 2) → RatFunc ℂ := Fin.lastCases (q₀ ^ n) β
  let idx : Fin (d + 2) → ℕ := Fin.lastCases n Fin.val
  let γ : Fin (d + 2) → ℂ[X] := fun j ↦ (idx j : ℂ) • Q₀
  have hγ_eq : γ = Fin.lastCases ((n : ℂ) • Q₀)
      (fun j : Fin (d + 1) ↦ (j.val : ℂ) • Q₀) := by
    ext j
    by_cases hj : j = Fin.last (d + 1)
    · subst hj; simp [γ, idx]
    · obtain ⟨m, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      simp [γ, idx]
  have hidx_inj : Function.Injective idx := by
    intro j₁ j₂ h12
    by_cases h1 : j₁ = Fin.last (d + 1) <;> by_cases h2 : j₂ = Fin.last (d + 1)
    · rw [h1, h2]
    · obtain ⟨m₂, rfl⟩ := Fin.exists_castSucc_eq.mpr h2
      rw [h1] at h12
      simp only [idx, Fin.lastCases_last, Fin.lastCases_castSucc] at h12
      omega
    · obtain ⟨m₁, rfl⟩ := Fin.exists_castSucc_eq.mpr h1
      rw [h2] at h12
      simp only [idx, Fin.lastCases_castSucc, Fin.lastCases_last] at h12
      omega
    · obtain ⟨m₁, rfl⟩ := Fin.exists_castSucc_eq.mpr h1
      obtain ⟨m₂, rfl⟩ := Fin.exists_castSucc_eq.mpr h2
      simp only [idx, Fin.lastCases_castSucc] at h12
      exact congrArg Fin.castSucc (Fin.ext h12)
  have hγ_diff : ∀ j₁ j₂ : Fin (d + 2), j₁ ≠ j₂ → 1 ≤ (γ j₁ - γ j₂).natDegree := by
    intro j₁ j₂ hne
    have hc_ne : ((idx j₁ : ℂ) - (idx j₂ : ℂ)) ≠ 0 := by
      intro h0
      exact hne (hidx_inj (Nat.cast_injective (sub_eq_zero.mp h0)))
    have hsub : γ j₁ - γ j₂ = ((idx j₁ : ℂ) - (idx j₂ : ℂ)) • Q₀ := by
      dsimp only [γ]
      rw [sub_smul]
    rw [hsub, natDegree_complex_smul_eq hc_ne]
    exact hQ₀
  have hmatch_eq :
      (fun z ↦ ∑ i : Fin k, evalRatFunc (p i) z * Complex.exp ((α i).eval z)) =ᶠ[codiscrete ℂ]
        fun z ↦ ∑ j : Fin (d + 2), evalRatFunc (r j) z * Complex.exp ((γ j).eval z) := by
    filter_upwards [hfull] with z hz
    rw [← expRatSum_def, ← hz]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp only [r, γ, idx, Fin.lastCases_castSucc, Fin.lastCases_last, map_zero, zero_mul,
      evalRatFunc_zero]
    ring
  obtain ⟨hp_ne, hα_deg, hα_diff⟩ := (hasNonConstDistinctExps_iff p α).mp hRHS
  obtain ⟨inj, hmatch, hzero⟩ :=
    ratFunc_exp_poly_matching hp_ne hα_deg hα_diff hγ_diff hmatch_eq
  refine ⟨q₀, Q₀, β, inj, hq₀, hQ₀, hf_eq, hP_eq, ?_, hzero⟩
  intro i
  have hm := hmatch i
  dsimp only [r] at hm
  rwa [hγ_eq] at hm

/-- Theorem 2.1 `(IA)` (`a = 0`, `k = 1`, `n ≥ 2`): every meromorphic solution `f` of Equation
(2.1) with finitely many poles and `P.totalDegree ≤ n - 2` has the form
`f = q * exp ∘ Q` with `q ^ n = p 0`, `n • Q = α 0`, and `P_d(z, f) = 0`. -/
theorem theorem21_IA {P : MvPolynomial ℕ (RatFunc ℂ)} {p : Fin 1 → RatFunc ℂ}
    {α : Fin 1 → ℂ[X]} {n : ℕ} (hn : 2 ≤ n) (hdeg : P.totalDegree ≤ n - 2)
    {f : ℂ → ℂ} (hRHS : HasNonConstDistinctExps p α) (hpoles : HasFinitePoles f)
    (hsat : satisfiesEq21 0 P p α n f) :
    ∃ (q : RatFunc ℂ) (Q : ℂ[X]),
      q ≠ 0 ∧ 1 ≤ Q.natDegree ∧
      (f =ᶠ[codiscrete ℂ] fun z ↦ evalRatFunc q z * Complex.exp (Q.eval z)) ∧
      q ^ n = p 0 ∧
      (n : ℂ) • Q = α 0 ∧
      evalRatDiffPoly P f =ᶠ[codiscrete ℂ] 0 := by
  obtain ⟨q₀, Q₀, β, inj, hq₀, hQ₀, hf_eq, hP_eq, hmatch, hzero⟩ :=
    expRatPoly_matching_caseZero (le_refl 1) hn hdeg hRHS hpoles hsat
  have hinj0 : inj 0 = Fin.last (P.totalDegree + 1) := by
    by_contra hne
    have hnot : Fin.last (P.totalDegree + 1) ∉ Set.range inj := by
      rintro ⟨i, hi⟩
      rw [Fin.eq_zero i] at hi
      exact hne hi
    have h0 := hzero (Fin.last (P.totalDegree + 1)) hnot
    rw [Fin.lastCases_last] at h0
    exact pow_ne_zero n hq₀ h0
  have hβ0 : ∀ j : Fin (P.totalDegree + 1), β j = 0 := by
    intro j
    have hnot : j.castSucc ∉ Set.range inj := by
      rintro ⟨i, hi⟩
      rw [Fin.eq_zero i, hinj0] at hi
      exact Fin.castSucc_ne_last j hi.symm
    have h0 := hzero j.castSucc hnot
    rwa [Fin.lastCases_castSucc] at h0
  have hP_zero : evalRatDiffPoly P f =ᶠ[codiscrete ℂ] 0 := by
    filter_upwards [hP_eq] with z hz
    simp only [Pi.zero_apply]
    rw [hz]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hβ0 j, evalRatFunc_zero, zero_mul]
  obtain ⟨-, c, hα0, hp0⟩ := hmatch 0
  rw [hinj0, Fin.lastCases_last] at hα0 hp0
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let Q : ℂ[X] := Q₀ + Polynomial.C (c / (n : ℂ))
  let q : RatFunc ℂ := RatFunc.C (Complex.exp (-c / (n : ℂ))) * q₀
  have hq_ne : q ≠ 0 := by
    refine mul_ne_zero ?_ hq₀
    rw [← RatFunc.C.map_zero]
    exact RatFunc.C_injective.ne (Complex.exp_ne_zero _)
  have hQ_deg : 1 ≤ Q.natDegree := by
    have hC_lt : (Polynomial.C (c / (n : ℂ))).natDegree < Q₀.natDegree := by
      simp only [Polynomial.natDegree_C]
      omega
    dsimp only [Q]
    rwa [Polynomial.natDegree_add_eq_left_of_natDegree_lt hC_lt]
  have hf_adj : f =ᶠ[codiscrete ℂ] fun z ↦ evalRatFunc q z * Complex.exp (Q.eval z) := by
    filter_upwards [hf_eq,
      evalRatFunc_mul_eventuallyEq (RatFunc.C (Complex.exp (-c / (n : ℂ)))) q₀]
      with z hz hm
    dsimp only [q, Q]
    rw [hz, hm, evalRatFunc_C, Polynomial.eval_add, Polynomial.eval_C, Complex.exp_add]
    have hexp_cancel : Complex.exp (-c / (n : ℂ)) * Complex.exp (c / (n : ℂ)) = 1 := by
      rw [← Complex.exp_add, show -c / (n : ℂ) + c / (n : ℂ) = 0 by ring, Complex.exp_zero]
    calc evalRatFunc q₀ z * Complex.exp (Q₀.eval z)
        = (evalRatFunc q₀ z * Complex.exp (Q₀.eval z)) *
            (Complex.exp (-c / (n : ℂ)) * Complex.exp (c / (n : ℂ))) := by
          rw [hexp_cancel, mul_one]
      _ = Complex.exp (-c / (n : ℂ)) * evalRatFunc q₀ z *
            (Complex.exp (Q₀.eval z) * Complex.exp (c / (n : ℂ))) := by ring
  have hqn : q ^ n = p 0 := by
    dsimp only [q]
    rw [mul_pow, ← map_pow, ← Complex.exp_nat_mul]
    have hmul_n : (n : ℂ) * (-c / (n : ℂ)) = -c := by
      field_simp [hn_ne]
    rw [hmul_n, ← hp0]
  have hnQ : (n : ℂ) • Q = α 0 := by
    have hc_eq : (n : ℂ) • Polynomial.C (c / (n : ℂ)) = Polynomial.C c := by
      rw [Polynomial.smul_eq_C_mul, ← Polynomial.C_mul, mul_div_cancel₀ _ hn_ne]
    dsimp only [Q]
    rw [smul_add, hc_eq, ← hα0]
  exact ⟨q, Q, hq_ne, hQ_deg, hf_adj, hqn, hnQ, hP_zero⟩

/-- Theorem 2.1 `(IB)` (repaired statement, `a = 0`, `k ≥ 2`, `n ≥ k + 2`): every meromorphic
solution `f` of Equation (2.1) with finitely many poles and `P.totalDegree ≤ n - k - 1` has
rational derivative ratios `α_i' / α_j' ∈ ℚ`, satisfies `f = q * exp ∘ Q`, and after
permuting indices via `τ : Equiv.Perm (Fin k)` matches `q ^ n` to `p (τ 0)` (up to `exp(-A₀)`),
`(n : ℂ) • Q' = (α (τ 0))'`, and `P_d(z, f)` to the remaining `k - 1` exponential terms with
distinct exponents `(σ i : ℂ) • Q'` (`1 ≤ σ i ≤ P.totalDegree`). -/
theorem theorem21_IB {P : MvPolynomial ℕ (RatFunc ℂ)} {k : ℕ} (hk : 2 ≤ k)
    {p : Fin k → RatFunc ℂ} {α : Fin k → ℂ[X]} {n : ℕ} (hn : k + 2 ≤ n)
    (hdeg : P.totalDegree ≤ n - k - 1) {f : ℂ → ℂ}
    (hRHS : HasNonConstDistinctExps p α) (hpoles : HasFinitePoles f)
    (hsat : satisfiesEq21 0 P p α n f) :
    (∀ i j : Fin k, i ≠ j → HasRationalDerivRatio (α i) (α j)) ∧
    ∃ (q : RatFunc ℂ) (Q : ℂ[X]),
      q ≠ 0 ∧ 1 ≤ Q.natDegree ∧
      (f =ᶠ[codiscrete ℂ] fun z ↦ evalRatFunc q z * Complex.exp (Q.eval z)) ∧
      ∃ (τ : Equiv.Perm (Fin k)) (A₀ : ℂ),
        q ^ n = RatFunc.C (Complex.exp (-A₀)) * p (τ ⟨0, by omega⟩) ∧
        (n : ℂ) • Q.derivative = (α (τ ⟨0, by omega⟩)).derivative ∧
        evalRatDiffPoly P f =ᶠ[codiscrete ℂ]
          (fun z ↦ ∑ i : Fin (k - 1),
            evalRatFunc (p (τ ⟨i.val + 1, by omega⟩)) z *
              Complex.exp ((α (τ ⟨i.val + 1, by omega⟩)).eval z)) ∧
        (∃ σ : Fin (k - 1) → ℕ, Function.Injective σ ∧
          (∀ i : Fin (k - 1), 1 ≤ σ i ∧ σ i ≤ P.totalDegree ∧
            (σ i : ℂ) • Q.derivative = (α (τ ⟨i.val + 1, by omega⟩)).derivative)) := by
  obtain ⟨-, hα_deg, -⟩ := (hasNonConstDistinctExps_iff p α).mp hRHS
  obtain ⟨q, Q, β, inj, hq, hQ, hf_eq, hP_eq, hmatch, hzero⟩ :=
    expRatPoly_matching_caseZero (by omega : 1 ≤ k) (by omega : k + 1 ≤ n) hdeg hRHS hpoles hsat
  let d : ℕ := P.totalDegree
  have hlast_mem : Fin.last (d + 1) ∈ Set.range inj := by
    by_contra hnot
    have h0 := hzero (Fin.last (d + 1)) hnot
    rw [Fin.lastCases_last] at h0
    exact pow_ne_zero n hq h0
  obtain ⟨i₀, hi₀⟩ := hlast_mem
  have hnot_zero : ∀ i : Fin k, inj i ≠ (0 : Fin (d + 1)).castSucc := by
    intro i hi
    obtain ⟨-, c, hαi, -⟩ := hmatch i
    rw [hi, Fin.lastCases_castSucc] at hαi
    simp only [Fin.val_zero, Nat.cast_zero, zero_smul, zero_add] at hαi
    have hdeg0 : (α i).natDegree = 0 := by rw [hαi, Polynomial.natDegree_C]
    have hdeg1 := hα_deg i
    omega
  let idx : Fin (d + 2) → ℕ := Fin.lastCases n Fin.val
  have hidx_ne_zero : ∀ i : Fin k, idx (inj i) ≠ 0 := by
    intro i h0
    by_cases hi : inj i = Fin.last (d + 1)
    · rw [hi] at h0
      simp only [idx, Fin.lastCases_last] at h0
      omega
    · obtain ⟨m, hm⟩ := Fin.exists_castSucc_eq.mpr hi
      rw [← hm] at h0
      simp only [idx, Fin.lastCases_castSucc] at h0
      exact hnot_zero i (hm.symm.trans (congrArg Fin.castSucc (Fin.ext h0)))
  have hderiv_idx : ∀ i : Fin k, (idx (inj i) : ℂ) • Q.derivative = (α i).derivative := by
    intro i
    obtain ⟨-, c, hαi, -⟩ := hmatch i
    have hγ_eq : Fin.lastCases ((n : ℂ) • Q)
        (fun j : Fin (d + 1) ↦ (j.val : ℂ) • Q) (inj i) = (idx (inj i) : ℂ) • Q := by
      by_cases hi : inj i = Fin.last (d + 1)
      · rw [hi]; simp [idx]
      · obtain ⟨m, hm⟩ := Fin.exists_castSucc_eq.mpr hi
        rw [← hm]; simp [idx]
    rw [hγ_eq] at hαi
    have hd_eq := congrArg Polynomial.derivative hαi
    simp only [Polynomial.derivative_add, Polynomial.derivative_C, add_zero,
      Polynomial.derivative_smul] at hd_eq
    exact hd_eq.symm
  have hratios : ∀ i j : Fin k, i ≠ j → HasRationalDerivRatio (α i) (α j) := by
    intro i j _
    exact hasRationalDerivRatio_of_nat_mul_eq (hidx_ne_zero j) (hderiv_idx i) (hderiv_idx j)
  refine ⟨hratios, q, Q, hq, hQ, hf_eq, ?_⟩
  let z₀ : Fin k := ⟨0, by omega⟩
  let τ : Equiv.Perm (Fin k) := Equiv.swap z₀ i₀
  have hτ0 : τ z₀ = i₀ := Equiv.swap_apply_left z₀ i₀
  obtain ⟨-, c₀, -, hp_i0⟩ := hmatch i₀
  rw [hi₀, Fin.lastCases_last] at hp_i0
  let A₀ : ℂ := -c₀
  have hqn : q ^ n = RatFunc.C (Complex.exp (-A₀)) * p (τ z₀) := by
    rw [hτ0, hp_i0]
    dsimp only [A₀]
    rw [neg_neg, ← mul_assoc, ← map_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
      map_one, one_mul]
  have hnQ : (n : ℂ) • Q.derivative = (α (τ z₀)).derivative := by
    rw [hτ0]
    have := hderiv_idx i₀
    simpa [idx, hi₀] using this
  have hcast : ∀ t : Fin (k - 1), ∃ j : Fin (d + 1),
      inj (τ ⟨t.val + 1, by omega⟩) = j.castSucc ∧ 1 ≤ j.val := by
    intro t
    have hne0 : (⟨t.val + 1, by omega⟩ : Fin k) ≠ z₀ := by
      intro h0
      have hv := congrArg Fin.val h0
      simp [z₀] at hv
    have hne_i0 : τ ⟨t.val + 1, by omega⟩ ≠ i₀ := by
      rw [← hτ0]
      exact τ.injective.ne hne0
    have hne_last : inj (τ ⟨t.val + 1, by omega⟩) ≠ Fin.last (d + 1) := by
      rw [← hi₀]
      exact inj.injective.ne hne_i0
    obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hne_last
    have hj_ne0 : j ≠ 0 := by
      intro hj0
      apply hnot_zero (τ ⟨t.val + 1, by omega⟩)
      rw [← hj, hj0]
    have hj1 : 1 ≤ j.val := Nat.pos_of_ne_zero (fun hv ↦ hj_ne0 (Fin.ext hv))
    exact ⟨j, hj.symm, hj1⟩
  choose σ_fin hσ_eq hσ_pos using hcast
  let σ : Fin (k - 1) → ℕ := fun t ↦ (σ_fin t).val
  have hσ_fin_inj : Function.Injective σ_fin := by
    intro t₁ t₂ h12
    have h_inj : inj (τ ⟨t₁.val + 1, by omega⟩) = inj (τ ⟨t₂.val + 1, by omega⟩) := by
      rw [hσ_eq t₁, hσ_eq t₂, h12]
    have h_tau := τ.injective (inj.injective h_inj)
    have hv := congrArg Fin.val h_tau
    simp only at hv
    exact Fin.ext (by omega)
  have hσ_inj : Function.Injective σ := fun t₁ t₂ h12 ↦
    hσ_fin_inj (Fin.ext h12)
  have hσ_prop : ∀ t : Fin (k - 1), 1 ≤ σ t ∧ σ t ≤ P.totalDegree ∧
      (σ t : ℂ) • Q.derivative = (α (τ ⟨t.val + 1, by omega⟩)).derivative := by
    intro t
    refine ⟨hσ_pos t, Nat.lt_succ_iff.mp (σ_fin t).isLt, ?_⟩
    have hder := hderiv_idx (τ ⟨t.val + 1, by omega⟩)
    have hidx_t : idx (inj (τ ⟨t.val + 1, by omega⟩)) = σ t := by
      rw [hσ_eq t]
      simp [idx, σ]
    rwa [hidx_t] at hder
  have hP_rhs : evalRatDiffPoly P f =ᶠ[codiscrete ℂ]
      (fun z ↦ ∑ i : Fin (k - 1),
        evalRatFunc (p (τ ⟨i.val + 1, by omega⟩)) z *
          Complex.exp ((α (τ ⟨i.val + 1, by omega⟩)).eval z)) := by
    have hterm_eq : ∀ t : Fin (k - 1),
        (fun z ↦ evalRatFunc (β (σ_fin t)) z * Complex.exp (((σ t : ℂ) • Q).eval z))
          =ᶠ[codiscrete ℂ]
        fun z ↦ evalRatFunc (p (τ ⟨t.val + 1, by omega⟩)) z *
          Complex.exp ((α (τ ⟨t.val + 1, by omega⟩)).eval z) := by
      intro t
      let u := τ ⟨t.val + 1, by omega⟩
      obtain ⟨-, c, hαu, hpu⟩ := hmatch u
      rw [hσ_eq t, Fin.lastCases_castSucc] at hαu hpu
      filter_upwards [evalRatFunc_mul_eventuallyEq (RatFunc.C (Complex.exp (-c)))
        (β (σ_fin t))] with z hm
      rw [hpu, hm, evalRatFunc_C, hαu, Polynomial.eval_add, Polynomial.eval_C, Complex.exp_add]
      have hexc : Complex.exp (-c) * Complex.exp c = 1 := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      dsimp only [σ]
      calc evalRatFunc (β (σ_fin t)) z * Complex.exp ((((σ_fin t).val : ℂ) • Q).eval z)
          = (evalRatFunc (β (σ_fin t)) z * Complex.exp ((((σ_fin t).val : ℂ) • Q).eval z)) *
              (Complex.exp (-c) * Complex.exp c) := by
            rw [hexc, mul_one]
        _ = (Complex.exp (-c) * evalRatFunc (β (σ_fin t)) z) *
              (Complex.exp ((((σ_fin t).val : ℂ) • Q).eval z) * Complex.exp c) := by ring
    have hβ_out : ∀ j : Fin (d + 1), j ∉ Set.range σ_fin → β j = 0 := by
      intro j hj
      have hnot : j.castSucc ∉ Set.range inj := by
        rintro ⟨x, hx⟩
        let y := τ.symm x
        have hy_ne0 : y ≠ z₀ := by
          intro hy0
          have hx0 : x = i₀ := by
            rw [← Equiv.apply_symm_apply τ x, show τ.symm x = y from rfl, hy0, hτ0]
          rw [hx0, hi₀] at hx
          exact Fin.castSucc_ne_last j hx.symm
        have hy1 : 1 ≤ y.val :=
          Nat.pos_of_ne_zero (fun hv ↦ hy_ne0 (Fin.ext (by simpa [z₀] using hv)))
        let t : Fin (k - 1) := ⟨y.val - 1, by omega⟩
        have hxt : x = τ ⟨t.val + 1, by omega⟩ := by
          have hy_eq : (⟨t.val + 1, by omega⟩ : Fin k) = y := Fin.ext (by dsimp only [t]; omega)
          rw [hy_eq]
          exact (Equiv.apply_symm_apply τ x).symm
        apply hj
        refine ⟨t, Fin.castSucc_injective (d + 1) ?_⟩
        rw [← hσ_eq t, ← hxt, hx]
      have h0 := hzero j.castSucc hnot
      rwa [Fin.lastCases_castSucc] at h0
    filter_upwards [hP_eq,
      (eventually_all_finset (Finset.univ : Finset (Fin (k - 1)))).mpr
        fun t _ ↦ hterm_eq t] with z hz hts
    rw [hz]
    have hsub : (∑ j : Fin (d + 1),
        evalRatFunc (β j) z * Complex.exp (((j.val : ℂ) • Q).eval z)) =
        ∑ j ∈ (Finset.univ : Finset (Fin (k - 1))).image σ_fin,
          evalRatFunc (β j) z * Complex.exp (((j.val : ℂ) • Q).eval z) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
      have hj_r : j ∉ Set.range σ_fin := by
        rintro ⟨t, rfl⟩
        exact hj (Finset.mem_image_of_mem σ_fin (Finset.mem_univ t))
      simp [hβ_out j hj_r]
    rw [hsub, Finset.sum_image (fun t₁ _ t₂ _ h ↦ hσ_fin_inj h)]
    exact Finset.sum_congr rfl fun t _ ↦ hts t (Finset.mem_univ t)
  exact ⟨τ, A₀, hqn, hnQ, hP_rhs, σ, hσ_inj, hσ_prop⟩

/-- Corollary of Theorem 2.1 `(IB)` at `k = 3`, yielding Theorem F of Chen--Lian under standard
Lean axioms. -/
theorem corollary_theoremF {P : MvPolynomial ℕ (RatFunc ℂ)} {d n : ℕ}
    (hn : 5 ≤ n) (hPd : P.totalDegree ≤ d) (hd : d ≤ n - 4)
    {p : Fin 3 → RatFunc ℂ} {α : Fin 3 → ℂ[X]}
    (hp : ∀ j : Fin 3, p j ≠ 0) (hα_deg : ∀ j : Fin 3, 1 ≤ (α j).natDegree)
    (hα_deriv_ne : ∀ i j : Fin 3, i ≠ j → (α i).derivative ≠ (α j).derivative)
    {f : ℂ → ℂ} (hpoles : HasFinitePoles f) (hsat : satisfiesEq21 0 P p α n f) :
    HasRationalDerivRatio (α 0) (α 1) ∧ HasRationalDerivRatio (α 1) (α 2) ∧
    ∃ (q : RatFunc ℂ) (Q : ℂ[X]),
      q ≠ 0 ∧ 1 ≤ Q.natDegree ∧
      (f =ᶠ[codiscrete ℂ] fun z ↦ evalRatFunc q z * Complex.exp (Q.eval z)) ∧
      ∃ (l₀ l₁ l₂ : Fin 3) (k₁ k₂ : ℕ),
        ({l₀, l₁, l₂} : Finset (Fin 3)) = Finset.univ ∧
        k₁ ≠ k₂ ∧ 1 ≤ k₁ ∧ k₁ ≤ d ∧ 1 ≤ k₂ ∧ k₂ ≤ d ∧
        (n : ℂ) • Q.derivative = (α l₀).derivative ∧
        (k₁ : ℂ) • (α l₀).derivative = (n : ℂ) • (α l₁).derivative ∧
        (k₂ : ℂ) • (α l₀).derivative = (n : ℂ) • (α l₂).derivative ∧
        evalRatDiffPoly P f =ᶠ[codiscrete ℂ] fun z ↦
          evalRatFunc (p l₁) z * Complex.exp ((α l₁).eval z) +
            evalRatFunc (p l₂) z * Complex.exp ((α l₂).eval z) := by
  have hdiff : ∀ i j : Fin 3, i ≠ j → 1 ≤ (α i - α j).natDegree := by
    intro i j hij
    by_contra hlt
    have hdeg0 : (α i - α j).natDegree = 0 := by omega
    have hd0 : (α i - α j).derivative = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.derivative_C]
    rw [Polynomial.derivative_sub, sub_eq_zero] at hd0
    exact hα_deriv_ne i j hij hd0
  have hRHS : HasNonConstDistinctExps p α :=
    (hasNonConstDistinctExps_iff p α).mpr ⟨hp, hα_deg, hdiff⟩
  obtain ⟨hrat, q, Q, hq, hQ, hf_eq, τ, _, _, hnQ, hP_eq, σ, hσ_inj, hσ_prop⟩ :=
    theorem21_IB (k := 3) (by omega) (by omega) (by omega) hRHS hpoles hsat
  change (n : ℂ) • Q.derivative = (α (τ 0)).derivative at hnQ
  refine ⟨hrat 0 1 (by decide), hrat 1 2 (by decide), q, Q, hq, hQ, hf_eq,
    τ 0, τ 1, τ 2, σ 0, σ 1, ?_, ?_, ?_, ?_, ?_, ?_, hnQ, ?_, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
    have hx : τ.symm x = 0 ∨ τ.symm x = 1 ∨ τ.symm x = 2 := by
      generalize τ.symm x = y
      fin_cases y <;> simp
    rcases hx with h | h | h
    · left; exact (Equiv.symm_apply_eq τ).mp h
    · right; left; exact (Equiv.symm_apply_eq τ).mp h
    · right; right; exact (Equiv.symm_apply_eq τ).mp h
  · exact hσ_inj.ne (by decide)
  · exact (hσ_prop 0).1
  · exact (hσ_prop 0).2.1.trans hPd
  · exact (hσ_prop 1).1
  · exact (hσ_prop 1).2.1.trans hPd
  · have h1 := (hσ_prop 0).2.2
    change (σ 0 : ℂ) • Q.derivative = (α (τ 1)).derivative at h1
    rw [← hnQ, smul_comm (σ 0 : ℂ) (n : ℂ) Q.derivative, h1]
  · have h2 := (hσ_prop 1).2.2
    change (σ 1 : ℂ) • Q.derivative = (α (τ 2)).derivative at h2
    rw [← hnQ, smul_comm (σ 1 : ℂ) (n : ℂ) Q.derivative, h2]
  · filter_upwards [hP_eq] with z hz
    rw [hz, Fin.sum_univ_two]
    rfl

end Papers.arxiv_2103_14893

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mario DeFranco, "On Taylor series of zeros with general base function", arXiv:2103.07831 (v1),
https://arxiv.org/abs/2103.07831. Original paper copyright (c) 2021 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Iterated Derivation Subset Identity (`arXiv:2103.07831`)

Formalization of the powerset identity for iterated derivations of finite products from
Mario DeFranco, *On Taylor series of zeros with general base function* (`arXiv:2103.07831v1`).
Given a derivation `δ : Derivation R₀ R R` on a commutative semiring `R`, elements `fA fB : R`,
and an indexed family `f : ι → R` over a finite set `s : Finset ι`, summing the left-hand
iterated derivation factor `derivSetLeft δ s w fA f` times `(δ^[w.card]) (fB * ∏ i ∈ w, f i)`
over all subsets `w ∈ s.powerset` equals `(δ^[s.card]) (fA * fB * ∏ i ∈ s, f i)`.

## Main declarations

- `Papers.arxiv_2103_07831.derivSetLeft`, `Papers.arxiv_2103_07831.derivSetLeft_def`,
  `Papers.arxiv_2103_07831.derivSetLeft_self`,
  `Papers.arxiv_2103_07831.derivSetLeft_of_ssubset`:
  left-hand powerset factor `fA` when `s \ w = ∅` and
  `(δ^[(s \ w).card - 1]) (δ fA * ∏ i ∈ s \ w, f i)` otherwise, with defining and boundary API.
- `Papers.arxiv_2103_07831.sum_powerset_iterate_derivation_prod`:
  general `Finset ι` powerset identity for iterated derivations of products.
- `Papers.arxiv_2103_07831.sum_subset_Icc_iterate_derivation_prod`:
  exact `[1, M]` interval specialization over `Finset.Icc 1 M`.
- `Papers.arxiv_2103_07831.sum_powerset_iterate_powerSeries_derivative_prod`:
  specialization to `PowerSeries.derivative (R := K)` on formal power series `PowerSeries K`.

## Source correspondence

- `main.tex` (Section 2, lines 357–367; applied in Section 3,
  line 635):
  - `` (`\eqref{deriv set}`): `derivSetLeft`,
    `sum_powerset_iterate_derivation_prod`, `sum_subset_Icc_iterate_derivation_prod`, and
    `sum_powerset_iterate_powerSeries_derivative_prod`
    (generalized from commutative rings to arbitrary commutative semirings).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_07831

section PolynomialAbelIdentity

open MvPolynomial

private noncomputable def abelLeft {ι : Type*} [DecidableEq ι] (s w : Finset ι) :
    MvPolynomial (Option (Option ι)) ℕ :=
  if (s \ w).card = 0 then 1
  else X none * (X none + ∑ i ∈ s \ w, X (some (some i))) ^ ((s \ w).card - 1)

private noncomputable def abelRight {ι : Type*} (w : Finset ι) :
    MvPolynomial (Option (Option ι)) ℕ :=
  (X (some none) + ∑ i ∈ w, X (some (some i))) ^ w.card

private noncomputable def abelLHS {ι : Type*} [DecidableEq ι] (s : Finset ι) :
    MvPolynomial (Option (Option ι)) ℕ :=
  ∑ w ∈ s.powerset, abelLeft s w * abelRight w

private noncomputable def abelRHS {ι : Type*} (s : Finset ι) :
    MvPolynomial (Option (Option ι)) ℕ :=
  (X none + X (some none) + ∑ i ∈ s, X (some (some i))) ^ s.card

private lemma coeff_aeval_option_elim_zero {τ : Type*}
    (P : MvPolynomial (Option τ) ℕ) (d : τ →₀ ℕ) :
    (aeval (Option.elim · (0 : MvPolynomial τ ℕ) X) P).coeff d =
      P.coeff (d.optionElim 0) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | monomial m a =>
    rw [aeval_monomial, algebraMap_eq]
    rw [Finsupp.prod_option_index]
    · by_cases hm : m none = 0
      · have hprod : m.some.prod (fun i e ↦ (X i : MvPolynomial τ ℕ) ^ e) =
            monomial m.some 1 := by
          rw [monomial_eq, map_one, one_mul]
        rw [Option.elim_none, hm, pow_zero, one_mul]
        have hprod' :
            m.some.prod (fun i e ↦ (Option.elim (some i) (0 : MvPolynomial τ ℕ) X) ^ e) =
              monomial m.some 1 := hprod
        rw [hprod', C_mul_monomial, mul_one, coeff_monomial, coeff_monomial]
        have heq : m = d.optionElim 0 ↔ m.some = d := by
          constructor
          · intro h
            ext i
            have hi := DFunLike.congr_fun h (some i)
            simpa using hi
          · intro h
            ext (none | i)
            · simp [hm]
            · simpa using DFunLike.congr_fun h i
        simp [heq]
      · simp only [Option.elim_none, zero_pow hm, zero_mul, mul_zero,
          AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, coeff_monomial]
        split_ifs with h
        · exfalso; exact hm (by simpa using DFunLike.congr_fun h none)
        · rfl
    · simp
    · intros; rw [pow_add]

private lemma mvPolynomial_option_eq_of_pderiv_eq_of_eval_zero {τ : Type*}
    {P Q : MvPolynomial (Option τ) ℕ}
    (hp : pderiv none P = pderiv none Q)
    (h0 : aeval (Option.elim · (0 : MvPolynomial τ ℕ) X) P =
      aeval (Option.elim · (0 : MvPolynomial τ ℕ) X) Q) :
    P = Q := by
  ext m
  by_cases hm : m none = 0
  · have hm_eq : m = m.some.optionElim 0 := by
      ext (none | i) <;> simp [hm]
    rw [hm_eq, ← coeff_aeval_option_elim_zero, ← coeff_aeval_option_elim_zero, h0]
  · let m' : Option τ →₀ ℕ := m - Finsupp.single none 1
    have hm_pos : 1 ≤ m none := Nat.pos_of_ne_zero hm
    have hm' : m' + Finsupp.single none 1 = m := by
      ext (none | i)
      · simp [m', Nat.sub_add_cancel hm_pos]
      · simp [m']
    have hc := congrArg (fun f : MvPolynomial (Option τ) ℕ ↦ f.coeff m') hp
    rw [coeff_pderiv, coeff_pderiv, hm'] at hc
    exact Nat.mul_right_cancel (Nat.succ_pos (m' none)) hc

private noncomputable def substAddX {ι : Type*} (j : ι) :
    MvPolynomial (Option (Option ι)) ℕ →ₐ[ℕ] MvPolynomial (Option (Option ι)) ℕ :=
  aeval (Option.elim · (X none + X (some (some j))) (X ∘ some))

private lemma substAddX_X_none {ι : Type*} (j : ι) :
    substAddX j (X none) = X none + X (some (some j)) := by
  simp [substAddX]

private lemma substAddX_X_some {ι : Type*} (j : ι) (y : Option ι) :
    substAddX j (X (some y)) = X (some y) := by
  simp [substAddX]

private lemma substAddX_abelRight {ι : Type*} (j : ι) (w : Finset ι) :
    substAddX j (abelRight w) = abelRight w := by
  simp [abelRight, map_pow, map_add, map_sum, substAddX_X_some]

private lemma pderiv_none_abelRight {ι : Type*} (w : Finset ι) :
    pderiv none (abelRight w) = 0 := by
  have hbase : pderiv none
      (X (some none) + ∑ i ∈ w, (X (some (some i)) : MvPolynomial (Option (Option ι)) ℕ)) = 0 := by
    simp [map_add, map_sum, pderiv_X_of_ne]
  rw [abelRight, pderiv_pow, hbase, mul_zero]

private lemma pderiv_none_abelLeft {ι : Type*} [DecidableEq ι] (s w : Finset ι) :
    pderiv none (abelLeft s w) = ∑ j ∈ s \ w, substAddX j (abelLeft (s.erase j) w) := by
  rcases hcard : (s \ w).card with _ | _ | m
  · have hemp : s \ w = ∅ := Finset.card_eq_zero.mp hcard
    simp [abelLeft, hemp]
  · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcard
    have hcard_erase : ((s.erase j₀) \ w).card = 0 := by
      rw [Finset.erase_sdiff_comm, hj₀, Finset.erase_singleton, Finset.card_empty]
    have hsub : s.erase j₀ ⊆ w :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard_erase)
    simp [abelLeft, hj₀, hsub]
  · have hne : (s \ w).card ≠ 0 := by simp [hcard]
    set S : MvPolynomial (Option (Option ι)) ℕ :=
      X none + ∑ i ∈ s \ w, X (some (some i))
    have hS : pderiv none S = 1 := by
      simp [S, map_add, map_sum]
    have hlhs : pderiv none (abelLeft s w) =
        (((m + 2 : ℕ) : MvPolynomial (Option (Option ι)) ℕ) * X none +
          ∑ i ∈ s \ w, X (some (some i))) * S ^ m := by
      rw [abelLeft, ite_eq_right hne, hcard, Nat.add_sub_cancel]
      rw [pderiv_mul, pderiv_X_self, one_mul, pderiv_pow, hS, mul_one]
      have hpow : S ^ (m + 1) = S * S ^ m := pow_succ' S m
      rw [hpow]
      simp only [S]
      push_cast
      ring
    have hrhs : (∑ j ∈ s \ w, substAddX j (abelLeft (s.erase j) w)) =
        ∑ j ∈ s \ w, (X none + X (some (some j))) * S ^ m := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hsub : ((s.erase j) \ w).card = m + 1 := by
        rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem hj, hcard]
        simp
      have hsum : X (some (some j)) + ∑ i ∈ (s \ w).erase j,
          (X (some (some i)) : MvPolynomial (Option (Option ι)) ℕ) =
          ∑ i ∈ s \ w, X (some (some i)) :=
        Finset.add_sum_erase (s \ w) (fun i ↦ X (some (some i))) hj
      rw [abelLeft, ite_eq_right (by simp [hsub]), hsub, Nat.add_sub_cancel]
      simp only [map_mul, map_pow, map_add, map_sum, substAddX_X_none, substAddX_X_some,
        Finset.erase_sdiff_comm]
      rw [add_assoc (X none), hsum]
    rw [hlhs, hrhs, ← Finset.sum_mul]
    congr 1
    simp only [Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul]

private lemma pderiv_none_abelLHS {ι : Type*} [DecidableEq ι] (s : Finset ι) :
    pderiv none (abelLHS s) = ∑ j ∈ s, substAddX j (abelLHS (s.erase j)) := by
  have h1 : pderiv none (abelLHS s) =
      ∑ w ∈ s.powerset, ∑ j ∈ s \ w, substAddX j (abelLeft (s.erase j) w * abelRight w) := by
    rw [abelLHS, map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [pderiv_mul, pderiv_none_abelRight, mul_zero, add_zero, pderiv_none_abelLeft,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, substAddX_abelRight]
  rw [h1]
  have hswap :
      (∑ w ∈ s.powerset, ∑ j ∈ s \ w, substAddX j (abelLeft (s.erase j) w * abelRight w)) =
        ∑ j ∈ s, ∑ w ∈ (s.erase j).powerset,
          substAddX j (abelLeft (s.erase j) w * abelRight w) := by
    let F : Finset ι → ι → MvPolynomial (Option (Option ι)) ℕ :=
      fun w j ↦ substAddX j (abelLeft (s.erase j) w * abelRight w)
    calc
      (∑ w ∈ s.powerset, ∑ j ∈ s \ w, F w j)
        = ∑ w ∈ s.powerset, ∑ j ∈ s, if j ∉ w then F w j else 0 := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [Finset.sdiff_eq_filter, Finset.sum_filter]
      _ = ∑ j ∈ s, ∑ w ∈ s.powerset, if j ∉ w then F w j else 0 := Finset.sum_comm
      _ = ∑ j ∈ s, ∑ w ∈ (s.erase j).powerset, F w j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [← Finset.sum_filter]
          congr 1
          ext w
          simp [Finset.mem_powerset, Finset.subset_erase]
  rw [hswap]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [abelLHS, map_sum]

private lemma pderiv_none_abelRHS {ι : Type*} [DecidableEq ι] (s : Finset ι) :
    pderiv none (abelRHS s) = ∑ j ∈ s, substAddX j (abelRHS (s.erase j)) := by
  by_cases hs : s = ∅
  · subst hs; simp [abelRHS]
  · have hbase : pderiv none (X none + X (some none) +
        ∑ i ∈ s, (X (some (some i)) : MvPolynomial (Option (Option ι)) ℕ)) = 1 := by
      simp [map_add, map_sum]
    rw [abelRHS, pderiv_pow, hbase, mul_one]
    have hrhs : ∀ j ∈ s, substAddX j (abelRHS (s.erase j)) =
        (X none + X (some none) + ∑ i ∈ s, X (some (some i))) ^ (s.card - 1) := by
      intro j hj
      rw [abelRHS, map_pow, map_add, map_add, map_sum, substAddX_X_none, substAddX_X_some,
        Finset.card_erase_of_mem hj]
      simp_rw [substAddX_X_some]
      congr 1
      have hsum : X (some (some j)) + ∑ i ∈ s.erase j,
          (X (some (some i)) : MvPolynomial (Option (Option ι)) ℕ) =
          ∑ i ∈ s, X (some (some i)) :=
        Finset.add_sum_erase s (fun i ↦ X (some (some i))) hj
      rw [← hsum]
      ring
    rw [Finset.sum_congr rfl hrhs, Finset.sum_const, nsmul_eq_mul]

private lemma eval_zero_abelLHS_eq_abelRHS {ι : Type*} [DecidableEq ι] (s : Finset ι) :
    aeval (Option.elim · (0 : MvPolynomial (Option ι) ℕ) X) (abelLHS s) =
      aeval (Option.elim · (0 : MvPolynomial (Option ι) ℕ) X) (abelRHS s) := by
  let φ : MvPolynomial (Option (Option ι)) ℕ →ₐ[ℕ] MvPolynomial (Option ι) ℕ :=
    aeval (Option.elim · 0 X)
  have hLHS : φ (abelLHS s) = φ (abelLeft s s * abelRight s) := by
    rw [abelLHS, map_sum]
    refine Finset.sum_eq_single s (fun w hw hne ↦ ?_)
      (fun hs ↦ (hs (Finset.mem_powerset_self s)).elim)
    have hcard : (s \ w).card ≠ 0 := by
      rw [Finset.mem_powerset] at hw
      intro hc
      exact hne (Finset.Subset.antisymm hw
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hc)))
    simp [φ, abelLeft, hcard, map_mul]
  rw [hLHS]
  simp [φ, abelLeft, abelRight, abelRHS, map_pow, map_add, map_sum]

private lemma abelLHS_eq_abelRHS_of_card {ι : Type*} [DecidableEq ι] :
    ∀ n : ℕ, ∀ s : Finset ι, s.card = n → abelLHS s = abelRHS s
  | 0, s, hs => by
    have hemp : s = ∅ := Finset.card_eq_zero.mp hs
    subst hemp
    simp [abelLHS, abelLeft, abelRight, abelRHS]
  | n + 1, s, hs => by
    apply mvPolynomial_option_eq_of_pderiv_eq_of_eval_zero
    · rw [pderiv_none_abelLHS, pderiv_none_abelRHS]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [abelLHS_eq_abelRHS_of_card n (s.erase j) (by rw [Finset.card_erase_of_mem hj, hs]; simp)]
    · exact eval_zero_abelLHS_eq_abelRHS s

private lemma abelLHS_eq_abelRHS {ι : Type*} [DecidableEq ι] (s : Finset ι) :
    abelLHS s = abelRHS s :=
  abelLHS_eq_abelRHS_of_card s.card s rfl

end PolynomialAbelIdentity

section EvalDeriv

private noncomputable def evalDeriv {R₀ R κ : Type*} [CommSemiring R₀] [CommSemiring R]
    [Algebra R₀ R] (δ : Derivation R₀ R R) (u : Finset κ) (g : κ → R) :
    MvPolynomial κ ℕ →+ R where
  toFun P := (AddMonoidAlgebra.coeff P).sum fun α c ↦ c • ∏ k ∈ u, (δ^[α k]) (g k)
  map_zero' := by simp
  map_add' P Q := by
    classical
    change (AddMonoidAlgebra.coeff P + AddMonoidAlgebra.coeff Q).sum _ = _
    exact Finsupp.sum_add_index (fun _ _ ↦ zero_nsmul _) (fun _ _ _ _ ↦ add_nsmul _ _ _)

private lemma evalDeriv_eq_sum {R₀ R κ : Type*} [CommSemiring R₀] [CommSemiring R]
    [Algebra R₀ R] (δ : Derivation R₀ R R) (u : Finset κ) (g : κ → R) (P : MvPolynomial κ ℕ) :
    evalDeriv δ u g P =
      ∑ α ∈ MvPolynomial.support P, P.coeff α • ∏ k ∈ u, (δ^[α k]) (g k) := by
  dsimp [evalDeriv]
  exact MvPolynomial.sum_def

private lemma evalDeriv_monomial {R₀ R κ : Type*} [CommSemiring R₀] [CommSemiring R]
    [Algebra R₀ R] (δ : Derivation R₀ R R) (u : Finset κ) (g : κ → R) (α : κ →₀ ℕ) (c : ℕ) :
    evalDeriv δ u g (MvPolynomial.monomial α c) = c • ∏ k ∈ u, (δ^[α k]) (g k) := by
  classical
  change (Finsupp.single α c).sum (fun β d ↦ d • ∏ k ∈ u, (δ^[β k]) (g k)) = _
  exact Finsupp.sum_single_index (zero_nsmul _)

private lemma evalDeriv_one {R₀ R κ : Type*} [CommSemiring R₀] [CommSemiring R]
    [Algebra R₀ R] (δ : Derivation R₀ R R) (u : Finset κ) (g : κ → R) :
    evalDeriv δ u g 1 = ∏ k ∈ u, g k := by
  change evalDeriv δ u g (MvPolynomial.monomial 0 1) = _
  rw [evalDeriv_monomial, one_nsmul]
  simp

private lemma evalDeriv_X_mul {R₀ R κ : Type*} [CommSemiring R₀] [CommSemiring R]
    [Algebra R₀ R] [DecidableEq κ] (δ : Derivation R₀ R R) (u : Finset κ) (g : κ → R)
    {x₀ : κ} (hx₀ : x₀ ∈ u) (P : MvPolynomial κ ℕ) :
    evalDeriv δ u g (MvPolynomial.X x₀ * P) =
      evalDeriv δ u (Function.update g x₀ (δ (g x₀))) P := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp [mul_add, map_add, hP, hQ]
  | monomial α c =>
    have hmul : (MvPolynomial.X x₀ : MvPolynomial κ ℕ) * MvPolynomial.monomial α c =
        MvPolynomial.monomial (Finsupp.single x₀ 1 + α) c := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hmul, evalDeriv_monomial, evalDeriv_monomial]
    congr 1
    rw [← Finset.mul_prod_erase u _ hx₀, ← Finset.mul_prod_erase u _ hx₀]
    congr 1
    · simp [add_comm 1 (α x₀), Function.iterate_succ_apply]
    · refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hne : k ≠ x₀ := Finset.ne_of_mem_erase hk
      have hsingle : (Finsupp.single x₀ 1 : κ →₀ ℕ) k = 0 :=
        Finsupp.single_eq_of_ne hne
      simp [hsingle, Function.update_of_ne hne]

private lemma evalDeriv_mul_of_disjoint {R₀ R κ : Type*} [CommSemiring R₀] [CommSemiring R]
    [Algebra R₀ R] [DecidableEq κ] (δ : Derivation R₀ R R) {u₁ u₂ : Finset κ} (g : κ → R)
    (hdisj : Disjoint u₁ u₂) {P₁ P₂ : MvPolynomial κ ℕ}
    (hP₁ : P₁.vars ⊆ u₁) (hP₂ : P₂.vars ⊆ u₂) :
    evalDeriv δ u₁ g P₁ * evalDeriv δ u₂ g P₂ =
      evalDeriv δ (u₁ ∪ u₂) g (P₁ * P₂) := by
  have hR : P₁ * P₂ = ∑ α ∈ MvPolynomial.support P₁, ∑ β ∈ MvPolynomial.support P₂,
      MvPolynomial.monomial (α + β) (P₁.coeff α * P₂.coeff β) := by
    conv_lhs => rw [P₁.as_sum, P₂.as_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [MvPolynomial.monomial_mul_monomial]
  rw [hR, map_sum]
  simp_rw [map_sum, evalDeriv_monomial]
  rw [evalDeriv_eq_sum, evalDeriv_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  rw [smul_mul_smul_comm]
  congr 1
  rw [Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk2 : k ∉ P₂.vars := fun hmem ↦
      Finset.disjoint_left.mp hdisj hk (hP₂ hmem)
    have hβ0 : β k = 0 := MvPolynomial.mem_support_notMem_vars_zero hβ hk2
    simp [hβ0]
  · refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk1 : k ∉ P₁.vars := fun hmem ↦
      Finset.disjoint_right.mp hdisj hk (hP₁ hmem)
    have hα0 : α k = 0 := MvPolynomial.mem_support_notMem_vars_zero hα hk1
    simp [hα0]

private lemma derivation_prod {R₀ R κ : Type*} [CommSemiring R₀] [CommSemiring R]
    [Algebra R₀ R] [DecidableEq κ] (δ : Derivation R₀ R R) (u : Finset κ) (g : κ → R) :
    δ (∏ k ∈ u, g k) = ∑ k₀ ∈ u, ∏ k ∈ u, Function.update g k₀ (δ (g k₀)) k := by
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.prod_insert ha, δ.leibniz, smul_eq_mul, smul_eq_mul, ih,
      Finset.sum_insert ha, add_comm (g a * _), Finset.mul_sum]
    congr 1
    · rw [Finset.prod_insert ha, Function.update_self, mul_comm (∏ k ∈ u, g k)]
      congr 1
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hk ha)]
    · refine Finset.sum_congr rfl fun k₀ hk₀ ↦ ?_
      rw [Finset.prod_insert ha, Function.update_of_ne (ne_of_mem_of_not_mem hk₀ ha).symm]

private lemma iterate_derivation_sum {R₀ R κ : Type*} [CommSemiring R₀] [CommSemiring R]
    [Algebra R₀ R] (δ : Derivation R₀ R R) (n : ℕ) (u : Finset κ) (h : κ → R) :
    (δ^[n]) (∑ k ∈ u, h k) = ∑ k ∈ u, (δ^[n]) (h k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp_rw [← Function.iterate_succ_apply']

private lemma iterate_derivation_prod_eq_evalDeriv {R₀ R κ : Type*} [CommSemiring R₀]
    [CommSemiring R] [Algebra R₀ R] (δ : Derivation R₀ R R) :
    ∀ n : ℕ, ∀ (u : Finset κ) (g : κ → R),
      (δ^[n]) (∏ k ∈ u, g k) = evalDeriv δ u g ((∑ k ∈ u, MvPolynomial.X k) ^ n)
  | 0, u, g => by simp [evalDeriv_one]
  | n + 1, u, g => by
    classical
    rw [Function.iterate_succ_apply, derivation_prod, iterate_derivation_sum]
    have hstep : ∀ k₀ ∈ u, (δ^[n]) (∏ k ∈ u, Function.update g k₀ (δ (g k₀)) k) =
        evalDeriv δ u g (MvPolynomial.X k₀ * (∑ k ∈ u, MvPolynomial.X k) ^ n) := by
      intro k₀ hk₀
      rw [iterate_derivation_prod_eq_evalDeriv δ n u _, ← evalDeriv_X_mul δ u g hk₀]
    rw [Finset.sum_congr rfl hstep, ← map_sum, ← Finset.sum_mul, ← pow_succ']

end EvalDeriv

section MainTheorems

variable {R₀ R : Type*} [CommSemiring R₀] [CommSemiring R] [Algebra R₀ R]

/-- Left-hand powerset factor in the iterated derivation subset identity: `fA` when `s \ w` is
empty, and `(δ^[(s \ w).card - 1]) (δ fA * ∏ i ∈ s \ w, f i)` otherwise. -/
def derivSetLeft {ι : Type*} [DecidableEq ι] (δ : Derivation R₀ R R) (s w : Finset ι)
    (fA : R) (f : ι → R) : R :=
  if (s \ w).card = 0 then fA
  else (δ^[(s \ w).card - 1]) (δ fA * ∏ i ∈ s \ w, f i)

/-- Unfolding lemma for `derivSetLeft`. -/
theorem derivSetLeft_def {ι : Type*} [DecidableEq ι] (δ : Derivation R₀ R R)
    (s w : Finset ι) (fA : R) (f : ι → R) :
    derivSetLeft δ s w fA f =
      if (s \ w).card = 0 then fA
      else (δ^[(s \ w).card - 1]) (δ fA * ∏ i ∈ s \ w, f i) :=
  rfl

/-- At `w = s`, the complement `s \ s` is empty, so `derivSetLeft δ s s fA f = fA`. -/
@[simp, grind =]
theorem derivSetLeft_self {ι : Type*} [DecidableEq ι] (δ : Derivation R₀ R R)
    (s : Finset ι) (fA : R) (f : ι → R) :
    derivSetLeft δ s s fA f = fA := by
  simp [derivSetLeft_def]

/-- When `w ⊂ s`, the complement `s \ w` is nonempty, so `derivSetLeft δ s w fA f` evaluates to
`(δ^[(s \ w).card - 1]) (δ fA * ∏ i ∈ s \ w, f i)`. -/
theorem derivSetLeft_of_ssubset {ι : Type*} [DecidableEq ι] (δ : Derivation R₀ R R)
    {s w : Finset ι} (h : w ⊂ s) (fA : R) (f : ι → R) :
    derivSetLeft δ s w fA f = (δ^[(s \ w).card - 1]) (δ fA * ∏ i ∈ s \ w, f i) := by
  have hne : (s \ w).card ≠ 0 := by
    rw [Finset.card_ne_zero]
    exact Finset.sdiff_nonempty.mpr h.not_subset
  simp [derivSetLeft_def, hne]

private noncomputable def uLeft {ι : Type*} [DecidableEq ι] (s w : Finset ι) :
    Finset (Option (Option ι)) :=
  insert none ((s \ w).image (some ∘ some))

private noncomputable def uRight {ι : Type*} [DecidableEq ι] (w : Finset ι) :
    Finset (Option (Option ι)) :=
  insert (some none) (w.image (some ∘ some))

private noncomputable def uAll {ι : Type*} [DecidableEq ι] (s : Finset ι) :
    Finset (Option (Option ι)) :=
  insert none (insert (some none) (s.image (some ∘ some)))

private lemma some_some_injective {ι : Type*} :
    Function.Injective (some ∘ some : ι → Option (Option ι)) :=
  (Option.some_injective (Option ι)).comp (Option.some_injective ι)

private lemma uLeft_disjoint_uRight {ι : Type*} [DecidableEq ι] (s w : Finset ι) :
    Disjoint (uLeft s w) (uRight w) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [uLeft, uRight, Finset.mem_insert, Finset.mem_image, Function.comp_apply] at hx1 hx2
  rcases hx1 with rfl | ⟨i, hi, rfl⟩
  · rcases hx2 with h | ⟨i, _, h⟩ <;> simp at h
  · rcases hx2 with h | ⟨j, hj, h⟩
    · simp at h
    · have hij : i = j := (some_some_injective h).symm
      subst hij
      exact (Finset.mem_sdiff.mp hi).2 hj

private lemma uLeft_union_uRight {ι : Type*} [DecidableEq ι] {s w : Finset ι} (hw : w ⊆ s) :
    uLeft s w ∪ uRight w = uAll s := by
  ext x
  simp only [uLeft, uRight, uAll, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
    Function.comp_apply, Finset.mem_sdiff]
  constructor
  · rintro ((rfl | ⟨i, ⟨his, _⟩, rfl⟩) | (rfl | ⟨i, hiw, rfl⟩))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨i, his, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨i, hw hiw, rfl⟩)
  · rintro (rfl | rfl | ⟨i, his, rfl⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · by_cases hiw : i ∈ w
      · exact Or.inr (Or.inr ⟨i, hiw, rfl⟩)
      · exact Or.inl (Or.inr ⟨i, ⟨his, hiw⟩, rfl⟩)

private lemma abelLeft_vars_subset {ι : Type*} [DecidableEq ι] (s w : Finset ι) :
    (abelLeft s w).vars ⊆ uLeft s w := by
  by_cases hcard : (s \ w).card = 0
  · simp [abelLeft, hcard]
  · rw [abelLeft, ite_eq_right hcard]
    refine Finset.Subset.trans (MvPolynomial.vars_mul _ _) ?_
    refine Finset.union_subset ?_ ?_
    · simp [uLeft]
    · refine Finset.Subset.trans (MvPolynomial.vars_pow _ _) ?_
      refine Finset.Subset.trans (MvPolynomial.vars_add_subset _ _) ?_
      refine Finset.union_subset (by simp [uLeft]) ?_
      refine Finset.Subset.trans (MvPolynomial.vars_sum_subset _ _) ?_
      intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨i, hi, hxi⟩ := hx
      simp only [MvPolynomial.vars_X, Finset.mem_singleton] at hxi
      subst hxi
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)

private lemma abelRight_vars_subset {ι : Type*} [DecidableEq ι] (w : Finset ι) :
    (abelRight w).vars ⊆ uRight w := by
  rw [abelRight]
  refine Finset.Subset.trans (MvPolynomial.vars_pow _ _) ?_
  refine Finset.Subset.trans (MvPolynomial.vars_add_subset _ _) ?_
  refine Finset.union_subset (by simp [uRight]) ?_
  refine Finset.Subset.trans (MvPolynomial.vars_sum_subset _ _) ?_
  intro x hx
  rw [Finset.mem_biUnion] at hx
  obtain ⟨i, hi, hxi⟩ := hx
  simp only [MvPolynomial.vars_X, Finset.mem_singleton] at hxi
  subst hxi
  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)

/-- General `Finset` form of the iterated derivation subset identity: for any commutative
semiring `R`, `R₀`-derivation `δ : Derivation R₀ R R`, finite set `s : Finset ι`, elements
`fA fB : R`, and family `f : ι → R`,
`∑ w ∈ s.powerset, derivSetLeft δ s w fA f * (δ^[w.card]) (fB * ∏ i ∈ w, f i) =`
`(δ^[s.card]) (fA * fB * ∏ i ∈ s, f i)`. -/
theorem sum_powerset_iterate_derivation_prod {ι : Type*} [DecidableEq ι]
    (δ : Derivation R₀ R R) (s : Finset ι) (fA fB : R) (f : ι → R) :
    ∑ w ∈ s.powerset,
      derivSetLeft δ s w fA f * (δ^[w.card]) (fB * ∏ i ∈ w, f i) =
      (δ^[s.card]) (fA * fB * ∏ i ∈ s, f i) := by
  let G : Option (Option ι) → R := fun v ↦
    match v with
    | none => fA
    | some none => fB
    | some (some i) => f i
  have hL_eval : ∀ w ∈ s.powerset,
      derivSetLeft δ s w fA f = evalDeriv δ (uLeft s w) G (abelLeft s w) := by
    intro w _
    by_cases hcard : (s \ w).card = 0
    · have hemp : s \ w = ∅ := Finset.card_eq_zero.mp hcard
      simp [derivSetLeft_def, abelLeft, evalDeriv_one, uLeft, hemp, G]
    · have hnone_uL : (none : Option (Option ι)) ∈ uLeft s w := Finset.mem_insert_self _ _
      have hnone_not : (none : Option (Option ι)) ∉ (s \ w).image (some ∘ some) := by
        simp
      have hsumX : (∑ k ∈ uLeft s w, (MvPolynomial.X k : MvPolynomial (Option (Option ι)) ℕ)) =
          MvPolynomial.X none + ∑ i ∈ s \ w, MvPolynomial.X (some (some i)) := by
        rw [uLeft, Finset.sum_insert hnone_not,
          Finset.sum_image (fun a _ b _ h ↦ some_some_injective h)]
        rfl
      have hprodG : (∏ k ∈ uLeft s w, Function.update G none (δ fA) k) =
          δ fA * ∏ i ∈ s \ w, f i := by
        rw [uLeft, Finset.prod_insert hnone_not, Function.update_self,
          Finset.prod_image (fun a _ b _ h ↦ some_some_injective h)]
        rfl
      rw [derivSetLeft_def, ite_eq_right hcard, abelLeft, ite_eq_right hcard,
        evalDeriv_X_mul δ (uLeft s w) G hnone_uL, ← hsumX,
        ← iterate_derivation_prod_eq_evalDeriv δ ((s \ w).card - 1) (uLeft s w) _, hprodG]
  have hR_eval : ∀ w ∈ s.powerset,
      (δ^[w.card]) (fB * ∏ i ∈ w, f i) = evalDeriv δ (uRight w) G (abelRight w) := by
    intro w _
    have hsn_not : (some none : Option (Option ι)) ∉ w.image (some ∘ some) := by
      simp
    have hsumX : (∑ k ∈ uRight w, (MvPolynomial.X k : MvPolynomial (Option (Option ι)) ℕ)) =
        MvPolynomial.X (some none) + ∑ i ∈ w, MvPolynomial.X (some (some i)) := by
      rw [uRight, Finset.sum_insert hsn_not,
        Finset.sum_image (fun a _ b _ h ↦ some_some_injective h)]
      rfl
    have hprodG : (∏ k ∈ uRight w, G k) = fB * ∏ i ∈ w, f i := by
      rw [uRight, Finset.prod_insert hsn_not,
        Finset.prod_image (fun a _ b _ h ↦ some_some_injective h)]
      rfl
    rw [abelRight, ← hsumX, ← hprodG, iterate_derivation_prod_eq_evalDeriv δ w.card (uRight w) G]
  have hterm : ∀ w ∈ s.powerset,
      derivSetLeft δ s w fA f * (δ^[w.card]) (fB * ∏ i ∈ w, f i) =
        evalDeriv δ (uAll s) G (abelLeft s w * abelRight w) := by
    intro w hw
    rw [hL_eval w hw, hR_eval w hw,
      evalDeriv_mul_of_disjoint δ G (uLeft_disjoint_uRight s w)
        (abelLeft_vars_subset s w) (abelRight_vars_subset w),
      uLeft_union_uRight (Finset.mem_powerset.mp hw)]
  rw [Finset.sum_congr rfl hterm, ← map_sum, ← abelLHS, abelLHS_eq_abelRHS]
  have hnone_not : (none : Option (Option ι)) ∉ insert (some none) (s.image (some ∘ some)) := by
    simp
  have hsn_not : (some none : Option (Option ι)) ∉ s.image (some ∘ some) := by
    simp
  have hsumX : (∑ k ∈ uAll s, (MvPolynomial.X k : MvPolynomial (Option (Option ι)) ℕ)) =
      MvPolynomial.X none + MvPolynomial.X (some none) +
        ∑ i ∈ s, MvPolynomial.X (some (some i)) := by
    rw [uAll, Finset.sum_insert hnone_not, Finset.sum_insert hsn_not,
      Finset.sum_image (fun a _ b _ h ↦ some_some_injective h), add_assoc]
    rfl
  have hprodG : (∏ k ∈ uAll s, G k) = fA * fB * ∏ i ∈ s, f i := by
    rw [uAll, Finset.prod_insert hnone_not, Finset.prod_insert hsn_not,
      Finset.prod_image (fun a _ b _ h ↦ some_some_injective h), mul_assoc]
    rfl
  rw [abelRHS, ← hsumX, ← iterate_derivation_prod_eq_evalDeriv δ s.card (uAll s) G, hprodG]

/-- Exact `[1, M]` interval form of the iterated derivation subset identity over
`Finset.Icc 1 M`. -/
theorem sum_subset_Icc_iterate_derivation_prod (δ : Derivation R₀ R R) (M : ℕ)
    (fA fB : R) (f : ℕ → R) :
    ∑ w ∈ (Finset.Icc 1 M).powerset,
      derivSetLeft δ (Finset.Icc 1 M) w fA f * (δ^[w.card]) (fB * ∏ i ∈ w, f i) =
      (δ^[M]) (fA * fB * ∏ i ∈ Finset.Icc 1 M, f i) := by
  simpa [Nat.card_Icc] using
    sum_powerset_iterate_derivation_prod δ (Finset.Icc 1 M) fA fB f

end MainTheorems

section PowerSeries

/-- Formal power series specialization of the iterated derivation subset identity for
`PowerSeries.derivative`. -/
theorem sum_powerset_iterate_powerSeries_derivative_prod {K ι : Type*} [CommSemiring K]
    [DecidableEq ι] (s : Finset ι) (fA fB : PowerSeries K) (f : ι → PowerSeries K) :
    ∑ w ∈ s.powerset,
      derivSetLeft (PowerSeries.derivative (R := K)) s w fA f *
        ((PowerSeries.derivative (R := K))^[w.card]) (fB * ∏ i ∈ w, f i) =
      ((PowerSeries.derivative (R := K))^[s.card]) (fA * fB * ∏ i ∈ s, f i) :=
  sum_powerset_iterate_derivation_prod (PowerSeries.derivative (R := K)) s fA fB f

end PowerSeries

end Papers.arxiv_2103_07831

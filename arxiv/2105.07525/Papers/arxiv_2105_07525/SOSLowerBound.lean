module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuomas Hakoniemi, "Monomial-size vs.
   Bit-complexity in Sums-of-Squares and Polynomial Calculus", arXiv:2105.07525,
   https://arxiv.org/abs/2105.07525. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07525.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2105_07525.HyperplaneSeparation
import Papers.arxiv_2105_07525.PseudoExpectation
import Papers.arxiv_2105_07525.KnapsackLowerBound
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bound for Sums-of-Squares Bit-Complexity (Section 6)

This module proves the exponential size-vs-coefficient trade-off for SOS refutations of `Q_n`
(Theorem 3, ``) and the resulting `2^{Ω(n)}` bit-complexity lower bound
for rational SOS refutations of `Q_n` (Corollary 2, ``) from
`arXiv:2105.07525`, Section 6.

## Main results

* `Papers.arxiv_2105_07525.sosRefutation_constraintsQ_lastLift_norm_ge`: pinpointed lift bound
  from the proof of Theorem 3 (`ArXiv_Version.tex:448-451`, `609`): any SOS refutation of `Q_n`
  whose squares and lifts are supported in a monomial set `S` of size `< 2^{c n}` (`c = 1 / 100`,
  `n ≥ 50000`) has `‖π.lifts (ks_n^2)‖ ≥ 2^{2^n} / 2^{c n}`.
* `Papers.arxiv_2105_07525.exists_const_sos_monomial_or_coeff_lower_bound`:
  **Theorem 3** (`main-theorem-sos`): there exists `c > 0` such that for all sufficiently large
  `n`, every SOS refutation of `Q_n` has at least `2^{c n}` distinct explicit monomials or contains
  a coefficient of magnitude at least `2^{2^n} / 2^{c n}`.
* `Papers.arxiv_2105_07525.exists_const_sos_bitComplexity_lower_bound`:
  **Corollary 2** (`sos-corollary`): any rational SOS refutation of `Q_n` has bit-complexity
  `2^{Ω(n)}`.
-/

public section

namespace Papers.arxiv_2105_07525

open MvPolynomial Cslib.Logic.PL

section SOSLowerBoundInternal

/-- Project a monomial in `QVar n` variables to block `i : Fin n`. -/
private noncomputable def projM {n : ℕ} (i : Fin n) (m : Monomial (Literal (QVar n))) :
    Monomial (Literal (Fin (2 * n))) :=
  Finsupp.equivFunOnFinite.symm fun v => m ((i, v.1), v.2)

private theorem projM_apply {n : ℕ} (i : Fin n) (m : Monomial (Literal (QVar n)))
    (v : Literal (Fin (2 * n))) : projM i m v = m ((i, v.1), v.2) := by
  simp [projM]

private theorem projM_zero {n : ℕ} (i : Fin n) :
    projM i (0 : Monomial (Literal (QVar n))) = 0 := by
  ext v; simp [projM_apply]

private theorem projM_add {n : ℕ} (i : Fin n) (m₁ m₂ : Monomial (Literal (QVar n))) :
    projM i (m₁ + m₂) = projM i m₁ + projM i m₂ := by
  ext v; simp [projM_apply]

/-- Embed a block-`i` monomial into `QVar n` monomials. -/
private noncomputable def embedM {n : ℕ} (i : Fin n) (m : Monomial (Literal (Fin (2 * n)))) :
    Monomial (Literal (QVar n)) :=
  m.mapDomain fun v => ((i, v.1), v.2)

private theorem embedM_inj {n : ℕ} (i : Fin n) :
    Function.Injective (fun v : Literal (Fin (2 * n)) => ((i, v.1), v.2)) := by
  rintro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1.2 h.2

private theorem projM_embedM_self {n : ℕ} (i : Fin n) (m : Monomial (Literal (Fin (2 * n)))) :
    projM i (embedM i m) = m := by
  ext v
  rw [projM_apply, embedM]
  induction m using Finsupp.induction with
  | zero => simp
  | single_add a b f _ _ ih =>
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply, Finsupp.add_apply, ih]
    congr 1
    simp only [Finsupp.single_apply]
    have hiff : ((i, a.1), a.2) = ((i, v.1), v.2) ↔ a = v :=
      ⟨fun h => embedM_inj i h, fun h => by rw [h]⟩
    simp [hiff]

private theorem projM_embedM_ne {n : ℕ} {i i' : Fin n} (hne : i' ≠ i)
    (m : Monomial (Literal (Fin (2 * n)))) :
    projM i' (embedM i m) = 0 := by
  ext ⟨j, b⟩
  rw [projM_apply, embedM]
  induction m using Finsupp.induction with
  | zero => simp
  | single_add a c f _ _ ih =>
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply, ih,
      Finsupp.zero_apply, add_zero]
    simp only [Finsupp.single_apply]
    have hne' : ((i, a.1), a.2) ≠ ((i', j), b) := fun h => by
      simp only [Prod.mk.injEq] at h
      exact hne h.1.1.symm
    simp [hne']

/-- Embed a block-`i` polynomial into `MvPolynomial (Literal (QVar n)) ℝ`. -/
private noncomputable def embedPoly {n : ℕ} (i : Fin n) :
    MvPolynomial (Literal (Fin (2 * n))) ℝ →ₐ[ℝ] MvPolynomial (Literal (QVar n)) ℝ :=
  MvPolynomial.rename fun v => ((i, v.1), v.2)

private theorem embedPoly_monomial {n : ℕ} (i : Fin n) (m : Monomial (Literal (Fin (2 * n))))
    (c : ℝ) : embedPoly i (monomial m c) = monomial (embedM i m) c := by
  simp [embedPoly, embedM, MvPolynomial.rename_monomial]

private theorem embedPoly_posBoolAxiom {n : ℕ} (i : Fin n) (j : Fin (2 * n)) :
    embedPoly i (posBoolAxiom j : MvPolynomial (Literal (Fin (2 * n))) ℝ) =
      posBoolAxiom (i, j) := by
  simp [embedPoly, posBoolAxiom, Algebraic.boolAxiom]

private theorem embedPoly_twinCompAxiom {n : ℕ} (i : Fin n) (j : Fin (2 * n)) :
    embedPoly i (twinCompAxiom j : MvPolynomial (Literal (Fin (2 * n))) ℝ) =
      twinCompAxiom (i, j) := by
  simp [embedPoly, twinCompAxiom, PCR.complementAxiom]

private theorem embedPoly_knapsackPoly {n : ℕ} (i : Fin n) (ε : ℝ) :
    embedPoly i (knapsackPoly (2 * n) ((n : ℝ) + ε)) = ksPoly n i - C ε := by
  rw [knapsackPoly_eq, ksPoly_eq]
  simp only [embedPoly, posVar_eq, map_sub, map_sum, MvPolynomial.rename_X,
    MvPolynomial.rename_C, map_add]
  ring

private theorem embedPoly_ks {n : ℕ} (i : Fin n) :
    embedPoly i (knapsackPoly (2 * n) (n : ℝ)) = ksPoly n i := by
  rw [knapsackPoly_eq, ksPoly_eq]
  simp only [embedPoly, posVar_eq, map_sub, map_sum, MvPolynomial.rename_X, MvPolynomial.rename_C]

/-- Elementary exponential growth comparison: for `n ≥ 50000`, `(6n + 2) * 2^(n / 100) < s_n`. -/
private theorem enlarged_card_lt_knapsackSizeThreshold {n : ℕ} (hn : 50000 ≤ n) :
    (6 * (n : ℝ) + 2) * (2 : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ)) < knapsackSizeThreshold n := by
  have hnR : (50000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hpow : (2 : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ)) ≤ Real.exp ((n : ℝ) / 100) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.2
    have hnn : 0 ≤ (1 / 100 : ℝ) * (n : ℝ) := by positivity
    nlinarith
  have hpoly : 6 * (n : ℝ) + 2 ≤ Real.exp ((n : ℝ) / 100) := by
    let y : ℝ := (n : ℝ) / 100
    have hy : 0 ≤ y := by positivity
    have hy500 : 500 ≤ y := by dsimp only [y]; linarith
    have hsum := Real.sum_le_exp_of_nonneg hy 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    have hf3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hf3] at hsum
    have hy2 : 500 * y ≤ y ^ 2 := by nlinarith
    have hy3 : 250000 * y ≤ y ^ 3 := by
      have : 500 * (500 * y) ≤ y * y ^ 2 := mul_le_mul hy500 hy2 (by positivity) (by positivity)
      linarith [show y * y ^ 2 = y ^ 3 by ring]
    have hny : (n : ℝ) = 100 * y := by dsimp only [y]; ring
    nlinarith
  have hprod : (6 * (n : ℝ) + 2) * (2 : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ)) ≤
      Real.exp ((n : ℝ) / 50) := by
    calc (6 * (n : ℝ) + 2) * (2 : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ))
        ≤ Real.exp ((n : ℝ) / 100) * Real.exp ((n : ℝ) / 100) :=
          mul_le_mul hpoly hpow (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((n : ℝ) / 100 + (n : ℝ) / 100) := (Real.exp_add _ _).symm
      _ = Real.exp ((n : ℝ) / 50) := by ring_nf
  refine hprod.trans_lt ?_
  rw [knapsackSizeThreshold_eq]
  apply Real.exp_lt_exp.2
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 50)
    (by positivity : (0 : ℝ) < 32 * (2 * (n : ℝ) + 1))]
  nlinarith

/-- Total extension of an `S`-pseudoexpectation to all polynomials, vanishing outside `ℝ[S^2]`. -/
private noncomputable def extendPE {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Finset (MvPolynomial (Literal ι) ℝ)} {S : Finset (Monomial (Literal ι))}
    (E : SPseudoExpectation Q S) : MvPolynomial (Literal ι) ℝ →ₗ[ℝ] ℝ where
  toFun p := ∑ m ∈ p.support, p.coeff m *
    if h : m ∈ monomialProd S then
      E.eval (monomial m 1) (monomial_mem_polySpan h 1)
    else 0
  map_add' p q := by
    have h1 : p.support ⊆ p.support ∪ q.support := Finset.subset_union_left
    have h2 : q.support ⊆ p.support ∪ q.support := Finset.subset_union_right
    have h3 : (p + q).support ⊆ p.support ∪ q.support := MvPolynomial.support_add
    rw [Finset.sum_subset h3 (fun m _ hm => by
          rw [MvPolynomial.notMem_support_iff.1 hm, zero_mul]),
        Finset.sum_subset h1 (fun m _ hm => by
          rw [MvPolynomial.notMem_support_iff.1 hm, zero_mul]),
        Finset.sum_subset h2 (fun m _ hm => by
          rw [MvPolynomial.notMem_support_iff.1 hm, zero_mul]),
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul]
  map_smul' c p := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    have hsub : (c • p).support ⊆ p.support := by
      intro m hm
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      intro h0; apply hm; rw [MvPolynomial.coeff_smul, smul_eq_mul, h0, mul_zero]
    rw [Finset.sum_subset hsub (fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.1 hm, zero_mul])]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

private theorem extendPE_monomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Finset (MvPolynomial (Literal ι) ℝ)} {S : Finset (Monomial (Literal ι))}
    (E : SPseudoExpectation Q S) (m : Monomial (Literal ι)) (c : ℝ) :
    extendPE E (monomial m c) =
      c * if h : m ∈ monomialProd S then
          E.eval (monomial m 1) (monomial_mem_polySpan h 1)
        else 0 := by
  change ∑ s ∈ (monomial m c).support, (monomial m c).coeff s * _ = _
  by_cases hc : c = 0
  · simp [hc]
  · rw [MvPolynomial.support_monomial, ite_eq_right hc, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, ite_eq_left rfl]

private theorem extendPE_eq_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Finset (MvPolynomial (Literal ι) ℝ)} {S : Finset (Monomial (Literal ι))}
    (E : SPseudoExpectation Q S) {p : MvPolynomial (Literal ι) ℝ}
    (hp : p ∈ polySpan ℝ (monomialProd S)) :
    extendPE E p = E.eval p hp := by
  classical
  have hp_sub : (⟨p, hp⟩ : polySpan ℝ (monomialProd S)) =
      ∑ m ∈ p.support.attach, p.coeff m.1 •
        (⟨monomial m.1 1, monomial_mem_polySpan (mem_polySpan.1 hp m.2) 1⟩ :
          polySpan ℝ (monomialProd S)) := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, SetLike.val_smul, Algebra.smul_def, algebraMap_eq]
    rw [Finset.sum_attach (f := fun m => C (p.coeff m) * monomial m 1)]
    conv_lhs => rw [p.as_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [C_mul_monomial, mul_one]
  rw [SPseudoExpectation.eval_eq, hp_sub, map_sum]
  change ∑ m ∈ p.support, p.coeff m * _ = _
  rw [← Finset.sum_attach (s := p.support)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, smul_eq_mul, dite_eq_left (mem_polySpan.1 hp m.2), SPseudoExpectation.eval_eq]

/-- Product linear functional `E_prod(monomial m c) = c * ∏_i E_ext i (projM i m)`. -/
private noncomputable def prodFunctional {n : ℕ}
    (F : Fin n → MvPolynomial (Literal (Fin (2 * n))) ℝ →ₗ[ℝ] ℝ) :
    MvPolynomial (Literal (QVar n)) ℝ →ₗ[ℝ] ℝ where
  toFun p := ∑ m ∈ p.support, p.coeff m * ∏ i : Fin n, F i (monomial (projM i m) 1)
  map_add' p q := by
    classical
    have h1 : p.support ⊆ p.support ∪ q.support := Finset.subset_union_left
    have h2 : q.support ⊆ p.support ∪ q.support := Finset.subset_union_right
    have h3 : (p + q).support ⊆ p.support ∪ q.support := MvPolynomial.support_add
    rw [Finset.sum_subset h3 (fun m _ hm => by
          rw [MvPolynomial.notMem_support_iff.1 hm, zero_mul]),
        Finset.sum_subset h1 (fun m _ hm => by
          rw [MvPolynomial.notMem_support_iff.1 hm, zero_mul]),
        Finset.sum_subset h2 (fun m _ hm => by
          rw [MvPolynomial.notMem_support_iff.1 hm, zero_mul]),
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul]
  map_smul' c p := by
    classical
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    have hsub : (c • p).support ⊆ p.support := by
      intro m hm
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      intro h0; apply hm; rw [MvPolynomial.coeff_smul, smul_eq_mul, h0, mul_zero]
    rw [Finset.sum_subset hsub (fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.1 hm, zero_mul])]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

private theorem prodFunctional_monomial {n : ℕ}
    (F : Fin n → MvPolynomial (Literal (Fin (2 * n))) ℝ →ₗ[ℝ] ℝ)
    (m : Monomial (Literal (QVar n))) (c : ℝ) :
    prodFunctional F (monomial m c) = c * ∏ i : Fin n, F i (monomial (projM i m) 1) := by
  classical
  change ∑ s ∈ (monomial m c).support, (monomial m c).coeff s * _ = _
  by_cases hc : c = 0
  · simp [hc]
  · rw [MvPolynomial.support_monomial, ite_eq_right hc, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, ite_eq_left rfl]

/-- Factorization of `prodFunctional F` on `monomial m 1 * embedPoly i q_i`. -/
private theorem prodFunctional_mul_embedPoly {n : ℕ}
    (F : Fin n → MvPolynomial (Literal (Fin (2 * n))) ℝ →ₗ[ℝ] ℝ)
    (m : Monomial (Literal (QVar n))) (i : Fin n)
    (q : MvPolynomial (Literal (Fin (2 * n))) ℝ) :
    prodFunctional F (monomial m 1 * embedPoly i q) =
      F i (monomial (projM i m) 1 * q) *
        ∏ i' ∈ Finset.univ.erase i, F i' (monomial (projM i' m) 1) := by
  classical
  conv_lhs => rw [q.as_sum, map_sum, Finset.mul_sum, map_sum]
  conv_rhs => rw [q.as_sum, Finset.mul_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [embedPoly_monomial, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
    one_mul, prodFunctional_monomial]
  have hFi : F i (monomial (projM i m + m') (q.coeff m')) =
      q.coeff m' * F i (monomial (projM i m + m') 1) := by
    rw [show monomial (projM i m + m') (q.coeff m') = C (q.coeff m') * monomial (projM i m + m') 1
          by rw [C_mul_monomial, mul_one], ← smul_eq_C_mul, map_smul, smul_eq_mul]
  rw [hFi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hself : projM i (m + embedM i m') = projM i m + m' := by
    rw [projM_add, projM_embedM_self]
  have hother : ∏ i' ∈ Finset.univ.erase i, F i' (monomial (projM i' (m + embedM i m')) 1) =
      ∏ i' ∈ Finset.univ.erase i, F i' (monomial (projM i' m) 1) := by
    refine Finset.prod_congr rfl fun i' hi' => ?_
    rw [projM_add, projM_embedM_ne (Finset.mem_erase.1 hi').1, add_zero]
  rw [hself, hother]
  ring

end SOSLowerBoundInternal

/-! ### Pinpointed Lift Lower Bound, Theorem 3 (`main-theorem-sos`), and Corollary 2 -/

/-- **Pinpointed lift bound from the proof of Theorem 3** (`ArXiv_Version.tex:448-451`, `609`):
For `n ≥ 50000`, `c = 1 / 100`, and any SOS refutation `π` of `Q_n` whose squares and all lifts
(`lifts`, `boolLifts`, `compLifts`) lie in `polySpan ℝ S` for a monomial set `S` with
`|S| < 2 ^ (c * n)`, the lift of the final constraint `ks_n^2 = 0` has coefficient norm at least
`2 ^ (2 ^ n) / 2 ^ (c * n)`. -/
theorem sosRefutation_constraintsQ_lastLift_norm_ge {n : ℕ} (hn : 50000 ≤ n)
    {S : Finset (Monomial (Literal (QVar n)))}
    (hScard : (S.card : ℝ) < (2 : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ)))
    (π : SOSRefutation (constraintsQ ℝ n (by omega)))
    (hsq : ∀ r ∈ π.squares, r ∈ polySpan ℝ S)
    (hlifts : ∀ q ∈ constraintsQ ℝ n (by omega), π.lifts q ∈ polySpan ℝ S)
    (hbool : ∀ v : QVar n, π.boolLifts v ∈ polySpan ℝ S)
    (hcomp : ∀ v : QVar n, π.compLifts v ∈ polySpan ℝ S) :
    (2 : ℝ) ^ (2 ^ n) / (2 : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ)) ≤
      maxCoeffNorm (π.lifts ((ksPoly n ⟨n - 1, by omega⟩) ^ 2)) := by
  classical
  have hn0 : 0 < n := by omega
  let S0 : Finset (Monomial (Literal (QVar n))) := insert 0 S
  have h0S0 : (0 : Monomial (Literal (QVar n))) ∈ S0 := Finset.mem_insert_self 0 S
  -- Enlarged block projections `S' i`.
  let Sproj (i : Fin n) : Finset (Monomial (Literal (Fin (2 * n)))) := S0.image (projM i)
  let S' (i : Fin n) : Finset (Monomial (Literal (Fin (2 * n)))) :=
    Sproj i ∪
    ((Sproj i).biUnion fun m => Finset.univ.image fun j : Fin (2 * n) =>
      m + Finsupp.single (j, true) 1) ∪
    (Finset.univ.image fun j : Fin (2 * n) => Finsupp.single (j, false) 1)
  have h0S' (i : Fin n) : (0 : Monomial (Literal (Fin (2 * n)))) ∈ S' i :=
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.2 ⟨0, h0S0, projM_zero i⟩))
  have hSproj_sub (i : Fin n) : Sproj i ⊆ S' i :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have hadd_pos_mem (i : Fin n) {m : Monomial (Literal (Fin (2 * n)))} (hm : m ∈ Sproj i)
      (j : Fin (2 * n)) : m + Finsupp.single (j, true) 1 ∈ S' i :=
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨m, hm, Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩⟩))
  have hpos_mem (i : Fin n) (j : Fin (2 * n)) : Finsupp.single (j, true) 1 ∈ S' i := by
    have h0p : (0 : Monomial (Literal (Fin (2 * n)))) ∈ Sproj i :=
      Finset.mem_image.2 ⟨0, h0S0, projM_zero i⟩
    simpa using hadd_pos_mem i h0p j
  have hneg_mem (i : Fin n) (j : Fin (2 * n)) : Finsupp.single (j, false) 1 ∈ S' i :=
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩)
  -- Cardinality bound `|S' i| < knapsackSizeThreshold n`.
  have hS'_card (i : Fin n) : ((S' i).card : ℝ) < knapsackSizeThreshold n := by
    have hSp : (Sproj i).card ≤ S.card + 1 :=
      Finset.card_image_le.trans (Finset.card_insert_le 0 S)
    have hbi : ((Sproj i).biUnion fun m => Finset.univ.image fun j : Fin (2 * n) =>
        m + Finsupp.single (j, true) 1).card ≤ (Sproj i).card * (2 * n) := by
      calc _ ≤ ∑ m ∈ Sproj i, (Finset.univ.image fun j : Fin (2 * n) =>
              m + Finsupp.single (j, true) 1).card := Finset.card_biUnion_le
        _ ≤ ∑ _m ∈ Sproj i, (2 * n) := Finset.sum_le_sum fun _ _ =>
              Finset.card_image_le.trans (by simp)
        _ = (Sproj i).card * (2 * n) := by simp
    have hneg : (Finset.univ.image fun j : Fin (2 * n) =>
        Finsupp.single (j, false) 1).card ≤ 2 * n :=
      Finset.card_image_le.trans (by simp)
    have hnat : (S' i).card ≤ (2 * n + 1) * S.card + (4 * n + 1) := by
      have h1 : (S' i).card ≤ (Sproj i).card +
          ((Sproj i).biUnion fun m => Finset.univ.image fun j : Fin (2 * n) =>
            m + Finsupp.single (j, true) 1).card +
          (Finset.univ.image fun j : Fin (2 * n) => Finsupp.single (j, false) 1).card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      nlinarith
    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hcast : ((S' i).card : ℝ) ≤ (2 * (n : ℝ) + 1) * (S.card : ℝ) + (4 * (n : ℝ) + 1) := by
      exact_mod_cast hnat
    have hlt : ((S' i).card : ℝ) < (6 * (n : ℝ) + 2) * (2 : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ)) := by
      nlinarith
    exact hlt.trans (enlarged_card_lt_knapsackSizeThreshold hn)
  -- Block target values `ε i = 1 / 2 ^ (2 ^ i.1) ∈ (0, 1)`.
  let eps (i : Fin n) : ℝ := ((2 : ℝ) ^ (2 ^ i.1))⁻¹
  have heps_pos (i : Fin n) : 0 < eps i := by positivity
  have heps_lt1 (i : Fin n) : eps i < 1 := by
    rw [inv_lt_one_iff₀]
    right
    have h1 : 1 ≤ 2 ^ i.1 := Nat.one_le_pow _ 2 (by omega)
    have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (2 ^ i.1) := pow_le_pow_right₀ (by norm_num) h1
    linarith
  -- Construct an `S' i`-pseudoexpectation `Ei i` for `KNAPSACK(2n, n + eps i)`.
  have hexE : ∀ i : Fin n, Nonempty (SPseudoExpectation
      ({knapsackPoly (2 * n) ((n : ℝ) + eps i)} :
        Finset (MvPolynomial (Literal (Fin (2 * n))) ℝ)) (S' i)) := fun i =>
    exists_sPseudoExpectation_knapsack (by omega) (heps_pos i) (heps_lt1 i) (h0S' i) (hS'_card i)
  let Ei (i : Fin n) := (hexE i).some
  let F (i : Fin n) : MvPolynomial (Literal (Fin (2 * n))) ℝ →ₗ[ℝ] ℝ := extendPE (Ei i)
  let E : MvPolynomial (Literal (QVar n)) ℝ →ₗ[ℝ] ℝ := prodFunctional F
  -- Key properties of each block functional `F i`.
  have hF_one (i : Fin n) : F i 1 = 1 := by
    have h1 : (1 : MvPolynomial (Literal (Fin (2 * n))) ℝ) ∈ polySpan ℝ (monomialProd (S' i)) :=
      one_mem_polySpan (zero_mem_monomialProd (h0S' i))
    rw [extendPE_eq_eval (Ei i) h1, SPseudoExpectation.eval_eq, (Ei i).map_one]
  have hF_mon_Icc (i : Fin n) {m : Monomial (Literal (Fin (2 * n)))} (hm : m ∈ S' i) :
      0 ≤ F i (monomial m 1) ∧ F i (monomial m 1) ≤ 1 := by
    have hm2 : monomial m (1 : ℝ) ∈ polySpan ℝ (monomialProd (S' i)) :=
      monomial_mem_polySpan (subset_monomialProd_of_zero_mem (h0S' i) hm) 1
    rw [extendPE_eq_eval (Ei i) hm2]
    exact (Ei i).eval_monomial_mem_Icc (h0S' i) hm
  have hF_bool (i : Fin n) {m : Monomial (Literal (Fin (2 * n)))} (hm : m ∈ Sproj i)
      (j : Fin (2 * n)) : F i (monomial m 1 * posBoolAxiom j) = 0 := by
    have hmem : monomial m (1 : ℝ) * posBoolAxiom j ∈ polySpan ℝ (monomialProd (S' i)) := by
      rw [posBoolAxiom_eq, mul_sub, sq, ← mul_assoc, X,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one]
      exact Submodule.sub_mem _
        (monomial_mem_polySpan (add_mem_monomialProd (hadd_pos_mem i hm j) (hpos_mem i j)) 1)
        (monomial_mem_polySpan (subset_monomialProd_of_zero_mem (h0S' i) (hadd_pos_mem i hm j)) 1)
    rw [extendPE_eq_eval (Ei i) hmem]
    exact (Ei i).eval_eq_zero_of_mem_twinBoolIdeal hmem
      (Ideal.mul_mem_left _ _ (posBoolAxiom_mem_twinBoolIdeal j))
  have hF_comp (i : Fin n) {m : Monomial (Literal (Fin (2 * n)))} (hm : m ∈ Sproj i)
      (j : Fin (2 * n)) : F i (monomial m 1 * twinCompAxiom j) = 0 := by
    have hmem : monomial m (1 : ℝ) * twinCompAxiom j ∈ polySpan ℝ (monomialProd (S' i)) := by
      rw [twinCompAxiom_eq, mul_sub, mul_add, mul_one, X, X,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
      exact Submodule.sub_mem _
        (Submodule.add_mem _
          (monomial_mem_polySpan (subset_monomialProd_of_zero_mem (h0S' i) (hadd_pos_mem i hm j)) 1)
          (monomial_mem_polySpan (add_mem_monomialProd (hSproj_sub i hm) (hneg_mem i j)) 1))
        (monomial_mem_polySpan (subset_monomialProd_of_zero_mem (h0S' i) (hSproj_sub i hm)) 1)
    rw [extendPE_eq_eval (Ei i) hmem]
    exact (Ei i).eval_eq_zero_of_mem_twinBoolIdeal hmem
      (Ideal.mul_mem_left _ _ (twinCompAxiom_mem_twinBoolIdeal j))
  have hks_mem_S' (i : Fin n) {m : Monomial (Literal (Fin (2 * n)))} (hm : m ∈ Sproj i) :
      monomial m (1 : ℝ) * knapsackPoly (2 * n) (n : ℝ) ∈ polySpan ℝ (S' i) := by
    rw [knapsackPoly_eq, mul_sub, Finset.mul_sum]
    refine Submodule.sub_mem _ (Submodule.sum_mem _ fun j _ => ?_) ?_
    · rw [posVar_eq, X, MvPolynomial.monomial_mul_monomial, mul_one]
      exact monomial_mem_polySpan (hadd_pos_mem i hm j) 1
    · rw [mul_comm (monomial m (1 : ℝ)) (C (n : ℝ)), C_mul_monomial, mul_one]
      exact monomial_mem_polySpan (hSproj_sub i hm) (n : ℝ)
  have hF_ks (i : Fin n) {p : MvPolynomial (Literal (Fin (2 * n))) ℝ} (hp : p ∈ polySpan ℝ (S' i)) :
      F i (p * knapsackPoly (2 * n) (n : ℝ)) = eps i * F i p := by
    have hks_sub : knapsackPoly (2 * n) ((n : ℝ) + eps i) =
        knapsackPoly (2 * n) (n : ℝ) - C (eps i) := by
      rw [knapsackPoly_eq, knapsackPoly_eq, map_add]; ring
    have hq_mem : knapsackPoly (2 * n) ((n : ℝ) + eps i) ∈
        polySpan ℝ (S' i) := by
      rw [knapsackPoly_eq]
      refine Submodule.sub_mem _ (Submodule.sum_mem _ fun j _ => ?_) ?_
      · rw [posVar_eq, X]; exact monomial_mem_polySpan (hpos_mem i j) 1
      · rw [← MvPolynomial.monomial_zero']; exact monomial_mem_polySpan (h0S' i) _
    have hprod_mem : p * knapsackPoly (2 * n) ((n : ℝ) + eps i) ∈
        polySpan ℝ (monomialProd (S' i)) := mul_mem_polySpan_monomialProd hp hq_mem
    have hzero : F i (p * knapsackPoly (2 * n) ((n : ℝ) + eps i)) = 0 := by
      rw [extendPE_eq_eval (Ei i) hprod_mem]
      exact (Ei i).eval_mul_axiom_eq_zero (Finset.mem_singleton_self _) hp hprod_mem
    rw [hks_sub, mul_sub, map_sub] at hzero
    have hC : F i (p * C (eps i)) = eps i * F i p := by
      rw [mul_comm p (C (eps i)), ← smul_eq_C_mul, map_smul, smul_eq_mul]
    linarith
  have hF_ks_sq (i : Fin n) {m : Monomial (Literal (Fin (2 * n)))} (hm : m ∈ Sproj i) :
      F i (monomial m 1 * (knapsackPoly (2 * n) (n : ℝ)) ^ 2) =
        (eps i) ^ 2 * F i (monomial m 1) := by
    rw [sq, ← mul_assoc, hF_ks i (hks_mem_S' i hm),
      hF_ks i (monomial_mem_polySpan (hSproj_sub i hm) 1)]
    ring
  -- Properties (i)–(vii) of `E`.
  have hE_one : E 1 = 1 := by
    rw [← MvPolynomial.C_1, ← MvPolynomial.monomial_zero', prodFunctional_monomial, one_mul]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [projM_zero, MvPolynomial.monomial_zero', map_one, hF_one i]
  have hE_bool : ∀ (v : QVar n) (u : MvPolynomial (Literal (QVar n)) ℝ),
      u ∈ polySpan ℝ S → E (u * posBoolAxiom v) = 0 := by
    intro ⟨i, j⟩ u hu
    rw [u.as_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmS : m ∈ S := mem_polySpan.1 hu hm
    have hmSp : projM i m ∈ Sproj i := Finset.mem_image.2 ⟨m, Finset.mem_insert_of_mem hmS, rfl⟩
    rw [show monomial m (u.coeff m) = C (u.coeff m) * monomial m 1 by rw [C_mul_monomial, mul_one],
      mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul,
      ← embedPoly_posBoolAxiom i j, prodFunctional_mul_embedPoly, hF_bool i hmSp j, zero_mul,
      mul_zero]
  have hE_comp : ∀ (v : QVar n) (u : MvPolynomial (Literal (QVar n)) ℝ),
      u ∈ polySpan ℝ S → E (u * twinCompAxiom v) = 0 := by
    intro ⟨i, j⟩ u hu
    rw [u.as_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmS : m ∈ S := mem_polySpan.1 hu hm
    have hmSp : projM i m ∈ Sproj i := Finset.mem_image.2 ⟨m, Finset.mem_insert_of_mem hmS, rfl⟩
    rw [show monomial m (u.coeff m) = C (u.coeff m) * monomial m 1 by rw [C_mul_monomial, mul_one],
      mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul,
      ← embedPoly_twinCompAxiom i j, prodFunctional_mul_embedPoly, hF_comp i hmSp j, zero_mul,
      mul_zero]
  have hE_ks_mon (i : Fin n) {m : Monomial (Literal (QVar n))} (hm : m ∈ S) :
      E (monomial m 1 * ksPoly n i) = eps i * E (monomial m 1) := by
    have hmSp : projM i m ∈ Sproj i := Finset.mem_image.2 ⟨m, Finset.mem_insert_of_mem hm, rfl⟩
    rw [← embedPoly_ks i, prodFunctional_mul_embedPoly,
      hF_ks i (monomial_mem_polySpan (hSproj_sub i hmSp) 1), prodFunctional_monomial, one_mul,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    ring
  have hE_ks_sq_mon (i : Fin n) {m : Monomial (Literal (QVar n))} (hm : m ∈ S) :
      E (monomial m 1 * (ksPoly n i) ^ 2) = (eps i) ^ 2 * E (monomial m 1) := by
    have hmSp : projM i m ∈ Sproj i := Finset.mem_image.2 ⟨m, Finset.mem_insert_of_mem hm, rfl⟩
    have hsq_emb : (ksPoly n i : MvPolynomial (Literal (QVar n)) ℝ) ^ 2 =
        embedPoly i ((knapsackPoly (2 * n) (n : ℝ)) ^ 2) := by
      rw [map_pow, embedPoly_ks]
    rw [hsq_emb, prodFunctional_mul_embedPoly, hF_ks_sq i hmSp, prodFunctional_monomial, one_mul,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    ring
  have hE_q1 : ∀ t ∈ polySpan ℝ S, E (t * (ksPoly n ⟨0, hn0⟩ - C ((2 : ℝ)⁻¹))) = 0 := by
    intro t ht
    rw [t.as_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmS : m ∈ S := mem_polySpan.1 ht hm
    rw [show monomial m (t.coeff m) = C (t.coeff m) * monomial m 1 by rw [C_mul_monomial, mul_one],
      mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul, mul_sub,
      map_sub, hE_ks_mon ⟨0, hn0⟩ hmS, mul_comm (monomial m 1), ← smul_eq_C_mul, map_smul,
      smul_eq_mul]
    have he0 : eps ⟨0, hn0⟩ = (2 : ℝ)⁻¹ := by simp [eps]
    rw [he0, sub_self, mul_zero]
  have hE_step : ∀ (i : Fin (n - 1)) (t : MvPolynomial (Literal (QVar n)) ℝ),
      t ∈ polySpan ℝ S →
      E (t * ((ksPoly n ⟨i.1, by omega⟩) ^ 2 - ksPoly n ⟨i.1 + 1, by omega⟩)) = 0 := by
    intro i t ht
    rw [t.as_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmS : m ∈ S := mem_polySpan.1 ht hm
    rw [show monomial m (t.coeff m) = C (t.coeff m) * monomial m 1 by rw [C_mul_monomial, mul_one],
      mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul, mul_sub,
      map_sub, hE_ks_sq_mon ⟨i.1, by omega⟩ hmS, hE_ks_mon ⟨i.1 + 1, by omega⟩ hmS]
    have hesq : (eps ⟨i.1, by omega⟩) ^ 2 = eps ⟨i.1 + 1, by omega⟩ := by
      dsimp only [eps]
      rw [← inv_pow, ← pow_mul, ← pow_succ, inv_pow]
    rw [hesq, sub_self, mul_zero]
  -- Property (vi): `|E (p * ks_last^2)| ≤ |S| * ‖p‖ / 2 ^ (2 ^ n)`.
  let qlast : MvPolynomial (Literal (QVar n)) ℝ := (ksPoly n ⟨n - 1, by omega⟩) ^ 2
  have hE_last : ∀ p ∈ polySpan ℝ S,
      |E (p * qlast)| ≤ (S.card : ℝ) * maxCoeffNorm p / (2 : ℝ) ^ (2 ^ n) := by
    intro p hp
    have hE_eq : E (p * qlast) = (eps ⟨n - 1, by omega⟩) ^ 2 * E p := by
      conv_lhs => rw [p.as_sum, Finset.sum_mul, map_sum]
      conv_rhs => rw [p.as_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmS : m ∈ S := mem_polySpan.1 hp hm
      rw [show monomial m (p.coeff m) = C (p.coeff m) * monomial m 1 by
            rw [C_mul_monomial, mul_one],
        mul_assoc, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        hE_ks_sq_mon ⟨n - 1, by omega⟩ hmS]
      ring
    have hesq : (eps ⟨n - 1, by omega⟩) ^ 2 = ((2 : ℝ) ^ (2 ^ n))⁻¹ := by
      simp only [eps, ← inv_pow, ← pow_mul]
      have hpow : 2 ^ (n - 1) * 2 = 2 ^ n := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      rw [hpow]
    rw [hE_eq, hesq, abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n)),
      inv_mul_eq_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hEp_le : |E p| ≤ (S.card : ℝ) * maxCoeffNorm p := by
      conv_lhs => rw [p.as_sum, map_sum]
      calc |∑ m ∈ p.support, E (monomial m (p.coeff m))|
          ≤ ∑ m ∈ p.support, |E (monomial m (p.coeff m))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ p.support, maxCoeffNorm p := Finset.sum_le_sum fun m hm => by
            have hmS : m ∈ S := mem_polySpan.1 hp hm
            rw [prodFunctional_monomial, abs_mul]
            have hprod_le1 : |∏ i : Fin n, F i (monomial (projM i m) 1)| ≤ 1 := by
              have hnn : 0 ≤ ∏ i : Fin n, F i (monomial (projM i m) 1) :=
                Finset.prod_nonneg fun i _ =>
                  (hF_mon_Icc i (hSproj_sub i (Finset.mem_image.2
                    ⟨m, Finset.mem_insert_of_mem hmS, rfl⟩))).1
              rw [abs_of_nonneg hnn]
              have hgen : ∀ (s : Finset (Fin n)),
                  ∏ i ∈ s, F i (monomial (projM i m) 1) ≤ 1 := by
                intro s
                induction s using Finset.induction_on with
                | empty => simp
                | insert a t ha ih =>
                  rw [Finset.prod_insert ha]
                  have ha_icc := hF_mon_Icc a (hSproj_sub a (Finset.mem_image.2
                    ⟨m, Finset.mem_insert_of_mem hmS, rfl⟩))
                  have ht_nn : 0 ≤ ∏ i ∈ t, F i (monomial (projM i m) 1) :=
                    Finset.prod_nonneg fun i _ =>
                      (hF_mon_Icc i (hSproj_sub i (Finset.mem_image.2
                        ⟨m, Finset.mem_insert_of_mem hmS, rfl⟩))).1
                  nlinarith
              exact hgen Finset.univ
            calc |p.coeff m| * |∏ i : Fin n, F i (monomial (projM i m) 1)|
                ≤ |p.coeff m| * 1 := mul_le_mul_of_nonneg_left hprod_le1 (abs_nonneg _)
              _ = |p.coeff m| := mul_one _
              _ ≤ maxCoeffNorm p := abs_coeff_le_maxCoeffNorm p m
        _ = (p.support.card : ℝ) * maxCoeffNorm p := by simp
        _ ≤ (S.card : ℝ) * maxCoeffNorm p :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card (mem_polySpan.1 hp)))
              (maxCoeffNorm_nonneg p)
    exact hEp_le
  -- Property (vii): `0 ≤ E (r ^ 2)` for every `r ∈ polySpan ℝ S`, via PSD Gram factorization.
  have hgram : ∀ i : Fin n, ∃ U : S' i → S' i → ℝ, ∀ a b : S' i,
      F i (monomial (a.1 + b.1) 1) = ∑ u : S' i, U u a * U u b := by
    intro i
    obtain ⟨U, hU⟩ := posSemidef_exists_gram_sum (Ei i).gram_posSemidef
    refine ⟨U, fun a b => ?_⟩
    have hm2 : monomial (a.1 + b.1) (1 : ℝ) ∈ polySpan ℝ (monomialProd (S' i)) :=
      monomial_mem_polySpan (add_mem_monomialProd a.2 b.2) 1
    rw [extendPE_eq_eval (Ei i) hm2]
    exact hU a b
  choose U hU using hgram
  have hE_sq_nonneg : ∀ r ∈ polySpan ℝ S, 0 ≤ E (r ^ 2) := by
    intro r hr
    have hr_sq : r ^ 2 = ∑ m₁ ∈ r.support.attach, ∑ m₂ ∈ r.support.attach,
        monomial (m₁.1 + m₂.1) (r.coeff m₁.1 * r.coeff m₂.1) := by
      rw [sq]
      conv_lhs => arg 1; rw [r.as_sum]
      rw [Finset.sum_mul, ← Finset.sum_attach (s := r.support)]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      conv_lhs => arg 2; rw [r.as_sum]
      rw [Finset.mul_sum, ← Finset.sum_attach (s := r.support)]
      refine Finset.sum_congr rfl fun m₂ _ => ?_
      rw [MvPolynomial.monomial_mul_monomial]
    let emb (m : {x // x ∈ r.support}) (i : Fin n) : S' i :=
      ⟨projM i m.1, hSproj_sub i (Finset.mem_image.2
        ⟨m.1, Finset.mem_insert_of_mem (mem_polySpan.1 hr m.2), rfl⟩)⟩
    have hE_expand : E (r ^ 2) =
        ∑ u : (i : Fin n) → S' i,
          (∑ m ∈ r.support.attach, r.coeff m.1 * ∏ i : Fin n, U i (u i) (emb m i)) ^ 2 := by
      rw [hr_sq, map_sum]
      have h1 : ∑ m₁ ∈ r.support.attach,
            E (∑ m₂ ∈ r.support.attach, monomial (m₁.1 + m₂.1) (r.coeff m₁.1 * r.coeff m₂.1)) =
          ∑ m₁ ∈ r.support.attach, ∑ m₂ ∈ r.support.attach,
            ∑ u : (i : Fin n) → S' i,
              (r.coeff m₁.1 * ∏ i : Fin n, U i (u i) (emb m₁ i)) *
              (r.coeff m₂.1 * ∏ i : Fin n, U i (u i) (emb m₂ i)) := by
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        rw [prodFunctional_monomial]
        have hprod : ∏ i : Fin n, F i (monomial (projM i (m₁.1 + m₂.1)) 1) =
            ∑ u : (i : Fin n) → S' i,
              ∏ i : Fin n, (U i (u i) (emb m₁ i) * U i (u i) (emb m₂ i)) := by
          have hpt : ∀ i : Fin n, F i (monomial (projM i (m₁.1 + m₂.1)) 1) =
              ∑ u : S' i, U i u (emb m₁ i) * U i u (emb m₂ i) := fun i => by
            rw [projM_add]; exact hU i (emb m₁ i) (emb m₂ i)
          rw [Finset.prod_congr rfl fun i _ => hpt i, Fintype.prod_sum]
        rw [hprod, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.prod_mul_distrib]
        ring
      rw [h1]
      trans ∑ u : (i : Fin n) → S' i, ∑ m₁ ∈ r.support.attach, ∑ m₂ ∈ r.support.attach,
          (r.coeff m₁.1 * ∏ i : Fin n, U i (u i) (emb m₁ i)) *
          (r.coeff m₂.1 * ∏ i : Fin n, U i (u i) (emb m₂ i))
      · trans ∑ m₁ ∈ r.support.attach, ∑ u : (i : Fin n) → S' i, ∑ m₂ ∈ r.support.attach,
            (r.coeff m₁.1 * ∏ i : Fin n, U i (u i) (emb m₁ i)) *
            (r.coeff m₂.1 * ∏ i : Fin n, U i (u i) (emb m₂ i))
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    rw [hE_expand]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Apply `E` to `π.eq`!
  have hpi := congrArg E π.eq
  simp only [map_neg, map_add, map_sum, hE_one] at hpi
  have hsq_sum_nn : 0 ≤ E (π.squares.map (· ^ 2)).sum := by
    have hlist : ∀ l : List (MvPolynomial (Literal (QVar n)) ℝ),
        (∀ r ∈ l, r ∈ polySpan ℝ S) → 0 ≤ E (l.map (· ^ 2)).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons r rs ih =>
        intro h
        rw [List.map_cons, List.sum_cons, map_add]
        exact add_nonneg (hE_sq_nonneg r (h r (List.mem_cons_self ..)))
          (ih fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))
    exact hlist π.squares hsq
  have hI_zero : ∑ v : QVar n, (E (π.boolLifts v * posBoolAxiom v) +
      E (π.compLifts v * twinCompAxiom v)) = 0 :=
    Finset.sum_eq_zero fun v _ => by
      rw [hE_bool v _ (hbool v), hE_comp v _ (hcomp v), add_zero]
  have hQ_eq : ∑ q ∈ constraintsQ ℝ n hn0, E (π.lifts q * q) = E (π.lifts qlast * qlast) := by
    rw [Finset.sum_eq_single qlast]
    · intro q hq hne
      rw [mem_constraintsQ_iff] at hq
      rcases hq with rfl | rfl | ⟨i, rfl⟩
      · exact hE_q1 _ (hlifts _ (ks1_sub_half_mem_constraintsQ hn0))
      · exact (hne rfl).elim
      · exact hE_step i _ (hlifts _ (ksStep_mem_constraintsQ hn0 i))
    · intro h'; exact (h' (ksLast_sq_mem_constraintsQ hn0)).elim
  rw [hI_zero, hQ_eq, add_zero] at hpi
  have h1_le : 1 ≤ |E (π.lifts qlast * qlast)| := by
    have hle : E (π.lifts qlast * qlast) ≤ -1 := by linarith
    have habs : |E (π.lifts qlast * qlast)| = - E (π.lifts qlast * qlast) :=
      abs_of_neg (by linarith)
    linarith
  have hbound := h1_le.trans (hE_last _ (hlifts qlast (ksLast_sq_mem_constraintsQ hn0)))
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
  have h2cn_pos : (0 : ℝ) < (2 : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ)) := by positivity
  have hmul : (2 : ℝ) ^ (2 ^ n) ≤ (S.card : ℝ) * maxCoeffNorm (π.lifts qlast) := by
    rwa [le_div_iff₀ h2pow_pos, one_mul] at hbound
  have hmul2 : (2 : ℝ) ^ (2 ^ n) ≤ (2 : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ)) *
      maxCoeffNorm (π.lifts qlast) :=
    hmul.trans (mul_le_mul_of_nonneg_right hScard.le (maxCoeffNorm_nonneg _))
  rw [div_le_iff₀ h2cn_pos]
  linarith

/-- **Theorem 3** (`ArXiv_Version.tex:420-422`, ``): There is a constant
`c > 0` such that for all sufficiently large `n`, any SOS refutation of `Q_n` has at least
`2 ^ (c * n)` distinct explicit monomials or contains a coefficient of magnitude at least
`2 ^ (2 ^ n) / 2 ^ (c * n)`. -/
theorem exists_const_sos_monomial_or_coeff_lower_bound :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ (n : ℕ) (hn : 0 < n), N₀ ≤ n →
      ∀ π : SOSRefutation (constraintsQ ℝ n hn),
        (2 : ℝ) ^ (c * (n : ℝ)) ≤ (π.explicitMonomials.card : ℝ) ∨
        (2 : ℝ) ^ (2 ^ n) / (2 : ℝ) ^ (c * (n : ℝ)) ≤ π.maxCoeff := by
  refine ⟨1 / 100, 50000, by norm_num, fun n hn hN π => ?_⟩
  by_cases hcard : (2 : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ)) ≤ (π.explicitMonomials.card : ℝ)
  · exact Or.inl hcard
  · right
    push Not at hcard
    have hlift := sosRefutation_constraintsQ_lastLift_norm_ge hN hcard π
      (fun r hr => mem_polySpan.2 fun m hm =>
        SOSProof.support_mem_explicitMonomials_of_mem_squares hr hm)
      (fun q hq => mem_polySpan.2 fun m hm =>
        SOSProof.support_lifts_subset_explicitMonomials hq hm)
      (fun v => mem_polySpan.2 fun m hm =>
        SOSProof.support_boolLifts_subset_explicitMonomials π v hm)
      (fun v => mem_polySpan.2 fun m hm =>
        SOSProof.support_compLifts_subset_explicitMonomials π v hm)
    exact hlift.trans (SOSProof.maxCoeffNorm_lifts_le_maxCoeff π (ksLast_sq_mem_constraintsQ hn))

/-- **Corollary 2** (`ArXiv_Version.tex:511-513`, ``): Any rational SOS
refutation of `Q_n` has bit-complexity `2 ^ (Ω(n))`. -/
theorem exists_const_sos_bitComplexity_lower_bound :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ (n : ℕ) (hn : 0 < n), N₀ ≤ n →
      ∀ π : SOSRefutation (constraintsQ ℚ n hn),
        (2 : ℝ) ^ (c * (n : ℝ)) ≤ (π.bitComplexity : ℝ) := by
  refine ⟨1 / 100, 50000, by norm_num, fun n hn hN π => ?_⟩
  let πR0 : SOSProof (SOSProof.imageToRealPoly (constraintsQ ℚ n hn)) (toRealPoly (-1)) :=
    π.toReal
  have hQ : SOSProof.imageToRealPoly (constraintsQ ℚ n hn) = constraintsQ ℝ n hn :=
    image_toRealPoly_constraintsQ hn
  have hneg1 : toRealPoly (-1 : MvPolynomial (Literal (QVar n)) ℚ) = -1 := by
    simp [toRealPoly_eq]
  let πR : SOSRefutation (constraintsQ ℝ n hn) :=
    { squares := πR0.squares
      lifts := πR0.lifts
      boolLifts := πR0.boolLifts
      compLifts := πR0.compLifts
      eq := by
        have heq := πR0.eq
        have hsum : ∑ q ∈ SOSProof.imageToRealPoly (constraintsQ ℚ n hn), πR0.lifts q * q =
            ∑ q ∈ constraintsQ ℝ n hn, πR0.lifts q * q := Finset.sum_congr hQ fun _ _ => rfl
        rw [hsum] at heq
        exact hneg1.symm.trans heq }
  have hexp_eq : πR.explicitMonomials = π.explicitMonomials := by
    have htr : ∀ {Q₁ Q₂ : Finset (MvPolynomial (Literal (QVar n)) ℝ)}
        {p₁ p₂ : MvPolynomial (Literal (QVar n)) ℝ}
        (hQ' : Q₁ = Q₂) (hp' : p₁ = p₂) (π₁ : SOSProof Q₁ p₁) (π₂ : SOSProof Q₂ p₂),
        π₁.squares = π₂.squares → π₁.lifts = π₂.lifts →
        π₁.boolLifts = π₂.boolLifts → π₁.compLifts = π₂.compLifts →
        π₁.explicitMonomials = π₂.explicitMonomials := by
      rintro Q₁ _ p₁ _ rfl rfl ⟨s₁, l₁, b₁, c₁, _⟩ ⟨s₂, l₂, b₂, c₂, _⟩ rfl rfl rfl rfl
      rfl
    exact (htr hQ.symm hneg1.symm πR πR0 rfl rfl rfl rfl).trans
      (SOSProof.toReal_explicitMonomials π)
  have hcard_le_bc : (π.explicitMonomials.card : ℝ) ≤ (π.bitComplexity : ℝ) := by
    exact_mod_cast SOSProof.card_explicitMonomials_le_bitComplexity π
  by_cases hcard : (2 : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ)) ≤ (πR.explicitMonomials.card : ℝ)
  · rw [hexp_eq] at hcard
    exact hcard.trans hcard_le_bc
  · push Not at hcard
    have hlift := sosRefutation_constraintsQ_lastLift_norm_ge hN hcard πR
      (fun r hr => mem_polySpan.2 fun m hm =>
        SOSProof.support_mem_explicitMonomials_of_mem_squares hr hm)
      (fun q hq => mem_polySpan.2 fun m hm =>
        SOSProof.support_lifts_subset_explicitMonomials hq hm)
      (fun v => mem_polySpan.2 fun m hm =>
        SOSProof.support_boolLifts_subset_explicitMonomials πR v hm)
      (fun v => mem_polySpan.2 fun m hm =>
        SOSProof.support_compLifts_subset_explicitMonomials πR v hm)
    let qlastQ : MvPolynomial (Literal (QVar n)) ℚ := (ksPoly n ⟨n - 1, by omega⟩) ^ 2
    have hqlast_map : toRealPoly qlastQ = (ksPoly n ⟨n - 1, by omega⟩) ^ 2 := by
      change MvPolynomial.map (Rat.castHom ℝ) ((ksPoly (R := ℚ) n ⟨n - 1, by omega⟩) ^ 2) = _
      rw [map_pow]
      change toRealPoly (ksPoly (R := ℚ) n ⟨n - 1, by omega⟩) ^ 2 = _
      rw [toRealPoly_ksPoly]
    have hlift_eq : πR.lifts ((ksPoly n ⟨n - 1, by omega⟩) ^ 2) = toRealPoly (π.lifts qlastQ) := by
      change π.toReal.lifts ((ksPoly n ⟨n - 1, by omega⟩) ^ 2) = _
      rw [← hqlast_map]
      exact SOSProof.toReal_lifts_apply π (ksLast_sq_mem_constraintsQ hn)
    rw [hlift_eq] at hlift
    have hlt_bc : maxCoeffNorm (toRealPoly (π.lifts qlastQ)) < (2 : ℝ) ^ π.bitComplexity :=
      SOSProof.maxCoeffNorm_lifts_lt_two_pow_bitComplexity π (ksLast_sq_mem_constraintsQ hn)
    have hcomb : (2 : ℝ) ^ (2 ^ n) / (2 : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ)) <
        (2 : ℝ) ^ (π.bitComplexity : ℝ) := by
      rw [Real.rpow_natCast]
      exact hlift.trans_lt hlt_bc
    have hexp_lt : (2 ^ n : ℝ) - (1 / 100 : ℝ) * (n : ℝ) < (π.bitComplexity : ℝ) := by
      have hdiv : (2 : ℝ) ^ (2 ^ n) / (2 : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ)) =
          (2 : ℝ) ^ ((2 ^ n : ℝ) - (1 / 100 : ℝ) * (n : ℝ)) := by
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        congr 1
        rw [show (2 : ℝ) ^ (2 ^ n) = (2 : ℝ) ^ ((2 ^ n : ℕ) : ℝ) from
          (Real.rpow_natCast (2 : ℝ) (2 ^ n)).symm]
        push_cast; rfl
      rw [hdiv] at hcomb
      exact (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 hcomb
    -- Show `2 ^ (n / 100) ≤ 2 ^ n - n / 100` for `n ≥ 50000`.
    have h2n_ge : (2 : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ)) + (1 / 100 : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ n := by
      have hn_half : (1 / 100 : ℝ) * (n : ℝ) + 1 ≤ (n : ℝ) := by
        have : (50000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN
        linarith
      have h1 : (2 : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ)) ≤ (2 : ℝ) ^ (n - 1) := by
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have : (n - 1 : ℕ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        linarith
      have h2 : (1 / 100 : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
        have hnat : n ≤ 2 ^ (n - 1) := by
          have : n - 1 < 2 ^ (n - 1) := Nat.lt_two_pow_self
          omega
        have hR : (n : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by exact_mod_cast hnat
        linarith
      have hpow_split : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) + (2 : ℝ) ^ (n - 1) := by
        have : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
        linarith
      linarith
    linarith

end Papers.arxiv_2105_07525

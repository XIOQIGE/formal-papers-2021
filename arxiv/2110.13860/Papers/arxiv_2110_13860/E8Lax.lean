module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shoko Sasaki, Shun Takagi, Kouichi Takemura, "q-Heun equation and initial-value space of
q-Painlevé equation", arXiv:2110.13860 (v1), https://arxiv.org/abs/2110.13860. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Yamada's $q$-$P(E_8^{(1)})$ Lax Pair and Partial-Fraction Decomposition

Algebraic formalization of the $q$-$P(E_8^{(1)})$ Lax pair $(L_1, L_2)$ over an arbitrary field,
constructing the Chebyshev-type basis polynomials $S_m$, proving the quartic polynomial
identities for $P_n$ and $P_d$, defining the degenerated $q$-difference coefficients $B^-$,
$B^+$, $B^0$, $C_0$, and $H(z)$, and establishing the exact partial-fraction decomposition of
$H(z)$ up to a $z$-independent constant $C$, under standard Lean axioms.

## Main declarations

- **Polynomials $U$, $U_7$, Chebyshev-type basis $S_m$, and quartics $P_n$, $P_d$**:
  `Papers.arxiv_2110_13860.E8.polyU`, `Papers.arxiv_2110_13860.E8.polyU7`,
  `Papers.arxiv_2110_13860.E8.polyU_eq_mul_polyU7`, `Papers.arxiv_2110_13860.E8.polyUPoly`,
  `Papers.arxiv_2110_13860.E8.polyU7Poly`, `Papers.arxiv_2110_13860.E8.chebS`,
  `Papers.arxiv_2110_13860.E8.chebSZ`, `Papers.arxiv_2110_13860.E8.polyPn`,
  `Papers.arxiv_2110_13860.E8.polyPd`, `Papers.arxiv_2110_13860.E8.natDegree_polyPn_le`,
  `Papers.arxiv_2110_13860.E8.natDegree_polyPd_le`, `Papers.arxiv_2110_13860.E8.polyPn_spec`,
  `Papers.arxiv_2110_13860.E8.polyPd_spec`.
- **Lax pair $(L_1, L_2)$ and auxiliary rational functions**:
  `Papers.arxiv_2110_13860.E8.psiN`, `Papers.arxiv_2110_13860.E8.psiD`,
  `Papers.arxiv_2110_13860.E8.polyV`, `Papers.arxiv_2110_13860.E8.fMap`,
  `Papers.arxiv_2110_13860.E8.gMap`, `Papers.arxiv_2110_13860.E8.fBarMap`,
  `Papers.arxiv_2110_13860.E8.gBarMap`, `Papers.arxiv_2110_13860.E8.varphi`,
  `Papers.arxiv_2110_13860.E8.l1CoeffMinus`, `Papers.arxiv_2110_13860.E8.l1CoeffPlus`,
  `Papers.arxiv_2110_13860.E8.l1CoeffZero`, `Papers.arxiv_2110_13860.E8.l1Eval`,
  `Papers.arxiv_2110_13860.E8.l2Eval`.
- **Degenerated coefficients and partial-fraction decomposition of $H(z)$**:
  `Papers.arxiv_2110_13860.E8.coeffBMinus`, `Papers.arxiv_2110_13860.E8.coeffBPlus`,
  `Papers.arxiv_2110_13860.E8.coeffBZero`, `Papers.arxiv_2110_13860.E8.coeffBZeroPaper`,
  `Papers.arxiv_2110_13860.E8.coeffC0`, `Papers.arxiv_2110_13860.E8.coeffH`,
  `Papers.arxiv_2110_13860.E8.coeffHRhs`, `Papers.arxiv_2110_13860.E8.constC`,
  `Papers.arxiv_2110_13860.E8.coeffH_eq_rhs_add_constC`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.13860v1`):
- `\label{eq:PnPd}` (`main.tex` lines 658–666): `polyU`, `polyU7`, `polyPn`, `polyPd`,
  `natDegree_polyPn_le`, `natDegree_polyPd_le`, `polyPn_spec`, `polyPd_spec`.
- Auxiliary functions, Lax pair $(L_1, L_2)$, and `\label{eq:L1E8}` (`main.tex` lines 668–691):
  `psiN`, `psiD`, `polyV`, `fMap`, `gMap`, `fBarMap`, `gBarMap`, `varphi`, `l1CoeffMinus`,
  `l1CoeffPlus`, `l1CoeffZero`, `l1Eval`, `l2Eval`.
- Theorem 3.1 coefficients and `\label{eq:Hz03}` (`main.tex` lines 727–735, 814–825):
  `coeffBMinus`, `coeffBPlus`, `coeffBZero`, `coeffBZeroPaper`, `coeffC0`, `coeffH`, `coeffHRhs`,
  `constC`, `coeffH_eq_rhs_add_constC`.

## Formalization Notes

In `main.tex` (`arXiv:2110.13860v1`) line 731, the second
fractional term of $B^0(z)$ is printed with denominator
$2 h_1^{1/2} (z + h_1^{1/2})(z + q h_1^{1/2})$ instead of
$2 h_1^{7/2} (z + h_1^{1/2})(z + q h_1^{1/2})$ (which follows from multiplying the second term
of `\label{eq:Hz03}` on line 821 by $-q / h_1$, and matches `\label{eq:B0eq}` on line 838). We
retain the unedited expression as `coeffBZeroPaper` and define the corrected coefficient as
`coeffBZero`; the rational counterexample is proved in `Papers.arxiv_2110_13860.E8`.
-/

public section

namespace Papers.arxiv_2110_13860.E8

/-! ### Polynomials $U$, $U_7$, Chebyshev basis, and quartic polynomials $P_n, P_d$ -/

section Field

variable {K : Type*} [Field K]

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial K) (x : K) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  simpa only [Polynomial.coe_evalRingHom] using map_sum (Polynomial.evalRingHom x) f s

/-- The degree-8 parameter polynomial $U(z) = \prod_{i=0}^{7} (z - u_i)$. -/
def polyU (u : Fin 8 → K) (z : K) : K :=
  ∏ i : Fin 8, (z - u i)

/-- Explicit formula for `polyU`. -/
theorem polyU_def (u : Fin 8 → K) (z : K) :
    polyU u z = ∏ i : Fin 8, (z - u i) := (rfl)

/-- The degree-7 parameter polynomial $U_7(z) = \prod_{i=1}^{7} (z - u_i)$. -/
def polyU7 (u : Fin 8 → K) (z : K) : K :=
  ∏ i : Fin 7, (z - u i.succ)

/-- Explicit formula for `polyU7`. -/
theorem polyU7_def (u : Fin 8 → K) (z : K) :
    polyU7 u z = ∏ i : Fin 7, (z - u i.succ) := (rfl)

/-- Factorization $U(z) = (z - u_0) U_7(z)$. -/
theorem polyU_eq_mul_polyU7 (u : Fin 8 → K) (z : K) :
    polyU u z = (z - u 0) * polyU7 u z := by
  simpa [polyU_def, polyU7_def] using Fin.prod_univ_succ (fun i : Fin 8 ↦ z - u i)

/-- Polynomial ring lift $\prod_{i=0}^{7} (X - C(u_i))$ of $U$. -/
noncomputable def polyUPoly (u : Fin 8 → K) : Polynomial K :=
  ∏ i : Fin 8, (Polynomial.X - Polynomial.C (u i))

/-- Explicit formula for `polyUPoly`. -/
theorem polyUPoly_def (u : Fin 8 → K) :
    polyUPoly u = ∏ i : Fin 8, (Polynomial.X - Polynomial.C (u i)) := (rfl)

/-- Evaluating `polyUPoly u` at `z` recovers `polyU u z`. -/
@[simp, grind =]
theorem eval_polyUPoly (u : Fin 8 → K) (z : K) :
    (polyUPoly u).eval z = polyU u z := by
  simp [polyUPoly_def, polyU_def, Polynomial.eval_prod]

/-- Degree bound $\deg(\mathrm{polyUPoly}\, u) \le 8$. -/
theorem natDegree_polyUPoly_le (u : Fin 8 → K) :
    (polyUPoly u).natDegree ≤ 8 := by
  rw [polyUPoly_def, Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
  simp

/-- Polynomial ring lift $\prod_{i=1}^{7} (X - C(u_i))$ of $U_7$. -/
noncomputable def polyU7Poly (u : Fin 8 → K) : Polynomial K :=
  ∏ i : Fin 7, (Polynomial.X - Polynomial.C (u i.succ))

/-- Explicit formula for `polyU7Poly`. -/
theorem polyU7Poly_def (u : Fin 8 → K) :
    polyU7Poly u = ∏ i : Fin 7, (Polynomial.X - Polynomial.C (u i.succ)) := (rfl)

/-- Evaluating `polyU7Poly u` at `z` recovers `polyU7 u z`. -/
@[simp, grind =]
theorem eval_polyU7Poly (u : Fin 8 → K) (z : K) :
    (polyU7Poly u).eval z = polyU7 u z := by
  simp [polyU7Poly_def, polyU7_def, Polynomial.eval_prod]

/-- Exact degree $\deg(\mathrm{polyU7Poly}\, u) = 7$. -/
theorem natDegree_polyU7Poly (u : Fin 8 → K) :
    (polyU7Poly u).natDegree = 7 := by
  rw [polyU7Poly_def, Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
  simp

/-- Constant term of `polyU7Poly u` equals $-\prod_{j=1}^{7} u_j$. -/
theorem coeff_zero_polyU7Poly (u : Fin 8 → K) :
    (polyU7Poly u).coeff 0 = -∏ i : Fin 7, u i.succ := by
  rw [polyU7Poly_def, Polynomial.coeff_zero_prod]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub,
    Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  ring

/-- Degree-6 coefficient of `polyU7Poly u` equals $-\sum_{j=1}^{7} u_j$. -/
theorem coeff_six_polyU7Poly (u : Fin 8 → K) :
    (polyU7Poly u).coeff 6 = -∑ i : Fin 7, u i.succ := by
  have h := Polynomial.prod_X_sub_C_coeff_card_pred Finset.univ (fun i : Fin 7 ↦ u i.succ)
    (by simp)
  simpa [polyU7Poly_def] using h

/-- Leading coefficient (degree 7) of `polyU7Poly u` equals $1$. -/
theorem coeff_seven_polyU7Poly (u : Fin 8 → K) :
    (polyU7Poly u).coeff 7 = 1 := by
  have hmonic : (polyU7Poly u).Monic := by
    rw [polyU7Poly_def]
    exact Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (u i.succ)
  rw [← natDegree_polyU7Poly u]
  exact hmonic.leadingCoeff

/-- Linear coefficient of `polyU7Poly u` equals $(\prod_{j=1}^{7} u_j) \sum_{j=1}^{7} u_j^{-1}$. -/
theorem coeff_one_polyU7Poly (u : Fin 8 → K) (hu : ∀ i : Fin 7, u i.succ ≠ 0) :
    (polyU7Poly u).coeff 1 = (∏ i : Fin 7, u i.succ) * ∑ i : Fin 7, (u i.succ)⁻¹ := by
  have hderiv : (polyU7Poly u).coeff 1 = (Polynomial.derivative (polyU7Poly u)).eval 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp
  rw [hderiv, polyU7Poly_def, Polynomial.derivative_prod_finset, eval_finset_sum]
  simp only [Polynomial.derivative_X_sub_C, mul_one,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hprod : ∏ j ∈ Finset.univ.erase i, (-u j.succ) =
      (∏ j : Fin 7, (-u j.succ)) / (-u i.succ) := by
    refine eq_div_of_mul_eq (neg_ne_zero.mpr (hu i)) ?_
    rw [mul_comm]
    exact Finset.mul_prod_erase Finset.univ (fun j : Fin 7 ↦ -u j.succ) (Finset.mem_univ i)
  rw [hprod]
  simp only [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  have hneg : (-1 : K) ^ 7 = -1 := by norm_num
  rw [hneg]
  field_simp [hu i]

/-- Chebyshev-type polynomial $S_m$ over $K$ with parameter $h$, satisfying
$(z - h/z) S_m(z + h/z) = z^m - (h/z)^m$ for $z \neq 0$. -/
noncomputable def chebS (h : K) : ℕ → Polynomial K
  | 0 => 0
  | 1 => 1
  | 2 => Polynomial.X
  | 3 => Polynomial.X ^ 2 - Polynomial.C h
  | 4 => Polynomial.X ^ 3 - Polynomial.C (2 * h) * Polynomial.X
  | 5 => Polynomial.X ^ 4 - Polynomial.C (3 * h) * Polynomial.X ^ 2 + Polynomial.C (h ^ 2)
  | m + 6 => Polynomial.X * chebS h (m + 5) - Polynomial.C h * chebS h (m + 4)

/-- Two-term recurrence for `chebS`. -/
theorem chebS_succ_succ (h : K) (m : ℕ) :
    chebS h (m + 2) = Polynomial.X * chebS h (m + 1) - Polynomial.C h * chebS h m := by
  match m with
  | 0 => simp [chebS]
  | 1 => simp [chebS, sq]
  | 2 => simp only [chebS, map_mul, map_ofNat]; ring
  | 3 => simp only [chebS, map_mul, map_pow, map_ofNat]; ring
  | _ + 4 => rfl

/-- Degree bound $\deg(S_m) \le 4$ for $m \le 5$. -/
theorem natDegree_chebS_le_four (h : K) {m : ℕ} (hm : m ≤ 5) :
    (chebS h m).natDegree ≤ 4 := by
  interval_cases m
  · simp [chebS]
  · simp [chebS]
  · simp [chebS]
  · simp only [chebS]
    exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  · simp only [chebS]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  · simp only [chebS]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)

/-- Fundamental evaluation identity $(z - h/z) S_m(z + h/z) = z^m - (h/z)^m$ for $z \neq 0$. -/
theorem eval_chebS (h z : K) (hz : z ≠ 0) (m : ℕ) :
    (z - h / z) * (chebS h m).eval (z + h / z) = z ^ m - (h / z) ^ m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [chebS]
  | one => simp [chebS]
  | more m ih0 ih1 =>
    rw [chebS_succ_succ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C, mul_sub, ← mul_assoc, mul_comm (z - h / z) (z + h / z),
      mul_assoc (z + h / z), ih1, ← mul_assoc, mul_comm (z - h / z) h, mul_assoc h, ih0]
    simp only [div_pow]
    field_simp [hz]
    ring

/-- Signed integer-indexed Chebyshev polynomial $S_m^{\mathbb{Z}}$ for $m \in \mathbb{Z}$. -/
noncomputable def chebSZ (h : K) (m : ℤ) : Polynomial K :=
  if 0 ≤ m then chebS h m.toNat else -Polynomial.C (h ^ m) * chebS h (-m).toNat

/-- Explicit formula for `chebSZ`. -/
theorem chebSZ_def (h : K) (m : ℤ) :
    chebSZ h m =
      if 0 ≤ m then chebS h m.toNat else -Polynomial.C (h ^ m) * chebS h (-m).toNat := (rfl)

/-- Degree bound $\deg(S_m^{\mathbb{Z}}) \le 4$ for $-3 \le m \le 5$. -/
theorem natDegree_chebSZ_le_four (h : K) {m : ℤ} (hm1 : -3 ≤ m) (hm2 : m ≤ 5) :
    (chebSZ h m).natDegree ≤ 4 := by
  rw [chebSZ_def]
  split_ifs with hm
  · exact natDegree_chebS_le_four h (by omega)
  · refine Polynomial.natDegree_mul_le.trans ?_
    have hdegC : (-Polynomial.C (h ^ m)).natDegree = 0 := by
      rw [← Polynomial.C_neg, Polynomial.natDegree_C]
    rw [hdegC, zero_add]
    exact natDegree_chebS_le_four h (by omega)

/-- Evaluation identity $(z - h/z) S_m^{\mathbb{Z}}(z + h/z) = z^m - (h/z)^m$ for $h, z \neq 0$. -/
theorem eval_chebSZ (h z : K) (hh : h ≠ 0) (hz : z ≠ 0) (m : ℤ) :
    (z - h / z) * (chebSZ h m).eval (z + h / z) = z ^ m - (h / z) ^ m := by
  rw [chebSZ_def]
  split_ifs with hm
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    simp [eval_chebS h z hz k]
  · have hm_neg : 0 ≤ -m := by omega
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hm_neg
    have hmk : m = -(k : ℤ) := by omega
    rw [hmk]
    simp only [neg_neg, Int.toNat_natCast, Polynomial.eval_mul, Polynomial.eval_neg,
      Polynomial.eval_C, zpow_neg, zpow_natCast]
    have hmul : (z - h / z) * (-(h ^ k)⁻¹ * (chebS h k).eval (z + h / z)) =
        -(h ^ k)⁻¹ * ((z - h / z) * (chebS h k).eval (z + h / z)) := by ring
    rw [hmul, eval_chebS h z hz k]
    simp only [div_pow, inv_eq_one_div]
    field_simp [hh, hz]
    ring

/-- Quartic numerator polynomial $P_n(x)$ associated to $U$ and $h_2$. -/
noncomputable def polyPn (u : Fin 8 → K) (h₂ : K) : Polynomial K :=
  ∑ k ∈ Finset.range 9, Polynomial.C ((polyUPoly u).coeff k) * chebSZ h₂ ((k : ℤ) - 3)

/-- Explicit formula for `polyPn`. -/
theorem polyPn_def (u : Fin 8 → K) (h₂ : K) :
    polyPn u h₂ =
      ∑ k ∈ Finset.range 9,
        Polynomial.C ((polyUPoly u).coeff k) * chebSZ h₂ ((k : ℤ) - 3) := (rfl)

/-- Quartic denominator polynomial $P_d(x)$ associated to $U$ and $h_2$. -/
noncomputable def polyPd (u : Fin 8 → K) (h₂ : K) : Polynomial K :=
  ∑ k ∈ Finset.range 9, Polynomial.C ((polyUPoly u).coeff k * h₂ ^ k) * chebSZ h₂ (5 - (k : ℤ))

/-- Explicit formula for `polyPd`. -/
theorem polyPd_def (u : Fin 8 → K) (h₂ : K) :
    polyPd u h₂ =
      ∑ k ∈ Finset.range 9,
        Polynomial.C ((polyUPoly u).coeff k * h₂ ^ k) * chebSZ h₂ (5 - (k : ℤ)) := (rfl)

/-- Degree bound $\deg(P_n) \le 4$. -/
theorem natDegree_polyPn_le (u : Fin 8 → K) (h₂ : K) :
    (polyPn u h₂).natDegree ≤ 4 := by
  rw [polyPn_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  have hk9 : k < 9 := Finset.mem_range.mp hk
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  exact natDegree_chebSZ_le_four h₂ (by omega) (by omega)

/-- Degree bound $\deg(P_d) \le 4$. -/
theorem natDegree_polyPd_le (u : Fin 8 → K) (h₂ : K) :
    (polyPd u h₂).natDegree ≤ 4 := by
  rw [polyPd_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  have hk9 : k < 9 := Finset.mem_range.mp hk
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  exact natDegree_chebSZ_le_four h₂ (by omega) (by omega)

/-- Defining relation $(z - h_2/z) P_n(z + h_2/z) = U(z)/z^3 - (z/h_2)^3 U(h_2/z)$. -/
theorem polyPn_spec (u : Fin 8 → K) {h₂ z : K} (hh₂ : h₂ ≠ 0) (hz : z ≠ 0) :
    (z - h₂ / z) * (polyPn u h₂).eval (z + h₂ / z) =
      polyU u z / z ^ 3 - (z / h₂) ^ 3 * polyU u (h₂ / z) := by
  rw [polyPn_def, eval_finset_sum, Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range 9,
      (z - h₂ / z) * (Polynomial.C ((polyUPoly u).coeff k) * chebSZ h₂ ((k : ℤ) - 3)).eval
        (z + h₂ / z) =
        (polyUPoly u).coeff k * z ^ k / z ^ 3 -
          (z / h₂) ^ 3 * ((polyUPoly u).coeff k * (h₂ / z) ^ k) := by
    intro k _
    rw [Polynomial.eval_mul, Polynomial.eval_C,
      show (z - h₂ / z) * ((polyUPoly u).coeff k *
        (chebSZ h₂ ((k : ℤ) - 3)).eval (z + h₂ / z)) =
        (polyUPoly u).coeff k * ((z - h₂ / z) *
          (chebSZ h₂ ((k : ℤ) - 3)).eval (z + h₂ / z)) by ring,
      eval_chebSZ h₂ z hh₂ hz ((k : ℤ) - 3)]
    have hzk : z ^ ((k : ℤ) - 3) = z ^ k / z ^ 3 := by
      rw [zpow_sub₀ hz, zpow_natCast, zpow_ofNat]
    have hhzk : (h₂ / z) ^ ((k : ℤ) - 3) = (h₂ / z) ^ k / (h₂ / z) ^ 3 := by
      rw [zpow_sub₀ (div_ne_zero hh₂ hz), zpow_natCast, zpow_ofNat]
    rw [hzk, hhzk]
    simp only [div_pow]
    field_simp [hh₂, hz]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hdiv : ∑ k ∈ Finset.range 9, (polyUPoly u).coeff k * z ^ k / z ^ 3 =
      (∑ k ∈ Finset.range 9, (polyUPoly u).coeff k * z ^ k) / z ^ 3 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [hdiv]
  have hpoly := Polynomial.as_sum_range_C_mul_X_pow' (polyUPoly u)
    (Nat.lt_succ_of_le (natDegree_polyUPoly_le u))
  have hevalz : ∑ k ∈ Finset.range 9, (polyUPoly u).coeff k * z ^ k = polyU u z := by
    rw [← eval_polyUPoly u z]
    conv_rhs => rw [hpoly]
    simp [eval_finset_sum]
  have hevalh : ∑ k ∈ Finset.range 9, (polyUPoly u).coeff k * (h₂ / z) ^ k = polyU u (h₂ / z) := by
    rw [← eval_polyUPoly u (h₂ / z)]
    conv_rhs => rw [hpoly]
    simp [eval_finset_sum]
  rw [hevalz, hevalh]

/-- Defining relation $(z - h_2/z) P_d(z + h_2/z) = z^5 U(h_2/z) - (h_2/z)^5 U(z)$. -/
theorem polyPd_spec (u : Fin 8 → K) {h₂ z : K} (hh₂ : h₂ ≠ 0) (hz : z ≠ 0) :
    (z - h₂ / z) * (polyPd u h₂).eval (z + h₂ / z) =
      z ^ 5 * polyU u (h₂ / z) - (h₂ / z) ^ 5 * polyU u z := by
  rw [polyPd_def, eval_finset_sum, Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range 9,
      (z - h₂ / z) * (Polynomial.C ((polyUPoly u).coeff k * h₂ ^ k) *
        chebSZ h₂ (5 - (k : ℤ))).eval (z + h₂ / z) =
        z ^ 5 * ((polyUPoly u).coeff k * (h₂ / z) ^ k) -
          (h₂ / z) ^ 5 * ((polyUPoly u).coeff k * z ^ k) := by
    intro k _
    rw [Polynomial.eval_mul, Polynomial.eval_C,
      show (z - h₂ / z) * ((polyUPoly u).coeff k * h₂ ^ k *
        (chebSZ h₂ (5 - (k : ℤ))).eval (z + h₂ / z)) =
        (polyUPoly u).coeff k * h₂ ^ k * ((z - h₂ / z) *
          (chebSZ h₂ (5 - (k : ℤ))).eval (z + h₂ / z)) by ring,
      eval_chebSZ h₂ z hh₂ hz (5 - (k : ℤ))]
    have hzk : z ^ (5 - (k : ℤ)) = z ^ 5 / z ^ k := by
      rw [zpow_sub₀ hz, zpow_natCast, zpow_ofNat]
    have hhzk : (h₂ / z) ^ (5 - (k : ℤ)) = (h₂ / z) ^ 5 / (h₂ / z) ^ k := by
      rw [zpow_sub₀ (div_ne_zero hh₂ hz), zpow_natCast, zpow_ofNat]
    rw [hzk, hhzk]
    simp only [div_pow]
    field_simp [hh₂, hz]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hpoly := Polynomial.as_sum_range_C_mul_X_pow' (polyUPoly u)
    (Nat.lt_succ_of_le (natDegree_polyUPoly_le u))
  have hevalz : ∑ k ∈ Finset.range 9, (polyUPoly u).coeff k * z ^ k = polyU u z := by
    rw [← eval_polyUPoly u z]
    conv_rhs => rw [hpoly]
    simp [eval_finset_sum]
  have hevalh : ∑ k ∈ Finset.range 9, (polyUPoly u).coeff k * (h₂ / z) ^ k = polyU u (h₂ / z) := by
    rw [← eval_polyUPoly u (h₂ / z)]
    conv_rhs => rw [hpoly]
    simp [eval_finset_sum]
  rw [hevalz, hevalh]

/-! ### Auxiliary functions and Yamada's $q$-$P(E_8^{(1)})$ Lax pair $(L_1, L_2)$ -/

/-- Auxiliary polynomial $\psi_n(f_1, f_2; g)$ appearing in Yamada's $L_1$ operator. -/
def psiN (q h₁ h₂ f₁ f₂ g : K) : K :=
  (f₁ - g) * (f₂ - g) - (h₁ / q - h₂) * (h₁ - h₂) / h₂

/-- Explicit formula for `psiN`. -/
theorem psiN_def (q h₁ h₂ f₁ f₂ g : K) :
    psiN q h₁ h₂ f₁ f₂ g = (f₁ - g) * (f₂ - g) - (h₁ / q - h₂) * (h₁ - h₂) / h₂ := (rfl)

/-- Auxiliary polynomial $\psi_d(f_1, f_2; g)$ appearing in Yamada's $L_1$ operator. -/
def psiD (q h₁ h₂ f₁ f₂ g : K) : K :=
  (f₁ / h₁ * q - g / h₂) * (f₂ / h₁ - g / h₂) - (q / h₁ - 1 / h₂) * (1 / h₁ - 1 / h₂) * h₂

/-- Explicit formula for `psiD`. -/
theorem psiD_def (q h₁ h₂ f₁ f₂ g : K) :
    psiD q h₁ h₂ f₁ f₂ g =
      (f₁ / h₁ * q - g / h₂) * (f₂ / h₁ - g / h₂) -
        (q / h₁ - 1 / h₂) * (1 / h₁ - 1 / h₂) * h₂ := (rfl)

/-- Auxiliary numerator $V(f_1, f_2; g) = q \psi_n P_d(g) - h_1^2 h_2^4 \psi_d P_n(g)$. -/
noncomputable def polyV (q h₁ h₂ : K) (u : Fin 8 → K) (f₁ f₂ g : K) : K :=
  q * psiN q h₁ h₂ f₁ f₂ g * (polyPd u h₂).eval g -
    h₁ ^ 2 * h₂ ^ 4 * psiD q h₁ h₂ f₁ f₂ g * (polyPn u h₂).eval g

/-- Explicit formula for `polyV`. -/
theorem polyV_def (q h₁ h₂ : K) (u : Fin 8 → K) (f₁ f₂ g : K) :
    polyV q h₁ h₂ u f₁ f₂ g =
      q * psiN q h₁ h₂ f₁ f₂ g * (polyPd u h₂).eval g -
        h₁ ^ 2 * h₂ ^ 4 * psiD q h₁ h₂ f₁ f₂ g * (polyPn u h₂).eval g := (rfl)

/-- Spectral curve map $f(w) = w + h_1 / w$. -/
def fMap (h₁ w : K) : K :=
  w + h₁ / w

/-- Explicit formula for `fMap`. -/
theorem fMap_def (h₁ w : K) : fMap h₁ w = w + h₁ / w := (rfl)

/-- Spectral curve map $g(w) = w + h_2 / w$. -/
def gMap (h₂ w : K) : K :=
  w + h₂ / w

/-- Explicit formula for `gMap`. -/
theorem gMap_def (h₂ w : K) : gMap h₂ w = w + h₂ / w := (rfl)

/-- Time-evolved spectral curve map $\overline{f}(w) = w + h_1 / (q w)$. -/
def fBarMap (q h₁ w : K) : K :=
  w + h₁ / (q * w)

/-- Explicit formula for `fBarMap`. -/
theorem fBarMap_def (q h₁ w : K) : fBarMap q h₁ w = w + h₁ / (q * w) := (rfl)

/-- Time-evolved spectral curve map $\overline{g}(w) = w + q h_2 / w$. -/
def gBarMap (q h₂ w : K) : K :=
  w + q * h₂ / w

/-- Explicit formula for `gBarMap`. -/
theorem gBarMap_def (q h₂ w : K) : gBarMap q h₂ w = w + q * h₂ / w := (rfl)

/-- Biquadratic divisor $\varphi(f, g)$ defining the $q$-$P(E_8^{(1)})$ surface. -/
def varphi (h₁ h₂ f g : K) : K :=
  (f - g) * (f / h₁ - g / h₂) - (h₁ - h₂) * (1 / h₁ - 1 / h₂)

/-- Explicit formula for `varphi`. -/
theorem varphi_def (h₁ h₂ f g : K) :
    varphi h₁ h₂ f g = (f - g) * (f / h₁ - g / h₂) - (h₁ - h₂) * (1 / h₁ - 1 / h₂) := (rfl)

/-- Coefficient of $y(z/q)$ in Yamada's Lax operator $L_1$. -/
def l1CoeffMinus (q h₁ : K) (u : Fin 8 → K) (f z : K) : K :=
  q ^ 5 * polyU u (z / q) / ((z ^ 2 - h₁ * q ^ 2) * (f - fMap h₁ (z / q)))

/-- Explicit formula for `l1CoeffMinus`. -/
theorem l1CoeffMinus_def (q h₁ : K) (u : Fin 8 → K) (f z : K) :
    l1CoeffMinus q h₁ u f z =
      q ^ 5 * polyU u (z / q) / ((z ^ 2 - h₁ * q ^ 2) * (f - fMap h₁ (z / q))) := (rfl)

/-- Coefficient of $y(q z)$ in Yamada's Lax operator $L_1$. -/
def l1CoeffPlus (h₁ : K) (u : Fin 8 → K) (f z : K) : K :=
  z ^ 8 * polyU u (h₁ / z) / (h₁ ^ 4 * (z ^ 2 - h₁) * (f - fMap h₁ z))

/-- Explicit formula for `l1CoeffPlus`. -/
theorem l1CoeffPlus_def (h₁ : K) (u : Fin 8 → K) (f z : K) :
    l1CoeffPlus h₁ u f z =
      z ^ 8 * polyU u (h₁ / z) / (h₁ ^ 4 * (z ^ 2 - h₁) * (f - fMap h₁ z)) := (rfl)

/-- Coefficient of $y(z)$ in Yamada's Lax operator $L_1$. -/
noncomputable def l1CoeffZero (q h₁ h₂ : K) (u : Fin 8 → K) (f g z : K) : K :=
  -l1CoeffMinus q h₁ u f z * ((g - gMap h₂ (q * h₁ / z)) / (g - gMap h₂ (z / q))) -
    l1CoeffPlus h₁ u f z * ((g - gMap h₂ z) / (g - gMap h₂ (h₁ / z))) +
    (h₁ - h₂) * z ^ 2 * (z ^ 2 - q * h₁) * polyV q h₁ h₂ u (fBarMap q h₁ (z / q)) f g /
      (q * h₁ ^ 3 * h₂ ^ 3 * g * varphi h₁ h₂ f g *
        (g - gMap h₂ (h₁ / z)) * (g - gMap h₂ (z / q)))

/-- Explicit formula for `l1CoeffZero`. -/
theorem l1CoeffZero_def (q h₁ h₂ : K) (u : Fin 8 → K) (f g z : K) :
    l1CoeffZero q h₁ h₂ u f g z =
      -l1CoeffMinus q h₁ u f z * ((g - gMap h₂ (q * h₁ / z)) / (g - gMap h₂ (z / q))) -
        l1CoeffPlus h₁ u f z * ((g - gMap h₂ z) / (g - gMap h₂ (h₁ / z))) +
        (h₁ - h₂) * z ^ 2 * (z ^ 2 - q * h₁) * polyV q h₁ h₂ u (fBarMap q h₁ (z / q)) f g /
          (q * h₁ ^ 3 * h₂ ^ 3 * g * varphi h₁ h₂ f g *
            (g - gMap h₂ (h₁ / z)) * (g - gMap h₂ (z / q))) := (rfl)

/-- Evaluation of Yamada's Lax operator $L_1 y(z)$ on $y : K \to K$ at $z \in K$. -/
noncomputable def l1Eval (q h₁ h₂ : K) (u : Fin 8 → K) (f g : K) (y : K → K) (z : K) : K :=
  l1CoeffMinus q h₁ u f z * y (z / q) +
    l1CoeffPlus h₁ u f z * y (q * z) +
    l1CoeffZero q h₁ h₂ u f g z * y z

/-- Explicit formula for `l1Eval`. -/
theorem l1Eval_def (q h₁ h₂ : K) (u : Fin 8 → K) (f g : K) (y : K → K) (z : K) :
    l1Eval q h₁ h₂ u f g y z =
      l1CoeffMinus q h₁ u f z * y (z / q) +
        l1CoeffPlus h₁ u f z * y (q * z) +
        l1CoeffZero q h₁ h₂ u f g z * y z := (rfl)

/-- Evaluation of Yamada's time-evolution Lax operator $L_2$ on `(y, yBar)` at `z`. -/
def l2Eval (q h₁ h₂ f g : K) (y yBar : K → K) (z : K) : K :=
  (g - gMap h₂ (z / q)) * y (z / q) - (g - gMap h₂ (q * h₁ / z)) * y z +
    (f - fMap h₁ (z / q)) * (h₁ / z - z / q ^ 2) * yBar (z / q)

/-- Explicit formula for `l2Eval`. -/
theorem l2Eval_def (q h₁ h₂ f g : K) (y yBar : K → K) (z : K) :
    l2Eval q h₁ h₂ f g y yBar z =
      (g - gMap h₂ (z / q)) * y (z / q) - (g - gMap h₂ (q * h₁ / z)) * y z +
        (f - fMap h₁ (z / q)) * (h₁ / z - z / q ^ 2) * yBar (z / q) := (rfl)

/-! ### Degenerated $q$-difference coefficients and $H(z)$ -/

/-- Coefficient $B^-(z)$ of $\tilde{y}(z/q)$ in the degenerated $q$-difference equation. -/
def coeffBMinus (q h₁ : K) (u : Fin 8 → K) (z : K) : K :=
  (z - q ^ 2 * u 0) / (q ^ 2 * h₁ * z ^ 2 * (z ^ 2 - q * h₁) * (z ^ 2 - q ^ 2 * h₁)) *
    ∏ j : Fin 7, (z - q * u j.succ)

/-- Explicit formula for `coeffBMinus`. -/
theorem coeffBMinus_def (q h₁ : K) (u : Fin 8 → K) (z : K) :
    coeffBMinus q h₁ u z =
      (z - q ^ 2 * u 0) / (q ^ 2 * h₁ * z ^ 2 * (z ^ 2 - q * h₁) * (z ^ 2 - q ^ 2 * h₁)) *
        ∏ j : Fin 7, (z - q * u j.succ) := (rfl)

/-- Coefficient $B^+(z)$ of $\tilde{y}(q z)$ in the degenerated $q$-difference equation. -/
def coeffBPlus (q h₁ : K) (u : Fin 8 → K) (z : K) : K :=
  q * (q * u 0 * z - h₁) / (h₁ ^ 5 * z ^ 2 * (z ^ 2 - q * h₁) * (z ^ 2 - h₁)) *
    ∏ j : Fin 7, (u j.succ * z - h₁)

/-- Explicit formula for `coeffBPlus`. -/
theorem coeffBPlus_def (q h₁ : K) (u : Fin 8 → K) (z : K) :
    coeffBPlus q h₁ u z =
      q * (q * u 0 * z - h₁) / (h₁ ^ 5 * z ^ 2 * (z ^ 2 - q * h₁) * (z ^ 2 - h₁)) *
        ∏ j : Fin 7, (u j.succ * z - h₁) := (rfl)

/-- Coefficient $B^0(z)$ of $\tilde{y}(z)$ in the degenerated $q$-difference equation, with
denominator $2 h_1^{7/2}$ in both fractional terms. -/
def coeffBZero (q h₁ qHalf h₁Half uProdHalf : K) (u : Fin 8 → K) (z : K) : K :=
  (-q * z * (h₁Half - q * u 0)) / (2 * h₁Half ^ 7 * (z - h₁Half) * (z - q * h₁Half)) *
    (∏ j : Fin 7, (h₁Half - u j.succ)) +
  (q * z * (h₁Half + q * u 0)) / (2 * h₁Half ^ 7 * (z + h₁Half) * (z + q * h₁Half)) *
    (∏ j : Fin 7, (h₁Half + u j.succ)) -
  (qHalf ^ 3 / h₁) * uProdHalf *
    ((q + 1) * (z ^ 2 / (q * h₁) ^ 2 + 1 / z ^ 2) -
      (z / (q * h₁) + 1 / z) *
        (q * u 0 / h₁ + 1 / (q * u 0) + ∑ j : Fin 7, (u j.succ / h₁ + 1 / u j.succ)))

/-- Explicit formula for `coeffBZero`. -/
theorem coeffBZero_def (q h₁ qHalf h₁Half uProdHalf : K) (u : Fin 8 → K) (z : K) :
    coeffBZero q h₁ qHalf h₁Half uProdHalf u z =
      (-q * z * (h₁Half - q * u 0)) / (2 * h₁Half ^ 7 * (z - h₁Half) * (z - q * h₁Half)) *
        (∏ j : Fin 7, (h₁Half - u j.succ)) +
      (q * z * (h₁Half + q * u 0)) / (2 * h₁Half ^ 7 * (z + h₁Half) * (z + q * h₁Half)) *
        (∏ j : Fin 7, (h₁Half + u j.succ)) -
      (qHalf ^ 3 / h₁) * uProdHalf *
        ((q + 1) * (z ^ 2 / (q * h₁) ^ 2 + 1 / z ^ 2) -
          (z / (q * h₁) + 1 / z) *
            (q * u 0 / h₁ + 1 / (q * u 0) +
              ∑ j : Fin 7, (u j.succ / h₁ + 1 / u j.succ))) := (rfl)

/-- Variant of $B^0(z)$ having denominator $2 h_1^{1/2}$ instead of $2 h_1^{7/2}$ in its second
fractional term. -/
def coeffBZeroPaper (q h₁ qHalf h₁Half uProdHalf : K) (u : Fin 8 → K) (z : K) : K :=
  (-q * z * (h₁Half - q * u 0)) / (2 * h₁Half ^ 7 * (z - h₁Half) * (z - q * h₁Half)) *
    (∏ j : Fin 7, (h₁Half - u j.succ)) +
  (q * z * (h₁Half + q * u 0)) / (2 * h₁Half * (z + h₁Half) * (z + q * h₁Half)) *
    (∏ j : Fin 7, (h₁Half + u j.succ)) -
  (qHalf ^ 3 / h₁) * uProdHalf *
    ((q + 1) * (z ^ 2 / (q * h₁) ^ 2 + 1 / z ^ 2) -
      (z / (q * h₁) + 1 / z) *
        (q * u 0 / h₁ + 1 / (q * u 0) + ∑ j : Fin 7, (u j.succ / h₁ + 1 / u j.succ)))

/-- Explicit formula for `coeffBZeroPaper`. -/
theorem coeffBZeroPaper_def (q h₁ qHalf h₁Half uProdHalf : K) (u : Fin 8 → K) (z : K) :
    coeffBZeroPaper q h₁ qHalf h₁Half uProdHalf u z =
      (-q * z * (h₁Half - q * u 0)) / (2 * h₁Half ^ 7 * (z - h₁Half) * (z - q * h₁Half)) *
        (∏ j : Fin 7, (h₁Half - u j.succ)) +
      (q * z * (h₁Half + q * u 0)) / (2 * h₁Half * (z + h₁Half) * (z + q * h₁Half)) *
        (∏ j : Fin 7, (h₁Half + u j.succ)) -
      (qHalf ^ 3 / h₁) * uProdHalf *
        ((q + 1) * (z ^ 2 / (q * h₁) ^ 2 + 1 / z ^ 2) -
          (z / (q * h₁) + 1 / z) *
            (q * u 0 / h₁ + 1 / (q * u 0) +
              ∑ j : Fin 7, (u j.succ / h₁ + 1 / u j.succ))) := (rfl)

/-- Accessory-parameter prefactor $C_0$ multiplying $c_2 / (c_1 - c_2)$. -/
def coeffC0 (q h₁ h₂ : K) (u : Fin 8 → K) : K :=
  q * (h₂ - h₁) / (h₁ ^ 2 * u 0 * (h₁ - u 0 ^ 2) * (h₂ - u 0 ^ 2)) *
    ∏ j : Fin 7, (u 0 - u j.succ)

/-- Explicit formula for `coeffC0`. -/
theorem coeffC0_def (q h₁ h₂ : K) (u : Fin 8 → K) :
    coeffC0 q h₁ h₂ u =
      q * (h₂ - h₁) / (h₁ ^ 2 * u 0 * (h₁ - u 0 ^ 2) * (h₂ - u 0 ^ 2)) *
        ∏ j : Fin 7, (u 0 - u j.succ) := (rfl)

/-- Intermediate rational function $H(z)$ in the gauge-transformed limit of $L_1$. -/
def coeffH (q h₁ h₂ : K) (u : Fin 8 → K) (z : K) : K :=
  q ^ 5 * (h₂ * z - q * h₁ * u 0) * (u 0 * z - h₁) * polyU7 u (z / q) /
    (h₁ * z ^ 2 * (z ^ 2 - q * h₁) * (z ^ 2 - q ^ 2 * h₁) * (u 0 * z - q * h₂)) -
  z ^ 5 * (u 0 * z - h₂) * (z - q * u 0) * polyU7 u (h₁ / z) /
    (h₁ ^ 3 * (z ^ 2 - q * h₁) * (z ^ 2 - h₁) * (h₂ * z - h₁ * u 0)) -
  u 0 ^ 5 * polyU7 u (h₂ / u 0) * (z - q * u 0) * (u 0 * z - h₁) /
    (h₁ * h₂ ^ 2 * (h₂ - u 0 ^ 2) * (h₂ * z - h₁ * u 0) * (u 0 * z - q * h₂))

/-- Explicit formula for `coeffH`. -/
theorem coeffH_def (q h₁ h₂ : K) (u : Fin 8 → K) (z : K) :
    coeffH q h₁ h₂ u z =
      q ^ 5 * (h₂ * z - q * h₁ * u 0) * (u 0 * z - h₁) * polyU7 u (z / q) /
        (h₁ * z ^ 2 * (z ^ 2 - q * h₁) * (z ^ 2 - q ^ 2 * h₁) * (u 0 * z - q * h₂)) -
      z ^ 5 * (u 0 * z - h₂) * (z - q * u 0) * polyU7 u (h₁ / z) /
        (h₁ ^ 3 * (z ^ 2 - q * h₁) * (z ^ 2 - h₁) * (h₂ * z - h₁ * u 0)) -
      u 0 ^ 5 * polyU7 u (h₂ / u 0) * (z - q * u 0) * (u 0 * z - h₁) /
        (h₁ * h₂ ^ 2 * (h₂ - u 0 ^ 2) * (h₂ * z - h₁ * u 0) * (u 0 * z - q * h₂)) := (rfl)

/-- Pole-separated right-hand side of $H(z)$ up to the $z$-independent constant `constC`. -/
def coeffHRhs (q h₁Half h₂ : K) (u : Fin 8 → K) (z : K) : K :=
  let h₁ := h₁Half ^ 2
  z * (h₁Half - q * u 0) * (∏ j : Fin 7, (h₁Half - u j.succ)) /
    (2 * h₁Half ^ 5 * (z - h₁Half) * (z - q * h₁Half)) -
  z * (h₁Half + q * u 0) * (∏ j : Fin 7, (h₁Half + u j.succ)) /
    (2 * h₁Half ^ 5 * (z + h₁Half) * (z + q * h₁Half)) +
  h₁ * h₂ * (q + 1) * (z ^ 2 / (q * h₁) ^ 2 + z⁻¹ ^ 2) -
  (z / (q * h₁) + z⁻¹) * h₂ *
    (q * u 0 + ∑ j : Fin 7, u j.succ + h₁ / (q * u 0) + ∑ j : Fin 7, h₁ / u j.succ)

/-- Explicit formula for `coeffHRhs`. -/
theorem coeffHRhs_def (q h₁Half h₂ : K) (u : Fin 8 → K) (z : K) :
    coeffHRhs q h₁Half h₂ u z =
      z * (h₁Half - q * u 0) * (∏ j : Fin 7, (h₁Half - u j.succ)) /
        (2 * h₁Half ^ 5 * (z - h₁Half) * (z - q * h₁Half)) -
      z * (h₁Half + q * u 0) * (∏ j : Fin 7, (h₁Half + u j.succ)) /
        (2 * h₁Half ^ 5 * (z + h₁Half) * (z + q * h₁Half)) +
      h₁Half ^ 2 * h₂ * (q + 1) * (z ^ 2 / (q * h₁Half ^ 2) ^ 2 + z⁻¹ ^ 2) -
      (z / (q * h₁Half ^ 2) + z⁻¹) * h₂ *
        (q * u 0 + ∑ j : Fin 7, u j.succ + h₁Half ^ 2 / (q * u 0) +
          ∑ j : Fin 7, h₁Half ^ 2 / u j.succ) := (rfl)

/-- Explicit $z$-independent (and $c_1, c_2$-independent) constant $C$ in the decomposition
$H(z) = H_{\mathrm{rhs}}(z) + C$. -/
noncomputable def constC (q h₁ h₂ : K) (u : Fin 8 → K) : K :=
  -u 0 ^ 5 * polyU7 u (h₂ / u 0) / (h₁ * h₂ ^ 3 * (h₂ - u 0 ^ 2)) +
  (polyU7Poly u).coeff 2 * (-u 0 / (h₁ * h₂)) +
  (polyU7Poly u).coeff 5 * (h₂ / h₁) +
  (polyU7Poly u).coeff 1 *
    (1 / h₁ ^ 2 + q * u 0 ^ 2 / (h₁ ^ 2 * h₂) - u 0 ^ 2 / (h₁ * h₂ ^ 2)) +
  (polyU7Poly u).coeff 6 * (-u 0 - h₂ / (q * u 0) + h₂ ^ 2 / (h₁ * u 0)) +
  ((h₁ + h₂) / q - h₂ ^ 2 / (q * u 0 ^ 2) + h₂ ^ 3 / (h₁ * u 0 ^ 2) +
    h₂ ^ 2 / h₁ + h₂ - u 0 ^ 2 + h₁ * u 0 ^ 2 / (q * h₂))

/-- Explicit formula for `constC`. -/
theorem constC_def (q h₁ h₂ : K) (u : Fin 8 → K) :
    constC q h₁ h₂ u =
      -u 0 ^ 5 * polyU7 u (h₂ / u 0) / (h₁ * h₂ ^ 3 * (h₂ - u 0 ^ 2)) +
      (polyU7Poly u).coeff 2 * (-u 0 / (h₁ * h₂)) +
      (polyU7Poly u).coeff 5 * (h₂ / h₁) +
      (polyU7Poly u).coeff 1 *
        (1 / h₁ ^ 2 + q * u 0 ^ 2 / (h₁ ^ 2 * h₂) - u 0 ^ 2 / (h₁ * h₂ ^ 2)) +
      (polyU7Poly u).coeff 6 * (-u 0 - h₂ / (q * u 0) + h₂ ^ 2 / (h₁ * u 0)) +
      ((h₁ + h₂) / q - h₂ ^ 2 / (q * u 0 ^ 2) + h₂ ^ 3 / (h₁ * u 0 ^ 2) +
        h₂ ^ 2 / h₁ + h₂ - u 0 ^ 2 + h₁ * u 0 ^ 2 / (q * h₂)) := (rfl)

/-! ### Exact partial-fraction decomposition of `coeffH` -/

private noncomputable def hPolyPart (q h₁ h₂ u₀ z : K) (P : Polynomial K) : K :=
  q ^ 5 * (h₂ * z - q * h₁ * u₀) * (u₀ * z - h₁) * P.eval (z / q) /
    (h₁ * z ^ 2 * (z ^ 2 - q * h₁) * (z ^ 2 - q ^ 2 * h₁) * (u₀ * z - q * h₂)) -
  z ^ 5 * (u₀ * z - h₂) * (z - q * u₀) * P.eval (h₁ / z) /
    (h₁ ^ 3 * (z ^ 2 - q * h₁) * (z ^ 2 - h₁) * (h₂ * z - h₁ * u₀)) -
  u₀ ^ 5 * P.eval (h₂ / u₀) * (z - q * u₀) * (u₀ * z - h₁) /
    (h₁ * h₂ ^ 2 * (h₂ - u₀ ^ 2) * (h₂ * z - h₁ * u₀) * (u₀ * z - q * h₂))

private noncomputable def t12PolyPart (q s₁ u₀ z : K) (P : Polynomial K) : K :=
  z * (s₁ - q * u₀) * P.eval s₁ / (2 * s₁ ^ 5 * (z - s₁) * (z - q * s₁)) +
  z * (s₁ + q * u₀) * P.eval (-s₁) / (2 * s₁ ^ 5 * (z + s₁) * (z + q * s₁))

private noncomputable def t3Const (h₁ h₂ u₀ : K) (P : Polynomial K) : K :=
  -u₀ ^ 5 * P.eval (h₂ / u₀) / (h₁ * h₂ ^ 3 * (h₂ - u₀ ^ 2))

private noncomputable def hResidual (q s₁ h₂ u₀ z : K) (P : Polynomial K) : K :=
  hPolyPart q (s₁ ^ 2) h₂ u₀ z P - t12PolyPart q s₁ u₀ z P - t3Const (s₁ ^ 2) h₂ u₀ P

private lemma hResidual_add (q s₁ h₂ u₀ z : K) (P₁ P₂ : Polynomial K) :
    hResidual q s₁ h₂ u₀ z (P₁ + P₂) =
      hResidual q s₁ h₂ u₀ z P₁ + hResidual q s₁ h₂ u₀ z P₂ := by
  simp only [hResidual, hPolyPart, t12PolyPart, t3Const, Polynomial.eval_add]
  ring

private lemma hResidual_C_mul (q s₁ h₂ u₀ z a : K) (P : Polynomial K) :
    hResidual q s₁ h₂ u₀ z (Polynomial.C a * P) = a * hResidual q s₁ h₂ u₀ z P := by
  simp only [hResidual, hPolyPart, t12PolyPart, t3Const, Polynomial.eval_mul, Polynomial.eval_C]
  ring

private lemma sub_add_ne_of_sq_sub_ne {z s₁ q h₂ u₀ : K}
    (hzh₁ : z ^ 2 - s₁ ^ 2 ≠ 0) (hzq₂h₁ : z ^ 2 - q ^ 2 * s₁ ^ 2 ≠ 0)
    (hu₀zqh₂ : u₀ * z - q * h₂ ≠ 0) (hh₂zh₁u₀ : h₂ * z - s₁ ^ 2 * u₀ ≠ 0) :
    z - s₁ ≠ 0 ∧ z + s₁ ≠ 0 ∧ z - q * s₁ ≠ 0 ∧ z + q * s₁ ≠ 0 ∧
      z * u₀ - q * h₂ ≠ 0 ∧ z * h₂ - s₁ ^ 2 * u₀ ≠ 0 :=
  ⟨fun h ↦ hzh₁ (by linear_combination (z + s₁) * h),
   fun h ↦ hzh₁ (by linear_combination (z - s₁) * h),
   fun h ↦ hzq₂h₁ (by linear_combination (z + q * s₁) * h),
   fun h ↦ hzq₂h₁ (by linear_combination (z - q * s₁) * h),
   by rwa [mul_comm],
   by rwa [mul_comm]⟩

private lemma hResidual_X_pow_three {q s₁ h₂ u₀ z : K} (hTwo : (2 : K) ≠ 0)
    (hs₁ : s₁ ≠ 0) (hh₂ : h₂ ≠ 0) (hzqh₁ : z ^ 2 - q * s₁ ^ 2 ≠ 0)
    (hzq₂h₁ : z ^ 2 - q ^ 2 * s₁ ^ 2 ≠ 0) (hzh₁ : z ^ 2 - s₁ ^ 2 ≠ 0)
    (hh₂u₀ : h₂ - u₀ ^ 2 ≠ 0) (hu₀zqh₂ : u₀ * z - q * h₂ ≠ 0)
    (hh₂zh₁u₀ : h₂ * z - s₁ ^ 2 * u₀ ≠ 0) :
    hResidual q s₁ h₂ u₀ z (Polynomial.X ^ 3) = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sub_add_ne_of_sq_sub_ne hzh₁ hzq₂h₁ hu₀zqh₂ hh₂zh₁u₀
  simp only [hResidual, hPolyPart, t12PolyPart, t3Const, Polynomial.eval_pow, Polynomial.eval_X,
    div_pow]
  field_simp; ring

private lemma hResidual_X_pow_four {q s₁ h₂ u₀ z : K} (hTwo : (2 : K) ≠ 0)
    (hs₁ : s₁ ≠ 0) (hzqh₁ : z ^ 2 - q * s₁ ^ 2 ≠ 0)
    (hzq₂h₁ : z ^ 2 - q ^ 2 * s₁ ^ 2 ≠ 0) (hzh₁ : z ^ 2 - s₁ ^ 2 ≠ 0)
    (hh₂u₀ : h₂ - u₀ ^ 2 ≠ 0) (hu₀zqh₂ : u₀ * z - q * h₂ ≠ 0)
    (hh₂zh₁u₀ : h₂ * z - s₁ ^ 2 * u₀ ≠ 0) :
    hResidual q s₁ h₂ u₀ z (Polynomial.X ^ 4) = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sub_add_ne_of_sq_sub_ne hzh₁ hzq₂h₁ hu₀zqh₂ hh₂zh₁u₀
  simp only [hResidual, hPolyPart, t12PolyPart, t3Const, Polynomial.eval_pow, Polynomial.eval_X,
    div_pow]
  field_simp; ring

private lemma hResidual_X_pow_two {q s₁ h₂ u₀ z : K} (hTwo : (2 : K) ≠ 0)
    (hs₁ : s₁ ≠ 0) (hh₂ : h₂ ≠ 0) (hz : z ≠ 0)
    (hzqh₁ : z ^ 2 - q * s₁ ^ 2 ≠ 0) (hzq₂h₁ : z ^ 2 - q ^ 2 * s₁ ^ 2 ≠ 0)
    (hzh₁ : z ^ 2 - s₁ ^ 2 ≠ 0) (hh₂u₀ : h₂ - u₀ ^ 2 ≠ 0)
    (hu₀zqh₂ : u₀ * z - q * h₂ ≠ 0) (hh₂zh₁u₀ : h₂ * z - s₁ ^ 2 * u₀ ≠ 0) :
    hResidual q s₁ h₂ u₀ z (Polynomial.X ^ 2) = -u₀ / (s₁ ^ 2 * h₂) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sub_add_ne_of_sq_sub_ne hzh₁ hzq₂h₁ hu₀zqh₂ hh₂zh₁u₀
  simp only [hResidual, hPolyPart, t12PolyPart, t3Const, Polynomial.eval_pow, Polynomial.eval_X,
    div_pow]
  field_simp; ring

private lemma hResidual_X_pow_five {q s₁ h₂ u₀ z : K} (hTwo : (2 : K) ≠ 0)
    (hq : q ≠ 0) (hs₁ : s₁ ≠ 0) (hu₀ : u₀ ≠ 0) (hz : z ≠ 0)
    (hzqh₁ : z ^ 2 - q * s₁ ^ 2 ≠ 0) (hzq₂h₁ : z ^ 2 - q ^ 2 * s₁ ^ 2 ≠ 0)
    (hzh₁ : z ^ 2 - s₁ ^ 2 ≠ 0) (hh₂u₀ : h₂ - u₀ ^ 2 ≠ 0)
    (hu₀zqh₂ : u₀ * z - q * h₂ ≠ 0) (hh₂zh₁u₀ : h₂ * z - s₁ ^ 2 * u₀ ≠ 0) :
    hResidual q s₁ h₂ u₀ z (Polynomial.X ^ 5) = h₂ / s₁ ^ 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sub_add_ne_of_sq_sub_ne hzh₁ hzq₂h₁ hu₀zqh₂ hh₂zh₁u₀
  simp only [hResidual, hPolyPart, t12PolyPart, t3Const, Polynomial.eval_pow, Polynomial.eval_X,
    div_pow]
  field_simp; ring

private lemma hResidual_X {q s₁ h₂ u₀ z : K} (hTwo : (2 : K) ≠ 0)
    (hq : q ≠ 0) (hs₁ : s₁ ≠ 0) (hh₂ : h₂ ≠ 0) (hz : z ≠ 0)
    (hzqh₁ : z ^ 2 - q * s₁ ^ 2 ≠ 0) (hzq₂h₁ : z ^ 2 - q ^ 2 * s₁ ^ 2 ≠ 0)
    (hzh₁ : z ^ 2 - s₁ ^ 2 ≠ 0) (hh₂u₀ : h₂ - u₀ ^ 2 ≠ 0)
    (hu₀zqh₂ : u₀ * z - q * h₂ ≠ 0) (hh₂zh₁u₀ : h₂ * z - s₁ ^ 2 * u₀ ≠ 0) :
    hResidual q s₁ h₂ u₀ z Polynomial.X =
      -(z / (q * s₁ ^ 2) + z⁻¹) * q * u₀ / (s₁ ^ 2 * h₂) +
      (1 / s₁ ^ 4 + q * u₀ ^ 2 / (s₁ ^ 4 * h₂) - u₀ ^ 2 / (s₁ ^ 2 * h₂ ^ 2)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sub_add_ne_of_sq_sub_ne hzh₁ hzq₂h₁ hu₀zqh₂ hh₂zh₁u₀
  simp only [hResidual, hPolyPart, t12PolyPart, t3Const, Polynomial.eval_X, inv_eq_one_div]
  field_simp; ring

private lemma hResidual_X_pow_six {q s₁ h₂ u₀ z : K} (hTwo : (2 : K) ≠ 0)
    (hq : q ≠ 0) (hs₁ : s₁ ≠ 0) (hu₀ : u₀ ≠ 0) (hz : z ≠ 0)
    (hzqh₁ : z ^ 2 - q * s₁ ^ 2 ≠ 0) (hzq₂h₁ : z ^ 2 - q ^ 2 * s₁ ^ 2 ≠ 0)
    (hzh₁ : z ^ 2 - s₁ ^ 2 ≠ 0) (hh₂u₀ : h₂ - u₀ ^ 2 ≠ 0)
    (hu₀zqh₂ : u₀ * z - q * h₂ ≠ 0) (hh₂zh₁u₀ : h₂ * z - s₁ ^ 2 * u₀ ≠ 0) :
    hResidual q s₁ h₂ u₀ z (Polynomial.X ^ 6) =
      (z / (q * s₁ ^ 2) + z⁻¹) * h₂ + (-u₀ - h₂ / (q * u₀) + h₂ ^ 2 / (s₁ ^ 2 * u₀)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sub_add_ne_of_sq_sub_ne hzh₁ hzq₂h₁ hu₀zqh₂ hh₂zh₁u₀
  simp only [hResidual, hPolyPart, t12PolyPart, t3Const, Polynomial.eval_pow, Polynomial.eval_X,
    div_pow, inv_eq_one_div]
  field_simp; ring

private lemma hResidual_X_pow_seven_add_C {q s₁ h₂ u₀ z : K} (hTwo : (2 : K) ≠ 0)
    (hq : q ≠ 0) (hs₁ : s₁ ≠ 0) (hh₂ : h₂ ≠ 0) (hu₀ : u₀ ≠ 0) (hz : z ≠ 0)
    (hzqh₁ : z ^ 2 - q * s₁ ^ 2 ≠ 0) (hzq₂h₁ : z ^ 2 - q ^ 2 * s₁ ^ 2 ≠ 0)
    (hzh₁ : z ^ 2 - s₁ ^ 2 ≠ 0) (hh₂u₀ : h₂ - u₀ ^ 2 ≠ 0)
    (hu₀zqh₂ : u₀ * z - q * h₂ ≠ 0) (hh₂zh₁u₀ : h₂ * z - s₁ ^ 2 * u₀ ≠ 0) :
    hResidual q s₁ h₂ u₀ z (Polynomial.X ^ 7 + Polynomial.C (-s₁ ^ 4 * h₂ ^ 2 / (q * u₀))) =
      s₁ ^ 2 * h₂ * (q + 1) * (z ^ 2 / (q * s₁ ^ 2) ^ 2 + z⁻¹ ^ 2) -
        (z / (q * s₁ ^ 2) + z⁻¹) * h₂ * (q * u₀ + s₁ ^ 2 / (q * u₀)) +
        ((s₁ ^ 2 + h₂) / q - h₂ ^ 2 / (q * u₀ ^ 2) + h₂ ^ 3 / (s₁ ^ 2 * u₀ ^ 2) +
          h₂ ^ 2 / s₁ ^ 2 + h₂ - u₀ ^ 2 + s₁ ^ 2 * u₀ ^ 2 / (q * h₂)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sub_add_ne_of_sq_sub_ne hzh₁ hzq₂h₁ hu₀zqh₂ hh₂zh₁u₀
  simp only [hResidual, hPolyPart, t12PolyPart, t3Const, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, div_pow, inv_eq_one_div]
  field_simp; ring

/-- Partial-fraction identity $H(z) = H_{\mathrm{rhs}}(z) + C$ with $C$ independent of $z$. -/
theorem coeffH_eq_rhs_add_constC {q h₁ h₁Half h₂ : K} {u : Fin 8 → K} {z : K}
    (hTwo : (2 : K) ≠ 0) (hh₁ : h₁ = h₁Half ^ 2) (hq : q ≠ 0) (hh₁_ne : h₁ ≠ 0)
    (hh₂ : h₂ ≠ 0) (hu : ∀ i : Fin 8, u i ≠ 0) (hRel : h₁ ^ 2 * h₂ ^ 2 = q * ∏ i : Fin 8, u i)
    (hz : z ≠ 0) (hzqh₁ : z ^ 2 - q * h₁ ≠ 0) (hzq₂h₁ : z ^ 2 - q ^ 2 * h₁ ≠ 0)
    (hzh₁ : z ^ 2 - h₁ ≠ 0) (hh₂u₀ : h₂ - u 0 ^ 2 ≠ 0) (hu₀zqh₂ : u 0 * z - q * h₂ ≠ 0)
    (hh₂zh₁u₀ : h₂ * z - h₁ * u 0 ≠ 0) :
    coeffH q h₁ h₂ u z = coeffHRhs q h₁Half h₂ u z + constC q h₁ h₂ u := by
  subst hh₁
  have hs₁ : h₁Half ≠ 0 := fun h ↦ hh₁_ne (by simp [h])
  have hu₀ : u 0 ≠ 0 := hu 0
  have hprod7 : ∏ i : Fin 7, u i.succ = h₁Half ^ 4 * h₂ ^ 2 / (q * u 0) := by
    have hsplit : ∏ i : Fin 8, u i = u 0 * ∏ i : Fin 7, u i.succ := Fin.prod_univ_succ u
    rw [hsplit] at hRel
    refine eq_div_of_mul_eq (mul_ne_zero hq hu₀) ?_
    linear_combination -hRel
  have ha0 : (polyU7Poly u).coeff 0 = -h₁Half ^ 4 * h₂ ^ 2 / (q * u 0) := by
    rw [coeff_zero_polyU7Poly, hprod7]; ring
  have hQ_decomp : polyU7Poly u =
      (Polynomial.X ^ 7 + Polynomial.C (-h₁Half ^ 4 * h₂ ^ 2 / (q * u 0))) +
        Polynomial.C ((polyU7Poly u).coeff 1) * Polynomial.X +
        Polynomial.C ((polyU7Poly u).coeff 2) * Polynomial.X ^ 2 +
        Polynomial.C ((polyU7Poly u).coeff 3) * Polynomial.X ^ 3 +
        Polynomial.C ((polyU7Poly u).coeff 4) * Polynomial.X ^ 4 +
        Polynomial.C ((polyU7Poly u).coeff 5) * Polynomial.X ^ 5 +
        Polynomial.C ((polyU7Poly u).coeff 6) * Polynomial.X ^ 6 := by
    have hsum := Polynomial.as_sum_range_C_mul_X_pow' (polyU7Poly u)
      (Nat.lt_succ_of_le (natDegree_polyU7Poly u).le)
    conv_lhs => rw [hsum]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      mul_one, pow_one, ha0, coeff_seven_polyU7Poly, map_one, one_mul]
    ring
  have hres_Q := congrArg (hResidual q h₁Half h₂ (u 0) z) hQ_decomp
  rw [hResidual_add, hResidual_add, hResidual_add, hResidual_add, hResidual_add,
    hResidual_add] at hres_Q
  simp only [hResidual_C_mul] at hres_Q
  rw [hResidual_X_pow_seven_add_C hTwo hq hs₁ hh₂ hu₀ hz hzqh₁ hzq₂h₁ hzh₁ hh₂u₀ hu₀zqh₂
      hh₂zh₁u₀,
    hResidual_X hTwo hq hs₁ hh₂ hz hzqh₁ hzq₂h₁ hzh₁ hh₂u₀ hu₀zqh₂ hh₂zh₁u₀,
    hResidual_X_pow_two hTwo hs₁ hh₂ hz hzqh₁ hzq₂h₁ hzh₁ hh₂u₀ hu₀zqh₂ hh₂zh₁u₀,
    hResidual_X_pow_three hTwo hs₁ hh₂ hzqh₁ hzq₂h₁ hzh₁ hh₂u₀ hu₀zqh₂ hh₂zh₁u₀,
    hResidual_X_pow_four hTwo hs₁ hzqh₁ hzq₂h₁ hzh₁ hh₂u₀ hu₀zqh₂ hh₂zh₁u₀,
    hResidual_X_pow_five hTwo hq hs₁ hu₀ hz hzqh₁ hzq₂h₁ hzh₁ hh₂u₀ hu₀zqh₂ hh₂zh₁u₀,
    hResidual_X_pow_six hTwo hq hs₁ hu₀ hz hzqh₁ hzq₂h₁ hzh₁ hh₂u₀ hu₀zqh₂ hh₂zh₁u₀] at hres_Q
  have hLH : hResidual q h₁Half h₂ (u 0) z (polyU7Poly u) =
      coeffH q (h₁Half ^ 2) h₂ u z - coeffHRhs q h₁Half h₂ u z -
        (-u 0 ^ 5 * polyU7 u (h₂ / u 0) / (h₁Half ^ 2 * h₂ ^ 3 * (h₂ - u 0 ^ 2))) +
        h₁Half ^ 2 * h₂ * (q + 1) * (z ^ 2 / (q * h₁Half ^ 2) ^ 2 + z⁻¹ ^ 2) -
        (z / (q * h₁Half ^ 2) + z⁻¹) * h₂ *
          (q * u 0 + ∑ j : Fin 7, u j.succ + h₁Half ^ 2 / (q * u 0) +
            ∑ j : Fin 7, h₁Half ^ 2 / u j.succ) := by
    have hevalNeg : ∏ j : Fin 7, (h₁Half + u j.succ) = -(polyU7Poly u).eval (-h₁Half) := by
      rw [polyU7Poly_def, Polynomial.eval_prod]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have h7 : ∀ j : Fin 7, h₁Half + u j.succ = -(-h₁Half - u j.succ) := fun j ↦ by ring
      simp_rw [h7, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
      norm_num
    have hevalPos : ∏ j : Fin 7, (h₁Half - u j.succ) = (polyU7Poly u).eval h₁Half := by
      rw [eval_polyU7Poly, polyU7_def]
    simp only [hResidual, hPolyPart, t12PolyPart, t3Const, coeffH_def, coeffHRhs_def,
      hevalPos, hevalNeg, eval_polyU7Poly]
    ring
  have ha1 : (polyU7Poly u).coeff 1 =
      (h₁Half ^ 4 * h₂ ^ 2 / (q * u 0)) * ∑ j : Fin 7, (u j.succ)⁻¹ := by
    rw [coeff_one_polyU7Poly u (fun i ↦ hu i.succ), hprod7]
  have ha6 : (polyU7Poly u).coeff 6 = -∑ j : Fin 7, u j.succ := coeff_six_polyU7Poly u
  have hsum_inv : ((polyU7Poly u).coeff 1) * (-(z / (q * h₁Half ^ 2) + z⁻¹) * q * u 0 /
      (h₁Half ^ 2 * h₂)) =
      -(z / (q * h₁Half ^ 2) + z⁻¹) * h₂ * ∑ j : Fin 7, h₁Half ^ 2 / u j.succ := by
    have hterm : ∑ j : Fin 7, h₁Half ^ 2 / u j.succ = h₁Half ^ 2 * ∑ j : Fin 7, (u j.succ)⁻¹ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [ha1, hterm]
    field_simp [hq, hs₁, hh₂, hu₀]
  have hsum_u : (polyU7Poly u).coeff 6 * ((z / (q * h₁Half ^ 2) + z⁻¹) * h₂) =
      -(z / (q * h₁Half ^ 2) + z⁻¹) * h₂ * ∑ j : Fin 7, u j.succ := by
    rw [ha6]; ring
  rw [hLH] at hres_Q
  rw [constC_def]
  linear_combination hres_Q + hsum_inv + hsum_u

end Field

end Papers.arxiv_2110_13860.E8

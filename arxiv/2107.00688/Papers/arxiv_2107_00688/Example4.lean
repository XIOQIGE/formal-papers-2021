module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Alberto Grünbaum, "Commuting integral and
   differential operators and the master symmetries of the Korteweg–de Vries equation",
   arXiv:2107.00688, https://arxiv.org/abs/2107.00688, DOI:
   https://doi.org/10.1088/1361-6420/ac11c6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2107_00688.BesselModule
public import Papers.arxiv_2107_00688.Example4Algebra
public import Papers.arxiv_2107_00688.Example4Kernel
public import Papers.arxiv_2107_00688.IntegralOperatorBridge
public import Papers.arxiv_2107_00688.OperatorAlgebra
public import Papers.arxiv_2107_00688.SlepianPolyComm
public import Papers.arxiv_2107_00688.ThetaPotentials

import PaperLib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2107_00688.Example4Comm
import Papers.arxiv_2107_00688.Example4CommEngine
import Papers.arxiv_2107_00688.Example4Nice

/-!
# Section 5.4 (Example 4): Order-14 Commuting Operator and `\eqref{nice4}` Note

Formalization of the main theorems of Section 5.4 (`\eqref{fourthDarboux}`–`\eqref{nice4}`,
`main.tex` L1389–1495) of `arXiv:2107.00688` (building on `Example4Algebra`, `Example4Kernel`,
`Example4Nice`, and `Example4Comm`):
1. Order-14 divergence operator `ex4DivOp` (`\eqref{ooppe4}`, `m = 7`, `a₇ = 1`, even Laurent
   coefficients `a_k` of degree `14 - 2k`) and its repaired polynomial representation
   `ex4NiceDiffOp` in odd Slepian operators `𝔸₁, 𝔸₃, 𝔸₅` (noting L1494's typo `\eqref{nice3}`).
2. Pointwise equivalence `ex4DivOp_eq_ex4NiceDiffOp`, pointwise kernel symmetry, `L²([-G, G], dz)`
   commutation (`ex4_commutes`, `ex4_niceDiffOp_commutes`), and `ex4_hypotheses_inhabited`.
3. Case-1 printed-formula disproof (`ex4_literal_u7_false_on_Ioo`, `ex4_literal_u7_false`) for
   `main.tex` L1463 (`u₇ 𝔸₃ + u₇ 𝔸₁ + u₇ I` in place of `u₇ 𝔸₃ + u₈ 𝔸₁ + u₉ I`).

## Main declarations

* `Papers.arxiv_2107_00688.ex4DivCoeffs`, `ex4DivCoeffs_def`, `ex4DivCoeffs_apply`,
  `ex4DivCoeffs_seven`, `ex4DivCoeffs_even`, `ex4DivOp`, `ex4DivOp_def`, `ex4DivOp_apply`.
* `ex4BaseDiffOp`, `ex4BaseDiffOp_def`, `ex4BaseDiffOp_apply`,
  `ex4NiceDiffOp`, `ex4NiceDiffOp_def`, `ex4NiceDiffOp_apply`, `ex4DivOp_eq_ex4NiceDiffOp`,
  `ex4_commutes`, `ex4_niceDiffOp_commutes`, `ex4_hypotheses_inhabited`.
* `ex4LiteralOp`, `ex4LiteralOp_def`, `ex4LiteralOp_apply`, `ex4_literal_u7_false_on_Ioo`,
  `ex4_literal_u7_false`.

## Source correspondence

* Section 5.4 (`\eqref{fourthDarboux}`–`\eqref{nice4}`, `main.tex` lines 1389–1495) of
  `main.tex` (`arXiv:2107.00688`).

## Formalization notes

* `main.tex` L1463: literal `u₇ 𝔸₃ + u₇ 𝔸₁ + u₇ I` repeats `u₇` in place of `u₇, u₈, u₉`.
* `main.tex` L1494: prints `\eqref{nice3}` in place of `\eqref{nice4}`.
-/

public section

namespace Papers.arxiv_2107_00688

open MeasureTheory Set Filter
open scoped Topology ContDiff Interval

/-! ### 1. Divergence-Form Operator `\eqref{ooppe4}` and Repaired `\eqref{nice4}` -/

/-- Exact rational-coefficient even Laurent polynomial coefficients `a_k(z)` (`k = 0..7`) of
the order-14 divergence-form commuting differential operator `\eqref{ooppe4}`. -/
noncomputable def ex4DivCoeffs (G T t₃ t₄ : ℂ) (k : ℕ) (t : ℝ) : ℂ :=
  ((225 : ℂ) * (4 : ℂ) ^ (7 - k))⁻¹ *
    LPoly.eval G T t₃ t₄ (t : ℂ) (ex4DivLPolys.getD k LPoly.zero)

theorem ex4DivCoeffs_def (G T t₃ t₄ : ℂ) (k : ℕ) :
    ex4DivCoeffs G T t₃ t₄ k = fun t : ℝ ↦
      ((225 : ℂ) * (4 : ℂ) ^ (7 - k))⁻¹ *
        LPoly.eval G T t₃ t₄ (t : ℂ) (ex4DivLPolys.getD k LPoly.zero) := by
  ext t; simp [ex4DivCoeffs]

@[simp]
theorem ex4DivCoeffs_apply (G T t₃ t₄ : ℂ) (k : ℕ) (t : ℝ) :
    ex4DivCoeffs G T t₃ t₄ k t =
      ((225 : ℂ) * (4 : ℂ) ^ (7 - k))⁻¹ *
        LPoly.eval G T t₃ t₄ (t : ℂ) (ex4DivLPolys.getD k LPoly.zero) := by
  simp [ex4DivCoeffs]

private theorem lopAdd_nil (A : LOp) : LOp.add A [] = A := by cases A <;> rfl

private theorem eval_getD_lopAdd (G T p₁ p₂ z : ℂ) :
    ∀ (A B : LOp) (n : ℕ),
      LPoly.eval G T p₁ p₂ z ((LOp.add A B).getD n LPoly.zero) =
        LPoly.eval G T p₁ p₂ z (A.getD n LPoly.zero) +
          LPoly.eval G T p₁ p₂ z (B.getD n LPoly.zero)
  | [], B, n => by rw [show LOp.add [] B = B from rfl, List.getD_nil, LPoly.eval_zero, zero_add]
  | a :: t₁, [], n => by rw [lopAdd_nil, List.getD_nil, LPoly.eval_zero, add_zero]
  | a :: t₁, b :: t₂, 0 => by
    rw [show LOp.add (a :: t₁) (b :: t₂) = LPoly.add a b :: LOp.add t₁ t₂ from rfl,
      List.getD_cons_zero, List.getD_cons_zero, List.getD_cons_zero, LPoly.eval_add]
  | a :: t₁, b :: t₂, m + 1 => by
    rw [show LOp.add (a :: t₁) (b :: t₂) = LPoly.add a b :: LOp.add t₁ t₂ from rfl,
      List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
    exact eval_getD_lopAdd G T p₁ p₂ z t₁ t₂ m

private theorem eval_getD_foldl_add (G T p₁ p₂ z : ℂ) (n : ℕ) :
    ∀ (l : List LOp) (acc : LOp),
      LPoly.eval G T p₁ p₂ z ((l.foldl LOp.add acc).getD n LPoly.zero) =
        LPoly.eval G T p₁ p₂ z (acc.getD n LPoly.zero) +
          (l.map fun A ↦ LPoly.eval G T p₁ p₂ z (A.getD n LPoly.zero)).sum
  | [], acc => by simp
  | A :: ls, acc => by
    simp only [List.foldl_cons, eval_getD_foldl_add G T p₁ p₂ z n ls, eval_getD_lopAdd,
      List.map_cons, List.sum_cons]
    ring

private theorem eval_getD_dLeft_of_le (G T p₁ p₂ z : ℂ) :
    ∀ (B : LOp) (n : ℕ), 1 ≤ n → B.length ≤ n →
      LPoly.eval G T p₁ p₂ z ((LOp.dLeft B).getD n LPoly.zero) =
        LPoly.eval G T p₁ p₂ z (B.getD (n - 1) LPoly.zero)
  | [], _, _, _ => by rw [show LOp.dLeft [] = [] from rfl]; simp
  | a :: t, n, hn1, hnB => by
    rw [show LOp.dLeft (a :: t) = LOp.add [LPoly.deriv₂ a, a] (LPoly.zero :: LOp.dLeft t) from rfl,
      eval_getD_lopAdd]
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        simp only [List.length_cons] at hnB
        have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
        subst ht
        rw [show ([LPoly.deriv₂ a, a] : LOp).getD 1 LPoly.zero = a from rfl,
          show (LPoly.zero :: LOp.dLeft ([] : LOp)).getD 1 LPoly.zero = LPoly.zero from rfl,
          LPoly.eval_zero, add_zero]
        rfl
      | succ k =>
        have hnil : ([LPoly.deriv₂ a, a] : LOp).getD (k + 2) LPoly.zero = LPoly.zero := by
          simp [List.getD_eq_getElem?_getD]
        rw [hnil, LPoly.eval_zero, zero_add]
        simp only [List.getD_cons_succ, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
        exact eval_getD_dLeft_of_le G T p₁ p₂ z t (k + 1) (by omega) (by simpa using hnB)

private theorem getD_smulLP (c : LPoly) :
    ∀ (B : LOp) (q : ℕ),
      (LOp.smulLP c B).getD q LPoly.zero =
        if q < B.length then LPoly.mul c (B.getD q LPoly.zero) else LPoly.zero
  | [], _ => by rw [show LOp.smulLP c [] = [] from rfl]; simp
  | a :: t, 0 => by rw [show LOp.smulLP c (a :: t) = LPoly.mul c a :: LOp.smulLP c t from rfl]; simp
  | a :: bs, q + 1 => by
    rw [show LOp.smulLP c (a :: bs) = LPoly.mul c a :: LOp.smulLP c bs from rfl]
    simpa using getD_smulLP c bs q

private theorem eval_getD_mul (G T p₁ p₂ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    ∀ (A B : LOp) (p q : ℕ), A.length ≤ p + 1 → B.length ≤ q + 1 →
      LPoly.eval G T p₁ p₂ z ((LOp.mul A B).getD (p + q) LPoly.zero) =
        LPoly.eval G T p₁ p₂ z (A.getD p LPoly.zero) *
          LPoly.eval G T p₁ p₂ z (B.getD q LPoly.zero)
  | [], _, _, _, _, _ => by
    rw [show LOp.mul [] _ = [] from rfl]; simp [LPoly.eval_zero]
  | a :: t, B, 0, q, hp, hq => by
    have ht : t = [] := List.length_eq_zero_iff.mp (by simpa using hp)
    subst ht
    have hmul : LOp.mul [a] B = LOp.smulLP a B := lopAdd_nil _
    rw [hmul, Nat.zero_add, getD_smulLP, List.getD_cons_zero]
    split_ifs with hlt
    · exact LPoly.eval_mul G T p₁ p₂ z hz a (B.getD q LPoly.zero)
    · have hget : B.getD q LPoly.zero = LPoly.zero := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
      rw [hget, LPoly.eval_zero, mul_zero]
  | a :: t, B, p + 1, q, hp, hq => by
    rw [show LOp.mul (a :: t) B = LOp.add (LOp.smulLP a B) (LOp.mul t (LOp.dLeft B)) from rfl,
      eval_getD_lopAdd]
    have hsm : (LOp.smulLP a B).getD (p + 1 + q) LPoly.zero = LPoly.zero := by
      rw [getD_smulLP, ite_eq_right_iff.mpr fun hlt ↦ by omega]
    rw [hsm, LPoly.eval_zero, zero_add, show p + 1 + q = p + (q + 1) by omega]
    have ih := eval_getD_mul G T p₁ p₂ hz t (LOp.dLeft B) p (q + 1) (by simpa using hp)
      ((LOp.length_dLeft B).trans (by omega))
    rw [ih, eval_getD_dLeft_of_le G T p₁ p₂ z B (q + 1) (by omega) hq, Nat.add_sub_cancel]
    rfl

private theorem eval_getD_dPow (G T p₁ p₂ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    ∀ k : ℕ, LPoly.eval G T p₁ p₂ z ((LOp.dPow k).getD k LPoly.zero) = 1
  | 0 => by rw [show LOp.dPow 0 = [LPoly.term 0 1] from rfl]; simp [LPoly.eval_term]
  | k + 1 => by
    rw [show LOp.dPow (k + 1) = LOp.dLeft (LOp.dPow k) from rfl,
      eval_getD_dLeft_of_le G T p₁ p₂ z (LOp.dPow k) (k + 1) (by omega) (LOp.length_dPow k),
      Nat.add_sub_cancel]
    exact eval_getD_dPow G T p₁ p₂ hz k

private theorem list_forall_mono {α : Type*} {P Q : α → Prop} (h : ∀ x, P x → Q x) :
    ∀ {l : List α}, l.Forall P → l.Forall Q
  | [], _ => by simp
  | x :: xs, hp => by
    rw [List.forall_cons] at hp ⊢
    exact ⟨h x hp.1, list_forall_mono h hp.2⟩

private theorem lpoly_eval_const_z (G T t₃ t₄ z₁ z₂ : ℂ) :
    ∀ a : LPoly, a.Forall (fun p ↦ p.1.zExp = 0) →
      LPoly.eval G T t₃ t₄ z₁ a = LPoly.eval G T t₃ t₄ z₂ a
  | [], _ => by simp
  | (k, c) :: xs, h => by
    rw [List.forall_cons] at h
    dsimp only at h
    simp only [LPoly.eval_cons, LKey.eval_apply, h.1, zpow_zero, one_mul,
      lpoly_eval_const_z G T t₃ t₄ z₁ z₂ xs h.2]

theorem ex4DivCoeffs_seven (G T t₃ t₄ : ℂ) (t : ℝ) : ex4DivCoeffs G T t₃ t₄ 7 t = 1 := by
  let s : ℝ := ‖G‖ + 2
  have hs_pos : 0 < s := by positivity
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_ne
  have hg_ne : (s : ℂ) ^ 2 - G ^ 2 ≠ 0 := by
    intro h0
    have heq : (s : ℂ) ^ 2 = G ^ 2 := sub_eq_zero.mp h0
    have hn := congrArg (‖·‖) heq
    simp only [norm_pow, Complex.norm_real, Real.norm_of_nonneg hs_pos.le] at hn
    have hlt : ‖G‖ < s := by dsimp only [s]; linarith
    nlinarith [norm_nonneg G]
  have hL : LPoly.eval G T t₃ t₄ (s : ℂ) ((LOp.divOpScaled ex4DivLPolys).getD 14 LPoly.zero) =
      ((s : ℂ) ^ 2 - G ^ 2) ^ 7 *
        LPoly.eval G T t₃ t₄ (s : ℂ) (ex4DivLPolys.getD 7 LPoly.zero) := by
    rw [show LOp.divOpScaled ex4DivLPolys =
      (ex4DivLPolys.mapIdx fun k ak ↦ LOp.divTermScaled k ak).foldl LOp.add [] from rfl,
      eval_getD_foldl_add]
    simp only [List.getD_nil, LPoly.eval_zero, zero_add]
    have hmap : ((ex4DivLPolys.mapIdx fun k ak ↦ LOp.divTermScaled k ak).map fun A ↦
          LPoly.eval G T t₃ t₄ (s : ℂ) (A.getD 14 LPoly.zero)).sum =
        LPoly.eval G T t₃ t₄ (s : ℂ)
          ((LOp.divTermScaled 7 (ex4DivLPolys.getD 7 LPoly.zero)).getD 14 LPoly.zero) := by
      have heqs : (ex4DivLPolys.mapIdx fun k ak ↦ LOp.divTermScaled k ak) =
          [LOp.divTermScaled 0 (ex4DivLPolys.getD 0 LPoly.zero),
           LOp.divTermScaled 1 (ex4DivLPolys.getD 1 LPoly.zero),
           LOp.divTermScaled 2 (ex4DivLPolys.getD 2 LPoly.zero),
           LOp.divTermScaled 3 (ex4DivLPolys.getD 3 LPoly.zero),
           LOp.divTermScaled 4 (ex4DivLPolys.getD 4 LPoly.zero),
           LOp.divTermScaled 5 (ex4DivLPolys.getD 5 LPoly.zero),
           LOp.divTermScaled 6 (ex4DivLPolys.getD 6 LPoly.zero),
           LOp.divTermScaled 7 (ex4DivLPolys.getD 7 LPoly.zero)] := by
        rw [ex4DivLPolys_def]; rfl
      have hshort : ∀ (k : ℕ) (hk : k ≤ 6) (ak : LPoly),
          (LOp.divTermScaled k ak).getD 14 LPoly.zero = LPoly.zero := by
        intro k hk ak
        have h1 : (LOp.mul [LPoly.mul (LOp.gpow k) ak] (LOp.dPow k)).length ≤ k + 1 := by
          rw [show LOp.mul [LPoly.mul (LOp.gpow k) ak] (LOp.dPow k) =
            LOp.smulLP (LPoly.mul (LOp.gpow k) ak) (LOp.dPow k) from lopAdd_nil _,
            LOp.length_smulLP]
          exact LOp.length_dPow k
        have hlen : (LOp.divTermScaled k ak).length ≤ 14 := by
          rw [show LOp.divTermScaled k ak =
            LOp.mul (LOp.dPow k) (LOp.mul [LPoly.mul (LOp.gpow k) ak] (LOp.dPow k)) from rfl]
          exact (LOp.length_mul_le _ _).trans
            ((Nat.add_le_add (LOp.length_dPow k) h1).trans (by omega))
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]
      rw [heqs]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        hshort 0 (by omega), hshort 1 (by omega), hshort 2 (by omega), hshort 3 (by omega),
        hshort 4 (by omega), hshort 5 (by omega), hshort 6 (by omega), LPoly.eval_zero, zero_add]
    rw [hmap, show LOp.divTermScaled 7 (ex4DivLPolys.getD 7 LPoly.zero) =
      LOp.mul (LOp.dPow 7)
        (LOp.mul [LPoly.mul (LOp.gpow 7) (ex4DivLPolys.getD 7 LPoly.zero)] (LOp.dPow 7)) from rfl]
    have hmul1 : (LOp.mul [LPoly.mul (LOp.gpow 7) (ex4DivLPolys.getD 7 LPoly.zero)]
        (LOp.dPow 7)).length ≤ 8 := by
      rw [show LOp.mul [LPoly.mul (LOp.gpow 7) (ex4DivLPolys.getD 7 LPoly.zero)] (LOp.dPow 7) =
        LOp.smulLP (LPoly.mul (LOp.gpow 7) (ex4DivLPolys.getD 7 LPoly.zero)) (LOp.dPow 7) from
          lopAdd_nil _, LOp.length_smulLP]
      exact LOp.length_dPow 7
    rw [show (14 : ℕ) = 7 + 7 by omega,
      eval_getD_mul G T t₃ t₄ hsC _ _ 7 7 (LOp.length_dPow 7) hmul1,
      eval_getD_dPow G T t₃ t₄ hsC 7, one_mul,
      show (7 : ℕ) = 0 + 7 by omega,
      eval_getD_mul G T t₃ t₄ hsC _ _ 0 7 (by simp) (LOp.length_dPow 7),
      List.getD_cons_zero, eval_getD_dPow G T t₃ t₄ hsC 7, mul_one,
      LPoly.eval_mul _ _ _ _ _ hsC, LOp.eval_gpow G T t₃ t₄ hs_ne 7]
  have hres14 : ex4DivRes.getD 14 LPoly.zero =
      [(⟨0, ⟨14, 0, 0, 0⟩⟩, -225), (⟨2, ⟨12, 0, 0, 0⟩⟩, 1575),
       (⟨4, ⟨10, 0, 0, 0⟩⟩, -4725), (⟨6, ⟨8, 0, 0, 0⟩⟩, 7875),
       (⟨8, ⟨6, 0, 0, 0⟩⟩, -7875), (⟨10, ⟨4, 0, 0, 0⟩⟩, 4725),
       (⟨12, ⟨2, 0, 0, 0⟩⟩, -1575), (⟨14, ⟨0, 0, 0, 0⟩⟩, 225)] := rfl
  have hR : LPoly.eval G T t₃ t₄ (s : ℂ) (ex4DivRes.getD 14 LPoly.zero) =
      225 * ((s : ℂ) ^ 2 - G ^ 2) ^ 7 := by
    rw [hres14]
    simp only [LPoly.eval_cons, LPoly.eval_nil, LKey.eval_apply, Mono4.eval_apply, zpow_ofNat]
    ring
  have hEq := congrArg (fun op : LOp ↦ LPoly.eval G T t₃ t₄ (s : ℂ) (op.getD 14 LPoly.zero))
    ex4_divOpScaled_eq_res
  rw [hL, hR] at hEq
  have hval_s : LPoly.eval G T t₃ t₄ (s : ℂ) (ex4DivLPolys.getD 7 LPoly.zero) = 225 :=
    mul_left_cancel₀ (pow_ne_zero 7 hg_ne) (by linear_combination hEq)
  have hdeg := (ex4DivLPolys_laurent_degree (G := (1 : ℂ)) (T := (1 : ℂ))
    one_ne_zero one_ne_zero 7 le_rfl).1
  have hz0 : (ex4DivLPolys.getD 7 LPoly.zero).Forall (fun p ↦ p.1.zExp = 0) :=
    list_forall_mono (fun _ hp ↦ by omega) hdeg
  rw [ex4DivCoeffs_apply, Nat.sub_self, pow_zero, mul_one,
    lpoly_eval_const_z G T t₃ t₄ (t : ℂ) (s : ℂ) _ hz0, hval_s]
  norm_num

private theorem lpoly_eval_neg_of_even (G T t₃ t₄ z : ℂ) :
    ∀ a : LPoly, a.Forall (fun p ↦ p.1.zExp % 2 = 0) →
      LPoly.eval G T t₃ t₄ (-z) a = LPoly.eval G T t₃ t₄ z a
  | [], _ => by simp
  | (k, c) :: xs, h => by
    rw [List.forall_cons] at h
    dsimp only at h
    have ih := lpoly_eval_neg_of_even G T t₃ t₄ z xs h.2
    have hpow : (-z) ^ k.zExp = z ^ k.zExp := by
      have hk : k.zExp = 2 * (k.zExp / 2) := by omega
      rw [hk, zpow_mul, zpow_mul]
      congr 1
      have h2 : (2 : ℤ) = ((2 : ℕ) : ℤ) := rfl
      rw [h2, zpow_natCast, zpow_natCast, neg_sq]
    simp only [LPoly.eval_cons, LKey.eval_apply, hpow, ih]

theorem ex4DivCoeffs_even (G T t₃ t₄ : ℂ) (k : ℕ) (t : ℝ) :
    ex4DivCoeffs G T t₃ t₄ k (-t) = ex4DivCoeffs G T t₃ t₄ k t := by
  by_cases hk : k ≤ 7
  · simp only [ex4DivCoeffs_apply, Complex.ofReal_neg,
      lpoly_eval_neg_of_even G T t₃ t₄ (t : ℂ) _ (ex4DivLPolys_even_keys k hk)]
  · have hlen : ex4DivLPolys.length ≤ k := by rw [ex4DivLPolys_length]; omega
    simp only [ex4DivCoeffs_apply, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none hlen, Option.getD_none, LPoly.eval_zero]

private theorem ex4DivCoeffs_contDiffOn (G T t₃ t₄ : ℂ) :
    ∀ k ≤ 7, ContDiffOn ℝ ∞ (ex4DivCoeffs G T t₃ t₄ k) {0}ᶜ := by
  intro k _
  have hfun : ex4DivCoeffs G T t₃ t₄ k = fun t : ℝ ↦
      ((225 : ℂ) * (4 : ℂ) ^ (7 - k))⁻¹ *
        LPoly.eval G T t₃ t₄ (t : ℂ) (ex4DivLPolys.getD k LPoly.zero) :=
    ex4DivCoeffs_def G T t₃ t₄ k
  rw [hfun]
  exact contDiffOn_const.mul (LPoly.contDiffOn_eval G T t₃ t₄ _)

/-- Order-14 divergence-form differential operator `∑_{k=0}^7 ∂_z^k (z² - G²)^k a_k(z) ∂_z^k`. -/
noncomputable def ex4DivOp (G T t₃ t₄ : ℂ) (u : ℝ → ℂ) (z : ℝ) : ℂ :=
  LOp.divOpEval G (ex4DivCoeffs G T t₃ t₄) 7 u z

theorem ex4DivOp_def (G T t₃ t₄ : ℂ) (u : ℝ → ℂ) :
    ex4DivOp G T t₃ t₄ u = LOp.divOpEval G (ex4DivCoeffs G T t₃ t₄) 7 u := by
  ext z; simp [ex4DivOp]

@[simp]
theorem ex4DivOp_apply (G T t₃ t₄ : ℂ) (u : ℝ → ℂ) (z : ℝ) :
    ex4DivOp G T t₃ t₄ u z = LOp.divOpEval G (ex4DivCoeffs G T t₃ t₄) 7 u z := by
  simp [ex4DivOp]

/-- Shared polynomial-in-`(𝔸₁, 𝔸₃, 𝔸₅)` part of `\eqref{nice4}` up through `t₃ u₇ 𝔸₃`. -/
noncomputable def ex4BaseDiffOp (G T t₃ t₄ : ℂ) (u : ℝ → ℂ) (z : ℝ) : ℂ :=
  let A₁ := slepianDiffOp G T 1
  let A₃ := slepianDiffOp G T 3
  let A₅ := slepianDiffOp G T 5
  let w₇ : ℂ := 1; let w₆ : ℂ := -217 / 4
  let w₅ : ℂ := -7 * (1024 * G ^ 2 * T ^ 2 - 13391) / 80
  let w₄ : ℂ := (250880 * G ^ 2 * T ^ 2 - 828669) / 64
  let w₃ : ℂ := (2293760 * G ^ 4 * T ^ 4 - 84957184 * G ^ 2 * T ^ 2 + 98531631) / 1280
  let w₂ : ℂ := -(256311296 * G ^ 4 * T ^ 4 - 2840266752 * G ^ 2 * T ^ 2 + 1146597687) / 5120
  let w₁ : ℂ :=
    -(201326592 * G ^ 6 * T ^ 6 - 9345499136 * G ^ 4 * T ^ 4 +
        47209761792 * G ^ 2 * T ^ 2 - 4641918435) / 20480
  let w₀ : ℂ :=
    (1509839328 * G ^ 6 * T ^ 6 - 15368600052 * G ^ 4 * T ^ 4 +
        37470452985 * G ^ 2 * T ^ 2) / 10240
  let v₃ : ℂ := 512 * G ^ 8 / 75; let v₂ : ℂ := -3712 * G ^ 8 / 75
  let v₁ : ℂ := -32 * G ^ 8 * (256 * G ^ 2 * T ^ 2 - 195) / 75
  let v₀ : ℂ := 1856 * G ^ 10 * T ^ 2 / 5
  let u₁ : ℂ := 224 * G ^ 6 / 5; let u₂ : ℂ := -224 * G ^ 6 / 15
  let u₃ : ℂ := -672 * G ^ 6; let u₄ : ℂ := -224 * G ^ 6 / 15
  let u₅ : ℂ := -28 * G ^ 6 * (128 * G ^ 2 * T ^ 2 - 547) / 5
  let u₆ : ℂ := 28 * G ^ 6 * (128 * G ^ 2 * T ^ 2 + 381) / 15
  let u₇ : ℂ := 14 * G ^ 6 * (2944 * G ^ 2 * T ^ 2 - 1455) / 5
  w₇ * A₅^[7] u z + w₆ * A₅^[6] u z + w₅ * A₅^[5] u z + w₄ * A₅^[4] u z +
    w₃ * A₅^[3] u z + w₂ * A₅^[2] u z + w₁ * A₅ u z + w₀ * u z +
    t₃ ^ 2 * (-(7168 / 225 : ℂ) * G ^ 12 * (3 * A₃ u z - A₅ u z)) +
    t₄ * (v₃ * A₃^[3] u z + v₂ * A₃^[2] u z + v₁ * A₃ u z + v₀ * u z) +
    t₃ * (u₁ * A₃^[4] u z + u₂ * A₁^[4] u z + u₃ * A₃^[3] u z + u₄ * A₁^[3] u z +
      u₅ * A₃^[2] u z + u₆ * A₁^[2] u z + u₇ * A₃ u z)

theorem ex4BaseDiffOp_def (G T t₃ t₄ : ℂ) (u : ℝ → ℂ) :
    ex4BaseDiffOp G T t₃ t₄ u = fun z ↦
      let A₁ := slepianDiffOp G T 1
      let A₃ := slepianDiffOp G T 3
      let A₅ := slepianDiffOp G T 5
      let w₇ : ℂ := 1; let w₆ : ℂ := -217 / 4
      let w₅ : ℂ := -7 * (1024 * G ^ 2 * T ^ 2 - 13391) / 80
      let w₄ : ℂ := (250880 * G ^ 2 * T ^ 2 - 828669) / 64
      let w₃ : ℂ := (2293760 * G ^ 4 * T ^ 4 - 84957184 * G ^ 2 * T ^ 2 + 98531631) / 1280
      let w₂ : ℂ := -(256311296 * G ^ 4 * T ^ 4 - 2840266752 * G ^ 2 * T ^ 2 + 1146597687) / 5120
      let w₁ : ℂ :=
        -(201326592 * G ^ 6 * T ^ 6 - 9345499136 * G ^ 4 * T ^ 4 +
            47209761792 * G ^ 2 * T ^ 2 - 4641918435) / 20480
      let w₀ : ℂ :=
        (1509839328 * G ^ 6 * T ^ 6 - 15368600052 * G ^ 4 * T ^ 4 +
            37470452985 * G ^ 2 * T ^ 2) / 10240
      let v₃ : ℂ := 512 * G ^ 8 / 75; let v₂ : ℂ := -3712 * G ^ 8 / 75
      let v₁ : ℂ := -32 * G ^ 8 * (256 * G ^ 2 * T ^ 2 - 195) / 75
      let v₀ : ℂ := 1856 * G ^ 10 * T ^ 2 / 5
      let u₁ : ℂ := 224 * G ^ 6 / 5; let u₂ : ℂ := -224 * G ^ 6 / 15
      let u₃ : ℂ := -672 * G ^ 6; let u₄ : ℂ := -224 * G ^ 6 / 15
      let u₅ : ℂ := -28 * G ^ 6 * (128 * G ^ 2 * T ^ 2 - 547) / 5
      let u₆ : ℂ := 28 * G ^ 6 * (128 * G ^ 2 * T ^ 2 + 381) / 15
      let u₇ : ℂ := 14 * G ^ 6 * (2944 * G ^ 2 * T ^ 2 - 1455) / 5
      w₇ * A₅^[7] u z + w₆ * A₅^[6] u z + w₅ * A₅^[5] u z + w₄ * A₅^[4] u z +
        w₃ * A₅^[3] u z + w₂ * A₅^[2] u z + w₁ * A₅ u z + w₀ * u z +
        t₃ ^ 2 * (-(7168 / 225 : ℂ) * G ^ 12 * (3 * A₃ u z - A₅ u z)) +
        t₄ * (v₃ * A₃^[3] u z + v₂ * A₃^[2] u z + v₁ * A₃ u z + v₀ * u z) +
        t₃ * (u₁ * A₃^[4] u z + u₂ * A₁^[4] u z + u₃ * A₃^[3] u z + u₄ * A₁^[3] u z +
          u₅ * A₃^[2] u z + u₆ * A₁^[2] u z + u₇ * A₃ u z) := by
  ext z; simp [ex4BaseDiffOp]

@[simp]
theorem ex4BaseDiffOp_apply (G T t₃ t₄ : ℂ) (u : ℝ → ℂ) (z : ℝ) :
    ex4BaseDiffOp G T t₃ t₄ u z =
      let A₁ := slepianDiffOp G T 1
      let A₃ := slepianDiffOp G T 3
      let A₅ := slepianDiffOp G T 5
      let w₇ : ℂ := 1; let w₆ : ℂ := -217 / 4
      let w₅ : ℂ := -7 * (1024 * G ^ 2 * T ^ 2 - 13391) / 80
      let w₄ : ℂ := (250880 * G ^ 2 * T ^ 2 - 828669) / 64
      let w₃ : ℂ := (2293760 * G ^ 4 * T ^ 4 - 84957184 * G ^ 2 * T ^ 2 + 98531631) / 1280
      let w₂ : ℂ := -(256311296 * G ^ 4 * T ^ 4 - 2840266752 * G ^ 2 * T ^ 2 + 1146597687) / 5120
      let w₁ : ℂ :=
        -(201326592 * G ^ 6 * T ^ 6 - 9345499136 * G ^ 4 * T ^ 4 +
            47209761792 * G ^ 2 * T ^ 2 - 4641918435) / 20480
      let w₀ : ℂ :=
        (1509839328 * G ^ 6 * T ^ 6 - 15368600052 * G ^ 4 * T ^ 4 +
            37470452985 * G ^ 2 * T ^ 2) / 10240
      let v₃ : ℂ := 512 * G ^ 8 / 75; let v₂ : ℂ := -3712 * G ^ 8 / 75
      let v₁ : ℂ := -32 * G ^ 8 * (256 * G ^ 2 * T ^ 2 - 195) / 75
      let v₀ : ℂ := 1856 * G ^ 10 * T ^ 2 / 5
      let u₁ : ℂ := 224 * G ^ 6 / 5; let u₂ : ℂ := -224 * G ^ 6 / 15
      let u₃ : ℂ := -672 * G ^ 6; let u₄ : ℂ := -224 * G ^ 6 / 15
      let u₅ : ℂ := -28 * G ^ 6 * (128 * G ^ 2 * T ^ 2 - 547) / 5
      let u₆ : ℂ := 28 * G ^ 6 * (128 * G ^ 2 * T ^ 2 + 381) / 15
      let u₇ : ℂ := 14 * G ^ 6 * (2944 * G ^ 2 * T ^ 2 - 1455) / 5
      w₇ * A₅^[7] u z + w₆ * A₅^[6] u z + w₅ * A₅^[5] u z + w₄ * A₅^[4] u z +
        w₃ * A₅^[3] u z + w₂ * A₅^[2] u z + w₁ * A₅ u z + w₀ * u z +
        t₃ ^ 2 * (-(7168 / 225 : ℂ) * G ^ 12 * (3 * A₃ u z - A₅ u z)) +
        t₄ * (v₃ * A₃^[3] u z + v₂ * A₃^[2] u z + v₁ * A₃ u z + v₀ * u z) +
        t₃ * (u₁ * A₃^[4] u z + u₂ * A₁^[4] u z + u₃ * A₃^[3] u z + u₄ * A₁^[3] u z +
          u₅ * A₃^[2] u z + u₆ * A₁^[2] u z + u₇ * A₃ u z) := by
  simp [ex4BaseDiffOp]

/-- Explicit repaired polynomial-in-`(𝔸₁, 𝔸₃, 𝔸₅)` differential operator `\eqref{nice4}`
with polynomial coefficients in `(G, T, t₃, t₄)`. -/
noncomputable def ex4NiceDiffOp (G T t₃ t₄ : ℂ) (u : ℝ → ℂ) (z : ℝ) : ℂ :=
  let u₈ : ℂ := -14 * G ^ 6 * (896 * G ^ 2 * T ^ 2 + 1665) / 15
  let u₉ : ℂ := 1316 * G ^ 8 * T ^ 2 * (2 * G ^ 2 * T ^ 2 - 81) / 5
  ex4BaseDiffOp G T t₃ t₄ u z + t₃ * (u₈ * slepianDiffOp G T 1 u z + u₉ * u z)

theorem ex4NiceDiffOp_def (G T t₃ t₄ : ℂ) (u : ℝ → ℂ) :
    ex4NiceDiffOp G T t₃ t₄ u = fun z ↦
      let u₈ : ℂ := -14 * G ^ 6 * (896 * G ^ 2 * T ^ 2 + 1665) / 15
      let u₉ : ℂ := 1316 * G ^ 8 * T ^ 2 * (2 * G ^ 2 * T ^ 2 - 81) / 5
      ex4BaseDiffOp G T t₃ t₄ u z + t₃ * (u₈ * slepianDiffOp G T 1 u z + u₉ * u z) := by
  ext z; simp [ex4NiceDiffOp]

@[simp]
theorem ex4NiceDiffOp_apply (G T t₃ t₄ : ℂ) (u : ℝ → ℂ) (z : ℝ) :
    ex4NiceDiffOp G T t₃ t₄ u z =
      let u₈ : ℂ := -14 * G ^ 6 * (896 * G ^ 2 * T ^ 2 + 1665) / 15
      let u₉ : ℂ := 1316 * G ^ 8 * T ^ 2 * (2 * G ^ 2 * T ^ 2 - 81) / 5
      ex4BaseDiffOp G T t₃ t₄ u z + t₃ * (u₈ * slepianDiffOp G T 1 u z + u₉ * u z) := by
  simp [ex4NiceDiffOp]

private theorem slepianDiffOp_smul (G T : ℂ) (ν : ℕ) (c : ℂ) (u : ℝ → ℂ) (z : ℝ) :
    slepianDiffOp G T ν (fun t ↦ c * u t) z = c * slepianDiffOp G T ν u z := by
  have hd2 : (fun t : ℝ ↦ (G ^ 2 - (t : ℂ) ^ 2) * deriv (fun s ↦ c * u s) t) =
      fun t : ℝ ↦ c * ((G ^ 2 - (t : ℂ) ^ 2) * deriv u t) := by
    ext t; rw [deriv_const_mul_field]; ring
  rw [slepianDiffOp_apply, slepianDiffOp_apply, hd2, deriv_const_mul_field]
  ring

private theorem iter_four_slepianDiffOp (G T : ℂ) (ν : ℕ) :
    ∀ (j : ℕ) (u : ℝ → ℂ) (z : ℝ),
      (fun v s ↦ 4 * slepianDiffOp G T ν v s)^[j] u z =
        (4 : ℂ) ^ j * (slepianDiffOp G T ν)^[j] u z
  | 0, u, z => by simp
  | j + 1, u, z => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have heq : (fun v s ↦ 4 * slepianDiffOp G T ν v s)^[j] u =
        fun s ↦ (4 : ℂ) ^ j * (slepianDiffOp G T ν)^[j] u s :=
      funext fun s ↦ iter_four_slepianDiffOp G T ν j u s
    rw [heq, slepianDiffOp_smul, pow_succ']
    ring

private theorem slepianPolyDiffOp_ex4NiceTerms (G T t₃ t₄ : ℂ) (u : ℝ → ℂ) (z : ℝ) :
    slepianPolyDiffOp G T t₃ t₄ ex4NiceTerms u z =
      3686400 * ex4NiceDiffOp G T t₃ t₄ u z := by
  simp only [ex4NiceTerms_def, slepianPolyDiffOp_cons, slepianPolyDiffOp_nil, add_zero,
    iter_four_slepianDiffOp, Function.iterate_zero, Function.iterate_one, SPoly.eval_cons,
    SPoly.eval_nil, Mono4.eval_apply, ex4NiceDiffOp_apply, ex4BaseDiffOp_apply]
  norm_num
  ring

/-! ### 2. Main Commutation Theorems and Non-Vacuity -/

/-- Pointwise agreement of `ex4DivOp` and `ex4NiceDiffOp` for smooth functions away from `0`. -/
theorem ex4DivOp_eq_ex4NiceDiffOp (G T t₃ t₄ : ℂ) {u : ℝ → ℂ} {z : ℝ} (hz : z ≠ 0)
    (hu : ContDiffAt ℝ ∞ u z) :
    ex4DivOp G T t₃ t₄ u z = ex4NiceDiffOp G T t₃ t₄ u z := by
  have ha : ∀ k ≤ 7, ∀ t : ℝ, t ≠ 0 →
      LPoly.eval G T t₃ t₄ (t : ℂ) (ex4DivLPolys.getD k LPoly.zero) =
        (225 : ℂ) * (4 : ℂ) ^ (7 - k) * ex4DivCoeffs G T t₃ t₄ k t := by
    intro k _ t _
    have hnz : (225 : ℂ) * (4 : ℂ) ^ (7 - k) ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))
    rw [ex4DivCoeffs_apply, ← mul_assoc, mul_inv_cancel₀ hnz, one_mul]
  have hdiv := divOpEval_eq_slepianPolyDiffOp G T t₃ t₄ 7 ex4DivLPolys ex4DivLPolys_length 225
    ex4NiceTerms ex4_divOpScaled_eq_nice (ex4DivCoeffs G T t₃ t₄) ha hz hu
  rw [slepianPolyDiffOp_ex4NiceTerms] at hdiv
  have h3686400 : (225 : ℂ) * (4 : ℂ) ^ 7 = 3686400 := by norm_num
  rw [h3686400] at hdiv
  exact mul_left_cancel₀ (by norm_num : (3686400 : ℂ) ≠ 0) hdiv

/-- Main commutation theorem for Example 4 (`ex4DivOp`, `main.tex` L1478–1485): pointwise
symmetry of `K₄` on `{0}ᶜ × {0}ᶜ`, agreement with `ex4NiceDiffOp`, and `L²([-G, G], dz)`
commutation on the dense subspace `smoothVanishingNearZeroLpSet G`. -/
theorem ex4_commutes {G T t₃ t₄ : ℝ} (hG : 0 < G) (hT : 0 < T)
    (hθ₄ : ∀ x ∈ Set.Ioc 0 T, theta₄ 0 t₃ x ≠ 0)
    (hθ₅ : ∀ x ∈ Set.Icc 0 T, redTheta₅ t₃ t₄ x ≠ 0) :
    (∀ z₁ z₂ : ℝ, z₁ ≠ 0 → z₂ ≠ 0 →
      ex4DivOp (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ) (fun t ↦ K₄ t₃ t₄ T t z₂) z₁ =
        ex4DivOp (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ) (fun t ↦ K₄ t₃ t₄ T z₁ t) z₂) ∧
    (∀ (u : ℝ → ℂ) (z : ℝ), z ≠ 0 → ContDiffAt ℝ ∞ u z →
      ex4DivOp (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ) u z =
        ex4NiceDiffOp (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ) u z) ∧
    (∀ (u : ℝ → ℂ), ContDiff ℝ ∞ u → VanishesNearZero u →
      (∀ z₁ : ℝ, z₁ ≠ 0 →
        ex4DivOp (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ) (integralOpFun (K₄ t₃ t₄ T) G u) z₁ =
          integralOpFun (K₄ t₃ t₄ T) G
            (ex4DivOp (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ) u) z₁) ∧
      (∃ (hPu : MemLp (ex4DivOp (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ) u) 2 (intervalMeasure G))
         (hPTu : MemLp (ex4DivOp (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ)
            (integralOpFun (K₄ t₃ t₄ T) G u)) 2 (intervalMeasure G))
         (hK : Continuous (Function.uncurry (K₄ t₃ t₄ T))),
         hPTu.toLp (ex4DivOp (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ)
            (integralOpFun (K₄ t₃ t₄ T) G u)) =
           integralOpOnIcc (K₄ t₃ t₄ T) hK G
             (hPu.toLp (ex4DivOp (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ) u)))) := by
  have hK := K₄_continuous_and_smooth hT.le hθ₄ hθ₅
  have hd : SPoly.eval (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ) dDenom₄ ≠ 0 := by
    rw [eval_dDenom₄]
    exact Complex.ofReal_ne_zero.mpr (D₄_ne_zero hT.ne' (hθ₅ T ⟨hT.le, le_rfl⟩))
  have ha_eq : ∀ k ≤ 7, ∀ t : ℝ, t ≠ 0 →
      LPoly.eval (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ) (t : ℂ) (ex4DivLPolys.getD k LPoly.zero) =
        ((225 : ℤ) : ℂ) * (4 : ℂ) ^ (7 - k) *
          ex4DivCoeffs (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ) k t := by
    intro k _ t _
    have hnz : ((225 : ℤ) : ℂ) * (4 : ℂ) ^ (7 - k) ≠ 0 := by
      push_cast; exact mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))
    rw [ex4DivCoeffs_apply]
    push_cast at hnz ⊢
    rw [← mul_assoc, mul_inv_cancel₀ hnz, one_mul]
  have hspec := slepianPolyComm_spec hG hT.le (t₃ : ℂ) (t₄ : ℂ) 2 3 true rfl 1 dDenom₄ hd
    ex4PertBiv ex4NiceTerms ex4_slepianPolyComm_eq_zero hK.1 hK.2
    (fun z₁ z₂ hz₁ hz₂ hdiff ↦ K₄_eq_splitKernel (G : ℂ) hT hθ₄
      (fun x hx ↦ hθ₅ x (Set.Ioc_subset_Icc_self hx)) hz₁ hz₂ hdiff)
    7 ex4DivLPolys ex4DivLPolys_length 225 (by norm_num) ex4_divOpScaled_eq_nice
    (ex4DivCoeffs (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ))
    (ex4DivCoeffs_contDiffOn (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ)) ha_eq
  refine ⟨hspec.1, fun u z hz hu ↦ ex4DivOp_eq_ex4NiceDiffOp _ _ _ _ hz hu, ?_⟩
  intro u hu hu_van
  rcases hspec.2.2 u hu hu_van with ⟨hpt, hPu, hPTu, hLp⟩
  exact ⟨hpt, hPu, hPTu, hK.1, hLp⟩

private theorem contDiffOn_integralOpFun_of_vanishesNearZero {G : ℝ} {K : ℝ → ℝ → ℂ}
    (hK_cd : ContDiffOn ℝ ∞ (Function.uncurry K) (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)))
    {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hu_van : VanishesNearZero u) :
    ContDiffOn ℝ ∞ (integralOpFun K G u) {0}ᶜ := by
  have hF : ContDiffOn ℝ ∞ (Function.uncurry fun x y ↦ K x y * u y)
      (({0}ᶜ : Set ℝ) ×ˢ [[-G, G]]) := by
    rw [vanishesNearZero_def] at hu_van
    rcases hu_van with ⟨δ, hδ, hu_zero⟩
    intro p hp
    by_cases hp2 : p.2 ∈ Set.Ioo (-δ) δ
    · have hopen : IsOpen (({0}ᶜ : Set ℝ) ×ˢ Set.Ioo (-δ) δ) := isOpen_ne.prod isOpen_Ioo
      have hev : (Function.uncurry fun x y ↦ K x y * u y) =ᶠ[𝓝 p] 0 := by
        filter_upwards [hopen.mem_nhds ⟨hp.1, hp2⟩] with q hq
        dsimp only [Function.uncurry, Pi.zero_apply]
        rw [hu_zero q.2 hq.2, mul_zero]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
    · have hp2_ne : p.2 ≠ 0 := fun h0 ↦ hp2 (h0 ▸ ⟨neg_lt_zero.mpr hδ, hδ⟩)
      have hopen : IsOpen (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) := isOpen_ne.prod isOpen_ne
      have hcd1 : ContDiffAt ℝ ∞ (Function.uncurry K) p :=
        hK_cd.contDiffAt (hopen.mem_nhds ⟨hp.1, hp2_ne⟩)
      have hcd2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ u q.2) p := hu.contDiffAt.comp p contDiffAt_snd
      exact (hcd1.mul hcd2).contDiffWithinAt
  have heq : integralOpFun K G u = fun z ↦ ∫ t in (-G)..G, K z t * u t :=
    funext (integralOpFun_def K G u)
  rw [heq]
  exact contDiffOn_intervalIntegral_of_contDiffOn isOpen_ne hF

/-- Pointwise symmetry and `L²([-G, G], dz)` commutation stated directly in terms of the
repaired polynomial-in-`(𝔸₁, 𝔸₃, 𝔸₅)` operator `ex4NiceDiffOp` (`main.tex` L1478–1485). -/
theorem ex4_niceDiffOp_commutes {G T t₃ t₄ : ℝ} (hG : 0 < G) (hT : 0 < T)
    (hθ₄ : ∀ x ∈ Set.Ioc 0 T, theta₄ 0 t₃ x ≠ 0)
    (hθ₅ : ∀ x ∈ Set.Icc 0 T, redTheta₅ t₃ t₄ x ≠ 0) :
    (∀ z₁ z₂ : ℝ, z₁ ≠ 0 → z₂ ≠ 0 →
      ex4NiceDiffOp (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ) (fun t ↦ K₄ t₃ t₄ T t z₂) z₁ =
        ex4NiceDiffOp (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ) (fun t ↦ K₄ t₃ t₄ T z₁ t) z₂) ∧
    (∀ (u : ℝ → ℂ), ContDiff ℝ ∞ u → VanishesNearZero u →
      (∀ z₁ : ℝ, z₁ ≠ 0 →
        ex4NiceDiffOp (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ) (integralOpFun (K₄ t₃ t₄ T) G u) z₁ =
          integralOpFun (K₄ t₃ t₄ T) G
            (ex4NiceDiffOp (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ) u) z₁) ∧
      (∃ (hPu : MemLp (ex4NiceDiffOp (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ) u) 2 (intervalMeasure G))
         (hPTu : MemLp (ex4NiceDiffOp (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ)
            (integralOpFun (K₄ t₃ t₄ T) G u)) 2 (intervalMeasure G))
         (hK : Continuous (Function.uncurry (K₄ t₃ t₄ T))),
         hPTu.toLp (ex4NiceDiffOp (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ)
            (integralOpFun (K₄ t₃ t₄ T) G u)) =
           integralOpOnIcc (K₄ t₃ t₄ T) hK G
             (hPu.toLp (ex4NiceDiffOp (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ) u)))) := by
  have hK := K₄_continuous_and_smooth hT.le hθ₄ hθ₅
  have hmain := ex4_commutes hG hT hθ₄ hθ₅
  have hS_open : IsOpen (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) := isOpen_ne.prod isOpen_ne
  refine ⟨fun z₁ z₂ hz₁ hz₂ ↦ ?_, fun u hu hu_van ↦ ?_⟩
  · have hz_mem : (z₁, z₂) ∈ ({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ) := ⟨hz₁, hz₂⟩
    have hcd1 : ContDiffAt ℝ ∞ (fun t ↦ K₄ t₃ t₄ T t z₂) z₁ :=
      (hK.2.contDiffAt (hS_open.mem_nhds hz_mem)).comp z₁ (contDiffAt_id.prodMk contDiffAt_const)
    have hcd2 : ContDiffAt ℝ ∞ (fun t ↦ K₄ t₃ t₄ T z₁ t) z₂ :=
      (hK.2.contDiffAt (hS_open.mem_nhds hz_mem)).comp z₂ (contDiffAt_const.prodMk contDiffAt_id)
    rw [← hmain.2.1 _ z₁ hz₁ hcd1, ← hmain.2.1 _ z₂ hz₂ hcd2]
    exact hmain.1 z₁ z₂ hz₁ hz₂
  · rcases hmain.2.2 u hu hu_van with ⟨hpt, hPu, hPTu, hK_cont, hLp⟩
    have hTu_cd : ContDiffOn ℝ ∞ (integralOpFun (K₄ t₃ t₄ T) G u) {0}ᶜ :=
      contDiffOn_integralOpFun_of_vanishesNearZero hK.2 hu hu_van
    have hae_ne : ∀ᵐ z ∂intervalMeasure G, z ≠ 0 := by
      rw [ae_iff]
      exact le_bot_iff.mp ((Measure.restrict_apply_le _ _).trans_eq (by simp [measure_singleton]))
    have heq_u : ex4DivOp (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ) u =ᵐ[intervalMeasure G]
        ex4NiceDiffOp (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ) u := by
      filter_upwards [hae_ne] with z hz
      exact hmain.2.1 u z hz hu.contDiffAt
    have heq_Tu : ex4DivOp (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ) (integralOpFun (K₄ t₃ t₄ T) G u)
        =ᵐ[intervalMeasure G]
        ex4NiceDiffOp (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ) (integralOpFun (K₄ t₃ t₄ T) G u) := by
      filter_upwards [hae_ne] with z hz
      exact hmain.2.1 _ z hz (hTu_cd.contDiffAt (isOpen_ne.mem_nhds hz))
    have hPu_nice : MemLp (ex4NiceDiffOp (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ) u) 2
        (intervalMeasure G) :=
      hPu.ae_eq heq_u
    have hPTu_nice : MemLp (ex4NiceDiffOp (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ)
        (integralOpFun (K₄ t₃ t₄ T) G u)) 2 (intervalMeasure G) :=
      hPTu.ae_eq heq_Tu
    refine ⟨fun z₁ hz₁ ↦ ?_, hPu_nice, hPTu_nice, hK_cont, ?_⟩
    · have hcd_Tu : ContDiffAt ℝ ∞ (integralOpFun (K₄ t₃ t₄ T) G u) z₁ :=
        hTu_cd.contDiffAt (isOpen_ne.mem_nhds hz₁)
      rw [← hmain.2.1 _ z₁ hz₁ hcd_Tu, hpt z₁ hz₁]
      simp only [integralOpFun_apply]
      refine intervalIntegral.integral_congr_ae ?_
      have hae_vol : ∀ᵐ z₂ : ℝ ∂volume, z₂ ≠ 0 :=
        ae_iff.mpr (by simp [measure_singleton])
      filter_upwards [hae_vol] with z₂ hz₂ _
      rw [hmain.2.1 u z₂ hz₂ hu.contDiffAt]
    · have h1 : hPTu_nice.toLp (ex4NiceDiffOp (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ)
          (integralOpFun (K₄ t₃ t₄ T) G u)) =
          hPTu.toLp (ex4DivOp (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ)
            (integralOpFun (K₄ t₃ t₄ T) G u)) := by
        refine Lp.ext ?_
        filter_upwards [hPTu_nice.coeFn_toLp, hPTu.coeFn_toLp, heq_Tu] with z h1 h2 h3
        rw [h1, h2, h3]
      have h2 : hPu_nice.toLp (ex4NiceDiffOp (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ) u) =
          hPu.toLp (ex4DivOp (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ) u) := by
        refine Lp.ext ?_
        filter_upwards [hPu_nice.coeFn_toLp, hPu.coeFn_toLp, heq_u] with z h1 h2 h3
        rw [h1, h2, h3]
      rw [h1, h2, hLp]

/-- Non-vacuity witness showing the hypotheses of `ex4_commutes` and `ex4_niceDiffOp_commutes`
are jointly satisfied on a non-degenerate parameter point `(G, T, t₃, t₄) = (1, 1/2, 1, 1)`. -/
theorem ex4_hypotheses_inhabited :
    ∃ G T t₃ t₄ : ℝ,
      0 < G ∧ 0 < T ∧ t₃ ≠ 0 ∧ t₄ ≠ 0 ∧
      (∀ x ∈ Set.Ioc 0 T, theta₄ 0 t₃ x ≠ 0) ∧
      (∀ x ∈ Set.Icc 0 T, redTheta₅ t₃ t₄ x ≠ 0) ∧
      D₄ T t₃ t₄ ≠ 0 := by
  refine ⟨1, 1 / 2, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro x hx
    simp only [theta₄_apply, ne_eq]
    have hx0 : 0 < x := hx.1
    have hx8 : 0 < (15 / 32 : ℝ) * x ^ 8 := by positivity
    have hx2 : 0 < x ^ 2 := by positivity
    linarith
  · intro x hx
    simp only [redTheta₅_apply]
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ 1 / 2 := hx.2
    have hx4 : x ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ hx0 hx1 4
    have hx6 : x ^ 6 ≤ (1 / 2 : ℝ) ^ 6 := pow_le_pow_left₀ hx0 hx1 6
    have hx12 : x ^ 12 ≤ (1 / 2 : ℝ) ^ 12 := pow_le_pow_left₀ hx0 hx1 12
    norm_num at hx4 hx6 hx12
    linarith
  · simp only [D₄_apply]; norm_num

/-! ### 3. Case-1 Discrepancy Disproof for `\eqref{nice4}` (`main.tex` L1463) -/

/-- Literal printed expression `\eqref{nice4}` (`main.tex` L1463), repeating `u₇` in the last
three `t₃`-terms (`u₇ 𝔸₃ + u₇ 𝔸₁ + u₇ I`) in place of `u₇ 𝔸₃ + u₈ 𝔸₁ + u₉ I`. -/
noncomputable def ex4LiteralOp (G T t₃ t₄ : ℂ) (u : ℝ → ℂ) (z : ℝ) : ℂ :=
  let u₇ : ℂ := 14 * G ^ 6 * (2944 * G ^ 2 * T ^ 2 - 1455) / 5
  ex4BaseDiffOp G T t₃ t₄ u z + t₃ * (u₇ * slepianDiffOp G T 1 u z + u₇ * u z)

theorem ex4LiteralOp_def (G T t₃ t₄ : ℂ) (u : ℝ → ℂ) :
    ex4LiteralOp G T t₃ t₄ u = fun z ↦
      let u₇ : ℂ := 14 * G ^ 6 * (2944 * G ^ 2 * T ^ 2 - 1455) / 5
      ex4BaseDiffOp G T t₃ t₄ u z + t₃ * (u₇ * slepianDiffOp G T 1 u z + u₇ * u z) := by
  ext z; simp [ex4LiteralOp]

@[simp]
theorem ex4LiteralOp_apply (G T t₃ t₄ : ℂ) (u : ℝ → ℂ) (z : ℝ) :
    ex4LiteralOp G T t₃ t₄ u z =
      let u₇ : ℂ := 14 * G ^ 6 * (2944 * G ^ 2 * T ^ 2 - 1455) / 5
      ex4BaseDiffOp G T t₃ t₄ u z + t₃ * (u₇ * slepianDiffOp G T 1 u z + u₇ * u z) := by
  simp [ex4LiteralOp]

private theorem besselJReducedFactor_zero (n : ℕ) :
    besselJReducedFactor n 0 = (n.factorial : ℂ)⁻¹ := by
  rw [besselJReducedFactor_def]
  have hs := Complex.hasSum_regularizedHGFun (a := 0) (b := {(n : ℂ) + 1}) (by simp) 0
  have h1 : HasSum (fun k : ℕ ↦ Complex.regularizedHGFunCoeff 0 {(n : ℂ) + 1} k * (0 : ℂ) ^ k)
      (Complex.regularizedHGFunCoeff 0 {(n : ℂ) + 1} 0) := by
    convert hasSum_single (0 : ℕ) (f := fun k : ℕ ↦
      Complex.regularizedHGFunCoeff 0 {(n : ℂ) + 1} k * (0 : ℂ) ^ k)
      (fun k hk ↦ by simp [hk]) using 1
    simp
  rw [show (-(0 / 2 : ℂ) ^ 2) = 0 by simp, hs.unique h1,
    Complex.regularizedHGFunCoeff_zero_singleton, Nat.cast_zero, add_zero, Nat.factorial_zero,
    Nat.cast_one, one_mul, Complex.Gamma_nat_eq_factorial]

private theorem exists_pos_besselEigenfn_pos (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x z : ℝ, 0 < x → x ≤ 1 → 0 < z → z ≤ δ → 0 < besselEigenfn n x z := by
  have h0 : 0 < Real.besselJOrderReduced (n : ℝ) 0 := by
    rw [Real.besselJOrderReduced_zero]; exact inv_pos.mpr (Real.Gamma_pos_of_pos (by positivity))
  have hmem : {w : ℝ | 0 < Real.besselJOrderReduced (n : ℝ) w} ∈ 𝓝 (0 : ℝ) :=
    continuousAt_const.eventually_lt
      (Real.contDiff_besselJOrderReduced (n : ℝ)).continuous.continuousAt h0
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨min 1 (Real.sqrt (r / 2)), lt_min zero_lt_one (Real.sqrt_pos.mpr (half_pos hr)), ?_⟩
  intro x z hx hx1 hz hzδ
  have hxz_pos : 0 < x * z := mul_pos hx hz
  have hxz_sq : (x * z) ^ 2 < r := by
    have h1 : (x * z) ^ 2 ≤ z ^ 2 := sq_le_sq' (by linarith) (mul_le_of_le_one_left hz.le hx1)
    have h2 : z ^ 2 ≤ r / 2 := by
      calc z ^ 2 ≤ (Real.sqrt (r / 2)) ^ 2 :=
            sq_le_sq' (by linarith [Real.sqrt_nonneg (r / 2)]) (hzδ.trans (min_le_right _ _))
        _ = r / 2 := Real.sq_sqrt (half_pos hr).le
    linarith
  have hred : 0 < Real.besselJOrderReduced (n : ℝ) ((x * z) ^ 2) := hball <| by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)]; exact hxz_sq
  rw [besselEigenfn_apply, Real.besselJ_eq_rpow_mul_besselJOrderReduced]; positivity

private theorem besselJReducedFactor_two_eq (w : ℂ) :
    besselJReducedFactor 2 w =
      3 * besselJReducedFactor 3 w - (w / 2) ^ 2 * besselJReducedFactor 4 w := by
  have hr := Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul (3 : ℂ) (-(w / 2) ^ 2)
  rw [besselJReducedFactor_def, besselJReducedFactor_def, besselJReducedFactor_def]
  simp only [show ((2 : ℕ) : ℂ) + 1 = 3 by norm_num,
    show (3 : ℂ) + 1 = ((3 : ℕ) : ℂ) + 1 by norm_num,
    show (3 : ℂ) + 2 = ((4 : ℕ) : ℂ) + 1 by norm_num] at hr ⊢
  rw [hr]; ring

private theorem ex4_a1_not_comm_K4_Ioo :
    ¬ (∀ z₁ z₂ : ℝ, z₁ ∈ Set.Ioo (0 : ℝ) 1 → z₂ ∈ Set.Ioo (0 : ℝ) 1 →
      slepianDiffOp 1 ((1 / 2 : ℝ) : ℂ) 1 (fun t ↦ K₄ 1 0 (1 / 2) t z₂) z₁ =
        slepianDiffOp 1 ((1 / 2 : ℝ) : ℂ) 1 (fun s ↦ K₄ 1 0 (1 / 2) z₁ s) z₂) := by
  intro h
  have hθ₄ : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / 2), theta₄ 0 1 x ≠ 0 := fun x hx ↦ by
    simp only [theta₄_apply, ne_eq]
    have hx0 : 0 < x := hx.1
    have hx8 : 0 < (15 / 32 : ℝ) * x ^ 8 := by positivity
    have hx2 : 0 < x ^ 2 := by positivity
    linarith
  have hθ₅ : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), redTheta₅ 1 0 x ≠ 0 := fun x hx ↦ by
    simp only [redTheta₅_apply]
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ 1 / 2 := hx.2
    have hx6 : x ^ 6 ≤ (1 / 2 : ℝ) ^ 6 := pow_le_pow_left₀ hx0 hx1 6
    have hx12 : x ^ 12 ≤ (1 / 2 : ℝ) ^ 12 := pow_le_pow_left₀ hx0 hx1 12
    norm_num at hx6 hx12
    linarith
  have hd : SPoly.eval (1 : ℂ) ((1 / 2 : ℝ) : ℂ) (1 : ℂ) (0 : ℂ) dDenom₄ ≠ 0 := by
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl, show (0 : ℂ) = ((0 : ℝ) : ℂ) from rfl,
      eval_dDenom₄]
    exact Complex.ofReal_ne_zero.mpr (D₄_ne_zero (by norm_num) (hθ₅ (1 / 2) ⟨by norm_num, le_rfl⟩))
  have hK_diff : ∀ z₁ z₂ : ℝ, z₁ ≠ 0 → z₂ ≠ 0 → (z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2 ≠ 0 →
      K₄ 1 0 (1 / 2) z₁ z₂ = ((1 : ℤ) : ℂ) * slepianKernel 3 (1 / 2) z₁ z₂ +
        (SPoly.eval (1 : ℂ) ((1 / 2 : ℝ) : ℂ) (1 : ℂ) (0 : ℂ) dDenom₄)⁻¹ *
          BivMod.eval (1 : ℂ) ((1 / 2 : ℝ) : ℂ) (1 : ℂ) (0 : ℂ)
            (slepianEigenfn 2 (1 / 2)) (slepianEigenfn 3 (1 / 2)) ex4PertBiv z₁ z₂ :=
    fun z₁ z₂ hz₁ hz₂ hdiff ↦
      K₄_eq_splitKernel (1 : ℂ) (by norm_num) hθ₄
        (fun x hx ↦ hθ₅ x (Set.Ioc_subset_Icc_self hx)) hz₁ hz₂ hdiff
  have hrel : ∀ z₁ : ℝ, z₁ ∈ Set.Ioo (0 : ℝ) 1 →
      (33 * (z₁ : ℂ) ^ 3 - 64 * (z₁ : ℂ)) * slepianEigenfn 2 (1 / 2) z₁ =
        (400 * (z₁ : ℂ) ^ 2 - 768) * slepianEigenfn 3 (1 / 2) z₁ := by
    intro z₁ hz₁
    have hpt : ∀ z₂ ∈ Set.Ioo (0 : ℝ) z₁,
        ((204815 / 64 * (z₁ : ℂ) ^ 3 - 6144 * (z₁ : ℂ)) * slepianEigenfn 2 (1 / 2) z₁ +
            (-614445 / 16 * (z₁ : ℂ) ^ 2 + 73728) * slepianEigenfn 3 (1 / 2) z₁) *
            besselJReducedFactor 3 (((1 / 2 : ℝ) * z₂ : ℝ) : ℂ) +
          ((-2063 / 16 * (z₁ : ℂ) ^ 3 + 2063 / 16 * (z₁ : ℂ) * (z₂ : ℂ) ^ 2) *
              slepianEigenfn 2 (1 / 2) z₁ +
            (45 / 4 * (z₁ : ℂ) ^ 2 + 204815 / 256 * (z₁ : ℂ) ^ 2 * (z₂ : ℂ) ^ 2 -
              6189 / 4 * (z₂ : ℂ) ^ 2) * slepianEigenfn 3 (1 / 2) z₁) *
            besselJReducedFactor 4 (((1 / 2 : ℝ) * z₂ : ℝ) : ℂ) = 0 := by
      intro z₂ hz₂
      have hdiff : (z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2 ≠ 0 := by
        have hr : z₁ ^ 2 - z₂ ^ 2 ≠ 0 := by nlinarith [hz₂.1, hz₂.2]
        exact fun hc ↦ hr (Complex.ofReal_injective (by simpa using hc))
      have hev := eval_slepianPolyComm 1 1 0 (by norm_num : (0 : ℝ) ≤ 1 / 2) 2 3 true rfl 1
        dDenom₄ hd ex4PertBiv [(SPoly.const 1, 1, 1)] hK_diff hz₁.1.ne' hz₂.1.ne' hdiff
      rw [ex4_a1_comm_eq] at hev
      have hrhs : slepianPolyDiffOp 1 ((1 / 2 : ℝ) : ℂ) 1 0 [(SPoly.const 1, 1, 1)]
            (fun t ↦ K₄ 1 0 (1 / 2) t z₂) z₁ =
          slepianPolyDiffOp 1 ((1 / 2 : ℝ) : ℂ) 1 0 [(SPoly.const 1, 1, 1)]
            (fun s ↦ K₄ 1 0 (1 / 2) z₁ s) z₂ := by
        simp only [slepianPolyDiffOp_cons, slepianPolyDiffOp_nil, add_zero, SPoly.eval_const,
          Int.cast_one, one_mul, Function.iterate_one]
        rw [h z₁ z₂ hz₁ ⟨hz₂.1, hz₂.2.trans hz₁.2⟩]
      rw [hrhs, sub_self, mul_zero] at hev
      simp only [BivMod.eval_apply, BivLPoly.eval_nil, BivLPoly.eval_cons, BivKey.eval_apply,
        Mono4.eval_apply, pow_zero, pow_one, one_pow, mul_zero, one_mul, mul_one,
        add_zero, zero_add,
        show (-1 : ℤ) = -((1 : ℕ) : ℤ) from rfl,
        show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl,
        show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl,
        show (-4 : ℤ) = -((4 : ℕ) : ℤ) from rfl,
        zpow_neg, zpow_natCast] at hev
      have hz₁C : (z₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₁.1.ne'
      have hz₂C : (z₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₂.1.ne'
      push_cast at hev
      have hnum :
          33008 * slepianEigenfn 2 (1 / 2) z₁ * slepianEigenfn 2 (1 / 2) z₂ *
              (z₁ : ℂ) ^ 3 * (z₂ : ℂ) -
            33008 * slepianEigenfn 2 (1 / 2) z₁ * slepianEigenfn 2 (1 / 2) z₂ *
              (z₁ : ℂ) * (z₂ : ℂ) ^ 3 +
            204815 * slepianEigenfn 2 (1 / 2) z₁ * slepianEigenfn 3 (1 / 2) z₂ *
              (z₁ : ℂ) ^ 3 * (z₂ : ℂ) ^ 2 -
            396096 * slepianEigenfn 2 (1 / 2) z₁ * slepianEigenfn 3 (1 / 2) z₂ *
              (z₁ : ℂ) ^ 3 +
            2880 * slepianEigenfn 2 (1 / 2) z₁ * slepianEigenfn 3 (1 / 2) z₂ *
              (z₁ : ℂ) * (z₂ : ℂ) ^ 2 -
            204815 * slepianEigenfn 2 (1 / 2) z₂ * slepianEigenfn 3 (1 / 2) z₁ *
              (z₁ : ℂ) ^ 2 * (z₂ : ℂ) ^ 3 -
            2880 * slepianEigenfn 2 (1 / 2) z₂ * slepianEigenfn 3 (1 / 2) z₁ *
              (z₁ : ℂ) ^ 2 * (z₂ : ℂ) +
            396096 * slepianEigenfn 2 (1 / 2) z₂ * slepianEigenfn 3 (1 / 2) z₁ *
              (z₂ : ℂ) ^ 3 +
            34560 * slepianEigenfn 3 (1 / 2) z₁ * slepianEigenfn 3 (1 / 2) z₂ *
              (z₁ : ℂ) ^ 2 -
            34560 * slepianEigenfn 3 (1 / 2) z₁ * slepianEigenfn 3 (1 / 2) z₂ *
              (z₂ : ℂ) ^ 2 = 0 := by
        have hmul := congrArg (· * ((256 : ℂ) * (z₁ : ℂ) ^ 4 * (z₂ : ℂ) ^ 4)) hev
        field_simp [hz₁C, hz₂C] at hmul
        linear_combination hmul / 10080
      let S₂ : ℂ := (Real.sqrt (1 / 2) : ℂ) * ((z₂ : ℂ) ^ (1 / 2 : ℂ))
      have hfac2 : slepianEigenfn 2 (1 / 2) z₂ = S₂ * ((z₂ : ℂ) / 4) ^ 2 *
          (3 * besselJReducedFactor 3 (((1 / 2 : ℝ) * z₂ : ℝ) : ℂ) -
            ((z₂ : ℂ) / 4) ^ 2 * besselJReducedFactor 4 (((1 / 2 : ℝ) * z₂ : ℝ) : ℂ)) := by
        rw [slepianEigenfn_apply, complex_besselJ_eq_pow_mul_reduced, besselJReducedFactor_two_eq]
        dsimp only [S₂]; push_cast; ring
      have hfac3 : slepianEigenfn 3 (1 / 2) z₂ = S₂ * ((z₂ : ℂ) / 4) ^ 3 *
          besselJReducedFactor 3 (((1 / 2 : ℝ) * z₂ : ℝ) : ℂ) := by
        rw [slepianEigenfn_apply, complex_besselJ_eq_pow_mul_reduced]
        dsimp only [S₂]; push_cast; ring
      rw [hfac2, hfac3] at hnum
      have hS₂_ne : S₂ ≠ 0 := by
        refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
          (Complex.cpow_ne_zero_iff.mpr (Or.inl hz₂C))
      have hnz : S₂ * (z₂ : ℂ) ^ 5 ≠ 0 := mul_ne_zero hS₂_ne (pow_ne_zero 5 hz₂C)
      refine mul_left_cancel₀ hnz ?_
      rw [mul_zero]
      linear_combination hnum
    have hL : Tendsto (fun z₂ : ℝ ↦
        ((204815 / 64 * (z₁ : ℂ) ^ 3 - 6144 * (z₁ : ℂ)) * slepianEigenfn 2 (1 / 2) z₁ +
            (-614445 / 16 * (z₁ : ℂ) ^ 2 + 73728) * slepianEigenfn 3 (1 / 2) z₁) *
            besselJReducedFactor 3 (((1 / 2 : ℝ) * z₂ : ℝ) : ℂ) +
          ((-2063 / 16 * (z₁ : ℂ) ^ 3 + 2063 / 16 * (z₁ : ℂ) * (z₂ : ℂ) ^ 2) *
              slepianEigenfn 2 (1 / 2) z₁ +
            (45 / 4 * (z₁ : ℂ) ^ 2 + 204815 / 256 * (z₁ : ℂ) ^ 2 * (z₂ : ℂ) ^ 2 -
              6189 / 4 * (z₂ : ℂ) ^ 2) * slepianEigenfn 3 (1 / 2) z₁) *
            besselJReducedFactor 4 (((1 / 2 : ℝ) * z₂ : ℝ) : ℂ)) (𝓝[>] 0)
        (𝓝 (((204815 / 64 * (z₁ : ℂ) ^ 3 - 6144 * (z₁ : ℂ)) * slepianEigenfn 2 (1 / 2) z₁ +
            (-614445 / 16 * (z₁ : ℂ) ^ 2 + 73728) * slepianEigenfn 3 (1 / 2) z₁) *
            besselJReducedFactor 3 0 +
          ((-2063 / 16 * (z₁ : ℂ) ^ 3) * slepianEigenfn 2 (1 / 2) z₁ +
            (45 / 4 * (z₁ : ℂ) ^ 2) * slepianEigenfn 3 (1 / 2) z₁) *
            besselJReducedFactor 4 0)) := by
      have hc3 : Continuous fun w : ℝ ↦ besselJReducedFactor 3 (((1 / 2 : ℝ) * w : ℝ) : ℂ) :=
        (contDiff_besselJReducedFactor_real 3).continuous.comp (continuous_const.mul continuous_id)
      have hc4 : Continuous fun w : ℝ ↦ besselJReducedFactor 4 (((1 / 2 : ℝ) * w : ℝ) : ℂ) :=
        (contDiff_besselJReducedFactor_real 4).continuous.comp (continuous_const.mul continuous_id)
      have hcont : Continuous fun z₂ : ℝ ↦
          ((204815 / 64 * (z₁ : ℂ) ^ 3 - 6144 * (z₁ : ℂ)) * slepianEigenfn 2 (1 / 2) z₁ +
              (-614445 / 16 * (z₁ : ℂ) ^ 2 + 73728) * slepianEigenfn 3 (1 / 2) z₁) *
              besselJReducedFactor 3 (((1 / 2 : ℝ) * z₂ : ℝ) : ℂ) +
            ((-2063 / 16 * (z₁ : ℂ) ^ 3 + 2063 / 16 * (z₁ : ℂ) * (z₂ : ℂ) ^ 2) *
                slepianEigenfn 2 (1 / 2) z₁ +
              (45 / 4 * (z₁ : ℂ) ^ 2 + 204815 / 256 * (z₁ : ℂ) ^ 2 * (z₂ : ℂ) ^ 2 -
                6189 / 4 * (z₂ : ℂ) ^ 2) * slepianEigenfn 3 (1 / 2) z₁) *
              besselJReducedFactor 4 (((1 / 2 : ℝ) * z₂ : ℝ) : ℂ) :=
        (continuous_const.mul hc3).add
          ((((((continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.pow 2))).mul
              continuous_const).add
            ((((continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.pow 2))).sub
              (continuous_const.mul (Complex.continuous_ofReal.pow 2))).mul
                continuous_const))).mul hc4)))
      simpa only [Complex.ofReal_zero, mul_zero, add_zero, sub_zero, zero_pow two_ne_zero] using
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hlim := tendsto_nhds_unique_of_eventuallyEq hL tendsto_const_nhds
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hz₁.1) hpt)
    rw [besselJReducedFactor_zero 3, besselJReducedFactor_zero 4] at hlim
    have hfac3 : ((Nat.factorial 3 : ℕ) : ℂ)⁻¹ = 1 / 6 := by norm_num
    have hfac4 : ((Nat.factorial 4 : ℕ) : ℂ)⁻¹ = 1 / 24 := by norm_num
    rw [hfac3, hfac4] at hlim
    linear_combination hlim / 16
  obtain ⟨δ, hδ, hpos⟩ := exists_pos_besselEigenfn_pos 2
  let δ₁ : ℝ := min δ (1 / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min hδ (by norm_num)
  have hδ₁_le_half : δ₁ ≤ 1 / 2 := min_le_right δ (1 / 2)
  have hδ₁_mem : δ₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδ₁_pos, by linarith⟩
  have hev : (fun z : ℝ ↦ (33 * (z : ℂ) ^ 3 - 64 * (z : ℂ)) * slepianEigenfn 2 (1 / 2) z) =ᶠ[𝓝 δ₁]
      fun z : ℝ ↦ (400 * (z : ℂ) ^ 2 - 768) * slepianEigenfn 3 (1 / 2) z :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hδ₁_mem) hrel
  have hpL : HasDerivAt (fun z : ℝ ↦ 33 * (z : ℂ) ^ 3 - 64 * (z : ℂ))
      (99 * (δ₁ : ℂ) ^ 2 - 64) δ₁ := by
    have hz : HasDerivAt (fun z : ℝ ↦ (z : ℂ)) 1 δ₁ :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt δ₁ (hasDerivAt_id' δ₁)).congr_deriv
        (by simp)
    refine (((hz.pow 3).const_mul 33).sub (hz.const_mul 64)).congr_deriv ?_
    ring
  have hpR : HasDerivAt (fun z : ℝ ↦ 400 * (z : ℂ) ^ 2 - 768) (800 * (δ₁ : ℂ)) δ₁ := by
    have hz : HasDerivAt (fun z : ℝ ↦ (z : ℂ)) 1 δ₁ :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt δ₁ (hasDerivAt_id' δ₁)).congr_deriv
        (by simp)
    refine (((hz.pow 2).const_mul 400).sub (hasDerivAt_const δ₁ 768)).congr_deriv ?_
    ring
  have hdL := (hpL.mul (hasDerivAt_slepianEigenfn_z 2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hδ₁_pos.ne')).deriv
  have hdR := (hpR.mul (hasDerivAt_slepianEigenfn_z_sub (by omega : 1 ≤ 3)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hδ₁_pos.ne')).deriv
  have hder_eq := hdL.symm.trans (hev.deriv_eq.trans hdR)
  have hrelδ := hrel δ₁ hδ₁_mem
  have hδ₁C : (δ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ₁_pos.ne'
  simp only [Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceSub, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat] at hder_eq
  have h0 : (δ₁ : ℂ) ^ 5 * (1089 * (δ₁ : ℂ) ^ 2 - 2624) * slepianEigenfn 2 (1 / 2) δ₁ = 0 := by
    field_simp [hδ₁C] at hder_eq
    linear_combination (768 - 400 * (δ₁ : ℂ) ^ 2) * hder_eq -
      (-33 * (δ₁ : ℂ) ^ 4 + 464 * (δ₁ : ℂ) ^ 2 - 3840) * hrelδ
  have hpoly_ne : (1089 * (δ₁ : ℂ) ^ 2 - 2624) ≠ 0 := by
    have hlt : 1089 * δ₁ ^ 2 - 2624 < 0 := by nlinarith
    exact_mod_cast hlt.ne
  have hne : slepianEigenfn 2 (1 / 2) δ₁ ≠ 0 := by
    rw [slepianEigenfn_eq_besselEigenfn 2 (by norm_num) hδ₁_pos.le]
    exact Complex.ofReal_ne_zero.mpr
      (hpos (1 / 2) δ₁ (by norm_num) (by norm_num) hδ₁_pos (min_le_left _ _)).ne'
  exact hne ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero (pow_ne_zero 5 hδ₁C) hpoly_ne))

/-- **Case-1 printed-formula discrepancy for `main.tex` L1463**: the literal printed expression
`ex4LiteralOp` (`\eqref{nice4}` with `u₇ 𝔸₃ + u₇ 𝔸₁ + u₇ I`) fails to commute with `K₄`, even when
restricted to `(z₁, z₂) ∈ (0, G) × (0, G)`, witnessed at `(G, T, t₃, t₄) = (1, 1/2, 1, 0)`. -/
theorem ex4_literal_u7_false_on_Ioo :
    ¬ ∀ (G T t₃ t₄ : ℝ), 0 < G → 0 < T →
      (∀ x ∈ Set.Ioc 0 T, theta₄ 0 t₃ x ≠ 0) →
      (∀ x ∈ Set.Icc 0 T, redTheta₅ t₃ t₄ x ≠ 0) →
      ∀ z₁ z₂ : ℝ, z₁ ∈ Set.Ioo 0 G → z₂ ∈ Set.Ioo 0 G →
        ex4LiteralOp (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ) (fun t ↦ K₄ t₃ t₄ T t z₂) z₁ =
          ex4LiteralOp (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ) (fun s ↦ K₄ t₃ t₄ T z₁ s) z₂ := by
  intro hlit
  have hθ₄ : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / 2), theta₄ 0 1 x ≠ 0 := fun x hx ↦ by
    simp only [theta₄_apply, ne_eq]
    have hx0 : 0 < x := hx.1
    have hx8 : 0 < (15 / 32 : ℝ) * x ^ 8 := by positivity
    have hx2 : 0 < x ^ 2 := by positivity
    linarith
  have hθ₅ : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), redTheta₅ 1 0 x ≠ 0 := fun x hx ↦ by
    simp only [redTheta₅_apply]
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ 1 / 2 := hx.2
    have hx6 : x ^ 6 ≤ (1 / 2 : ℝ) ^ 6 := pow_le_pow_left₀ hx0 hx1 6
    have hx12 : x ^ 12 ≤ (1 / 2 : ℝ) ^ 12 := pow_le_pow_left₀ hx0 hx1 12
    norm_num at hx6 hx12
    linarith
  have hnice := (ex4_niceDiffOp_commutes zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hθ₄ hθ₅).1
  refine ex4_a1_not_comm_K4_Ioo fun z₁ z₂ hz₁ hz₂ ↦ ?_
  have hn := hnice z₁ z₂ hz₁.1.ne' hz₂.1.ne'
  have hl := hlit 1 (1 / 2) 1 0 zero_lt_one (by norm_num) hθ₄ hθ₅ z₁ z₂ hz₁ hz₂
  have hdiff := congrArg₂ (· - ·) hn hl
  simp only [ex4NiceDiffOp_apply, ex4LiteralOp_apply, Complex.ofReal_one, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.ofReal_zero] at hdiff
  have hcoef : (3752 / 15 : ℂ) * slepianDiffOp 1 ((1 / 2 : ℝ) : ℂ) 1
        (fun t ↦ K₄ 1 0 (1 / 2) t z₂) z₁ =
      (3752 / 15 : ℂ) * slepianDiffOp 1 ((1 / 2 : ℝ) : ℂ) 1
        (fun s ↦ K₄ 1 0 (1 / 2) z₁ s) z₂ := by
    push_cast at hdiff ⊢
    linear_combination hdiff
  exact mul_left_cancel₀ (by norm_num : (3752 / 15 : ℂ) ≠ 0) hcoef

/-- **Case-1 printed-formula discrepancy for `main.tex` L1463**: the literal printed expression
`ex4LiteralOp` fails to commute with `K₄` on `{0}ᶜ × {0}ᶜ`. -/
theorem ex4_literal_u7_false :
    ¬ ∀ (G T t₃ t₄ : ℝ), 0 < G → 0 < T →
      (∀ x ∈ Set.Ioc 0 T, theta₄ 0 t₃ x ≠ 0) →
      (∀ x ∈ Set.Icc 0 T, redTheta₅ t₃ t₄ x ≠ 0) →
      ∀ z₁ z₂ : ℝ, z₁ ≠ 0 → z₂ ≠ 0 →
        ex4LiteralOp (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ) (fun t ↦ K₄ t₃ t₄ T t z₂) z₁ =
          ex4LiteralOp (G : ℂ) (T : ℂ) (t₃ : ℂ) (t₄ : ℂ) (fun s ↦ K₄ t₃ t₄ T z₁ s) z₂ :=
  fun h ↦ ex4_literal_u7_false_on_Ioo fun G T t₃ t₄ hG hT hθ₄ hθ₅ z₁ z₂ hz₁ hz₂ ↦
    h G T t₃ t₄ hG hT hθ₄ hθ₅ z₁ z₂ hz₁.1.ne' hz₂.1.ne'

end Papers.arxiv_2107_00688

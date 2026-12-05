module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Berghout, Evgeny Verbitskiy, "On
   regularity of functions of Markov chains", arXiv:2101.00608,
   https://arxiv.org/abs/2101.00608, DOI: https://doi.org/10.1016/j.spa.2020.12.006. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_00608.BadConfigurations
public import Papers.arxiv_2101_00608.FibreContraction

import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleOperator
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Continuous Disintegrations, Yoo's Theorem, and Harris's Theorem

This module formalizes Proposition 4.6 (`§4.2`, `main.tex`, lines 711–727), Yoo's Theorem 2.3
(`§2.4`, lines 352–361), and Harris's Theorem 2.2 (`§2.2`, lines 269–277) of S. Berghout and
E. Verbitskiy, *On regularity of functions of Markov chains*
(`main.tex`), building on
`Papers.«arxiv-2101.00608».FibreContraction`.

## Main declarations

1. **Proposition 4.6 (`§4.2`, `\label{integraleq}`)**:
   `Dynamics.continuous_integral_fiberEquilibriumMeasure`,
   `Dynamics.measurable_fiberEquilibriumMeasure_apply`,
   `Dynamics.integral_sftMarkovMeasure_eq_fiberEquilibriumMeasure`,
   `Dynamics.isFiberDisintegration_fiberEquilibriumMeasure`,
   `Dynamics.isContinuousDisintegration_fiberEquilibriumMeasure`.
2. **Yoo's Theorem 2.3 (`§2.4`, `\label{thm:Yoo}`)**:
   `Dynamics.exists_pos_le_relativeGFunction_fiberEquilibriumMeasure`,
   `Dynamics.isOneSidedHolder_relativeGFunction_fiberEquilibriumMeasure`,
   `Dynamics.isGMeasure_relativeGFunction_fiberEquilibriumMeasure`,
   `Dynamics.yoo_isGMeasure_factor`.
3. **Harris's Theorem 2.2 (`§2.2`, `\label{thm:harris}`)**:
   `Dynamics.isIrreducible_of_forall_pos`, `Dynamics.isFibreMixing_of_forall_pos`,
   `Dynamics.harris_isGMeasure_factor`, `Dynamics.harris_isGMeasure_factor_fullRel`.

## Source correspondence

- `§4.2` (`main.tex`, lines 711–727): Proposition 4.6 (`\label{integraleq}`).
- `§2.4` (`main.tex`, lines 352–361): Yoo's Theorem 2.3 (`\label{thm:Yoo}`).
- `§2.2` (`main.tex`, lines 269–277): Harris's Theorem 2.2 (`\label{thm:harris}`).

## Formalization notes

None.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Matrix CompactlySupported

namespace Papers.arxiv_2101_00608
open _root_.Dynamics _root_.Matrix _root_.Matrix.rowStochastic
open Papers.arxiv_2101_00608.Matrix.rowStochastic
open scoped Papers.arxiv_2101_00608.Dynamics

namespace Dynamics

/-! ### 1. Proposition 4.6 (`§4.2`, `\label{integraleq}`): Continuous Disintegration of `μ` -/

section ContinuousDisintegrationProp

section PrependAndTransfer

section PrependWord
variable {A : Type*}

private noncomputable def prependWord {T : A → A → Prop} (n : ℕ) (a : Fin (n + 1) → A)
    (z : OneSidedMarkovSpace T) : OneSidedMarkovSpace T := by
  classical
  exact if h : IsMarkovWord T a ∧ T (a (Fin.last n)) (z.1 0) then
    ⟨fun k ↦ if hk : k ≤ n then a ⟨k, Nat.lt_succ_of_le hk⟩ else z.1 (k - (n + 1)), fun k ↦ by
      dsimp only
      by_cases hk1 : k + 1 ≤ n
      · rw [dite_eq_left (by omega), dite_eq_left hk1]; exact h.1 ⟨k, by omega⟩
      · by_cases hk : k ≤ n
        · have hkeq : k = n := by omega
          rw [dite_eq_left hk, dite_eq_right hk1,
            show k + 1 - (n + 1) = 0 by omega,
            show (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) = Fin.last n from Fin.ext hkeq]
          exact h.2
        · rw [dite_eq_right hk, dite_eq_right hk1,
            show k + 1 - (n + 1) = k - (n + 1) + 1 by omega]
          exact z.2 (k - (n + 1))⟩
  else z

private lemma prependWord_val_le {T : A → A → Prop} {n : ℕ} {a : Fin (n + 1) → A}
    {z : OneSidedMarkovSpace T} (ha : IsMarkovWord T a) (haz : T (a (Fin.last n)) (z.1 0))
    {k : ℕ} (hk : k ≤ n) :
    (prependWord n a z).1 k = a ⟨k, Nat.lt_succ_of_le hk⟩ := by
  classical
  rw [prependWord, dite_eq_left ⟨ha, haz⟩]
  exact dite_eq_left hk

private lemma prependWord_val_gt {T : A → A → Prop} {n : ℕ} {a : Fin (n + 1) → A}
    {z : OneSidedMarkovSpace T} (ha : IsMarkovWord T a) (haz : T (a (Fin.last n)) (z.1 0))
    {k : ℕ} (hk : n < k) :
    (prependWord n a z).1 k = z.1 (k - (n + 1)) := by
  classical
  rw [prependWord, dite_eq_left ⟨ha, haz⟩]
  exact dite_eq_right (not_le_of_gt hk)

private lemma prependWord_zero {T : A → A → Prop} (a : Fin 1 → A) (z : OneSidedMarkovSpace T)
    (haz : T (a 0) (z.1 0)) :
    prependWord 0 a z = oneSidedInverseBranch T (a 0) z := by
  have ha : IsMarkovWord T a := fun j ↦ j.elim0
  rw [oneSidedInverseBranch_of_mem (mem_oneSidedBranchDomain_iff.mpr haz)]
  ext k; cases k with
  | zero => rw [prependWord_val_le ha haz le_rfl, oneSidedMarkovCons_val_zero]; rfl
  | succ m => rw [prependWord_val_gt ha haz (Nat.succ_pos m), oneSidedMarkovCons_val_succ]; rfl

private lemma prependWord_cons {T : A → A → Prop} (n : ℕ) (a₀ : A) (a : Fin (n + 1) → A)
    (z : OneSidedMarkovSpace T) (ha : IsMarkovWord T a) (ha0 : T a₀ (a 0))
    (haz : T (a (Fin.last n)) (z.1 0)) :
    oneSidedInverseBranch T a₀ (prependWord n a z) = prependWord (n + 1) (Fin.cons a₀ a) z := by
  have hdom : prependWord n a z ∈ oneSidedBranchDomain T a₀ := by
    rw [mem_oneSidedBranchDomain_iff, prependWord_val_le ha haz (Nat.zero_le n)]
    exact ha0
  have hcons_mw : IsMarkovWord T (Fin.cons a₀ a) := by
    intro j; refine Fin.cases ?_ (fun i ↦ ?_) j
    · simpa using ha0
    · simpa using ha i
  have hcons_z : T ((Fin.cons a₀ a : Fin (n + 2) → A) (Fin.last (n + 1))) (z.1 0) := by
    simpa using haz
  rw [oneSidedInverseBranch_of_mem hdom]
  ext k; cases k with
  | zero =>
    rw [oneSidedMarkovCons_val_zero, prependWord_val_le hcons_mw hcons_z (Nat.zero_le _)]
    rfl
  | succ m =>
    rw [oneSidedMarkovCons_val_succ]
    by_cases hm : m ≤ n
    · rw [prependWord_val_le ha haz hm, prependWord_val_le hcons_mw hcons_z (Nat.succ_le_succ hm)]
      rfl
    · rw [prependWord_val_gt ha haz (lt_of_not_ge hm),
        prependWord_val_gt hcons_mw hcons_z (by omega)]
      exact congrArg (fun idx ↦ z.1 idx) (by omega)

private lemma fiberSplice_prependWord {T : A → A → Prop} {n : ℕ} {a b : Fin (n + 1) → A}
    {z : OneSidedMarkovSpace T} (ha : IsMarkovWord T a) (haz : T (a (Fin.last n)) (z.1 0))
    (hb : IsMarkovWord T b) (hbz : T (b (Fin.last n)) (z.1 0)) :
    fiberSplice n b (prependWord n a z) = prependWord n b z := by
  have hbz' : T (b (Fin.last n)) ((prependWord n a z).1 (n + 1)) := by
    rw [prependWord_val_gt ha haz (Nat.lt_succ_self n), Nat.sub_self]; exact hbz
  ext k; by_cases hk : k ≤ n
  · rw [fiberSplice_val_le hb hbz' hk, prependWord_val_le hb hbz hk]
  · rw [fiberSplice_val_gt hb hbz' (lt_of_not_ge hk),
      prependWord_val_gt ha haz (lt_of_not_ge hk), prependWord_val_gt hb hbz (lt_of_not_ge hk)]

end PrependWord

variable {A : Type*} [Fintype A] [DecidableEq A]

private lemma iterate_sftBranchTransferOp_markovGFunction (P : _root_.Matrix.rowStochastic ℝ≥0 A)
    (p : PMF A) (n : ℕ) (h : OneSidedMarkovSpace P.val.supportRel → ℝ)
    (z : OneSidedMarkovSpace P.val.supportRel) :
    (sftBranchTransferOp P.val.supportRel (markovGFunction P p))^[n + 1] h z =
      ∑ a : Fin (n + 1) → A, fiberPrefixWeight P p a (z.1 0) * h (prependWord n a z) := by
  induction n generalizing h with
  | zero =>
    rw [Function.iterate_one, sftBranchTransferOp_def,
      ← Equiv.sum_comp (Equiv.funUnique (Fin 1) A).symm]
    refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
    rw [branchWeight_markovGFunction, fiberPrefixWeight_apply]
    simp only [Fin.prod_univ_zero, one_mul, Fin.last_zero]
    change markovBackwardRatio P p a₀ (z.1 0) *
        h (oneSidedInverseBranch P.val.supportRel a₀ z) =
      markovBackwardRatio P p a₀ (z.1 0) * h (prependWord 0 (fun _ ↦ a₀) z)
    by_cases hax : P.val.supportRel a₀ (z.1 0)
    · rw [prependWord_zero (fun _ ↦ a₀) z hax]
    · rw [markovBackwardRatio_eq_zero_of_not_supportRel hax, zero_mul, zero_mul]
  | succ n ih =>
    rw [Function.iterate_succ_apply,
      ih (sftBranchTransferOp P.val.supportRel (markovGFunction P p) h)]
    let e : A × (Fin (n + 1) → A) ≃ (Fin (n + 2) → A) :=
      { toFun := fun q ↦ Fin.cons q.1 q.2
        invFun := fun a ↦ (a 0, Fin.tail a)
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
        right_inv := fun a ↦ Fin.cons_self_tail a }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [sftBranchTransferOp_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
    dsimp only [e]
    rw [Equiv.coe_fn_mk, fiberPrefixWeight_cons, branchWeight_markovGFunction]
    dsimp only
    by_cases ha : IsMarkovWord P.val.supportRel a ∧
        P.val.supportRel (a (Fin.last n)) (z.1 0)
    · have h0 : (prependWord n a z).1 0 = a 0 :=
        prependWord_val_le ha.1 ha.2 (Nat.zero_le n)
      rw [h0]
      by_cases ha0 : P.val.supportRel a₀ (a 0)
      · rw [prependWord_cons n a₀ a z ha.1 ha0 ha.2]; ring
      · simp only [markovBackwardRatio_eq_zero_of_not_supportRel ha0, zero_mul, mul_zero]
    · rcases not_and_or.mp ha with hm | hs
      · rw [fiberPrefixWeight_eq_zero_of_not_isMarkovWord P p _ hm, mul_zero, zero_mul, zero_mul]
      · rw [fiberPrefixWeight_eq_zero_of_not_step P p hs, mul_zero, zero_mul, zero_mul]

private lemma integral_sftMarkovMeasure_eq_fiberAveragingOp [MeasurableSpace A]
    [MeasurableSingletonClass A] {B : Type*} [Finite B] {T' : B → B → Prop}
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A} (hp_pos : ∀ a : A, 0 < p a)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')) (n : ℕ)
    {f : OneSidedMarkovSpace P.val.supportRel → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M)
    (hg_meas : Measurable fun x ↦ fiberAveragingOp P p π hπ (oneSidedFactorMap π hπ x) n f x)
    (hg_bdd : ∃ M : ℝ, ∀ x, |fiberAveragingOp P p π hπ (oneSidedFactorMap π hπ x) n f x| ≤ M) :
    ∫ x, fiberAveragingOp P p π hπ (oneSidedFactorMap π hπ x) n f x
        ∂(sftMarkovMeasure P p.toMeasure) =
      ∫ x, f x ∂(sftMarkovMeasure P p.toMeasure) := by
  classical
  let _ := Fintype.ofFinite B
  let μ := sftMarkovMeasure P p.toMeasure
  let L := sftBranchTransferOp P.val.supportRel (markovGFunction P p)
  let g : OneSidedMarkovSpace P.val.supportRel → ℝ :=
    fun x ↦ fiberAveragingOp P p π hπ (oneSidedFactorMap π hπ x) n f x
  obtain ⟨Mf, hMf⟩ := hf_bdd
  have hL_preserve : ∀ (k : ℕ) (φ : OneSidedMarkovSpace P.val.supportRel → ℝ),
      Measurable φ → (∃ M, ∀ x, |φ x| ≤ M) →
      Measurable (L^[k] φ) ∧ (∃ M, ∀ x, |L^[k] φ x| ≤ M) ∧
        ∫ x, L^[k] φ x ∂μ = ∫ x, φ x ∂μ := by
    intro k; induction k with
    | zero => intro φ hφ hb; exact ⟨hφ, hb, rfl⟩
    | succ k ih =>
      intro φ hφ ⟨M, hM⟩
      have hL1_m : Measurable (L φ) := by
        let _ : TopologicalSpace A := ⊥
        have : DiscreteTopology A := ⟨rfl⟩
        exact measurable_sftBranchTransferOp (continuous_markovGFunction P p).measurable hφ
      have hL1_b : ∃ M', ∀ x, |L φ x| ≤ M' := by
        let S : ℝ := ∑ q : A × A, |markovBackwardRatio P p q.1 q.2|
        refine ⟨S * max M 0, fun x ↦ ?_⟩
        rw [show L φ x = ∑ a : A, markovBackwardRatio P p a (x.1 0) *
            φ (oneSidedInverseBranch P.val.supportRel a x) from by
          simp_rw [L, sftBranchTransferOp_def, branchWeight_markovGFunction]]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ a : A, |markovBackwardRatio P p a (x.1 0) *
              φ (oneSidedInverseBranch P.val.supportRel a x)|
            ≤ ∑ a : A, |markovBackwardRatio P p a (x.1 0)| * max M 0 := by
              refine Finset.sum_le_sum fun a _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left ((hM _).trans (le_max_left M 0)) (abs_nonneg _)
          _ = (∑ a : A, |markovBackwardRatio P p a (x.1 0)|) * max M 0 :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ S * max M 0 := by
              refine mul_le_mul_of_nonneg_right ?_ (le_max_right M 0)
              calc ∑ a : A, |markovBackwardRatio P p a (x.1 0)|
                  = ∑ q ∈ Finset.univ.image (fun a : A ↦ (a, x.1 0)),
                      |markovBackwardRatio P p q.1 q.2| :=
                    (Finset.sum_image (f := fun q : A × A ↦ |markovBackwardRatio P p q.1 q.2|)
                      (g := fun a : A ↦ (a, x.1 0))
                      fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).1).symm
                _ ≤ S := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    fun _ _ _ ↦ abs_nonneg _
      have heq1 : ∫ x, L φ x ∂μ = ∫ x, φ x ∂μ :=
        (integral_sftMarkovMeasure_eq_sftBranchTransferOp hp_pos hφ ⟨M, hM⟩).symm
      obtain ⟨hm, hb, heq⟩ := ih (L φ) hL1_m hL1_b
      rw [Function.iterate_succ_apply]
      exact ⟨hm, hb, heq.trans heq1⟩
  have hLg := hL_preserve (n + 1) g hg_meas hg_bdd
  have hLf := hL_preserve (n + 1) f hf_meas ⟨Mf, hMf⟩
  have h_pt : ∀ z, L^[n + 1] g z = L^[n + 1] f z := fun z ↦ by
    simp_rw [L, iterate_sftBranchTransferOp_markovGFunction]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun a : Fin (n + 1) → A ↦ fun i ↦ π (a i)) (fun _ _ ↦ Finset.mem_univ _),
      ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun a : Fin (n + 1) → A ↦ fun i ↦ π (a i)) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    let S_w := Finset.univ.filter fun a : Fin (n + 1) → A ↦ (fun i ↦ π (a i)) = w
    let D_w : ℝ := ∑ a ∈ S_w, fiberPrefixWeight P p a (z.1 0)
    let N_w : ℝ := ∑ a ∈ S_w, fiberPrefixWeight P p a (z.1 0) * f (prependWord n a z)
    have hD_nn : 0 ≤ D_w := Finset.sum_nonneg fun a _ ↦ fiberPrefixWeight_nonneg P p a _
    have h_inner : ∀ a ∈ S_w,
        fiberPrefixWeight P p a (z.1 0) * g (prependWord n a z) =
          fiberPrefixWeight P p a (z.1 0) * (N_w / D_w) := fun a ha ↦ by
      by_cases ha_ok : IsMarkovWord P.val.supportRel a ∧
          P.val.supportRel (a (Fin.last n)) (z.1 0)
      · let x := prependWord n a z
        have hx : x ∈ oneSidedFactorFiber π hπ (oneSidedFactorMap π hπ x) :=
          mem_oneSidedFactorFiber_iff.mpr fun _ ↦ rfl
        have hx_coord : x.1 (n + 1) = z.1 0 := by
          dsimp only [x]
          rw [prependWord_val_gt ha_ok.1 ha_ok.2 (Nat.lt_succ_self n), Nat.sub_self]
        have hx_pi : ∀ i : Fin (n + 1), π (x.1 i.1) = w i := fun i ↦ by
          dsimp only [x]
          rw [prependWord_val_le ha_ok.1 ha_ok.2 (Nat.le_of_lt_succ i.2)]
          exact congrFun (Finset.mem_filter.mp ha).2 i
        dsimp only [g]
        rw [fiberAveragingOp_eq_prefixSum_of_mem P p π hπ n f hx, hx_coord]
        have hS_eq : Finset.univ.filter (fun a' : Fin (n + 1) → A ↦
            ∀ i, π (a' i) = (oneSidedFactorMap π hπ x).1 i.1) = S_w := by
          ext a'
          simp only [S_w, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
          exact forall_congr' fun i ↦ by
            rw [oneSidedFactorMap_val_apply, hx_pi i]
        rw [hS_eq]
        have hnum_eq : (∑ a' ∈ S_w, fiberPrefixWeight P p a' (z.1 0) * f (fiberSplice n a' x)) =
            N_w := Finset.sum_congr rfl fun a' _ ↦ by
          by_cases ha'_ok : IsMarkovWord P.val.supportRel a' ∧
              P.val.supportRel (a' (Fin.last n)) (z.1 0)
          · dsimp only [x]
            rw [fiberSplice_prependWord ha_ok.1 ha_ok.2 ha'_ok.1 ha'_ok.2]
          · rcases not_and_or.mp ha'_ok with hm | hs
            · rw [fiberPrefixWeight_eq_zero_of_not_isMarkovWord P p _ hm, zero_mul, zero_mul]
            · rw [fiberPrefixWeight_eq_zero_of_not_step P p hs, zero_mul, zero_mul]
        rw [hnum_eq]
      · rcases not_and_or.mp ha_ok with hm | hs
        · rw [fiberPrefixWeight_eq_zero_of_not_isMarkovWord P p _ hm, zero_mul, zero_mul]
        · rw [fiberPrefixWeight_eq_zero_of_not_step P p hs, zero_mul, zero_mul]
    rw [Finset.sum_congr rfl h_inner, ← Finset.sum_mul]
    change D_w * (N_w / D_w) = N_w
    by_cases hD0 : D_w = 0
    · have hN0 : N_w = 0 := Finset.sum_eq_zero fun a ha ↦ by
        have ha0 : fiberPrefixWeight P p a (z.1 0) = 0 := le_antisymm
          ((Finset.single_le_sum (fun u _ ↦ fiberPrefixWeight_nonneg P p u (z.1 0)) ha).trans
            hD0.le)
          (fiberPrefixWeight_nonneg P p a _)
        rw [ha0, zero_mul]
      rw [hD0, hN0, zero_mul]
    · exact mul_div_cancel₀ N_w hD0
  rw [← hLg.2.2, ← hLf.2.2]
  exact congrArg (fun φ ↦ ∫ x, φ x ∂μ) (funext h_pt)

end PrependAndTransfer

section Proposition4_6
variable {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [TopologicalSpace A]
  [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] [Finite B]
  [TopologicalSpace B] [DiscreteTopology B] [MeasurableSpace B] [BorelSpace B] {T' : B → B → Prop}

omit [MeasurableSpace B] [BorelSpace B] in
/-- **Continuity in Proposition 4.6 (`main.tex`, `\label{integraleq}`)**: for every continuous
observable `f : C(Ω, ℝ)`, `y ↦ ∫ x, f x ∂(fiberEquilibriumMeasure ... y)` is continuous. -/
theorem continuous_integral_fiberEquilibriumMeasure (P : _root_.Matrix.rowStochastic ℝ≥0 A)
    (p : PMF A) (hp_inv : (_root_.Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (hmix : IsFibreMixing π hπ)
    (f : C(OneSidedMarkovSpace P.val.supportRel, ℝ)) :
    Continuous fun y : OneSidedMarkovSpace T' ↦
      ∫ x, f x ∂(fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix y) := by
  let πMap := oneSidedFactorMap (T := P.val.supportRel) (T' := T') π hπ
  have hq : IsQuotientMap πMap :=
    ((continuous_oneSidedFactorMap π hπ).isClosedMap).isQuotientMap
      (continuous_oneSidedFactorMap π hπ) hsurj
  rw [hq.continuous_iff]
  have hunif : TendstoUniformly
      (fun (n : ℕ) (x : OneSidedMarkovSpace P.val.supportRel) ↦
        fiberAveragingOp P p π hπ (πMap x) n f x)
      (fun x ↦ ∫ z, f z ∂(fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix (πMap x)))
      atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    obtain ⟨N, hN⟩ := tendsto_fiberAveragingOp_uniform P p hp_inv hp_pos π hπ hsurj hmix f ε hε
    refine eventually_atTop.mpr ⟨N, fun n hn x ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    exact hN n hn (πMap x) x (mem_oneSidedFactorFiber_iff.mpr fun _ ↦ rfl)
  exact hunif.continuous (Filter.Frequently.of_forall fun n ↦
    continuous_fiberAveragingOp_factorMap P p π hπ n f.continuous)

/-- Measurability of `y ↦ fiberEquilibriumMeasure ... y s` for every Borel set `s` on `Ω`. -/
theorem measurable_fiberEquilibriumMeasure_apply (P : _root_.Matrix.rowStochastic ℝ≥0 A)
    (p : PMF A) (hp_inv : (_root_.Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (hmix : IsFibreMixing π hπ)
    {s : Set (OneSidedMarkovSpace P.val.supportRel)} (hs : MeasurableSet s) :
    Measurable fun y : OneSidedMarkovSpace T' ↦
      fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix y s := by
  let μy := fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix
  have _ : ∀ y, IsProbabilityMeasure (μy y) :=
    isProbabilityMeasure_fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix
  have hreal : ∀ t : Set (OneSidedMarkovSpace P.val.supportRel), MeasurableSet t →
      Measurable fun y ↦ (μy y).real t := fun t ht ↦ by
    refine MeasurableSpace.induction_on_inter
      (C := fun t _ ↦ Measurable fun y ↦ (μy y).real t)
      generateFrom_oneSidedCylinders (isPiSystem_oneSidedCylinders P.val.supportRel)
      (by simp only [measureReal_empty]; exact measurable_const)
      (fun c hc ↦ ?_) (fun t ht ih ↦ ?_) (fun g hdisj hgm ih ↦ ?_) t ht
    · obtain ⟨n, w, rfl⟩ := mem_oneSidedCylinders_iff.mp hc
      let f : C(OneSidedMarkovSpace P.val.supportRel, ℝ) :=
        ⟨(oneSidedCylinder P.val.supportRel w).indicator 1,
          continuous_indicator_of_isClopen (isClopen_oneSidedCylinder P.val.supportRel w)⟩
      have hcont :=
        continuous_integral_fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix f
      have heq : (fun y ↦ (μy y).real (oneSidedCylinder P.val.supportRel w)) =
          fun y ↦ ∫ x, f x ∂(μy y) := funext fun y ↦ by
        change (μy y).real _ =
          ∫ x, (oneSidedCylinder P.val.supportRel w).indicator
            (1 : OneSidedMarkovSpace P.val.supportRel → ℝ) x ∂(μy y)
        rw [integral_indicator_one (measurableSet_oneSidedCylinder _ _)]
      rw [heq]; exact hcont.measurable
    · simp_rw [measureReal_compl ht, probReal_univ]
      exact measurable_const.sub ih
    · have heq : (fun y ↦ (μy y).real (⋃ n, g n)) =
          fun y ↦ ∑' n, (μy y).real (g n) := funext fun y ↦ by
        rw [measureReal_def, measure_iUnion hdisj hgm,
          ENNReal.tsum_toReal_eq (fun n ↦ measure_ne_top (μy y) (g n))]
        simp_rw [← measureReal_def]
      rw [heq]
      refine measurable_of_tendsto_metrizable
        (f := fun N y ↦ ∑ n ∈ Finset.range N, (μy y).real (g n))
        (fun N ↦ Finset.measurable_sum (Finset.range N) fun n _ ↦ ih n)
        (tendsto_pi_nhds.mpr fun y ↦ ?_)
      have hsum : Summable (fun n ↦ (μy y).real (g n)) :=
        ENNReal.summable_toReal (by
          rw [← measure_iUnion hdisj hgm]; exact measure_ne_top (μy y) _)
      exact hsum.hasSum.tendsto_sum_nat
  have heq : (fun y ↦ μy y s) = fun y ↦ ENNReal.ofReal ((μy y).real s) := funext fun y ↦ by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (μy y) s)]
  rw [heq]; exact ENNReal.measurable_ofReal.comp (hreal s hs)

/-- **Disintegration integral identity (`main.tex` Proposition 4.6 `\label{integraleq}`)**: for
every continuous observable `f`, integrating `f` against `sftMarkovMeasure P p.toMeasure` equals
integrating `y ↦ ∫ f dμ^y` against `ν = μ.map (oneSidedFactorMap π hπ)`. -/
theorem integral_sftMarkovMeasure_eq_fiberEquilibriumMeasure
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (hp_inv : (_root_.Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (hmix : IsFibreMixing π hπ)
    (f : C(OneSidedMarkovSpace P.val.supportRel, ℝ)) :
    ∫ x, f x ∂(sftMarkovMeasure P p.toMeasure) =
      ∫ y, ∫ x, f x ∂(fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix y)
        ∂((sftMarkovMeasure P p.toMeasure).map (oneSidedFactorMap π hπ)) := by
  let μ := sftMarkovMeasure P p.toMeasure
  let μy := fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix
  let πMap := oneSidedFactorMap (T := P.val.supportRel) (T' := T') π hπ
  have hπm : Measurable πMap := measurable_oneSidedFactorMap π hπ
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
  let M : ℝ := max M₀ 0
  have hfM : ∀ x, |f x| ≤ M := fun x ↦ (Real.norm_eq_abs (f x) ▸ hM₀ x (mem_univ x)).trans
    (le_max_left M₀ 0)
  let F : ℕ → OneSidedMarkovSpace P.val.supportRel → ℝ :=
    fun n x ↦ fiberAveragingOp P p π hπ (πMap x) n f x
  have hF_cont : ∀ n, Continuous (F n) := fun n ↦
    continuous_fiberAveragingOp_factorMap P p π hπ n f.continuous
  have hF_bdd : ∀ n x, ‖F n x‖ ≤ M := fun n x ↦ by
    rw [Real.norm_eq_abs]
    exact abs_fiberAveragingOp_le P p π hπ (πMap x) n (le_max_right M₀ 0) hfM x
  have hF_int_eq : ∀ n, ∫ x, F n x ∂μ = ∫ x, f x ∂μ := fun n ↦
    integral_sftMarkovMeasure_eq_fiberAveragingOp hp_pos π hπ n f.continuous.measurable ⟨M, hfM⟩
      (hF_cont n).measurable ⟨M, fun x ↦ Real.norm_eq_abs (F n x) ▸ hF_bdd n x⟩
  have hF_lim : ∀ x, Tendsto (fun n ↦ F n x) atTop (𝓝 (∫ z, f z ∂(μy (πMap x)))) := fun x ↦ by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := tendsto_fiberAveragingOp_uniform P p hp_inv hp_pos π hπ hsurj hmix f ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    exact hN n hn (πMap x) x (mem_oneSidedFactorFiber_iff.mpr fun _ ↦ rfl)
  have h_tendsto := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ ↦ M)
    (fun n ↦ (hF_cont n).measurable.aestronglyMeasurable) (integrable_const M)
    (fun n ↦ Eventually.of_forall (hF_bdd n)) (Eventually.of_forall hF_lim)
  have h_lim_eq : ∫ x, (∫ z, f z ∂(μy (πMap x))) ∂μ = ∫ x, f x ∂μ :=
    tendsto_nhds_unique h_tendsto (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n ↦ (hF_int_eq n).symm))
  have h_cont_int : Continuous fun y : OneSidedMarkovSpace T' ↦ ∫ z, f z ∂(μy y) :=
    continuous_integral_fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix f
  rw [← h_lim_eq, integral_map hπm.aemeasurable h_cont_int.measurable.aestronglyMeasurable]

/-- The family `fiberEquilibriumMeasure` forms a `IsFiberDisintegration` of
`sftMarkovMeasure P p.toMeasure` (`main.tex` Proposition 4.6). -/
theorem isFiberDisintegration_fiberEquilibriumMeasure (P : _root_.Matrix.rowStochastic ℝ≥0 A)
    (p : PMF A) (hp_inv : (_root_.Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (hmix : IsFibreMixing π hπ) :
    IsFiberDisintegration π hπ (sftMarkovMeasure P p.toMeasure)
      (fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix) := by
  let μ := sftMarkovMeasure P p.toMeasure
  let μy := fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix
  let ν := μ.map (oneSidedFactorMap π hπ)
  have hprob : ∀ y, IsProbabilityMeasure (μy y) :=
    isProbabilityMeasure_fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix
  have hmeas_μy : Measurable μy := Measure.measurable_of_measurable_coe μy
    fun _ hs ↦ measurable_fiberEquilibriumMeasure_apply P p hp_inv hp_pos π hπ hsurj hmix hs
  have hμ_eq : μ = ν.bind μy := by
    have _ : IsProbabilityMeasure (ν.bind μy) := ⟨by
      rw [Measure.bind_apply MeasurableSet.univ hmeas_μy.aemeasurable]
      simp [measure_univ]⟩
    refine ext_of_generate_finite (oneSidedCylinders P.val.supportRel)
      generateFrom_oneSidedCylinders (isPiSystem_oneSidedCylinders P.val.supportRel)
      (fun s hs ↦ ?_) (by simp)
    obtain ⟨n, w, rfl⟩ := mem_oneSidedCylinders_iff.mp hs
    let f : C(OneSidedMarkovSpace P.val.supportRel, ℝ) :=
      ⟨(oneSidedCylinder P.val.supportRel w).indicator 1,
        continuous_indicator_of_isClopen (isClopen_oneSidedCylinder P.val.supportRel w)⟩
    have heq := integral_sftMarkovMeasure_eq_fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj
      hmix f
    change ∫ x, (oneSidedCylinder P.val.supportRel w).indicator
        (1 : OneSidedMarkovSpace P.val.supportRel → ℝ) x ∂μ =
      ∫ y, ∫ x, (oneSidedCylinder P.val.supportRel w).indicator
        (1 : OneSidedMarkovSpace P.val.supportRel → ℝ) x ∂(μy y) ∂ν at heq
    simp_rw [integral_indicator_one (measurableSet_oneSidedCylinder _ _)] at heq
    rw [← Measure.bind_apply_real hmeas_μy.aemeasurable (measurableSet_oneSidedCylinder _ _)
      (Eventually.of_forall fun y ↦ measure_ne_top (μy y) _)] at heq
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _)
      (measure_ne_top (ν.bind μy) _)).mp heq
  refine isFiberDisintegration_iff.mpr ⟨hprob,
    fiberEquilibriumMeasure_compl_eq_zero P p hp_inv hp_pos π hπ hsurj hmix,
    fun _ hs ↦ measurable_fiberEquilibriumMeasure_apply P p hp_inv hp_pos π hπ hsurj hmix hs,
    fun f hf ↦ ?_⟩
  have hf_bind : Integrable f (ν.bind μy) := hμ_eq ▸ hf
  change ∫ x, f x ∂μ = ∫ y, ∫ x, f x ∂(μy y) ∂ν
  rw [hμ_eq, Measure.integral_bind hmeas_μy.aemeasurable hf_bind]

/-- **Proposition 4.6 (`main.tex`, `\label{integraleq}`)**: the unique non-homogeneous fibre
equilibrium states `fiberEquilibriumMeasure` form a `IsContinuousDisintegration` (CMD) of
`sftMarkovMeasure P p.toMeasure`. -/
theorem isContinuousDisintegration_fiberEquilibriumMeasure (P : _root_.Matrix.rowStochastic ℝ≥0 A)
    (p : PMF A) (hp_inv : (_root_.Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (hmix : IsFibreMixing π hπ) :
    IsContinuousDisintegration π hπ (sftMarkovMeasure P p.toMeasure)
      (fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix) :=
  ⟨isFiberDisintegration_fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix,
    continuous_integral_fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix⟩

end Proposition4_6
end ContinuousDisintegrationProp

/-! ### 2. Yoo's Theorem 2.3 (`§2.4`, `\label{thm:Yoo}`) -/

section YoosTheorem

private def spliceWordSeqLocal {A : Type*} (x₁ x₂ : ℕ → A) (t : ℕ) {k : ℕ}
    (cw : Fin (k + 1) → A) (j : ℕ) : A :=
  if j < t then x₁ j else if h : j ≤ t + k then cw ⟨j - t, by omega⟩ else x₂ j

private def spliceFiberPoint {A : Type*} {T : A → A → Prop} (x₁ x₂ : OneSidedMarkovSpace T) (t : ℕ)
    {k : ℕ} (cw : Fin (k + 1) → A) (hcw : IsMarkovWord T cw) (hc0 : cw 0 = x₁.1 t)
    (hck : cw (Fin.last k) = x₂.1 (t + k)) : OneSidedMarkovSpace T :=
  ⟨spliceWordSeqLocal x₁.1 x₂.1 t cw, fun r ↦ by
    dsimp only [spliceWordSeqLocal]
    by_cases hr1 : r + 1 < t
    · rw [ite_eq_left (by omega), ite_eq_left hr1]; exact x₁.2 r
    · by_cases hrt : r < t
      · have hreq : r + 1 = t := by omega
        rw [ite_eq_left hrt, ite_eq_right hr1, dite_eq_left (by omega),
          show (⟨r + 1 - t, _⟩ : Fin (k + 1)) = 0 from Fin.ext (by dsimp; omega), hc0, ← hreq]
        exact x₁.2 r
      · rw [ite_eq_right hrt, ite_eq_right hr1]
        by_cases hrk : r < t + k
        · rw [dite_eq_left (by omega), dite_eq_left (by omega)]
          have hstep := hcw ⟨r - t, by omega⟩
          rwa [show (⟨r - t, _⟩ : Fin k).castSucc = ⟨r - t, _⟩ from rfl,
            show (⟨r - t, _⟩ : Fin k).succ = ⟨r + 1 - t, _⟩ from Fin.ext (by dsimp; omega)]
            at hstep
        · by_cases hrek : r ≤ t + k
          · have hreq : r = t + k := by omega
            rw [dite_eq_left hrek, dite_eq_right (by omega),
              show (⟨r - t, _⟩ : Fin (k + 1)) = Fin.last k from Fin.ext (by dsimp; omega),
              hck, ← hreq]
            exact x₂.2 r
          · rw [dite_eq_right hrek, dite_eq_right (by omega)]; exact x₂.2 r⟩

private lemma exists_splice_of_agreesUpTo {A B : Type*} [Fintype A] [DecidableEq A]
    {T' : B → B → Prop} {P : _root_.Matrix.rowStochastic ℝ≥0 A}
    {π : A → B} {hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')} {k₀ : ℕ}
    (hk₀ : IsSubPositiveAt P.val.supportRel T' k₀ π) {z₁ z₂ : OneSidedMarkovSpace T'}
    {t : ℕ} (hagree : ∀ j ≤ t + k₀, z₁.1 j = z₂.1 j)
    {x₁ x₂ : OneSidedMarkovSpace P.val.supportRel}
    (hx₁ : x₁ ∈ oneSidedFactorFiber π hπ z₁) (hx₂ : x₂ ∈ oneSidedFactorFiber π hπ z₂) :
    ∃ w ∈ oneSidedFactorFiber π hπ z₂, ∀ j ≤ t, w.1 j = x₁.1 j := by
  let yw : Fin (k₀ + 1) → B := fun j ↦ z₁.1 (t + j.1)
  have hyw : IsAllowedWord T' yw := isAllowedWord_shift_slice z₁ t (k₀ + 1)
  let aw : Fin (k₀ + 1) → A := fun j ↦ x₁.1 (t + j.1)
  let bw : Fin (k₀ + 1) → A := fun j ↦ x₂.1 (t + j.1)
  have haw : IsAllowedWord P.val.supportRel aw := isAllowedWord_shift_slice x₁ t (k₀ + 1)
  have hbw : IsAllowedWord P.val.supportRel bw := isAllowedWord_shift_slice x₂ t (k₀ + 1)
  have hπa : ∀ j, π (aw j) = yw j := fun j ↦ mem_oneSidedFactorFiber_iff.mp hx₁ (t + j.1)
  have hπb : ∀ j, π (bw j) = yw j := fun j ↦
    (mem_oneSidedFactorFiber_iff.mp hx₂ (t + j.1)).trans
      (hagree (t + j.1) (Nat.add_le_add_left (Nat.le_of_lt_succ j.2) t)).symm
  obtain ⟨cw, hcw, hπc, hc0, hck⟩ := hk₀ yw hyw aw bw haw hbw hπa hπb
  let w := spliceFiberPoint x₁ x₂ t cw hcw.isMarkovWord hc0 hck
  refine ⟨w, mem_oneSidedFactorFiber_iff.mpr fun j ↦ ?_, fun j hj ↦ ?_⟩
  · dsimp only [w, spliceFiberPoint, spliceWordSeqLocal]
    split_ifs with hj1 hj2
    · exact (mem_oneSidedFactorFiber_iff.mp hx₁ j).trans (hagree j (by omega))
    · have hc := hπc ⟨j - t, by omega⟩
      dsimp only [yw] at hc
      rw [show t + (j - t) = j by omega] at hc
      exact hc.trans (hagree j hj2)
    · exact mem_oneSidedFactorFiber_iff.mp hx₂ j
  · dsimp only [w, spliceFiberPoint, spliceWordSeqLocal]
    rcases hj.lt_or_eq with hlt | rfl
    · rw [ite_eq_left hlt]
    · rw [ite_eq_right (lt_irrefl j), dite_eq_left (Nat.le_add_right j k₀)]
      exact (congrArg cw (Fin.ext (Nat.sub_self j))).trans hc0

section YoosTheoremBody
variable {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [TopologicalSpace A]
  [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] {T' : B → B → Prop}

section YoosBodyAux
variable [Finite B] [TopologicalSpace B] [DiscreteTopology B] [MeasurableSpace B] [BorelSpace B]

/-- **Uniform positivity of `relativeGFunction` (`main.tex` Theorem 2.3)**: under irreducible `P`,
surjectivity, and fibre mixing, `relativeGFunction` for `fiberEquilibriumMeasure` is uniformly
bounded below by a strictly positive constant. -/
theorem exists_pos_le_relativeGFunction_fiberEquilibriumMeasure [DecidableEq B]
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} (hP : IsIrreducible P) {π : A → B}
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (hmix : IsFibreMixing π hπ) :
    let p := stationaryPMF P hP
    let μy := fiberEquilibriumMeasure P p (invariant_stationaryPMF P hP)
      (stationaryPMF_pos P hP) π hπ hsurj hmix
    ∃ κ > 0, ∀ y : OneSidedMarkovSpace T', κ ≤ relativeGFunction P p π μy y := by
  classical
  intro p μy
  have hp_inv := invariant_stationaryPMF P hP
  have hp_pos := stationaryPMF_pos P hP
  obtain ⟨m, hm_pos, -⟩ := exists_uniform_nonhomogTransitivityIndex_le hmix
  let qMin := minBackwardRatio P p
  have hq_pos : 0 < qMin := minBackwardRatio_pos hp_pos
  refine ⟨qMin ^ (m + 2), pow_pos hq_pos (m + 2), fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := hsurj y
  let z := oneSidedMarkovShift T' y
  let a₀ := x.1 0
  let a₁ := x.1 1
  have ha₀_pi : π a₀ = y.1 0 := mem_oneSidedFactorFiber_iff.mp hx 0
  have ha₁_pi : π a₁ = y.1 1 := mem_oneSidedFactorFiber_iff.mp hx 1
  have ha_step : P.val.supportRel a₀ a₁ := x.2 0
  have ha₁_act : a₁ ∈ activeFiberAlphabet π hπ z 0 :=
    ⟨oneSidedMarkovShift _ x, mem_oneSidedFactorFiber_iff.mpr fun k ↦
      mem_oneSidedFactorFiber_iff.mp hx (k + 1), rfl⟩
  let fAtom : C(OneSidedMarkovSpace P.val.supportRel, ℝ) :=
    ⟨(oneSidedAtomSet P.val.supportRel a₁).indicator 1,
      continuous_indicator_of_isClopen
        ((isClopen_discrete {a₁}).preimage ((continuous_apply 0).comp continuous_subtype_val))⟩
  have hP_ge : ∀ w ∈ oneSidedFactorFiber π hπ z,
      qMin ^ (m + 1) ≤ fiberAveragingOp P p π hπ z m fAtom w := fun w hw ↦ by
    have hpos := hm_pos z 0 ⟨a₁, ha₁_act⟩ ⟨w.1 (m + 1), w, hw, by rw [Nat.zero_add]⟩
    rw [nonhomogMatrixProd_pos_iff_exists_one_path (fun n u v ↦ by
      classical rw [activeFiberMatrixSeq_apply]; split_ifs <;> simp)] at hpos
    obtain ⟨path, hp0, hplast, hpstep⟩ := hpos
    let u : Fin (m + 1) → A := fun j ↦ (path j.castSucc).1
    have hu_mem : u ∈ Finset.univ.filter (fun u : Fin (m + 1) → A ↦
        ∀ i, u i ∈ activeFiberAlphabet π hπ z i.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ by simpa using (path i.castSucc).2⟩
    have hu_mw : IsMarkovWord P.val.supportRel u := fun j ↦
      activeFiberMatrixSeq_eq_one_iff.mp (hpstep j.castSucc)
    have hu_w : P.val.supportRel (u (Fin.last m)) (w.1 (m + 1)) := by
      have hl := activeFiberMatrixSeq_eq_one_iff.mp (hpstep (Fin.last m))
      change P.val.supportRel (path (Fin.last m).castSucc).1 (path (Fin.last (m + 1))).1 at hl
      rwa [hplast] at hl
    have hu0 : (fiberSplice m u w).1 0 = a₁ := by
      rw [fiberSplice_val_le hu_mw hu_w (Nat.zero_le m)]
      exact congrArg Subtype.val hp0
    have hterm_val : (fiberPrefixWeight P p u (w.1 (m + 1)) /
          fiberPartitionFn P p π hπ z m (w.1 (m + 1))) * fAtom (fiberSplice m u w) =
        fiberPrefixWeight P p u (w.1 (m + 1)) / fiberPartitionFn P p π hπ z m (w.1 (m + 1)) := by
      have hf1 : fAtom (fiberSplice m u w) = 1 := Set.indicator_of_mem hu0 _
      rw [hf1, mul_one]
    have hterm_ge : qMin ^ (m + 1) ≤
        fiberPrefixWeight P p u (w.1 (m + 1)) / fiberPartitionFn P p π hπ z m (w.1 (m + 1)) := by
      calc qMin ^ (m + 1) ≤ fiberPrefixWeight P p u (w.1 (m + 1)) :=
            prod_ge_pow_of_isMarkovWord hu_mw hu_w
        _ = fiberPrefixWeight P p u (w.1 (m + 1)) / 1 := (div_one _).symm
        _ ≤ fiberPrefixWeight P p u (w.1 (m + 1)) /
              fiberPartitionFn P p π hπ z m (w.1 (m + 1)) :=
            div_le_div_of_nonneg_left (fiberPrefixWeight_nonneg P p u _)
              (fiberPartitionFn_pos_of_mem hp_pos π hπ hw)
              (fiberPartitionFn_le_one hp_inv hp_pos π hπ z m _)
    rw [fiberAveragingOp_eq_sum_div]
    refine hterm_ge.trans (hterm_val.symm.trans_le ?_)
    have hsum_nn : ∀ v ∈ Finset.univ.filter (fun u : Fin (m + 1) → A ↦
          ∀ i, u i ∈ activeFiberAlphabet π hπ z i.1),
        0 ≤ fiberPrefixWeight P p v (w.1 (m + 1)) /
            fiberPartitionFn P p π hπ z m (w.1 (m + 1)) * fAtom (fiberSplice m v w) :=
      fun v _ ↦ mul_nonneg
        (div_nonneg (fiberPrefixWeight_nonneg P p v _) (fiberPartitionFn_nonneg P p π hπ z m _))
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    exact Finset.single_le_sum hsum_nn hu_mem
  have hμz_ge : qMin ^ (m + 1) ≤ (μy z).real (oneSidedAtomSet P.val.supportRel a₁) := by
    have _ := isProbabilityMeasure_fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix z
    have heq_state := isFibreEquilibriumState_fiberEquilibriumMeasure P p hp_inv hp_pos π hπ
      hsurj hmix z
    have hint_f :
        (μy z).real (oneSidedAtomSet P.val.supportRel a₁) = ∫ w, fAtom w ∂(μy z) := by
      change (μy z).real _ =
        ∫ w, (oneSidedAtomSet P.val.supportRel a₁).indicator
          (1 : OneSidedMarkovSpace P.val.supportRel → ℝ) w ∂(μy z)
      rw [integral_indicator_one (measurableSet_oneSidedAtomSet _ _)]
    rw [hint_f, ← heq_state.integral_fiberAveragingOp m fAtom]
    have hae : ∀ᵐ w ∂(μy z), qMin ^ (m + 1) ≤ fiberAveragingOp P p π hπ z m fAtom w := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp heq_state.fiber_compl_eq_zero] with w hw
      exact hP_ge w (not_not.mp hw)
    have hint_op : Integrable (fiberAveragingOp P p π hπ z m fAtom) (μy z) :=
      (continuous_fiberAveragingOp P p π hπ z m fAtom.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc qMin ^ (m + 1) = ∫ _ : OneSidedMarkovSpace P.val.supportRel, qMin ^ (m + 1) ∂(μy z) := by
          simp
      _ ≤ ∫ w, fiberAveragingOp P p π hπ z m fAtom w ∂(μy z) :=
          integral_mono_ae (integrable_const _) hint_op hae
  have hdis := isFiberDisintegration_fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix
  rw [relativeGFunction_eq_sum_measureReal P p π hπ hdis]
  have ha₁_mem : a₁ ∈ Finset.univ.filter (fun a' : A ↦ π a' = y.1 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₁_pi⟩
  have ha₀_mem : a₀ ∈ Finset.univ.filter (fun a : A ↦ π a = y.1 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀_pi⟩
  have hterm_ge : qMin ^ (m + 2) ≤
      (∑ a ∈ Finset.univ.filter (fun a : A ↦ π a = y.1 0), markovBackwardRatio P p a a₁) *
        (μy z).real (oneSidedAtomSet P.val.supportRel a₁) := by
    have hq_nn : ∀ a : A, 0 ≤ markovBackwardRatio P p a a₁ := fun a ↦ by
      rw [markovBackwardRatio_apply]; positivity
    have hq_le_sum : qMin ≤
        ∑ a ∈ Finset.univ.filter (fun a : A ↦ π a = y.1 0), markovBackwardRatio P p a a₁ :=
      (minBackwardRatio_le_of_supportRel P p ha_step).trans
        (Finset.single_le_sum (fun a _ ↦ hq_nn a) ha₀_mem)
    rw [show m + 2 = (m + 1) + 1 by omega, pow_succ']
    exact mul_le_mul hq_le_sum hμz_ge (pow_nonneg hq_pos.le (m + 1))
      (Finset.sum_nonneg fun a _ ↦ hq_nn a)
  have hterm_nn : ∀ a' : A,
      0 ≤ (∑ a ∈ Finset.univ.filter (fun a : A ↦ π a = y.1 0), markovBackwardRatio P p a a') *
        (μy z).real (oneSidedAtomSet P.val.supportRel a') := fun a' ↦
    mul_nonneg (Finset.sum_nonneg fun a _ ↦ by rw [markovBackwardRatio_apply]; positivity)
      measureReal_nonneg
  exact hterm_ge.trans (Finset.single_le_sum (fun a' _ ↦ hterm_nn a') ha₁_mem)

end YoosBodyAux

/-- **Symbolic Hölder regularity of `relativeGFunction` (`main.tex` Theorem 2.3)**: under
irreducible `P`, surjectivity, and fibre mixing, `relativeGFunction` is `c`-Hölder for some
`c ∈ (0, 1)` with exponential cylinder variation decay `oneSidedVar n g ≤ C * c ^ n`. -/
theorem isOneSidedHolder_relativeGFunction_fiberEquilibriumMeasure [DecidableEq B]
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} (hP : IsIrreducible P) {π : A → B}
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (hmix : IsFibreMixing π hπ) :
    let p := stationaryPMF P hP
    let μy := fiberEquilibriumMeasure P p (invariant_stationaryPMF P hP)
      (stationaryPMF_pos P hP) π hπ hsurj hmix
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      IsOneSidedHolder c (relativeGFunction P p π μy) ∧
      ∃ C ≥ 0, ∀ n : ℕ, oneSidedVar n (relativeGFunction P p π μy) ≤ C * c ^ n := by
  classical
  intro p μy
  have hp_inv := invariant_stationaryPMF P hP
  have hp_pos := stationaryPMF_pos P hP
  obtain ⟨k₀, hk₀⟩ := hmix.isSubPositive
  obtain ⟨m, θ, hθ_mem, hcontr⟩ :=
    exists_contraction_fiberAveragingOp P p hp_inv hp_pos π hπ hsurj hmix
  let c : ℝ := θ ^ ((m + 1 : ℝ)⁻¹)
  have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hθ_mem.1 _
  have hc_lt : c < 1 := Real.rpow_lt_one hθ_mem.1.le hθ_mem.2 (inv_pos.mpr hm1_pos)
  have hc_pow : c ^ (m + 1) = θ := by
    dsimp only [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hθ_mem.1.le, Nat.cast_add_one,
      inv_mul_cancel₀ hm1_pos.ne', Real.rpow_one]
  let g := relativeGFunction P p π μy
  have hg_bound : ∀ y, |g y| ≤ 1 := fun y ↦
    abs_le.mpr ⟨by linarith [relativeGFunction_nonneg P p π μy y],
      relativeGFunction_le_one hp_inv hp_pos π
        (isProbabilityMeasure_fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix) y⟩
  let H : ℝ := 4 * (c ^ (m + k₀ + 3))⁻¹
  have hH_nn : 0 ≤ H := by positivity
  have hvar_bound : ∀ (n : ℕ) (y₁ y₂ : OneSidedMarkovSpace T'),
      OneSidedAgreesUpTo n y₁ y₂ → |g y₁ - g y₂| ≤ H * c ^ n := fun n y₁ y₂ hagree ↦ by
    by_cases hn : n < k₀ + 3
    · have hc_le : c ^ (m + k₀ + 3) ≤ c ^ n :=
        pow_le_pow_of_le_one hc_pos.le hc_lt.le (by omega)
      have h1 : (1 : ℝ) ≤ (c ^ (m + k₀ + 3))⁻¹ * c ^ n := by
        rwa [← div_eq_inv_mul, one_le_div (pow_pos hc_pos _)]
      have h2 : |g y₁ - g y₂| ≤ 2 := by
        linarith [abs_sub (g y₁) (g y₂), hg_bound y₁, hg_bound y₂]
      calc |g y₁ - g y₂| ≤ 2 := h2
        _ ≤ 4 * 1 := by norm_num
        _ ≤ 4 * ((c ^ (m + k₀ + 3))⁻¹ * c ^ n) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = H * c ^ n := by dsimp only [H]; ring
    · have hn' : k₀ + 3 ≤ n := le_of_not_gt hn
      let r : ℕ := n - (k₀ + 3)
      have hy0 : y₁.1 0 = y₂.1 0 := hagree 0 (by omega)
      let b₀ : B := y₁.1 0
      let z₁ := oneSidedMarkovShift T' y₁
      let z₂ := oneSidedMarkovShift T' y₂
      have hz_agree : ∀ j ≤ (r + 1) + k₀, z₁.1 j = z₂.1 j := fun j hj ↦
        hagree (j + 1) (by omega)
      obtain ⟨x₁, hx₁⟩ := hsurj z₁
      obtain ⟨x₂, hx₂⟩ := hsurj z₂
      obtain ⟨w, hw, hw_eq⟩ := exists_splice_of_agreesUpTo hk₀ hz_agree hx₁ hx₂
      have hw_r1 : w.1 (r + 1) = x₁.1 (r + 1) := hw_eq (r + 1) le_rfl
      have hact_eq : ∀ i ≤ r, activeFiberAlphabet π hπ z₁ i = activeFiberAlphabet π hπ z₂ i := by
        intro i hi
        ext a; constructor
        · rintro ⟨u, hu, rfl⟩
          obtain ⟨u', hu', hu'_eq⟩ := exists_splice_of_agreesUpTo hk₀
            (fun j hj ↦ hz_agree j (by omega)) hu hx₂
          exact ⟨u', hu', hu'_eq i (by omega)⟩
        · rintro ⟨u, hu, rfl⟩
          obtain ⟨u', hu', hu'_eq⟩ := exists_splice_of_agreesUpTo hk₀
            (fun j hj ↦ (hz_agree j (by omega)).symm) hu hx₁
          exact ⟨u', hu', hu'_eq i (by omega)⟩
      let φ : C(OneSidedMarkovSpace P.val.supportRel, ℝ) :=
        ⟨fiberBackwardWeight P p π b₀, continuous_fiberBackwardWeight P p π b₀⟩
      have hφ_bdd : ∀ x, |φ x| ≤ 1 := fun x ↦ by
        dsimp only [φ, ContinuousMap.coe_mk]
        exact abs_le.mpr ⟨by linarith [fiberBackwardWeight_nonneg P p π b₀ x],
          fiberBackwardWeight_le_one hp_inv hp_pos π b₀ x⟩
      have hφ_var : oneSidedVar 1 φ = 0 := by
        refine le_antisymm ?_ (oneSidedVar_nonneg 1 φ)
        rw [oneSidedVar_def]
        refine Real.sSup_le ?_ le_rfl
        rintro _ ⟨u₁, u₂, hu, rfl⟩
        have h0 : u₁.1 0 = u₂.1 0 := hu 0 Nat.one_pos
        simp [φ, fiberBackwardWeight_apply, h0]
      have hOp_eq : fiberAveragingOp P p π hπ z₁ r φ x₁ = fiberAveragingOp P p π hπ z₂ r φ w := by
        rw [fiberAveragingOp_eq_sum_div, fiberAveragingOp_eq_sum_div]
        have hfilt : Finset.univ.filter (fun a : Fin (r + 1) → A ↦
            ∀ i, a i ∈ activeFiberAlphabet π hπ z₁ i.1) =
            Finset.univ.filter (fun a : Fin (r + 1) → A ↦
              ∀ i, a i ∈ activeFiberAlphabet π hπ z₂ i.1) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact forall_congr' fun i ↦ by rw [hact_eq i.1 (Nat.le_of_lt_succ i.2)]
        have hpart : fiberPartitionFn P p π hπ z₁ r (x₁.1 (r + 1)) =
            fiberPartitionFn P p π hπ z₂ r (w.1 (r + 1)) := by
          rw [fiberPartitionFn_def, fiberPartitionFn_def, hfilt, hw_r1]
        rw [hfilt, hpart, hw_r1]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases ha : IsMarkovWord P.val.supportRel a ∧
            P.val.supportRel (a (Fin.last r)) (x₁.1 (r + 1))
        · have h0 : (fiberSplice r a x₁).1 0 = (fiberSplice r a w).1 0 := by
            rw [fiberSplice_val_le ha.1 ha.2 (Nat.zero_le r),
              fiberSplice_val_le ha.1 (hw_r1 ▸ ha.2) (Nat.zero_le r)]
          have hφ_eq : φ (fiberSplice r a x₁) = φ (fiberSplice r a w) := by
            simp [φ, fiberBackwardWeight_apply, h0]
          rw [hφ_eq]
        · rcases not_and_or.mp ha with hm | hs
          · rw [fiberPrefixWeight_eq_zero_of_not_isMarkovWord P p _ hm, zero_div, zero_mul,
              zero_mul]
          · rw [fiberPrefixWeight_eq_zero_of_not_step P p hs, zero_div, zero_mul, zero_mul]
      have h_est : ∀ (z : OneSidedMarkovSpace T') (x : OneSidedMarkovSpace P.val.supportRel),
          x ∈ oneSidedFactorFiber π hπ z →
            |fiberAveragingOp P p π hπ z r φ x - ∫ u, φ u ∂(μy z)| ≤ 2 * θ ^ (r / (m + 1)) := by
        intro z x hx
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨N, hN⟩ := tendsto_fiberAveragingOp_uniform P p hp_inv hp_pos π hπ hsurj hmix φ
          ε hε
        let n' := max r N
        have hc := hcontr z φ 1 zero_le_one hφ_bdd 0 r n' (le_max_left r N) x x hx hx
        rw [zero_add, zero_add, hφ_var, mul_zero, zero_add, mul_one, abs_sub_comm] at hc
        have hunif := hN n' (le_max_right r N) z x hx
        have htri : |fiberAveragingOp P p π hπ z r φ x - ∫ u, φ u ∂(μy z)| ≤
            |fiberAveragingOp P p π hπ z r φ x - fiberAveragingOp P p π hπ z n' φ x| +
              |fiberAveragingOp P p π hπ z n' φ x - ∫ u, φ u ∂(μy z)| := by
          simpa using abs_sub_le (fiberAveragingOp P p π hπ z r φ x)
            (fiberAveragingOp P p π hπ z n' φ x) (∫ u, φ u ∂(μy z))
        linarith
      have hg1 : g y₁ = ∫ u, φ u ∂(μy z₁) := rfl
      have hg2 : g y₂ = ∫ u, φ u ∂(μy z₂) := by
        change ∫ u, fiberBackwardWeight P p π (y₂.1 0) u ∂(μy z₂) = _; rw [← hy0]; rfl
      have he1 := h_est z₁ x₁ hx₁
      have he2 := h_est z₂ w hw
      have hdiff4 : |g y₁ - g y₂| ≤ 4 * θ ^ (r / (m + 1)) := by
        rw [hg1, hg2]
        rw [hOp_eq] at he1
        linarith [abs_sub_le (∫ u, φ u ∂(μy z₁)) (fiberAveragingOp P p π hπ z₂ r φ w)
          (∫ u, φ u ∂(μy z₂)), abs_sub_comm (fiberAveragingOp P p π hπ z₂ r φ w)
            (∫ u, φ u ∂(μy z₁))]
      have hpow_le : θ ^ (r / (m + 1)) ≤ (c ^ (m + k₀ + 3))⁻¹ * c ^ n := by
        have h_exp : n ≤ (r / (m + 1)) * (m + 1) + (m + k₀ + 3) := by
          have hrem : r % (m + 1) ≤ m := Nat.lt_succ_iff.mp (Nat.mod_lt r (Nat.succ_pos m))
          have hdiv : (r / (m + 1)) * (m + 1) + r % (m + 1) = r := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod r (m + 1)
          omega
        rw [← hc_pow, ← pow_mul, mul_comm (m + 1) (r / (m + 1)), ← div_eq_inv_mul,
          le_div_iff₀ (pow_pos hc_pos _), ← pow_add]
        exact pow_le_pow_of_le_one hc_pos.le hc_lt.le h_exp
      exact hdiff4.trans ((mul_le_mul_of_nonneg_left (a := (4 : ℝ)) hpow_le
        (by norm_num)).trans_eq (by dsimp only [H]; ring))
  obtain ⟨hg_hold, _, hg_semi, _⟩ := isOneSidedHolder_of_bounds hc_pos zero_le_one hH_nn hg_bound
    hvar_bound
  refine ⟨c, ⟨hc_pos, hc_lt⟩, hg_hold, H, hH_nn, fun n ↦ ?_⟩
  rw [oneSidedVar_def]
  refine Real.sSup_le ?_ (mul_nonneg hH_nn (pow_nonneg hc_pos.le n))
  rintro _ ⟨y₁, y₂, hy, rfl⟩
  exact hvar_bound n y₁ y₂ hy

/-- **Yoo's Theorem 2.3 with explicit relative $g$-function (`main.tex` `\label{thm:Yoo}`)**:
under irreducible `P`, surjective 1-block factor `π`, and fibre mixing, `ν = μ ∘ π⁻¹` is a
$g$-measure for `relativeGFunction P (stationaryPMF P hP) π μy`, where `μy` is the unique
continuous fibre disintegration of `μ`. -/
theorem isGMeasure_relativeGFunction_fiberEquilibriumMeasure [Fintype B] [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B] [MeasurableSpace B] [BorelSpace B]
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} (hP : IsIrreducible P) {π : A → B}
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (hmix : IsFibreMixing π hπ) :
    let p := stationaryPMF P hP
    let μy := fiberEquilibriumMeasure P p (invariant_stationaryPMF P hP)
      (stationaryPMF_pos P hP) π hπ hsurj hmix
    IsGMeasure T' (relativeGFunction P p π μy)
      ((sftMarkovMeasure P p.toMeasure).map (oneSidedFactorMap π hπ)) := by
  classical
  intro p μy
  have hcmd := isContinuousDisintegration_fiberEquilibriumMeasure P p
    (invariant_stationaryPMF P hP) (stationaryPMF_pos P hP) π hπ hsurj hmix
  obtain ⟨κ, hκ, hge⟩ := exists_pos_le_relativeGFunction_fiberEquilibriumMeasure hP hπ hsurj hmix
  exact hcmd.isGMeasure_factor_of_pos (invariant_stationaryPMF P hP) (stationaryPMF_pos P hP)
    fun y ↦ hκ.trans_le (hge y)

/-- **Yoo's Theorem 2.3 (`main.tex`, `\label{thm:Yoo}`, lines 352–361)**: if `π : Ω → Σ` is a
surjective fibre-mixing 1-block factor of an irreducible Markov measure `μ`, then `ν = μ ∘ π⁻¹` is
a $g$-measure for a Hölder continuous $g$-function with exponentially decaying variations. -/
theorem yoo_isGMeasure_factor [Fintype B] [TopologicalSpace B] [DiscreteTopology B]
    [MeasurableSpace B] [BorelSpace B] {P : _root_.Matrix.rowStochastic ℝ≥0 A}
    (hP : IsIrreducible P) {π : A → B} (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (hmix : IsFibreMixing π hπ) :
    let p := stationaryPMF P hP
    ∃ g : OneSidedMarkovSpace T' → ℝ,
      IsGMeasure T' g ((sftMarkovMeasure P p.toMeasure).map (oneSidedFactorMap π hπ)) ∧
      ∃ c ∈ Set.Ioo (0 : ℝ) 1, IsOneSidedHolder c g ∧
        ∃ C ≥ 0, ∀ n : ℕ, oneSidedVar n g ≤ C * c ^ n := by
  classical
  intro p
  let μy := fiberEquilibriumMeasure P p (invariant_stationaryPMF P hP)
    (stationaryPMF_pos P hP) π hπ hsurj hmix
  exact ⟨relativeGFunction P p π μy,
    isGMeasure_relativeGFunction_fiberEquilibriumMeasure hP hπ hsurj hmix,
    isOneSidedHolder_relativeGFunction_fiberEquilibriumMeasure hP hπ hsurj hmix⟩

end YoosTheoremBody
end YoosTheorem

/-! ### 3. Harris's Theorem 2.2 (`§2.2`, `\label{thm:harris}`) -/

section HarrisTheorem

/-- Every entrywise strictly positive row-stochastic matrix is irreducible. -/
theorem isIrreducible_of_forall_pos {A : Type*} [Fintype A] [DecidableEq A]
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} (hP_pos : ∀ a a' : A, 0 < P.val a a') :
    IsIrreducible P := by
  rw [Papers.arxiv_2101_00608.Matrix.rowStochastic.isIrreducible_iff,
    _root_.Matrix.isIrreducible_iff_exists_pow_pos (A := P.val.map (↑· : ℝ≥0 → ℝ))
      (fun _ _ ↦ NNReal.coe_nonneg _)]
  intro i j
  refine ⟨1, zero_lt_one, ?_⟩
  rw [pow_one, _root_.Matrix.map_apply]
  exact NNReal.coe_pos.mpr (hP_pos i j)

/-- A `1`-block factor map on a Markov shift with entrywise strictly positive transition matrix
`P > 0` is fibre mixing (with splicing lag `1`). -/
theorem isFibreMixing_of_forall_pos {A B : Type*} [Fintype A] [DecidableEq A] {T' : B → B → Prop}
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} (hP_pos : ∀ a a' : A, 0 < P.val a a')
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')) :
    IsFibreMixing π hπ := by
  intro y x x' hx hx' n
  refine ⟨1, ⟨fun k ↦ if k ≤ n then x.1 k else x'.1 k, fun k ↦
    _root_.Matrix.supportRel_iff.mpr (hP_pos _ _).ne'⟩,
    mem_oneSidedFactorFiber_iff.mpr fun k ↦ ?_,
    fun i hi ↦ ite_eq_left hi, fun j ↦ ite_eq_right (by omega)⟩
  dsimp only; split_ifs
  · exact mem_oneSidedFactorFiber_iff.mp hx k
  · exact mem_oneSidedFactorFiber_iff.mp hx' k

/-- **Harris's Theorem 2.2 (`main.tex`, `\label{thm:harris}`, lines 269–277)**: any surjective
1-block factor `ν = μ ∘ π⁻¹` of a stationary Markov measure with entrywise strictly positive
transition matrix `P > 0` is a $g$-measure satisfying `oneSidedVar n g ≤ C * c ^ n` for some
`0 < c < 1`. -/
theorem harris_isGMeasure_factor {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    [Fintype B] [TopologicalSpace B] [DiscreteTopology B]
    [MeasurableSpace B] [BorelSpace B] {T' : B → B → Prop}
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} (hP_pos : ∀ a a' : A, 0 < P.val a a')
    {π : A → B} (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) :
    let hP := isIrreducible_of_forall_pos hP_pos
    let p := stationaryPMF P hP
    ∃ g : OneSidedMarkovSpace T' → ℝ,
      IsGMeasure T' g ((sftMarkovMeasure P p.toMeasure).map (oneSidedFactorMap π hπ)) ∧
      ∃ c ∈ Set.Ioo (0 : ℝ) 1, IsOneSidedHolder c g ∧
        ∃ C ≥ 0, ∀ n : ℕ, oneSidedVar n g ≤ C * c ^ n :=
  yoo_isGMeasure_factor (isIrreducible_of_forall_pos hP_pos) hπ hsurj
    (isFibreMixing_of_forall_pos hP_pos π hπ)

/-- **Harris's Theorem 2.2 on full shifts**: when `P > 0` and `π : A → B` is surjective onto `B`,
the pushed-forward factor measure on `OneSidedMarkovSpace (FullRel B)` is a $g$-measure with
exponentially decaying variations. -/
theorem harris_isGMeasure_factor_fullRel {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    [Fintype B] [TopologicalSpace B] [DiscreteTopology B]
    [MeasurableSpace B] [BorelSpace B] {P : _root_.Matrix.rowStochastic ℝ≥0 A}
    (hP_pos : ∀ a a' : A, 0 < P.val a a') {π : A → B} (hπ_surj : Function.Surjective π) :
    let hP := isIrreducible_of_forall_pos hP_pos
    let p := stationaryPMF P hP
    let hπ : ∀ a a', P.val.supportRel a a' → FullRel B (π a) (π a') := fun _ _ _ ↦ trivial
    ∃ g : OneSidedMarkovSpace (FullRel B) → ℝ,
      IsGMeasure (FullRel B) g ((sftMarkovMeasure P p.toMeasure).map (oneSidedFactorMap π hπ)) ∧
      ∃ c ∈ Set.Ioo (0 : ℝ) 1, IsOneSidedHolder c g ∧
        ∃ C ≥ 0, ∀ n : ℕ, oneSidedVar n g ≤ C * c ^ n := by
  intro hP p hπ
  have hsurj : Function.Surjective (oneSidedFactorMap (T := P.val.supportRel)
      (T' := FullRel B) π hπ) := fun y ↦ by
    refine ⟨⟨fun n ↦ (hπ_surj (y.1 n)).choose,
        fun n ↦ _root_.Matrix.supportRel_iff.mpr (hP_pos _ _).ne'⟩,
      Subtype.ext (funext fun n ↦ (hπ_surj (y.1 n)).choose_spec)⟩
  exact harris_isGMeasure_factor hP_pos hπ hsurj

end HarrisTheorem

end Dynamics

end Papers.arxiv_2101_00608

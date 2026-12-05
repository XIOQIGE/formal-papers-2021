module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyuan Wu, Changbo Chen, "A Companion
   Curve Tracing Method for Rank-deficient Polynomial Systems", arXiv:2101.12453v1,
   https://arxiv.org/abs/2101.12453. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_12453.Defs
public import Papers.arxiv_2101_12453.Embeddings

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Refinement Elimination Ideal and Cubic Witness Example (Section 5)

Formalization of the algebraic elimination ideal and cubic witness example from Section 5
of Wenyuan Wu and Changbo Chen, *"A Companion Curve Tracing Method for
Rank-deficient Polynomial Systems"* (`arXiv:2101.12453v1`). The random-polynomial root-bound
estimate (Lemma 5.2) is formalized in `Papers.«arxiv-2101.12453».RootProbability`.

## Main declarations

- `elimVarSys`, `detJacX`, `elimIdeal`: parametric critical-point elimination system
  `F = {x - a + β · Jac_f^T f}` and its Jacobian determinant `\det(\partial F / \partial x)`.
- `lem_nonzeropoly`: existence of a nonzero elimination polynomial `φ(a, β) ∈ elimIdeal f`
  (Lemma 5.1).
- `ex709Poly`, `ex709Point`, `ex709Phi`, `ex709PhiMvPoly`, `ex709EvalAtPoint`,
  `ex709_criticalSys_eq`, `ex709_criticalSys_tenFour`, `ex709Phi_mem_specialized_elimIdeal`,
  `ex709_singular_implies_ex709Phi_eq_zero`, `ex709_exists_root`, `ex709_unique_pos_root`,
  `ex709_exists_singular_at_unique_pos_root`: verification of the cubic witness example
  `(x₁³ - x₂)²` at `a = (0, -1)`, elimination-ideal membership, unique positive root
  `β₀ ∈ (23, 24)`, and existence of a real singular point at `β₀`.

## Source correspondence

- Lemma 5.1 (Section 5): `elimVarSys`, `detJacX`, `elimIdeal`, `lem_nonzeropoly`.
- Example (Section 3 and Section 5): `ex709Poly`, `ex709Point`,
  `ex709Phi`, `ex709PhiMvPoly`, `ex709_criticalSys_eq`, `ex709_criticalSys_tenFour`,
  `ex709Phi_mem_specialized_elimIdeal`, `ex709_singular_implies_ex709Phi_eq_zero`,
  `ex709_exists_root`, `ex709_unique_pos_root`, `ex709_exists_singular_at_unique_pos_root`.

## Formalization notes

None in the results formalized in this module; discrepancies and repairs for the error-bound
corollaries (Corollary 5.3, Corollary 5.4, and Corollary 5.5 / Eq. (5.3)) are
formalized in `Papers.«arxiv-2101.12453».ErrorEstimates`.
-/

public section

noncomputable section

open MvPolynomial Set
open scoped BigOperators

namespace Papers.arxiv_2101_12453

section EliminationIdeal

variable {n k : ℕ}

/-- Parametric critical-point system `x - a + β · Jac_f^T f` in `ℝ[x, a, β]`, where
`Sum.inl i` encodes `x_i`, `Sum.inr (Sum.inl i)` encodes `a_i`, and `Sum.inr (Sum.inr ())`
encodes `β`. -/
def elimVarSys (f : Fin k → MvPolynomial (Fin n) ℝ) :
    Fin n → MvPolynomial (Fin n ⊕ (Fin n ⊕ Unit)) ℝ :=
  fun i ↦ MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr (Sum.inl i)) +
    MvPolynomial.X (Sum.inr (Sum.inr ())) *
      MvPolynomial.rename Sum.inl (jacTransposeMulPoly f i)

/-- Definitional unfolding of `elimVarSys`. -/
theorem elimVarSys_def (f : Fin k → MvPolynomial (Fin n) ℝ) (i : Fin n) :
    elimVarSys f i = MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr (Sum.inl i)) +
      MvPolynomial.X (Sum.inr (Sum.inr ())) *
        MvPolynomial.rename Sum.inl (jacTransposeMulPoly f i) := by
  rw [elimVarSys]

/-- Jacobian determinant `\det(\partial F / \partial x)` of `elimVarSys f` with respect to `x`. -/
def detJacX (f : Fin k → MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n ⊕ (Fin n ⊕ Unit)) ℝ :=
  (Matrix.of fun r l : Fin n ↦ MvPolynomial.pderiv (Sum.inl l) (elimVarSys f r)).det

/-- Definitional unfolding of `detJacX`. -/
theorem detJacX_def (f : Fin k → MvPolynomial (Fin n) ℝ) :
    detJacX f =
      (Matrix.of fun r l : Fin n ↦ MvPolynomial.pderiv (Sum.inl l) (elimVarSys f r)).det := by
  rw [detJacX]

/-- Elimination ideal `⟨F, \det(\partial F / \partial x)⟩ ⊆ ℝ[x, a, β]`. -/
def elimIdeal (f : Fin k → MvPolynomial (Fin n) ℝ) :
    Ideal (MvPolynomial (Fin n ⊕ (Fin n ⊕ Unit)) ℝ) :=
  Ideal.span (Set.range (elimVarSys f) ∪ {detJacX f})

/-- Definitional unfolding of `elimIdeal`. -/
theorem elimIdeal_def (f : Fin k → MvPolynomial (Fin n) ℝ) :
    elimIdeal f = Ideal.span (Set.range (elimVarSys f) ∪ {detJacX f}) := by
  rw [elimIdeal]

private def elimSubst (f : Fin k → MvPolynomial (Fin n) ℝ) :
    Fin n ⊕ (Fin n ⊕ Unit) → MvPolynomial (Fin n ⊕ Unit) ℝ
  | Sum.inl i => MvPolynomial.X (Sum.inl i)
  | Sum.inr (Sum.inl i) =>
      MvPolynomial.X (Sum.inl i) +
        MvPolynomial.X (Sum.inr ()) * MvPolynomial.rename Sum.inl (jacTransposeMulPoly f i)
  | Sum.inr (Sum.inr ()) => MvPolynomial.X (Sum.inr ())

private def elimHom (f : Fin k → MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n ⊕ (Fin n ⊕ Unit)) ℝ →ₐ[ℝ] MvPolynomial (Fin n ⊕ Unit) ℝ :=
  MvPolynomial.aeval (elimSubst f)

private def elimIncl : Fin n ⊕ Unit → Fin n ⊕ (Fin n ⊕ Unit)
  | Sum.inl i => Sum.inl i
  | Sum.inr u => Sum.inr (Sum.inr u)

private lemma elimHom_rename_elimIncl (f : Fin k → MvPolynomial (Fin n) ℝ)
    (q : MvPolynomial (Fin n ⊕ Unit) ℝ) :
    elimHom f (MvPolynomial.rename elimIncl q) = q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [elimHom]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp =>
      rw [map_mul, MvPolynomial.rename_X, map_mul, hp]
      rcases v with i | ⟨⟩ <;> simp [elimHom, elimIncl, elimSubst]

private lemma sub_rename_elimIncl_elimHom_mem (f : Fin k → MvPolynomial (Fin n) ℝ)
    (P : MvPolynomial (Fin n ⊕ (Fin n ⊕ Unit)) ℝ) :
    P - MvPolynomial.rename elimIncl (elimHom f P) ∈
      Ideal.span (Set.range (elimVarSys f)) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
      have hc : elimHom f (MvPolynomial.C c) = MvPolynomial.C c := (elimHom f).commutes c
      change MvPolynomial.C c -
          MvPolynomial.rename elimIncl (elimHom f (MvPolynomial.C c)) ∈
        Ideal.span (Set.range (elimVarSys f))
      rw [hc, MvPolynomial.rename_C, sub_self]
      exact Ideal.zero_mem _
  | add P Q hP hQ =>
      have hsub : P + Q - MvPolynomial.rename elimIncl (elimHom f (P + Q)) =
          (P - MvPolynomial.rename elimIncl (elimHom f P)) +
            (Q - MvPolynomial.rename elimIncl (elimHom f Q)) := by
        simp only [map_add]
        ring
      rw [hsub]
      exact Ideal.add_mem _ hP hQ
  | mul_X P v hP =>
      have hv : MvPolynomial.X v - MvPolynomial.rename elimIncl (elimHom f (MvPolynomial.X v)) ∈
          Ideal.span (Set.range (elimVarSys f)) := by
        rcases v with i | (i | ⟨⟩)
        · simp only [elimHom, aeval_X, elimSubst, MvPolynomial.rename_X, elimIncl, sub_self]
          exact Ideal.zero_mem _
        · have hren : MvPolynomial.rename elimIncl
              (MvPolynomial.rename Sum.inl (jacTransposeMulPoly f i)) =
              MvPolynomial.rename Sum.inl (jacTransposeMulPoly f i) := by
            rw [MvPolynomial.rename_rename]
            rfl
          have heq : MvPolynomial.X (Sum.inr (Sum.inl i)) -
              MvPolynomial.rename elimIncl (elimHom f (MvPolynomial.X (Sum.inr (Sum.inl i)))) =
              -(elimVarSys f i) := by
            simp only [elimHom, aeval_X, elimSubst, map_add, map_mul, MvPolynomial.rename_X,
              elimIncl, hren, elimVarSys_def]
            ring
          rw [heq]
          exact neg_mem (Ideal.subset_span ⟨i, rfl⟩)
        · simp only [elimHom, aeval_X, elimSubst, MvPolynomial.rename_X, elimIncl, sub_self]
          exact Ideal.zero_mem _
      have hmul : P * MvPolynomial.X v -
          MvPolynomial.rename elimIncl (elimHom f (P * MvPolynomial.X v)) =
          (P - MvPolynomial.rename elimIncl (elimHom f P)) * MvPolynomial.X v +
            MvPolynomial.rename elimIncl (elimHom f P) *
              (MvPolynomial.X v -
                MvPolynomial.rename elimIncl (elimHom f (MvPolynomial.X v))) := by
        simp only [map_mul]
        ring
      rw [hmul]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hP) (Ideal.mul_mem_left _ _ hv)

private lemma mem_elimIdeal_of_elimHom_eq_zero (f : Fin k → MvPolynomial (Fin n) ℝ)
    {P : MvPolynomial (Fin n ⊕ (Fin n ⊕ Unit)) ℝ} (hP : elimHom f P = 0) :
    P ∈ elimIdeal f := by
  have hmem := sub_rename_elimIncl_elimHom_mem f P
  rw [hP, map_zero, sub_zero] at hmem
  exact Ideal.span_mono Set.subset_union_left hmem

private lemma elimHom_detJacX_ne_zero (f : Fin k → MvPolynomial (Fin n) ℝ) :
    elimHom f (detJacX f) ≠ 0 := by
  intro hzero
  have heval0 : MvPolynomial.eval (fun _ : Fin n ⊕ Unit ↦ (0 : ℝ))
      (elimHom f (detJacX f)) = 0 := by
    rw [hzero, map_zero]
  let ev : MvPolynomial (Fin n ⊕ Unit) ℝ →+* ℝ :=
    MvPolynomial.eval₂Hom (RingHom.id ℝ) (fun _ : Fin n ⊕ Unit ↦ (0 : ℝ))
  have hev_det : ev (elimHom f (detJacX f)) =
      (Matrix.of fun r l : Fin n ↦
        ev (elimHom f (MvPolynomial.pderiv (Sum.inl l) (elimVarSys f r)))).det := by
    rw [detJacX_def]
    change ev ((elimHom f).toRingHom
      (Matrix.of fun r l : Fin n ↦ MvPolynomial.pderiv (Sum.inl l) (elimVarSys f r)).det) = _
    rw [RingHom.map_det, RingHom.map_det]
    rfl
  have hentry : ∀ r l : Fin n,
      ev (elimHom f (MvPolynomial.pderiv (Sum.inl l) (elimVarSys f r))) =
        (1 : Matrix (Fin n) (Fin n) ℝ) r l := by
    intro r l
    have hp : MvPolynomial.pderiv (Sum.inl l) (elimVarSys f r) =
        (if r = l then 1 else 0) + MvPolynomial.X (Sum.inr (Sum.inr ())) *
          MvPolynomial.pderiv (Sum.inl l)
            (MvPolynomial.rename Sum.inl (jacTransposeMulPoly f r)) := by
      rw [elimVarSys_def, map_add, map_sub, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X,
        MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
      by_cases hrl : r = l
      · subst hrl
        simp
      · simp [hrl]
    rw [hp, map_add, map_mul, map_add, map_mul]
    have hX0 : ev (elimHom f (MvPolynomial.X (Sum.inr (Sum.inr ())))) = 0 := by
      simp [ev, elimHom, elimSubst]
    rw [hX0, zero_mul, add_zero]
    by_cases hrl : r = l
    · subst hrl
      simp
    · simp [hrl]
  have hmat : (Matrix.of fun r l : Fin n ↦
      ev (elimHom f (MvPolynomial.pderiv (Sum.inl l) (elimVarSys f r)))) = 1 := by
    ext r l
    exact hentry r l
  have heval1 : ev (elimHom f (detJacX f)) = 1 := by
    rw [hev_det, hmat, Matrix.det_one]
  have hev_eq : ev (elimHom f (detJacX f)) =
      MvPolynomial.eval (fun _ : Fin n ⊕ Unit ↦ (0 : ℝ)) (elimHom f (detJacX f)) :=
    rfl
  rw [hev_eq, heval0] at heval1
  exact zero_ne_one heval1

private lemma totalDegree_aeval_le {α β : Type*} (g : α → MvPolynomial β ℝ) (d : ℕ)
    (hg : ∀ a, (g a).totalDegree ≤ d) (p : MvPolynomial α ℝ) :
    (MvPolynomial.aeval g p).totalDegree ≤ d * p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs ↦ ?_
  rw [MvPolynomial.aeval_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ a ∈ s.support, (g a ^ s a).totalDegree
      ≤ ∑ a ∈ s.support, s a * (g a).totalDegree :=
        Finset.sum_le_sum fun a _ ↦ MvPolynomial.totalDegree_pow _ _
    _ ≤ ∑ a ∈ s.support, s a * d :=
        Finset.sum_le_sum fun a _ ↦ Nat.mul_le_mul_left (s a) (hg a)
    _ = d * (s.sum fun _ e ↦ e) := by
        rw [Finsupp.sum, ← Finset.sum_mul, mul_comm]
    _ ≤ d * p.totalDegree := Nat.mul_le_mul_left d (MvPolynomial.le_totalDegree hs)

private lemma choose_sub_choose_le {M δ m : ℕ} (hm : 1 ≤ m) (hδ : δ ≤ M) :
    Nat.choose (M + m) m - Nat.choose (M - δ + m) m ≤
      δ * Nat.choose (M + m - 1) (m - 1) := by
  induction δ generalizing M with
  | zero => simp
  | succ δ ih =>
      have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by omega)
      have hstep : Nat.choose (M + m) m - Nat.choose (M - 1 + m) m =
          Nat.choose (M + m - 1) (m - 1) := by
        have hm2 : M - 1 + m + 1 = M + m := by omega
        have hch := Nat.choose_succ_left (M - 1 + m) m hm
        rw [hm2] at hch
        have harg : M - 1 + m = M + m - 1 := by omega
        rw [harg] at hch
        have hdiff := Nat.eq_sub_of_add_eq hch.symm
        rw [harg]
        exact hdiff.symm
      have ih' := ih (M := M - 1) (by omega)
      have hmon : Nat.choose (M - 1 + m - 1) (m - 1) ≤ Nat.choose (M + m - 1) (m - 1) :=
        Nat.choose_le_choose (m - 1) (by omega)
      have hsplit : M - (δ + 1) + m = (M - 1) - δ + m := by omega
      have hle : Nat.choose (M - 1 + m) m ≤ Nat.choose (M + m) m :=
        Nat.choose_le_choose m (by omega)
      have hle2 : Nat.choose ((M - 1) - δ + m) m ≤ Nat.choose (M - 1 + m) m :=
        Nat.choose_le_choose m (by omega)
      rw [hsplit]
      calc Nat.choose (M + m) m - Nat.choose ((M - 1) - δ + m) m
          = (Nat.choose (M + m) m - Nat.choose (M - 1 + m) m) +
              (Nat.choose (M - 1 + m) m - Nat.choose ((M - 1) - δ + m) m) := by omega
        _ ≤ Nat.choose (M + m - 1) (m - 1) + δ * Nat.choose (M - 1 + m - 1) (m - 1) := by
            rw [hstep]
            exact Nat.add_le_add_left ih' _
        _ ≤ Nat.choose (M + m - 1) (m - 1) + δ * Nat.choose (M + m - 1) (m - 1) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ hmon) _
        _ = (δ + 1) * Nat.choose (M + m - 1) (m - 1) := by ring

private lemma factorial_mul_choose_le_pow (k r : ℕ) :
    Nat.factorial r * Nat.choose k r ≤ k ^ r := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow k r

private lemma pow_le_factorial_mul_choose (N m : ℕ) :
    N ^ m ≤ Nat.factorial m * Nat.choose (N + m) m := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  have h := Nat.pow_sub_le_descFactorial (N + m) m
  have heq : N + m + 1 - m = N + 1 := by omega
  rw [heq] at h
  exact (Nat.pow_le_pow_left (Nat.le_succ N) m).trans h

private lemma choose_degree_ineq {d δ m N : ℕ} (hm : 1 ≤ m) (hδ : δ ≤ d * N)
    (hNm : m ≤ N) (hNbd : δ * m * (d + 1) ^ (m - 1) < N) :
    Nat.choose (d * N + m) m < Nat.choose (N + m) m + Nat.choose (d * N - δ + m) m := by
  have hdiff : Nat.choose (d * N + m) m - Nat.choose (d * N - δ + m) m <
      Nat.choose (N + m) m := by
    refine Nat.lt_of_mul_lt_mul_left (a := Nat.factorial m) ?_
    have h1 := Nat.mul_le_mul_left (Nat.factorial m) (choose_sub_choose_le hm hδ)
    have hfac : Nat.factorial m = m * Nat.factorial (m - 1) :=
      (Nat.mul_factorial_pred (Nat.ne_of_gt hm)).symm
    have h2 : Nat.factorial m * (δ * Nat.choose (d * N + m - 1) (m - 1)) =
        δ * m * (Nat.factorial (m - 1) * Nat.choose (d * N + m - 1) (m - 1)) := by
      rw [hfac]
      ring
    have h3 : δ * m * (Nat.factorial (m - 1) * Nat.choose (d * N + m - 1) (m - 1)) ≤
        δ * m * (d * N + m - 1) ^ (m - 1) :=
      Nat.mul_le_mul_left _ (factorial_mul_choose_le_pow _ _)
    have h4 : δ * m * (d * N + m - 1) ^ (m - 1) ≤ δ * m * ((d + 1) * N) ^ (m - 1) := by
      refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
      rw [add_mul, one_mul]
      omega
    have h5 : δ * m * ((d + 1) * N) ^ (m - 1) =
        δ * m * (d + 1) ^ (m - 1) * N ^ (m - 1) := by
      rw [mul_pow]
      ring
    have hNpos : 0 < N := lt_of_lt_of_le hm hNm
    have h6 : δ * m * (d + 1) ^ (m - 1) * N ^ (m - 1) < N * N ^ (m - 1) :=
      Nat.mul_lt_mul_of_pos_right hNbd (Nat.pow_pos hNpos)
    have h7 : N * N ^ (m - 1) = N ^ m := by
      conv_rhs => rw [← Nat.sub_add_cancel hm, pow_succ']
    have h8 : N ^ m ≤ Nat.factorial m * Nat.choose (N + m) m :=
      pow_le_factorial_mul_choose N m
    exact lt_of_le_of_lt (h1.trans (h2 ▸ h3.trans (h4.trans h5.le)))
      (h6.trans_le (h7 ▸ h8))
  omega

/-- **Lemma 5.1.** For every polynomial system
`f : Fin k → MvPolynomial (Fin n) ℝ`, the elimination ideal `elimIdeal f` contains
`rename Sum.inr φ` for some nonzero polynomial `φ ∈ ℝ[a, β]`. -/
theorem lem_nonzeropoly (f : Fin k → MvPolynomial (Fin n) ℝ) :
    ∃ φ : MvPolynomial (Fin n ⊕ Unit) ℝ, φ ≠ 0 ∧ MvPolynomial.rename Sum.inr φ ∈ elimIdeal f := by
  classical
  let D : MvPolynomial (Fin n ⊕ Unit) ℝ := elimHom f (detJacX f)
  have hD : D ≠ 0 := elimHom_detJacX_ne_zero f
  by_cases hdeg : D.totalDegree = 0
  · set c0 : ℝ := D.coeff 0
    have hD_eq : D = MvPolynomial.C c0 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
    have hc_ne : c0 ≠ 0 := by
      intro h0
      apply hD
      rw [hD_eq, h0, map_zero]
    refine ⟨1, one_ne_zero, ?_⟩
    have hker : elimHom f (MvPolynomial.rename Sum.inr (1 : MvPolynomial (Fin n ⊕ Unit) ℝ) -
        MvPolynomial.C c0⁻¹ * detJacX f) = 0 := by
      simp only [map_sub, map_one, map_mul]
      have hC : elimHom f (MvPolynomial.C c0⁻¹) = MvPolynomial.C c0⁻¹ :=
        (elimHom f).commutes _
      rw [hC]
      change 1 - MvPolynomial.C c0⁻¹ * D = 0
      rw [hD_eq, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, sub_self]
    have hmem := mem_elimIdeal_of_elimHom_eq_zero f hker
    have hdet : MvPolynomial.C c0⁻¹ * detJacX f ∈ elimIdeal f :=
      Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_union_right _ rfl))
    have hsum := Ideal.add_mem _ hmem hdet
    simpa [sub_add_cancel] using hsum
  · set δ := D.totalDegree
    set d : ℕ := max 1 (1 + Finset.univ.sup fun i : Fin n ↦ (jacTransposeMulPoly f i).totalDegree)
    have hd_pos : 1 ≤ d := le_max_left _ _
    have hsubst_deg : ∀ v : Fin n ⊕ Unit, (elimSubst f (Sum.inr v)).totalDegree ≤ d := by
      intro v
      rcases v with i | ⟨⟩
      · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · rw [MvPolynomial.totalDegree_X]
          exact hd_pos
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X]
          have hren :
              (MvPolynomial.rename (Sum.inl : Fin n → Fin n ⊕ Unit)
                (jacTransposeMulPoly f i)).totalDegree ≤
                Finset.univ.sup fun j : Fin n ↦ (jacTransposeMulPoly f j).totalDegree :=
            (MvPolynomial.totalDegree_rename_le _ _).trans
              (Finset.le_sup (f := fun j ↦ (jacTransposeMulPoly f j).totalDegree)
                (Finset.mem_univ i))
          exact (Nat.add_le_add_left hren 1).trans (le_max_right _ _)
      · simp only [elimSubst, MvPolynomial.totalDegree_X]
        exact hd_pos
    have hhom_deg : ∀ φ : MvPolynomial (Fin n ⊕ Unit) ℝ,
        (elimHom f (MvPolynomial.rename Sum.inr φ)).totalDegree ≤ d * φ.totalDegree := by
      intro φ
      have heq : elimHom f (MvPolynomial.rename Sum.inr φ) =
          MvPolynomial.aeval (fun v ↦ elimSubst f (Sum.inr v)) φ := by
        induction φ using MvPolynomial.induction_on with
        | C c => simp [elimHom]
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p v hp =>
            rw [map_mul, MvPolynomial.rename_X, map_mul, hp, map_mul, MvPolynomial.aeval_X]
            simp [elimHom]
      rw [heq]
      exact totalDegree_aeval_le _ d hsubst_deg φ
    set m : ℕ := n + 1
    have hm_card : Fintype.card (Fin n ⊕ Unit) = m := by simp [m]
    have hm_pos : 1 ≤ m := by omega
    set N : ℕ := max (max m δ) (δ * m * (d + 1) ^ (m - 1) + 1)
    have hNm : m ≤ N := (le_max_left _ _).trans (le_max_left _ _)
    have hNδ : δ ≤ N := (le_max_right _ _).trans (le_max_left _ _)
    have hNbd : δ * m * (d + 1) ^ (m - 1) < N :=
      Nat.lt_of_succ_le (le_max_right _ _)
    have hδ_le_dN : δ ≤ d * N := hNδ.trans (Nat.le_mul_of_pos_left N hd_pos)
    let V := MvPolynomial.restrictTotalDegree (Fin n ⊕ Unit) ℝ N
    let W₁ := MvPolynomial.restrictTotalDegree (Fin n ⊕ Unit) ℝ (d * N - δ)
    let W := MvPolynomial.restrictTotalDegree (Fin n ⊕ Unit) ℝ (d * N)
    let S : V × W₁ →ₗ[ℝ] W :=
      { toFun := fun p ↦ ⟨elimHom f (MvPolynomial.rename Sum.inr p.1.1) - D * p.2.1, by
          rw [MvPolynomial.mem_restrictTotalDegree]
          have hp1 := p.1.2
          rw [MvPolynomial.mem_restrictTotalDegree] at hp1
          have h1 : (elimHom f (MvPolynomial.rename Sum.inr p.1.1)).totalDegree ≤ d * N :=
            (hhom_deg p.1.1).trans (Nat.mul_le_mul_left d hp1)
          have h2 : (D * p.2.1).totalDegree ≤ d * N := by
            refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            have hq := p.2.2
            rw [MvPolynomial.mem_restrictTotalDegree] at hq
            omega
          have hneg : (-(D * p.2.1)).totalDegree = (D * p.2.1).totalDegree := by
            rw [← neg_one_smul ℝ]
            refine le_antisymm (MvPolynomial.totalDegree_smul_le _ _) ?_
            simpa using MvPolynomial.totalDegree_smul_le (-1 : ℝ) (-(D * p.2.1))
          rw [sub_eq_add_neg]
          exact (MvPolynomial.totalDegree_add _ _).trans (max_le h1 (hneg.le.trans h2)) ⟩
        map_add' := fun p q ↦ Subtype.ext (by simp [map_add]; ring)
        map_smul' := fun c p ↦ Subtype.ext (by simp [Algebra.smul_def]; ring) }
    have hfinV : Module.Finite ℝ V := Module.finite_of_finrank_pos (by
      rw [TauCeti.finrank_restrictTotalDegree, hm_card]
      exact Nat.choose_pos (by omega))
    have hfinW1 : Module.Finite ℝ W₁ := Module.finite_of_finrank_pos (by
      rw [TauCeti.finrank_restrictTotalDegree, hm_card]
      exact Nat.choose_pos (by omega))
    have hfinW : Module.Finite ℝ W := Module.finite_of_finrank_pos (by
      rw [TauCeti.finrank_restrictTotalDegree, hm_card]
      exact Nat.choose_pos (by omega))
    have hdim_lt : Module.finrank ℝ W < Module.finrank ℝ (V × W₁) := by
      rw [Module.finrank_prod, TauCeti.finrank_restrictTotalDegree,
        TauCeti.finrank_restrictTotalDegree, TauCeti.finrank_restrictTotalDegree, hm_card]
      exact choose_degree_ineq hm_pos hδ_le_dN hNm hNbd
    have hrk := LinearMap.finrank_range_add_finrank_ker S
    have hrg : Module.finrank ℝ (LinearMap.range S) ≤ Module.finrank ℝ W :=
      Submodule.finrank_le _
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker S) := by omega
    have hker_ne : LinearMap.ker S ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hker_pos
      exact Nat.lt_irrefl 0 hker_pos
    obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hSz : elimHom f (MvPolynomial.rename Sum.inr z.1.1) = D * z.2.1 := by
      have h0 : (S z).1 = 0 := congrArg Subtype.val hz_mem
      exact sub_eq_zero.mp h0
    have hphi_ne : z.1.1 ≠ 0 := by
      intro hphi0
      rw [hphi0, map_zero, map_zero] at hSz
      rcases mul_eq_zero.mp hSz.symm with hD0 | hq0
      · exact hD hD0
      · apply hz_ne
        ext <;> simp [hphi0, hq0]
    refine ⟨z.1.1, hphi_ne, ?_⟩
    have hker2 : elimHom f (MvPolynomial.rename Sum.inr z.1.1 -
        MvPolynomial.rename elimIncl z.2.1 * detJacX f) = 0 := by
      rw [map_sub, map_mul, elimHom_rename_elimIncl, hSz]
      change D * z.2.1 - z.2.1 * D = 0
      ring
    have hmem2 := mem_elimIdeal_of_elimHom_eq_zero f hker2
    have hdet2 : MvPolynomial.rename elimIncl z.2.1 * detJacX f ∈ elimIdeal f :=
      Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_union_right _ rfl))
    have hsum2 := Ideal.add_mem _ hmem2 hdet2
    simpa [sub_add_cancel] using hsum2

end EliminationIdeal

section ExampleL709

/-- Polynomial `f = (x₁³ - x₂)²` from Section 3 and Section 5. -/
def ex709Poly : MvPolynomial (Fin 2) ℝ :=
  (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 1) ^ 2

/-- Reference point `a = (0, -1)` from Section 3 and Section 5. -/
def ex709Point : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, -1]

/-- Elimination polynomial `φ(a, β)` in `β` at `a = (0, -1)` (Section 5). -/
def ex709Phi (β : ℝ) : ℝ :=
  2082930190011 * β ^ 5 - 47659837219452 * β ^ 4 - 19398995284788 * β ^ 3 -
    3070008000000 * β ^ 2 - 207900000000 * β - 5000000000

/-- Definitional unfolding of `ex709Phi`. -/
theorem ex709Phi_def (β : ℝ) :
    ex709Phi β = 2082930190011 * β ^ 5 - 47659837219452 * β ^ 4 - 19398995284788 * β ^ 3 -
      3070008000000 * β ^ 2 - 207900000000 * β - 5000000000 := by
  rw [ex709Phi]

/-- Polynomial representative of `ex709Phi` in `ℝ[x, β]` (`Sum.inr ()` encodes `β`). -/
def ex709PhiMvPoly : MvPolynomial (Fin 2 ⊕ Unit) ℝ :=
  2082930190011 * MvPolynomial.X (Sum.inr ()) ^ 5 -
    47659837219452 * MvPolynomial.X (Sum.inr ()) ^ 4 -
    19398995284788 * MvPolynomial.X (Sum.inr ()) ^ 3 -
    3070008000000 * MvPolynomial.X (Sum.inr ()) ^ 2 -
    207900000000 * MvPolynomial.X (Sum.inr ()) - 5000000000

/-- Definitional unfolding of `ex709PhiMvPoly`. -/
theorem ex709PhiMvPoly_def :
    ex709PhiMvPoly =
      2082930190011 * MvPolynomial.X (Sum.inr ()) ^ 5 -
        47659837219452 * MvPolynomial.X (Sum.inr ()) ^ 4 -
        19398995284788 * MvPolynomial.X (Sum.inr ()) ^ 3 -
        3070008000000 * MvPolynomial.X (Sum.inr ()) ^ 2 -
        207900000000 * MvPolynomial.X (Sum.inr ()) - 5000000000 := by
  rw [ex709PhiMvPoly]

/-- Specialization algebra map `ℝ[x, a, β] →ₐ[ℝ] ℝ[x, β]` evaluating `a` at `ex709Point`. -/
def ex709EvalAtPoint :
    MvPolynomial (Fin 2 ⊕ (Fin 2 ⊕ Unit)) ℝ →ₐ[ℝ] MvPolynomial (Fin 2 ⊕ Unit) ℝ :=
  MvPolynomial.aeval fun v ↦ match v with
    | Sum.inl i => MvPolynomial.X (Sum.inl i)
    | Sum.inr (Sum.inl i) => MvPolynomial.C (ex709Point i)
    | Sum.inr (Sum.inr ()) => MvPolynomial.X (Sum.inr ())

private lemma pderiv_zero_ex709Poly :
    MvPolynomial.pderiv (0 : Fin 2) ex709Poly =
      6 * MvPolynomial.X 0 ^ 2 * (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 1) := by
  rw [ex709Poly, MvPolynomial.pderiv_pow, map_sub, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
  simp
  ring

private lemma pderiv_one_ex709Poly :
    MvPolynomial.pderiv (1 : Fin 2) ex709Poly =
      -2 * (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 1) := by
  rw [ex709Poly, MvPolynomial.pderiv_pow, map_sub, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
  simp

/-- Exact polynomial formulas of `criticalSys ![ex709Poly] β a` (Section 5). -/
theorem ex709_criticalSys_eq (β : ℝ) (a : Fin 2 → ℝ) :
    criticalSys ![ex709Poly] β a 0 =
      6 * MvPolynomial.C β * MvPolynomial.X 0 ^ 11 -
        18 * MvPolynomial.C β * MvPolynomial.X 0 ^ 8 * MvPolynomial.X 1 +
        18 * MvPolynomial.C β * MvPolynomial.X 0 ^ 5 * MvPolynomial.X 1 ^ 2 -
        6 * MvPolynomial.C β * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 3 -
        MvPolynomial.C (a 0) + MvPolynomial.X 0 ∧
    criticalSys ![ex709Poly] β a 1 =
      -2 * MvPolynomial.C β * MvPolynomial.X 0 ^ 9 +
        6 * MvPolynomial.C β * MvPolynomial.X 0 ^ 6 * MvPolynomial.X 1 -
        6 * MvPolynomial.C β * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 +
        2 * MvPolynomial.C β * MvPolynomial.X 1 ^ 3 -
        MvPolynomial.C (a 1) + MvPolynomial.X 1 := by
  constructor
  · rw [criticalSys_def, jacTransposeMulPoly_def, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero]
    rw [pderiv_zero_ex709Poly, ex709Poly]
    ring
  · rw [criticalSys_def, jacTransposeMulPoly_def, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero]
    rw [pderiv_one_ex709Poly, ex709Poly]
    ring

/-- Explicit coefficients of `criticalSys ![ex709Poly] 10000 ex709Point.ofLp` (Section 3). -/
theorem ex709_criticalSys_tenFour :
    criticalSys ![ex709Poly] 10000 ex709Point.ofLp 0 =
      60000 * MvPolynomial.X 0 ^ 11 - 180000 * MvPolynomial.X 0 ^ 8 * MvPolynomial.X 1 +
        180000 * MvPolynomial.X 0 ^ 5 * MvPolynomial.X 1 ^ 2 -
        60000 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 3 + MvPolynomial.X 0 ∧
    criticalSys ![ex709Poly] 10000 ex709Point.ofLp 1 =
      -20000 * MvPolynomial.X 0 ^ 9 + 60000 * MvPolynomial.X 0 ^ 6 * MvPolynomial.X 1 -
        60000 * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 + 20000 * MvPolynomial.X 1 ^ 3 +
        MvPolynomial.X 1 + 1 := by
  obtain ⟨h0, h1⟩ := ex709_criticalSys_eq 10000 ex709Point.ofLp
  have ha0 : ex709Point.ofLp 0 = 0 := rfl
  have ha1 : ex709Point.ofLp 1 = -1 := rfl
  rw [h0, h1, ha0, ha1]
  simp only [map_zero, map_neg, map_one, sub_zero, sub_neg_eq_add]
  have hC : (MvPolynomial.C (10000 : ℝ) : MvPolynomial (Fin 2) ℝ) = 10000 :=
    map_ofNat (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ) 10000
  rw [hC]
  constructor <;> ring

private lemma ex709EvalAtPoint_elimVarSys_zero :
    ex709EvalAtPoint (elimVarSys ![ex709Poly] 0) =
      MvPolynomial.X (Sum.inl 0) + 6 * MvPolynomial.X (Sum.inr ()) *
        MvPolynomial.X (Sum.inl 0) ^ 2 *
        (MvPolynomial.X (Sum.inl 0) ^ 3 - MvPolynomial.X (Sum.inl 1)) ^ 3 := by
  have ha0 : ex709Point 0 = 0 := rfl
  rw [elimVarSys_def, jacTransposeMulPoly_def, Fin.sum_univ_one]
  dsimp only [Matrix.cons_val_zero]
  rw [pderiv_zero_ex709Poly, ex709Poly]
  simp [ex709EvalAtPoint, ha0, map_ofNat]
  ring

private lemma ex709EvalAtPoint_elimVarSys_one :
    ex709EvalAtPoint (elimVarSys ![ex709Poly] 1) =
      MvPolynomial.X (Sum.inl 1) + 1 -
        2 * MvPolynomial.X (Sum.inr ()) *
          (MvPolynomial.X (Sum.inl 0) ^ 3 - MvPolynomial.X (Sum.inl 1)) ^ 3 := by
  have ha1 : ex709Point 1 = -1 := rfl
  rw [elimVarSys_def, jacTransposeMulPoly_def, Fin.sum_univ_one]
  dsimp only [Matrix.cons_val_zero]
  rw [pderiv_one_ex709Poly, ex709Poly]
  simp [ex709EvalAtPoint, ha1, map_ofNat]
  ring

private lemma ex709EvalAtPoint_detJacX :
    ex709EvalAtPoint (detJacX ![ex709Poly]) =
      72 * MvPolynomial.X (Sum.inr ()) ^ 2 *
          (MvPolynomial.X (Sum.inl 0) ^ 3 - MvPolynomial.X (Sum.inl 1)) ^ 5 *
          MvPolynomial.X (Sum.inl 0) +
        12 * MvPolynomial.X (Sum.inr ()) *
          (MvPolynomial.X (Sum.inl 0) ^ 3 - MvPolynomial.X (Sum.inl 1)) ^ 3 *
          MvPolynomial.X (Sum.inl 0) +
        54 * MvPolynomial.X (Sum.inr ()) *
          (MvPolynomial.X (Sum.inl 0) ^ 3 - MvPolynomial.X (Sum.inl 1)) ^ 2 *
          MvPolynomial.X (Sum.inl 0) ^ 4 +
        6 * MvPolynomial.X (Sum.inr ()) *
          (MvPolynomial.X (Sum.inl 0) ^ 3 - MvPolynomial.X (Sum.inl 1)) ^ 2 + 1 := by
  have hj0 : elimVarSys ![ex709Poly] 0 =
      MvPolynomial.X (Sum.inl 0) - MvPolynomial.X (Sum.inr (Sum.inl 0)) +
        MvPolynomial.X (Sum.inr (Sum.inr ())) *
          (6 * MvPolynomial.X (Sum.inl 0) ^ 2 *
            (MvPolynomial.X (Sum.inl 0) ^ 3 - MvPolynomial.X (Sum.inl 1)) ^ 3) := by
    rw [elimVarSys_def, jacTransposeMulPoly_def, Fin.sum_univ_one]
    dsimp only [Matrix.cons_val_zero]
    rw [pderiv_zero_ex709Poly, ex709Poly]
    simp only [map_mul, map_sub, map_pow, MvPolynomial.rename_X]
    rw [← map_ofNat (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ) 6, MvPolynomial.rename_C,
      map_ofNat]
    ring
  have hj1 : elimVarSys ![ex709Poly] 1 =
      MvPolynomial.X (Sum.inl 1) - MvPolynomial.X (Sum.inr (Sum.inl 1)) -
        MvPolynomial.X (Sum.inr (Sum.inr ())) *
          (2 * (MvPolynomial.X (Sum.inl 0) ^ 3 - MvPolynomial.X (Sum.inl 1)) ^ 3) := by
    rw [elimVarSys_def, jacTransposeMulPoly_def, Fin.sum_univ_one]
    dsimp only [Matrix.cons_val_zero]
    rw [pderiv_one_ex709Poly, ex709Poly]
    simp only [map_mul, map_sub, map_pow, map_neg, MvPolynomial.rename_X]
    rw [← map_ofNat (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ) 2, MvPolynomial.rename_C,
      map_ofNat]
    ring
  rw [detJacX_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, hj0, hj1]
  have hC6 : (6 : MvPolynomial (Fin 2 ⊕ (Fin 2 ⊕ Unit)) ℝ) = MvPolynomial.C 6 :=
    (map_ofNat (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2 ⊕ (Fin 2 ⊕ Unit)) ℝ) 6).symm
  have hC2 : (2 : MvPolynomial (Fin 2 ⊕ (Fin 2 ⊕ Unit)) ℝ) = MvPolynomial.C 2 :=
    (map_ofNat (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2 ⊕ (Fin 2 ⊕ Unit)) ℝ) 2).symm
  have hd00 : MvPolynomial.pderiv (Sum.inl (0 : Fin 2) : Fin 2 ⊕ (Fin 2 ⊕ Unit))
      ((MvPolynomial.X (Sum.inl 0) - MvPolynomial.X (Sum.inr (Sum.inl 0)) +
        MvPolynomial.X (Sum.inr (Sum.inr ())) *
          (6 * MvPolynomial.X (Sum.inl 0) ^ 2 *
            (MvPolynomial.X (Sum.inl 0) ^ 3 - MvPolynomial.X (Sum.inl 1)) ^ 3) :
        MvPolynomial (Fin 2 ⊕ (Fin 2 ⊕ Unit)) ℝ)) =
      1 + MvPolynomial.X (Sum.inr (Sum.inr ())) *
        (12 * MvPolynomial.X (Sum.inl 0) *
          (MvPolynomial.X (Sum.inl 0) ^ 3 - MvPolynomial.X (Sum.inl 1)) ^ 3 +
          54 * MvPolynomial.X (Sum.inl 0) ^ 4 *
            (MvPolynomial.X (Sum.inl 0) ^ 3 - MvPolynomial.X (Sum.inl 1)) ^ 2) := by
    have h : MvPolynomial.pderiv (Sum.inl (0 : Fin 2) : Fin 2 ⊕ (Fin 2 ⊕ Unit))
        ((MvPolynomial.X (Sum.inl 0) - MvPolynomial.X (Sum.inr (Sum.inl 0)) +
          MvPolynomial.X (Sum.inr (Sum.inr ())) *
            (MvPolynomial.C 6 * MvPolynomial.X (Sum.inl 0) ^ 2 *
              (MvPolynomial.X (Sum.inl 0) ^ 3 - MvPolynomial.X (Sum.inl 1)) ^ 3) :
          MvPolynomial (Fin 2 ⊕ (Fin 2 ⊕ Unit)) ℝ)) =
        1 + MvPolynomial.X (Sum.inr (Sum.inr ())) *
          (2 * MvPolynomial.C 6 * MvPolynomial.X (Sum.inl 0) *
            (MvPolynomial.X (Sum.inl 0) ^ 3 - MvPolynomial.X (Sum.inl 1)) ^ 3 +
            9 * MvPolynomial.C 6 * MvPolynomial.X (Sum.inl 0) ^ 4 *
              (MvPolynomial.X (Sum.inl 0) ^ 3 - MvPolynomial.X (Sum.inl 1)) ^ 2) := by
      simp [MvPolynomial.pderiv_X]; ring
    rw [hC6, h, ← hC6]; ring
  have hd01 : MvPolynomial.pderiv (Sum.inl (1 : Fin 2) : Fin 2 ⊕ (Fin 2 ⊕ Unit))
      ((MvPolynomial.X (Sum.inl 0) - MvPolynomial.X (Sum.inr (Sum.inl 0)) +
        MvPolynomial.X (Sum.inr (Sum.inr ())) *
          (6 * MvPolynomial.X (Sum.inl 0) ^ 2 *
            (MvPolynomial.X (Sum.inl 0) ^ 3 - MvPolynomial.X (Sum.inl 1)) ^ 3) :
        MvPolynomial (Fin 2 ⊕ (Fin 2 ⊕ Unit)) ℝ)) =
      MvPolynomial.X (Sum.inr (Sum.inr ())) *
        (-18 * MvPolynomial.X (Sum.inl 0) ^ 2 *
          (MvPolynomial.X (Sum.inl 0) ^ 3 - MvPolynomial.X (Sum.inl 1)) ^ 2) := by
    have h : MvPolynomial.pderiv (Sum.inl (1 : Fin 2) : Fin 2 ⊕ (Fin 2 ⊕ Unit))
        ((MvPolynomial.X (Sum.inl 0) - MvPolynomial.X (Sum.inr (Sum.inl 0)) +
          MvPolynomial.X (Sum.inr (Sum.inr ())) *
            (MvPolynomial.C 6 * MvPolynomial.X (Sum.inl 0) ^ 2 *
              (MvPolynomial.X (Sum.inl 0) ^ 3 - MvPolynomial.X (Sum.inl 1)) ^ 3) :
          MvPolynomial (Fin 2 ⊕ (Fin 2 ⊕ Unit)) ℝ)) =
        MvPolynomial.X (Sum.inr (Sum.inr ())) *
          (-3 * MvPolynomial.C 6 * MvPolynomial.X (Sum.inl 0) ^ 2 *
            (MvPolynomial.X (Sum.inl 0) ^ 3 - MvPolynomial.X (Sum.inl 1)) ^ 2) := by
      simp [MvPolynomial.pderiv_X]; ring
    rw [hC6, h, ← hC6]; ring
  have hd10 : MvPolynomial.pderiv (Sum.inl (0 : Fin 2) : Fin 2 ⊕ (Fin 2 ⊕ Unit))
      ((MvPolynomial.X (Sum.inl 1) - MvPolynomial.X (Sum.inr (Sum.inl 1)) -
        MvPolynomial.X (Sum.inr (Sum.inr ())) *
          (2 * (MvPolynomial.X (Sum.inl 0) ^ 3 - MvPolynomial.X (Sum.inl 1)) ^ 3) :
        MvPolynomial (Fin 2 ⊕ (Fin 2 ⊕ Unit)) ℝ)) =
      MvPolynomial.X (Sum.inr (Sum.inr ())) *
        (-18 * MvPolynomial.X (Sum.inl 0) ^ 2 *
          (MvPolynomial.X (Sum.inl 0) ^ 3 - MvPolynomial.X (Sum.inl 1)) ^ 2) := by
    have h : MvPolynomial.pderiv (Sum.inl (0 : Fin 2) : Fin 2 ⊕ (Fin 2 ⊕ Unit))
        ((MvPolynomial.X (Sum.inl 1) - MvPolynomial.X (Sum.inr (Sum.inl 1)) -
          MvPolynomial.X (Sum.inr (Sum.inr ())) *
            (MvPolynomial.C 2 *
              (MvPolynomial.X (Sum.inl 0) ^ 3 - MvPolynomial.X (Sum.inl 1)) ^ 3) :
          MvPolynomial (Fin 2 ⊕ (Fin 2 ⊕ Unit)) ℝ)) =
        MvPolynomial.X (Sum.inr (Sum.inr ())) *
          (-9 * MvPolynomial.C 2 * MvPolynomial.X (Sum.inl 0) ^ 2 *
            (MvPolynomial.X (Sum.inl 0) ^ 3 - MvPolynomial.X (Sum.inl 1)) ^ 2) := by
      simp [MvPolynomial.pderiv_X]; ring
    rw [hC2, h, ← hC2]; ring
  have hd11 : MvPolynomial.pderiv (Sum.inl (1 : Fin 2) : Fin 2 ⊕ (Fin 2 ⊕ Unit))
      ((MvPolynomial.X (Sum.inl 1) - MvPolynomial.X (Sum.inr (Sum.inl 1)) -
        MvPolynomial.X (Sum.inr (Sum.inr ())) *
          (2 * (MvPolynomial.X (Sum.inl 0) ^ 3 - MvPolynomial.X (Sum.inl 1)) ^ 3) :
        MvPolynomial (Fin 2 ⊕ (Fin 2 ⊕ Unit)) ℝ)) =
      1 + MvPolynomial.X (Sum.inr (Sum.inr ())) *
        (6 * (MvPolynomial.X (Sum.inl 0) ^ 3 - MvPolynomial.X (Sum.inl 1)) ^ 2) := by
    have h : MvPolynomial.pderiv (Sum.inl (1 : Fin 2) : Fin 2 ⊕ (Fin 2 ⊕ Unit))
        ((MvPolynomial.X (Sum.inl 1) - MvPolynomial.X (Sum.inr (Sum.inl 1)) -
          MvPolynomial.X (Sum.inr (Sum.inr ())) *
            (MvPolynomial.C 2 *
              (MvPolynomial.X (Sum.inl 0) ^ 3 - MvPolynomial.X (Sum.inl 1)) ^ 3) :
          MvPolynomial (Fin 2 ⊕ (Fin 2 ⊕ Unit)) ℝ)) =
        1 + MvPolynomial.X (Sum.inr (Sum.inr ())) *
          (3 * MvPolynomial.C 2 *
            (MvPolynomial.X (Sum.inl 0) ^ 3 - MvPolynomial.X (Sum.inl 1)) ^ 2) := by
      simp [MvPolynomial.pderiv_X]; ring
    rw [hC2, h, ← hC2]; ring
  rw [hd00, hd01, hd10, hd11]
  simp [ex709EvalAtPoint]
  ring

/-- **Elimination-ideal link (Lemma 5.1)**: `ex709PhiMvPoly`
belongs to the specialization of `elimIdeal ![ex709Poly]` at `a = ex709Point`. -/
theorem ex709Phi_mem_specialized_elimIdeal :
    ex709PhiMvPoly ∈ Ideal.map ex709EvalAtPoint (elimIdeal ![ex709Poly]) := by
  let R := MvPolynomial (Fin 2 ⊕ Unit) ℝ
  let I : Ideal R := Ideal.map ex709EvalAtPoint (elimIdeal ![ex709Poly])
  let x₀ : R := MvPolynomial.X (Sum.inl 0)
  let x₁ : R := MvPolynomial.X (Sum.inl 1)
  let b : R := MvPolynomial.X (Sum.inr ())
  let u : R := x₀ ^ 3 - x₁
  let F₁ : R := x₀ + 6 * b * x₀ ^ 2 * u ^ 3
  let F₂ : R := x₁ + 1 - 2 * b * u ^ 3
  let detJ : R := 72 * b ^ 2 * u ^ 5 * x₀ + 12 * b * u ^ 3 * x₀ +
    54 * b * u ^ 2 * x₀ ^ 4 + 6 * b * u ^ 2 + 1
  have hF₁ : F₁ ∈ I := by
    have h := ex709EvalAtPoint_elimVarSys_zero
    change ex709EvalAtPoint (elimVarSys ![ex709Poly] 0) = F₁ at h
    rw [← h]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_union_left _ ⟨0, rfl⟩))
  have hF₂ : F₂ ∈ I := by
    have h := ex709EvalAtPoint_elimVarSys_one
    change ex709EvalAtPoint (elimVarSys ![ex709Poly] 1) = F₂ at h
    rw [← h]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_union_left _ ⟨1, rfl⟩))
  have hdet : detJ ∈ I := by
    have h := ex709EvalAtPoint_detJacX
    change ex709EvalAtPoint (detJacX ![ex709Poly]) = detJ at h
    rw [← h]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_union_right _ rfl))
  let L : R := 1 + 3 * x₀ * (x₁ + 1)
  have hxL : x₀ * L ∈ I := by
    have heq : x₀ * L = F₁ + 3 * x₀ ^ 2 * F₂ := by dsimp [L, F₁, F₂, u]; ring
    rw [heq]
    exact I.add_mem hF₁ (I.mul_mem_left _ hF₂)
  let lin : R := 27 * b + 2
  let fac4 : R := 77145562593 * b ^ 4 - 1770893642394 * b ^ 3 -
    587304000000 * b ^ 2 - 70200000000 * b - 2500000000
  have hlin_mem : lin ∈ I ⊔ Ideal.span {x₀} := by
    let J₁ : Ideal R := I ⊔ Ideal.span {x₀}
    have hx_J₁ : x₀ ∈ J₁ := Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton x₀))
    have hF₂_J₁ : F₂ ∈ J₁ := Ideal.mem_sup_left hF₂
    have hdet_J₁ : detJ ∈ J₁ := Ideal.mem_sup_left hdet
    have h2x1 : 2 * x₁ + 3 ∈ J₁ := by
      have hid : (2 * x₁ + 3 : R) = (-x₁) * detJ + 3 * F₂ + x₀ * (6 * b *
          (12 * b * x₀ ^ 15 * x₁ - 60 * b * x₀ ^ 12 * x₁ ^ 2 +
            120 * b * x₀ ^ 9 * x₁ ^ 3 - 120 * b * x₀ ^ 6 * x₁ ^ 4 +
            60 * b * x₀ ^ 3 * x₁ ^ 5 - 12 * b * x₁ ^ 6 + 11 * x₀ ^ 9 * x₁ +
            x₀ ^ 8 - 24 * x₀ ^ 6 * x₁ ^ 2 - 2 * x₀ ^ 5 * x₁ + 15 * x₀ ^ 3 * x₁ ^ 3 +
            x₀ ^ 2 * x₁ ^ 2 - 2 * x₁ ^ 4)) := by
        dsimp [F₂, detJ, u]; ring
      rw [hid]
      exact J₁.add_mem (J₁.add_mem (J₁.mul_mem_left _ hdet_J₁) (J₁.mul_mem_left _ hF₂_J₁))
        (J₁.mul_mem_right _ hx_J₁)
    have h2lin : 2 * lin ∈ J₁ := by
      have hid : 2 * lin = 4 * detJ - 6 * b * (2 * x₁ - 3) * (2 * x₁ + 3) +
          x₀ * (24 * b * (-12 * b * x₀ ^ 15 + 60 * b * x₀ ^ 12 * x₁ -
            120 * b * x₀ ^ 9 * x₁ ^ 2 + 120 * b * x₀ ^ 6 * x₁ ^ 3 -
            60 * b * x₀ ^ 3 * x₁ ^ 4 + 12 * b * x₁ ^ 5 - 11 * x₀ ^ 9 +
            24 * x₀ ^ 6 * x₁ - x₀ ^ 5 - 15 * x₀ ^ 3 * x₁ ^ 2 + 2 * x₀ ^ 2 * x₁ +
            2 * x₁ ^ 3)) := by
        dsimp [lin, detJ, u]; ring
      rw [hid]
      exact J₁.add_mem (J₁.sub_mem (J₁.mul_mem_left _ hdet_J₁) (J₁.mul_mem_left _ h2x1))
        (J₁.mul_mem_right _ hx_J₁)
    have hmul : lin = MvPolynomial.C (1 / 2 : ℝ) * (2 * lin) := by
      rw [← mul_assoc, ← map_ofNat (MvPolynomial.C : ℝ →+* R) 2, ← map_mul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, map_one, one_mul]
    rw [hmul]
    exact J₁.mul_mem_left _ h2lin
  have hfac4_mem : fac4 ∈ I ⊔ Ideal.span {L} := by
    let J₂ : Ideal R := I ⊔ Ideal.span {L}
    have hL_J₂ : L ∈ J₂ := Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton L))
    have hF₂_J₂ : F₂ ∈ J₂ := Ideal.mem_sup_left hF₂
    have hdet_J₂ : detJ ∈ J₂ := Ideal.mem_sup_left hdet
    let s : R := 3 * x₀ ^ 4 + 3 * x₀ + 1
    have h3xu : s - 3 * x₀ * u ∈ J₂ := by
      rw [show s - 3 * x₀ * u = L by dsimp [s, u, L]; ring]
      exact hL_J₂
    have h2bs : 2 * b * s ^ 3 + 9 * x₀ ^ 2 ∈ J₂ := by
      have hid : 2 * b * s ^ 3 + 9 * x₀ ^ 2 = -27 * x₀ ^ 3 * F₂ + 9 * x₀ ^ 2 * L +
          2 * b * (s ^ 2 + s * (3 * x₀ * u) + (3 * x₀ * u) ^ 2) * (s - 3 * x₀ * u) := by
        dsimp [s, F₂, u, L]; ring
      rw [hid]
      exact J₂.add_mem (J₂.add_mem (J₂.mul_mem_left _ hF₂_J₂) (J₂.mul_mem_left _ hL_J₂))
        (J₂.mul_mem_left _ h3xu)
    have hdet_red : 6 * b * u ^ 2 * (9 * x₀ ^ 4 - 1) - 1 ∈ J₂ := by
      have hid : 6 * b * u ^ 2 * (9 * x₀ ^ 4 - 1) - 1 =
          detJ + (36 * b * u ^ 2 * x₀ + 6 * x₀) * F₂ - (12 * b * u ^ 2 + 2) * L := by
        dsimp [detJ, F₂, u, L]; ring
      rw [hid]
      exact J₂.sub_mem (J₂.add_mem hdet_J₂ (J₂.mul_mem_left _ hF₂_J₂)) (J₂.mul_mem_left _ hL_J₂)
    let P₁ : R := 30 * x₀ ^ 4 + 3 * x₀ - 2
    have h18xP1 : 18 * x₀ ^ 2 * P₁ ∈ J₂ := by
      have hid : 18 * x₀ ^ 2 * P₁ =
          6 * (9 * x₀ ^ 4 - 1) * (2 * b * s ^ 3 + 9 * x₀ ^ 2) -
          12 * b * s * (s + 3 * x₀ * u) * (9 * x₀ ^ 4 - 1) * (s - 3 * x₀ * u) -
          18 * x₀ ^ 2 * s * (6 * b * u ^ 2 * (9 * x₀ ^ 4 - 1) - 1) := by
        dsimp [P₁, s, u]; ring
      rw [hid]
      exact J₂.sub_mem (J₂.sub_mem (J₂.mul_mem_left _ h2bs) (J₂.mul_mem_left _ h3xu))
        (J₂.mul_mem_left _ hdet_red)
    have hP1 : P₁ ∈ J₂ := by
      let z : R := -3 * (x₁ + 1)
      have hid : P₁ = MvPolynomial.C (1 / 18 : ℝ) * z ^ 2 * (18 * x₀ ^ 2 * P₁) +
          (1 + x₀ * z) * P₁ * L := by
        have h18 : MvPolynomial.C (1 / 18 : ℝ) * (18 : R) = 1 := by
          rw [← map_ofNat (MvPolynomial.C : ℝ →+* R) 18, ← map_mul,
            show (1 / 18 : ℝ) * 18 = 1 by norm_num, map_one]
        have hL_eq : L = 1 - x₀ * z := by dsimp [L, z]; ring
        rw [hL_eq]
        calc P₁ = (MvPolynomial.C (1 / 18 : ℝ) * 18) * x₀ ^ 2 * z ^ 2 * P₁ +
              (1 - x₀ ^ 2 * z ^ 2) * P₁ := by rw [h18]; ring
          _ = MvPolynomial.C (1 / 18 : ℝ) * z ^ 2 * (18 * x₀ ^ 2 * P₁) +
              (1 + x₀ * z) * P₁ * (1 - x₀ * z) := by ring
      rw [hid]
      exact J₂.add_mem (J₂.mul_mem_left _ h18xP1) (J₂.mul_mem_left _ hL_J₂)
    let P₂ : R := 6 * b * (9 * x₀ + 4) ^ 3 + 1000 * x₀ ^ 2
    have hP2 : P₂ ∈ J₂ := by
      have hid : 27 * P₂ = 3000 * (2 * b * s ^ 3 + 9 * x₀ ^ 2) -
          6 * b * (900 * x₀ ^ 8 + 2610 * x₀ ^ 5 + 960 * x₀ ^ 4 + 2439 * x₀ ^ 2 +
            1878 * x₀ + 364) * P₁ := by
        dsimp [P₂, P₁, s]; ring
      have h27P2 : 27 * P₂ ∈ J₂ := by
        rw [hid]
        exact J₂.sub_mem (J₂.mul_mem_left _ h2bs) (J₂.mul_mem_left _ hP1)
      have hmul : P₂ = MvPolynomial.C (1 / 27 : ℝ) * (27 * P₂) := by
        rw [← mul_assoc, ← map_ofNat (MvPolynomial.C : ℝ →+* R) 27, ← map_mul,
          show (1 / 27 : ℝ) * 27 = 1 by norm_num, map_one, one_mul]
      rw [hmul]
      exact J₂.mul_mem_left _ h27P2
    let S2000 : R := -2038699852315686 * b ^ 4 * x₀ ^ 2 -
      1563636497640012 * b ^ 4 * x₀ - 363582668932776 * b ^ 4 +
      884402854560000 * b ^ 3 * x₀ ^ 2 + 1584294058791000 * b ^ 3 * x₀ +
      1582314755994000 * b ^ 3 + 239148450000000 * b ^ 2 * x₀ ^ 2 +
      712378800000000 * b ^ 2 * x₀ + 561340800000000 * b ^ 2 +
      16402500000000 * b * x₀ ^ 2 + 87480000000000 * b * x₀ +
      68040000000000 * b + 3750000000000 * x₀ + 2500000000000
    let T2000 : R := 13982852210670 * b ^ 3 * x₀ ^ 3 -
      7919272785420 * b ^ 3 * x₀ ^ 2 + 4766604028920 * b ^ 3 * x₀ -
      1491859928853 * b ^ 3 - 6065863200000 * b ^ 2 * x₀ ^ 3 -
      5975208000000 * b ^ 2 * x₀ ^ 2 + 2519424000000 * b ^ 2 * x₀ -
      982181700000 * b ^ 2 - 1640250000000 * b * x₀ ^ 3 -
      1312200000000 * b * x₀ ^ 2 + 237600000000 * b * x₀ -
      135225000000 * b - 112500000000 * x₀ ^ 3 - 75000000000 * x₀ ^ 2 - 11250000000
    have h2000 : 2000 * fac4 ∈ J₂ := by
      have hid2000 : 2000 * fac4 = S2000 * P₁ + T2000 * P₂ := by
        dsimp [S2000, T2000, P₁, P₂, fac4]; ring
      rw [hid2000]
      exact J₂.add_mem (J₂.mul_mem_left _ hP1) (J₂.mul_mem_left _ hP2)
    have hmul : fac4 = MvPolynomial.C (1 / 2000 : ℝ) * (2000 * fac4) := by
      rw [← mul_assoc, ← map_ofNat (MvPolynomial.C : ℝ →+* R) 2000, ← map_mul,
        show (1 / 2000 : ℝ) * 2000 = 1 by norm_num, map_one, one_mul]
    rw [hmul]
    exact J₂.mul_mem_left _ h2000
  obtain ⟨i₁, hi₁, j₁, hj₁, hlin_eq⟩ := Submodule.mem_sup.mp hlin_mem
  obtain ⟨c₁, hc₁⟩ := Ideal.mem_span_singleton.mp hj₁
  obtain ⟨i₂, hi₂, j₂, hj₂, hfac_eq⟩ := Submodule.mem_sup.mp hfac4_mem
  obtain ⟨c₂, hc₂⟩ := Ideal.mem_span_singleton.mp hj₂
  have hprod : ex709PhiMvPoly = lin * fac4 := by
    rw [ex709PhiMvPoly_def]; dsimp [lin, fac4, b]; ring
  rw [hprod, ← hlin_eq, ← hfac_eq, hc₁, hc₂]
  have hexp : (i₁ + x₀ * c₁) * (i₂ + L * c₂) =
      i₁ * (i₂ + L * c₂) + (x₀ * c₁) * i₂ + (c₁ * c₂) * (x₀ * L) := by ring
  rw [hexp]
  exact I.add_mem (I.add_mem (I.mul_mem_right _ hi₁) (I.mul_mem_left _ hi₂))
    (I.mul_mem_left _ hxL)

/-- Every real singular solution `(x, β)` of `criticalMap ![ex709Poly] β x = ex709Point` with
`(symmTracingMatrix ![ex709Poly] β x).det = 0` annihilates `ex709Phi β` (Section 5). -/
theorem ex709_singular_implies_ex709Phi_eq_zero {β : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hcrit : criticalMap ![ex709Poly] β x = ex709Point)
    (hdet : (symmTracingMatrix ![ex709Poly] β x).det = 0) :
    ex709Phi β = 0 := by
  let σ : Fin 2 ⊕ Unit → ℝ
    | Sum.inl i => x i
    | Sum.inr () => β
  let ρ : Fin 2 ⊕ (Fin 2 ⊕ Unit) → ℝ
    | Sum.inl i => x i
    | Sum.inr (Sum.inl i) => ex709Point i
    | Sum.inr (Sum.inr ()) => β
  have hcomp : ∀ p : MvPolynomial (Fin 2 ⊕ (Fin 2 ⊕ Unit)) ℝ,
      MvPolynomial.eval σ (ex709EvalAtPoint p) = MvPolynomial.eval ρ p := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C c => simp [ex709EvalAtPoint]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp]
      congr 1
      simp only [ex709EvalAtPoint, MvPolynomial.aeval_X, MvPolynomial.eval_X]
      rcases i with i | (i | u) <;> simp [σ, ρ]
  have hvanish : ∀ g ∈ Set.range (elimVarSys ![ex709Poly]) ∪ {detJacX ![ex709Poly]},
      MvPolynomial.eval ρ g = 0 := by
    rintro g (⟨r, rfl⟩ | rfl)
    · have hc := (criticalMap_eq_iff ![ex709Poly] β ex709Point x).mp hcrit
      rw [TauCeti.mem_affineZeroLocus] at hc
      have hcr := hc r
      rw [criticalSys_def] at hcr
      simp only [map_add, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C] at hcr
      have hρ_inl : ρ ∘ Sum.inl = x.ofLp := rfl
      have hρ0 : ρ (Sum.inl r) = x.ofLp r := rfl
      have hρ1 : ρ (Sum.inr (Sum.inl r)) = ex709Point.ofLp r := rfl
      have hρ2 : ρ (Sum.inr (Sum.inr ())) = β := rfl
      rw [elimVarSys_def]
      simp only [map_add, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_rename,
        hρ_inl, hρ0, hρ1, hρ2]
      simpa [jacTransposeMulPoly_def] using hcr
    · rw [detJacX_def]
      have hj : (Matrix.of fun r l : Fin 2 ↦ MvPolynomial.eval ρ
          (MvPolynomial.pderiv (Sum.inl l) (elimVarSys ![ex709Poly] r))) =
          symmTracingMatrix ![ex709Poly] β x := by
        ext r l
        rw [Matrix.of_apply, symmTracingMatrix_def, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, TauCeti.jacobiMatrixAt_apply, elimVarSys_def,
          map_add, map_sub, MvPolynomial.pderiv_mul]
        have hpβ : MvPolynomial.pderiv (Sum.inl l)
            (MvPolynomial.X (Sum.inr (Sum.inr ())) :
              MvPolynomial (Fin 2 ⊕ (Fin 2 ⊕ Unit)) ℝ) = 0 := by
          simp [MvPolynomial.pderiv_X]
        have hpa : MvPolynomial.pderiv (Sum.inl l)
            (MvPolynomial.X (Sum.inr (Sum.inl r)) :
              MvPolynomial (Fin 2 ⊕ (Fin 2 ⊕ Unit)) ℝ) = 0 := by
          simp [MvPolynomial.pderiv_X]
        have hren : MvPolynomial.pderiv (Sum.inl l)
            (MvPolynomial.rename (Sum.inl : Fin 2 → Fin 2 ⊕ (Fin 2 ⊕ Unit))
              (jacTransposeMulPoly ![ex709Poly] r)) =
            MvPolynomial.rename Sum.inl (MvPolynomial.pderiv l
              (jacTransposeMulPoly ![ex709Poly] r)) :=
          MvPolynomial.pderiv_rename (f := (Sum.inl : Fin 2 → Fin 2 ⊕ (Fin 2 ⊕ Unit)))
            Sum.inl_injective l (jacTransposeMulPoly ![ex709Poly] r)
        rw [hpβ, hpa, hren, zero_mul, zero_add, sub_zero, map_add, map_mul]
        have hX : MvPolynomial.eval ρ
            (MvPolynomial.pderiv (Sum.inl l) (MvPolynomial.X (Sum.inl r))) =
            (if r = l then (1 : ℝ) else 0) := by
          rw [MvPolynomial.pderiv_X, Pi.single_apply]
          split_ifs with h <;> simp_all
        have hren_ev : MvPolynomial.eval ρ
            (MvPolynomial.rename Sum.inl
              (MvPolynomial.pderiv l (jacTransposeMulPoly ![ex709Poly] r))) =
            MvPolynomial.eval x.ofLp
              (MvPolynomial.pderiv l (jacTransposeMulPoly ![ex709Poly] r)) := by
          rw [MvPolynomial.eval_rename]; rfl
        rw [hX, hren_ev]
        simp [ρ, add_comm]
      let evρ : MvPolynomial (Fin 2 ⊕ (Fin 2 ⊕ Unit)) ℝ →+* ℝ :=
        MvPolynomial.eval₂Hom (RingHom.id ℝ) ρ
      change evρ (Matrix.of fun r l : Fin 2 ↦
        MvPolynomial.pderiv (Sum.inl l) (elimVarSys ![ex709Poly] r)).det = 0
      rw [RingHom.map_det evρ]
      change (Matrix.of fun r l : Fin 2 ↦
        MvPolynomial.eval ρ (MvPolynomial.pderiv (Sum.inl l)
          (elimVarSys ![ex709Poly] r))).det = 0
      rw [hj, hdet]
  have hmem : ex709PhiMvPoly ∈ Ideal.map ex709EvalAtPoint (elimIdeal ![ex709Poly]) :=
    ex709Phi_mem_specialized_elimIdeal
  have hzero : MvPolynomial.eval σ ex709PhiMvPoly = 0 := by
    let evσ : MvPolynomial (Fin 2 ⊕ Unit) ℝ →+* ℝ := MvPolynomial.eval₂Hom (RingHom.id ℝ) σ
    have hsub : Ideal.map ex709EvalAtPoint (elimIdeal ![ex709Poly]) ≤ RingHom.ker evσ := by
      rw [Ideal.map_le_iff_le_comap, elimIdeal_def, Ideal.span_le]
      intro g hg
      rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.mem_ker]
      change MvPolynomial.eval σ (ex709EvalAtPoint g) = 0
      rw [hcomp]
      exact hvanish g hg
    exact RingHom.mem_ker.mp (hsub hmem)
  rw [ex709Phi_def, ex709PhiMvPoly_def] at *
  simpa [σ] using hzero

/-- `ex709Phi` is negative at `β = 23` and positive at `β = 24`. -/
theorem ex709Phi_sign_change : ex709Phi 23 < 0 ∧ 0 < ex709Phi 24 := by
  rw [ex709Phi_def, ex709Phi_def]
  constructor <;> norm_num

/-- Existence of a singular-Jacobian parameter `β₀ ∈ (23, 24)` for `ex709Phi` (Section 5). -/
theorem ex709_exists_root : ∃ β₀ ∈ Set.Ioo (23 : ℝ) 24, ex709Phi β₀ = 0 := by
  have hcont : ContinuousOn ex709Phi (Set.Icc 23 24) := by
    have hc : Continuous ex709Phi := by
      unfold ex709Phi
      fun_prop
    exact hc.continuousOn
  have hzero : (0 : ℝ) ∈ Set.Icc (ex709Phi 23) (ex709Phi 24) :=
    ⟨ex709Phi_sign_change.1.le, ex709Phi_sign_change.2.le⟩
  obtain ⟨β₀, hβ₀_mem, hβ₀_eq⟩ :=
    intermediate_value_Icc (by norm_num : (23 : ℝ) ≤ 24) hcont hzero
  refine ⟨β₀, ⟨lt_of_le_of_ne hβ₀_mem.1 ?_, lt_of_le_of_ne hβ₀_mem.2 ?_⟩, hβ₀_eq⟩
  · rintro rfl
    linarith [ex709Phi_sign_change.1]
  · rintro rfl
    linarith [ex709Phi_sign_change.2]

/-- **Uniqueness of the positive root (Section 5)**: `ex709Phi` has a unique positive root `β₀ >
0`. -/
theorem ex709_unique_pos_root :
    ∃! β₀ : ℝ, 0 < β₀ ∧ ex709Phi β₀ = 0 := by
  obtain ⟨β₀, hβ₀_Ioo, hβ₀_eq⟩ := ex709_exists_root
  refine ⟨β₀, ⟨by linarith [hβ₀_Ioo.1], hβ₀_eq⟩, ?_⟩
  rintro β ⟨hβ_pos, hβ_eq⟩
  by_contra hne
  have hβ₀_pos : 0 < β₀ := by linarith [hβ₀_Ioo.1]
  have hdiv_zero : ∀ t : ℝ, 0 < t → ex709Phi t = 0 →
      (2082930190011 : ℝ) - 47659837219452 * t⁻¹ - 19398995284788 * t⁻¹ ^ 2 -
        3070008000000 * t⁻¹ ^ 3 - 207900000000 * t⁻¹ ^ 4 - 5000000000 * t⁻¹ ^ 5 = 0 := by
    intro t ht hft
    rw [ex709Phi_def] at hft
    have hmul := congrArg (fun z : ℝ ↦ z * t⁻¹ ^ 5) hft
    have ht0 : t ≠ 0 := ht.ne'
    have hpow :
        (2082930190011 * t ^ 5 - 47659837219452 * t ^ 4 - 19398995284788 * t ^ 3 -
          3070008000000 * t ^ 2 - 207900000000 * t - 5000000000) * t⁻¹ ^ 5 =
        (2082930190011 : ℝ) - 47659837219452 * t⁻¹ - 19398995284788 * t⁻¹ ^ 2 -
          3070008000000 * t⁻¹ ^ 3 - 207900000000 * t⁻¹ ^ 4 - 5000000000 * t⁻¹ ^ 5 := by
      field_simp [ht0]
    linarith [hmul, hpow]
  have hlt_or_gt : β < β₀ ∨ β₀ < β := lt_or_gt_of_ne hne
  have hstrict : ∀ u v : ℝ, 0 < u → u < v →
      (2082930190011 : ℝ) - 47659837219452 * u⁻¹ - 19398995284788 * u⁻¹ ^ 2 -
        3070008000000 * u⁻¹ ^ 3 - 207900000000 * u⁻¹ ^ 4 - 5000000000 * u⁻¹ ^ 5 <
      (2082930190011 : ℝ) - 47659837219452 * v⁻¹ - 19398995284788 * v⁻¹ ^ 2 -
        3070008000000 * v⁻¹ ^ 3 - 207900000000 * v⁻¹ ^ 4 - 5000000000 * v⁻¹ ^ 5 := by
    intro u v hu huv
    have hinv_lt : v⁻¹ < u⁻¹ := inv_strictAnti₀ hu huv
    have hv_nn : 0 ≤ v⁻¹ := (inv_pos.mpr (hu.trans huv)).le
    have h2 : v⁻¹ ^ 2 ≤ u⁻¹ ^ 2 := pow_le_pow_left₀ hv_nn hinv_lt.le 2
    have h3 : v⁻¹ ^ 3 ≤ u⁻¹ ^ 3 := pow_le_pow_left₀ hv_nn hinv_lt.le 3
    have h4 : v⁻¹ ^ 4 ≤ u⁻¹ ^ 4 := pow_le_pow_left₀ hv_nn hinv_lt.le 4
    have h5 : v⁻¹ ^ 5 ≤ u⁻¹ ^ 5 := pow_le_pow_left₀ hv_nn hinv_lt.le 5
    linarith
  rcases hlt_or_gt with hlt | hgt
  · linarith [hstrict β β₀ hβ_pos hlt, hdiv_zero β hβ_pos hβ_eq, hdiv_zero β₀ hβ₀_pos hβ₀_eq]
  · linarith [hstrict β₀ β hβ₀_pos hgt, hdiv_zero β hβ_pos hβ_eq, hdiv_zero β₀ hβ₀_pos hβ₀_eq]

/-- **Real singular witness at the unique positive root (Section 5)**: at the unique positive root
`β₀ ∈ (23, 24)` of `ex709Phi`, there exists a real point `x₀ : EuclideanSpace ℝ (Fin 2)` solving
`criticalMap ![ex709Poly] β₀ x₀ = ex709Point` with singular tracing matrix
`(symmTracingMatrix ![ex709Poly] β₀ x₀).det = 0`. -/
theorem ex709_exists_singular_at_unique_pos_root :
    ∃ β₀ : ℝ, 0 < β₀ ∧ β₀ ∈ Set.Ioo (23 : ℝ) 24 ∧ ex709Phi β₀ = 0 ∧
      ∃ x₀ : EuclideanSpace ℝ (Fin 2),
        criticalMap ![ex709Poly] β₀ x₀ = ex709Point ∧
        (symmTracingMatrix ![ex709Poly] β₀ x₀).det = 0 := by
  let g : ℝ → ℝ := fun t ↦ 30 * t ^ 4 + 3 * t - 2
  have hg_cont : ContinuousOn g (Set.Icc (-1) (-1 / 2)) := by
    have hc : Continuous g := by dsimp [g]; fun_prop
    exact hc.continuousOn
  have hg_neg : g (-1 / 2) < 0 := by dsimp [g]; norm_num
  have hg_pos : 0 < g (-1) := by dsimp [g]; norm_num
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ -1 / 2) hg_cont
    ⟨hg_neg.le, hg_pos.le⟩
  have ht0 : t ≠ 0 := by linarith [ht_mem.2]
  have hs_neg : 3 * t ^ 4 + 3 * t + 1 < 0 := by
    have ht_eq' : 30 * t ^ 4 + 3 * t - 2 = 0 := ht_eq
    linarith [ht_mem.2]
  set s : ℝ := 3 * t ^ 4 + 3 * t + 1
  have hs0 : s ≠ 0 := hs_neg.ne
  let β : ℝ := -9 * t ^ 2 / (2 * s ^ 3)
  let y : ℝ := -1 - 1 / (3 * t)
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, y]
  have hβ_pos : 0 < β := by
    have hnum : -9 * t ^ 2 < 0 := by nlinarith [sq_pos_iff.mpr ht0]
    have hden : 2 * s ^ 3 < 0 := by
      have : s ^ 3 < 0 := Odd.pow_neg (by decide) hs_neg
      linarith
    exact div_pos_of_neg_of_neg hnum hden
  have hx00 : x₀ 0 = t := rfl
  have hx01 : x₀ 1 = y := rfl
  let u : ℝ := t ^ 3 - y
  have hu : u = s / (3 * t) := by
    dsimp [u, y, s]
    field_simp [ht0]
    ring
  have hev_f : evalPoly ex709Poly x₀ = u ^ 2 := by
    rw [ex709Poly]
    simp [evalPoly_def, hx00, hx01, u]
  have hev_p0 : evalPoly (MvPolynomial.pderiv 0 ex709Poly) x₀ = 6 * t ^ 2 * u := by
    rw [pderiv_zero_ex709Poly]
    simp [evalPoly_def, hx00, hx01, u]
  have hev_p1 : evalPoly (MvPolynomial.pderiv 1 ex709Poly) x₀ = -2 * u := by
    rw [pderiv_one_ex709Poly]
    simp [evalPoly_def, hx00, hx01, u]
  have hcrit : criticalMap ![ex709Poly] β x₀ = ex709Point := by
    ext i
    rw [criticalMap_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, jacTransposeMul_apply,
      Fin.sum_univ_one]
    dsimp only [Matrix.cons_val_zero]
    fin_cases i
    · change t + β * (evalPoly (MvPolynomial.pderiv 0 ex709Poly) x₀ * evalPoly ex709Poly x₀) = 0
      rw [hev_p0, hev_f, hu]
      dsimp [β]
      field_simp [ht0, hs0]
      ring
    · change y + β * (evalPoly (MvPolynomial.pderiv 1 ex709Poly) x₀ * evalPoly ex709Poly x₀) = -1
      rw [hev_p1, hev_f, hu]
      dsimp [β, y]
      field_simp [ht0, hs0]
      ring
  have hdet : (symmTracingMatrix ![ex709Poly] β x₀).det = 0 := by
    have hC6 : (6 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C 6 :=
      (map_ofNat (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ) 6).symm
    have hC2 : (2 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C 2 :=
      (map_ofNat (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ) 2).symm
    have hpd00 : MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.pderiv 0 ex709Poly) =
        30 * MvPolynomial.X 0 ^ 4 - 12 * MvPolynomial.X 0 * MvPolynomial.X 1 := by
      have h : MvPolynomial.pderiv (0 : Fin 2)
          ((MvPolynomial.C (6 : ℝ) * MvPolynomial.X 0 ^ 2 *
            (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 1)) : MvPolynomial (Fin 2) ℝ) =
          5 * MvPolynomial.C (6 : ℝ) * MvPolynomial.X 0 ^ 4 -
            2 * MvPolynomial.C (6 : ℝ) * MvPolynomial.X 0 * MvPolynomial.X 1 := by
        simp [MvPolynomial.pderiv_X]; ring
      rw [pderiv_zero_ex709Poly, hC6, h, ← hC6]; ring
    have hpd10 : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.pderiv 0 ex709Poly) =
        -6 * MvPolynomial.X 0 ^ 2 := by
      rw [pderiv_zero_ex709Poly, hC6]; simp [MvPolynomial.pderiv_X]
    have hpd01 : MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.pderiv 1 ex709Poly) =
        -6 * MvPolynomial.X 0 ^ 2 := by
      have h : MvPolynomial.pderiv (0 : Fin 2)
          ((-MvPolynomial.C (2 : ℝ) * (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 1)) :
            MvPolynomial (Fin 2) ℝ) =
          -3 * MvPolynomial.C (2 : ℝ) * MvPolynomial.X 0 ^ 2 := by
        simp [MvPolynomial.pderiv_X]; ring
      rw [pderiv_one_ex709Poly, hC2, h, ← hC2]; ring
    have hpd11 : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.pderiv 1 ex709Poly) = 2 := by
      rw [pderiv_one_ex709Poly, hC2]; simp [MvPolynomial.pderiv_X]
    have hj00 : symmTracingMatrix ![ex709Poly] β x₀ 0 0 =
        β * ((30 * t ^ 4 - 12 * t * y) * u ^ 2 + (6 * t ^ 2 * u) * (6 * t ^ 2 * u)) + 1 := by
      rw [symmTracingMatrix_apply, Fin.sum_univ_one]
      dsimp only [Matrix.cons_val_zero]
      rw [hpd00, hev_f, hev_p0]
      simp [evalPoly_def, hx00, hx01]
    have hj01 : symmTracingMatrix ![ex709Poly] β x₀ 0 1 =
        β * ((-6 * t ^ 2) * u ^ 2 + (6 * t ^ 2 * u) * (-2 * u)) := by
      rw [symmTracingMatrix_apply, Fin.sum_univ_one]
      dsimp only [Matrix.cons_val_zero]
      rw [hpd10, hev_f, hev_p0, hev_p1]
      simp [evalPoly_def, hx00]
    have hj10 : symmTracingMatrix ![ex709Poly] β x₀ 1 0 =
        β * ((-6 * t ^ 2) * u ^ 2 + (-2 * u) * (6 * t ^ 2 * u)) := by
      rw [symmTracingMatrix_apply, Fin.sum_univ_one]
      dsimp only [Matrix.cons_val_zero]
      rw [hpd01, hev_f, hev_p1, hev_p0]
      simp [evalPoly_def, hx00]
    have hj11 : symmTracingMatrix ![ex709Poly] β x₀ 1 1 =
        β * (2 * u ^ 2 + (-2 * u) * (-2 * u)) + 1 := by
      rw [symmTracingMatrix_apply, Fin.sum_univ_one]
      dsimp only [Matrix.cons_val_zero]
      rw [hpd11, hev_f, hev_p1]
      simp [evalPoly_def]
    have hpoly : 30 * t ^ 4 + 3 * t - 2 = 0 := ht_eq
    have hdet_eq : (symmTracingMatrix ![ex709Poly] β x₀).det =
        -(30 * t ^ 4 + 3 * t - 2) / s := by
      rw [Matrix.det_fin_two, hj00, hj01, hj10, hj11, hu]
      dsimp [β, y]
      field_simp [ht0, hs0]
      dsimp [s]
      ring
    rw [hdet_eq, hpoly, neg_zero, zero_div]
  have hphi : ex709Phi β = 0 := ex709_singular_implies_ex709Phi_eq_zero hcrit hdet
  obtain ⟨β₀, ⟨hβ₀_pos, hβ₀_phi⟩, huniq⟩ := ex709_unique_pos_root
  obtain ⟨β₁, hβ₁_Ioo, hβ₁_phi⟩ := ex709_exists_root
  have hβ₁_eq : β₁ = β₀ := huniq β₁ ⟨by linarith [hβ₁_Ioo.1], hβ₁_phi⟩
  have hIoo : β₀ ∈ Set.Ioo (23 : ℝ) 24 := hβ₁_eq ▸ hβ₁_Ioo
  have hβ_eq : β = β₀ := huniq β ⟨hβ_pos, hphi⟩
  rw [hβ_eq] at hcrit hdet hphi hβ_pos
  exact ⟨β₀, hβ_pos, hIoo, hphi, x₀, hcrit, hdet⟩

end ExampleL709

end Papers.arxiv_2101_12453

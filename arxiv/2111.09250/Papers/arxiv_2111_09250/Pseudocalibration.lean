module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Span.Defs
public import Papers.arxiv_2111_09250.MatrixBounds
public import Papers.arxiv_2111_09250.MomentMatrix
public import Papers.arxiv_2111_09250.PBiasedFourier
public import Papers.arxiv_2111_09250.PlantedDistribution
public import Papers.arxiv_2111_09250.RibbonsAndShapes

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Connected Truncation and the Candidate Moment Matrix `Λ`

Second half of Section 4 (`pseudocalibration.tex:100-254`) of `arXiv:2111.09250`:

- `triangleCount`, `triangleCountContaining`, `ConnectedToVertex`,
  `triangleCount_not_in_connected_span`, `triangleCountContaining_not_in_connected_span`:
  non-representability of triangle counts in the connected Fourier span
  (`pseudocalibration.tex:110-125`).
- `IsValidRibbon`, `validVertexEdgePairs`, `candidateMomentMatrix` (`def:moment-matrix`,
  `pseudocalibration.tex:150-166`).
- `candidateMomentMatrix_isSoSSymmetric`, `candidateMomentMatrix_empty_eq_one`,
  `candidateMomentMatrix_feasible` (`pseudocalibration.tex:178-205`).
- `candidateMomentMatrixObjective`, `expect_candidateMomentMatrix_singleton`,
  `expect_candidateMomentMatrix_objective`, `variance_candidateMomentMatrix_objective_le`,
  `prob_candidateMomentMatrix_objective_ge`: mean, variance, and high-probability concentration
  of the objective value `Ẽ[∑ x_i] ≥ (1 - ε) k` (`pseudocalibration.tex:207-240`).
- `shapeCoeff`, `shapeCoeff_comp` (`lem:coefficient-factor`, `pseudocalibration.tex:244-254`),
  `renormDiagMatrix`, `renormalizedMomentMatrix`, `candidateMomentMatrix_eq_diag_mul`, and
  `candidateMomentMatrix_posSemidef_of_renormalized`.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset Matrix Real
open scoped BigOperators NNReal

/-! ### Non-representability of triangle counts in connected Fourier span -/

/-- Number of triangles in the graph represented by `ω : NonDiagEdge n → Bool`. -/
def triangleCount {n : ℕ} (ω : NonDiagEdge n → Bool) : ℝ :=
  ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard 3,
    ∏ e ∈ edgesInside T, if ω e then (1 : ℝ) else 0

/-- Number of triangles containing a fixed vertex `v`. -/
def triangleCountContaining {n : ℕ} (v : Fin n) (ω : NonDiagEdge n → Bool) : ℝ :=
  ∑ T ∈ ((Finset.univ : Finset (Fin n)).powersetCard 3).filter (fun T ↦ v ∈ T),
    ∏ e ∈ edgesInside T, if ω e then (1 : ℝ) else 0

/-- Simple graph on `Fin n` determined by an edge finset `H : Finset (NonDiagEdge n)`. -/
@[expose, simps]
def simpleGraphOfEdges {n : ℕ} (H : Finset (NonDiagEdge n)) : SimpleGraph (Fin n) where
  Adj a b := ∃ h : a ≠ b, ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ ∈ H
  symm := ⟨fun _ _ ⟨h, he⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using he⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- Edge set `H` is connected to vertex `v`: every vertex incident to `H` is reachable from `v` in
`simpleGraphOfEdges H`. -/
def ConnectedToVertex {n : ℕ} (v : Fin n) (H : Finset (NonDiagEdge n)) : Prop :=
  ∀ w ∈ edgeFinsetVerts H, (simpleGraphOfEdges H).Reachable w v

/-- Helper: every function in the connected Fourier span is orthogonal to `χ_{H₀}` whenever `H₀`
is not connected to `v`. -/
private lemma bernoulliAverage_span_eq_zero {n : ℕ} {v : Fin n} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {H₀ : Finset (NonDiagEdge n)} (hnot : ¬ ConnectedToVertex v H₀)
    {f : (NonDiagEdge n → Bool) → ℝ}
    (hf : f ∈ Submodule.span ℝ { g : (NonDiagEdge n → Bool) → ℝ |
      ∃ H : Finset (NonDiagEdge n), ConnectedToVertex v H ∧ g = pBiasedCharSet p H }) :
    Cslib.BitString.bernoulliAverage p (fun ω ↦ f ω * pBiasedCharSet p H₀ ω) = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨H, hconn, rfl⟩
    have hne : H ≠ H₀ := fun hEq ↦ hnot (hEq ▸ hconn)
    rw [bernoulliAverage_pBiasedCharSet_mul hp0 hp1 H H₀, ite_eq_right hne]
  · simp [Cslib.BitString.bernoulliAverage_const]
  · intro x y _ _ hx hy
    simp_rw [Pi.add_apply, add_mul]
    rw [Cslib.BitString.bernoulliAverage_add, hx, hy, add_zero]
  · intro c x _ hx
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [Cslib.BitString.bernoulliAverage_const_mul, hx, mul_zero]

/-- **Proposition (`pseudocalibration.tex:110-125`)**:
for `n ≥ 4`, `0 < p < 1`, and any fixed vertex `v : Fin n`, the triangle-counting function
`triangleCount` does not lie in the linear span of `{χ_H | ConnectedToVertex v H}`. -/
theorem triangleCount_not_in_connected_span {n : ℕ} (hn : 4 ≤ n) (v : Fin n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (triangleCount (n := n)) ∉
      Submodule.span ℝ { f : (NonDiagEdge n → Bool) → ℝ |
        ∃ H : Finset (NonDiagEdge n), ConnectedToVertex v H ∧ f = pBiasedCharSet p H } := by
  have hcard_er : 3 ≤ ((Finset.univ : Finset (Fin n)).erase v).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨T₀, hT₀sub, hT₀card⟩ := Finset.exists_subset_card_eq hcard_er
  have hvnotT₀ : v ∉ T₀ := fun hv ↦ (Finset.notMem_erase v _) (hT₀sub hv)
  let H₀ : Finset (NonDiagEdge n) := edgesInside T₀
  have hH₀card : H₀.card = 3 := by rw [card_edgesInside, hT₀card]; decide
  have hnot_conn : ¬ ConnectedToVertex v H₀ := by
    intro hconn
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < T₀.card by omega)
    obtain ⟨y, hy, hxy⟩ := Finset.exists_mem_ne (show 1 < T₀.card by omega) x
    have heH₀ : ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hxy.symm⟩ ∈ H₀ := by
      simp only [H₀, mem_edgesInside, Sym2.mem_iff]
      rintro w (rfl | rfl) <;> assumption
    have hreach := hconn x (mem_edgeFinsetVerts.mpr ⟨_, heH₀, Sym2.mem_mk_left x y⟩)
    have hstay : ∀ {a b : Fin n}, (simpleGraphOfEdges H₀).Reachable a b → a ∈ T₀ → b ∈ T₀ := by
      have haux : ∀ {a b : Fin n} (w : (simpleGraphOfEdges H₀).Walk a b), a ∈ T₀ → b ∈ T₀ := by
        intro a b w
        induction w with
        | nil => exact id
        | @cons a b c hab _ ih =>
          intro _
          exact ih
            (mem_edgesInside.mp (show _ ∈ edgesInside T₀ from hab.2) b (Sym2.mem_mk_right a b))
      intro a b hr
      exact hr.elim fun w ↦ haux w
    exact hvnotT₀ (hstay hreach hx)
  intro hmem
  have hzero := bernoulliAverage_span_eq_zero hp0 hp1 hnot_conn hmem
  have hval : Cslib.BitString.bernoulliAverage p (fun ω ↦
      triangleCount ω * pBiasedCharSet p H₀ ω) = (-Real.sqrt (p * (1 - p))) ^ 3 := by
    unfold triangleCount
    simp_rw [Finset.sum_mul]
    rw [Cslib.BitString.bernoulliAverage_sum, Finset.sum_eq_single T₀]
    · have hprod : ∀ ω : NonDiagEdge n → Bool,
          (∏ e ∈ edgesInside T₀, if ω e then (1 : ℝ) else 0) * pBiasedCharSet p H₀ ω =
          ∏ e : NonDiagEdge n,
            if e ∈ H₀ then (if ω e then (1 : ℝ) else 0) * pBiasedChar p (ω e) else 1 := fun ω ↦ by
        rw [pBiasedCharSet_eq_prod, ← Finset.prod_mul_distrib, Finset.prod_ite_mem,
          Finset.univ_inter]
      simp_rw [hprod]
      rw [Cslib.BitString.bernoulliAverage_prod
        (g := fun e b ↦ if e ∈ H₀ then (if b then (1 : ℝ) else 0) * pBiasedChar p b else 1)]
      have hterm : ∀ e : NonDiagEdge n,
          (1 - p) * (if e ∈ H₀ then (if false then (1 : ℝ) else 0) * pBiasedChar p false else 1) +
            p * (if e ∈ H₀ then (if true then (1 : ℝ) else 0) * pBiasedChar p true else 1) =
          if e ∈ H₀ then -Real.sqrt (p * (1 - p)) else 1 := fun e ↦ by
        by_cases he : e ∈ H₀
        · simp only [he, ↓reduceIte, Bool.false_eq_true, zero_mul, mul_zero, zero_add, one_mul,
            pBiasedChar_true, mul_neg]
          congr 1
          have h1p : 0 < 1 - p := sub_pos.mpr hp1
          rw [Real.sqrt_div h1p.le, Real.sqrt_mul hp0.le]
          have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
          field_simp [hsp]
          exact (Real.sq_sqrt hp0.le).symm
        · simp only [he, ↓reduceIte]; ring
      rw [Finset.prod_congr rfl fun e _ ↦ hterm e, Finset.prod_ite_mem, Finset.univ_inter,
        Finset.prod_const, hH₀card]
    · intro T hT hTne
      have hnot_sub : ¬ H₀ ⊆ edgesInside T := by
        intro hsub
        apply hTne
        have hTcard : T.card = 3 := (Finset.mem_powersetCard.mp hT).2
        have hEq : H₀ = edgesInside T :=
          Finset.eq_of_subset_of_card_le hsub (by rw [card_edgesInside, hTcard, hH₀card]; decide)
        refine (Finset.eq_of_subset_of_card_le ?_ (by omega)).symm
        intro x hx
        obtain ⟨y, hy, hxy⟩ := Finset.exists_mem_ne (show 1 < T₀.card by omega) x
        have he : ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hxy.symm⟩ ∈ edgesInside T := by
          rw [← hEq]
          simp only [H₀, mem_edgesInside, Sym2.mem_iff]
          rintro w (rfl | rfl) <;> assumption
        exact mem_edgesInside.mp he x (Sym2.mem_mk_left x y)
      rw [Finset.not_subset] at hnot_sub
      obtain ⟨e₀, he₀H₀, he₀notT⟩ := hnot_sub
      have hprod : ∀ ω : NonDiagEdge n → Bool,
          (∏ e ∈ edgesInside T, if ω e then (1 : ℝ) else 0) * pBiasedCharSet p H₀ ω =
          ∏ e : NonDiagEdge n,
            (if e ∈ edgesInside T then (if ω e then (1 : ℝ) else 0) else 1) *
              (if e ∈ H₀ then pBiasedChar p (ω e) else 1) := fun ω ↦ by
        rw [pBiasedCharSet_eq_prod, Finset.prod_mul_distrib, Finset.prod_ite_mem,
          Finset.prod_ite_mem, Finset.univ_inter, Finset.univ_inter]
      simp_rw [hprod]
      rw [Cslib.BitString.bernoulliAverage_prod
        (g := fun e b ↦ (if e ∈ edgesInside T then (if b then (1 : ℝ) else 0) else 1) *
          (if e ∈ H₀ then pBiasedChar p b else 1))]
      refine Finset.prod_eq_zero (Finset.mem_univ e₀) ?_
      simp only [he₀notT, he₀H₀, ↓reduceIte, one_mul]
      exact pBiasedChar_expect_zero hp0 hp1
    · intro hnot
      exact (hnot (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT₀card⟩)).elim
  rw [hval] at hzero
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  exact pow_ne_zero 3 (neg_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos hp0 h1p)).ne') hzero

/-- **Proposition (`pseudocalibration.tex:122-124`)**:
even the local count `triangleCountContaining v` of triangles containing `v` does not lie in the
linear span of `{χ_H | ConnectedToVertex v H}` for `n ≥ 3` and `0 < p < 1`, because it has a
nonzero Fourier coefficient on every single edge `{x, y}` with `x, y ≠ v`. -/
theorem triangleCountContaining_not_in_connected_span {n : ℕ} (hn : 3 ≤ n) (v : Fin n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (triangleCountContaining v) ∉
      Submodule.span ℝ { f : (NonDiagEdge n → Bool) → ℝ |
        ∃ H : Finset (NonDiagEdge n), ConnectedToVertex v H ∧ f = pBiasedCharSet p H } := by
  have hcard_er : 2 ≤ ((Finset.univ : Finset (Fin n)).erase v).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq hcard_er
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hPcard
  have hxv : x ≠ v := (Finset.mem_erase.mp (hPsub (Finset.mem_insert_self x {y}))).1
  have hyv : y ≠ v := (Finset.mem_erase.mp (hPsub (Finset.mem_insert_of_mem
    (Finset.mem_singleton_self y)))).1
  let e₀ : NonDiagEdge n := ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hxy⟩
  let H₀ : Finset (NonDiagEdge n) := {e₀}
  have hnot_conn : ¬ ConnectedToVertex v H₀ := by
    intro hconn
    have hxV : x ∈ edgeFinsetVerts H₀ :=
      mem_edgeFinsetVerts.mpr ⟨e₀, Finset.mem_singleton_self e₀, Sym2.mem_mk_left x y⟩
    have hreach := hconn x hxV
    have hstay : ∀ {a b : Fin n},
        (simpleGraphOfEdges H₀).Reachable a b → (a = x ∨ a = y) → (b = x ∨ b = y) := by
      have haux : ∀ {a b : Fin n} (w : (simpleGraphOfEdges H₀).Walk a b),
          (a = x ∨ a = y) → (b = x ∨ b = y) := by
        intro a b w
        induction w with
        | nil => exact id
        | @cons a b c hab _ ih =>
          intro _
          apply ih
          have hEq : (⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab.1⟩ : NonDiagEdge n) = e₀ :=
            Finset.mem_singleton.mp hab.2
          have hb : b ∈ e₀.1 := by rw [← hEq]; exact Sym2.mem_mk_right a b
          exact Sym2.mem_iff.mp (show b ∈ s(x, y) from hb)
      intro a b hr
      exact hr.elim fun w ↦ haux w
    rcases hstay hreach (Or.inl rfl) with rfl | rfl
    · exact hxv rfl
    · exact hyv rfl
  intro hmem
  have hzero := bernoulliAverage_span_eq_zero hp0 hp1 hnot_conn hmem
  let T₀ : Finset (Fin n) := {v, x, y}
  have hT₀card : T₀.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]
    simp [hxv.symm, hyv.symm]
  have hT₀mem : T₀ ∈ ((Finset.univ : Finset (Fin n)).powersetCard 3).filter (fun T ↦ v ∈ T) := by
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, T₀,
      Finset.mem_insert, true_or, and_true]
    exact hT₀card
  have hval : Cslib.BitString.bernoulliAverage p (fun ω ↦
      triangleCountContaining v ω * pBiasedCharSet p H₀ ω) =
      p ^ 2 * (-Real.sqrt (p * (1 - p))) := by
    unfold triangleCountContaining
    simp_rw [Finset.sum_mul]
    rw [Cslib.BitString.bernoulliAverage_sum, Finset.sum_eq_single T₀]
    · have he₀in : e₀ ∈ edgesInside T₀ := by
        simp only [e₀, T₀, mem_edgesInside, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
        rintro w (rfl | rfl) <;> tauto
      have hcard_er_e₀ : ((edgesInside T₀).erase e₀).card = 2 := by
        rw [Finset.card_erase_of_mem he₀in, card_edgesInside, hT₀card]; decide
      have hprod : ∀ ω : NonDiagEdge n → Bool,
          (∏ e ∈ edgesInside T₀, if ω e then (1 : ℝ) else 0) * pBiasedCharSet p H₀ ω =
          ∏ e : NonDiagEdge n,
            if e = e₀ then (if ω e then (1 : ℝ) else 0) * pBiasedChar p (ω e)
            else if e ∈ (edgesInside T₀).erase e₀ then (if ω e then (1 : ℝ) else 0) else 1 := by
        intro ω
        rw [pBiasedCharSet_eq_prod, Finset.prod_singleton,
          ← Finset.mul_prod_erase _ _ he₀in]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e₀)]
        have hrest : ∏ e ∈ Finset.univ.erase e₀,
            (if e = e₀ then (if ω e then (1 : ℝ) else 0) * pBiasedChar p (ω e)
              else if e ∈ (edgesInside T₀).erase e₀ then (if ω e then (1 : ℝ) else 0) else 1) =
            ∏ e ∈ (edgesInside T₀).erase e₀, if ω e then (1 : ℝ) else 0 := by
          have h1 : ∀ e ∈ Finset.univ.erase e₀,
              (if e = e₀ then (if ω e then (1 : ℝ) else 0) * pBiasedChar p (ω e)
                else if e ∈ (edgesInside T₀).erase e₀ then (if ω e then (1 : ℝ) else 0) else 1) =
              if e ∈ (edgesInside T₀).erase e₀ then (if ω e then (1 : ℝ) else 0) else 1 := by
            intro e he; simp [(Finset.mem_erase.mp he).1]
          rw [Finset.prod_congr rfl h1, Finset.prod_ite_mem,
            Finset.inter_eq_right.mpr (Finset.erase_subset_erase e₀ (Finset.subset_univ _))]
        simp only [↓reduceIte, hrest]; ring
      simp_rw [hprod]
      rw [Cslib.BitString.bernoulliAverage_prod
        (g := fun e b ↦ if e = e₀ then (if b then (1 : ℝ) else 0) * pBiasedChar p b
          else if e ∈ (edgesInside T₀).erase e₀ then (if b then (1 : ℝ) else 0) else 1)]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e₀)]
      have hfactor_e₀ : (1 - p) * ((if false then (1 : ℝ) else 0) * pBiasedChar p false) +
          p * ((if true then (1 : ℝ) else 0) * pBiasedChar p true) =
          -Real.sqrt (p * (1 - p)) := by
        simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, mul_zero, zero_add, one_mul,
          pBiasedChar_true, mul_neg]
        congr 1
        have h1p : 0 < 1 - p := sub_pos.mpr hp1
        rw [Real.sqrt_div h1p.le, Real.sqrt_mul hp0.le]
        have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
        field_simp [hsp]
        exact (Real.sq_sqrt hp0.le).symm
      have hrest : ∏ e ∈ Finset.univ.erase e₀,
          ((1 - p) * (if e = e₀ then (if false then (1 : ℝ) else 0) * pBiasedChar p false
            else if e ∈ (edgesInside T₀).erase e₀ then (if false then (1 : ℝ) else 0) else 1) +
           p * (if e = e₀ then (if true then (1 : ℝ) else 0) * pBiasedChar p true
            else if e ∈ (edgesInside T₀).erase e₀ then (if true then (1 : ℝ) else 0) else 1)) =
          p ^ 2 := by
        have h1 : ∀ e ∈ Finset.univ.erase e₀,
            (1 - p) * (if e = e₀ then (if false then (1 : ℝ) else 0) * pBiasedChar p false
              else if e ∈ (edgesInside T₀).erase e₀ then (if false then (1 : ℝ) else 0) else 1) +
            p * (if e = e₀ then (if true then (1 : ℝ) else 0) * pBiasedChar p true
              else if e ∈ (edgesInside T₀).erase e₀ then (if true then (1 : ℝ) else 0) else 1) =
            if e ∈ (edgesInside T₀).erase e₀ then p else 1 := fun e he ↦ by
          have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
          by_cases hmem_e : e ∈ (edgesInside T₀).erase e₀ <;> simp [hne, hmem_e]
        rw [Finset.prod_congr rfl h1, Finset.prod_ite_mem,
          Finset.inter_eq_right.mpr (Finset.erase_subset_erase e₀ (Finset.subset_univ _)),
          Finset.prod_const, hcard_er_e₀]
      simp only [↓reduceIte] at hfactor_e₀ hrest ⊢
      rw [hfactor_e₀, hrest]; ring
    · intro T hT hTne
      have he₀not : e₀ ∉ edgesInside T := by
        intro hmem_e₀
        apply hTne
        have hTcard : T.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
        have hvT : v ∈ T := (Finset.mem_filter.mp hT).2
        have hxT : x ∈ T := mem_edgesInside.mp hmem_e₀ x (Sym2.mem_mk_left x y)
        have hyT : y ∈ T := mem_edgesInside.mp hmem_e₀ y (Sym2.mem_mk_right x y)
        have hsub : T₀ ⊆ T := by
          intro w hw
          simp only [T₀, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> assumption
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have hprod : ∀ ω : NonDiagEdge n → Bool,
          (∏ e ∈ edgesInside T, if ω e then (1 : ℝ) else 0) * pBiasedCharSet p H₀ ω =
          ∏ e : NonDiagEdge n,
            (if e ∈ edgesInside T then (if ω e then (1 : ℝ) else 0) else 1) *
              (if e = e₀ then pBiasedChar p (ω e) else 1) := fun ω ↦ by
        rw [pBiasedCharSet_eq_prod, Finset.prod_singleton, Finset.prod_mul_distrib,
          Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_ite_eq']
        simp
      simp_rw [hprod]
      rw [Cslib.BitString.bernoulliAverage_prod
        (g := fun e b ↦ (if e ∈ edgesInside T then (if b then (1 : ℝ) else 0) else 1) *
          (if e = e₀ then pBiasedChar p b else 1))]
      refine Finset.prod_eq_zero (Finset.mem_univ e₀) ?_
      simp only [he₀not, ↓reduceIte, one_mul]
      exact pBiasedChar_expect_zero hp0 hp1
    · intro hnot; exact (hnot hT₀mem).elim
  rw [hval] at hzero
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  exact mul_ne_zero (pow_ne_zero 2 hp0.ne')
    (neg_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos hp0 h1p)).ne') hzero

/-! ### Candidate moment matrix `Λ` with connected truncation (`def:moment-matrix`) -/

/-- A proper ribbon `R` on `Fin n` is valid for connected truncation at vertex bound `D_V` and
boundary `(I, J)` iff `R.IsProper`, `R.A = I`, `R.B = J`, `R.V.card ≤ D_V`, and every vertex of
`R.V` has a path in `R.simpleGraph` to `I ∪ J` (`def:moment-matrix`,
`pseudocalibration.tex:156-161`). -/
@[expose]
def IsValidRibbon {n : ℕ} (D_V : ℕ) (I J : Finset (Fin n)) (R : Ribbon n) : Prop :=
  R.IsProper ∧ R.A = I ∧ R.B = J ∧ R.V.card ≤ D_V ∧
    ∀ v ∈ R.V, ∃ u ∈ I ∪ J, R.simpleGraph.Reachable v u

/-- Finite set of all simple edge sets `H` on vertex set `V` such that every vertex of `V` is
reachable from `S` in `simpleGraphOfEdges H`. -/
@[expose]
noncomputable def validVertexEdgePairs (n D_V : ℕ) (S : Finset (Fin n)) :
    Finset (Finset (Fin n) × Finset (NonDiagEdge n)) := by
  classical
  exact ((Finset.univ : Finset (Finset (Fin n))) ×ˢ
      (Finset.univ : Finset (Finset (NonDiagEdge n)))).filter fun p ↦
    S ⊆ p.1 ∧ p.1.card ≤ D_V ∧ p.2 ⊆ edgesInside p.1 ∧
      ∀ v ∈ p.1, ∃ u ∈ S, (simpleGraphOfEdges p.2).Reachable v u

/-- **Definition (`def:moment-matrix`, `pseudocalibration.tex:150-166`)**:
the candidate moment matrix `Λ` on `SubsetsLe n d`, summing over all connected-truncated proper
ribbons (equivalently `∑_{α ∈ 𝒮} (k/n)^{|V(α)|} (p/(1-p))^{|E(α)|/2} M_α / |Aut(α)|`). -/
noncomputable def candidateMomentMatrix (n d D_V : ℕ) (k p : ℝ)
    (ω : NonDiagEdge n → Bool) : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  Matrix.of fun I J ↦
    ∑ pair ∈ validVertexEdgePairs n D_V (I.1 ∪ J.1),
      (k / n) ^ pair.1.card * (Real.sqrt (p / (1 - p))) ^ pair.2.card *
        pBiasedCharSet p pair.2 ω

/-- **Lemma (`pseudocalibration.tex:178-185`)**:
`candidateMomentMatrix` is SoS-symmetric: entry `(I, J)` depends only on `I ∪ J`. -/
theorem candidateMomentMatrix_isSoSSymmetric (n d D_V : ℕ) (k p : ℝ)
    (ω : NonDiagEdge n → Bool) :
    IsSoSSymmetric (candidateMomentMatrix n d D_V k p ω) := by
  rw [isSoSSymmetric_iff]
  intro I J I' J' hEq
  simp [candidateMomentMatrix, hEq]

/-- **Lemma (`pseudocalibration.tex:187-193`)**:
`Λ[∅, ∅] = 1`, i.e., `Ẽ[1] = 1`. -/
theorem candidateMomentMatrix_empty_eq_one (n d D_V : ℕ) (k p : ℝ)
    (ω : NonDiagEdge n → Bool) :
    candidateMomentMatrix n d D_V k p ω ⟨∅, Nat.zero_le d⟩ ⟨∅, Nat.zero_le d⟩ = 1 := by
  classical
  have hsingle : validVertexEdgePairs n D_V ∅ = {(∅, ∅)} := by
    ext ⟨V, H⟩
    simp only [validVertexEdgePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Finset.empty_subset, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨_, hHsub, hconn⟩
      have hV : V = ∅ := by
        ext v; simp only [Finset.notMem_empty, iff_false]
        intro hv
        obtain ⟨u, hu, _⟩ := hconn v hv
        exact Finset.notMem_empty u hu
      subst hV
      have hH : H = ∅ := by
        ext ⟨e, he⟩
        simp only [Finset.notMem_empty, iff_false]
        intro hmem
        have hsub := hHsub hmem
        rw [mem_edgesInside] at hsub
        induction e using Sym2.ind with
        | _ u v => exact Finset.notMem_empty u (hsub u (Sym2.mem_mk_left u v))
      exact ⟨rfl, hH⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨Nat.zero_le D_V, Finset.empty_subset _, fun _ hv ↦ (Finset.notMem_empty _ hv).elim⟩
  simp [candidateMomentMatrix, hsingle, pBiasedCharSet_eq_prod]

/-- **Lemma (`pseudocalibration.tex:195-205`)**:
`candidateMomentMatrix` satisfies the independent-set feasibility constraints: if `I ∪ J` is not
an independent set of `edgeBoolEquiv n ω`, then `Λ[I, J] = 0`. -/
theorem candidateMomentMatrix_feasible {n d D_V : ℕ} {k p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ω : NonDiagEdge n → Bool) (I J : SubsetsLe n d)
    (hnotind : ¬ (edgeBoolEquiv n ω).IsIndepSet (I.1 ∪ J.1 : Set (Fin n))) :
    candidateMomentMatrix n d D_V k p ω I J = 0 := by
  classical
  have hex_edge : ∃ e₀ ∈ edgesInside (I.1 ∪ J.1), ω e₀ = true := by
    by_contra hall
    push Not at hall
    apply hnotind
    intro u hu v hv huv hadj
    rw [edgeBoolEquiv_adj] at hadj
    have hmem : ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩ ∈ edgesInside (I.1 ∪ J.1) := by
      simp only [mem_edgesInside, Sym2.mem_iff]
      rintro w (rfl | rfl)
      · exact Finset.mem_union.mpr (by simpa using hu)
      · exact Finset.mem_union.mpr (by simpa using hv)
    exact hall _ hmem hadj.2
  obtain ⟨e₀, he₀in, he₀true⟩ := hex_edge
  set P := validVertexEdgePairs n D_V (I.1 ∪ J.1)
  let P_out := P.filter fun pair ↦ e₀ ∉ pair.2
  let P_in := P.filter fun pair ↦ e₀ ∈ pair.2
  have htoggle_in : ∀ pair ∈ P_out, (pair.1, insert e₀ pair.2) ∈ P_in := by
    intro ⟨V, H⟩ hmem
    simp only [P_out, P, validVertexEdgePairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and] at hmem
    simp only [P_in, P, validVertexEdgePairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and, Finset.mem_insert_self, and_true]
    refine ⟨hmem.1.1, hmem.1.2.1, Finset.insert_subset ?_ hmem.1.2.2.1, ?_⟩
    · rw [mem_edgesInside] at he₀in ⊢
      exact fun v hv ↦ hmem.1.1 (he₀in v hv)
    · intro v hv
      obtain ⟨u, hu, hr⟩ := hmem.1.2.2.2 v hv
      exact ⟨u, hu, SimpleGraph.Reachable.mono
        (G := simpleGraphOfEdges H) (G' := simpleGraphOfEdges (insert e₀ H))
        (fun a b ⟨h, he⟩ ↦ ⟨h, Finset.mem_insert_of_mem he⟩) hr⟩
  have htoggle_out : ∀ pair ∈ P_in, (pair.1, pair.2.erase e₀) ∈ P_out := by
    intro ⟨V, H⟩ hmem
    simp only [P_in, P, validVertexEdgePairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and] at hmem
    simp only [P_out, P, validVertexEdgePairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and, Finset.notMem_erase, not_false_eq_true, and_true]
    refine ⟨hmem.1.1, hmem.1.2.1, (Finset.erase_subset e₀ H).trans hmem.1.2.2.1, ?_⟩
    have haux : ∀ {a c : Fin n} (w : (simpleGraphOfEdges H).Walk a c), c ∈ I.1 ∪ J.1 →
        ∃ u ∈ I.1 ∪ J.1, (simpleGraphOfEdges (H.erase e₀)).Reachable a u := by
      intro a c w
      induction w with
      | @nil u => intro hu; exact ⟨u, hu, SimpleGraph.Reachable.rfl⟩
      | @cons a b c hab _ ih =>
        intro hc
        by_cases ha : a ∈ I.1 ∪ J.1
        · exact ⟨a, ha, SimpleGraph.Reachable.rfl⟩
        · obtain ⟨u', hu', hr'⟩ := ih hc
          refine ⟨u', hu', SimpleGraph.Reachable.trans ?_ hr'⟩
          have hne_e₀ : (⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab.1⟩ : NonDiagEdge n) ≠ e₀ := by
            intro hEq
            have ha_in : a ∈ e₀.1 := by rw [← hEq]; exact Sym2.mem_mk_left a b
            exact ha (mem_edgesInside.mp he₀in a ha_in)
          exact SimpleGraph.Adj.reachable ⟨hab.1, Finset.mem_erase.mpr ⟨hne_e₀, hab.2⟩⟩
    intro v hv
    obtain ⟨u, hu, hr⟩ := hmem.1.2.2.2 v hv
    exact hr.elim fun w ↦ haux w hu
  have hdisj : Disjoint P_out P_in := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
  have hunion : P = P_out ∪ P_in := by
    ext pair; simp only [P_out, P_in, Finset.mem_union, Finset.mem_filter]; tauto
  simp only [candidateMomentMatrix, Matrix.of_apply]
  change ∑ pair ∈ P, _ = 0
  rw [hunion, Finset.sum_union hdisj]
  have hsum_in : ∑ pair ∈ P_in,
      (k / n) ^ pair.1.card * (Real.sqrt (p / (1 - p))) ^ pair.2.card *
        pBiasedCharSet p pair.2 ω =
      ∑ pair ∈ P_out,
        (k / n) ^ pair.1.card * (Real.sqrt (p / (1 - p))) ^ pair.2.card *
          pBiasedCharSet p pair.2 ω *
          (Real.sqrt (p / (1 - p)) * pBiasedChar p (ω e₀)) := by
    symm
    refine Finset.sum_bij (fun pair _ ↦ (pair.1, insert e₀ pair.2))
      (fun pair hpair ↦ htoggle_in pair hpair) ?_ ?_ ?_
    · intro ⟨V₁, H₁⟩ h₁ ⟨V₂, H₂⟩ h₂ hEq
      have h1not : e₀ ∉ H₁ := (Finset.mem_filter.mp h₁).2
      have h2not : e₀ ∉ H₂ := (Finset.mem_filter.mp h₂).2
      rcases Prod.mk.inj hEq with ⟨rfl, hH⟩
      refine Prod.ext rfl ?_
      calc H₁ = (insert e₀ H₁).erase e₀ := (Finset.erase_insert h1not).symm
        _ = (insert e₀ H₂).erase e₀ := by rw [hH]
        _ = H₂ := Finset.erase_insert h2not
    · intro ⟨V, H⟩ hmem
      exact ⟨(V, H.erase e₀), htoggle_out (V, H) hmem,
        Prod.ext rfl (Finset.insert_erase (Finset.mem_filter.mp hmem).2)⟩
    · intro ⟨V, H⟩ hmem
      have hnot : e₀ ∉ H := (Finset.mem_filter.mp hmem).2
      rw [Finset.card_insert_of_notMem hnot, pow_succ, pBiasedCharSet_eq_prod,
        pBiasedCharSet_eq_prod, Finset.prod_insert hnot]
      ring
  rw [hsum_in, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun pair _ ↦ ?_
  have hzero_edge : 1 + Real.sqrt (p / (1 - p)) * pBiasedChar p (ω e₀) = 0 := by
    rw [he₀true]; simpa using one_add_sqrt_mul_pBiasedChar hp0 hp1 true
  calc _ = (k / n) ^ pair.1.card * (Real.sqrt (p / (1 - p))) ^ pair.2.card *
            pBiasedCharSet p pair.2 ω *
              (1 + Real.sqrt (p / (1 - p)) * pBiasedChar p (ω e₀)) := by ring
    _ = 0 := by rw [hzero_edge, mul_zero]

/-! ### Objective value mean, variance, and concentration (`pseudocalibration.tex:207-240`) -/

/-- Objective value `∑_v Λ[{v}, ∅]` of the candidate moment matrix. -/
@[expose] noncomputable def candidateMomentMatrixObjective (n d D_V : ℕ) (hd : 1 ≤ d) (k p : ℝ)
    (ω : NonDiagEdge n → Bool) : ℝ :=
  ∑ v : Fin n, candidateMomentMatrix n d D_V k p ω ⟨{v}, by simpa using hd⟩ ⟨∅, Nat.zero_le d⟩

/-- **Claim (`pseudocalibration.tex:211-217`)**:
for `1 ≤ d`, `1 ≤ D_V`, and `0 < p < 1`, the expected pseudo-moment of each variable is
`E[Λ[{v}, ∅]] = k / n`. -/
theorem expect_candidateMomentMatrix_singleton {n d D_V : ℕ} (hd : 1 ≤ d) (hDV : 1 ≤ D_V)
    {k p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v : Fin n) :
    Cslib.BitString.bernoulliAverage p (fun ω : NonDiagEdge n → Bool ↦
      candidateMomentMatrix n d D_V k p ω ⟨{v}, by simpa using hd⟩ ⟨∅, Nat.zero_le d⟩) =
      k / n := by
  classical
  simp only [candidateMomentMatrix, Matrix.of_apply, Finset.union_empty]
  rw [Cslib.BitString.bernoulliAverage_sum]
  have hmem0 : ({v}, (∅ : Finset (NonDiagEdge n))) ∈ validVertexEdgePairs n D_V {v} := by
    simp only [validVertexEdgePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Finset.card_singleton]
    exact ⟨Finset.Subset.refl _, hDV, Finset.empty_subset _,
      fun w hw ↦ ⟨v, Finset.mem_singleton_self v, by rw [Finset.mem_singleton.mp hw]⟩⟩
  rw [Finset.sum_eq_single ({v}, ∅)]
  · simp [Cslib.BitString.bernoulliAverage_const, pBiasedCharSet_eq_prod]
  · intro ⟨V, H⟩ hmem hne
    rw [Cslib.BitString.bernoulliAverage_const_mul,
      bernoulliAverage_pBiasedCharSet hp0 hp1 H]
    have hHne : H ≠ ∅ := by
      intro hH0; subst hH0; apply hne; refine Prod.ext ?_ rfl
      simp only [validVertexEdgePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at hmem
      ext w
      simp only [Finset.mem_singleton]
      constructor
      · intro hw
        obtain ⟨u, hu, hr⟩ := hmem.2.2.2 w hw
        have huv : u = v := Finset.mem_singleton.mp hu
        rw [huv] at hr
        refine hr.elim fun walk ↦ ?_
        cases walk with
        | nil => rfl
        | cons hab _ => exact (Finset.notMem_empty _ hab.2).elim
      · rintro rfl; exact hmem.1 (Finset.mem_singleton_self w)
    simp [hHne]
  · intro h; exact (h hmem0).elim

/-- Expected objective value: `E[∑_v Λ[{v}, ∅]] = k` for `1 ≤ n`, `1 ≤ d`, `1 ≤ D_V`. -/
theorem expect_candidateMomentMatrix_objective {n d D_V : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hDV : 1 ≤ D_V) {k p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Cslib.BitString.bernoulliAverage p (candidateMomentMatrixObjective n d D_V hd k p) = k := by
  unfold candidateMomentMatrixObjective
  rw [Cslib.BitString.bernoulliAverage_sum]
  have hterm : ∀ v : Fin n,
      Cslib.BitString.bernoulliAverage p (fun ω ↦
        candidateMomentMatrix n d D_V k p ω ⟨{v}, by simpa using hd⟩ ⟨∅, Nat.zero_le d⟩) =
      k / n := fun v ↦ expect_candidateMomentMatrix_singleton hd hDV hp0 hp1 v
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

/-- Connected nonempty edge sets with at most `D_V` incident vertices. -/
private noncomputable def connectedEdgeSets (n D_V : ℕ) : Finset (Finset (NonDiagEdge n)) := by
  classical
  exact (Finset.univ : Finset (Finset (NonDiagEdge n))).filter fun H ↦
    H.Nonempty ∧ (edgeFinsetVerts H).card ≤ D_V ∧
      ∀ u ∈ edgeFinsetVerts H, ∀ w ∈ edgeFinsetVerts H, (simpleGraphOfEdges H).Reachable u w

/-- Helper: every connected nonempty edge set `H` on vertex set `V` of size `m ≥ 2` contains a
spanning-tree-sized subset of size `m - 1` generated by a parent function `V \ {r} → V`, so
`∑_{H conn on V} x^|H| ≤ m^(m-1) * x^(m-1) * (1 + x)^C(m, 2)`. -/
private lemma sum_connected_on_vertexSet_le {n : ℕ} (V : Finset (Fin n)) (hV2 : 2 ≤ V.card)
    {x : ℝ} (hx : 0 ≤ x)
    [DecidablePred fun H : Finset (NonDiagEdge n) ↦
      edgeFinsetVerts H = V ∧ ∀ u ∈ V, ∀ w ∈ V, (simpleGraphOfEdges H).Reachable u w] :
    (∑ H ∈ (edgesInside V).powerset.filter (fun H ↦
        edgeFinsetVerts H = V ∧ ∀ u ∈ V, ∀ w ∈ V, (simpleGraphOfEdges H).Reachable u w),
      x ^ H.card) ≤
      (V.card : ℝ) ^ (V.card - 1) * x ^ (V.card - 1) * (1 + x) ^ (V.card.choose 2) := by
  classical
  have hfilt : (edgesInside V).powerset.filter (fun H ↦
        edgeFinsetVerts H = V ∧ ∀ u ∈ V, ∀ w ∈ V, (simpleGraphOfEdges H).Reachable u w) =
      @Finset.filter _ (fun H ↦
        edgeFinsetVerts H = V ∧ ∀ u ∈ V, ∀ w ∈ V, (simpleGraphOfEdges H).Reachable u w)
        (by infer_instance) (edgesInside V).powerset := by ext; simp
  rw [hfilt]
  obtain ⟨r, hrV⟩ := Finset.card_pos.mp (show 0 < V.card by omega)
  let W := V.erase r
  have hWcard : W.card = V.card - 1 := Finset.card_erase_of_mem hrV
  let edgeOf : { f : W → V // ∀ w : W, (f w).1 ≠ w.1 } → Finset (NonDiagEdge n) :=
    fun f ↦ Finset.univ.image fun w : W ↦
      ⟨s(w.1, (f.1 w).1), Sym2.mk_isDiag_iff.not.mpr (f.2 w).symm⟩
  let goodF : Finset { f : W → V // ∀ w : W, (f w).1 ≠ w.1 } :=
    Finset.univ.filter fun f ↦ (edgeOf f).card = V.card - 1 ∧ edgeOf f ⊆ edgesInside V
  -- Every connected H on V is covered by some f ∈ goodF with edgeOf f ⊆ H
  have hcover : ∀ H ∈ (edgesInside V).powerset.filter (fun H ↦
      edgeFinsetVerts H = V ∧ ∀ u ∈ V, ∀ w ∈ V, (simpleGraphOfEdges H).Reachable u w),
      ∃ f ∈ goodF, edgeOf f ⊆ H := by
    intro H hH
    have hHsub : H ⊆ edgesInside V := Finset.mem_powerset.mp (Finset.mem_filter.mp hH).1
    have hHconn := (Finset.mem_filter.mp hH).2.2
    -- Define shortest walk distance to r for each u ∈ V
    have hex_len : ∀ u : V, ∃ k : ℕ, ∃ w : (simpleGraphOfEdges H).Walk u.1 r, w.length = k :=
      fun u ↦ (hHconn u.1 u.2 r hrV).elim fun w ↦ ⟨w.length, w, rfl⟩
    let d : V → ℕ := fun u ↦ Nat.find (hex_len u)
    -- For each w ∈ W, w ≠ r so shortest walk has positive length, giving a neighbor b ∈ V with
    -- edge {w, b} ∈ H and d b < d w
    have hparent : ∀ w : W, ∃ b : V, ∃ hne : b.1 ≠ w.1,
        (⟨s(w.1, b.1), Sym2.mk_isDiag_iff.not.mpr hne.symm⟩ : NonDiagEdge n) ∈ H ∧
        d b < d ⟨w.1, Finset.mem_of_mem_erase w.2⟩ := by
      intro w
      have hwV : w.1 ∈ V := Finset.mem_of_mem_erase w.2
      have hwr : w.1 ≠ r := (Finset.mem_erase.mp w.2).1
      obtain ⟨walk, hlen⟩ := Nat.find_spec (hex_len ⟨w.1, hwV⟩)
      have haux : ∀ {x : Fin n} (hxV : x ∈ V) (p : (simpleGraphOfEdges H).Walk x r),
          x ≠ r → p.length = d ⟨x, hxV⟩ →
          ∃ b : V, ∃ hne : b.1 ≠ x,
            (⟨s(x, b.1), Sym2.mk_isDiag_iff.not.mpr hne.symm⟩ : NonDiagEdge n) ∈ H ∧
            d b < d ⟨x, hxV⟩ := by
        intro x hxV p hxr hplen
        cases p with
        | nil => exact (hxr rfl).elim
        | @cons _ b _ hab walk' =>
          have heH : ⟨s(x, b), Sym2.mk_isDiag_iff.not.mpr hab.1⟩ ∈ H := hab.2
          have hbV : b ∈ V := mem_edgesInside.mp (hHsub heH) b (Sym2.mem_mk_right x b)
          refine ⟨⟨b, hbV⟩, hab.1.symm, heH, ?_⟩
          have hdb_le : d ⟨b, hbV⟩ ≤ walk'.length := Nat.find_min' (hex_len ⟨b, hbV⟩) ⟨walk', rfl⟩
          have hdw : d ⟨x, hxV⟩ = walk'.length + 1 := by
            simpa [SimpleGraph.Walk.length_cons] using hplen.symm
          omega
      exact haux hwV walk hwr hlen
    choose f hfne hfH hfdist using hparent
    refine ⟨⟨f, hfne⟩, ?_, ?_⟩
    · simp only [goodF, Finset.mem_filter, Finset.mem_univ, true_and]
      have hsub_H : edgeOf ⟨f, hfne⟩ ⊆ H := by
        intro e he
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp he
        exact hfH w
      refine ⟨?_, hsub_H.trans hHsub⟩
      have hinj : Function.Injective (fun w : W ↦
          (⟨s(w.1, (f w).1), Sym2.mk_isDiag_iff.not.mpr (hfne w).symm⟩ : NonDiagEdge n)) := by
        intro w₁ w₂ hEq
        have hsym : s(w₁.1, (f w₁).1) = s(w₂.1, (f w₂).1) := congrArg Subtype.val hEq
        rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Subtype.ext h1
        · exfalso
          have hd1 := hfdist w₁
          have hd2 := hfdist w₂
          have heq1 : (⟨w₁.1, Finset.mem_of_mem_erase w₁.2⟩ : V) = f w₂ := Subtype.ext h1
          have heq2 : f w₁ = (⟨w₂.1, Finset.mem_of_mem_erase w₂.2⟩ : V) := Subtype.ext h2
          rw [heq2] at hd1; rw [← heq1] at hd2
          omega
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe, hWcard]
    · intro e he
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp he
      exact hfH w
  -- Union bound over f ∈ goodF
  set S := (edgesInside V).powerset.filter (fun H ↦
      edgeFinsetVerts H = V ∧ ∀ u ∈ V, ∀ w ∈ V, (simpleGraphOfEdges H).Reachable u w)
  have hsum_le : ∑ H ∈ S, x ^ H.card ≤
      ∑ f ∈ goodF, ∑ H ∈ (edgesInside V).powerset.filter (fun H ↦ edgeOf f ⊆ H), x ^ H.card := by
    have hpt : ∀ H ∈ S, x ^ H.card ≤
        ∑ f ∈ goodF, if edgeOf f ⊆ H then x ^ H.card else 0 := by
      intro H hH
      obtain ⟨f₀, hf₀mem, hf₀sub⟩ := hcover H hH
      have hle := Finset.single_le_sum
        (f := fun f ↦ if edgeOf f ⊆ H then x ^ H.card else 0)
        (fun f _ ↦ by split_ifs <;> positivity) hf₀mem
      simpa [hf₀sub] using hle
    calc ∑ H ∈ S, x ^ H.card
        ≤ ∑ H ∈ S, ∑ f ∈ goodF, if edgeOf f ⊆ H then x ^ H.card else 0 :=
          Finset.sum_le_sum hpt
      _ = ∑ f ∈ goodF, ∑ H ∈ S, if edgeOf f ⊆ H then x ^ H.card else 0 := Finset.sum_comm
      _ ≤ ∑ f ∈ goodF, ∑ H ∈ (edgesInside V).powerset, if edgeOf f ⊆ H then x ^ H.card else 0 := by
          refine Finset.sum_le_sum fun f _ ↦ ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ by split_ifs <;> positivity)
      _ = ∑ f ∈ goodF,
            ∑ H ∈ (edgesInside V).powerset.filter (fun H ↦ edgeOf f ⊆ H), x ^ H.card := by
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [Finset.sum_filter]
  -- Evaluate the inner sum for each f ∈ goodF
  have hinner : ∀ f ∈ goodF,
      (∑ H ∈ (edgesInside V).powerset.filter (fun H ↦ edgeOf f ⊆ H), x ^ H.card) ≤
        x ^ (V.card - 1) * (1 + x) ^ (V.card.choose 2) := by
    intro f hf
    have hfcard : (edgeOf f).card = V.card - 1 := (Finset.mem_filter.mp hf).2.1
    have hfsub : edgeOf f ⊆ edgesInside V := (Finset.mem_filter.mp hf).2.2
    have hbij : ∑ H ∈ (edgesInside V).powerset.filter (fun H ↦ edgeOf f ⊆ H), x ^ H.card =
        ∑ E' ∈ (edgesInside V \ edgeOf f).powerset, x ^ (edgeOf f).card * x ^ E'.card := by
      refine Finset.sum_bij (fun H _ ↦ H \ edgeOf f) ?_ ?_ ?_ ?_
      · intro H hH
        rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp (Finset.mem_filter.mp hH).1)
          (Finset.Subset.refl _)
      · intro H₁ h₁ H₂ h₂ hEq
        have hs1 : edgeOf f ⊆ H₁ := (Finset.mem_filter.mp h₁).2
        have hs2 : edgeOf f ⊆ H₂ := (Finset.mem_filter.mp h₂).2
        rw [← Finset.union_sdiff_of_subset hs1, ← Finset.union_sdiff_of_subset hs2, hEq]
      · intro E' hE'
        have hE'sub : E' ⊆ edgesInside V \ edgeOf f := Finset.mem_powerset.mp hE'
        have hdisj : Disjoint E' (edgeOf f) :=
          Finset.disjoint_of_subset_left hE'sub Finset.sdiff_disjoint
        refine ⟨edgeOf f ∪ E', ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.union_subset hfsub (hE'sub.trans Finset.sdiff_subset),
            Finset.subset_union_left⟩
        · rw [Finset.union_sdiff_cancel_left hdisj.symm]
      · intro H hH
        have hs : edgeOf f ⊆ H := (Finset.mem_filter.mp hH).2
        rw [← pow_add, add_comm, Finset.card_sdiff_add_card_eq_card hs]
    rw [hbij, ← Finset.mul_sum, hfcard]
    have hbinom : ∑ E' ∈ (edgesInside V \ edgeOf f).powerset, x ^ E'.card =
        (1 + x) ^ (edgesInside V \ edgeOf f).card := by
      rw [add_comm, add_pow, Finset.sum_powerset]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have : ∑ E' ∈ (edgesInside V \ edgeOf f).powersetCard k, x ^ E'.card =
          ∑ _E' ∈ (edgesInside V \ edgeOf f).powersetCard k, x ^ k :=
        Finset.sum_congr rfl fun E' hE' ↦ by rw [(Finset.mem_powersetCard.mp hE').2]
      rw [this, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, one_pow, mul_one,
        mul_comm]
    rw [hbinom]
    have hle_card : (edgesInside V \ edgeOf f).card ≤ V.card.choose 2 := by
      rw [← card_edgesInside V]
      exact Finset.card_le_card Finset.sdiff_subset
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith) hle_card) (pow_nonneg hx _)
  calc ∑ H ∈ S, x ^ H.card
      ≤ ∑ f ∈ goodF, x ^ (V.card - 1) * (1 + x) ^ (V.card.choose 2) :=
        hsum_le.trans (Finset.sum_le_sum hinner)
    _ = (goodF.card : ℝ) * (x ^ (V.card - 1) * (1 + x) ^ (V.card.choose 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (V.card : ℝ) ^ (V.card - 1) * x ^ (V.card - 1) * (1 + x) ^ (V.card.choose 2) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hcard_goodF : goodF.card ≤ V.card ^ (V.card - 1) := by
          calc goodF.card
              ≤ Fintype.card { f : W → V // ∀ w : W, (f w).1 ≠ w.1 } := Finset.card_le_univ _
            _ ≤ Fintype.card (W → V) :=
                Fintype.card_le_of_injective Subtype.val Subtype.val_injective
            _ = V.card ^ (V.card - 1) := by
                rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, hWcard]
        exact_mod_cast hcard_goodF

/-- **Generalized variance bound (`pseudocalibration.tex:218-235`)**:
for any per-vertex edge-density factor `M_obj > 0` satisfying `((1 - p)⁻¹)^(m.choose 2) ≤ M_obj^m`
for all `m ≤ D_V` and `8 * exp 1 * M_obj * k^2 * p ≤ n`,
`Var(∑_v Λ[{v}, ∅]) ≤ 16 * (exp 1 * M_obj)^2 * k^2 * (k^2 * p / n^2)`. -/
theorem variance_candidateMomentMatrix_objective_le_of_base {n d D_V : ℕ} (hn : 1 ≤ n)
    (hd : 1 ≤ d) (hDV : 1 ≤ D_V) {k p M_obj : ℝ} (hk : 0 ≤ k) (hp0 : 0 < p) (hp12 : p ≤ 1 / 2)
    (hM_pos : 0 < M_obj) (hM : ∀ m ≤ D_V, ((1 - p)⁻¹) ^ (m.choose 2) ≤ M_obj ^ m)
    (hk_small : 8 * Real.exp 1 * M_obj * k ^ 2 * p ≤ n) :
    Cslib.BitString.bernoulliAverage p (fun ω : NonDiagEdge n → Bool ↦
      (candidateMomentMatrixObjective n d D_V hd k p ω - k) ^ 2) ≤
      16 * (Real.exp 1 * M_obj) ^ 2 * k ^ 2 * (k ^ 2 * p / (n : ℝ) ^ 2) := by
  classical
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  -- Express candidateMomentMatrixObjective - k directly in the orthonormal p-biased Fourier basis
  have hdiff_fourier : ∀ ω : NonDiagEdge n → Bool,
      candidateMomentMatrixObjective n d D_V hd k p ω - k =
        ∑ H ∈ connectedEdgeSets n D_V,
          ((edgeFinsetVerts H).card : ℝ) * (k / n) ^ (edgeFinsetVerts H).card *
            (Real.sqrt (p / (1 - p))) ^ H.card * pBiasedCharSet p H ω := by
    intro ω
    have hsplit_v : ∀ v : Fin n,
        candidateMomentMatrix n d D_V k p ω ⟨{v}, by simpa using hd⟩ ⟨∅, Nat.zero_le d⟩ -
          k / n =
        ∑ H ∈ (connectedEdgeSets n D_V).filter (fun H ↦ v ∈ edgeFinsetVerts H),
          (k / n) ^ (edgeFinsetVerts H).card * (Real.sqrt (p / (1 - p))) ^ H.card *
            pBiasedCharSet p H ω := by
      intro v
      simp only [candidateMomentMatrix, Matrix.of_apply, Finset.union_empty]
      have hmem0 : ({v}, (∅ : Finset (NonDiagEdge n))) ∈ validVertexEdgePairs n D_V {v} := by
        simp only [validVertexEdgePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and, Finset.card_singleton]
        exact ⟨Finset.Subset.refl _, hDV, Finset.empty_subset _,
          fun w hw ↦ ⟨v, Finset.mem_singleton_self v, by rw [Finset.mem_singleton.mp hw]⟩⟩
      rw [← Finset.add_sum_erase _ _ hmem0]
      have h0val : (k / n) ^ ({v} : Finset (Fin n)).card *
          (Real.sqrt (p / (1 - p))) ^ (∅ : Finset (NonDiagEdge n)).card *
          pBiasedCharSet p ∅ ω = k / n := by
        simp [pBiasedCharSet_eq_prod]
      rw [h0val, add_sub_cancel_left]
      refine Finset.sum_bij (fun pair _ ↦ pair.2) ?_ ?_ ?_ ?_
      · intro ⟨V, H⟩ hmem
        have hne0 : (V, H) ≠ ({v}, ∅) := (Finset.mem_erase.mp hmem).1
        have hv_mem := (Finset.mem_erase.mp hmem).2
        simp only [validVertexEdgePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and, Finset.singleton_subset_iff] at hv_mem
        rcases hv_mem with ⟨hvV, hVDV, hHsub, hreach⟩
        have hHne : H.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hH0; subst hH0; apply hne0; refine Prod.ext ?_ rfl
          ext w; simp only [Finset.mem_singleton]
          constructor
          · intro hw
            obtain ⟨u, hu, hr⟩ := hreach w hw
            rw [Finset.mem_singleton.mp hu] at hr
            refine hr.elim fun walk ↦ ?_
            cases walk with
            | nil => rfl
            | cons hab _ => exact (Finset.notMem_empty _ hab.2).elim
          · rintro rfl; exact hvV
        have hVeq : edgeFinsetVerts H = V := by
          ext w
          constructor
          · intro hw
            obtain ⟨e, heH, hwe⟩ := mem_edgeFinsetVerts.mp hw
            exact mem_edgesInside.mp (hHsub heH) w hwe
          · intro hwV
            by_cases hwv : w = v
            · subst hwv
              obtain ⟨e, heH⟩ := hHne
              rcases e with ⟨s, hs⟩
              induction s using Sym2.ind with
              | _ a b =>
                have haV : a ∈ V := mem_edgesInside.mp (hHsub heH) a (Sym2.mem_mk_left a b)
                by_cases hav : a = w
                · subst hav
                  exact mem_edgeFinsetVerts.mpr ⟨_, heH, Sym2.mem_mk_left a b⟩
                · obtain ⟨u, hu, hr⟩ := hreach a haV
                  rw [Finset.mem_singleton.mp hu] at hr
                  refine hr.symm.elim fun walk ↦ ?_
                  cases walk with
                  | nil => exact (hav rfl).elim
                  | @cons _ c _ hwc _ =>
                    exact mem_edgeFinsetVerts.mpr ⟨_, hwc.2, Sym2.mem_mk_left w c⟩
            · obtain ⟨u, hu, hr⟩ := hreach w hwV
              rw [Finset.mem_singleton.mp hu] at hr
              refine hr.elim fun walk ↦ ?_
              cases walk with
              | nil => exact (hwv rfl).elim
              | @cons _ c _ hwc _ =>
                exact mem_edgeFinsetVerts.mpr ⟨_, hwc.2, Sym2.mem_mk_left w c⟩
        simp only [connectedEdgeSets, Finset.mem_filter, Finset.mem_univ, true_and, hVeq]
        refine ⟨⟨hHne, hVDV, fun a ha b hb ↦ ?_⟩, hvV⟩
        obtain ⟨u₁, hu₁, hr₁⟩ := hreach a ha
        obtain ⟨u₂, hu₂, hr₂⟩ := hreach b hb
        rw [Finset.mem_singleton.mp hu₁] at hr₁
        rw [Finset.mem_singleton.mp hu₂] at hr₂
        exact hr₁.trans hr₂.symm
      · intro ⟨V₁, H₁⟩ h₁ ⟨V₂, H₂⟩ h₂ hEq
        dsimp only at hEq; subst hEq
        have hVeq : ∀ V, (V, H₁) ∈ (validVertexEdgePairs n D_V {v}).erase ({v}, ∅) →
            V = edgeFinsetVerts H₁ := by
          intro V hmem
          have hne0 := (Finset.mem_erase.mp hmem).1
          have hv_mem := (Finset.mem_erase.mp hmem).2
          simp only [validVertexEdgePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            true_and, Finset.singleton_subset_iff] at hv_mem
          rcases hv_mem with ⟨hvV, _, hHsub, hreach⟩
          have hHne : H₁.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]; intro hH0; subst hH0; apply hne0
            refine Prod.ext ?_ rfl; ext w; simp only [Finset.mem_singleton]
            constructor
            · intro hw; obtain ⟨u, hu, hr⟩ := hreach w hw
              rw [Finset.mem_singleton.mp hu] at hr
              refine hr.elim fun walk ↦ ?_
              cases walk with
              | nil => rfl
              | cons hab _ => exact (Finset.notMem_empty _ hab.2).elim
            · rintro rfl; exact hvV
          ext w
          constructor
          · intro hwV
            by_cases hwv : w = v
            · subst hwv; obtain ⟨e, heH⟩ := hHne; rcases e with ⟨s, hs⟩
              induction s using Sym2.ind with
              | _ a b =>
                have haV : a ∈ V := mem_edgesInside.mp (hHsub heH) a (Sym2.mem_mk_left a b)
                by_cases hav : a = w
                · subst hav; exact mem_edgeFinsetVerts.mpr ⟨_, heH, Sym2.mem_mk_left a b⟩
                · obtain ⟨u, hu, hr⟩ := hreach a haV
                  rw [Finset.mem_singleton.mp hu] at hr
                  refine hr.symm.elim fun walk ↦ ?_
                  cases walk with
                  | nil => exact (hav rfl).elim
                  | @cons _ c _ hwc _ =>
                    exact mem_edgeFinsetVerts.mpr ⟨_, hwc.2, Sym2.mem_mk_left w c⟩
            · obtain ⟨u, hu, hr⟩ := hreach w hwV
              rw [Finset.mem_singleton.mp hu] at hr
              refine hr.elim fun walk ↦ ?_
              cases walk with
              | nil => exact (hwv rfl).elim
              | @cons _ c _ hwc _ =>
                exact mem_edgeFinsetVerts.mpr ⟨_, hwc.2, Sym2.mem_mk_left w c⟩
          · intro hw
            obtain ⟨e, heH, hwe⟩ := mem_edgeFinsetVerts.mp hw
            exact mem_edgesInside.mp (hHsub heH) w hwe
        exact Prod.ext ((hVeq V₁ h₁).trans (hVeq V₂ h₂).symm) rfl
      · intro H hH
        simp only [connectedEdgeSets, Finset.mem_filter, Finset.mem_univ, true_and] at hH
        rcases hH with ⟨⟨hHne, hVDV, hconn⟩, hvH⟩
        refine ⟨(edgeFinsetVerts H, H), ?_, rfl⟩
        rw [Finset.mem_erase]
        refine ⟨fun hEq ↦ hHne.ne_empty (congrArg Prod.snd hEq), ?_⟩
        simp only [validVertexEdgePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and, Finset.singleton_subset_iff]
        refine ⟨hvH, hVDV, ?_, fun w hw ↦ ⟨v, Finset.mem_singleton_self v, hconn w hw v hvH⟩⟩
        intro e he
        rw [mem_edgesInside]
        exact fun u hu ↦ mem_edgeFinsetVerts.mpr ⟨e, he, hu⟩
      · intro ⟨V, H⟩ hmem
        have hVeq : V = edgeFinsetVerts H := by
          have hne0 := (Finset.mem_erase.mp hmem).1
          have hv_mem := (Finset.mem_erase.mp hmem).2
          simp only [validVertexEdgePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            true_and, Finset.singleton_subset_iff] at hv_mem
          rcases hv_mem with ⟨hvV, _, hHsub, hreach⟩
          have hHne : H.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]; intro hH0; subst hH0; apply hne0
            refine Prod.ext ?_ rfl; ext w; simp only [Finset.mem_singleton]
            constructor
            · intro hw; obtain ⟨u, hu, hr⟩ := hreach w hw
              rw [Finset.mem_singleton.mp hu] at hr
              refine hr.elim fun walk ↦ ?_
              cases walk with
              | nil => rfl
              | cons hab _ => exact (Finset.notMem_empty _ hab.2).elim
            · rintro rfl; exact hvV
          ext w
          constructor
          · intro hwV
            by_cases hwv : w = v
            · subst hwv; obtain ⟨e, heH⟩ := hHne; rcases e with ⟨s, hs⟩
              induction s using Sym2.ind with
              | _ a b =>
                have haV : a ∈ V := mem_edgesInside.mp (hHsub heH) a (Sym2.mem_mk_left a b)
                by_cases hav : a = w
                · subst hav; exact mem_edgeFinsetVerts.mpr ⟨_, heH, Sym2.mem_mk_left a b⟩
                · obtain ⟨u, hu, hr⟩ := hreach a haV
                  rw [Finset.mem_singleton.mp hu] at hr
                  refine hr.symm.elim fun walk ↦ ?_
                  cases walk with
                  | nil => exact (hav rfl).elim
                  | @cons _ c _ hwc _ =>
                    exact mem_edgeFinsetVerts.mpr ⟨_, hwc.2, Sym2.mem_mk_left w c⟩
            · obtain ⟨u, hu, hr⟩ := hreach w hwV
              rw [Finset.mem_singleton.mp hu] at hr
              refine hr.elim fun walk ↦ ?_
              cases walk with
              | nil => exact (hwv rfl).elim
              | @cons _ c _ hwc _ =>
                exact mem_edgeFinsetVerts.mpr ⟨_, hwc.2, Sym2.mem_mk_left w c⟩
          · intro hw
            obtain ⟨e, heH, hwe⟩ := mem_edgeFinsetVerts.mp hw
            exact mem_edgesInside.mp (hHsub heH) w hwe
        rw [hVeq]
    have hsum_k : k = ∑ _v : Fin n, k / n := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    calc candidateMomentMatrixObjective n d D_V hd k p ω - k
        = ∑ v : Fin n, (candidateMomentMatrix n d D_V k p ω
            ⟨{v}, by simpa using hd⟩ ⟨∅, Nat.zero_le d⟩ - k / n) := by
          unfold candidateMomentMatrixObjective
          conv_lhs => arg 2; rw [hsum_k]
          rw [Finset.sum_sub_distrib]
      _ = ∑ v : Fin n, ∑ H ∈ connectedEdgeSets n D_V,
            if v ∈ edgeFinsetVerts H then
              (k / n) ^ (edgeFinsetVerts H).card * (Real.sqrt (p / (1 - p))) ^ H.card *
                pBiasedCharSet p H ω
            else 0 := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [hsplit_v v, Finset.sum_filter]
      _ = ∑ H ∈ connectedEdgeSets n D_V, ∑ v : Fin n,
            if v ∈ edgeFinsetVerts H then
              (k / n) ^ (edgeFinsetVerts H).card * (Real.sqrt (p / (1 - p))) ^ H.card *
                pBiasedCharSet p H ω
            else 0 := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun H _ ↦ ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]
          ring
  -- Apply Parseval / orthonormality of pBiasedCharSet
  have hparseval : Cslib.BitString.bernoulliAverage p (fun ω : NonDiagEdge n → Bool ↦
      (candidateMomentMatrixObjective n d D_V hd k p ω - k) ^ 2) =
      ∑ H ∈ connectedEdgeSets n D_V,
        ((edgeFinsetVerts H).card : ℝ) ^ 2 * (k / n) ^ (2 * (edgeFinsetVerts H).card) *
          (p / (1 - p)) ^ H.card := by
    simp_rw [hdiff_fourier, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Cslib.BitString.bernoulliAverage_sum]
    refine Finset.sum_congr rfl fun H₁ hH₁ ↦ ?_
    rw [Cslib.BitString.bernoulliAverage_sum, Finset.sum_eq_single H₁]
    · have hfac : ∀ ω,
          (((edgeFinsetVerts H₁).card : ℝ) * (k / n) ^ (edgeFinsetVerts H₁).card *
              (Real.sqrt (p / (1 - p))) ^ H₁.card * pBiasedCharSet p H₁ ω) *
            (((edgeFinsetVerts H₁).card : ℝ) * (k / n) ^ (edgeFinsetVerts H₁).card *
              (Real.sqrt (p / (1 - p))) ^ H₁.card * pBiasedCharSet p H₁ ω) =
          (((edgeFinsetVerts H₁).card : ℝ) ^ 2 * (k / n) ^ (2 * (edgeFinsetVerts H₁).card) *
              (p / (1 - p)) ^ H₁.card) * (pBiasedCharSet p H₁ ω * pBiasedCharSet p H₁ ω) := by
        intro ω
        have hsq : (Real.sqrt (p / (1 - p))) ^ H₁.card * (Real.sqrt (p / (1 - p))) ^ H₁.card =
            (p / (1 - p)) ^ H₁.card := by
          rw [← mul_pow, Real.mul_self_sqrt (by positivity)]
        have hkn2 : (k / n) ^ (edgeFinsetVerts H₁).card * (k / n) ^ (edgeFinsetVerts H₁).card =
            (k / n) ^ (2 * (edgeFinsetVerts H₁).card) := by
          rw [← pow_add, two_mul]
        calc _ = ((edgeFinsetVerts H₁).card : ℝ) ^ 2 *
              ((k / n) ^ (edgeFinsetVerts H₁).card * (k / n) ^ (edgeFinsetVerts H₁).card) *
              ((Real.sqrt (p / (1 - p))) ^ H₁.card * (Real.sqrt (p / (1 - p))) ^ H₁.card) *
              (pBiasedCharSet p H₁ ω * pBiasedCharSet p H₁ ω) := by ring
          _ = _ := by rw [hsq, hkn2]
      simp_rw [hfac]
      rw [Cslib.BitString.bernoulliAverage_const_mul,
        bernoulliAverage_pBiasedCharSet_mul hp0 hp1 H₁ H₁, ite_eq_left rfl, mul_one, sq]
    · intro H₂ _ hne
      have hfac : ∀ ω,
          (((edgeFinsetVerts H₁).card : ℝ) * (k / n) ^ (edgeFinsetVerts H₁).card *
              (Real.sqrt (p / (1 - p))) ^ H₁.card * pBiasedCharSet p H₁ ω) *
            (((edgeFinsetVerts H₂).card : ℝ) * (k / n) ^ (edgeFinsetVerts H₂).card *
              (Real.sqrt (p / (1 - p))) ^ H₂.card * pBiasedCharSet p H₂ ω) =
          (((edgeFinsetVerts H₁).card : ℝ) * (k / n) ^ (edgeFinsetVerts H₁).card *
              (Real.sqrt (p / (1 - p))) ^ H₁.card *
              (((edgeFinsetVerts H₂).card : ℝ) * (k / n) ^ (edgeFinsetVerts H₂).card *
                (Real.sqrt (p / (1 - p))) ^ H₂.card)) *
            (pBiasedCharSet p H₁ ω * pBiasedCharSet p H₂ ω) := fun _ ↦ by ring
      simp_rw [hfac]
      rw [Cslib.BitString.bernoulliAverage_const_mul,
        bernoulliAverage_pBiasedCharSet_mul hp0 hp1 H₁ H₂, ite_eq_right hne.symm, mul_zero]
    · intro h; exact (h hH₁).elim
  rw [hparseval]
  -- Group by V = edgeFinsetVerts H, then by m = V.card ∈ [2, D_V]
  have hcard_ge2 : ∀ H ∈ connectedEdgeSets n D_V, 2 ≤ (edgeFinsetVerts H).card := by
    intro H hH
    obtain ⟨⟨e, heH⟩, _, _⟩ := (Finset.mem_filter.mp hH).2
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hs
      have hsub : ({a, b} : Finset (Fin n)) ⊆ edgeFinsetVerts H := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hwa | hwb
        · rw [hwa]; exact mem_edgeFinsetVerts.mpr ⟨_, heH, Sym2.mem_mk_left a b⟩
        · rw [hwb]; exact mem_edgeFinsetVerts.mpr ⟨_, heH, Sym2.mem_mk_right a b⟩
      calc 2 = ({a, b} : Finset (Fin n)).card := (Finset.card_pair hab).symm
        _ ≤ (edgeFinsetVerts H).card := Finset.card_le_card hsub
  have hfib_m : ∑ H ∈ connectedEdgeSets n D_V,
      ((edgeFinsetVerts H).card : ℝ) ^ 2 * (k / n) ^ (2 * (edgeFinsetVerts H).card) *
        (p / (1 - p)) ^ H.card =
      ∑ m ∈ Finset.Icc 2 D_V,
        ∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
          (m : ℝ) ^ 2 * (k / n) ^ (2 * m) *
            ∑ H ∈ (edgesInside V).powerset.filter (fun H ↦
              edgeFinsetVerts H = V ∧
                ∀ u ∈ V, ∀ w ∈ V, (simpleGraphOfEdges H).Reachable u w),
              (p / (1 - p)) ^ H.card := by
    have h1 := Finset.sum_fiberwise_of_maps_to
      (s := connectedEdgeSets n D_V) (t := Finset.Icc 2 D_V)
      (g := fun H ↦ (edgeFinsetVerts H).card)
      (fun H hH ↦ Finset.mem_Icc.mpr ⟨hcard_ge2 H hH, (Finset.mem_filter.mp hH).2.2.1⟩)
      (fun H ↦ ((edgeFinsetVerts H).card : ℝ) ^ 2 * (k / n) ^ (2 * (edgeFinsetVerts H).card) *
        (p / (1 - p)) ^ H.card)
    rw [← h1]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmDV : m ≤ D_V := (Finset.mem_Icc.mp hm).2
    have h2 := Finset.sum_fiberwise_of_maps_to
      (s := (connectedEdgeSets n D_V).filter (fun H ↦ (edgeFinsetVerts H).card = m))
      (t := (Finset.univ : Finset (Fin n)).powersetCard m)
      (g := edgeFinsetVerts)
      (fun H hH ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hH).2⟩)
      (fun H ↦ ((edgeFinsetVerts H).card : ℝ) ^ 2 * (k / n) ^ (2 * (edgeFinsetVerts H).card) *
        (p / (1 - p)) ^ H.card)
    rw [← h2]
    refine Finset.sum_congr rfl fun V hV ↦ ?_
    have hVm : V.card = m := (Finset.mem_powersetCard.mp hV).2
    have hfilt_eq : ((connectedEdgeSets n D_V).filter (fun H ↦ (edgeFinsetVerts H).card = m)).filter
        (fun H ↦ edgeFinsetVerts H = V) =
        (edgesInside V).powerset.filter (fun H ↦
          edgeFinsetVerts H = V ∧ ∀ u ∈ V, ∀ w ∈ V, (simpleGraphOfEdges H).Reachable u w) := by
      ext H
      simp only [connectedEdgeSets, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_powerset]
      constructor
      · rintro ⟨⟨⟨_, _, hconn⟩, _⟩, hVeq⟩
        refine ⟨?_, hVeq, by simpa [hVeq] using hconn⟩
        intro e he
        rw [mem_edgesInside]
        exact fun u hu ↦ hVeq ▸ mem_edgeFinsetVerts.mpr ⟨e, he, hu⟩
      · rintro ⟨_, hVeq, hconn⟩
        have hHne : H.Nonempty := by
          obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < V.card by omega)
          rw [← hVeq] at hv
          obtain ⟨e, he, _⟩ := mem_edgeFinsetVerts.mp hv
          exact ⟨e, he⟩
        refine ⟨⟨⟨hHne, by rw [hVeq, hVm]; exact hmDV, by simpa [hVeq] using hconn⟩,
          by rw [hVeq, hVm]⟩, hVeq⟩
    rw [hfilt_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun H hH ↦ ?_
    rw [(Finset.mem_filter.mp hH).2.1, hVm]
  rw [hfib_m]
  -- Bound each size-m term using sum_connected_on_vertexSet_le
  set r : ℝ := 4 * (Real.exp 1 * M_obj) * k ^ 2 * p / (n : ℝ)
  have hr_nn : 0 ≤ r := by positivity
  have hr_le : r ≤ 1 / 2 := by
    simp only [r]
    rw [div_le_iff₀ hn_pos]
    linarith
  have hm_term : ∀ m ∈ Finset.Icc 2 D_V,
      (∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        (m : ℝ) ^ 2 * (k / n) ^ (2 * m) *
          ∑ H ∈ (edgesInside V).powerset.filter (fun H ↦
            edgeFinsetVerts H = V ∧
              ∀ u ∈ V, ∀ w ∈ V, (simpleGraphOfEdges H).Reachable u w),
            (p / (1 - p)) ^ H.card) ≤
      8 * (Real.exp 1 * M_obj) ^ 2 * k ^ 2 * (k ^ 2 * p / (n : ℝ) ^ 2) * r ^ (m - 2) := by
    intro m hm
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmDV : m ≤ D_V := (Finset.mem_Icc.mp hm).2
    have hVbound : ∀ V ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        (m : ℝ) ^ 2 * (k / n) ^ (2 * m) *
          (∑ H ∈ (edgesInside V).powerset.filter (fun H ↦
            edgeFinsetVerts H = V ∧
              ∀ u ∈ V, ∀ w ∈ V, (simpleGraphOfEdges H).Reachable u w),
            (p / (1 - p)) ^ H.card) ≤
        (m : ℝ) ^ 2 * (k / n) ^ (2 * m) *
          ((m : ℝ) ^ (m - 1) * (p / (1 - p)) ^ (m - 1) * (1 + p / (1 - p)) ^ (m.choose 2)) := by
      intro V hV
      have hVm : V.card = m := (Finset.mem_powersetCard.mp hV).2
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa [hVm] using
        sum_connected_on_vertexSet_le V (by omega) (show 0 ≤ p / (1 - p) by positivity)
    calc _ ≤ ∑ _V ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
            (m : ℝ) ^ 2 * (k / n) ^ (2 * m) *
              ((m : ℝ) ^ (m - 1) * (p / (1 - p)) ^ (m - 1) * (1 + p / (1 - p)) ^ (m.choose 2)) :=
          Finset.sum_le_sum hVbound
      _ = (n.choose m : ℝ) * ((m : ℝ) ^ 2 * (k / n) ^ (2 * m) *
            ((m : ℝ) ^ (m - 1) * (p / (1 - p)) ^ (m - 1) * (1 + p / (1 - p)) ^ (m.choose 2))) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ 8 * (Real.exp 1 * M_obj) ^ 2 * k ^ 2 * (k ^ 2 * p / (n : ℝ) ^ 2) * r ^ (m - 2) := by
          have hch : (n.choose m : ℝ) ≤ (n : ℝ) ^ m / (m.factorial : ℝ) := by
            have h1 : n.choose m * m.factorial ≤ n ^ m := by
              rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
              exact Nat.descFactorial_le_pow n m
            rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))]
            exact_mod_cast h1
          have hmm_fact : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp m := by
            have h1 := Finset.single_le_sum (f := fun j ↦ (m : ℝ) ^ j / (j.factorial : ℝ))
              (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
            exact h1.trans (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m) (m + 1))
          have hm_le_pow2 : (m : ℝ) ≤ (2 : ℝ) ^ m := by
            exact_mod_cast Nat.lt_two_pow_self.le
          have h1px : 1 + p / (1 - p) = (1 - p)⁻¹ := by field_simp [h1p.ne']; ring
          have h1px_pow : (1 + p / (1 - p)) ^ (m.choose 2) ≤ M_obj ^ m := by
            rw [h1px]; exact hM m hmDV
          have hpx : p / (1 - p) ≤ 2 * p := by
            rw [div_le_iff₀ h1p]; nlinarith
          have hm_pow : (m : ℝ) ^ 2 * (m : ℝ) ^ (m - 1) = (m : ℝ) * (m : ℝ) ^ m := by
            rw [← pow_add, ← pow_succ']; congr 1; omega
          have hkn2 : (n : ℝ) ^ m * (k / n) ^ (2 * m) = (k ^ 2 / n) ^ m := by
            rw [div_pow, div_pow, pow_mul, pow_mul]
            field_simp [hn_pos.ne']; ring
          have hmain : (n.choose m : ℝ) * ((m : ℝ) ^ 2 * (k / n) ^ (2 * m) *
                ((m : ℝ) ^ (m - 1) * (p / (1 - p)) ^ (m - 1) * (1 + p / (1 - p)) ^ (m.choose 2))) ≤
              (2 * (Real.exp 1 * M_obj)) ^ m * (k ^ 2 / n) ^ m * (2 * p) ^ (m - 1) := by
            calc _ ≤ ((n : ℝ) ^ m / (m.factorial : ℝ)) * ((m : ℝ) ^ 2 * (k / n) ^ (2 * m) *
                  ((m : ℝ) ^ (m - 1) * (2 * p) ^ (m - 1) * M_obj ^ m)) := by
                    refine mul_le_mul hch ?_ (by positivity) (by positivity)
                    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                    refine mul_le_mul (mul_le_mul_of_nonneg_left
                      (pow_le_pow_left₀ (by positivity) hpx _) (by positivity)) h1px_pow
                      (by positivity) (by positivity)
              _ = ((m : ℝ) * ((m : ℝ) ^ m / (m.factorial : ℝ)) * M_obj ^ m) *
                    ((n : ℝ) ^ m * (k / n) ^ (2 * m)) * (2 * p) ^ (m - 1) := by
                    calc ((n : ℝ) ^ m / (m.factorial : ℝ)) * ((m : ℝ) ^ 2 * (k / n) ^ (2 * m) *
                          ((m : ℝ) ^ (m - 1) * (2 * p) ^ (m - 1) * M_obj ^ m))
                        = (((m : ℝ) ^ 2 * (m : ℝ) ^ (m - 1)) / (m.factorial : ℝ) * M_obj ^ m) *
                            ((n : ℝ) ^ m * (k / n) ^ (2 * m)) * (2 * p) ^ (m - 1) := by ring
                      _ = ((m : ℝ) * ((m : ℝ) ^ m / (m.factorial : ℝ)) * M_obj ^ m) *
                            ((n : ℝ) ^ m * (k / n) ^ (2 * m)) * (2 * p) ^ (m - 1) := by
                            rw [hm_pow]; ring
              _ ≤ ((2 : ℝ) ^ m * Real.exp m * M_obj ^ m) *
                    (k ^ 2 / n) ^ m * (2 * p) ^ (m - 1) := by
                    rw [hkn2]
                    refine mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
                    exact mul_le_mul_of_nonneg_right
                      (mul_le_mul hm_le_pow2 hmm_fact (by positivity) (by positivity))
                      (by positivity)
              _ = (2 * (Real.exp 1 * M_obj)) ^ m * (k ^ 2 / n) ^ m * (2 * p) ^ (m - 1) := by
                    congr 2
                    have hexpm : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
                      rw [← Real.exp_nat_mul, mul_one]
                    rw [hexpm, mul_pow, mul_pow]; ring
          refine hmain.trans_eq ?_
          have hsplit1 : m = (m - 2) + 2 := (Nat.sub_add_cancel hm2).symm
          have hsplit2 : m - 1 = (m - 2) + 1 := by omega
          have hpow1 : (2 * (Real.exp 1 * M_obj)) ^ m =
              (2 * (Real.exp 1 * M_obj)) ^ (m - 2) * (2 * (Real.exp 1 * M_obj)) ^ 2 := by
            conv_lhs => rw [hsplit1]
            exact pow_add _ _ _
          have hpow2 : (k ^ 2 / (n : ℝ)) ^ m =
              (k ^ 2 / (n : ℝ)) ^ (m - 2) * (k ^ 2 / (n : ℝ)) ^ 2 := by
            conv_lhs => rw [hsplit1]
            exact pow_add _ _ _
          have hpow3 : (2 * p) ^ (m - 1) = (2 * p) ^ (m - 2) * (2 * p) := by
            conv_lhs => rw [hsplit2]
            rw [pow_add, pow_one]
          have hbase_eq : (2 * (Real.exp 1 * M_obj)) ^ (m - 2) * (k ^ 2 / (n : ℝ)) ^ (m - 2) *
              (2 * p) ^ (m - 2) =
              ((4 * (Real.exp 1 * M_obj) * k ^ 2 * p) / (n : ℝ)) ^ (m - 2) := by
            rw [← mul_pow, ← mul_pow]; congr 1; ring
          rw [hpow1, hpow2, hpow3]
          calc (2 * (Real.exp 1 * M_obj)) ^ (m - 2) * (2 * (Real.exp 1 * M_obj)) ^ 2 *
                ((k ^ 2 / (n : ℝ)) ^ (m - 2) * (k ^ 2 / (n : ℝ)) ^ 2) *
                ((2 * p) ^ (m - 2) * (2 * p))
              = ((2 * (Real.exp 1 * M_obj)) ^ (m - 2) * (k ^ 2 / (n : ℝ)) ^ (m - 2) *
                  (2 * p) ^ (m - 2)) *
                (8 * (Real.exp 1 * M_obj) ^ 2 * k ^ 2 * (k ^ 2 * p / (n : ℝ) ^ 2)) := by ring
            _ = _ := by rw [hbase_eq, mul_comm]
  -- Sum the geometric series `∑_{m=2}^{D_V} r^(m-2) ≤ 2`
  calc _ ≤ ∑ m ∈ Finset.Icc 2 D_V,
          8 * (Real.exp 1 * M_obj) ^ 2 * k ^ 2 * (k ^ 2 * p / (n : ℝ) ^ 2) * r ^ (m - 2) :=
        Finset.sum_le_sum hm_term
    _ = 8 * (Real.exp 1 * M_obj) ^ 2 * k ^ 2 * (k ^ 2 * p / (n : ℝ) ^ 2) *
          ∑ m ∈ Finset.Icc 2 D_V, r ^ (m - 2) := (Finset.mul_sum _ _ _).symm
    _ ≤ 8 * (Real.exp 1 * M_obj) ^ 2 * k ^ 2 * (k ^ 2 * p / (n : ℝ) ^ 2) * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hinj : ∑ m ∈ Finset.Icc 2 D_V, r ^ (m - 2) =
            ∑ j ∈ (Finset.Icc 2 D_V).image (fun m ↦ m - 2), r ^ j := by
          symm
          refine Finset.sum_image fun a ha b hb hEq ↦ ?_
          have ha2 : 2 ≤ a := (Finset.mem_Icc.mp ha).1
          have hb2 : 2 ≤ b := (Finset.mem_Icc.mp hb).1
          omega
        rw [hinj]
        calc ∑ j ∈ (Finset.Icc 2 D_V).image (fun m ↦ m - 2), r ^ j
            ≤ ∑ j ∈ Finset.range (D_V + 1), r ^ j := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
              intro j hj
              obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
              rw [Finset.mem_range]; have hmDV : m ≤ D_V := (Finset.mem_Icc.mp hm).2; omega
          _ ≤ ∑ j ∈ Finset.range (D_V + 1), (1 / 2 : ℝ) ^ j :=
              Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ hr_nn hr_le j
          _ ≤ 2 := by
              rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
              have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (D_V + 1) := by positivity
              have hEq : ((1 / 2 : ℝ) ^ (D_V + 1) - 1) / (1 / 2 - 1) =
                  2 - 2 * (1 / 2 : ℝ) ^ (D_V + 1) := by ring
              linarith
    _ = 16 * (Real.exp 1 * M_obj) ^ 2 * k ^ 2 * (k ^ 2 * p / (n : ℝ) ^ 2) := by ring

/-- **Variance bound (`pseudocalibration.tex:218-235`, sharpened)**:
for `1 ≤ n`, `1 ≤ d`, `1 ≤ D_V`, `0 < p ≤ 1/2`, `p * D_V ≤ 1`, `0 ≤ k`, and
`8 * exp 2 * k^2 * p ≤ n`, `Var(∑_v Λ[{v}, ∅]) ≤ 16 * exp 4 * k^2 * (k^2 * p / n^2)`. -/
theorem variance_candidateMomentMatrix_objective_le {n d D_V : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hDV : 1 ≤ D_V) {k p : ℝ} (hk : 0 ≤ k) (hp0 : 0 < p) (hp12 : p ≤ 1 / 2)
    (hpDV : p * (D_V : ℝ) ≤ 1) (hk_small : 8 * Real.exp 2 * k ^ 2 * p ≤ n) :
    Cslib.BitString.bernoulliAverage p (fun ω : NonDiagEdge n → Bool ↦
      (candidateMomentMatrixObjective n d D_V hd k p ω - k) ^ 2) ≤
      16 * Real.exp 4 * k ^ 2 * (k ^ 2 * p / (n : ℝ) ^ 2) := by
  have h1p : 0 < 1 - p := by linarith
  have hexp2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have hexp4 : (Real.exp 1 * Real.exp 1) ^ 2 = Real.exp 4 := by
    rw [hexp2, sq, ← Real.exp_add]; norm_num
  have hM : ∀ m ≤ D_V, ((1 - p)⁻¹) ^ (m.choose 2) ≤ (Real.exp 1) ^ m := fun m hmDV ↦ by
    have hbase : (1 - p)⁻¹ ≤ Real.exp (2 * p) :=
      (inv_le_iff_one_le_mul₀ h1p |>.mpr (by nlinarith)).trans (Real.add_one_le_exp (2 * p))
    have hch2 : (m.choose 2 : ℝ) ≤ (m : ℝ) * (D_V : ℝ) / 2 := by
      rw [Nat.choose_two_right]
      have h1R : ((m * (m - 1) / 2 : ℕ) : ℝ) * 2 ≤ (m : ℝ) * ((m - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (m * (m - 1)) 2
      have h2 : ((m - 1 : ℕ) : ℝ) ≤ (D_V : ℝ) := by
        exact_mod_cast (Nat.sub_le m 1).trans hmDV
      nlinarith
    calc ((1 - p)⁻¹) ^ (m.choose 2)
        ≤ (Real.exp (2 * p)) ^ (m.choose 2) := pow_le_pow_left₀ (by positivity) hbase _
      _ = Real.exp (2 * p * (m.choose 2 : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (m : ℝ) := Real.exp_le_exp.mpr (by
          calc 2 * p * (m.choose 2 : ℝ) ≤ 2 * p * ((m : ℝ) * (D_V : ℝ) / 2) :=
                mul_le_mul_of_nonneg_left hch2 (by positivity)
            _ = (p * (D_V : ℝ)) * (m : ℝ) := by ring
            _ ≤ 1 * (m : ℝ) := mul_le_mul_of_nonneg_right hpDV (Nat.cast_nonneg m)
            _ = (m : ℝ) := one_mul _)
      _ = (Real.exp 1) ^ m := by rw [← Real.exp_nat_mul, mul_one]
  have hk2 : 8 * Real.exp 1 * Real.exp 1 * k ^ 2 * p ≤ n := by
    rwa [mul_assoc (8 : ℝ), hexp2]
  have hres := variance_candidateMomentMatrix_objective_le_of_base hn hd hDV hk hp0 hp12
    (Real.exp_pos 1) hM hk2
  rwa [hexp4] at hres

/-- Generalized Chebyshev lower bound on `candidateMomentMatrixObjective` for any per-vertex
edge-density factor `M_obj > 0`. -/
theorem prob_candidateMomentMatrix_objective_ge_of_base {n d D_V : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hDV : 1 ≤ D_V) {k p ε M_obj : ℝ} (hk : 0 < k) (hε : 0 < ε) (hp0 : 0 < p) (hp12 : p ≤ 1 / 2)
    (hM_pos : 0 < M_obj) (hM : ∀ m ≤ D_V, ((1 - p)⁻¹) ^ (m.choose 2) ≤ M_obj ^ m)
    (hk_small : 8 * Real.exp 1 * M_obj * k ^ 2 * p ≤ n) :
    Cslib.BitString.bernoulliAverage p (fun ω : NonDiagEdge n → Bool ↦
      if candidateMomentMatrixObjective n d D_V hd k p ω < (1 - ε) * k then (1 : ℝ) else 0) ≤
      16 * (Real.exp 1 * M_obj) ^ 2 * (k ^ 2 * p / (n : ℝ) ^ 2) / ε ^ 2 := by
  have hp1 : p ≤ 1 := by linarith
  have hpt : ∀ ω : NonDiagEdge n → Bool,
      (if candidateMomentMatrixObjective n d D_V hd k p ω < (1 - ε) * k then (1 : ℝ) else 0) ≤
        (candidateMomentMatrixObjective n d D_V hd k p ω - k) ^ 2 / (ε * k) ^ 2 := fun ω ↦ by
    by_cases hlt : candidateMomentMatrixObjective n d D_V hd k p ω < (1 - ε) * k
    · rw [ite_eq_left hlt, le_div_iff₀ (sq_pos_of_pos (mul_pos hε hk)), one_mul]
      have hsq := pow_le_pow_left₀ (mul_pos hε hk).le (by linarith :
        ε * k ≤ k - candidateMomentMatrixObjective n d D_V hd k p ω) 2
      linarith [show (k - candidateMomentMatrixObjective n d D_V hd k p ω) ^ 2 =
        (candidateMomentMatrixObjective n d D_V hd k p ω - k) ^ 2 by ring]
    · rw [ite_eq_right hlt]; positivity
  calc _ ≤ Cslib.BitString.bernoulliAverage p (fun ω ↦
          (candidateMomentMatrixObjective n d D_V hd k p ω - k) ^ 2 / (ε * k) ^ 2) :=
        Cslib.BitString.bernoulliAverage_mono hp0.le hp1 hpt
    _ = Cslib.BitString.bernoulliAverage p (fun ω ↦
          (candidateMomentMatrixObjective n d D_V hd k p ω - k) ^ 2) / (ε * k) ^ 2 := by
        simp_rw [div_eq_inv_mul]; rw [Cslib.BitString.bernoulliAverage_const_mul]
    _ ≤ (16 * (Real.exp 1 * M_obj) ^ 2 * k ^ 2 * (k ^ 2 * p / (n : ℝ) ^ 2)) / (ε * k) ^ 2 :=
        div_le_div_of_nonneg_right (variance_candidateMomentMatrix_objective_le_of_base hn hd hDV
          hk.le hp0 hp12 hM_pos hM hk_small) (sq_nonneg _)
    _ = 16 * (Real.exp 1 * M_obj) ^ 2 * (k ^ 2 * p / (n : ℝ) ^ 2) / ε ^ 2 := by
        field_simp [hk.ne', hε.ne']

/-- **Lemma (`pseudocalibration.tex:207-240`)**:
high-probability lower bound on the candidate moment matrix objective value:
`P_p(∑_v Λ[{v}, ∅] < (1 - ε) * k) ≤ 16 * exp 4 * (k^2 * p / n^2) / ε^2`. -/
theorem prob_candidateMomentMatrix_objective_ge {n d D_V : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hDV : 1 ≤ D_V) {k p ε : ℝ} (hk : 0 < k) (hε : 0 < ε) (hp0 : 0 < p) (hp12 : p ≤ 1 / 2)
    (hpDV : p * (D_V : ℝ) ≤ 1) (hk_small : 8 * Real.exp 2 * k ^ 2 * p ≤ n) :
    Cslib.BitString.bernoulliAverage p (fun ω : NonDiagEdge n → Bool ↦
      if candidateMomentMatrixObjective n d D_V hd k p ω < (1 - ε) * k then (1 : ℝ) else 0) ≤
      16 * Real.exp 4 * (k ^ 2 * p / (n : ℝ) ^ 2) / ε ^ 2 := by
  have hp1 : p ≤ 1 := by linarith
  have hpt : ∀ ω : NonDiagEdge n → Bool,
      (if candidateMomentMatrixObjective n d D_V hd k p ω < (1 - ε) * k then (1 : ℝ) else 0) ≤
        (candidateMomentMatrixObjective n d D_V hd k p ω - k) ^ 2 / (ε * k) ^ 2 := fun ω ↦ by
    by_cases hlt : candidateMomentMatrixObjective n d D_V hd k p ω < (1 - ε) * k
    · rw [ite_eq_left hlt, le_div_iff₀ (sq_pos_of_pos (mul_pos hε hk)), one_mul]
      have hsq := pow_le_pow_left₀ (mul_pos hε hk).le (by linarith :
        ε * k ≤ k - candidateMomentMatrixObjective n d D_V hd k p ω) 2
      linarith [show (k - candidateMomentMatrixObjective n d D_V hd k p ω) ^ 2 =
        (candidateMomentMatrixObjective n d D_V hd k p ω - k) ^ 2 by ring]
    · rw [ite_eq_right hlt]; positivity
  calc _ ≤ Cslib.BitString.bernoulliAverage p (fun ω ↦
          (candidateMomentMatrixObjective n d D_V hd k p ω - k) ^ 2 / (ε * k) ^ 2) :=
        Cslib.BitString.bernoulliAverage_mono hp0.le hp1 hpt
    _ = Cslib.BitString.bernoulliAverage p (fun ω ↦
          (candidateMomentMatrixObjective n d D_V hd k p ω - k) ^ 2) / (ε * k) ^ 2 := by
        simp_rw [div_eq_inv_mul]; rw [Cslib.BitString.bernoulliAverage_const_mul]
    _ ≤ (16 * Real.exp 4 * k ^ 2 * (k ^ 2 * p / (n : ℝ) ^ 2)) / (ε * k) ^ 2 :=
        div_le_div_of_nonneg_right
          (variance_candidateMomentMatrix_objective_le hn hd hDV hk.le hp0 hp12 hpDV hk_small)
          (sq_nonneg _)
    _ = 16 * Real.exp 4 * (k ^ 2 * p / (n : ℝ) ^ 2) / ε ^ 2 := by
        field_simp [hk.ne', hε.ne']

/-! ### Shape coefficient `λ_α`, multiplicative factoring (`lem:coefficient-factor`),
  and renormalization -/

/-- **Definition (`pseudocalibration.tex:244-247`)**:
renormalized shape coefficient
`λ_α = (k/n)^{|V(α)| - (|U_α| + |V_α|)/2} · (√(p / (1 - p)))^{|E(α)|}`. -/
noncomputable def shapeCoeff (n : ℕ) (k p : ℝ) (α : Shape) : ℝ :=
  (k / n) ^ ((α.v : ℝ) - ((α.U.card + α.V.card : ℕ) : ℝ) / 2) *
    (Real.sqrt (p / (1 - p))) ^ α.E.card

/-- **Proposition (`lem:coefficient-factor`, `pseudocalibration.tex:250-254`)**:
for composable shapes `α, β` glued along `φ : α.V ≃ β.U`, `λ_α · λ_β = λ_{α ∘ β}`. -/
theorem shapeCoeff_comp {n : ℕ} {k p : ℝ} (hkn : 0 < k / n)
    (α β : Shape) (φ : α.V ≃ β.U) :
    shapeCoeff n k p α * shapeCoeff n k p β = shapeCoeff n k p (Shape.comp α β φ) := by
  unfold shapeCoeff
  have hv : (Shape.comp α β φ).v = α.v + β.v - β.U.card := Shape.comp_v α β φ
  have hE : (Shape.comp α β φ).E.card = α.E.card + β.E.card := Shape.comp_E_card α β φ
  have hUV : (Shape.comp α β φ).U.card = α.U.card ∧ (Shape.comp α β φ).V.card = β.V.card :=
    Shape.comp_U_V_card α β φ
  have hVU : α.V.card = β.U.card := by
    have := Fintype.card_congr φ
    simpa only [Fintype.card_coe] using this
  have hle : β.U.card ≤ α.v + β.v :=
    (Finset.card_le_univ β.U).trans (by rw [Fintype.card_fin]; omega)
  have hexp : ((α.v : ℝ) - ((α.U.card + α.V.card : ℕ) : ℝ) / 2) +
      ((β.v : ℝ) - ((β.U.card + β.V.card : ℕ) : ℝ) / 2) =
      (((Shape.comp α β φ).v : ℝ) -
        (((Shape.comp α β φ).U.card + (Shape.comp α β φ).V.card : ℕ) : ℝ) / 2) := by
    rw [hUV.1, hUV.2, hv, Nat.cast_sub hle]; push_cast; rw [hVU]; ring
  rw [show (k / n) ^ ((α.v : ℝ) - ((α.U.card + α.V.card : ℕ) : ℝ) / 2) *
        (Real.sqrt (p / (1 - p))) ^ α.E.card *
      ((k / n) ^ ((β.v : ℝ) - ((β.U.card + β.V.card : ℕ) : ℝ) / 2) *
        (Real.sqrt (p / (1 - p))) ^ β.E.card) =
      ((k / n) ^ ((α.v : ℝ) - ((α.U.card + α.V.card : ℕ) : ℝ) / 2) *
        (k / n) ^ ((β.v : ℝ) - ((β.U.card + β.V.card : ℕ) : ℝ) / 2)) *
      ((Real.sqrt (p / (1 - p))) ^ α.E.card * (Real.sqrt (p / (1 - p))) ^ β.E.card) by ring,
    ← Real.rpow_add hkn, hexp, ← pow_add, hE]

/-- Diagonal renormalization matrix `D[I, I] = (k / n)^(|I| / 2)`
(`pseudocalibration.tex:242-248`). -/
noncomputable def renormDiagMatrix (n d : ℕ) (k : ℝ) :
    Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  Matrix.diagonal fun I ↦ (k / n) ^ ((I.1.card : ℝ) / 2)

/-- Renormalized candidate moment matrix `Λ_renorm` with shape weights `λ_α`
(`pseudocalibration.tex:248`). -/
@[expose]
noncomputable def renormalizedMomentMatrix (n d D_V : ℕ) (k p : ℝ)
    (ω : NonDiagEdge n → Bool) : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  Matrix.of fun I J ↦
    ∑ pair ∈ validVertexEdgePairs n D_V (I.1 ∪ J.1),
      (k / n) ^ ((pair.1.card : ℝ) - ((I.1.card + J.1.card : ℕ) : ℝ) / 2) *
        (Real.sqrt (p / (1 - p))) ^ pair.2.card * pBiasedCharSet p pair.2 ω

/-- Entry formula for `renormalizedMomentMatrix`. -/
theorem renormalizedMomentMatrix_apply (n d D_V : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool)
    (I J : SubsetsLe n d) :
    renormalizedMomentMatrix n d D_V k p ω I J =
      ∑ pair ∈ validVertexEdgePairs n D_V (I.1 ∪ J.1),
        (k / n) ^ ((pair.1.card : ℝ) - ((I.1.card + J.1.card : ℕ) : ℝ) / 2) *
          (Real.sqrt (p / (1 - p))) ^ pair.2.card * pBiasedCharSet p pair.2 ω := rfl

/-- `candidateMomentMatrix = D * renormalizedMomentMatrix * Dᵀ`, so PSDness of
`renormalizedMomentMatrix` immediately implies PSDness of `candidateMomentMatrix`
(`pseudocalibration.tex:248`). -/
theorem candidateMomentMatrix_eq_diag_mul {n d D_V : ℕ} {k p : ℝ} (hkn : 0 < k / n)
    (ω : NonDiagEdge n → Bool) :
    candidateMomentMatrix n d D_V k p ω =
      renormDiagMatrix n d k * renormalizedMomentMatrix n d D_V k p ω *
        (renormDiagMatrix n d k)ᵀ := by
  ext I J
  simp only [candidateMomentMatrix, renormalizedMomentMatrix, renormDiagMatrix,
    Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun pair _ ↦ ?_
  have hexp : (I.1.card : ℝ) / 2 +
      ((pair.1.card : ℝ) - ((I.1.card + J.1.card : ℕ) : ℝ) / 2) + (J.1.card : ℝ) / 2 =
      (pair.1.card : ℝ) := by push_cast; ring
  have hpow : (k / n) ^ pair.1.card = (k / n) ^ ((I.1.card : ℝ) / 2) *
      (k / n) ^ ((pair.1.card : ℝ) - ((I.1.card + J.1.card : ℕ) : ℝ) / 2) *
      (k / n) ^ ((J.1.card : ℝ) / 2) := by
    rw [← Real.rpow_add hkn, ← Real.rpow_add hkn, hexp, Real.rpow_natCast]
  rw [hpow]; ring

/-- Positive semidefiniteness of `renormalizedMomentMatrix` implies positive semidefiniteness of
`candidateMomentMatrix`. -/
theorem candidateMomentMatrix_posSemidef_of_renormalized {n d D_V : ℕ} {k p : ℝ} (hkn : 0 < k / n)
    (ω : NonDiagEdge n → Bool)
    (hPSD : (renormalizedMomentMatrix n d D_V k p ω).PosSemidef) :
    (candidateMomentMatrix n d D_V k p ω).PosSemidef := by
  rw [candidateMomentMatrix_eq_diag_mul hkn ω]
  simpa [loewnerLe_iff] using loewnerLe_conj (renormDiagMatrix n d k)
    (A := (0 : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ))
    (B := renormalizedMomentMatrix n d D_V k p ω) (by simpa [loewnerLe_iff] using hPSD)

end Papers.arxiv_2111_09250

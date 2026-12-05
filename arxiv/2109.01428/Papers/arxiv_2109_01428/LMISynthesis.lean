module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sana Ben Abdallah, Dhafer Saidane, Mihaly
   Petreczky, "Application of robust control for CSR formalization and stakeholders interest",
   arXiv:2109.01428 (arXiv:2109.01428v1), https://arxiv.org/abs/2109.01428. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.Control.InvariantSet
public import Papers.arxiv_2109_01428.Defs
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.QuadraticBounds
/-!
# Appendix A LMI Synthesis and Universal Piecewise-Quadratic Approximation for `arXiv:2109.01428`

Formalization of the universal piecewise-quadratic approximation remark and Appendix A of
Abdallah, Saidane, and Petreczky (`arXiv:2109.01428`, version `arXiv:2109.01428v1`), together
with repaired formulations of the paper's linear matrix inequalities and end-to-end closed-loop
stability, constraint satisfaction, sustainability, and robustness guarantees.

## Main declarations

- `Papers.arxiv_2109_01428.universal_approx_piecewiseQuad_on_box`: uniform piecewise-constant
  (piecewise-quadratic with `Q = 0`, `H = 0`) approximation on `boxDomain Bx ×ˢ boxDomain Bu`.
- `Papers.arxiv_2109_01428.lmi1Matrix`, `lmi1Matrix_def`, `schurStable_and_invariant_of_lmi1`,
  `posDef_of_sub_posDef_posSemidef`, `openEllipsoid_subset_of_sub_posSemidef`.
- `Papers.arxiv_2109_01428.lmi3_1Matrix`, `lmi3_1Matrix_def`, `stateBound_of_lmi3_1`.
- `Papers.arxiv_2109_01428.lmi3_2Matrix`, `lmi3_2Matrix_def`, `inputBound_of_lmi3_2`.
- `Papers.arxiv_2109_01428.feedbackStackMatrix`, `feedbackStackMatrix_def`, `lmi2Matrix`,
  `lmi2Matrix_def`, `sustainable_of_lmi2_posSemidef`, `sustainable_of_lmi2`.
- `Papers.arxiv_2109_01428.lmi1_asymmetry_counterexample`, `lmi3_1_inv_mu_counterexample`.
- `Papers.arxiv_2109_01428.lmi_synthesis_closedLoop_guarantees`,
  `Papers.arxiv_2109_01428.lmi_synthesis_joint_nonvacuity`.

## Source correspondence

- `ManuscriptArxiv.tex` (`arXiv:2109.01428v1`):
  - Remark 2 (Appendix A): `universal_approx_piecewiseQuad_on_box`.
  - `\eqref{lmi1}`: `lmi1Matrix`, `lmi1Matrix_def`, `schurStable_and_invariant_of_lmi1`,
    `posDef_of_sub_posDef_posSemidef`, `openEllipsoid_subset_of_sub_posSemidef`.
  - `\eqref{lmi3.1}`: `lmi3_1Matrix`, `lmi3_1Matrix_def`, `stateBound_of_lmi3_1`.
  - `\eqref{lmi3.2}`: `lmi3_2Matrix`, `lmi3_2Matrix_def`, `inputBound_of_lmi3_2`.
  - `\eqref{lmi2}`: `feedbackStackMatrix`, `feedbackStackMatrix_def`, `lmi2Matrix`,
    `lmi2Matrix_def`, `sustainable_of_lmi2_posSemidef`, `sustainable_of_lmi2`.
  - Remark 1 & Appendix A synthesis: `lmi_synthesis_closedLoop_guarantees`,
    `lmi_synthesis_joint_nonvacuity`.

## Formalization notes

- `\eqref{lmi1}` writes `Q * Aᵀ - Yᵀ * B` instead of `(A * Q - B * Y)ᵀ` and declares
  `Y ∈ ℝ^{n×m}` instead of `Y ∈ ℝ^{m×n}` (`lmi1_asymmetry_counterexample`).
- `\eqref{lmi3.1}` and `\eqref{lmi3.2}` write `1 / μ^2` instead of `μ^2` (and `\eqref{lmi3.2}`
  transposes the off-diagonal block `e_j Y`), rejecting valid bounds with `μ > 1` and accepting
  invalid bounds with `μ < 1` (`lmi3_1_inv_mu_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2109_01428

open Filter Set
open scoped Matrix InnerProductSpace Topology

/-! ### Remark 2: Universal piecewise-quadratic approximation on a product box -/

section UniversalApproximation

private noncomputable def gridBoxPiece {n m : ℕ} (combLower combUpper : Fin (n + m) → ℝ)
    (Ngrid : ℕ) (val : ℝ) (idx : Fin (n + m) → Fin Ngrid) :
    PiecewiseQuadPiece n m (2 * (n + m)) where
  Q := 0
  H := 0
  g := val
  C := Matrix.of fun l s ↦
    let p := finProdFinEquiv.symm l
    if p.1 = 0 then (if finSumFinEquiv s = p.2 then 1 else 0)
    else (if finSumFinEquiv s = p.2 then -1 else 0)
  c := fun l ↦
    let p := finProdFinEquiv.symm l
    let w := combUpper p.2 - combLower p.2
    if p.1 = 0 then -(combLower p.2 + ((idx p.2 : ℝ) + 1) * w / Ngrid)
    else combLower p.2 + (idx p.2 : ℝ) * w / Ngrid

private lemma gridBoxPiece_eval {n m : ℕ} (combLower combUpper : Fin (n + m) → ℝ)
    (Ngrid : ℕ) (val : ℝ) (idx : Fin (n + m) → Fin Ngrid) (z : Fin n ⊕ Fin m → ℝ) :
    (gridBoxPiece combLower combUpper Ngrid val idx).eval z = val := by
  rw [PiecewiseQuadPiece.eval_def]
  simp [gridBoxPiece]

private lemma gridBoxPiece_c {n m : ℕ} (combLower combUpper : Fin (n + m) → ℝ)
    (Ngrid : ℕ) (val : ℝ) (idx : Fin (n + m) → Fin Ngrid) (l : Fin (2 * (n + m))) :
    (gridBoxPiece combLower combUpper Ngrid val idx).c l =
      if (finProdFinEquiv.symm l).1 = 0 then
        -(combLower (finProdFinEquiv.symm l).2 +
          ((idx (finProdFinEquiv.symm l).2 : ℝ) + 1) *
            (combUpper (finProdFinEquiv.symm l).2 - combLower (finProdFinEquiv.symm l).2) / Ngrid)
      else
        combLower (finProdFinEquiv.symm l).2 +
          (idx (finProdFinEquiv.symm l).2 : ℝ) *
            (combUpper (finProdFinEquiv.symm l).2 - combLower (finProdFinEquiv.symm l).2) / Ngrid :=
  rfl

private lemma gridBoxPiece_C_mulVec {n m : ℕ} (combLower combUpper : Fin (n + m) → ℝ)
    (Ngrid : ℕ) (val : ℝ) (idx : Fin (n + m) → Fin Ngrid) (z : Fin n ⊕ Fin m → ℝ)
    (l : Fin (2 * (n + m))) :
    ((gridBoxPiece combLower combUpper Ngrid val idx).C *ᵥ z) l =
      if (finProdFinEquiv.symm l).1 = 0 then z (finSumFinEquiv.symm (finProdFinEquiv.symm l).2)
      else -z (finSumFinEquiv.symm (finProdFinEquiv.symm l).2) := by
  rw [Matrix.mulVec, dotProduct]
  change (∑ s : Fin n ⊕ Fin m,
      (if (finProdFinEquiv.symm l).1 = 0 then
        (if finSumFinEquiv s = (finProdFinEquiv.symm l).2 then 1 else 0)
      else (if finSumFinEquiv s = (finProdFinEquiv.symm l).2 then -1 else 0)) * z s) = _
  rw [Finset.sum_eq_single (finSumFinEquiv.symm (finProdFinEquiv.symm l).2)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte]
    split_ifs <;> ring
  · intro s _ hs
    have hne : finSumFinEquiv s ≠ (finProdFinEquiv.symm l).2 :=
      fun h ↦ hs (finSumFinEquiv.eq_symm_apply.mpr h)
    simp only [hne, ↓reduceIte, ite_self, zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private lemma mem_gridBoxPiece_polyhedron_iff {n m : ℕ}
    (combLower combUpper : Fin (n + m) → ℝ) (Ngrid : ℕ) (val : ℝ)
    (idx : Fin (n + m) → Fin Ngrid) (z : Fin n ⊕ Fin m → ℝ) :
    z ∈ (gridBoxPiece combLower combUpper Ngrid val idx).polyhedron ↔
      ∀ j : Fin (n + m),
        combLower j + (idx j : ℝ) * (combUpper j - combLower j) / Ngrid ≤
            z (finSumFinEquiv.symm j) ∧
          z (finSumFinEquiv.symm j) ≤
            combLower j + ((idx j : ℝ) + 1) * (combUpper j - combLower j) / Ngrid := by
  rw [PiecewiseQuadPiece.mem_polyhedron_iff]
  constructor
  · intro hz j
    have h0 := hz (finProdFinEquiv (0, j))
    have h1 := hz (finProdFinEquiv (1, j))
    rw [Pi.add_apply, gridBoxPiece_C_mulVec, gridBoxPiece_c, Equiv.symm_apply_apply] at h0 h1
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero] at h0 h1
    exact ⟨by linarith, by linarith⟩
  · intro hz l
    rw [Pi.add_apply, gridBoxPiece_C_mulVec, gridBoxPiece_c]
    rcases Fin.exists_fin_two.mp ⟨(finProdFinEquiv.symm l).1, rfl⟩ with hl0 | hl1
    · simp only [hl0, ↓reduceIte]
      linarith [(hz (finProdFinEquiv.symm l).2).2]
    · simp only [hl1, Fin.isValue, one_ne_zero, ↓reduceIte]
      linarith [(hz (finProdFinEquiv.symm l).2).1]

/-- **Universal piecewise-quadratic approximation on a product box**: any continuous function `f`
on `boxDomain Bx ×ˢ boxDomain Bu` can be uniformly approximated within `ε > 0` by a finite
piecewise-constant (hence piecewise-quadratic with `Q = 0` and `H = 0`) function on a polyhedral
partition covering `{stackVec x u | x ∈ boxDomain Bx ∧ u ∈ boxDomain Bu}`. -/
theorem universal_approx_piecewiseQuad_on_box {n m : ℕ}
    (Bx : BoxBounds n) (Bu : BoxBounds m)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ContinuousOn f (boxDomain Bx ×ˢ boxDomain Bu))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (pieces : Fin M → PiecewiseQuadPiece n m (2 * (n + m)))
      (fApprox : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ),
      0 < M ∧
      (∀ k, (pieces k).Q = 0 ∧ (pieces k).H = 0) ∧
      ({z | ∃ x ∈ boxDomain Bx, ∃ u ∈ boxDomain Bu, z = stackVec x u} ⊆
        ⋃ k, (pieces k).polyhedron) ∧
      (∀ x ∈ boxDomain Bx, ∀ u ∈ boxDomain Bu,
        (∃ k, stackVec x u ∈ (pieces k).polyhedron ∧
          fApprox x u = (pieces k).eval (stackVec x u)) ∧
        (∀ k, stackVec x u ∈ (pieces k).polyhedron →
          |(pieces k).eval (stackVec x u) - f (x, u)| < ε) ∧
        |fApprox x u - f (x, u)| < ε) := by
  classical
  have hcomp : IsCompact (boxDomain Bx ×ˢ boxDomain Bu) :=
    (isCompact_boxDomain Bx).prod (isCompact_boxDomain Bu)
  have hunif : UniformContinuousOn f (boxDomain Bx ×ˢ boxDomain Bu) :=
    hcomp.uniformContinuousOn_of_continuous hf
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.uniformContinuousOn_iff.mp hunif ε hε
  let combLower : Fin (n + m) → ℝ := fun j ↦
    Sum.elim Bx.lower Bu.lower (finSumFinEquiv.symm j)
  let combUpper : Fin (n + m) → ℝ := fun j ↦
    Sum.elim Bx.upper Bu.upper (finSumFinEquiv.symm j)
  have hcomb_le : ∀ j, combLower j ≤ combUpper j := fun j ↦ by
    dsimp only [combLower, combUpper]
    rcases hsym : finSumFinEquiv.symm j with i | i
    · exact Bx.lower_le_upper i
    · exact Bu.lower_le_upper i
  let sumSq : ℝ := ∑ j : Fin (n + m), (combUpper j - combLower j) ^ 2
  have hsumSq_nonneg : 0 ≤ sumSq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  obtain ⟨Ngrid, hNgrid⟩ := exists_nat_gt ((Real.sqrt sumSq + 1) / (2 * δ))
  have hNpos_real : (0 : ℝ) < Ngrid := by
    have hnonneg : 0 ≤ (Real.sqrt sumSq + 1) / (2 * δ) := by positivity
    exact lt_of_le_of_lt hnonneg hNgrid
  have hNpos : 0 < Ngrid := by exact_mod_cast hNpos_real
  have hgrid_rad : Real.sqrt sumSq / (2 * (Ngrid : ℝ)) < δ := by
    have h1 : Real.sqrt sumSq + 1 < 2 * δ * (Ngrid : ℝ) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * δ)).mp hNgrid
      linarith
    have h2 : Real.sqrt sumSq < 2 * δ * (Ngrid : ℝ) := by linarith
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (Ngrid : ℝ))).mpr (by linarith)
  let eIdx : (Fin (n + m) → Fin Ngrid) ≃ Fin (Fintype.card (Fin (n + m) → Fin Ngrid)) :=
    Fintype.equivFin _
  let M := Fintype.card (Fin (n + m) → Fin Ngrid)
  have hMpos : 0 < M := by
    have : Nonempty (Fin Ngrid) := ⟨⟨0, hNpos⟩⟩
    exact Fintype.card_pos
  let centerPt : (Fin (n + m) → Fin Ngrid) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) := fun idx ↦
    (WithLp.toLp 2 (fun i : Fin n ↦
        let j := finSumFinEquiv (Sum.inl i)
        combLower j + ((idx j : ℝ) + 1 / 2) * (combUpper j - combLower j) / Ngrid),
     WithLp.toLp 2 (fun i : Fin m ↦
        let j := finSumFinEquiv (Sum.inr i)
        combLower j + ((idx j : ℝ) + 1 / 2) * (combUpper j - combLower j) / Ngrid))
  have hcenter_mem : ∀ idx, centerPt idx ∈ boxDomain Bx ×ˢ boxDomain Bu := by
    intro idx
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · let j : Fin (n + m) := finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin m)
      have hj_lo : combLower j = Bx.lower i := by simp [combLower, j]
      have hj_hi : combUpper j = Bx.upper i := by simp [combUpper, j]
      have hw : 0 ≤ combUpper j - combLower j := sub_nonneg.mpr (hcomb_le j)
      have hidx1 : (idx j : ℝ) + 1 / 2 ≤ Ngrid := by
        have hlt : ((idx j : ℕ) : ℝ) + 1 ≤ Ngrid := by exact_mod_cast (idx j).isLt
        linarith
      have hlo : 0 ≤ ((idx j : ℝ) + 1 / 2) * (combUpper j - combLower j) / Ngrid := by positivity
      have hhi : ((idx j : ℝ) + 1 / 2) * (combUpper j - combLower j) / Ngrid ≤
          combUpper j - combLower j := by
        rw [div_le_iff₀ hNpos_real]
        exact (mul_le_mul_of_nonneg_right hidx1 hw).trans_eq (mul_comm _ _)
      simp only [centerPt, mem_Icc]
      exact ⟨by linarith, by linarith⟩
    · let j : Fin (n + m) := finSumFinEquiv (Sum.inr i : Fin n ⊕ Fin m)
      have hj_lo : combLower j = Bu.lower i := by simp [combLower, j]
      have hj_hi : combUpper j = Bu.upper i := by simp [combUpper, j]
      have hw : 0 ≤ combUpper j - combLower j := sub_nonneg.mpr (hcomb_le j)
      have hidx1 : (idx j : ℝ) + 1 / 2 ≤ Ngrid := by
        have hlt : ((idx j : ℕ) : ℝ) + 1 ≤ Ngrid := by exact_mod_cast (idx j).isLt
        linarith
      have hlo : 0 ≤ ((idx j : ℝ) + 1 / 2) * (combUpper j - combLower j) / Ngrid := by positivity
      have hhi : ((idx j : ℝ) + 1 / 2) * (combUpper j - combLower j) / Ngrid ≤
          combUpper j - combLower j := by
        rw [div_le_iff₀ hNpos_real]
        exact (mul_le_mul_of_nonneg_right hidx1 hw).trans_eq (mul_comm _ _)
      simp only [centerPt, mem_Icc]
      exact ⟨by linarith, by linarith⟩
  let pieces : Fin M → PiecewiseQuadPiece n m (2 * (n + m)) := fun k ↦
    let idx := eIdx.symm k
    gridBoxPiece combLower combUpper Ngrid (f (centerPt idx)) idx
  let fApprox : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ := fun x u ↦
    if h : ∃ k : Fin M, stackVec x u ∈ (pieces k).polyhedron then
      (pieces (Classical.choose h)).eval (stackVec x u)
    else 0
  have hcover_point : ∀ x ∈ boxDomain Bx, ∀ u ∈ boxDomain Bu,
      ∃ k : Fin M, stackVec x u ∈ (pieces k).polyhedron := by
    intro x hx u hu
    have hz_mem : ∀ j : Fin (n + m),
        combLower j ≤ stackVec x u (finSumFinEquiv.symm j) ∧
          stackVec x u (finSumFinEquiv.symm j) ≤ combUpper j := by
      intro j
      rcases hsym : finSumFinEquiv.symm j with i | i
      · simpa [combLower, combUpper, hsym] using hx i
      · simpa [combLower, combUpper, hsym] using hu i
    have hidx_coord : ∀ j : Fin (n + m), ∃ a : Fin Ngrid,
        combLower j + (a : ℝ) * (combUpper j - combLower j) / Ngrid ≤
            stackVec x u (finSumFinEquiv.symm j) ∧
          stackVec x u (finSumFinEquiv.symm j) ≤
            combLower j + ((a : ℝ) + 1) * (combUpper j - combLower j) / Ngrid := by
      intro j
      set zj := stackVec x u (finSumFinEquiv.symm j)
      have hlo := (hz_mem j).1
      have hhi := (hz_mem j).2
      rcases eq_or_lt_of_le (sub_nonneg.mpr (hcomb_le j)) with hw0 | hwpos
      · refine ⟨⟨0, hNpos⟩, ?_, ?_⟩
        · simp [← hw0]; linarith
        · simp [← hw0]; linarith
      · by_cases htop : zj = combUpper j
        · refine ⟨⟨Ngrid - 1, Nat.sub_lt hNpos zero_lt_one⟩, ?_, ?_⟩
          · have hcast : ((Ngrid - 1 : ℕ) : ℝ) = (Ngrid : ℝ) - 1 := by
              rw [Nat.cast_sub hNpos, Nat.cast_one]
            simp only [hcast]
            have hle : ((Ngrid : ℝ) - 1) * (combUpper j - combLower j) / Ngrid ≤
                combUpper j - combLower j := by
              rw [div_le_iff₀ hNpos_real]
              nlinarith
            linarith
          · have hcast : ((Ngrid - 1 : ℕ) : ℝ) + 1 = (Ngrid : ℝ) := by
              rw [Nat.cast_sub hNpos, Nat.cast_one]; ring
            simp only [hcast]
            rw [mul_div_cancel_left₀ _ hNpos_real.ne']
            linarith
        · have hzlt : zj < combUpper j := lt_of_le_of_ne hhi htop
          let t : ℝ := (zj - combLower j) / (combUpper j - combLower j) * Ngrid
          have ht0 : 0 ≤ t := by positivity
          have htN : t < Ngrid := by
            dsimp only [t]
            exact (mul_lt_iff_lt_one_left hNpos_real).mpr ((div_lt_one hwpos).mpr (by linarith))
          let aNat : ℕ := Nat.floor t
          have haLt : aNat < Ngrid := by
            have hle : (aNat : ℝ) ≤ t := Nat.floor_le ht0
            exact_mod_cast lt_of_le_of_lt hle htN
          refine ⟨⟨aNat, haLt⟩, ?_, ?_⟩
          · have hle : (aNat : ℝ) ≤ t := Nat.floor_le ht0
            have hmul : (aNat : ℝ) * (combUpper j - combLower j) ≤
                (zj - combLower j) * Ngrid := by
              have := mul_le_mul_of_nonneg_right hle hwpos.le
              dsimp only [t] at this
              rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hwpos.ne'] at this
            have hdiv : (aNat : ℝ) * (combUpper j - combLower j) / Ngrid ≤ zj - combLower j :=
              (div_le_iff₀ hNpos_real).mpr hmul
            linarith
          · have hlt : t < (aNat : ℝ) + 1 := Nat.lt_floor_add_one t
            have hmul : (zj - combLower j) * Ngrid ≤
                ((aNat : ℝ) + 1) * (combUpper j - combLower j) := by
              have := mul_le_mul_of_nonneg_right hlt.le hwpos.le
              dsimp only [t] at this
              rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hwpos.ne'] at this
            have hdiv : zj - combLower j ≤ ((aNat : ℝ) + 1) * (combUpper j - combLower j) / Ngrid :=
              (le_div_iff₀ hNpos_real).mpr hmul
            linarith
    choose idx hidx using hidx_coord
    refine ⟨eIdx idx, ?_⟩
    have hpoly : stackVec x u ∈
        (gridBoxPiece combLower combUpper Ngrid (f (centerPt idx)) idx).polyhedron :=
      (mem_gridBoxPiece_polyhedron_iff combLower combUpper Ngrid _ idx (stackVec x u)).mpr hidx
    simpa [pieces] using hpoly
  have hpiece_close : ∀ x ∈ boxDomain Bx, ∀ u ∈ boxDomain Bu, ∀ k : Fin M,
      stackVec x u ∈ (pieces k).polyhedron →
      |(pieces k).eval (stackVec x u) - f (x, u)| < ε := by
    intro x hx u hu k hk
    let idx := eIdx.symm k
    have hmem : ∀ j : Fin (n + m),
        combLower j + (idx j : ℝ) * (combUpper j - combLower j) / Ngrid ≤
            stackVec x u (finSumFinEquiv.symm j) ∧
          stackVec x u (finSumFinEquiv.symm j) ≤
            combLower j + ((idx j : ℝ) + 1) * (combUpper j - combLower j) / Ngrid :=
      (mem_gridBoxPiece_polyhedron_iff combLower combUpper Ngrid _ idx (stackVec x u)).mp hk
    have hcoord_sq : ∀ j : Fin (n + m),
        (stackVec x u (finSumFinEquiv.symm j) -
          (combLower j + ((idx j : ℝ) + 1 / 2) * (combUpper j - combLower j) / Ngrid)) ^ 2 ≤
        ((combUpper j - combLower j) / (2 * (Ngrid : ℝ))) ^ 2 := by
      intro j
      have hlo := (hmem j).1
      have hhi := (hmem j).2
      have hbound : |stackVec x u (finSumFinEquiv.symm j) -
          (combLower j + ((idx j : ℝ) + 1 / 2) * (combUpper j - combLower j) / Ngrid)| ≤
          (combUpper j - combLower j) / (2 * (Ngrid : ℝ)) := by
        rw [abs_le]
        have h1 : (combLower j + ((idx j : ℝ) + 1 / 2) * (combUpper j - combLower j) / Ngrid) -
            (combLower j + (idx j : ℝ) * (combUpper j - combLower j) / Ngrid) =
            (combUpper j - combLower j) / (2 * (Ngrid : ℝ)) := by
          field_simp [hNpos_real.ne']; ring
        have h2 : (combLower j + ((idx j : ℝ) + 1) * (combUpper j - combLower j) / Ngrid) -
            (combLower j + ((idx j : ℝ) + 1 / 2) * (combUpper j - combLower j) / Ngrid) =
            (combUpper j - combLower j) / (2 * (Ngrid : ℝ)) := by
          field_simp [hNpos_real.ne']; ring
        exact ⟨by linarith, by linarith⟩
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hbound 2
    have hdist_sub : ∀ {d : ℕ} (ι : Fin d → Fin (n + m)) (a b : EuclideanSpace ℝ (Fin d)),
        Function.Injective ι →
        (∀ i, ‖a i - b i‖ ^ 2 ≤ ((combUpper (ι i) - combLower (ι i)) / (2 * (Ngrid : ℝ))) ^ 2) →
        dist a b < δ := by
      intro d ι a b hinj hterm
      rw [PiLp.dist_eq_of_L2]
      have hsub : ∑ i : Fin d, ((combUpper (ι i) - combLower (ι i)) / (2 * (Ngrid : ℝ))) ^ 2 ≤
          sumSq / (2 * (Ngrid : ℝ)) ^ 2 := by
        calc ∑ i : Fin d, ((combUpper (ι i) - combLower (ι i)) / (2 * (Ngrid : ℝ))) ^ 2
            = ∑ j ∈ Finset.image ι Finset.univ,
                ((combUpper j - combLower j) / (2 * (Ngrid : ℝ))) ^ 2 := by
                rw [Finset.sum_image (fun x _ y _ hxy ↦ hinj hxy)]
          _ ≤ ∑ j : Fin (n + m), ((combUpper j - combLower j) / (2 * (Ngrid : ℝ))) ^ 2 :=
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
          _ = sumSq / (2 * (Ngrid : ℝ)) ^ 2 := by
                simp only [div_pow, ← Finset.sum_div, sumSq]
      have hsum_le : ∑ i : Fin d, ‖a i - b i‖ ^ 2 ≤ sumSq / (2 * (Ngrid : ℝ)) ^ 2 :=
        (Finset.sum_le_sum fun i _ ↦ hterm i).trans hsub
      calc Real.sqrt (∑ i : Fin d, ‖a i - b i‖ ^ 2)
          ≤ Real.sqrt (sumSq / (2 * (Ngrid : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsum_le
        _ = Real.sqrt sumSq / (2 * (Ngrid : ℝ)) := by
            rw [Real.sqrt_div hsumSq_nonneg, Real.sqrt_sq (by positivity)]
        _ < δ := hgrid_rad
    have hdist_x : dist x (centerPt idx).1 < δ := by
      let inlFin : Fin n → Fin (n + m) := fun i ↦ finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin m)
      exact hdist_sub inlFin x (centerPt idx).1
        ((@finSumFinEquiv n m).injective.comp Sum.inl_injective)
        fun i ↦ by simpa [Real.norm_eq_abs, sq_abs, centerPt, inlFin] using hcoord_sq (inlFin i)
    have hdist_u : dist u (centerPt idx).2 < δ := by
      let inrFin : Fin m → Fin (n + m) := fun i ↦ finSumFinEquiv (Sum.inr i : Fin n ⊕ Fin m)
      exact hdist_sub inrFin u (centerPt idx).2
        ((@finSumFinEquiv n m).injective.comp Sum.inr_injective)
        fun i ↦ by simpa [Real.norm_eq_abs, sq_abs, centerPt, inrFin] using hcoord_sq (inrFin i)
    have hdist_prod : dist (centerPt idx) (x, u) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [dist_comm] using hdist_x, by simpa [dist_comm] using hdist_u⟩
    have hval := hδ_bound (centerPt idx) (hcenter_mem idx) (x, u) ⟨hx, hu⟩ hdist_prod
    rw [Real.dist_eq] at hval
    simpa [pieces, idx, gridBoxPiece_eval] using hval
  refine ⟨M, pieces, fApprox, hMpos, ?_, ?_, ?_⟩
  · intro k
    exact ⟨rfl, rfl⟩
  · rintro z ⟨x, hx, u, hu, rfl⟩
    obtain ⟨k, hk⟩ := hcover_point x hx u hu
    exact mem_iUnion.mpr ⟨k, hk⟩
  · intro x hx u hu
    have hex := hcover_point x hx u hu
    have hfA : fApprox x u = (pieces (Classical.choose hex)).eval (stackVec x u) := by
      dsimp only [fApprox]
      split_ifs
      rfl
    refine ⟨⟨Classical.choose hex, Classical.choose_spec hex, hfA⟩,
      hpiece_close x hx u hu, ?_⟩
    rw [hfA]
    exact hpiece_close x hx u hu (Classical.choose hex) (Classical.choose_spec hex)

end UniversalApproximation

/-! ### Repaired stabilization LMI (`\eqref{lmi1}`) -/

section StabilizationLMI

/-- Repaired stabilization block LMI matrix
`fromBlocks (-Q) (A * Q - B * Y)ᵀ (A * Q - B * Y) (-Q)` with `Q : Matrix (Fin n) (Fin n) ℝ` and
`Y : Matrix (Fin m) (Fin n) ℝ`. -/
def lmi1Matrix {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (-Q) (A * Q - B * Y)ᵀ (A * Q - B * Y) (-Q)

/-- Definitional expansion of `lmi1Matrix`. -/
theorem lmi1Matrix_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin m) (Fin n) ℝ) :
    lmi1Matrix A B Q Y = Matrix.fromBlocks (-Q) (A * Q - B * Y)ᵀ (A * Q - B * Y) (-Q) := rfl

private lemma inv_transpose_of_posDef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    (Q⁻¹)ᵀ = Q⁻¹ := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.inv.isHermitian.eq

private lemma transpose_of_posDef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    Qᵀ = Q := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian.eq

/-- **Schur stability and ellipsoidal invariance from the stabilization LMI**: if `Q` is
positive definite and `(-lmi1Matrix A B Q Y).PosDef`, then setting `K = Y * Q⁻¹`,
`(steinLinearMap (A - B * K) Q⁻¹).PosDef`, `A - B * K` is Schur stable, the `Q⁻¹`-energy
contracts uniformly by some `ρ ∈ [0, 1)`, and `openEllipsoid x₀ Q` is strictly contracting and
positively invariant under `x ↦ WithLp.toLp 2 ((A - B * K) *ᵥ (x - x₀).ofLp) + x₀`. -/
theorem schurStable_and_invariant_of_lmi1 {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {Y : Matrix (Fin m) (Fin n) ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hQ : Q.PosDef) (hlmi : (-lmi1Matrix A B Q Y).PosDef) :
    let K := Y * Q⁻¹
    (Matrix.steinLinearMap (A - B * K) Q⁻¹).PosDef ∧
    (A - B * K).IsSchurStable ∧
    (∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ v : EuclideanSpace ℝ (Fin n),
        ⟪(A - B * K).toEuclideanLin v,
          Q⁻¹.toEuclideanLin ((A - B * K).toEuclideanLin v)⟫_ℝ ≤
          ρ * ⟪v, Q⁻¹.toEuclideanLin v⟫_ℝ) ∧
    (∀ x ∈ openEllipsoid x₀ Q,
      WithLp.toLp 2 ((A - B * K) *ᵥ (x - x₀).ofLp) + x₀ ∈ openEllipsoid x₀ Q) ∧
    (∀ x ∈ openEllipsoid x₀ Q, x ≠ x₀ →
      ⟪WithLp.toLp 2 ((A - B * K) *ᵥ (x - x₀).ofLp),
        Q⁻¹.toEuclideanLin (WithLp.toLp 2 ((A - B * K) *ᵥ (x - x₀).ofLp))⟫_ℝ <
        ⟪x - x₀, Q⁻¹.toEuclideanLin (x - x₀)⟫_ℝ) := by
  intro K
  have : Invertible Q := hQ.isUnit.invertible
  have hQinv : Q⁻¹.PosDef := hQ.inv
  have hQT : Qᵀ = Q := transpose_of_posDef hQ
  have hQinvT : (Q⁻¹)ᵀ = Q⁻¹ := inv_transpose_of_posDef hQ
  let Acl : Matrix (Fin n) (Fin n) ℝ := A - B * K
  have hM : A * Q - B * Y = Acl * Q := by
    dsimp only [Acl]
    rw [Matrix.sub_mul, Matrix.mul_assoc]
    simp [K]
  let D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks Q⁻¹ 0 0 Q⁻¹
  have hD_inj : Function.Injective D.mulVec := by
    intro v₁ v₂ hv
    have hmul : Matrix.fromBlocks Q 0 0 Q * D = 1 := by
      rw [Matrix.fromBlocks_multiply]
      simp [Matrix.mul_inv_of_invertible, ← Matrix.fromBlocks_one]
    have hcongr := congrArg (Matrix.fromBlocks Q 0 0 Q).mulVec hv
    simpa only [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec] using hcongr
  have hCong : (Dᴴ * (-lmi1Matrix A B Q Y) * D).PosDef :=
    hlmi.conjTranspose_mul_mul_same hD_inj
  have hDH : Dᴴ = D := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [D]
    rw [Matrix.fromBlocks_transpose, hQinvT, Matrix.transpose_zero]
  have hneg_lmi : -lmi1Matrix A B Q Y =
      Matrix.fromBlocks Q (-(Acl * Q)ᵀ) (-(Acl * Q)) Q := by
    rw [lmi1Matrix_def, hM, Matrix.fromBlocks_neg, neg_neg]
  have hEq : Dᴴ * (-lmi1Matrix A B Q Y) * D =
      -Matrix.fromBlocks (-Q⁻¹) (Aclᵀ * Q⁻¹) (Aclᵀ * Q⁻¹)ᵀ (-Q⁻¹) := by
    rw [hDH, hneg_lmi]
    dsimp only [D]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_zero, neg_neg,
      Matrix.transpose_mul, hQT, Matrix.mul_neg, Matrix.neg_mul, Matrix.transpose_transpose, hQinvT]
    have h11 : Q⁻¹ * Q * Q⁻¹ = Q⁻¹ := by
      rw [Matrix.inv_mul_of_invertible, Matrix.one_mul]
    have h12 : -(Q⁻¹ * (Q * Aclᵀ) * Q⁻¹) = -(Aclᵀ * Q⁻¹) := by
      rw [← Matrix.mul_assoc Q⁻¹ Q Aclᵀ, Matrix.inv_mul_of_invertible, Matrix.one_mul]
    have h21 : -(Q⁻¹ * (Acl * Q) * Q⁻¹) = -(Q⁻¹ * Acl) := by
      rw [Matrix.mul_assoc Q⁻¹, Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
    rw [h11, h12, h21]
  rw [hEq] at hCong
  have hSchur := (Matrix.neg_fromBlocks_posDef_iff_of_posDef₂₂ (-Q⁻¹) (Aclᵀ * Q⁻¹) hQinv).mp hCong
  have hStein_eq : -(-Q⁻¹ + Aclᵀ * Q⁻¹ * (Q⁻¹)⁻¹ * (Aclᵀ * Q⁻¹)ᵀ) =
      Matrix.steinLinearMap Acl Q⁻¹ := by
    have hinv_inv : (Q⁻¹)⁻¹ = Q := Matrix.inv_eq_left_inv (Matrix.mul_inv_of_invertible Q)
    rw [hinv_inv, Matrix.transpose_mul, Matrix.transpose_transpose, hQinvT]
    have hprod : Aclᵀ * Q⁻¹ * Q * (Q⁻¹ * Acl) = Aclᵀ * Q⁻¹ * Acl := by
      calc Aclᵀ * Q⁻¹ * Q * (Q⁻¹ * Acl)
          = Aclᵀ * (Q⁻¹ * Q) * Q⁻¹ * Acl := by simp only [Matrix.mul_assoc]
        _ = Aclᵀ * Q⁻¹ * Acl := by
            rw [Matrix.inv_mul_of_invertible, Matrix.mul_one]
    rw [hprod, Matrix.steinLinearMap_apply]
    abel
  have hStein : (Matrix.steinLinearMap Acl Q⁻¹).PosDef := hStein_eq ▸ hSchur
  have hSchurStable : Acl.IsSchurStable :=
    Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr ⟨Q⁻¹, _, hQinv, hStein, rfl⟩
  obtain ⟨α, β, _, hβ_pos, hQinv_bds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ Q⁻¹) continuous_const fun _ ↦ hQinv
  obtain ⟨μ, _, hμ_pos, _, hStein_bds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ Matrix.steinLinearMap Acl Q⁻¹)
      continuous_const fun _ ↦ hStein
  let ρ : ℝ := max 0 (1 - μ / β)
  have hρ_nonneg : 0 ≤ ρ := le_max_left 0 _
  have hρ_lt_one : ρ < 1 := max_lt zero_lt_one (by linarith [div_pos hμ_pos hβ_pos])
  have hAcl_ofLp : ∀ v : EuclideanSpace ℝ (Fin n),
      (Acl.toEuclideanLin v).ofLp = Acl *ᵥ v.ofLp := fun _ ↦ rfl
  have hcontr : ∀ v : EuclideanSpace ℝ (Fin n),
      ⟪Acl.toEuclideanLin v, Q⁻¹.toEuclideanLin (Acl.toEuclideanLin v)⟫_ℝ ≤
        ρ * ⟪v, Q⁻¹.toEuclideanLin v⟫_ℝ := by
    intro v
    rw [Matrix.inner_toEuclideanLin_eq_dotProduct, Matrix.inner_toEuclideanLin_eq_dotProduct,
      hAcl_ofLp]
    have hq_pos : 0 ≤ v.ofLp ⬝ᵥ Q⁻¹ *ᵥ v.ofLp :=
      hQinv.posSemidef.dotProduct_mulVec_nonneg v.ofLp
    have hβv : v.ofLp ⬝ᵥ Q⁻¹ *ᵥ v.ofLp ≤ β * ‖v‖ ^ 2 := by
      simpa [Matrix.toQuadraticForm'_apply] using (hQinv_bds () v).2
    have hμv : μ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (Matrix.steinLinearMap Acl Q⁻¹) *ᵥ v.ofLp := by
      simpa [Matrix.toQuadraticForm'_apply] using (hStein_bds () v).1
    have hdiff : v.ofLp ⬝ᵥ Q⁻¹ *ᵥ v.ofLp - (Acl *ᵥ v.ofLp) ⬝ᵥ Q⁻¹ *ᵥ (Acl *ᵥ v.ofLp) =
        v.ofLp ⬝ᵥ (Matrix.steinLinearMap Acl Q⁻¹) *ᵥ v.ofLp :=
      Matrix.dotProduct_steinLinearMap_mulVec Acl Q⁻¹ v.ofLp
    have hdiv : (μ / β) * (v.ofLp ⬝ᵥ Q⁻¹ *ᵥ v.ofLp) ≤ μ * ‖v‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hβv (div_nonneg hμ_pos.le hβ_pos.le)
      have hcancel : (μ / β) * (β * ‖v‖ ^ 2) = μ * ‖v‖ ^ 2 := by
        field_simp [hβ_pos.ne']
      exact hmul.trans_eq hcancel
    have h1 : (Acl *ᵥ v.ofLp) ⬝ᵥ Q⁻¹ *ᵥ (Acl *ᵥ v.ofLp) ≤
        (1 - μ / β) * (v.ofLp ⬝ᵥ Q⁻¹ *ᵥ v.ofLp) := by
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right 0 _) hq_pos)
  refine ⟨hStein, hSchurStable, ⟨ρ, hρ_nonneg, hρ_lt_one, hcontr⟩, ?_, ?_⟩
  · intro x hx
    rw [mem_openEllipsoid_iff] at hx ⊢
    have hsub : WithLp.toLp 2 (Acl *ᵥ (x - x₀).ofLp) + x₀ - x₀ = Acl.toEuclideanLin (x - x₀) := by
      rw [add_sub_cancel_right]
      rfl
    rw [hsub]
    calc ⟪Acl.toEuclideanLin (x - x₀), Q⁻¹.toEuclideanLin (Acl.toEuclideanLin (x - x₀))⟫_ℝ
        ≤ ρ * ⟪x - x₀, Q⁻¹.toEuclideanLin (x - x₀)⟫_ℝ := hcontr (x - x₀)
      _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left hx.le hρ_nonneg
      _ < 1 := by linarith
  · intro x _ hxne
    have hne : (x - x₀).ofLp ≠ 0 := by
      intro h0
      apply hxne
      ext i
      have hi := congrFun h0 i
      simpa using sub_eq_zero.mp hi
    have hpos : 0 < ⟪x - x₀, Q⁻¹.toEuclideanLin (x - x₀)⟫_ℝ := by
      rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
      exact hQinv.dotProduct_mulVec_pos hne
    have heq : WithLp.toLp 2 (Acl *ᵥ (x - x₀).ofLp) = Acl.toEuclideanLin (x - x₀) := rfl
    rw [heq]
    exact (hcontr (x - x₀)).trans_lt (mul_lt_of_lt_one_left hpos hρ_lt_one)

/-- Positive definiteness from a positive-semidefinite lower bound `W`: if `W.PosSemidef` and
`(Q - W).PosDef`, then `Q.PosDef`. -/
theorem posDef_of_sub_posDef_posSemidef {n : ℕ} {Q W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosSemidef) (hQW : (Q - W).PosDef) : Q.PosDef := by
  have heq : Q = (Q - W) + W := (sub_add_cancel Q W).symm
  rw [heq]
  exact hQW.add_posSemidef hW

/-- Ellipsoid monotonicity under positive-semidefinite domination: if `W.PosDef` and
`(Q - W).PosSemidef`, then `Q.PosDef` and `openEllipsoid x₀ W ⊆ openEllipsoid x₀ Q`. -/
theorem openEllipsoid_subset_of_sub_posSemidef {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    {Q W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosDef) (hQW : (Q - W).PosSemidef) :
    Q.PosDef ∧ openEllipsoid x₀ W ⊆ openEllipsoid x₀ Q := by
  have hQ : Q.PosDef := by
    rw [show Q = W + (Q - W) from (add_sub_cancel W Q).symm]
    exact hW.add_posSemidef hQW
  refine ⟨hQ, fun x hx ↦ ?_⟩
  rw [mem_openEllipsoid_iff_neg_ellipsoidLMI_posDef hW] at hx
  rw [mem_openEllipsoid_iff_neg_ellipsoidLMI_posDef hQ]
  let Δ : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ := Matrix.fromBlocks (Q - W) 0 0 0
  have hΔ_psd : Δ.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [Matrix.isHermitian_iff_isSymm]
      have hsym : (Q - W).IsSymm := Matrix.isHermitian_iff_isSymm.mp hQW.isHermitian
      exact Matrix.IsSymm.fromBlocks hsym (Matrix.transpose_zero) (by ext ⟨⟩ ⟨⟩; rfl)
    · rw [star_trivial]
      let vL : Fin n → ℝ := v ∘ Sum.inl
      have hmul : Δ *ᵥ v = Sum.elim ((Q - W) *ᵥ vL) 0 := by
        ext (i | ⟨⟩) <;> simp [Δ, vL, Matrix.fromBlocks_mulVec]
      have hv : v = Sum.elim vL (v ∘ Sum.inr) := by ext (i | u) <;> rfl
      rw [hmul, hv]
      simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
        mul_zero, Finset.sum_const_zero, add_zero]
      have hnn := hQW.dotProduct_mulVec_nonneg vL
      rw [star_trivial, dotProduct] at hnn
      exact hnn
  have hrew : -Matrix.ellipsoidLMI Q (x - x₀) = -Matrix.ellipsoidLMI W (x - x₀) + Δ := by
    ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [Δ, Matrix.ellipsoidLMI_def]
  rw [hrew]
  exact hx.add_posSemidef hΔ_psd

end StabilizationLMI

/-! ### Repaired state and input box-bound LMIs (`\eqref{lmi3.1}`, `\eqref{lmi3.2}`) -/

section BoxBoundLMIs

/-- Repaired state-coordinate box-bound LMI matrix enforcing `|x i - x₀ i| < μ`:
`fromBlocks (-Q) (replicateCol Unit (Q *ᵥ Pi.single i 1))`
`(replicateRow Unit (Q *ᵥ Pi.single i 1)) (-(μ ^ 2 • 1))`. -/
def lmi3_1Matrix {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (μ : ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.fromBlocks (-Q) (Matrix.replicateCol Unit (Q *ᵥ Pi.single i 1))
    (Matrix.replicateRow Unit (Q *ᵥ Pi.single i 1)) (-(μ ^ 2 • (1 : Matrix Unit Unit ℝ)))

/-- Definitional expansion of `lmi3_1Matrix`. -/
theorem lmi3_1Matrix_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (μ : ℝ) :
    lmi3_1Matrix Q i μ = Matrix.fromBlocks (-Q) (Matrix.replicateCol Unit (Q *ᵥ Pi.single i 1))
      (Matrix.replicateRow Unit (Q *ᵥ Pi.single i 1)) (-(μ ^ 2 • (1 : Matrix Unit Unit ℝ))) := rfl

/-- Repaired input-coordinate box-bound LMI matrix enforcing
`|(-(Y * Q⁻¹ *ᵥ (x - x₀))) j| < μ`:
`fromBlocks (-Q) (replicateCol Unit (Yᵀ *ᵥ Pi.single j 1))`
`(replicateRow Unit (Yᵀ *ᵥ Pi.single j 1)) (-(μ ^ 2 • 1))`. -/
def lmi3_2Matrix {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin m) (Fin n) ℝ) (j : Fin m) (μ : ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.fromBlocks (-Q) (Matrix.replicateCol Unit (Yᵀ *ᵥ Pi.single j 1))
    (Matrix.replicateRow Unit (Yᵀ *ᵥ Pi.single j 1)) (-(μ ^ 2 • (1 : Matrix Unit Unit ℝ)))

/-- Definitional expansion of `lmi3_2Matrix`. -/
theorem lmi3_2Matrix_def {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin m) (Fin n) ℝ) (j : Fin m) (μ : ℝ) :
    lmi3_2Matrix Q Y j μ = Matrix.fromBlocks (-Q) (Matrix.replicateCol Unit (Yᵀ *ᵥ Pi.single j 1))
      (Matrix.replicateRow Unit (Yᵀ *ᵥ Pi.single j 1)) (-(μ ^ 2 • (1 : Matrix Unit Unit ℝ))) := rfl

private lemma abs_dotProduct_lt_of_fromBlocks_posDef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {w : Fin n → ℝ} {μ : ℝ} (hQ : Q.PosDef) (hμ : 0 < μ)
    (hlmi : (-Matrix.fromBlocks (-Q) (Matrix.replicateCol Unit w)
      (Matrix.replicateRow Unit w) (-(μ ^ 2 • (1 : Matrix Unit Unit ℝ)))).PosDef)
    {v : Fin n → ℝ} (hv : v ⬝ᵥ Q⁻¹ *ᵥ v < 1) :
    |(Q⁻¹ *ᵥ w) ⬝ᵥ v| < μ := by
  have : Invertible Q := hQ.isUnit.invertible
  have hQinv : Q⁻¹.PosDef := hQ.inv
  have hQinvT : (Q⁻¹)ᵀ = Q⁻¹ := inv_transpose_of_posDef hQ
  let C : Matrix Unit Unit ℝ := μ ^ 2 • (1 : Matrix Unit Unit ℝ)
  have hC : C.PosDef := Matrix.PosDef.one.smul (sq_pos_of_pos hμ)
  have hCinv : C⁻¹ = (μ ^ 2)⁻¹ • (1 : Matrix Unit Unit ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp only [C]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ (sq_pos_of_pos hμ).ne', one_smul]
  rw [← Matrix.transpose_replicateCol] at hlmi
  have hSchur := (Matrix.neg_fromBlocks_posDef_iff_of_posDef₂₂ (-Q)
    (Matrix.replicateCol Unit w) hC).mp hlmi
  have hQinv_inj : Function.Injective Q⁻¹.mulVec := by
    intro a b hab
    have hmul := congrArg Q.mulVec hab
    simpa only [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec] using hmul
  have hCong := hSchur.conjTranspose_mul_mul_same hQinv_inj
  let u : Fin n → ℝ := Q⁻¹ *ᵥ w
  have hM_eq : (Q⁻¹)ᴴ * (-(-Q + Matrix.replicateCol Unit w * C⁻¹ * (Matrix.replicateCol Unit w)ᵀ)) *
      Q⁻¹ = Q⁻¹ - (μ ^ 2)⁻¹ • (Matrix.replicateCol Unit u * Matrix.replicateRow Unit u) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hQinvT, hCinv, Matrix.transpose_replicateCol]
    have h1 : Q⁻¹ * (-(-Q + Matrix.replicateCol Unit w * ((μ ^ 2)⁻¹ • (1 : Matrix Unit Unit ℝ)) *
        Matrix.replicateRow Unit w)) * Q⁻¹ =
        Q⁻¹ * Q * Q⁻¹ - (μ ^ 2)⁻¹ •
          ((Q⁻¹ * Matrix.replicateCol Unit w) * (Matrix.replicateRow Unit w * Q⁻¹)) := by
      simp only [neg_add, neg_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, sub_eq_add_neg, Matrix.mul_assoc]
    have hcol : Q⁻¹ * Matrix.replicateCol Unit w = Matrix.replicateCol Unit u := by
      ext a ⟨⟩
      simp [u, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    have hrow : Matrix.replicateRow Unit w * Q⁻¹ = Matrix.replicateRow Unit u := by
      ext ⟨⟩ b
      simp only [Matrix.mul_apply, Matrix.replicateRow_apply, u, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Matrix.transpose_apply Q⁻¹ k b, hQinvT, mul_comm]
    rw [h1, hcol, hrow, Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
  rw [hM_eq] at hCong
  by_cases hv0 : v = 0
  · subst hv0
    simpa using hμ
  · have hpos := hCong.dotProduct_mulVec_pos hv0
    have hrank : v ⬝ᵥ (Matrix.replicateCol Unit u * Matrix.replicateRow Unit u) *ᵥ v =
        (u ⬝ᵥ v) ^ 2 := by
      have h1 : Matrix.replicateRow Unit u *ᵥ v = fun _ : Unit ↦ u ⬝ᵥ v := by
        ext ⟨⟩
        simp [Matrix.mulVec]
      have h2 : Matrix.replicateCol Unit u *ᵥ (fun _ : Unit ↦ u ⬝ᵥ v) = (u ⬝ᵥ v) • u := by
        ext a
        simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [← Matrix.mulVec_mulVec, h1, h2, dotProduct_smul, smul_eq_mul, dotProduct_comm u v]
      ring
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      star_trivial, hrank] at hpos
    have hsq_lt : (u ⬝ᵥ v) ^ 2 < μ ^ 2 := by
      have hlt1 : (μ ^ 2)⁻¹ * (u ⬝ᵥ v) ^ 2 < 1 := by linarith
      have hmul := mul_lt_mul_of_pos_left hlt1 (sq_pos_of_pos hμ)
      rwa [← mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos hμ).ne', one_mul, mul_one] at hmul
    have habs : |u ⬝ᵥ v| < |μ| := sq_lt_sq.mp hsq_lt
    simpa [u, abs_of_pos hμ] using habs

/-- **State coordinate bound from the state box LMI**: if `Q.PosDef`, `0 < μ`, and
`(-lmi3_1Matrix Q i μ).PosDef`, then `|x i - x₀ i| < μ` for every `x ∈ openEllipsoid x₀ Q`. -/
theorem stateBound_of_lmi3_1 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {i : Fin n} {μ : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (hQ : Q.PosDef) (hμ : 0 < μ)
    (hlmi : (-lmi3_1Matrix Q i μ).PosDef)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ openEllipsoid x₀ Q) :
    |x i - x₀ i| < μ := by
  have : Invertible Q := hQ.isUnit.invertible
  rw [mem_openEllipsoid_iff_dotProduct] at hx
  have hbound := abs_dotProduct_lt_of_fromBlocks_posDef hQ hμ hlmi hx
  have hcoord : (Q⁻¹ *ᵥ (Q *ᵥ Pi.single i (1 : ℝ))) ⬝ᵥ (x - x₀).ofLp = x i - x₀ i := by
    rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec,
      dotProduct_comm, dotProduct_single, mul_one]
    rfl
  rwa [hcoord] at hbound

/-- **Input coordinate bound from the input box LMI**: if `Q.PosDef`, `0 < μ`, and
`(-lmi3_2Matrix Q Y j μ).PosDef`, then setting `K = Y * Q⁻¹`,
`|(-(K *ᵥ (x - x₀).ofLp)) j| < μ` for every `x ∈ openEllipsoid x₀ Q`. -/
theorem inputBound_of_lmi3_2 {n m : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {Y : Matrix (Fin m) (Fin n) ℝ} {j : Fin m} {μ : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (hQ : Q.PosDef) (hμ : 0 < μ)
    (hlmi : (-lmi3_2Matrix Q Y j μ).PosDef)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ openEllipsoid x₀ Q) :
    |(-((Y * Q⁻¹) *ᵥ (x - x₀).ofLp)) j| < μ := by
  have hQinvT : (Q⁻¹)ᵀ = Q⁻¹ := inv_transpose_of_posDef hQ
  rw [mem_openEllipsoid_iff_dotProduct] at hx
  have hbound := abs_dotProduct_lt_of_fromBlocks_posDef hQ hμ hlmi hx
  have hcoord : (Q⁻¹ *ᵥ (Yᵀ *ᵥ Pi.single j (1 : ℝ))) ⬝ᵥ (x - x₀).ofLp =
      ((Y * Q⁻¹) *ᵥ (x - x₀).ofLp) j := by
    rw [Matrix.mulVec_mulVec]
    nth_rw 1 [← hQinvT]
    rw [← Matrix.transpose_mul, dotProduct_comm, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, dotProduct_single, mul_one]
  rw [hcoord] at hbound
  simpa [abs_neg] using hbound

end BoxBoundLMIs

/-! ### Repaired sustainability LMI (`\eqref{lmi2}`) -/

section SustainabilityLMI

/-- Feedback stacking matrix `S = [I_n; -K] : Matrix (Fin n ⊕ Fin m) (Fin n) ℝ` mapping `x - x₀`
to `(x - x₀, -K(x - x₀))`. -/
def feedbackStackMatrix {n m : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n) ℝ :=
  Matrix.of fun row col ↦
    Sum.casesOn row (fun r ↦ (1 : Matrix (Fin n) (Fin n) ℝ) r col) (fun r ↦ (-K) r col)

/-- Definitional expansion of `feedbackStackMatrix`. -/
theorem feedbackStackMatrix_def {n m : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) :
    feedbackStackMatrix K = Matrix.of fun row col ↦
      Sum.casesOn row (fun r ↦ (1 : Matrix (Fin n) (Fin n) ℝ) r col) (fun r ↦ (-K) r col) := rfl

private lemma feedbackStackMatrix_mulVec {n m : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    feedbackStackMatrix K *ᵥ v = Sum.elim v (-(K *ᵥ v)) := by
  ext (i | j)
  · simp [feedbackStackMatrix, Matrix.mulVec, dotProduct, Matrix.one_apply]
  · simp [feedbackStackMatrix, Matrix.mulVec, dotProduct]

/-- Repaired sustainability block LMI matrix certifying
`fMin ≤ p.eval (stackVec (x - x₀) (u - u₀))` on `openEllipsoid x₀ Q ∩ p.polyhedron` under
`u - u₀ = -K (x - x₀)`. -/
noncomputable def lmi2Matrix {n m r : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (p : PiecewiseQuadPiece n m r)
    (fMin τ : ℝ) (τCell : Fin r → ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  let S := feedbackStackMatrix K
  Matrix.fromBlocks (Sᵀ * p.symQ * S) ((1 / 2 : ℝ) • Matrix.replicateCol Unit (Sᵀ *ᵥ p.H))
    ((1 / 2 : ℝ) • Matrix.replicateRow Unit (Sᵀ *ᵥ p.H))
    ((p.g - fMin) • (1 : Matrix Unit Unit ℝ)) +
  τ • Matrix.fromBlocks Q⁻¹ 0 0 (-1 : Matrix Unit Unit ℝ) +
  ∑ l : Fin r, τCell l • Matrix.fromBlocks 0
    ((1 / 2 : ℝ) • Matrix.replicateCol Unit (Sᵀ *ᵥ (p.C l)))
    ((1 / 2 : ℝ) • Matrix.replicateRow Unit (Sᵀ *ᵥ (p.C l)))
    ((p.c l) • (1 : Matrix Unit Unit ℝ))

/-- Definitional expansion of `lmi2Matrix`. -/
theorem lmi2Matrix_def {n m r : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (p : PiecewiseQuadPiece n m r)
    (fMin τ : ℝ) (τCell : Fin r → ℝ) :
    lmi2Matrix Q K p fMin τ τCell =
      let S := feedbackStackMatrix K
      Matrix.fromBlocks (Sᵀ * p.symQ * S) ((1 / 2 : ℝ) • Matrix.replicateCol Unit (Sᵀ *ᵥ p.H))
        ((1 / 2 : ℝ) • Matrix.replicateRow Unit (Sᵀ *ᵥ p.H))
        ((p.g - fMin) • (1 : Matrix Unit Unit ℝ)) +
      τ • Matrix.fromBlocks Q⁻¹ 0 0 (-1 : Matrix Unit Unit ℝ) +
      ∑ l : Fin r, τCell l • Matrix.fromBlocks 0
        ((1 / 2 : ℝ) • Matrix.replicateCol Unit (Sᵀ *ᵥ (p.C l)))
        ((1 / 2 : ℝ) • Matrix.replicateRow Unit (Sᵀ *ᵥ (p.C l)))
        ((p.c l) • (1 : Matrix Unit Unit ℝ)) := rfl

private lemma dotProduct_sumElim {α : Type*} [Fintype α] (a c : α → ℝ) (b d : Unit → ℝ) :
    Sum.elim a b ⬝ᵥ Sum.elim c d = a ⬝ᵥ c + b () * d () := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma fromBlocks_half_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → ℝ) (d : ℝ) (v : Fin n → ℝ) :
    Matrix.fromBlocks M ((1 / 2 : ℝ) • Matrix.replicateCol Unit u)
        ((1 / 2 : ℝ) • Matrix.replicateRow Unit u) (d • (1 : Matrix Unit Unit ℝ)) *ᵥ
        Sum.elim v (fun _ ↦ 1) =
      Sum.elim (M *ᵥ v + (1 / 2 : ℝ) • u) (fun _ ↦ (1 / 2 : ℝ) * (u ⬝ᵥ v) + d) := by
  ext (i | ⟨⟩)
  · simp [Matrix.mulVec, dotProduct]
  · simp [Matrix.mulVec, dotProduct, mul_assoc, ← Finset.mul_sum]

private lemma dotProduct_lmi2Matrix_mulVec {n m r : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (p : PiecewiseQuadPiece n m r)
    (fMin τ : ℝ) (τCell : Fin r → ℝ) (v : Fin n → ℝ) :
    let w : Fin n ⊕ Unit → ℝ := Sum.elim v (fun _ ↦ 1)
    let z : Fin n ⊕ Fin m → ℝ := feedbackStackMatrix K *ᵥ v
    w ⬝ᵥ lmi2Matrix Q K p fMin τ τCell *ᵥ w =
      (p.eval z - fMin) + τ * (v ⬝ᵥ Q⁻¹ *ᵥ v - 1) +
        ∑ l : Fin r, τCell l * (p.C *ᵥ z + p.c) l := by
  intro w z
  let S := feedbackStackMatrix K
  have hblock1 :
      w ⬝ᵥ (Matrix.fromBlocks (Sᵀ * p.symQ * S) ((1 / 2 : ℝ) • Matrix.replicateCol Unit (Sᵀ *ᵥ p.H))
        ((1 / 2 : ℝ) • Matrix.replicateRow Unit (Sᵀ *ᵥ p.H))
        ((p.g - fMin) • (1 : Matrix Unit Unit ℝ))) *ᵥ w =
      p.eval z - fMin := by
    dsimp only [w]
    rw [fromBlocks_half_mulVec, dotProduct_sumElim, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hquad : v ⬝ᵥ (Sᵀ * p.symQ * S) *ᵥ v = z ⬝ᵥ (p.Q *ᵥ z) := by
      rw [← p.dotProduct_symQ_mulVec z]
      dsimp only [z, S]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    have hlin : (Sᵀ *ᵥ p.H) ⬝ᵥ v = p.H ⬝ᵥ z := by
      dsimp only [z, S]
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    rw [hquad, dotProduct_comm v (Sᵀ *ᵥ p.H), hlin, p.eval_def]
    ring
  have hblock2 :
      w ⬝ᵥ (τ • Matrix.fromBlocks Q⁻¹ 0 0 (-1 : Matrix Unit Unit ℝ)) *ᵥ w =
        τ * (v ⬝ᵥ Q⁻¹ *ᵥ v - 1) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    have hmul : Matrix.fromBlocks Q⁻¹ 0 0 (-1 : Matrix Unit Unit ℝ) *ᵥ w =
        Sum.elim (Q⁻¹ *ᵥ v) (fun _ ↦ -1) := by
      ext (i | ⟨⟩)
      · simp [w, Matrix.fromBlocks_mulVec]
      · simp [w, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec]
    rw [hmul]
    dsimp only [w]
    rw [dotProduct_sumElim]
    ring
  have hblock3 : ∀ l : Fin r,
      w ⬝ᵥ (τCell l • Matrix.fromBlocks 0
        ((1 / 2 : ℝ) • Matrix.replicateCol Unit (Sᵀ *ᵥ (p.C l)))
        ((1 / 2 : ℝ) • Matrix.replicateRow Unit (Sᵀ *ᵥ (p.C l)))
        ((p.c l) • (1 : Matrix Unit Unit ℝ))) *ᵥ w =
      τCell l * (p.C *ᵥ z + p.c) l := by
    intro l
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    dsimp only [w]
    rw [fromBlocks_half_mulVec, dotProduct_sumElim, Matrix.zero_mulVec, zero_add,
      dotProduct_smul, smul_eq_mul]
    have hC : (Sᵀ *ᵥ (p.C l)) ⬝ᵥ v = (p.C *ᵥ z) l := by
      dsimp only [z, S]
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
      rfl
    rw [dotProduct_comm v (Sᵀ *ᵥ (p.C l)), hC, Pi.add_apply]
    ring
  rw [lmi2Matrix_def, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
    hblock1, hblock2, Matrix.sum_mulVec, dotProduct_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ hblock3 l

/-- **Piecewise-quadratic sustainability certificate from semidefinite LMI**:
for nonnegative multipliers `τ ≥ 0` and `τCell l ≥ 0`, if
`(lmi2Matrix Q K p fMin τ τCell).PosSemidef`, then `fMin ≤ p.eval (stackVec (x - x₀) (u - u₀))`
for every `x ∈ openEllipsoid x₀ Q` with `u = WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀` and
`stackVec (x - x₀) (u - u₀) ∈ p.polyhedron`. -/
theorem sustainable_of_lmi2_posSemidef {n m r : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {p : PiecewiseQuadPiece n m r}
    {fMin τ : ℝ} {τCell : Fin r → ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin m))
    (hτ : 0 ≤ τ) (hτCell : ∀ l, 0 ≤ τCell l)
    (hlmi : (lmi2Matrix Q K p fMin τ τCell).PosSemidef)
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ openEllipsoid x₀ Q) (hu : u = WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀)
    (hpoly : stackVec (x - x₀) (u - u₀) ∈ p.polyhedron) :
    fMin ≤ p.eval (stackVec (x - x₀) (u - u₀)) := by
  rw [mem_openEllipsoid_iff_dotProduct] at hx
  rw [PiecewiseQuadPiece.mem_polyhedron_iff] at hpoly
  have hz_eq : feedbackStackMatrix K *ᵥ (x - x₀).ofLp = stackVec (x - x₀) (u - u₀) := by
    rw [feedbackStackMatrix_mulVec]
    ext (i | j)
    · simp
    · simp [hu]
  have hquad := hlmi.dotProduct_mulVec_nonneg (Sum.elim (x - x₀).ofLp (fun _ : Unit ↦ (1 : ℝ)))
  rw [star_trivial] at hquad
  have hexp := dotProduct_lmi2Matrix_mulVec Q K p fMin τ τCell (x - x₀).ofLp
  dsimp only at hexp
  rw [hz_eq] at hexp
  have hτ_term : τ * ((x - x₀).ofLp ⬝ᵥ Q⁻¹ *ᵥ (x - x₀).ofLp - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hτ (by linarith)
  have hcell_term : ∑ l : Fin r, τCell l * (p.C *ᵥ stackVec (x - x₀) (u - u₀) + p.c) l ≤ 0 :=
    Finset.sum_nonpos fun l _ ↦ mul_nonpos_of_nonneg_of_nonpos (hτCell l) (hpoly l)
  linarith

/-- **Piecewise-quadratic sustainability certificate from positive-definite LMI**:
for nonnegative multipliers `τ ≥ 0` and `τCell l ≥ 0`, if `(lmi2Matrix Q K p fMin τ τCell).PosDef`,
then `fMin ≤ p.eval (stackVec (x - x₀) (u - u₀))` whenever `x ∈ openEllipsoid x₀ Q`,
`u = WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀`, and
`stackVec (x - x₀) (u - u₀) ∈ p.polyhedron`. -/
theorem sustainable_of_lmi2 {n m r : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {p : PiecewiseQuadPiece n m r}
    {fMin τ : ℝ} {τCell : Fin r → ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin m))
    (hτ : 0 ≤ τ) (hτCell : ∀ l, 0 ≤ τCell l)
    (hlmi : (lmi2Matrix Q K p fMin τ τCell).PosDef)
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ openEllipsoid x₀ Q) (hu : u = WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀)
    (hpoly : stackVec (x - x₀) (u - u₀) ∈ p.polyhedron) :
    fMin ≤ p.eval (stackVec (x - x₀) (u - u₀)) :=
  sustainable_of_lmi2_posSemidef x₀ u₀ hτ hτCell hlmi.posSemidef hx hu hpoly

end SustainabilityLMI

/-! ### Source discrepancy counterexamples -/

section ErrataCounterexamples

/-- **Asymmetry counterexample for the un-transposed stabilization block matrix**: for `n = m = 2`,
the off-diagonal block `Q * Aᵀ - Yᵀ * B` fails to equal `(A * Q - B * Y)ᵀ`, rendering the block
matrix asymmetric and non-negative-definite even when `Q.PosDef` and the repaired LMI
`(-lmi1Matrix A B Q Y).PosDef` both hold. -/
theorem lmi1_asymmetry_counterexample :
    ∃ (A B Q Y : Matrix (Fin 2) (Fin 2) ℝ),
      Q.PosDef ∧
      (-lmi1Matrix A B Q Y).PosDef ∧
      Q * Aᵀ - Yᵀ * B ≠ (A * Q - B * Y)ᵀ ∧
      ¬ (Matrix.fromBlocks (-Q) (Q * Aᵀ - Yᵀ * B) (A * Q - B * Y) (-Q)).IsSymm ∧
      ¬ (-(Matrix.fromBlocks (-Q) (Q * Aᵀ - Yᵀ * B) (A * Q - B * Y) (-Q))).PosDef := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 0
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, (1 / 2 : ℝ)]]
  refine ⟨A, B, Q, Y, Matrix.PosDef.one, ?_, ?_, ?_, ?_⟩
  · have hM : (A * Q - B * Y)ᵀ = Matrix.of ![![0, 0], ![-(1 / 2 : ℝ), 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, Q, B, Y]
    have hlmi_eq : lmi1Matrix A B Q Y =
        Matrix.fromBlocks (-1) (A * Q - B * Y)ᵀ ((A * Q - B * Y)ᵀ)ᵀ (-1) := by
      rw [lmi1Matrix_def, Matrix.transpose_transpose]
    rw [hlmi_eq, Matrix.neg_fromBlocks_posDef_iff_of_posDef₁₁ Matrix.PosDef.one _ (-1)]
    have hschur : -((-1 : Matrix (Fin 2) (Fin 2) ℝ) +
        ((A * Q - B * Y)ᵀ)ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * (A * Q - B * Y)ᵀ) =
        Matrix.diagonal ![(3 / 4 : ℝ), 1] := by
      rw [hM, inv_one, Matrix.mul_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.diagonal]
      norm_num
    rw [hschur]
    exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  · intro heq
    have h10 := congrFun (congrFun heq 1) 0
    simp [A, Q, B, Y, Matrix.mul_apply] at h10
  · intro hsymm
    have h10 := congrFun (congrFun hsymm.eq (Sum.inr 0)) (Sum.inl 1)
    simp [A, Q, B, Y, Matrix.mul_apply] at h10
  · intro hpos
    have hsymm : (-(Matrix.fromBlocks (-Q) (Q * Aᵀ - Yᵀ * B)
        (A * Q - B * Y) (-Q))).IsHermitian := hpos.isHermitian
    have h10 := congrFun (congrFun hsymm.eq (Sum.inr 0)) (Sum.inl 1)
    simp [A, Q, B, Y, Matrix.mul_apply] at h10

/-- **Inverted-margin counterexample for the state box LMI (1D)**: replacing `μ ^ 2` by
`1 / μ ^ 2` in the bottom-right block both rejects valid bounds (`Q = 1, μ = 2`) and accepts
invalid bounds (`Q = 1, μ = 1/2`, violated by `x = ![3/4] ∈ openEllipsoid 0 1`). -/
theorem lmi3_1_inv_mu_counterexample :
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let paperLMI : ℝ → Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℝ := fun μ ↦
      Matrix.fromBlocks Q (Matrix.replicateCol Unit (Q *ᵥ Pi.single 0 1))
        (Matrix.replicateRow Unit (Q *ᵥ Pi.single 0 1))
        ((1 / μ ^ 2) • (1 : Matrix Unit Unit ℝ))
    Q.PosDef ∧
    (0 < (2 : ℝ) ∧
      (∀ x ∈ openEllipsoid x₀ Q, |x 0 - x₀ 0| < (2 : ℝ)) ∧
      (-lmi3_1Matrix Q 0 2).PosDef ∧
      ¬ (paperLMI 2).PosDef) ∧
    (0 < (1 / 2 : ℝ) ∧
      (paperLMI (1 / 2)).PosDef ∧
      ∃ x ∈ openEllipsoid x₀ Q, (1 / 2 : ℝ) < |x 0 - x₀ 0|) := by
  intro Q x₀ paperLMI
  refine ⟨Matrix.PosDef.one, ⟨by norm_num, ?_, ?_, ?_⟩, ⟨by norm_num, ?_, ?_⟩⟩
  · intro x hx
    rw [mem_openEllipsoid_iff_dotProduct, show Q = 1 from rfl, inv_one] at hx
    simp only [x₀, sub_zero, Matrix.one_mulVec, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton] at hx
    have hsq : (x 0) ^ 2 < 1 := by simpa [sq] using hx
    have habs : |x 0| < 1 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
    simpa [x₀] using habs.trans (by norm_num)
  · have hlmi_eq : lmi3_1Matrix Q 0 2 =
        Matrix.fromBlocks (-Q) (Matrix.replicateCol Unit (Q *ᵥ Pi.single 0 1))
          ((Matrix.replicateCol Unit (Q *ᵥ Pi.single 0 1))ᵀ) (-((2 : ℝ) ^ 2 • 1)) := by
      rw [lmi3_1Matrix_def, Matrix.transpose_replicateCol]
    rw [hlmi_eq, Matrix.neg_fromBlocks_posDef_iff_of_posDef₁₁ Matrix.PosDef.one]
    have hschur : -(-((2 : ℝ) ^ 2 • (1 : Matrix Unit Unit ℝ)) +
        (Matrix.replicateCol Unit (Q *ᵥ Pi.single 0 1))ᵀ * Q⁻¹ *
          Matrix.replicateCol Unit (Q *ᵥ Pi.single 0 1)) =
        (3 : ℝ) • (1 : Matrix Unit Unit ℝ) := by
      rw [show Q = 1 from rfl, inv_one]
      ext ⟨⟩ ⟨⟩
      simp [Matrix.mul_apply]
      norm_num
    rw [hschur]
    exact Matrix.PosDef.one.smul (by norm_num)
  · intro hpos
    let v : Fin 1 ⊕ Unit → ℝ := Sum.elim ![(-1 : ℝ)] (fun _ ↦ (1 : ℝ))
    have hv : v ≠ 0 := fun h ↦ by simpa [v] using congrFun h (Sum.inr ())
    have hquad := hpos.dotProduct_mulVec_pos hv
    have hmul : paperLMI 2 *ᵥ v = Sum.elim (0 : Fin 1 → ℝ) (fun _ ↦ (-3 / 4 : ℝ)) := by
      ext (i | ⟨⟩)
      · fin_cases i
        simp [v, paperLMI, Q, Matrix.mulVec, dotProduct, Matrix.one_apply]
      · simp [v, paperLMI, Q, Matrix.mulVec, dotProduct, Matrix.one_apply]
        norm_num
    rw [star_trivial, hmul, dotProduct_sumElim] at hquad
    norm_num at hquad
  · have hpaper_eq : paperLMI (1 / 2) =
        -Matrix.fromBlocks (-Q) (-Matrix.replicateCol Unit (Q *ᵥ Pi.single 0 1))
          ((-Matrix.replicateCol Unit (Q *ᵥ Pi.single 0 1))ᵀ) (-((4 : ℝ) • 1)) := by
      rw [Matrix.fromBlocks_neg, neg_neg, neg_neg, Matrix.transpose_neg, neg_neg,
        Matrix.transpose_replicateCol]
      ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [paperLMI]
      norm_num
    rw [hpaper_eq, Matrix.neg_fromBlocks_posDef_iff_of_posDef₁₁ Matrix.PosDef.one]
    have hschur : -(-((4 : ℝ) • (1 : Matrix Unit Unit ℝ)) +
        (-Matrix.replicateCol Unit (Q *ᵥ Pi.single 0 1))ᵀ * Q⁻¹ *
          (-Matrix.replicateCol Unit (Q *ᵥ Pi.single 0 1))) =
        (3 : ℝ) • (1 : Matrix Unit Unit ℝ) := by
      rw [show Q = 1 from rfl, inv_one]
      ext ⟨⟩ ⟨⟩
      simp [Matrix.mul_apply]
      norm_num
    rw [hschur]
    exact Matrix.PosDef.one.smul (by norm_num)
  · refine ⟨WithLp.toLp 2 ![(3 / 4 : ℝ)], ?_, ?_⟩
    · rw [mem_openEllipsoid_iff_dotProduct, show Q = 1 from rfl, inv_one]
      simp [x₀, dotProduct]
      norm_num
    · simp [x₀]
      norm_num

end ErrataCounterexamples

/-! ### End-to-end LMI synthesis and joint non-vacuity -/

section EndToEndSynthesis

private lemma tendsto_matrix_pow_mulVec_add {n : ℕ} {Acl : Matrix (Fin n) (Fin n) ℝ}
    (hSchur : Acl.IsSchurStable) (v x₀ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun t : ℕ ↦ WithLp.toLp 2 ((Acl ^ t) *ᵥ v.ofLp) + x₀) atTop (𝓝 x₀) := by
  let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun M ↦ WithLp.toLp 2 (M *ᵥ v.ofLp)
      map_add' := fun M₁ M₂ ↦ by ext i; simp [Matrix.add_mulVec]
      map_smul' := fun r M ↦ by ext i; simp [Matrix.smul_mulVec] }
  have hcont : Continuous (fun M ↦ L M + x₀) :=
    (LinearMap.continuous_of_finiteDimensional L).add continuous_const
  have hlim : Tendsto (fun t : ℕ ↦ L (Acl ^ t) + x₀) atTop (𝓝 (L 0 + x₀)) :=
    (hcont.tendsto 0).comp (Matrix.isSchurStable_iff.mp hSchur)
  have h0 : L 0 + x₀ = x₀ := by ext i; simp [L]
  rwa [h0] at hlim

private lemma robust_ellipsoid_step {n : ℕ} {Q Acl : Matrix (Fin n) (Fin n) ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (hQ : Q.PosDef) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcontr : ∀ v : EuclideanSpace ℝ (Fin n),
      ⟪Acl.toEuclideanLin v, Q⁻¹.toEuclideanLin (Acl.toEuclideanLin v)⟫_ℝ ≤
        ρ * ⟪v, Q⁻¹.toEuclideanLin v⟫_ℝ) :
    ∃ δ > 0, ∀ x ∈ openEllipsoid x₀ Q,
      ∀ d ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ,
        WithLp.toLp 2 (Acl *ᵥ (x - x₀).ofLp) + x₀ + d ∈ openEllipsoid x₀ Q := by
  have hQinv : Q⁻¹.PosDef := hQ.inv
  have hQinvT : (Q⁻¹)ᵀ = Q⁻¹ := inv_transpose_of_posDef hQ
  obtain ⟨_, β, _, hβ_pos, hQinv_bds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ Q⁻¹) continuous_const
      fun _ ↦ hQinv
  let ε₁ : ℝ := Real.sqrt ((1 - ρ) / (2 * (ρ + 1)))
  have hε₁_sq_pos : 0 < (1 - ρ) / (2 * (ρ + 1)) := div_pos (sub_pos.mpr hρ1) (by linarith)
  have hε₁_pos : 0 < ε₁ := Real.sqrt_pos.mpr hε₁_sq_pos
  have hε₁_sq : ε₁ ^ 2 = (1 - ρ) / (2 * (ρ + 1)) := Real.sq_sqrt hε₁_sq_pos.le
  have hdenom_pos : 0 < 4 * (1 + ε₁⁻¹ ^ 2) * β := by positivity
  let δ : ℝ := Real.sqrt ((1 - ρ) / (4 * (1 + ε₁⁻¹ ^ 2) * β))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hρ1) hdenom_pos)
  have hδ_sq : δ ^ 2 = (1 - ρ) / (4 * (1 + ε₁⁻¹ ^ 2) * β) :=
    Real.sq_sqrt (div_nonneg (sub_pos.mpr hρ1).le hdenom_pos.le)
  have hquad_young : ∀ a b : EuclideanSpace ℝ (Fin n),
      ⟪a + b, Q⁻¹.toEuclideanLin (a + b)⟫_ℝ ≤
        (1 + ε₁ ^ 2) * ⟪a, Q⁻¹.toEuclideanLin a⟫_ℝ +
          (1 + ε₁⁻¹ ^ 2) * ⟪b, Q⁻¹.toEuclideanLin b⟫_ℝ := by
    intro a b
    have hsym : ⟪b, Q⁻¹.toEuclideanLin a⟫_ℝ = ⟪a, Q⁻¹.toEuclideanLin b⟫_ℝ := by
      simp only [Matrix.inner_toEuclideanLin_eq_dotProduct]
      have h1 : a.ofLp ⬝ᵥ Q⁻¹ *ᵥ b.ofLp = b.ofLp ⬝ᵥ Q⁻¹ *ᵥ a.ofLp := by
        rw [Matrix.dotProduct_mulVec]
        nth_rw 1 [← hQinvT]
        rw [Matrix.vecMul_transpose, dotProduct_comm]
      exact h1.symm
    have hnonneg : 0 ≤ ⟪ε₁ • a - ε₁⁻¹ • b, Q⁻¹.toEuclideanLin (ε₁ • a - ε₁⁻¹ • b)⟫_ℝ := by
      rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
      exact hQinv.posSemidef.dotProduct_mulVec_nonneg _
    have hexp1 : ⟪ε₁ • a - ε₁⁻¹ • b, Q⁻¹.toEuclideanLin (ε₁ • a - ε₁⁻¹ • b)⟫_ℝ =
        ε₁ ^ 2 * ⟪a, Q⁻¹.toEuclideanLin a⟫_ℝ -
          2 * ⟪a, Q⁻¹.toEuclideanLin b⟫_ℝ + ε₁⁻¹ ^ 2 * ⟪b, Q⁻¹.toEuclideanLin b⟫_ℝ := by
      simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
        inner_smul_right, conj_trivial, hsym]
      field_simp [hε₁_pos.ne']
      ring
    have hexp2 : ⟪a + b, Q⁻¹.toEuclideanLin (a + b)⟫_ℝ =
        ⟪a, Q⁻¹.toEuclideanLin a⟫_ℝ + 2 * ⟪a, Q⁻¹.toEuclideanLin b⟫_ℝ +
          ⟪b, Q⁻¹.toEuclideanLin b⟫_ℝ := by
      simp only [map_add, inner_add_left, inner_add_right, hsym]; ring
    linarith
  refine ⟨δ, hδ_pos, fun x hx d hd ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hd
  let v' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Acl *ᵥ (x - x₀).ofLp)
  have hqv'_le : ⟪v', Q⁻¹.toEuclideanLin v'⟫_ℝ ≤ ρ := by
    change ⟪Acl.toEuclideanLin (x - x₀), Q⁻¹.toEuclideanLin (Acl.toEuclideanLin (x - x₀))⟫_ℝ ≤ ρ
    have hx_lt : ⟪x - x₀, Q⁻¹.toEuclideanLin (x - x₀)⟫_ℝ < 1 := mem_openEllipsoid_iff.mp hx
    calc ⟪Acl.toEuclideanLin (x - x₀), Q⁻¹.toEuclideanLin (Acl.toEuclideanLin (x - x₀))⟫_ℝ
        ≤ ρ * ⟪x - x₀, Q⁻¹.toEuclideanLin (x - x₀)⟫_ℝ := hcontr (x - x₀)
      _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left hx_lt.le hρ0
      _ = ρ := mul_one ρ
  have hqd_le : ⟪d, Q⁻¹.toEuclideanLin d⟫_ℝ ≤ β * δ ^ 2 := by
    have hβd : ⟪d, Q⁻¹.toEuclideanLin d⟫_ℝ ≤ β * ‖d‖ ^ 2 := by
      simpa [Matrix.inner_toEuclideanLin_eq_dotProduct, Matrix.toQuadraticForm'_apply] using
        (hQinv_bds () d).2
    exact hβd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg d) hd 2) hβ_pos.le)
  have hterm1 : (1 + ε₁ ^ 2) * ⟪v', Q⁻¹.toEuclideanLin v'⟫_ℝ ≤ (1 + ρ) / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hqv'_le (by positivity : 0 ≤ 1 + ε₁ ^ 2)
    have halg : (1 + ε₁ ^ 2) * ρ ≤ (1 + ρ) / 2 := by
      rw [hε₁_sq]
      have hdiff : (1 + ρ) / 2 - (1 + (1 - ρ) / (2 * (ρ + 1))) * ρ =
          (1 - ρ) / (2 * (ρ + 1)) := by
        have hne : ρ + 1 ≠ 0 := by linarith
        field_simp [hne]; ring
      linarith [hε₁_sq_pos]
    exact hmul.trans halg
  have hterm2 : (1 + ε₁⁻¹ ^ 2) * ⟪d, Q⁻¹.toEuclideanLin d⟫_ℝ ≤ (1 - ρ) / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hqd_le (by positivity : 0 ≤ 1 + ε₁⁻¹ ^ 2)
    have halg : (1 + ε₁⁻¹ ^ 2) * (β * δ ^ 2) = (1 - ρ) / 4 := by
      rw [hδ_sq]
      have hne : 1 + ε₁⁻¹ ^ 2 ≠ 0 := by positivity
      field_simp [hne, hβ_pos.ne']
    exact hmul.trans_eq halg
  rw [mem_openEllipsoid_iff, show v' + x₀ + d - x₀ = v' + d from by abel]
  exact (hquad_young v' d).trans_lt (by linarith)

private lemma tendsto_satFeedback_of_tendsto {n m : ℕ} (Bu : BoxBounds m)
    (K : Matrix (Fin m) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u₀ : EuclideanSpace ℝ (Fin m)) (hu₀ : u₀ ∈ boxDomain Bu)
    {seq : ℕ → EuclideanSpace ℝ (Fin n)} (hseq : Tendsto seq atTop (𝓝 x₀)) :
    Tendsto (fun t : ℕ ↦ satFeedback Bu K x₀ u₀ (seq t)) atTop (𝓝 u₀) := by
  have hlim : Tendsto (fun t : ℕ ↦ satFeedback Bu K x₀ u₀ (seq t)) atTop
      (𝓝 (satFeedback Bu K x₀ u₀ x₀)) :=
    ((continuous_satFeedback Bu K x₀ u₀).tendsto x₀).comp hseq
  rwa [satFeedback_eq_self_at_eq K hu₀] at hlim

/-- **End-to-end LMI synthesis theorem**:
given a solution `(Q, Y)` to the repaired stabilization, box-bound, and sustainability LMIs
around an equilibrium `(x₀, u₀)` with box margins `μ_x`, `μ_u`, and a piecewise-quadratic
representation `pieces` of the stakeholder utilities `f` on `boxDomain Bx ×ˢ boxDomain Bu`, the
linear feedback `K = Y * Q⁻¹` guarantees on `openEllipsoid x₀ Q`:
1. State box constraint satisfaction: `openEllipsoid x₀ Q ⊆ boxDomain Bx`;
2. Input unsaturation and box containment of `satFeedback Bu K x₀ u₀`;
3. Stakeholder sustainability `IsSustainable f fMin`;
4. Positive invariance of `openEllipsoid x₀ Q` under `closedLoopStep`;
5. Asymptotic convergence `step^[t] x_init → x₀` and `satFeedback ... (step^[t] x_init) → u₀`;
6. Robust positive invariance and sustainability (`∃ δ > 0`) under bounded additive
   disturbances via `perturbedClosedLoopStep`. -/
theorem lmi_synthesis_closedLoop_guarantees {n m N r : ℕ}
    {Bx : BoxBounds n} {Bu : BoxBounds m}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {h : EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {u₀ : EuclideanSpace ℝ (Fin m)}
    (hx₀_eq : WithLp.toLp 2 (A *ᵥ x₀.ofLp + B *ᵥ u₀.ofLp) + h = x₀)
    {Q : Matrix (Fin n) (Fin n) ℝ} {Y : Matrix (Fin m) (Fin n) ℝ}
    (hQ : Q.PosDef) (hlmi1 : (-lmi1Matrix A B Q Y).PosDef)
    {μ_x : Fin n → ℝ} (hμx_pos : ∀ i, 0 < μ_x i)
    (hμx_bound : ∀ i, μ_x i ≤ min (Bx.upper i - x₀ i) (x₀ i - Bx.lower i))
    (hlmi3_1 : ∀ i, (-lmi3_1Matrix Q i (μ_x i)).PosDef)
    {μ_u : Fin m → ℝ} (hμu_pos : ∀ j, 0 < μ_u j)
    (hμu_bound : ∀ j, μ_u j ≤ min (Bu.upper j - u₀ j) (u₀ j - Bu.lower j))
    (hlmi3_2 : ∀ j, (-lmi3_2Matrix Q Y j (μ_u j)).PosDef)
    {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {fMin : Fin N → ℝ}
    {D : Fin N → ℕ} {pieces : (s : Fin N) → Fin (D s) → PiecewiseQuadPiece n m r}
    (hpiece : ∀ s x u, x ∈ boxDomain Bx → u ∈ boxDomain Bu →
      ∃ k : Fin (D s), stackVec (x - x₀) (u - u₀) ∈ (pieces s k).polyhedron ∧
        f s x u = (pieces s k).eval (stackVec (x - x₀) (u - u₀)))
    {τ : (s : Fin N) → Fin (D s) → ℝ} (hτ : ∀ s k, 0 ≤ τ s k)
    {τCell : (s : Fin N) → Fin (D s) → Fin r → ℝ} (hτCell : ∀ s k l, 0 ≤ τCell s k l)
    (hlmi2 : ∀ s k, (lmi2Matrix Q (Y * Q⁻¹) (pieces s k) (fMin s) (τ s k) (τCell s k)).PosDef) :
    let K := Y * Q⁻¹
    let step := closedLoopStep Bx Bu A B h K x₀ u₀
    openEllipsoid x₀ Q ⊆ boxDomain Bx ∧
    (∀ x ∈ openEllipsoid x₀ Q,
      satFeedback Bu K x₀ u₀ x = WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀ ∧
      satFeedback Bu K x₀ u₀ x ∈ boxDomain Bu) ∧
    (∀ x ∈ openEllipsoid x₀ Q, IsSustainable f fMin x (satFeedback Bu K x₀ u₀ x)) ∧
    Dynamics.IsPositiveInvariantSet step (boxDomain Bx) (openEllipsoid x₀ Q) ∧
    (∀ x_init ∈ openEllipsoid x₀ Q,
      (∀ t : ℕ, step^[t] x_init ∈ openEllipsoid x₀ Q ∧
        IsSustainable f fMin (step^[t] x_init) (satFeedback Bu K x₀ u₀ (step^[t] x_init))) ∧
      Tendsto (fun t : ℕ ↦ step^[t] x_init) atTop (𝓝 x₀) ∧
      Tendsto (fun t : ℕ ↦ satFeedback Bu K x₀ u₀ (step^[t] x_init)) atTop (𝓝 u₀)) ∧
    (∃ δ > 0,
      Dynamics.IsRobustPositiveInvariantSet (perturbedClosedLoopStep Bx Bu A B h K x₀ u₀)
        (boxDomain Bx) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ) (openEllipsoid x₀ Q) ∧
      ∀ (x_init : EuclideanSpace ℝ (Fin n)) (d : ℕ → EuclideanSpace ℝ (Fin n)),
        x_init ∈ openEllipsoid x₀ Q → (∀ t : ℕ, ‖d t‖ < δ) →
        let X : ℕ → EuclideanSpace ℝ (Fin n) :=
          Nat.rec x_init (fun t x ↦ perturbedClosedLoopStep Bx Bu A B h K x₀ u₀ x (d t))
        ∀ t : ℕ, X t ∈ openEllipsoid x₀ Q ∧
          IsSustainable f fMin (X t) (satFeedback Bu K x₀ u₀ (X t))) := by
  intro K step
  obtain ⟨_, hSchur, ⟨ρ, hρ0, hρ1, hcontr⟩, hEllInv, _⟩ :=
    schurStable_and_invariant_of_lmi1 x₀ hQ hlmi1
  let Acl : Matrix (Fin n) (Fin n) ℝ := A - B * K
  have hEllSubBx : openEllipsoid x₀ Q ⊆ boxDomain Bx := by
    intro x hx i
    have hbd := abs_lt.mp (stateBound_of_lmi3_1 x₀ hQ (hμx_pos i) (hlmi3_1 i) hx)
    have hhi : x.ofLp i - x₀.ofLp i < Bx.upper i - x₀.ofLp i :=
      hbd.2.trans_le ((hμx_bound i).trans (min_le_left _ _))
    have hlo : -(x₀.ofLp i - Bx.lower i) < x.ofLp i - x₀.ofLp i :=
      lt_of_le_of_lt (neg_le_neg ((hμx_bound i).trans (min_le_right _ _))) hbd.1
    exact ⟨by linarith, by linarith⟩
  have hSatUnsat : ∀ x ∈ openEllipsoid x₀ Q,
      satFeedback Bu K x₀ u₀ x = WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀ ∧
      satFeedback Bu K x₀ u₀ x ∈ boxDomain Bu := by
    intro x hx
    let uRaw : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀
    have huRaw_mem : uRaw ∈ boxDomain Bu := by
      intro j
      have hbd := abs_lt.mp (inputBound_of_lmi3_2 x₀ hQ (hμu_pos j) (hlmi3_2 j) hx)
      have hhi : (-((Y * Q⁻¹) *ᵥ (x - x₀).ofLp)) j < Bu.upper j - u₀.ofLp j :=
        hbd.2.trans_le ((hμu_bound j).trans (min_le_left _ _))
      have hlo : -(u₀.ofLp j - Bu.lower j) < (-((Y * Q⁻¹) *ᵥ (x - x₀).ofLp)) j :=
        lt_of_le_of_lt (neg_le_neg ((hμu_bound j).trans (min_le_right _ _))) hbd.1
      have hcoord : uRaw j - u₀ j = (-((Y * Q⁻¹) *ᵥ (x - x₀).ofLp)) j := by simp [uRaw, K]
      exact ⟨by linarith, by linarith⟩
    have hsat : satFeedback Bu K x₀ u₀ x = uRaw := satFeedback_eq_of_mem huRaw_mem
    exact ⟨hsat, hsat ▸ huRaw_mem⟩
  have hSust : ∀ x ∈ openEllipsoid x₀ Q, IsSustainable f fMin x (satFeedback Bu K x₀ u₀ x) := by
    intro x hx s
    obtain ⟨hsat, hu_mem⟩ := hSatUnsat x hx
    obtain ⟨k, hk_poly, hk_eq⟩ := hpiece s x (satFeedback Bu K x₀ u₀ x) (hEllSubBx hx) hu_mem
    rw [hk_eq]
    exact sustainable_of_lmi2 x₀ u₀ (hτ s k) (hτCell s k) (hlmi2 s k) hx hsat hk_poly
  have hAcl_step : ∀ x ∈ openEllipsoid x₀ Q,
      WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ (satFeedback Bu K x₀ u₀ x).ofLp) + h =
        WithLp.toLp 2 (Acl *ᵥ (x - x₀).ofLp) + x₀ := by
    intro x hx
    have hvec : (WithLp.toLp 2 (-(K *ᵥ (x - x₀).ofLp)) + u₀).ofLp =
        -(K *ᵥ (x - x₀).ofLp) + u₀.ofLp := rfl
    have hmul : A *ᵥ x.ofLp + B *ᵥ (-(K *ᵥ (x - x₀).ofLp) + u₀.ofLp) =
        Acl *ᵥ (x - x₀).ofLp + (A *ᵥ x₀.ofLp + B *ᵥ u₀.ofLp) := by
      have hx_split : x.ofLp = (x - x₀).ofLp + x₀.ofLp := by ext j; simp
      rw [hx_split, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_neg]
      dsimp only [Acl]
      rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec]
      abel
    rw [(hSatUnsat x hx).1, hvec, hmul]
    have hadd : WithLp.toLp 2 (Acl *ᵥ (x - x₀).ofLp + (A *ᵥ x₀.ofLp + B *ᵥ u₀.ofLp)) =
        WithLp.toLp 2 (Acl *ᵥ (x - x₀).ofLp) + WithLp.toLp 2 (A *ᵥ x₀.ofLp + B *ᵥ u₀.ofLp) :=
      rfl
    rw [hadd, add_assoc, hx₀_eq]
  have hstep_eq : ∀ x ∈ openEllipsoid x₀ Q,
      step x = WithLp.toLp 2 (Acl *ᵥ (x - x₀).ofLp) + x₀ := by
    intro x hx
    have hmem_ell : WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ (satFeedback Bu K x₀ u₀ x).ofLp) + h ∈
        openEllipsoid x₀ Q := by
      rw [hAcl_step x hx]
      exact hEllInv x hx
    dsimp only [step]
    rw [closedLoopStep_apply, affineSatStep_eq_of_mem (hEllSubBx hmem_ell), hAcl_step x hx]
  have hInv : Dynamics.IsPositiveInvariantSet step (boxDomain Bx) (openEllipsoid x₀ Q) :=
    ⟨hEllSubBx, fun x hx ↦ by rw [hstep_eq x hx]; exact hEllInv x hx⟩
  have hu₀_mem : u₀ ∈ boxDomain Bu := by
    have h0 := hSatUnsat x₀ (center_mem_openEllipsoid x₀ Q)
    have hsat0 : satFeedback Bu K x₀ u₀ x₀ = u₀ := by simpa using h0.1
    exact hsat0 ▸ h0.2
  have htraj : ∀ x_init ∈ openEllipsoid x₀ Q,
      (∀ t : ℕ, step^[t] x_init ∈ openEllipsoid x₀ Q ∧
        IsSustainable f fMin (step^[t] x_init) (satFeedback Bu K x₀ u₀ (step^[t] x_init))) ∧
      Tendsto (fun t : ℕ ↦ step^[t] x_init) atTop (𝓝 x₀) ∧
      Tendsto (fun t : ℕ ↦ satFeedback Bu K x₀ u₀ (step^[t] x_init)) atTop (𝓝 u₀) := by
    intro x_init hx_init
    have hpow : ∀ t : ℕ, step^[t] x_init ∈ openEllipsoid x₀ Q ∧
        step^[t] x_init = WithLp.toLp 2 ((Acl ^ t) *ᵥ (x_init - x₀).ofLp) + x₀ := by
      intro t
      induction t with
      | zero => exact ⟨hx_init, by ext i; simp⟩
      | succ t ih =>
        rw [Function.iterate_succ_apply', hstep_eq _ ih.1]
        refine ⟨hEllInv _ ih.1, ?_⟩
        have hsub : (WithLp.toLp 2 ((Acl ^ t) *ᵥ (x_init - x₀).ofLp) + x₀ - x₀).ofLp =
            (Acl ^ t) *ᵥ (x_init - x₀).ofLp := by ext i; simp
        rw [ih.2, hsub, Matrix.mulVec_mulVec, ← pow_succ']
    have hx_tend : Tendsto (fun t : ℕ ↦ step^[t] x_init) atTop (𝓝 x₀) :=
      (tendsto_matrix_pow_mulVec_add hSchur (x_init - x₀) x₀).congr fun t ↦ (hpow t).2.symm
    exact ⟨fun t ↦ ⟨(hpow t).1, hSust _ (hpow t).1⟩, hx_tend,
      tendsto_satFeedback_of_tendsto Bu K x₀ u₀ hu₀_mem hx_tend⟩
  obtain ⟨δ, hδ_pos, hstep_rob_aux⟩ := robust_ellipsoid_step x₀ hQ hρ0 hρ1 hcontr
  have hstep_rob : ∀ x ∈ openEllipsoid x₀ Q,
      ∀ d ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ,
        perturbedClosedLoopStep Bx Bu A B h K x₀ u₀ x d ∈ openEllipsoid x₀ Q := by
    intro x hx d hd
    rw [perturbedClosedLoopStep_apply]
    change step x + d ∈ openEllipsoid x₀ Q
    rw [hstep_eq x hx]
    exact hstep_rob_aux x hx d hd
  refine ⟨hEllSubBx, hSatUnsat, hSust, hInv, htraj, δ, hδ_pos, ⟨hEllSubBx, hstep_rob⟩, ?_⟩
  intro x_init d hx_init hd_lt
  dsimp only
  intro t
  let X : ℕ → EuclideanSpace ℝ (Fin n) :=
    Nat.rec x_init (fun t x ↦ perturbedClosedLoopStep Bx Bu A B h K x₀ u₀ x (d t))
  have ht_mem : ∀ k : ℕ, X k ∈ openEllipsoid x₀ Q := fun k ↦ by
    induction k with
    | zero => exact hx_init
    | succ k ih =>
      exact hstep_rob (X k) ih (d k) (by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hd_lt k).le)
  exact ⟨ht_mem t, hSust (X t) (ht_mem t)⟩

private lemma symQ_eq_self_of_isSymm {n m r : ℕ} (p : PiecewiseQuadPiece n m r)
    (hp : p.Q.IsSymm) : p.symQ = p.Q := by
  have hbilin : ∀ (M : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) (a b : Fin n ⊕ Fin m),
      Pi.single a (1 : ℝ) ⬝ᵥ M *ᵥ Pi.single b 1 = M a b := fun M a b ↦ by
    simp [Matrix.mulVec_single, single_dotProduct]
  ext i j
  have hdiag : ∀ k, p.symQ k k = p.Q k k := fun k ↦ by
    simpa [hbilin] using p.dotProduct_symQ_mulVec (Pi.single k 1)
  have hsum := p.dotProduct_symQ_mulVec (Pi.single i 1 + Pi.single j 1)
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hbilin] at hsum
  have hsym1 : p.symQ j i = p.symQ i j := congrFun (congrFun p.isSymm_symQ i) j
  have hsym2 : p.Q j i = p.Q i j := congrFun (congrFun hp i) j
  linarith [hdiag i, hdiag j]

/-- **Joint intended-domain non-vacuity witness** for `lmi_synthesis_closedLoop_guarantees` on a
nontrivial 2-state, 1-input, 2-stakeholder system (`n = 2, m = 1, N = 2, r = 1`). -/
theorem lmi_synthesis_joint_nonvacuity :
    ∃ (Bx : BoxBounds 2) (Bu : BoxBounds 1)
      (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (h x₀ : EuclideanSpace ℝ (Fin 2)) (u₀ : EuclideanSpace ℝ (Fin 1))
      (Q : Matrix (Fin 2) (Fin 2) ℝ) (Y : Matrix (Fin 1) (Fin 2) ℝ)
      (μ_x : Fin 2 → ℝ) (μ_u : Fin 1 → ℝ)
      (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (fMin : Fin 2 → ℝ)
      (D : Fin 2 → ℕ) (pieces : (s : Fin 2) → Fin (D s) → PiecewiseQuadPiece 2 1 1)
      (τ : (s : Fin 2) → Fin (D s) → ℝ)
      (τCell : (s : Fin 2) → Fin (D s) → Fin 1 → ℝ),
      (WithLp.toLp 2 (A *ᵥ x₀.ofLp + B *ᵥ u₀.ofLp) + h = x₀) ∧
      Q.PosDef ∧
      (-lmi1Matrix A B Q Y).PosDef ∧
      (∀ i, 0 < μ_x i ∧ μ_x i ≤ min (Bx.upper i - x₀ i) (x₀ i - Bx.lower i)) ∧
      (∀ i, (-lmi3_1Matrix Q i (μ_x i)).PosDef) ∧
      (∀ j, 0 < μ_u j ∧ μ_u j ≤ min (Bu.upper j - u₀ j) (u₀ j - Bu.lower j)) ∧
      (∀ j, (-lmi3_2Matrix Q Y j (μ_u j)).PosDef) ∧
      (∀ s x u, x ∈ boxDomain Bx → u ∈ boxDomain Bu →
        ∃ k : Fin (D s), stackVec (x - x₀) (u - u₀) ∈ (pieces s k).polyhedron ∧
          f s x u = (pieces s k).eval (stackVec (x - x₀) (u - u₀))) ∧
      (∀ s k, 0 < τ s k) ∧
      (∀ s k l, 0 < τCell s k l) ∧
      (∀ s k, (lmi2Matrix Q (Y * Q⁻¹) (pieces s k) (fMin s) (τ s k) (τCell s k)).PosDef) := by
  let Bx : BoxBounds 2 := ⟨fun _ ↦ -1, fun _ ↦ 1, fun _ ↦ by norm_num⟩
  let Bu : BoxBounds 1 := ⟨fun _ ↦ -1, fun _ ↦ 1, fun _ ↦ by norm_num⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 / 4 : ℝ), (1 / 4 : ℝ)]
  let Y : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1 / 16, 0]]
  let piece0 : PiecewiseQuadPiece 2 1 1 := ⟨-1, 0, 1, 0, 0⟩
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun _ x u ↦ piece0.eval (stackVec x u)
  have hQpos : Q.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hQinv : Q⁻¹ = Matrix.diagonal ![(4 : ℝ), (4 : ℝ)] :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp [Q])
  refine ⟨Bx, Bu, A, B, 0, 0, 0, Q, Y, (fun _ ↦ 1), (fun _ ↦ 1), f, (fun _ ↦ 0),
    (fun _ ↦ 1), (fun _ _ ↦ piece0), (fun _ _ ↦ 1 / 2), (fun _ _ _ ↦ 1), ?_, hQpos, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; simp
  · have hlmi_eq : lmi1Matrix A B Q Y =
        Matrix.fromBlocks (-Q) (A * Q - B * Y)ᵀ ((A * Q - B * Y)ᵀ)ᵀ (-Q) := by
      rw [lmi1Matrix_def, Matrix.transpose_transpose]
    rw [hlmi_eq, Matrix.neg_fromBlocks_posDef_iff_of_posDef₁₁ hQpos]
    have hschur : -(-Q + ((A * Q - B * Y)ᵀ)ᵀ * Q⁻¹ * (A * Q - B * Y)ᵀ) =
        Matrix.diagonal ![(15 / 64 : ℝ), (3 / 16 : ℝ)] := by
      rw [hQinv]
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Q, Y, Matrix.mul_apply] <;> norm_num
    rw [hschur]
    exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  · intro i; exact ⟨by norm_num, by simp [Bx]⟩
  · intro i
    have hlmi_eq : lmi3_1Matrix Q i 1 =
        Matrix.fromBlocks (-Q) (Matrix.replicateCol Unit (Q *ᵥ Pi.single i 1))
          ((Matrix.replicateCol Unit (Q *ᵥ Pi.single i 1))ᵀ) (-((1 : ℝ) ^ 2 • 1)) := by
      rw [lmi3_1Matrix_def, Matrix.transpose_replicateCol]
    rw [hlmi_eq, Matrix.neg_fromBlocks_posDef_iff_of_posDef₁₁ hQpos]
    have hschur : -(-((1 : ℝ) ^ 2 • (1 : Matrix Unit Unit ℝ)) +
        (Matrix.replicateCol Unit (Q *ᵥ Pi.single i 1))ᵀ * Q⁻¹ *
          Matrix.replicateCol Unit (Q *ᵥ Pi.single i 1)) =
        (3 / 4 : ℝ) • (1 : Matrix Unit Unit ℝ) := by
      rw [hQinv]; fin_cases i <;> (ext ⟨⟩ ⟨⟩; simp [Q, Matrix.mul_apply]; norm_num)
    rw [hschur]; exact Matrix.PosDef.one.smul (by norm_num)
  · intro j; exact ⟨by norm_num, by simp [Bu]⟩
  · intro j; fin_cases j
    change (-lmi3_2Matrix Q Y 0 1).PosDef
    have hlmi_eq : lmi3_2Matrix Q Y 0 1 =
        Matrix.fromBlocks (-Q) (Matrix.replicateCol Unit (Yᵀ *ᵥ Pi.single 0 1))
          ((Matrix.replicateCol Unit (Yᵀ *ᵥ Pi.single 0 1))ᵀ) (-((1 : ℝ) ^ 2 • 1)) := by
      rw [lmi3_2Matrix_def, Matrix.transpose_replicateCol]
    rw [hlmi_eq, Matrix.neg_fromBlocks_posDef_iff_of_posDef₁₁ hQpos]
    have hschur : -(-((1 : ℝ) ^ 2 • (1 : Matrix Unit Unit ℝ)) +
        (Matrix.replicateCol Unit (Yᵀ *ᵥ Pi.single 0 1))ᵀ * Q⁻¹ *
          Matrix.replicateCol Unit (Yᵀ *ᵥ Pi.single 0 1)) =
        (63 / 64 : ℝ) • (1 : Matrix Unit Unit ℝ) := by
      rw [hQinv]; ext ⟨⟩ ⟨⟩; simp [Y, Matrix.mul_apply]; norm_num
    rw [hschur]; exact Matrix.PosDef.one.smul (by norm_num)
  · intro s x u _ _
    exact ⟨0, by rw [PiecewiseQuadPiece.mem_polyhedron_iff]; intro l; simp [piece0], by simp [f]⟩
  · intro _ _; norm_num
  · intro _ _ _; norm_num
  · intro s k
    dsimp only
    have hsymQ : piece0.symQ = (-1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) :=
      symQ_eq_self_of_isSymm piece0 (by ext i j; simp [piece0, Matrix.one_apply, eq_comm])
    have hlmi_eq : lmi2Matrix Q (Y * Q⁻¹) piece0 0 (1 / 2) (fun _ ↦ 1) =
        Matrix.fromBlocks (Matrix.diagonal ![(15 / 16 : ℝ), 1]) 0 0
          ((1 / 2 : ℝ) • (1 : Matrix Unit Unit ℝ)) := by
      rw [lmi2Matrix_def, hQinv, hsymQ]
      ext (i | ⟨⟩) (j | ⟨⟩)
      · fin_cases i <;> fin_cases j <;>
          simp [feedbackStackMatrix, Function.swap, Y, Matrix.mul_apply, Matrix.vecMul_diagonal,
            piece0] <;>
          norm_num
      · fin_cases i <;> simp [piece0, Matrix.mulVec, dotProduct]
      · fin_cases j <;> simp [piece0, Matrix.mulVec, dotProduct]
      · simp [piece0]; norm_num
    rw [hlmi_eq]
    have hdiag_pos : (Matrix.diagonal ![(15 / 16 : ℝ), 1]).PosDef :=
      Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
    have hpos_neg := (Matrix.neg_fromBlocks_posDef_iff_of_posDef₁₁ hdiag_pos 0
      (-((1 / 2 : ℝ) • (1 : Matrix Unit Unit ℝ)))).mpr
      (by simpa using Matrix.PosDef.one.smul (show (0 : ℝ) < 1 / 2 by norm_num))
    simpa [Matrix.fromBlocks_neg, neg_neg] using hpos_neg

end EndToEndSynthesis

end Papers.arxiv_2109_01428

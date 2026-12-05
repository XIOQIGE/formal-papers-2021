module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Hu, Haesol Im, Xinxin Li, Henry
   Wolkowicz, "A Semismooth Newton-Type Method for the Nearest Doubly Stochastic Matrix
   Problem", arXiv:2107.09631 (v1), https://arxiv.org/abs/2107.09631. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09631.ErrorBound
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Extreme

import PaperLib.Optimization.Convex.PolyhedralErrorBound

/-!
# Dual Equivalence Classes, Polyhedral Structure, Uniqueness, and Block-Shift Representation

Formalizes Sections 3.1.1–3.1.3, the boundedness remark, and the block-shift interval lemma from
Section 3.1.4 of `NewtonNearestDSmatrix_submission.tex`
(`arXiv:2107.09631v1`).

## Main declarations
- Dual equivalence: `dualEquiv`, `dualEquiv_iff_primalFromDual_eq`, `equivalence_dualEquiv`,
  `dualEquivSetoid`, `dualResidual_eq_of_dualEquiv`, `dualEquivClass`, `mem_dualEquivClass_iff`,
  `dualEquivClass_eq_iff`.
- Polyhedral characterization and vertices: `nonnegOrthant`, `nonnegPolarCone`,
  `erratum_y_poly_item2_counterexample_finTwo`, `mem_dualEquivClass_iff_dualMatrix`,
  `mem_dualEquivClass_iff_linear_constraints`, `mem_dualEquivClass_iff_nonnegPolarCone`,
  `mem_dualEquivClass_iff_norm_le`, `mem_dualEquivClass_tfae`, `equivHalfspaceIdx`,
  `equivHalfspaceNormal`, `equivHalfspaceRhs`, `dualEquivClass_eq_halfspaceInter`,
  `isConvexPolyhedron_dualEquivClass`, `convex_dualEquivClass`, `isClosed_dualEquivClass`,
  `dualEquivClass_eq_polyhedron`, `mem_extremePoints_dualEquivClass_iff_ker`.
- Component shifts, uniqueness, boundedness, and shift interval: `blockShiftVec`,
  `dualMatrix_add_smul_blockShiftVec`, `compRows`, `compCols`, `lastComp`, `compShiftOp`,
  `exists_compShiftOp_of_dualEquiv`, `sub_mem_span_blockShiftVec_of_dualEquiv`,
  `dualCol_and_dualRow_eq_on_lastComp_of_dualEquiv`, `dualMatrix_eq_on_diagComp_of_dualEquiv`,
  `dualEquivClass_eq_compShiftOp_polyhedron`,
  `dualSolutionSet_eq_dualEquivClass_of_dualResidual_eq_zero`,
  `exists_dualSolutionSet_eq_dualEquivClass`, `isConvexPolyhedron_dualSolutionSet`,
  `convex_dualSolutionSet`, `dualEquivClass_eq_singleton_of_connected`,
  `existsUnique_dualResidual_eq_zero_of_connected`,
  `dualEquivClass_one_zero_finTwo_eq_singleton`, `isBounded_dualEquivClass_of_forall_exists_pos`,
  `isCompact_dualEquivClass_of_forall_exists_pos`, `isBounded_dualSolutionSet`,
  `isCompact_dualSolutionSet`, `not_isBounded_dualEquivClass_zero_finTwo`,
  `dualEquiv_add_smul_blockShiftVec_iff`, `dualEquiv_add_smul_blockShiftVec_iff_sup'`.

## Source correspondence
- ``: `dualEquiv`, `dualEquivSetoid`, `dualEquivClass`.
- ``, ``: `nonnegOrthant`, `nonnegPolarCone`,
  `erratum_y_poly_item2_counterexample_finTwo`, `mem_dualEquivClass_tfae`,
  `dualEquivClass_eq_halfspaceInter`, `mem_extremePoints_dualEquivClass_iff_ker`.
- ``, ``:
  `dualSolutionSet_eq_dualEquivClass_of_dualResidual_eq_zero`,
  `dualEquivClass_eq_singleton_of_connected`, `existsUnique_dualResidual_eq_zero_of_connected`,
  `dualEquivClass_one_zero_finTwo_eq_singleton`.
- ``, ``, ``, ``, ``,
  ``: `blockShiftVec`, `compRows`, `compCols`, `lastComp`, `compShiftOp`,
  `exists_compShiftOp_of_dualEquiv`, `sub_mem_span_blockShiftVec_of_dualEquiv`,
  `dualCol_and_dualRow_eq_on_lastComp_of_dualEquiv`, `dualMatrix_eq_on_diagComp_of_dualEquiv`,
  `dualEquivClass_eq_compShiftOp_polyhedron`.
- ``, ``, ``, ``:
  `isBounded_dualEquivClass_of_forall_exists_pos`, `isCompact_dualSolutionSet`,
  `not_isBounded_dualEquivClass_zero_finTwo`, `dualMatrix_add_smul_blockShiftVec`,
  `dualEquiv_add_smul_blockShiftVec_iff`, `dualEquiv_add_smul_blockShiftVec_iff_sup'`.

## Formalization Notes
- **Erratum (``, Lemma 3.2 item 2, lines 1727–1733)**: Item 2 writes $(A^T y)_i =
  (\hat{x} - \tilde{x})_i$ on $\{\tilde{x}_i > 0\}$ and $(A^T y)_j \le (\hat{x} - \tilde{x})_j$ on
  $\{\tilde{x}_j = 0\}$, flipping the sign of $\tilde{x} - \hat{x}$ from item 3. Counterexample:
  `erratum_y_poly_item2_counterexample_finTwo`; repaired characterization:
  `mem_dualEquivClass_iff_linear_constraints`, `mem_dualEquivClass_tfae`.
-/

@[expose] public section
open Set
open scoped RealInnerProductSpace
namespace Papers.arxiv_2107_09631

open Matrix

/-! ### Section 1: Dual Equivalence Relation and Equivalence Classes -/

section DualEquivDefs
variable {n : ℕ} (XHat : Matrix (Fin n) (Fin n) ℝ)
/-- Dual equivalence $y \sim y'$ on `DualSpace n`: $(\hat{x} + A^T y)_+ = (\hat{x} + A^T y')_+$. -/
def dualEquiv (y y' : DualSpace n) : Prop := posPartVec (toVec XHat + (constraintOp n).adjoint y) =
  posPartVec (toVec XHat + (constraintOp n).adjoint y')
theorem dualEquiv_def (y y' : DualSpace n) : dualEquiv XHat y y' =
    (posPartVec (toVec XHat + (constraintOp n).adjoint y) =
      posPartVec (toVec XHat + (constraintOp n).adjoint y')) := rfl
@[refl] theorem dualEquiv_refl (y : DualSpace n) : dualEquiv XHat y y := rfl
/-- `dualEquiv XHat` is an equivalence relation on `DualSpace n`. -/
theorem equivalence_dualEquiv : Equivalence (dualEquiv XHat) :=
  ⟨dualEquiv_refl XHat, Eq.symm, Eq.trans⟩
/-- Setoid on `DualSpace n` induced by `dualEquiv XHat`. -/
def dualEquivSetoid : Setoid (DualSpace n) := ⟨dualEquiv XHat, equivalence_dualEquiv XHat⟩
theorem dualEquivSetoid_def : (dualEquivSetoid XHat).r = dualEquiv XHat := rfl
/-- Equivalence class $[y] = \{y' \in \mathrm{DualSpace}\, n \mid y \sim y'\}$ under `dualEquiv`. -/
def dualEquivClass (y : DualSpace n) : Set (DualSpace n) := {y' | dualEquiv XHat y y'}
theorem dualEquivClass_def (y : DualSpace n) :
    dualEquivClass XHat y = {y' | dualEquiv XHat y y'} := rfl
theorem self_mem_dualEquivClass (y : DualSpace n) : y ∈ dualEquivClass XHat y := rfl
theorem nonempty_dualEquivClass (y : DualSpace n) : (dualEquivClass XHat y).Nonempty := ⟨y, rfl⟩
end DualEquivDefs
section DualEquivLemmas
variable {n : ℕ} {XHat : Matrix (Fin n) (Fin n) ℝ}
@[simp, grind =] theorem dualEquiv_iff_primalFromDual_eq {y y' : DualSpace n} :
    dualEquiv XHat y y' ↔ primalFromDual XHat y = primalFromDual XHat y' := by
  rw [dualEquiv_def, ← toVec_injective.eq_iff, toVec_primalFromDual, toVec_primalFromDual]
@[symm] theorem dualEquiv_symm {y y' : DualSpace n} (h : dualEquiv XHat y y') :
    dualEquiv XHat y' y := h.symm
@[trans] theorem dualEquiv_trans {y₁ y₂ y₃ : DualSpace n} (h₁₂ : dualEquiv XHat y₁ y₂)
    (h₂₃ : dualEquiv XHat y₂ y₃) : dualEquiv XHat y₁ y₃ := h₁₂.trans h₂₃
/-- Equivalent dual vectors evaluate to the same nonsmooth dual residual $F(y) = F(y')$. -/
theorem dualResidual_eq_of_dualEquiv {y y' : DualSpace n} (h : dualEquiv XHat y y') :
    dualResidual XHat y = dualResidual XHat y' := by rw [dualResidual_def, dualResidual_def, h]
@[simp, grind =] theorem mem_dualEquivClass_iff {y y' : DualSpace n} :
    y' ∈ dualEquivClass XHat y ↔ primalFromDual XHat y = primalFromDual XHat y' :=
  dualEquiv_iff_primalFromDual_eq
/-- Two dual equivalence classes $[y]$ and $[y']$ coincide if and only if $y \sim y'$. -/
theorem dualEquivClass_eq_iff {y y' : DualSpace n} :
    dualEquivClass XHat y = dualEquivClass XHat y' ↔ dualEquiv XHat y y' :=
  ⟨fun h ↦ (Set.ext_iff.mp h y').mpr (self_mem_dualEquivClass XHat y'), fun h ↦ Set.ext fun _ ↦
    ⟨dualEquiv_trans (dualEquiv_symm h), dualEquiv_trans h⟩⟩
end DualEquivLemmas

/-! ### Section 2: Polar Cone, Repaired Polyhedral Characterization, and Extreme Points -/

section PolarCone
/-- Nonnegative orthant $\{x \in \mathrm{PrimalSpace}\, n \mid x \ge 0\}$. -/
def nonnegOrthant (n : ℕ) : Set (PrimalSpace n) := {x | ∀ p, 0 ≤ x p}
theorem nonnegOrthant_def (n : ℕ) : nonnegOrthant n = {x | ∀ p, 0 ≤ x p} := rfl
@[simp, grind =] theorem mem_nonnegOrthant_iff {n : ℕ} {x : PrimalSpace n} :
    x ∈ nonnegOrthant n ↔ ∀ p, 0 ≤ x p := Iff.rfl
theorem posPartVec_mem_nonnegOrthant {n : ℕ} (v : PrimalSpace n) :
    posPartVec v ∈ nonnegOrthant n := posPartVec_nonneg v
/-- Nonnegative polar cone $(C - w)^+ = \{v \in E \mid \forall c \in C,\ 0 \le \langle c - w, v
\rangle\}$ of $C \subseteq E$ at $w \in E$. -/
def nonnegPolarCone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (w : E) : Set E := {v | ∀ c ∈ C, 0 ≤ ⟪c - w, v⟫}
theorem nonnegPolarCone_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (w : E) : nonnegPolarCone C w = {v | ∀ c ∈ C, 0 ≤ ⟪c - w, v⟫} := rfl
@[simp, grind =] theorem mem_nonnegPolarCone_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} {w v : E} :
    v ∈ nonnegPolarCone C w ↔ ∀ c ∈ C, 0 ≤ ⟪c - w, v⟫ := Iff.rfl
end PolarCone

section PolyhedralCharacterization
private lemma finTwo_dualRow_mkDual (c : Fin 2 → ℝ) (r : Fin 1 → ℝ) :
    dualRow (mkDual c r) 0 = r 0 ∧ dualRow (mkDual c r) 1 = 0 :=
  ⟨by rw [dualRow_mkDual_of_lt c r (by decide)]; rfl, dualRow_last (mkDual c r)⟩
private lemma finTwo_mat_ext {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := Matrix.ext <| Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨h00, h01⟩, Fin.forall_fin_two.mpr ⟨h10, h11⟩⟩
/-- **`Fin 2` counterexample refuting the flipped-sign right-hand side in the linear system.** -/
theorem erratum_y_poly_item2_counterexample_finTwo :
    let XHat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), -1], ![-1, 2]]
    let yTilde : DualSpace 2 := mkDual ![-1, 0] ![0]; let y : DualSpace 2 := yTilde
    let xTilde : PrimalSpace 2 := posPartVec (toVec XHat + (constraintOp 2).adjoint yTilde)
    y ∈ dualEquivClass XHat yTilde ∧
      (0 < xTilde (0, 0) ∧ ((constraintOp 2).adjoint y) (0, 0) ≠ (toVec XHat - xTilde) (0, 0)) ∧
      (xTilde (0, 1) = 0 ∧
        ¬ (((constraintOp 2).adjoint y) (0, 1) ≤ (toVec XHat - xTilde) (0, 1))) := by
  intro XHat yTilde y xTilde; have hr0 := (finTwo_dualRow_mkDual ![-1, 0] ![0]).1
  have hadj00 : ((constraintOp 2).adjoint yTilde) (0, 0) = -1 := by
    rw [constraintOp_adjoint_apply, hr0]; norm_num [yTilde]
  have hadj01 : ((constraintOp 2).adjoint yTilde) (0, 1) = 0 := by
    rw [constraintOp_adjoint_apply, hr0]; norm_num [yTilde]
  have hx00 : xTilde (0, 0) = 1 := by
    dsimp only [xTilde]; rw [posPartVec_apply, PiLp.add_apply, toVec_apply, hadj00]; norm_num [XHat]
  have hx01 : xTilde (0, 1) = 0 := by
    dsimp only [xTilde]; rw [posPartVec_apply, PiLp.add_apply, toVec_apply, hadj01]; norm_num [XHat]
  refine ⟨self_mem_dualEquivClass XHat yTilde, ⟨by linarith, ?_⟩, ⟨hx01, ?_⟩⟩ <;>
    [ (dsimp only [y]; rw [hadj00, PiLp.sub_apply, toVec_apply, hx00]; norm_num [XHat]);
      (dsimp only [y]; rw [hadj01, PiLp.sub_apply, toVec_apply, hx01]; norm_num [XHat]) ]
variable {n : ℕ} (XHat : Matrix (Fin n) (Fin n) ℝ) (yTilde y : DualSpace n)
/-- **Matrix-entry linear characterization of `dualEquivClass`.** -/
theorem mem_dualEquivClass_iff_dualMatrix : y ∈ dualEquivClass XHat yTilde ↔
    (∀ i j, 0 < primalFromDual XHat yTilde i j →
      dualMatrix XHat y i j = primalFromDual XHat yTilde i j) ∧
    (∀ i j, primalFromDual XHat yTilde i j = 0 → dualMatrix XHat y i j ≤ 0) := by
  rw [mem_dualEquivClass_iff, ← Matrix.ext_iff]
  refine ⟨fun h ↦ ⟨fun i j hp ↦ ?_, fun i j hz ↦ ?_⟩, fun ⟨heq, hle⟩ i j ↦ ?_⟩
  · have hij := (h i j).symm; rw [primalFromDual_apply, ← dualMatrix_apply] at hij
    exact max_eq_left (by by_contra h0; rw [max_eq_right (le_of_not_ge h0)] at hij; linarith) ▸ hij
  · have hij := (h i j).symm; rw [primalFromDual_apply, ← dualMatrix_apply, hz] at hij
    linarith [le_max_left (dualMatrix XHat y i j) 0]
  · rw [primalFromDual_apply (y := y), ← dualMatrix_apply]
    rcases (primalFromDual_nonneg XHat yTilde i j).eq_or_lt with hz | hp <;>
      [ (rw [← hz]; exact (max_eq_right (hle i j hz.symm)).symm);
        rw [heq i j hp, max_eq_left hp.le] ]
/-- **Repaired linear equality and inequality characterization of `dualEquivClass`.** -/
theorem mem_dualEquivClass_iff_linear_constraints : y ∈ dualEquivClass XHat yTilde ↔
    (∀ p, 0 < posPartVec (toVec XHat + (constraintOp n).adjoint yTilde) p →
      ((constraintOp n).adjoint y) p =
        (posPartVec (toVec XHat + (constraintOp n).adjoint yTilde) - toVec XHat) p) ∧
    (∀ p, posPartVec (toVec XHat + (constraintOp n).adjoint yTilde) p = 0 →
      ((constraintOp n).adjoint y) p ≤
        (posPartVec (toVec XHat + (constraintOp n).adjoint yTilde) - toVec XHat) p) := by
  rw [mem_dualEquivClass_iff_dualMatrix, Prod.forall, Prod.forall]
  have hx (i j : Fin n) : posPartVec (toVec XHat + (constraintOp n).adjoint yTilde) (i, j) =
      primalFromDual XHat yTilde i j := by rw [← toVec_primalFromDual, toVec_apply]
  have hy (i j : Fin n) : ((constraintOp n).adjoint y) (i, j) = dualMatrix XHat y i j - XHat i j :=
    by rw [dualMatrix_apply, constraintOp_adjoint_apply]; ring
  simp only [hx, hy, PiLp.sub_apply, toVec_apply]
  refine and_congr (forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ sub_left_inj.symm)
    (forall₂_congr fun _ _ ↦ imp_congr_right fun h0 ↦ ?_)
  rw [h0]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- **Nonnegative polar-cone characterization of `dualEquivClass`.** -/
theorem mem_dualEquivClass_iff_nonnegPolarCone : y ∈ dualEquivClass XHat yTilde ↔
    posPartVec (toVec XHat + (constraintOp n).adjoint yTilde) - toVec XHat -
      (constraintOp n).adjoint y ∈ nonnegPolarCone (nonnegOrthant n)
        (posPartVec (toVec XHat + (constraintOp n).adjoint yTilde)) := by
  rw [mem_dualEquivClass_iff_linear_constraints, mem_nonnegPolarCone_iff]
  set xTilde := posPartVec (toVec XHat + (constraintOp n).adjoint yTilde)
  set u : PrimalSpace n := xTilde - toVec XHat - (constraintOp n).adjoint y
  have hu (p : Fin n × Fin n) : u p = (xTilde - toVec XHat) p - ((constraintOp n).adjoint y) p :=
    by simp [u]
  have hx_nn : ∀ p, 0 ≤ xTilde p := posPartVec_nonneg _
  have hu_nn_of (hpolar : ∀ c ∈ nonnegOrthant n, 0 ≤ ⟪c - xTilde, u⟫) (p : Fin n × Fin n) :
      0 ≤ u p := by
    have hmem : xTilde + EuclideanSpace.single p 1 ∈ nonnegOrthant n := fun q ↦ by
      simp only [PiLp.add_apply, PiLp.single_apply]; split_ifs <;> linarith [hx_nn q]
    simpa only [add_sub_cancel_left, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
      using hpolar _ hmem
  refine ⟨fun ⟨heq, hle⟩ c hc ↦ ?_, fun hpolar ↦ ⟨fun p hp ↦ ?_, fun p _ ↦ ?_⟩⟩
  · rw [PiLp.inner_apply]; refine Finset.sum_nonneg fun p _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    rcases (hx_nn p).eq_or_lt with hp0 | hp_pos
    · exact mul_nonneg (by rw [hu]; linarith [hle p hp0.symm]) (by rw [← hp0, sub_zero]; exact hc p)
    · rw [show u p = 0 by rw [hu, heq p hp_pos, sub_self], zero_mul]
  · have h0 := hpolar 0 fun _ ↦ le_rfl; rw [zero_sub, inner_neg_left, PiLp.inner_apply] at h0
    have hsum0 : ∑ q : Fin n × Fin n, u q * xTilde q = 0 := le_antisymm
      (by simpa only [RCLike.inner_apply, conj_trivial] using neg_nonneg.mp h0)
      (Finset.sum_nonneg fun q _ ↦ mul_nonneg (hu_nn_of hpolar q) (hx_nn q))
    have hmul0 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦
      mul_nonneg (hu_nn_of hpolar q) (hx_nn q)).mp hsum0 p (Finset.mem_univ p)
    have hup0 : u p = 0 := (mul_eq_zero.mp hmul0).resolve_right hp.ne'; rw [hu] at hup0; linarith
  · have := hu_nn_of hpolar p; rw [hu] at this; linarith
/-- **Metric-projection optimality characterization of `dualEquivClass`.** -/
theorem mem_dualEquivClass_iff_norm_le : y ∈ dualEquivClass XHat yTilde ↔
    posPartVec (toVec XHat + (constraintOp n).adjoint yTilde) ∈ nonnegOrthant n ∧
      ∀ x ∈ nonnegOrthant n,
        ‖posPartVec (toVec XHat + (constraintOp n).adjoint yTilde) - toVec XHat -
          (constraintOp n).adjoint y‖ ≤ ‖x - toVec XHat - (constraintOp n).adjoint y‖ := by
  set xTilde := posPartVec (toVec XHat + (constraintOp n).adjoint yTilde)
  set p := posPartVec (toVec XHat + (constraintOp n).adjoint y)
  have hpythag {x : PrimalSpace n} (hx : x ∈ nonnegOrthant n) :
      ‖x - p‖ ^ 2 + ‖p - toVec XHat - (constraintOp n).adjoint y‖ ^ 2 ≤
        ‖x - toVec XHat - (constraintOp n).adjoint y‖ ^ 2 := by
    have hvi := (mem_dualEquivClass_iff_nonnegPolarCone XHat y y).mp
      (self_mem_dualEquivClass XHat y) x hx
    rw [show x - toVec XHat - (constraintOp n).adjoint y =
        (x - p) + (p - toVec XHat - (constraintOp n).adjoint y) by abel, norm_add_sq_real]; linarith
  refine ⟨fun hy ↦ ?_, fun ⟨hxTilde, hmin⟩ ↦ ?_⟩
  · have heq : xTilde = p := hy; rw [heq]; exact ⟨posPartVec_mem_nonnegOrthant _, fun x hx ↦
      le_of_sq_le_sq (by linarith [hpythag hx, sq_nonneg ‖x - p‖]) (norm_nonneg _)⟩
  · have hle := pow_le_pow_left₀ (norm_nonneg _) (hmin p (posPartVec_mem_nonnegOrthant _)) 2
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith [hpythag hxTilde]) (sq_nonneg _))))
/-- **Four-way `List.TFAE` equivalence for dual equivalence class membership.** -/
theorem mem_dualEquivClass_tfae :
    let xTilde := posPartVec (toVec XHat + (constraintOp n).adjoint yTilde)
    [y ∈ dualEquivClass XHat yTilde,
      (∀ p, 0 < xTilde p → ((constraintOp n).adjoint y) p = (xTilde - toVec XHat) p) ∧
        (∀ p, xTilde p = 0 → ((constraintOp n).adjoint y) p ≤ (xTilde - toVec XHat) p),
      xTilde - toVec XHat - (constraintOp n).adjoint y ∈ nonnegPolarCone (nonnegOrthant n) xTilde,
      xTilde ∈ nonnegOrthant n ∧ ∀ x ∈ nonnegOrthant n,
        ‖xTilde - toVec XHat - (constraintOp n).adjoint y‖ ≤
          ‖x - toVec XHat - (constraintOp n).adjoint y‖].TFAE := by
  intro xTilde; refine List.tfae_of_forall (b := y ∈ dualEquivClass XHat yTilde) fun P hP ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl <;>
    [exact Iff.rfl; exact (mem_dualEquivClass_iff_linear_constraints XHat yTilde y).symm;
      exact (mem_dualEquivClass_iff_nonnegPolarCone XHat yTilde y).symm;
      exact (mem_dualEquivClass_iff_norm_le XHat yTilde y).symm]
end PolyhedralCharacterization

section HalfspaceAndExtreme
/-- Index type `(Fin n × Fin n) ⊕ (Fin n × Fin n)` for the half-space presentation of `[yTilde]`. -/
abbrev equivHalfspaceIdx (n : ℕ) : Type := (Fin n × Fin n) ⊕ (Fin n × Fin n)
variable {n : ℕ} (XHat : Matrix (Fin n) (Fin n) ℝ) (yTilde : DualSpace n)

/-- Half-space normal vectors cutting out `dualEquivClass XHat yTilde`. -/
noncomputable def equivHalfspaceNormal : equivHalfspaceIdx n → DualSpace n
  | .inl p => by
      classical exact if 0 < posPartVec (toVec XHat + (constraintOp n).adjoint yTilde) p then
        -(constraintOp n) (EuclideanSpace.single p 1) else 0
  | .inr p => (constraintOp n) (EuclideanSpace.single p 1)
/-- Half-space right-hand sides cutting out `dualEquivClass XHat yTilde`. -/
noncomputable def equivHalfspaceRhs : equivHalfspaceIdx n → ℝ
  | .inl p => by
      classical exact if 0 < posPartVec (toVec XHat + (constraintOp n).adjoint yTilde) p then
        -(posPartVec (toVec XHat + (constraintOp n).adjoint yTilde) - toVec XHat) p else 0
  | .inr p => (posPartVec (toVec XHat + (constraintOp n).adjoint yTilde) - toVec XHat) p
section HalfspaceAPI
variable (p : Fin n × Fin n)
theorem equivHalfspaceNormal_def (idx : equivHalfspaceIdx n) :
    equivHalfspaceNormal XHat yTilde idx = match idx with
      | .inl q => by
          classical exact if 0 < posPartVec (toVec XHat + (constraintOp n).adjoint yTilde) q then
            -(constraintOp n) (EuclideanSpace.single q 1) else 0
      | .inr q => (constraintOp n) (EuclideanSpace.single q 1) := by cases idx <;> rfl
theorem equivHalfspaceRhs_def (idx : equivHalfspaceIdx n) :
    equivHalfspaceRhs XHat yTilde idx = match idx with
      | .inl q => by
          classical exact if 0 < posPartVec (toVec XHat + (constraintOp n).adjoint yTilde) q then
            -(posPartVec (toVec XHat + (constraintOp n).adjoint yTilde) - toVec XHat) q else 0
      | .inr q => (posPartVec (toVec XHat + (constraintOp n).adjoint yTilde) - toVec XHat) q := by
  cases idx <;> rfl
@[simp, grind =] theorem equivHalfspaceNormal_inr :
    equivHalfspaceNormal XHat yTilde (.inr p) = (constraintOp n) (EuclideanSpace.single p 1) := rfl
@[simp, grind =] theorem equivHalfspaceRhs_inr : equivHalfspaceRhs XHat yTilde (.inr p) =
    (posPartVec (toVec XHat + (constraintOp n).adjoint yTilde) - toVec XHat) p := rfl
theorem equivHalfspaceNormal_inl_of_pos
    (hp : 0 < posPartVec (toVec XHat + (constraintOp n).adjoint yTilde) p) :
    equivHalfspaceNormal XHat yTilde (.inl p) = -(constraintOp n) (EuclideanSpace.single p 1) :=
  ite_eq_left hp
theorem equivHalfspaceNormal_inl_of_not_pos
    (hp : ¬ 0 < posPartVec (toVec XHat + (constraintOp n).adjoint yTilde) p) :
    equivHalfspaceNormal XHat yTilde (.inl p) = 0 := ite_eq_right hp
theorem equivHalfspaceRhs_inl_of_pos
    (hp : 0 < posPartVec (toVec XHat + (constraintOp n).adjoint yTilde) p) :
    equivHalfspaceRhs XHat yTilde (.inl p) =
      -(posPartVec (toVec XHat + (constraintOp n).adjoint yTilde) - toVec XHat) p := ite_eq_left hp
theorem equivHalfspaceRhs_inl_of_not_pos
    (hp : ¬ 0 < posPartVec (toVec XHat + (constraintOp n).adjoint yTilde) p) :
    equivHalfspaceRhs XHat yTilde (.inl p) = 0 := ite_eq_right hp
end HalfspaceAPI
private lemma inner_constraintOp_single_eq (p : Fin n × Fin n) (w : DualSpace n) :
    ⟪(constraintOp n) (EuclideanSpace.single p 1), w⟫ = ((constraintOp n).adjoint w) p := by
  rw [← ContinuousLinearMap.adjoint_inner_right, EuclideanSpace.inner_single_left]; simp
/-- **Explicit half-space intersection representation of `dualEquivClass`.** -/
theorem dualEquivClass_eq_halfspaceInter : dualEquivClass XHat yTilde =
    {y | ∀ idx : equivHalfspaceIdx n,
      ⟪equivHalfspaceNormal XHat yTilde idx, y⟫ ≤ equivHalfspaceRhs XHat yTilde idx} := by
  ext y; rw [Set.mem_ofPred_eq]; change y ∈ dualEquivClass XHat yTilde ↔ _
  rw [mem_dualEquivClass_iff_linear_constraints]
  set xTilde := posPartVec (toVec XHat + (constraintOp n).adjoint yTilde)
  refine ⟨fun ⟨heq, hle⟩ idx ↦ ?_, fun h ↦ ⟨fun p hp ↦ ?_, fun p _ ↦ ?_⟩⟩
  · rcases idx with p | p
    · by_cases hp : 0 < xTilde p
      · rw [equivHalfspaceNormal_inl_of_pos XHat yTilde p hp,
          equivHalfspaceRhs_inl_of_pos XHat yTilde p hp, inner_neg_left,
          inner_constraintOp_single_eq, heq p hp]
      · rw [equivHalfspaceNormal_inl_of_not_pos XHat yTilde p hp,
          equivHalfspaceRhs_inl_of_not_pos XHat yTilde p hp, inner_zero_left]
    · rw [equivHalfspaceNormal_inr, equivHalfspaceRhs_inr, inner_constraintOp_single_eq]
      rcases (posPartVec_nonneg (toVec XHat + (constraintOp n).adjoint yTilde) p).eq_or_lt with
        hp0 | hp_pos <;> [exact hle p hp0.symm; exact (heq p hp_pos).le]
  · have h1 := h (.inl p); have h2 := h (.inr p)
    rw [equivHalfspaceNormal_inl_of_pos XHat yTilde p hp,
      equivHalfspaceRhs_inl_of_pos XHat yTilde p hp, inner_neg_left,
      inner_constraintOp_single_eq] at h1
    rw [equivHalfspaceNormal_inr, equivHalfspaceRhs_inr, inner_constraintOp_single_eq] at h2
    linarith
  · simpa only [equivHalfspaceNormal_inr, equivHalfspaceRhs_inr, inner_constraintOp_single_eq]
      using h (.inr p)
/-- Every dual equivalence class `[yTilde]` is a convex polyhedron in `DualSpace n`. -/
theorem isConvexPolyhedron_dualEquivClass :
    TauCeti.IsConvexPolyhedron (dualEquivClass XHat yTilde) :=
  dualEquivClass_eq_halfspaceInter XHat yTilde ▸ TauCeti.isConvexPolyhedron_halfspaceInter
    (equivHalfspaceNormal XHat yTilde) (equivHalfspaceRhs XHat yTilde)
theorem convex_dualEquivClass : Convex ℝ (dualEquivClass XHat yTilde) :=
  (isConvexPolyhedron_dualEquivClass XHat yTilde).convex
theorem isClosed_dualEquivClass : IsClosed (dualEquivClass XHat yTilde) :=
  (isConvexPolyhedron_dualEquivClass XHat yTilde).isClosed
/-- Presentation of `dualEquivClass XHat yTilde` as `TauCeti.polyhedron`. -/
theorem dualEquivClass_eq_polyhedron : dualEquivClass XHat yTilde = TauCeti.polyhedron
    (fun idx ↦ -(innerSL ℝ (equivHalfspaceNormal XHat yTilde idx)).toLinearMap)
    (-equivHalfspaceRhs XHat yTilde) := by rw [dualEquivClass_eq_halfspaceInter]; ext y; simp
end HalfspaceAndExtreme

section ExtremePoints
variable {n : ℕ} {XHat : Matrix (Fin n) (Fin n) ℝ} {yTilde y : DualSpace n}
/-- **Active-kernel extreme-point characterization of `dualEquivClass`.** -/
theorem mem_extremePoints_dualEquivClass_iff_ker :
    y ∈ Set.extremePoints ℝ (dualEquivClass XHat yTilde) ↔ y ∈ dualEquivClass XHat yTilde ∧
      ∀ w : DualSpace n,
        (∀ i j : Fin n, 0 ≤ dualMatrix XHat y i j → dualRow w i + dualCol w j = 0) → w = 0 := by
  set f : equivHalfspaceIdx n → Module.Dual ℝ (DualSpace n) :=
    fun idx ↦ -(innerSL ℝ (equivHalfspaceNormal XHat yTilde idx)).toLinearMap
  set c : equivHalfspaceIdx n → ℝ := -equivHalfspaceRhs XHat yTilde
  have hpoly : dualEquivClass XHat yTilde = TauCeti.polyhedron f c :=
    dualEquivClass_eq_polyhedron XHat yTilde
  rw [hpoly, TauCeti.mem_extremePoints_polyhedron_iff, ← hpoly]
  refine and_congr_right fun hy ↦ forall_congr' fun w ↦ imp_congr_left ?_
  have hxTilde_eq (i j : Fin n) : posPartVec (toVec XHat + (constraintOp n).adjoint yTilde) (i, j) =
      max (dualMatrix XHat y i j) 0 := by
    rw [← toVec_primalFromDual, toVec_apply, mem_dualEquivClass_iff.mp hy, primalFromDual_apply,
      dualMatrix_apply]
  refine ⟨fun hact i j hnn ↦ ?_, fun hnn idx hact ↦ ?_⟩
  · have hinr_act : .inr (i, j) ∈ TauCeti.activeSet f c y := by
      rw [TauCeti.mem_activeSet]
      dsimp only [f, c, LinearMap.neg_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        Pi.neg_apply]
      rw [neg_inj, equivHalfspaceNormal_inr, equivHalfspaceRhs_inr, inner_constraintOp_single_eq,
        PiLp.sub_apply, hxTilde_eq i j, max_eq_left hnn, dualMatrix_apply, toVec_apply,
        constraintOp_adjoint_apply]; dsimp only; ring
    simpa only [f, LinearMap.neg_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      equivHalfspaceNormal_inr, inner_constraintOp_single_eq, constraintOp_adjoint_apply,
      neg_eq_zero] using hact (.inr (i, j)) hinr_act
  · rw [TauCeti.mem_activeSet] at hact
    simp only [f, c, LinearMap.neg_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      Pi.neg_apply, neg_inj, neg_eq_zero] at hact ⊢
    rcases idx with ⟨i, j⟩ | ⟨i, j⟩
    · by_cases hp : 0 < posPartVec (toVec XHat + (constraintOp n).adjoint yTilde) (i, j)
      · rw [equivHalfspaceNormal_inl_of_pos XHat yTilde (i, j) hp, inner_neg_left,
          inner_constraintOp_single_eq, constraintOp_adjoint_apply, neg_eq_zero]
        exact hnn i j (by rw [hxTilde_eq i j] at hp; by_contra hlt
                          rw [max_eq_right (le_of_not_ge hlt)] at hp; exact lt_irrefl 0 hp)
      · rw [equivHalfspaceNormal_inl_of_not_pos XHat yTilde (i, j) hp, inner_zero_left]
    · rw [equivHalfspaceNormal_inr, equivHalfspaceRhs_inr, inner_constraintOp_single_eq,
        PiLp.sub_apply, hxTilde_eq i j, toVec_apply, constraintOp_adjoint_apply] at hact
      dsimp only at hact; have hdm_eq : dualMatrix XHat y i j = max (dualMatrix XHat y i j) 0 := by
        rw [dualMatrix_apply] at hact ⊢; linarith
      rw [equivHalfspaceNormal_inr, inner_constraintOp_single_eq, constraintOp_adjoint_apply]
      exact hnn i j (by rw [hdm_eq]; exact le_max_right _ _)
end ExtremePoints

/-! ### Section 3: Block Shifts, Connected-Component Polyhedron, and Uniqueness -/

section BlockShift
variable {n : ℕ}
/-- Block-shift vector $u(R, C) \in \mathrm{DualSpace}\, n$ with $-1$ on $C$ and $1$ on $R$. -/
def blockShiftVec (R C : Finset (Fin n)) : DualSpace n :=
  mkDual (fun j ↦ if j ∈ C then -1 else 0) (fun i ↦ if (⟨i.1, by omega⟩ : Fin n) ∈ R then 1 else 0)
theorem blockShiftVec_def (R C : Finset (Fin n)) : blockShiftVec R C =
    mkDual (fun j ↦ if j ∈ C then -1 else 0)
      (fun i ↦ if (⟨i.1, by omega⟩ : Fin n) ∈ R then 1 else 0) := rfl
@[simp, grind =] theorem blockShiftVec_apply_inl (R C : Finset (Fin n)) (j : Fin n) :
    blockShiftVec R C (.inl j) = if j ∈ C then -1 else 0 := rfl
@[simp, grind =] theorem blockShiftVec_apply_inr (R C : Finset (Fin n)) (i : Fin (n - 1)) :
    blockShiftVec R C (.inr i) = if (⟨i.1, by omega⟩ : Fin n) ∈ R then 1 else 0 := rfl
@[simp, grind =] theorem dualCol_blockShiftVec (R C : Finset (Fin n)) (j : Fin n) :
    dualCol (blockShiftVec R C) j = if j ∈ C then -1 else 0 := rfl
@[simp, grind =] theorem dualRow_blockShiftVec_of_lt (R C : Finset (Fin n)) {i : Fin n}
    (h : i.1 < n - 1) : dualRow (blockShiftVec R C) i = if i ∈ R then 1 else 0 :=
  dualRow_mkDual_of_lt _ _ h
/-- When $n - 1 \notin R$, `dualRow (blockShiftVec R C)` equals the indicator of $R$ on `Fin n`. -/
theorem dualRow_blockShiftVec_of_last_notMem [NeZero n] {R C : Finset (Fin n)}
    (hlast : ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ ∉ R) (i : Fin n) :
    dualRow (blockShiftVec R C) i = if i ∈ R then 1 else 0 := by
  by_cases hi : i.1 < n - 1
  · exact dualRow_blockShiftVec_of_lt R C hi
  · rw [show i = ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ from
      Fin.ext (by have := i.2; dsimp only; omega), dualRow_last, ite_eq_right hlast]
/-- Euclidean norm bound $\|u(R, C)\| \le \sqrt{|R| + |C|}$ on a block-shift vector. -/
theorem norm_blockShiftVec_le (R C : Finset (Fin n)) :
    ‖blockShiftVec R C‖ ≤ Real.sqrt (R.card + C.card) := by
  rw [EuclideanSpace.norm_eq, Fintype.sum_sum_type]; refine Real.sqrt_le_sqrt ?_
  have hcol : ∑ j : Fin n, ‖blockShiftVec R C (.inl j)‖ ^ 2 = (C.card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_subset (Finset.subset_univ C)]
    · exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
    · exact fun j _ hj ↦ by simp [hj]
  let S : Finset (Fin (n - 1)) := Finset.univ.filter fun i ↦ (⟨i.1, by omega⟩ : Fin n) ∈ R
  have hS_le : S.card ≤ R.card := Finset.card_le_card_of_injOn (fun i ↦ (⟨i.1, by omega⟩ : Fin n))
    (fun i hi ↦ (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
  have hrow : ∑ i : Fin (n - 1), ‖blockShiftVec R C (.inr i)‖ ^ 2 = (S.card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_subset (Finset.subset_univ S)]
    · exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    · exact fun i _ hi ↦ by
        have hnot : (⟨i.1, by omega⟩ : Fin n) ∉ R := fun h ↦
          hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩); simp [hnot]
  have : (S.card : ℝ) ≤ R.card := Nat.cast_le.mpr hS_le; linarith
/-- **Block-shift formula for `dualMatrix`.** -/
theorem dualMatrix_add_smul_blockShiftVec [NeZero n] (XHat : Matrix (Fin n) (Fin n) ℝ)
    (y : DualSpace n) (t : ℝ) {R C : Finset (Fin n)}
    (hlast : ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ ∉ R) (i j : Fin n) :
    dualMatrix XHat (y + t • blockShiftVec R C) i j =
      dualMatrix XHat y i j + t * ((if i ∈ R then 1 else 0) - (if j ∈ C then 1 else 0)) := by
  rw [dualMatrix_apply, dualMatrix_apply, dualRow_add, dualCol_add, dualRow_smul, dualCol_smul,
    dualRow_blockShiftVec_of_last_notMem hlast i, dualCol_blockShiftVec,
    show (if j ∈ C then (-1 : ℝ) else 0) = -(if j ∈ C then (1 : ℝ) else 0) by
      split_ifs <;> norm_num]; ring
end BlockShift

section ConnectedComponentDefs
variable {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
/-- Row index finset $R_K$ of a connected component $K$ of `X.supportGraph`. -/
noncomputable def compRows (K : X.supportGraph.ConnectedComponent) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i ↦ X.supportGraph.connectedComponentMk (.inl i) = K
/-- Column index finset $C_K$ of a connected component $K$ of `X.supportGraph`. -/
noncomputable def compCols (K : X.supportGraph.ConnectedComponent) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun j ↦ X.supportGraph.connectedComponentMk (.inr j) = K
theorem compRows_def (K : X.supportGraph.ConnectedComponent) : compRows X K = by
  classical exact Finset.univ.filter fun i ↦ X.supportGraph.connectedComponentMk (.inl i) = K := rfl
theorem compCols_def (K : X.supportGraph.ConnectedComponent) : compCols X K = by
  classical exact Finset.univ.filter fun j ↦ X.supportGraph.connectedComponentMk (.inr j) = K := rfl
/-- Connected component of `X.supportGraph` containing the dropped last row $n - 1$. -/
def lastComp [NeZero n] : X.supportGraph.ConnectedComponent :=
  X.supportGraph.connectedComponentMk (.inl ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩)
theorem lastComp_def [NeZero n] : lastComp X = X.supportGraph.connectedComponentMk
    (.inl ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩) := rfl
/-- Linear shift operator $U$ mapping component weights $\lambda$ to $\sum_K \lambda_K u(R_K, C_K)$.
-/
noncomputable def compShiftOp : (X.supportGraph.ConnectedComponent → ℝ) →ₗ[ℝ] DualSpace n := by
  classical
  let _ : Fintype X.supportGraph.ConnectedComponent := Fintype.ofFinite _
  exact { toFun := fun lam ↦ ∑ K, lam K • blockShiftVec (compRows X K) (compCols X K)
          map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
theorem compShiftOp_def (lam : X.supportGraph.ConnectedComponent → ℝ) : compShiftOp X lam = by
  classical
  let _ := Fintype.ofFinite X.supportGraph.ConnectedComponent
  exact ∑ K, lam K • blockShiftVec (compRows X K) (compCols X K) := rfl
theorem compShiftOp_eq_sum [Fintype X.supportGraph.ConnectedComponent]
    (lam : X.supportGraph.ConnectedComponent → ℝ) :
    compShiftOp X lam = ∑ K, lam K • blockShiftVec (compRows X K) (compCols X K) := by
  rw [compShiftOp_def]; congr!
end ConnectedComponentDefs
section ConnectedComponentPolyhedron
variable {n : ℕ}
@[simp, grind =] theorem mem_compRows_iff {X : Matrix (Fin n) (Fin n) ℝ}
    {K : X.supportGraph.ConnectedComponent} {i : Fin n} :
    i ∈ compRows X K ↔ X.supportGraph.connectedComponentMk (.inl i) = K := by
  rw [compRows_def]; classical simp
@[simp, grind =] theorem mem_compCols_iff {X : Matrix (Fin n) (Fin n) ℝ}
    {K : X.supportGraph.ConnectedComponent} {j : Fin n} :
    j ∈ compCols X K ↔ X.supportGraph.connectedComponentMk (.inr j) = K := by
  rw [compCols_def]; classical simp
theorem last_mem_compRows_lastComp [NeZero n] (X : Matrix (Fin n) (Fin n) ℝ) :
    ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ ∈ compRows X (lastComp X) := by
  rw [mem_compRows_iff, lastComp_def]
theorem last_notMem_compRows_of_ne_lastComp [NeZero n] {X : Matrix (Fin n) (Fin n) ℝ}
    {K : X.supportGraph.ConnectedComponent} (hK : K ≠ lastComp X) :
    ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ ∉ compRows X K := by
  rw [mem_compRows_iff, ← lastComp_def]; exact Ne.symm hK
/-- Off-diagonal vanishing: $X_{ij} = 0$ for $i \in R_{K_1}$ and $j \in C_{K_2}$ ($K_1 \ne K_2$). -/
theorem entry_eq_zero_of_mem_compRows_of_mem_compCols_ne {X : Matrix (Fin n) (Fin n) ℝ}
    {K₁ K₂ : X.supportGraph.ConnectedComponent} (hne : K₁ ≠ K₂)
    {i j : Fin n} (hi : i ∈ compRows X K₁) (hj : j ∈ compCols X K₂) : X i j = 0 := by
  by_contra hnz; have heq := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
    ((supportGraph_adj_inl_inr X i j).mpr hnz)
  rw [mem_compRows_iff.mp hi, mem_compCols_iff.mp hj] at heq; exact hne heq
@[simp, grind =] theorem dualCol_compShiftOp (X : Matrix (Fin n) (Fin n) ℝ)
    (lam : X.supportGraph.ConnectedComponent → ℝ) (j : Fin n) :
    dualCol (compShiftOp X lam) j = -lam (X.supportGraph.connectedComponentMk (.inr j)) := by
  classical
  let _ := Fintype.ofFinite X.supportGraph.ConnectedComponent
  have hsum : dualCol (∑ K, lam K • blockShiftVec (compRows X K) (compCols X K)) j =
      ∑ K, dualCol (lam K • blockShiftVec (compRows X K) (compCols X K)) j :=
    map_sum (EuclideanSpace.proj (.inl j) : DualSpace n →L[ℝ] ℝ) _ Finset.univ
  rw [compShiftOp_eq_sum, hsum, Finset.sum_congr rfl fun K _ ↦ show
    dualCol (lam K • blockShiftVec (compRows X K) (compCols X K)) j =
      if X.supportGraph.connectedComponentMk (.inr j) = K then -lam K else 0 by
      simp only [dualCol_smul, dualCol_blockShiftVec, mem_compCols_iff]; split_ifs <;> ring,
    Finset.sum_ite_eq]; simp
/-- When $\lambda_{K_{\mathrm{last}}} = 0$, `dualRow (compShiftOp X lam) i` equals
$\lambda([.{\mathrm{inl}}\, i])$. -/
theorem dualRow_compShiftOp_of_lastComp_eq_zero [NeZero n] (X : Matrix (Fin n) (Fin n) ℝ)
    {lam : X.supportGraph.ConnectedComponent → ℝ} (hlast : lam (lastComp X) = 0) (i : Fin n) :
    dualRow (compShiftOp X lam) i = lam (X.supportGraph.connectedComponentMk (.inl i)) := by
  by_cases hi : i.1 < n - 1
  · classical
    let _ := Fintype.ofFinite X.supportGraph.ConnectedComponent
    have hsum : (∑ K, lam K • blockShiftVec (compRows X K) (compCols X K)) (.inr ⟨i.1, hi⟩) =
        ∑ K, (lam K • blockShiftVec (compRows X K) (compCols X K)) (.inr ⟨i.1, hi⟩) :=
      map_sum (EuclideanSpace.proj (.inr ⟨i.1, hi⟩) : DualSpace n →L[ℝ] ℝ) _ Finset.univ
    rw [compShiftOp_eq_sum, dualRow_of_lt _ hi, hsum, Finset.sum_congr rfl fun K _ ↦ show
      (lam K • blockShiftVec (compRows X K) (compCols X K)) (.inr ⟨i.1, hi⟩) =
        if X.supportGraph.connectedComponentMk (.inl i) = K then lam K else 0 by
        rw [← dualRow_of_lt _ hi, dualRow_smul, dualRow_blockShiftVec_of_lt _ _ hi]
        simp only [mem_compRows_iff]; split_ifs <;> ring, Finset.sum_ite_eq]; simp
  · rw [show i = ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ from
      Fin.ext (by have := i.2; dsimp only; omega), dualRow_last, ← lastComp_def, hlast]
/-- Entrywise formula for `dualMatrix` under `compShiftOp X lam` when $\lambda_{K_{\mathrm{last}}}
= 0$. -/
theorem dualMatrix_add_compShiftOp [NeZero n] (XHat X : Matrix (Fin n) (Fin n) ℝ) (y : DualSpace n)
    {lam : X.supportGraph.ConnectedComponent → ℝ} (hlast : lam (lastComp X) = 0) (i j : Fin n) :
    dualMatrix XHat (y + compShiftOp X lam) i j = dualMatrix XHat y i j +
      lam (X.supportGraph.connectedComponentMk (.inl i)) -
        lam (X.supportGraph.connectedComponentMk (.inr j)) := by
  rw [dualMatrix_apply, dualMatrix_apply, dualRow_add, dualCol_add,
    dualRow_compShiftOp_of_lastComp_eq_zero X hlast i, dualCol_compShiftOp]; ring
private def dualDiffVertexVal (d : DualSpace n) : Fin n ⊕ Fin n → ℝ
  | .inl i => dualRow d i | .inr j => -dualCol d j
private lemma dualDiffVertexVal_eq_of_walk {X : Matrix (Fin n) (Fin n) ℝ} {d : DualSpace n}
    (hzero : ∀ i j : Fin n, X i j ≠ 0 → dualRow d i + dualCol d j = 0)
    {u v : Fin n ⊕ Fin n} (w : X.supportGraph.Walk u v) :
    dualDiffVertexVal d u = dualDiffVertexVal d v := by
  induction w with
  | nil => rfl
  | @cons a b _ hadj _ ih =>
    refine Eq.trans ?_ ih; rcases a with i | j <;> rcases b with i' | j'
    · exact False.elim (supportGraph_not_adj_inl_inl X i i' hadj)
    · have := hzero i j' ((supportGraph_adj_inl_inr X i j').mp hadj)
      dsimp only [dualDiffVertexVal]; linarith
    · have := hzero i' j ((supportGraph_adj_inr_inl X j i').mp hadj)
      dsimp only [dualDiffVertexVal]; linarith
    · exact False.elim (supportGraph_not_adj_inr_inr X j j' hadj)
section EquivShiftLemmas
variable {XHat : Matrix (Fin n) (Fin n) ℝ} {y yTilde : DualSpace n}
private lemma dualRow_add_dualCol_sub_eq_zero_of_dualEquiv (heq : dualEquiv XHat y yTilde)
    {i j : Fin n} (hne : primalFromDual XHat y i j ≠ 0) :
    dualRow (yTilde - y) i + dualCol (yTilde - y) j = 0 := by
  have hpos := lt_of_le_of_ne (primalFromDual_nonneg XHat y i j) hne.symm
  have h1 := (mem_dualEquivClass_iff_dualMatrix XHat y yTilde).mp heq |>.1 i j hpos
  have h2 := (mem_dualEquivClass_iff_dualMatrix XHat y y).mp (self_mem_dualEquivClass XHat y) |>.1
    i j hpos
  rw [dualMatrix_apply] at h1 h2; rw [dualRow_sub, dualCol_sub]; linarith
/-- **Component-shift decomposition of equivalent dual vectors.** -/
theorem exists_compShiftOp_of_dualEquiv [NeZero n] (heq : dualEquiv XHat y yTilde) :
    ∃ lam : (primalFromDual XHat y).supportGraph.ConnectedComponent → ℝ,
      lam (lastComp (primalFromDual XHat y)) = 0 ∧
      yTilde = y + compShiftOp (primalFromDual XHat y) lam := by
  set X := primalFromDual XHat y
  let lam : X.supportGraph.ConnectedComponent → ℝ :=
    SimpleGraph.ConnectedComponent.lift (dualDiffVertexVal (yTilde - y)) fun _ _ p _ ↦
      dualDiffVertexVal_eq_of_walk
        (fun _ _ hne ↦ dualRow_add_dualCol_sub_eq_zero_of_dualEquiv heq hne) p
  have hlam_last : lam (lastComp X) = 0 := by
    dsimp only [lam]; rw [lastComp_def, SimpleGraph.ConnectedComponent.lift_mk]
    exact dualRow_last (yTilde - y)
  refine ⟨lam, hlam_last, dualSpace_ext (fun j ↦ ?_) (fun i ↦ ?_)⟩
  · rw [dualCol_add, dualCol_compShiftOp]
    have hj : lam (X.supportGraph.connectedComponentMk (.inr j)) = -dualCol (yTilde - y) j := rfl
    rw [hj, dualCol_sub]; ring
  · rw [dualRow_add, dualRow_compShiftOp_of_lastComp_eq_zero X hlam_last i]
    have hi : lam (X.supportGraph.connectedComponentMk (.inl i)) = dualRow (yTilde - y) i := rfl
    rw [hi, dualRow_sub]; ring
/-- **Span membership in the non-last columns of $U$ for equivalent dual vectors.** -/
theorem sub_mem_span_blockShiftVec_of_dualEquiv [NeZero n] (heq : dualEquiv XHat y yTilde) :
    yTilde - y ∈ Submodule.span ℝ ((fun K ↦ blockShiftVec (compRows (primalFromDual XHat y) K)
        (compCols (primalFromDual XHat y) K)) '' {K | K ≠ lastComp (primalFromDual XHat y)}) := by
  classical
  set X := primalFromDual XHat y
  let _ : Fintype X.supportGraph.ConnectedComponent := Fintype.ofFinite _
  obtain ⟨lam, hlam_last, hyTilde⟩ := exists_compShiftOp_of_dualEquiv heq
  rw [show yTilde - y = ∑ K, lam K • blockShiftVec (compRows X K) (compCols X K) by
    rw [hyTilde, add_sub_cancel_left, compShiftOp_eq_sum]]
  refine Submodule.sum_mem _ fun K _ ↦ ?_
  by_cases hK : K = lastComp X <;>
    [ (rw [hK, hlam_last, zero_smul]; exact Submodule.zero_mem _);
      exact Submodule.smul_mem _ (lam K) (Submodule.subset_span ⟨K, hK, rfl⟩) ]
/-- **Invariance of the last component's dual multipliers under `dualEquiv`.** -/
theorem dualCol_and_dualRow_eq_on_lastComp_of_dualEquiv [NeZero n] (heq : dualEquiv XHat y yTilde) :
    (∀ j ∈ compCols (primalFromDual XHat y) (lastComp (primalFromDual XHat y)),
      dualCol y j = dualCol yTilde j) ∧
    (∀ i ∈ compRows (primalFromDual XHat y) (lastComp (primalFromDual XHat y)),
      dualRow y i = dualRow yTilde i) := by
  obtain ⟨lam, hlam_last, hyTilde⟩ := exists_compShiftOp_of_dualEquiv heq
  exact ⟨fun j hj ↦ by rw [hyTilde, dualCol_add, dualCol_compShiftOp, mem_compCols_iff.mp hj,
      hlam_last, neg_zero, add_zero],
    fun i hi ↦ by rw [hyTilde, dualRow_add, dualRow_compShiftOp_of_lastComp_eq_zero _ hlam_last i,
      mem_compRows_iff.mp hi, hlam_last, add_zero]⟩
/-- **Invariance of all diagonal blocks $Y^K = \tilde{Y}^K$ of `dualMatrix` under `dualEquiv`.** -/
theorem dualMatrix_eq_on_diagComp_of_dualEquiv (heq : dualEquiv XHat y yTilde)
    (K : (primalFromDual XHat y).supportGraph.ConnectedComponent) {i j : Fin n}
    (hi : i ∈ compRows (primalFromDual XHat y) K) (hj : j ∈ compCols (primalFromDual XHat y) K) :
    dualMatrix XHat y i j = dualMatrix XHat yTilde i j := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact Fin.elim0 i
  · have : NeZero n := ⟨hn⟩
    obtain ⟨lam, hlam_last, hyTilde⟩ := exists_compShiftOp_of_dualEquiv heq
    rw [hyTilde, dualMatrix_add_compShiftOp XHat (primalFromDual XHat y) y hlam_last i j,
      mem_compRows_iff.mp hi, mem_compCols_iff.mp hj]; ring
end EquivShiftLemmas
/-- **Component-shift polyhedral characterization of `dualEquivClass`.** -/
theorem dualEquivClass_eq_compShiftOp_polyhedron [NeZero n]
    (XHat : Matrix (Fin n) (Fin n) ℝ) (yTilde : DualSpace n) :
    dualEquivClass XHat yTilde = {y : DualSpace n |
      (∃ lam : (primalFromDual XHat yTilde).supportGraph.ConnectedComponent → ℝ,
        lam (lastComp (primalFromDual XHat yTilde)) = 0 ∧
        y = yTilde + compShiftOp (primalFromDual XHat yTilde) lam) ∧
      ∀ K₁ K₂ : (primalFromDual XHat yTilde).supportGraph.ConnectedComponent, K₁ ≠ K₂ →
        ∀ i ∈ compRows (primalFromDual XHat yTilde) K₁,
          ∀ j ∈ compCols (primalFromDual XHat yTilde) K₂, dualMatrix XHat y i j ≤ 0} := by
  set X := primalFromDual XHat yTilde; ext y; rw [Set.mem_ofPred_eq]
  refine ⟨fun hy ↦ ⟨exists_compShiftOp_of_dualEquiv hy, fun K₁ K₂ hne i hi j hj ↦ ?_⟩,
    fun ⟨⟨lam, hlam_last, hy_eq⟩, hoff⟩ ↦ ?_⟩
  · exact (mem_dualEquivClass_iff_dualMatrix XHat yTilde y).mp hy |>.2 i j
      (entry_eq_zero_of_mem_compRows_of_mem_compCols_ne hne hi hj)
  · change y ∈ dualEquivClass XHat yTilde; rw [mem_dualEquivClass_iff]; ext i j
    let K₁ := X.supportGraph.connectedComponentMk (.inl i)
    let K₂ := X.supportGraph.connectedComponentMk (.inr j)
    by_cases hK : K₁ = K₂
    · have hdm : dualMatrix XHat y i j = dualMatrix XHat yTilde i j := by
        rw [hy_eq, dualMatrix_add_compShiftOp XHat X yTilde hlam_last i j]
        change dualMatrix XHat yTilde i j + lam K₁ - lam K₂ = _; rw [hK]; ring
      rw [primalFromDual_apply, primalFromDual_apply, ← dualMatrix_apply, ← dualMatrix_apply, hdm]
    · have hx0 := entry_eq_zero_of_mem_compRows_of_mem_compCols_ne hK
        (mem_compRows_iff.mpr rfl) (mem_compCols_iff.mpr rfl)
      have hy_le := hoff K₁ K₂ hK i (mem_compRows_iff.mpr rfl) j (mem_compCols_iff.mpr rfl)
      change X i j = primalFromDual XHat y i j
      rw [hx0, primalFromDual_apply, ← dualMatrix_apply, max_eq_right hy_le]
end ConnectedComponentPolyhedron

section Uniqueness
variable {n : ℕ}
/-- **The dual solution set is the equivalence class of any optimal dual multiplier.** -/
theorem dualSolutionSet_eq_dualEquivClass_of_dualResidual_eq_zero
    {XHat : Matrix (Fin n) (Fin n) ℝ} {yStar : DualSpace n} (hF : dualResidual XHat yStar = 0) :
    dualSolutionSet XHat = dualEquivClass XHat yStar := by
  ext y; rw [mem_dualSolutionSet_iff, dualEquivClass_def, Set.mem_ofPred_eq]
  exact ⟨fun hy ↦ dualEquiv_iff_primalFromDual_eq.mpr
      ((primalFromDual_eq_nearestDoublyStochastic_of_dualResidual_eq_zero hF).trans
        (primalFromDual_eq_nearestDoublyStochastic_of_dualResidual_eq_zero hy).symm),
    fun heq ↦ (dualResidual_eq_of_dualEquiv heq).symm.trans hF⟩
/-- `dualSolutionSet XHat` equals `dualEquivClass XHat yStar` for some $y^*$. -/
theorem exists_dualSolutionSet_eq_dualEquivClass (XHat : Matrix (Fin n) (Fin n) ℝ) :
    ∃ yStar : DualSpace n, dualSolutionSet XHat = dualEquivClass XHat yStar :=
  let ⟨yStar, _, hF⟩ := exists_dualResidual_eq_zero XHat
  ⟨yStar, dualSolutionSet_eq_dualEquivClass_of_dualResidual_eq_zero hF⟩
/-- `dualSolutionSet XHat` is a convex polyhedron in `DualSpace n`. -/
theorem isConvexPolyhedron_dualSolutionSet (XHat : Matrix (Fin n) (Fin n) ℝ) :
    TauCeti.IsConvexPolyhedron (dualSolutionSet XHat) :=
  let ⟨yStar, h⟩ := exists_dualSolutionSet_eq_dualEquivClass XHat
  h ▸ isConvexPolyhedron_dualEquivClass XHat yStar
theorem convex_dualSolutionSet (XHat : Matrix (Fin n) (Fin n) ℝ) :
    Convex ℝ (dualSolutionSet XHat) := (isConvexPolyhedron_dualSolutionSet XHat).convex
/-- **Singleton equivalence class under support-graph connectedness.** -/
theorem dualEquivClass_eq_singleton_of_connected {XHat : Matrix (Fin n) (Fin n) ℝ}
    {yTilde : DualSpace n} (hconn : (primalFromDual XHat yTilde).supportGraph.Connected) :
    dualEquivClass XHat yTilde = {yTilde} := by
  ext y; rw [Set.mem_singleton_iff]; refine ⟨fun hy ↦ ?_, ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · ext (j | i) <;> [exact Fin.elim0 j; exact Fin.elim0 i]
    · have : NeZero n := ⟨hn⟩; have := hconn.preconnected.subsingleton_connectedComponent
      obtain ⟨lam, hlam0, rfl⟩ := exists_compShiftOp_of_dualEquiv hy
      rw [show lam = 0 from funext fun K ↦ (congrArg lam (Subsingleton.elim K _)).trans hlam0,
        map_zero, add_zero]
  · rintro rfl; exact self_mem_dualEquivClass XHat y
/-- **Unique optimal dual multiplier when `nearestDoublyStochastic XHat` is connected.** -/
theorem existsUnique_dualResidual_eq_zero_of_connected {XHat : Matrix (Fin n) (Fin n) ℝ}
    (hconn : (nearestDoublyStochastic XHat).supportGraph.Connected) :
    ∃! yStar : DualSpace n, dualResidual XHat yStar = 0 := by
  obtain ⟨yStar, hX, hF⟩ := exists_dualResidual_eq_zero XHat
  have hsing := (dualSolutionSet_eq_dualEquivClass_of_dualResidual_eq_zero hF).trans
    (dualEquivClass_eq_singleton_of_connected (hX.symm ▸ hconn))
  refine ⟨yStar, hF, fun y hy ↦ ?_⟩
  have hmem : y ∈ dualSolutionSet XHat := hy; rwa [hsing, Set.mem_singleton_iff] at hmem
/-- **Disconnected `Fin 2` counterexample refuting the converse of connectedness uniqueness.** -/
theorem dualEquivClass_one_zero_finTwo_eq_singleton :
    ¬ (primalFromDual (1 : Matrix (Fin 2) (Fin 2) ℝ) 0).supportGraph.Connected ∧
      dualEquivClass (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 = {0} := by
  have hprimal : primalFromDual (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 = 1 :=
    finTwo_mat_ext (by simp) (by simp) (by simp) (by simp)
  refine ⟨by rw [hprimal]; exact not_one_finTwo_supportGraph_connected, Set.ext fun y ↦ ?_⟩
  rw [Set.mem_singleton_iff]; refine ⟨fun hy ↦ ?_, ?_⟩
  · obtain ⟨heq, hle⟩ := (mem_dualEquivClass_iff_dualMatrix 1 0 y).mp hy; rw [hprimal] at heq hle
    have h00 := heq 0 0 (by norm_num [Matrix.one_apply])
    have h11 := heq 1 1 (by norm_num [Matrix.one_apply])
    have h01 := hle 0 1 (by norm_num [Matrix.one_apply])
    have h10 := hle 1 0 (by norm_num [Matrix.one_apply])
    rw [dualMatrix_apply] at h00 h11 h01 h10; have hr1 : dualRow y 1 = 0 := dualRow_last y
    rw [hr1] at h11 h10; norm_num [Matrix.one_apply] at h00 h11 h01 h10
    exact dualSpace_ext
      (Fin.forall_fin_two.mpr ⟨by rw [dualCol_zero]; linarith, by rw [dualCol_zero]; linarith⟩)
      (Fin.forall_fin_two.mpr ⟨by rw [dualRow_zero]; linarith, by rw [hr1, dualRow_zero]⟩)
  · rintro rfl; exact self_mem_dualEquivClass _ 0
end Uniqueness

/-! ### Section 4: Boundedness, Compactness, Shift Lemma, and `Fin 2` Witnesses -/

section Boundedness
variable {n : ℕ}
/-- **Boundedness of `dualEquivClass` when $X(\tilde{y})$ has no zero rows or columns.** -/
theorem isBounded_dualEquivClass_of_forall_exists_pos {XHat : Matrix (Fin n) (Fin n) ℝ}
    {yTilde : DualSpace n} (hrow : ∀ i : Fin n, ∃ j : Fin n, 0 < primalFromDual XHat yTilde i j)
    (hcol : ∀ j : Fin n, ∃ i : Fin n, 0 < primalFromDual XHat yTilde i j) :
    Bornology.IsBounded (dualEquivClass XHat yTilde) := by
  rw [isBounded_iff_forall_norm_le]; rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨0, fun y _ ↦ by
      rw [show y = 0 by ext (j | i) <;> [exact Fin.elim0 j; exact Fin.elim0 i], norm_zero]⟩
  · have : NeZero n := ⟨hn⟩; let ilast : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
    set X := primalFromDual XHat yTilde
    let M : ℝ := ∑ p : Fin n × Fin n, (|XHat p.1 p.2| + X p.1 p.2)
    have hterm_nn (p : Fin n × Fin n) : 0 ≤ |XHat p.1 p.2| + X p.1 p.2 :=
      add_nonneg (abs_nonneg _) (primalFromDual_nonneg XHat yTilde p.1 p.2)
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun p _ ↦ hterm_nn p
    have hentry_le (i j : Fin n) : |XHat i j| + X i j ≤ M :=
      Finset.single_le_sum (f := fun p : Fin n × Fin n ↦ |XHat p.1 p.2| + X p.1 p.2)
        (fun p _ ↦ hterm_nn p) (Finset.mem_univ (i, j))
    refine ⟨Real.sqrt (∑ _ : Fin n ⊕ Fin (n - 1), (3 * M) ^ 2), fun y hy ↦ ?_⟩
    have hprimal_eq : primalFromDual XHat y = X := (mem_dualEquivClass_iff.mp hy).symm
    have hsum_le (i j : Fin n) : dualRow y i + dualCol y j ≤ M := by
      have : XHat i j + dualRow y i + dualCol y j ≤ X i j := by
        rw [← hprimal_eq, primalFromDual_apply]; exact le_max_left _ _
      linarith [neg_abs_le (XHat i j), hentry_le i j]
    have hsum_ge {i j : Fin n} (hp : 0 < X i j) : -M ≤ dualRow y i + dualCol y j := by
      have heq := (mem_dualEquivClass_iff_dualMatrix XHat yTilde y).mp hy |>.1 i j hp
      rw [dualMatrix_apply] at heq; change XHat i j + dualRow y i + dualCol y j = X i j at heq
      linarith [le_abs_self (XHat i j), primalFromDual_nonneg XHat yTilde i j, hentry_le i j]
    have hilast0 : dualRow y ilast = 0 := dualRow_last y
    have hcol_upper (j : Fin n) : dualCol y j ≤ M := by linarith [hsum_le ilast j, hilast0]
    obtain ⟨j₀, hj₀⟩ := hrow ilast
    have hrow_upper (i : Fin n) : dualRow y i ≤ 2 * M := by
      linarith [hsum_le i j₀, hsum_ge hj₀, hilast0]
    have hrow_lower (i : Fin n) : -2 * M ≤ dualRow y i := by
      obtain ⟨j₁, hj₁⟩ := hrow i; linarith [hsum_ge hj₁, hcol_upper j₁]
    have hcol_lower (j : Fin n) : -3 * M ≤ dualCol y j := by
      obtain ⟨i₁, hi₁⟩ := hcol j; linarith [hsum_ge hi₁, hrow_upper i₁]
    rw [EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [Real.norm_eq_abs, sq_abs]; refine sq_le_sq.mpr ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ 3 * M)]
    rcases k with j | i
    · rw [← dualCol_def]; exact abs_le.mpr ⟨by linarith [hcol_lower j], by linarith [hcol_upper j]⟩
    · let i' : Fin n := ⟨i.1, by omega⟩
      rw [show y (.inr i) = dualRow y i' from (dualRow_of_lt y (show i'.1 < n - 1 from i.2)).symm]
      exact abs_le.mpr ⟨by linarith [hrow_lower i'], by linarith [hrow_upper i']⟩
/-- **Compactness of `dualEquivClass` when $X(\tilde{y})$ has no zero rows or columns.** -/
theorem isCompact_dualEquivClass_of_forall_exists_pos {XHat : Matrix (Fin n) (Fin n) ℝ}
    {yTilde : DualSpace n} (hrow : ∀ i : Fin n, ∃ j : Fin n, 0 < primalFromDual XHat yTilde i j)
    (hcol : ∀ j : Fin n, ∃ i : Fin n, 0 < primalFromDual XHat yTilde i j) :
    IsCompact (dualEquivClass XHat yTilde) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_dualEquivClass XHat yTilde)
    (isBounded_dualEquivClass_of_forall_exists_pos hrow hcol)
/-- **Unconditional boundedness of `dualSolutionSet XHat`.** -/
theorem isBounded_dualSolutionSet (XHat : Matrix (Fin n) (Fin n) ℝ) :
    Bornology.IsBounded (dualSolutionSet XHat) := by
  obtain ⟨yStar, hX, hF⟩ := exists_dualResidual_eq_zero XHat
  rw [dualSolutionSet_eq_dualEquivClass_of_dualResidual_eq_zero hF]
  have hds := mem_doublyStochastic_iff_sum.mp (nearestDoublyStochastic_mem_doublyStochastic XHat)
  refine isBounded_dualEquivClass_of_forall_exists_pos (fun i ↦ ?_) (fun j ↦ ?_) <;>
    (rw [hX]; by_contra hall; push Not at hall)
  · have := Finset.sum_eq_zero (s := Finset.univ) fun j _ ↦ le_antisymm (hall j) (hds.1 i j)
    linarith [hds.2.1 i]
  · have := Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦ le_antisymm (hall i) (hds.1 i j)
    linarith [hds.2.2 j]
/-- **Unconditional compactness of `dualSolutionSet XHat`.** -/
theorem isCompact_dualSolutionSet (XHat : Matrix (Fin n) (Fin n) ℝ) :
    IsCompact (dualSolutionSet XHat) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_dualSolutionSet XHat)
    (isBounded_dualSolutionSet XHat)
end Boundedness

section ShiftLemma
variable {n : ℕ} [NeZero n] {XHat : Matrix (Fin n) (Fin n) ℝ} {y : DualSpace n}
  {R C : Finset (Fin n)}
/-- **Combinatorial block-shift equivalence lemma (quantified form).** -/
theorem dualEquiv_add_smul_blockShiftVec_iff
    (hlast : ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ ∉ R)
    (hRC : ∀ i ∈ R, ∀ j ∉ C, primalFromDual XHat y i j = 0)
    (hcR : ∀ i ∉ R, ∀ j ∈ C, primalFromDual XHat y i j = 0) (t : ℝ) :
    dualEquiv XHat y (y + t • blockShiftVec R C) ↔
      (∀ i ∉ R, ∀ j ∈ C, dualMatrix XHat y i j ≤ t) ∧
      (∀ i ∈ R, ∀ j ∉ C, t ≤ -dualMatrix XHat y i j) := by
  rw [dualEquiv_iff_primalFromDual_eq]
  refine ⟨fun heq ↦ ⟨fun i hi j hj ↦ ?_, fun i hi j hj ↦ ?_⟩,
    fun ⟨hlow, hhigh⟩ ↦ Matrix.ext fun i j ↦ ?_⟩
  · have h0 : primalFromDual XHat (y + t • blockShiftVec R C) i j = 0 := heq ▸ hcR i hi j hj
    rw [primalFromDual_apply, ← dualMatrix_apply,
      dualMatrix_add_smul_blockShiftVec XHat y t hlast i j] at h0
    simp only [hi, hj, ↓reduceIte] at h0
    linarith [le_max_left (dualMatrix XHat y i j + t * (0 - 1)) 0]
  · have h0 : primalFromDual XHat (y + t • blockShiftVec R C) i j = 0 := heq ▸ hRC i hi j hj
    rw [primalFromDual_apply, ← dualMatrix_apply,
      dualMatrix_add_smul_blockShiftVec XHat y t hlast i j] at h0
    simp only [hi, hj, ↓reduceIte] at h0
    linarith [le_max_left (dualMatrix XHat y i j + t * (1 - 0)) 0]
  · rw [primalFromDual_apply (y := y + t • blockShiftVec R C), ← dualMatrix_apply,
      dualMatrix_add_smul_blockShiftVec XHat y t hlast i j]
    by_cases hi : i ∈ R <;> by_cases hj : j ∈ C <;> simp only [hi, hj, ↓reduceIte]
    · simp only [sub_self, mul_zero, add_zero]; rw [primalFromDual_apply, ← dualMatrix_apply]
    · simp only [sub_zero, mul_one]; rw [hRC i hi j hj]
      exact (max_eq_right (by linarith [hhigh i hi j hj])).symm
    · simp only [zero_sub, mul_neg, mul_one]; rw [hcR i hi j hj]
      exact (max_eq_right (by linarith [hlow i hi j hj])).symm
    · simp only [sub_self, mul_zero, add_zero]; rw [primalFromDual_apply, ← dualMatrix_apply]
/-- **Combinatorial block-shift equivalence lemma (guarded `Finset.sup'` form).** -/
theorem dualEquiv_add_smul_blockShiftVec_iff_sup'
    (hlast : ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ ∉ R)
    (hRcC : (Rᶜ ×ˢ C).Nonempty) (hRCc : (R ×ˢ Cᶜ).Nonempty)
    (hRC : ∀ i ∈ R, ∀ j ∉ C, primalFromDual XHat y i j = 0)
    (hcR : ∀ i ∉ R, ∀ j ∈ C, primalFromDual XHat y i j = 0) (t : ℝ) :
    dualEquiv XHat y (y + t • blockShiftVec R C) ↔
      (Rᶜ ×ˢ C).sup' hRcC (fun p ↦ dualMatrix XHat y p.1 p.2) ≤ t ∧
      t ≤ -(R ×ˢ Cᶜ).sup' hRCc (fun p ↦ dualMatrix XHat y p.1 p.2) := by
  rw [dualEquiv_add_smul_blockShiftVec_iff hlast hRC hcR t, Finset.sup'_le_iff, le_neg,
    Finset.sup'_le_iff]
  refine and_congr ⟨fun h ⟨i, j⟩ hij ↦ ?_, fun h i hi j hj ↦ ?_⟩
    ⟨fun h ⟨i, j⟩ hij ↦ ?_, fun h i hi j hj ↦ ?_⟩
  · rw [Finset.mem_product, Finset.mem_compl] at hij; exact h i hij.1 j hij.2
  · exact h (i, j) (Finset.mem_product.mpr ⟨Finset.mem_compl.mpr hi, hj⟩)
  · rw [Finset.mem_product, Finset.mem_compl] at hij; linarith [h i hij.1 j hij.2]
  · linarith [h (i, j) (Finset.mem_product.mpr ⟨hi, Finset.mem_compl.mpr hj⟩)]
end ShiftLemma
section Witnesses
/-- **Sharpness witness for `isBounded_dualEquivClass_of_forall_exists_pos` on `Fin 2`.** -/
theorem not_isBounded_dualEquivClass_zero_finTwo : ¬ Bornology.IsBounded
    (dualEquivClass (0 : Matrix (Fin 2) (Fin 2) ℝ) (mkDual ![-1, -1] ![0])) := by
  rw [isBounded_iff_forall_norm_le]; rintro ⟨R, hR⟩
  let yTilde : DualSpace 2 := mkDual ![-1, -1] ![0]
  have hrT := finTwo_dualRow_mkDual ![-1, -1] ![0]
  have hyTilde_zero : primalFromDual (0 : Matrix (Fin 2) (Fin 2) ℝ) yTilde = 0 :=
    finTwo_mat_ext (by rw [primalFromDual_apply, hrT.1]; norm_num [yTilde])
      (by rw [primalFromDual_apply, hrT.1]; norm_num [yTilde])
      (by rw [primalFromDual_apply, hrT.2]; norm_num [yTilde])
      (by rw [primalFromDual_apply, hrT.2]; norm_num [yTilde])
  let t : ℝ := max R 0 + 1; have ht_pos : 0 < t := by positivity
  let y : DualSpace 2 := mkDual ![-1 - t, -1] ![0]
  have hry := finTwo_dualRow_mkDual ![-1 - t, -1] ![0]
  have hm : max (-1 - t) 0 = 0 := max_eq_right (by linarith)
  have hy_mem : y ∈ dualEquivClass (0 : Matrix (Fin 2) (Fin 2) ℝ) yTilde := by
    rw [mem_dualEquivClass_iff, hyTilde_zero]; symm
    exact finTwo_mat_ext (by rw [primalFromDual_apply, hry.1]; simpa [y] using hm)
      (by rw [primalFromDual_apply, hry.1]; norm_num [y])
      (by rw [primalFromDual_apply, hry.2]; simpa [y] using hm)
      (by rw [primalFromDual_apply, hry.2]; norm_num [y])
  have h1 : ‖y (.inl 0)‖ ≤ ‖y‖ := PiLp.norm_apply_le y (.inl 0)
  have h2 : ‖y (.inl 0)‖ = 1 + t := by
    change ‖-1 - t‖ = 1 + t
    rw [Real.norm_eq_abs, show -1 - t = -(1 + t) by ring, abs_neg, abs_of_pos (by linarith)]
  linarith [hR y hy_mem, le_max_left R 0, show t = max R 0 + 1 from rfl]
/-- Positive nontrivial `Fin 2` witness for `dualEquiv` with distinct equivalent multipliers. -/
theorem exists_ne_and_dualEquiv_finTwo :
    let XHat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), -2], ![-2, 2]]
    let y₁ : DualSpace 2 := mkDual ![-1, -1] ![0]; let y₂ : DualSpace 2 := mkDual ![-2, -1] ![1]
    y₁ ≠ y₂ ∧ dualEquiv XHat y₁ y₂ := by
  intro XHat y₁ y₂; refine ⟨fun h ↦ by
    have h0 := congrArg (fun v : DualSpace 2 ↦ v (.inl 0)) h; norm_num [y₁, y₂] at h0, ?_⟩
  have hr₁ := finTwo_dualRow_mkDual ![-1, -1] ![0]; have hr₂ := finTwo_dualRow_mkDual ![-2, -1] ![1]
  rw [dualEquiv_iff_primalFromDual_eq]; exact finTwo_mat_ext
    (by rw [primalFromDual_apply, primalFromDual_apply, hr₁.1, hr₂.1]; norm_num [XHat, y₁, y₂])
    (by rw [primalFromDual_apply, primalFromDual_apply, hr₁.1, hr₂.1]; norm_num [XHat, y₁, y₂])
    (by rw [primalFromDual_apply, primalFromDual_apply, hr₁.2, hr₂.2]; norm_num [XHat, y₁, y₂])
    (by rw [primalFromDual_apply, primalFromDual_apply, hr₁.2, hr₂.2]; norm_num [XHat, y₁, y₂])
/-- Negative `Fin 2` witness for `dualEquiv`: $0 \not\sim (1, 0; 0)$ for $\hat{X} = I_2$. -/
theorem not_dualEquiv_one_finTwo :
    ¬ dualEquiv (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (mkDual ![1, 0] ![0]) := by
  intro h; have hmem : mkDual ![1, 0] ![0] ∈ dualEquivClass (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 := h
  rw [dualEquivClass_one_zero_finTwo_eq_singleton.2, Set.mem_singleton_iff] at hmem
  have h0 := congrArg (fun v : DualSpace 2 ↦ v (.inl 0)) hmem; norm_num at h0
/-- Positive and negative `Fin 2` membership witnesses for `nonnegOrthant` and `nonnegPolarCone`. -/
theorem nonnegOrthant_and_nonnegPolarCone_finTwo_witnesses :
    toVec (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ nonnegOrthant 2 ∧
      toVec (-1 : Matrix (Fin 2) (Fin 2) ℝ) ∉ nonnegOrthant 2 ∧
      toVec (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ nonnegPolarCone (nonnegOrthant 2) 0 ∧
      toVec (-1 : Matrix (Fin 2) (Fin 2) ℝ) ∉ nonnegPolarCone (nonnegOrthant 2) 0 := by
  have h1nn : ∀ i j : Fin 2, 0 ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j :=
    Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨by simp, by simp⟩,
      Fin.forall_fin_two.mpr ⟨by simp, by simp⟩⟩
  refine ⟨fun ⟨i, j⟩ ↦ h1nn i j, fun h ↦ ?_, fun c hc ↦ ?_, fun h ↦ ?_⟩
  · have h00 := h (0, 0); norm_num [Matrix.one_apply] at h00
  · rw [sub_zero, PiLp.inner_apply]; refine Finset.sum_nonneg fun ⟨i, j⟩ _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, toVec_apply]; exact mul_nonneg (h1nn i j) (hc _)
  · have hge := h (toVec (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun ⟨i, j⟩ ↦ h1nn i j)
    rw [sub_zero, toVec_neg, inner_neg_right, inner_toVec] at hge
    have : ∑ i : Fin 2, ∑ j : Fin 2,
        (1 : Matrix (Fin 2) (Fin 2) ℝ) i j * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j = 2 := by
      simp [Matrix.one_apply]
    linarith
end Witnesses

end Papers.arxiv_2107_09631

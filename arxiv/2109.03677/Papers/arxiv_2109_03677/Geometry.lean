module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Nunes da Silva, Keti Tenenblat,
   "Self-Similar Solutions to the Curvature Flow and its Inverse on the 2-dimensional Light
   Cone", arXiv:2109.03677, https://arxiv.org/abs/2109.03677, DOI:
   https://doi.org/10.1007/s10231-022-01240-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.CurveBitension
public import PaperLib.Geometry.PseudoRiemannian.HyperbolicQuadric
public import PaperLib.Geometry.PseudoRiemannian.LorentzFrenet
public import PaperLib.Geometry.PseudoRiemannian.MovingFrame
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Isometry

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Light Cone Geometry, Minkowski Isometries, and Spacelike Curves

This module sets up the 3-dimensional Minkowski space $\mathbb{R}_1^3$, the 2-dimensional light
cone $Q^2 = Q_+^2 \cup Q_-^2$, the isometry group $O_1(3)$ and its $Q_+^2$-preserving subgroup,
the Minkowski cross product and $\mathfrak{o}_1(3)$ Lie-algebra basis, and the lightlike moving
frame $\{X, T, Y\}$ and curvature $k$ for spacelike curves on $Q_+^2$.

## Main declarations

- `minkowski3Sign`, `minkowski3Bilin`, `minkowski3Inner`, `minkowski3Cross`:
  canonical Minkowski 3-space carriers built on `PseudoEuclidean`.
- `lightCone`, `posLightCone`, `negLightCone`: the 2-dimensional light cone $Q^2$ and its upper
  and lower connected components $Q_+^2$, $Q_-^2$.
- `O13`, `IsPosLightConeIsometry`, `rotMat23`, `boostMat12`, `parabMat2`,
  `exists_posLightConeIsometry_map_eq`: Lorentz isometries preserving $Q_+^2$ and orbit
  reduction of nonzero vectors in $\mathbb{R}_1^3$.
- `IsSkewMinkowski3`, `so13Basis1`, `so13Basis2`, `so13Basis3`: skew matrices $\mathfrak{o}_1(3)$
  and the basis $A_1, A_2, A_3$.
- `IsSpacelikeCurveOn`, `IsUnitSpeedOn`, `unitTangent`, `curvature`, `assocCurve`,
  `curvature_eq_c1e5`, `hasDerivAt_unitTangent`, `hasDerivAt_assocCurve`: moving frame and
  curvature on $Q_+^2$.
- `IsParabolaOn`, `IsEllipseOn`, `IsHyperbolaOn`, `not_periodic_of_isHyperbolaOn`: conic
  sections on $Q_+^2$.

## Source correspondence

- `Self_similar_cone2021.tex` Section 1 (`\label{defk}`, lines 75–86) and Section 2
  (`\label{c1e5}`, `\label{c4e3}`, lines 234–377).
-/

public section

open Filter Set Topology
open scoped BigOperators ContDiff Matrix

namespace Papers.arxiv_2109_03677

/-! ### 1. Minkowski 3-Space, Cross Product, and Light Cone -/

/-- Minkowski signature vector `![-1, 1, 1]` on `Fin 3`. -/
def minkowski3Sign : Fin 3 → ℝ := ![-1, 1, 1]

lemma minkowski3Sign_def : minkowski3Sign = ![-1, 1, 1] := by rfl
@[simp] lemma minkowski3Sign_zero : minkowski3Sign 0 = -1 := by rfl
@[simp] lemma minkowski3Sign_one : minkowski3Sign 1 = 1 := by rfl
@[simp] lemma minkowski3Sign_two : minkowski3Sign 2 = 1 := by rfl

/-- `minkowski3Sign` is a causal sign vector (`ε i ^ 2 = 1`). -/
lemma isCausalSignVec_minkowski3Sign : PseudoEuclidean.IsCausalSignVec minkowski3Sign := by
  intro i; fin_cases i <;> norm_num

/-- Minkowski bilinear form on `Fin 3 → ℝ` with signature `(-, +, +)`. -/
def minkowski3Bilin : LinearMap.BilinForm ℝ (Fin 3 → ℝ) :=
  PseudoEuclidean.signedBilinForm minkowski3Sign

lemma minkowski3Bilin_def :
    minkowski3Bilin = PseudoEuclidean.signedBilinForm minkowski3Sign := by rfl

lemma isSymm_minkowski3Bilin : minkowski3Bilin.IsSymm :=
  PseudoEuclidean.isSymm_signedBilinForm minkowski3Sign

lemma nondegenerate_minkowski3Bilin : minkowski3Bilin.Nondegenerate :=
  PseudoEuclidean.nondegenerate_signedBilinForm isCausalSignVec_minkowski3Sign

/-- Minkowski inner product `⟨u, v⟩ = -u 0 * v 0 + u 1 * v 1 + u 2 * v 2` on `Fin 3 → ℝ`. -/
def minkowski3Inner (u v : Fin 3 → ℝ) : ℝ :=
  PseudoEuclidean.signedInner minkowski3Sign u v

lemma minkowski3Inner_def (u v : Fin 3 → ℝ) :
    minkowski3Inner u v = PseudoEuclidean.signedInner minkowski3Sign u v := by rfl

@[simp] lemma minkowski3Inner_apply (u v : Fin 3 → ℝ) :
    minkowski3Inner u v = -u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [minkowski3Inner_def, PseudoEuclidean.signedInner_apply, Fin.sum_univ_three]
  simp only [minkowski3Sign_zero, minkowski3Sign_one, minkowski3Sign_two]
  ring

lemma minkowski3Inner_comm (u v : Fin 3 → ℝ) : minkowski3Inner u v = minkowski3Inner v u :=
  PseudoEuclidean.signedInner_comm minkowski3Sign u v

lemma minkowski3Inner_zero_left (v : Fin 3 → ℝ) : minkowski3Inner 0 v = 0 :=
  PseudoEuclidean.signedInner_zero_left minkowski3Sign v

lemma minkowski3Inner_zero_right (u : Fin 3 → ℝ) : minkowski3Inner u 0 = 0 :=
  PseudoEuclidean.signedInner_zero_right minkowski3Sign u

lemma minkowski3Inner_neg_left (u v : Fin 3 → ℝ) :
    minkowski3Inner (-u) v = -minkowski3Inner u v :=
  PseudoEuclidean.signedInner_neg_left minkowski3Sign u v

lemma minkowski3Inner_neg_right (u v : Fin 3 → ℝ) :
    minkowski3Inner u (-v) = -minkowski3Inner u v :=
  PseudoEuclidean.signedInner_neg_right minkowski3Sign u v

lemma minkowski3Inner_add_left (u₁ u₂ v : Fin 3 → ℝ) :
    minkowski3Inner (u₁ + u₂) v = minkowski3Inner u₁ v + minkowski3Inner u₂ v :=
  PseudoEuclidean.signedInner_add_left minkowski3Sign u₁ u₂ v

lemma minkowski3Inner_add_right (u v₁ v₂ : Fin 3 → ℝ) :
    minkowski3Inner u (v₁ + v₂) = minkowski3Inner u v₁ + minkowski3Inner u v₂ :=
  PseudoEuclidean.signedInner_add_right minkowski3Sign u v₁ v₂

lemma minkowski3Inner_sub_left (u₁ u₂ v : Fin 3 → ℝ) :
    minkowski3Inner (u₁ - u₂) v = minkowski3Inner u₁ v - minkowski3Inner u₂ v :=
  PseudoEuclidean.signedInner_sub_left minkowski3Sign u₁ u₂ v

lemma minkowski3Inner_sub_right (u v₁ v₂ : Fin 3 → ℝ) :
    minkowski3Inner u (v₁ - v₂) = minkowski3Inner u v₁ - minkowski3Inner u v₂ :=
  PseudoEuclidean.signedInner_sub_right minkowski3Sign u v₁ v₂

lemma minkowski3Inner_smul_left (c : ℝ) (u v : Fin 3 → ℝ) :
    minkowski3Inner (c • u) v = c * minkowski3Inner u v :=
  PseudoEuclidean.signedInner_smul_left minkowski3Sign c u v

lemma minkowski3Inner_smul_right (c : ℝ) (u v : Fin 3 → ℝ) :
    minkowski3Inner u (c • v) = c * minkowski3Inner u v :=
  PseudoEuclidean.signedInner_smul_right minkowski3Sign c u v

lemma minkowski3Inner_bilin (u v : Fin 3 → ℝ) :
    minkowski3Bilin u v = minkowski3Inner u v := by rfl

/-- Product rule for differentiating `minkowski3Inner` along curves. -/
theorem hasDerivAt_minkowski3Inner {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ minkowski3Inner (u s) (v s))
      (minkowski3Inner u' (v t) + minkowski3Inner (u t) v') t :=
  PseudoEuclidean.hasDerivAt_signedInner minkowski3Sign hu hv

/-- Linear equivalence `((Fin 1 → ℝ) × (Fin 2 → ℝ)) ≃ₗ[ℝ] (Fin 3 → ℝ)` placing the timelike
coordinate at `0` and the two spacelike coordinates at `1, 2`. -/
def minkowski3SplitEquiv : ((Fin 1 → ℝ) × (Fin 2 → ℝ)) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := Fin.cons (p.1 0) p.2
  invFun v := (fun _ ↦ v 0, fun j ↦ v j.succ)
  left_inv p := by ext i <;> [fin_cases i; skip] <;> rfl
  right_inv v := by ext i; cases i using Fin.cases <;> rfl
  map_add' p q := by ext i; cases i using Fin.cases <;> rfl
  map_smul' c p := by ext i; cases i using Fin.cases <;> rfl

@[simp] lemma minkowski3SplitEquiv_apply (p : (Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    minkowski3SplitEquiv p = Fin.cons (p.1 0) p.2 := by rfl

@[simp] lemma minkowski3SplitEquiv_symm_apply (v : Fin 3 → ℝ) :
    minkowski3SplitEquiv.symm v = (fun _ ↦ v 0, fun j ↦ v j.succ) := by rfl

/-- `minkowski3SplitEquiv` intertwines `minkowski3Inner` with
`PseudoEuclidean.signatureBilin 1 2 ℝ`. -/
theorem minkowski3Inner_splitEquiv (p q : (Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    minkowski3Inner (minkowski3SplitEquiv p) (minkowski3SplitEquiv q) =
      PseudoEuclidean.signatureBilin 1 2 ℝ p q := by
  simp only [minkowski3Inner_apply, PseudoEuclidean.signatureBilin_apply, Fin.sum_univ_one,
    Fin.sum_univ_two, minkowski3SplitEquiv_apply, Fin.cons_zero]
  change -(p.1 0) * q.1 0 + p.2 0 * q.2 0 + p.2 1 * q.2 1 = _; ring

/-- Minkowski cross product `u × v` in $\mathbb{R}_1^3$, realized via
`PseudoEuclidean.signedCross3 PseudoEuclidean.lorentzCrossSign`. -/
def minkowski3Cross (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  PseudoEuclidean.signedCross3 PseudoEuclidean.lorentzCrossSign u v

lemma minkowski3Cross_def (u v : Fin 3 → ℝ) :
    minkowski3Cross u v =
      PseudoEuclidean.signedCross3 PseudoEuclidean.lorentzCrossSign u v := by rfl

@[simp] lemma minkowski3Cross_apply_zero (u v : Fin 3 → ℝ) :
    minkowski3Cross u v 0 = -(u 1 * v 2 - u 2 * v 1) := by
  simp [minkowski3Cross_def]

@[simp] lemma minkowski3Cross_apply_one (u v : Fin 3 → ℝ) :
    minkowski3Cross u v 1 = -(u 0 * v 2 - u 2 * v 0) := by
  simp [minkowski3Cross_def]

@[simp] lemma minkowski3Cross_apply_two (u v : Fin 3 → ℝ) :
    minkowski3Cross u v 2 = u 0 * v 1 - u 1 * v 0 := by
  simp [minkowski3Cross_def]

/-- Pairing `minkowski3Cross u v` with `w` under `minkowski3Inner` equals `det ![u, v, w]`. -/
theorem minkowski3Inner_cross (u v w : Fin 3 → ℝ) :
    minkowski3Inner (minkowski3Cross u v) w =
      Matrix.det (Matrix.of ![u, v, w]) := by
  rw [minkowski3Inner_apply, minkowski3Cross_apply_zero, minkowski3Cross_apply_one,
    minkowski3Cross_apply_two, Matrix.det_fin_three (Matrix.of ![u, v, w])]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

theorem minkowski3Inner_cross_left (u v : Fin 3 → ℝ) :
    minkowski3Inner (minkowski3Cross u v) u = 0 := by
  rw [minkowski3Inner_cross,
    Matrix.det_zero_of_row_eq (M := Matrix.of ![u, v, u]) (i := 0) (j := 2) (by decide) rfl]

theorem minkowski3Inner_cross_right (u v : Fin 3 → ℝ) :
    minkowski3Inner (minkowski3Cross u v) v = 0 := by
  rw [minkowski3Inner_cross,
    Matrix.det_zero_of_row_eq (M := Matrix.of ![u, v, v]) (i := 1) (j := 2) (by decide) rfl]

theorem minkowski3Inner_cross_self (u v : Fin 3 → ℝ) :
    minkowski3Inner (minkowski3Cross u v) (minkowski3Cross u v) =
      -(minkowski3Inner u u * minkowski3Inner v v - minkowski3Inner u v ^ 2) := by
  simp only [minkowski3Inner_apply, minkowski3Cross_apply_zero, minkowski3Cross_apply_one,
    minkowski3Cross_apply_two]
  ring

lemma minkowski3Cross_antisymm (u v : Fin 3 → ℝ) :
    minkowski3Cross u v = -minkowski3Cross v u :=
  PseudoEuclidean.signedCross3_antisymm PseudoEuclidean.lorentzCrossSign u v

lemma minkowski3Cross_add_left (u₁ u₂ v : Fin 3 → ℝ) :
    minkowski3Cross (u₁ + u₂) v = minkowski3Cross u₁ v + minkowski3Cross u₂ v :=
  PseudoEuclidean.signedCross3_add_left PseudoEuclidean.lorentzCrossSign u₁ u₂ v

lemma minkowski3Cross_add_right (u v₁ v₂ : Fin 3 → ℝ) :
    minkowski3Cross u (v₁ + v₂) = minkowski3Cross u v₁ + minkowski3Cross u v₂ :=
  PseudoEuclidean.signedCross3_add_right PseudoEuclidean.lorentzCrossSign u v₁ v₂

lemma minkowski3Cross_smul_left (c : ℝ) (u v : Fin 3 → ℝ) :
    minkowski3Cross (c • u) v = c • minkowski3Cross u v :=
  PseudoEuclidean.signedCross3_smul_left PseudoEuclidean.lorentzCrossSign c u v

lemma minkowski3Cross_smul_right (c : ℝ) (u v : Fin 3 → ℝ) :
    minkowski3Cross u (c • v) = c • minkowski3Cross u v :=
  PseudoEuclidean.signedCross3_smul_right PseudoEuclidean.lorentzCrossSign c u v

lemma minkowski3Cross_neg_left (u v : Fin 3 → ℝ) :
    minkowski3Cross (-u) v = -minkowski3Cross u v :=
  PseudoEuclidean.signedCross3_neg_left PseudoEuclidean.lorentzCrossSign u v

lemma minkowski3Cross_neg_right (u v : Fin 3 → ℝ) :
    minkowski3Cross u (-v) = -minkowski3Cross u v :=
  PseudoEuclidean.signedCross3_neg_right PseudoEuclidean.lorentzCrossSign u v

/-- The 2-dimensional light cone
$Q^2 = \{p \in \mathbb{R}_1^3 \setminus \{0\} \mid \langle p, p \rangle = 0\}$. -/
def lightCone : Set (Fin 3 → ℝ) := {p | p ≠ 0 ∧ minkowski3Inner p p = 0}

/-- Upper sheet of the light cone $Q_+^2 = \{p \in Q^2 \mid p_0 > 0\}$. -/
def posLightCone : Set (Fin 3 → ℝ) := {p ∈ lightCone | 0 < p 0}

/-- Lower sheet of the light cone $Q_-^2 = \{p \in Q^2 \mid p_0 < 0\}$. -/
def negLightCone : Set (Fin 3 → ℝ) := {p ∈ lightCone | p 0 < 0}

@[simp] lemma mem_lightCone_iff {p : Fin 3 → ℝ} :
    p ∈ lightCone ↔ p ≠ 0 ∧ minkowski3Inner p p = 0 := Iff.rfl

@[simp] lemma mem_posLightCone_iff {p : Fin 3 → ℝ} :
    p ∈ posLightCone ↔ p ≠ 0 ∧ minkowski3Inner p p = 0 ∧ 0 < p 0 := by
  simp only [posLightCone, Set.mem_ofPred_eq, mem_lightCone_iff, and_assoc]

@[simp] lemma mem_negLightCone_iff {p : Fin 3 → ℝ} :
    p ∈ negLightCone ↔ p ≠ 0 ∧ minkowski3Inner p p = 0 ∧ p 0 < 0 := by
  simp only [negLightCone, Set.mem_ofPred_eq, mem_lightCone_iff, and_assoc]

lemma posLightCone_eq_coord {p : Fin 3 → ℝ} :
    p ∈ posLightCone ↔ 0 < p 0 ∧ p 0 ^ 2 = p 1 ^ 2 + p 2 ^ 2 := by
  rw [mem_posLightCone_iff, minkowski3Inner_apply]
  refine ⟨fun ⟨_, h0, hp⟩ ↦ ⟨hp, by linarith⟩, fun ⟨hp, hsq⟩ ↦ ⟨fun hzero ↦ ?_, ?_, hp⟩⟩
  · rw [hzero] at hp; exact lt_irrefl 0 hp
  · linarith

lemma neg_mem_negLightCone_iff {p : Fin 3 → ℝ} :
    -p ∈ negLightCone ↔ p ∈ posLightCone := by
  simp [mem_negLightCone_iff, mem_posLightCone_iff]

lemma neg_mem_posLightCone_iff {p : Fin 3 → ℝ} :
    -p ∈ posLightCone ↔ p ∈ negLightCone := by
  simp [mem_negLightCone_iff, mem_posLightCone_iff]

lemma mem_posLightCone_splitEquiv_iff (p : (Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    minkowski3SplitEquiv p ∈ posLightCone ↔
      p ∈ PseudoEuclidean.hyperbolicQuadric 1 2 (0 : ℝ) ∧ 0 < p.1 0 := by
  rw [mem_posLightCone_iff, minkowski3Inner_splitEquiv, PseudoEuclidean.mem_hyperbolicQuadric_iff,
    PseudoEuclidean.signatureQuad_eq_signatureBilin_self]
  refine ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun h0 ↦ ?_, h1, h2⟩⟩
  have h := congrFun h0 0
  simp only [minkowski3SplitEquiv_apply, Fin.cons_zero, Pi.zero_apply] at h
  linarith

lemma lightCone_eq_union : lightCone = posLightCone ∪ negLightCone := by
  ext p
  simp only [mem_lightCone_iff, mem_union, mem_posLightCone_iff, mem_negLightCone_iff]
  constructor
  · rintro ⟨hne, h0⟩
    rcases lt_trichotomy (p 0) 0 with hlt | heq | hgt
    · exact Or.inr ⟨hne, h0, hlt⟩
    · exfalso; apply hne
      have hsq : p 1 ^ 2 + p 2 ^ 2 = 0 := by
        rw [minkowski3Inner_apply, heq] at h0; linarith
      have hp1 : p 1 = 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
      have hp2 : p 2 = 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
      ext i; fin_cases i <;> simp [heq, hp1, hp2]
    · exact Or.inl ⟨hne, h0, hgt⟩
  · rintro (⟨hne, h0, _⟩ | ⟨hne, h0, _⟩) <;> exact ⟨hne, h0⟩

lemma disjoint_posLightCone_negLightCone : Disjoint posLightCone negLightCone := by
  rw [Set.disjoint_left]
  intro p hp hq
  exact lt_asymm (mem_posLightCone_iff.mp hp).2.2 (mem_negLightCone_iff.mp hq).2.2

/-- Cauchy–Schwarz on $Q_+^2$: $\langle p, q \rangle \le 0$ for any $p, q \in Q_+^2$,
with equality iff $q$ is a positive scalar multiple of $p$. -/
theorem minkowski3Inner_nonpos_of_mem_posLightCone {p q : Fin 3 → ℝ}
    (hp : p ∈ posLightCone) (hq : q ∈ posLightCone) : minkowski3Inner p q ≤ 0 := by
  obtain ⟨hp0, hpsq⟩ := posLightCone_eq_coord.mp hp
  obtain ⟨hq0, hqsq⟩ := posLightCone_eq_coord.mp hq
  rw [minkowski3Inner_apply]
  have hcs : (p 1 * q 1 + p 2 * q 2) ^ 2 ≤ (p 0 * q 0) ^ 2 := by
    nlinarith [sq_nonneg (p 1 * q 2 - p 2 * q 1)]
  have hprod : 0 < p 0 * q 0 := mul_pos hp0 hq0
  nlinarith [abs_le_of_sq_le_sq' hcs hprod.le]

theorem minkowski3Inner_nonneg_of_pos_neg {p q : Fin 3 → ℝ}
    (hp : p ∈ posLightCone) (hq : q ∈ negLightCone) : 0 ≤ minkowski3Inner p q := by
  have h := minkowski3Inner_nonpos_of_mem_posLightCone hp (neg_mem_posLightCone_iff.mpr hq)
  rw [minkowski3Inner_apply] at h ⊢
  simp only [Pi.neg_apply] at h
  linarith

/-! ### 2. Lorentz Isometries $O_1(3)$ Preserving $Q_+^2$ and Lie Algebra $\mathfrak{o}_1(3)$ -/

/-- The Lorentz group $O_1(3) = \mathrm{Aut}(\mathbb{R}_1^3, \langle \cdot, \cdot \rangle)$. -/
abbrev O13 : Subgroup ((Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) := minkowski3Bilin.isometryGroup

/-- An isometry in $O_1(3)$ preserves $Q_+^2$ when it maps $Q_+^2$ into $Q_+^2$. -/
def IsPosLightConeIsometry (M : O13) : Prop :=
  ∀ p ∈ posLightCone, (M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) p ∈ posLightCone

@[simp] lemma isPosLightConeIsometry_iff (M : O13) :
    IsPosLightConeIsometry M ↔
      ∀ p ∈ posLightCone, (M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) p ∈ posLightCone := Iff.rfl

lemma o13_apply_inner (M : O13) (u v : Fin 3 → ℝ) :
    minkowski3Inner ((M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) u)
      ((M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) v) = minkowski3Inner u v :=
  LinearMap.BilinForm.mem_isometryGroup_iff.mp M.2 u v

lemma o13_mem_lightCone_iff (M : O13) (p : Fin 3 → ℝ) :
    (M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) p ∈ lightCone ↔ p ∈ lightCone := by
  simp only [mem_lightCone_iff, LinearEquiv.map_ne_zero_iff, o13_apply_inner]

lemma o13_one_apply (v : Fin 3 → ℝ) :
    ((1 : O13) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) v = v := rfl

lemma o13_mul_apply (M N : O13) (v : Fin 3 → ℝ) :
    ((M * N : O13) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) v =
      (M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) ((N : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) v) := rfl

@[simp] lemma o13_inv_apply (M : O13) (v : Fin 3 → ℝ) :
    ((M⁻¹ : O13) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) v =
      (M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)).symm v := rfl

lemma isPosLightConeIsometry_one : IsPosLightConeIsometry (1 : O13) := fun _ hp ↦ hp

lemma isPosLightConeIsometry_mul {M N : O13}
    (hM : IsPosLightConeIsometry M) (hN : IsPosLightConeIsometry N) :
    IsPosLightConeIsometry (M * N) := fun p hp ↦ hM _ (hN p hp)

lemma isPosLightConeIsometry_inv {M : O13} (hM : IsPosLightConeIsometry M) :
    IsPosLightConeIsometry M⁻¹ := by
  intro p hp
  have hlc : ((M⁻¹ : O13) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) p ∈ lightCone :=
    (o13_mem_lightCone_iff M⁻¹ p).mpr (mem_posLightCone_iff.mp hp |>.imp_left id |>.1 |> fun _ ↦
      ⟨(mem_posLightCone_iff.mp hp).1, (mem_posLightCone_iff.mp hp).2.1⟩)
  rcases lightCone_eq_union ▸ hlc with hpos | hneg
  · exact hpos
  · exfalso
    have hq := hM _ (neg_mem_posLightCone_iff.mpr hneg)
    have hneg_p : ((M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ))
        (-((M⁻¹ : O13) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) p)) = -p := by
      simp
    rw [hneg_p] at hq
    exact lt_asymm (mem_posLightCone_iff.mp hp).2.2
      (neg_pos.mp (mem_posLightCone_iff.mp hq).2.2)

/-- Criterion: `M ∈ O13` preserves $Q_+^2$ iff `(M ![1, 1, 0]) 0 > 0` (future-directed). -/
theorem isPosLightConeIsometry_iff_pos_zero (M : O13) :
    IsPosLightConeIsometry M ↔ 0 < ((M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) ![1, 1, 0]) 0 := by
  constructor
  · intro hM
    have he : (![1, 1, 0] : Fin 3 → ℝ) ∈ posLightCone :=
      posLightCone_eq_coord.mpr ⟨by norm_num, by norm_num⟩
    exact (mem_posLightCone_iff.mp (hM _ he)).2.2
  · intro h0 p hp
    have hlc : (M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) p ∈ lightCone :=
      (o13_mem_lightCone_iff M p).mpr ⟨(mem_posLightCone_iff.mp hp).1,
        (mem_posLightCone_iff.mp hp).2.1⟩
    rcases lightCone_eq_union ▸ hlc with hpos | hneg
    · exact hpos
    · exfalso
      have he : (![1, 1, 0] : Fin 3 → ℝ) ∈ posLightCone :=
        posLightCone_eq_coord.mpr ⟨by norm_num, by norm_num⟩
      have hMe : (M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) ![1, 1, 0] ∈ posLightCone := by
        have hlc_e := (o13_mem_lightCone_iff M ![1, 1, 0]).mpr
          ⟨(mem_posLightCone_iff.mp he).1, (mem_posLightCone_iff.mp he).2.1⟩
        exact mem_posLightCone_iff.mpr
          ⟨(mem_lightCone_iff.mp hlc_e).1, (mem_lightCone_iff.mp hlc_e).2, h0⟩
      have hnn := minkowski3Inner_nonneg_of_pos_neg hMe hneg
      rw [o13_apply_inner] at hnn
      obtain ⟨hp0, hpsq⟩ := posLightCone_eq_coord.mp hp
      have hle : minkowski3Inner ![1, 1, 0] p ≤ 0 :=
        minkowski3Inner_nonpos_of_mem_posLightCone he hp
      have heq : minkowski3Inner ![1, 1, 0] p = 0 := le_antisymm hle hnn
      rw [minkowski3Inner_apply] at heq
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, neg_mul, one_mul, zero_mul, add_zero] at heq
      have hp1 : p 1 = p 0 := by linarith
      have hp2 : p 2 = 0 := by nlinarith [hpsq, hp1]
      have hp_eq : p = (p 0) • (![1, 1, 0] : Fin 3 → ℝ) := by
        ext i; fin_cases i <;> simp [hp1, hp2]
      have hMp : ((M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) p) 0 > 0 := by
        rw [hp_eq, map_smul, Pi.smul_apply, smul_eq_mul]
        exact mul_pos hp0 h0
      exact lt_asymm hMp (mem_negLightCone_iff.mp hneg).2.2

/-- Explicit matrix constructor for elements of `O13` preserving $Q_+^2$. -/
noncomputable def o13OfMatrix (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ)
    (hAB : A * B = 1) (hBA : B * A = 1)
    (hiso : ∀ u v, minkowski3Inner (A.mulVec u) (A.mulVec v) = minkowski3Inner u v) : O13 :=
  ⟨{ toFun := A.mulVec
     invFun := B.mulVec
     left_inv := fun v ↦ by rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
     right_inv := fun v ↦ by rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
     map_add' := fun u v ↦ Matrix.mulVec_add A u v
     map_smul' := fun c u ↦ Matrix.mulVec_smul A c u },
   LinearMap.BilinForm.mem_isometryGroup_iff.mpr hiso⟩

@[simp] lemma o13OfMatrix_apply (A B : Matrix (Fin 3) (Fin 3) ℝ) (hAB : A * B = 1)
    (hBA : B * A = 1)
    (hiso : ∀ u v, minkowski3Inner (A.mulVec u) (A.mulVec v) = minkowski3Inner u v)
    (v : Fin 3 → ℝ) :
    (o13OfMatrix A B hAB hBA hiso : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) v = A.mulVec v := by rfl

/-- Rotation in the spacelike `(x₁, x₂)` plane (`M₁(φ)` from the paper). -/
noncomputable def rotMat23 (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, Real.cos φ, -Real.sin φ], ![0, Real.sin φ, Real.cos φ]]

/-- Parabolic null rotation fixing `e₂ = (1, 1, 0)` (`M₂(φ)` from the paper). -/
noncomputable def parabMat2 (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 + φ ^ 2 / 2, -φ ^ 2 / 2, -φ],
              ![φ ^ 2 / 2, 1 - φ ^ 2 / 2, -φ],
              ![-φ, φ, 1]]

/-- Hyperbolic boost in the `(x₀, x₁)` plane (`M₃(φ)` from the paper). -/
noncomputable def boostMat12 (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Real.cosh φ, Real.sinh φ, 0], ![Real.sinh φ, Real.cosh φ, 0], ![0, 0, 1]]

private lemma rotMat23_mul (φ ψ : ℝ) : rotMat23 φ * rotMat23 ψ = rotMat23 (φ + ψ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotMat23, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring

private lemma parabMat2_mul (φ ψ : ℝ) : parabMat2 φ * parabMat2 ψ = parabMat2 (φ + ψ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [parabMat2, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private lemma boostMat12_mul (φ ψ : ℝ) : boostMat12 φ * boostMat12 ψ = boostMat12 (φ + ψ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [boostMat12, Matrix.mul_apply, Fin.sum_univ_three, Real.cosh_add, Real.sinh_add] <;> ring

private lemma rotMat23_zero : rotMat23 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat23]

private lemma parabMat2_zero : parabMat2 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [parabMat2]

private lemma boostMat12_zero : boostMat12 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [boostMat12]

@[simp] lemma rotMat23_mulVec (φ : ℝ) (v : Fin 3 → ℝ) :
    (rotMat23 φ).mulVec v =
      ![v 0, Real.cos φ * v 1 - Real.sin φ * v 2, Real.sin φ * v 1 + Real.cos φ * v 2] := by
  ext i; fin_cases i <;>
    simp [rotMat23, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]

@[simp] lemma parabMat2_mulVec (φ : ℝ) (v : Fin 3 → ℝ) :
    (parabMat2 φ).mulVec v =
      ![(1 + φ ^ 2 / 2) * v 0 - (φ ^ 2 / 2) * v 1 - φ * v 2,
        (φ ^ 2 / 2) * v 0 + (1 - φ ^ 2 / 2) * v 1 - φ * v 2,
        -φ * v 0 + φ * v 1 + v 2] := by
  ext i; fin_cases i <;>
    simp [parabMat2, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

@[simp] lemma boostMat12_mulVec (φ : ℝ) (v : Fin 3 → ℝ) :
    (boostMat12 φ).mulVec v =
      ![Real.cosh φ * v 0 + Real.sinh φ * v 1,
        Real.sinh φ * v 0 + Real.cosh φ * v 1, v 2] := by
  ext i; fin_cases i <;>
    simp [boostMat12, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- `rotMat23 φ` as an element of $O_1^+(3)$. -/
noncomputable def rotIso23 (φ : ℝ) : O13 :=
  o13OfMatrix (rotMat23 φ) (rotMat23 (-φ))
    (by rw [rotMat23_mul, add_neg_cancel, rotMat23_zero])
    (by rw [rotMat23_mul, neg_add_cancel, rotMat23_zero])
    (fun u v ↦ by
      simp only [minkowski3Inner_apply, rotMat23_mulVec, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have h := Real.cos_sq_add_sin_sq φ
      linear_combination (u 1 * v 1 + u 2 * v 2) * h)

@[simp] lemma rotIso23_apply (φ : ℝ) (v : Fin 3 → ℝ) :
    (rotIso23 φ : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) v = (rotMat23 φ).mulVec v := by
  simp [rotIso23]

/-- `parabMat2 φ` as an element of $O_1^+(3)$. -/
noncomputable def parabIso2 (φ : ℝ) : O13 :=
  o13OfMatrix (parabMat2 φ) (parabMat2 (-φ))
    (by rw [parabMat2_mul, add_neg_cancel, parabMat2_zero])
    (by rw [parabMat2_mul, neg_add_cancel, parabMat2_zero])
    (fun u v ↦ by
      simp only [minkowski3Inner_apply, parabMat2_mulVec, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring)

@[simp] lemma parabIso2_apply (φ : ℝ) (v : Fin 3 → ℝ) :
    (parabIso2 φ : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) v = (parabMat2 φ).mulVec v := by
  simp [parabIso2]

/-- `boostMat12 φ` as an element of $O_1^+(3)$. -/
noncomputable def boostIso12 (φ : ℝ) : O13 :=
  o13OfMatrix (boostMat12 φ) (boostMat12 (-φ))
    (by rw [boostMat12_mul, add_neg_cancel, boostMat12_zero])
    (by rw [boostMat12_mul, neg_add_cancel, boostMat12_zero])
    (fun u v ↦ by
      simp only [minkowski3Inner_apply, boostMat12_mulVec, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have h := Real.cosh_sq_sub_sinh_sq φ
      linear_combination (-u 0 * v 0 + u 1 * v 1) * h)

@[simp] lemma boostIso12_apply (φ : ℝ) (v : Fin 3 → ℝ) :
    (boostIso12 φ : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) v = (boostMat12 φ).mulVec v := by
  simp [boostIso12]

lemma isPosLightConeIsometry_rotIso23 (φ : ℝ) : IsPosLightConeIsometry (rotIso23 φ) := by
  rw [isPosLightConeIsometry_iff_pos_zero]
  simp

lemma isPosLightConeIsometry_parabIso2 (φ : ℝ) : IsPosLightConeIsometry (parabIso2 φ) := by
  rw [isPosLightConeIsometry_iff_pos_zero]
  simp

lemma isPosLightConeIsometry_boostIso12 (φ : ℝ) : IsPosLightConeIsometry (boostIso12 φ) := by
  rw [isPosLightConeIsometry_iff_pos_zero]
  simp only [boostIso12_apply, boostMat12_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Real.cosh_eq, Real.sinh_eq]
  linarith [Real.exp_pos φ]

lemma isPosLightConeIsometry_refl2 :
    IsPosLightConeIsometry
      (o13OfMatrix (Matrix.diagonal ![1, -1, 1]) (Matrix.diagonal ![1, -1, 1])
        (by ext i j; fin_cases i <;> fin_cases j <;> simp)
        (by ext i j; fin_cases i <;> fin_cases j <;> simp)
        (fun u v ↦ by
          simp only [minkowski3Inner_apply, Matrix.mulVec_diagonal, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          ring)) := by
  rw [isPosLightConeIsometry_iff_pos_zero]
  simp [Matrix.mulVec_diagonal]

/-- Skew-symmetry condition for the Lie algebra $\mathfrak{o}_1(3)$:
$\langle A u, v \rangle + \langle u, A v \rangle = 0$. -/
def IsSkewMinkowski3 (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ u v : Fin 3 → ℝ, minkowski3Inner (A.mulVec u) v + minkowski3Inner u (A.mulVec v) = 0

/-- First basis element $A_1$ of $\mathfrak{o}_1(3)$ (`rotations`). -/
def so13Basis1 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]]

/-- Second basis element $A_2$ of $\mathfrak{o}_1(3)$ (`parabolic null-rotations`). -/
def so13Basis2 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 1], ![0, 0, 1], ![1, -1, 0]]

/-- Third basis element $A_3$ of $\mathfrak{o}_1(3)$ (`hyperbolic boosts`). -/
def so13Basis3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]]

@[simp] lemma so13Basis1_mulVec (v : Fin 3 → ℝ) :
    so13Basis1.mulVec v = ![0, v 2, -v 1] := by
  ext i; fin_cases i <;> simp [so13Basis1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp] lemma so13Basis2_mulVec (v : Fin 3 → ℝ) :
    so13Basis2.mulVec v = ![v 2, v 2, v 0 - v 1] := by
  ext i; fin_cases i <;>
    simp [so13Basis2, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]

@[simp] lemma so13Basis3_mulVec (v : Fin 3 → ℝ) :
    so13Basis3.mulVec v = ![v 1, v 0, 0] := by
  ext i; fin_cases i <;> simp [so13Basis3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem isSkewMinkowski3_iff_entries (A : Matrix (Fin 3) (Fin 3) ℝ) :
    IsSkewMinkowski3 A ↔
      A 0 0 = 0 ∧ A 1 1 = 0 ∧ A 2 2 = 0 ∧
      A 0 1 = A 1 0 ∧ A 0 2 = A 2 0 ∧ A 1 2 = -A 2 1 := by
  constructor
  · intro hA
    let e0 : Fin 3 → ℝ := Pi.single 0 1
    let e1 : Fin 3 → ℝ := Pi.single 1 1
    let e2 : Fin 3 → ℝ := Pi.single 2 1
    have h00 := hA e0 e0; have h11 := hA e1 e1; have h22 := hA e2 e2
    have h01 := hA e0 e1; have h02 := hA e0 e2; have h12 := hA e1 e2
    simp [e0, e1, e2, minkowski3Inner_apply] at h00 h11 h22 h01 h02 h12
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h00, h11, h22, h01, h02, h12⟩ u v
    simp only [minkowski3Inner_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [h00, h11, h22, h01, h02, h12]
    ring

/-- Every matrix $A \in \mathfrak{o}_1(3)$ expands uniquely in the basis $\{A_1, A_2, A_3\}$. -/
theorem eq_so13Basis_combo {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsSkewMinkowski3 A) :
    ∃ a₁ a₂ a₃ : ℝ, A = a₁ • so13Basis1 + a₂ • so13Basis2 + a₃ • so13Basis3 := by
  obtain ⟨h00, h11, h22, h01, h02, h12⟩ := (isSkewMinkowski3_iff_entries A).mp hA
  refine ⟨A 1 2 - A 0 2, A 0 2, A 0 1, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [so13Basis1, so13Basis2, so13Basis3, h00, h11, h22, h01, h02, h12]

/-- If $M : \mathbb{R} \to O_1(3)$ satisfies $M(0) = 1$ and is differentiable at $0$ with
derivative $A$, then $A \in \mathfrak{o}_1(3)$. -/
theorem isSkewMinkowski3_of_hasDerivAt_o13 {M : ℝ → O13} {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hM0 : M 0 = 1)
    (hderiv : HasDerivAt
      (fun t ↦ ((M t : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)).toLinearMap).toMatrix') A 0) :
    IsSkewMinkowski3 A := by
  intro u v
  have hmat : ∀ (f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (w : Fin 3 → ℝ),
      f.toMatrix'.mulVec w = f w := fun f w ↦ LinearMap.toMatrix'_mulVec f w
  have hcurve : ∀ w : Fin 3 → ℝ,
      HasDerivAt (fun t ↦ (M t : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) w) (A.mulVec w) 0 := fun w ↦ by
    have hmul : HasDerivAt
        (fun t ↦ (((M t : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)).toLinearMap).toMatrix').mulVec w)
        (A.mulVec w) 0 := by
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      exact HasDerivAt.fun_sum fun j _ ↦
        ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hderiv i) j).mul_const (w j))
    simpa [hmat] using hmul
  have hconst : (fun t ↦ minkowski3Inner ((M t : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) u)
      ((M t : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) v)) = fun _ ↦ minkowski3Inner u v :=
    funext fun t ↦ o13_apply_inner (M t) u v
  have hd := hasDerivAt_minkowski3Inner (hcurve u) (hcurve v)
  rw [hconst] at hd
  have h0 := hd.unique (hasDerivAt_const 0 (minkowski3Inner u v))
  simpa [hM0] using h0

/-- Canonical timelike vector $e_1 = (1, 0, 0)$ (`\eqref{e_i}`). -/
def e1Vec : Fin 3 → ℝ := ![1, 0, 0]

/-- Canonical lightlike vector $e_2 = (1, 1, 0)$ (`\eqref{e_i}`). -/
def e2Vec : Fin 3 → ℝ := ![1, 1, 0]

/-- Canonical spacelike vector $e_3 = (0, 0, 1)$ (`\eqref{e_i}`). -/
def e3Vec : Fin 3 → ℝ := ![0, 0, 1]

@[simp] lemma e1Vec_def : e1Vec = ![1, 0, 0] := by rfl
@[simp] lemma e2Vec_def : e2Vec = ![1, 1, 0] := by rfl
@[simp] lemma e3Vec_def : e3Vec = ![0, 0, 1] := by rfl

lemma minkowski3Inner_e1Vec_self : minkowski3Inner e1Vec e1Vec = -1 := by
  simp [e1Vec, minkowski3Inner_apply]

lemma minkowski3Inner_e2Vec_self : minkowski3Inner e2Vec e2Vec = 0 := by
  simp [e2Vec, minkowski3Inner_apply]

lemma minkowski3Inner_e3Vec_self : minkowski3Inner e3Vec e3Vec = 1 := by
  simp [e3Vec, minkowski3Inner_apply]

private lemma exists_rot_align (x y : ℝ) :
    ∃ φ : ℝ, Real.cos φ * x - Real.sin φ * y = Real.sqrt (x ^ 2 + y ^ 2) ∧
      Real.sin φ * x + Real.cos φ * y = 0 := by
  by_cases h0 : x ^ 2 + y ^ 2 = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    refine ⟨0, ?_, ?_⟩ <;> simp [hx, hy]
  · set r := Real.sqrt (x ^ 2 + y ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h0))
    have hrsq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
    have hxc : x / r ∈ Set.Icc (-1 : ℝ) 1 := by
      have : (x / r) ^ 2 ≤ 1 := by
        rw [div_pow, hrsq, div_le_one (by nlinarith)]; nlinarith [sq_nonneg y]
      exact abs_le.mp (sq_le_one_iff_abs_le_one _ |>.mp this)
    let θ := Real.arccos (x / r)
    have hcos : Real.cos θ = x / r := Real.cos_arccos hxc.1 hxc.2
    have hsin_sq : Real.sin θ ^ 2 = (y / r) ^ 2 := by
      have := Real.cos_sq_add_sin_sq θ
      rw [hcos, div_pow, hrsq] at this
      rw [div_pow, hrsq]
      field_simp at this ⊢; linarith
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    by_cases hy : 0 ≤ y
    · have hsin : Real.sin θ = y / r := by
        nlinarith [sq_nonneg (Real.sin θ - y / r), div_nonneg hy hr.le, hsin_nn]
      refine ⟨-θ, ?_, ?_⟩
      · rw [Real.cos_neg, Real.sin_neg, hcos, hsin]; field_simp; linarith
      · rw [Real.cos_neg, Real.sin_neg, hcos, hsin]; field_simp; ring
    · have hy_neg : y ≤ 0 := le_of_not_ge hy
      have hsin : Real.sin θ = -(y / r) := by
        have hyn : 0 ≤ -(y / r) := by
          rw [← neg_div]; exact div_nonneg (neg_nonneg.mpr hy_neg) hr.le
        nlinarith [sq_nonneg (Real.sin θ - (-(y / r))), hsin_nn, hyn]
      refine ⟨θ, ?_, ?_⟩
      · rw [hcos, hsin]; field_simp; linarith
      · rw [hcos, hsin]; field_simp; ring

/-- **Orbit reduction for $O_1^+(3)$**: any nonzero vector $v \in \mathbb{R}_1^3 \setminus \{0\}$
can be mapped by an isometry $M \in O_1^+(3)$ preserving $Q_+^2$ to $(\sigma a) e_i$, where
$a > 0$, $\sigma \in \{1, -1\}$, and $i = 1, 2, 3$ according as $v$ is timelike, lightlike, or
spacelike (with $\sigma = 1$ when $v$ is spacelike or future-pointing). -/
theorem exists_posLightConeIsometry_map_eq {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    ∃ (M : O13), IsPosLightConeIsometry M ∧
      ∃ (a : ℝ) (σ : ℝ), 0 < a ∧ (σ = 1 ∨ σ = -1) ∧
        ((TauCeti.Manifold.IsTimelikeVec minkowski3Bilin v ∧
          (M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) v = (σ * a) • e1Vec) ∨
         (TauCeti.Manifold.IsNullVec minkowski3Bilin v ∧
          (M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) v = (σ * a) • e2Vec) ∨
         (TauCeti.Manifold.IsSpacelikeVec minkowski3Bilin v ∧ σ = 1 ∧
          (M : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) v = a • e3Vec)) := by
  obtain ⟨φ, hφ1, hφ2⟩ := exists_rot_align (v 1) (v 2)
  set r := Real.sqrt (v 1 ^ 2 + v 2 ^ 2)
  set w := (rotIso23 φ : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) v
  have hw0 : w 0 = v 0 := by simp [w]
  have hw1 : w 1 = r := by simpa [w] using hφ1
  have hw2 : w 2 = 0 := by simpa [w] using hφ2
  have hrsq : r ^ 2 = v 1 ^ 2 + v 2 ^ 2 := Real.sq_sqrt (by positivity)
  rcases TauCeti.Manifold.isSpacelikeVec_or_isTimelikeVec_or_isNullVec minkowski3Bilin v with
    hsp | htm | hnl
  · -- Spacelike: `0 < -v 0 ^ 2 + r ^ 2`, so `|v 0| < r`
    have hlt : v 0 ^ 2 < r ^ 2 := by
      rw [TauCeti.Manifold.isSpacelikeVec_iff, minkowski3Inner_bilin, minkowski3Inner_apply] at hsp
      linarith
    have hrpos : 0 < r := by nlinarith [Real.sqrt_nonneg (v 1 ^ 2 + v 2 ^ 2)]
    set a := Real.sqrt (r ^ 2 - v 0 ^ 2)
    have ha : 0 < a := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
    have hasq : a ^ 2 = r ^ 2 - v 0 ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hlt.le)
    have hc_pos : 0 < (r - v 0) / a := by
      have : v 0 < r := by nlinarith [abs_lt_of_sq_lt_sq' hlt hrpos.le]
      exact div_pos (sub_pos.mpr this) ha
    have hc_inv : ((r - v 0) / a)⁻¹ = (r + v 0) / a := by
      have hne : r - v 0 ≠ 0 := by
        have := abs_lt_of_sq_lt_sq' hlt hrpos.le; linarith
      field_simp [ha.ne', hne]; linarith
    set ψ := Real.log ((r - v 0) / a)
    have hcosh : Real.cosh ψ = r / a := by
      rw [Real.cosh_eq, Real.exp_log hc_pos, Real.exp_neg, Real.exp_log hc_pos, hc_inv]
      ring
    have hsinh : Real.sinh ψ = -v 0 / a := by
      rw [Real.sinh_eq, Real.exp_log hc_pos, Real.exp_neg, Real.exp_log hc_pos, hc_inv]
      ring
    let M1 := boostIso12 ψ * rotIso23 φ
    have hM1 : IsPosLightConeIsometry M1 :=
      isPosLightConeIsometry_mul
        (isPosLightConeIsometry_boostIso12 ψ) (isPosLightConeIsometry_rotIso23 φ)
    let M := rotIso23 (Real.pi / 2) * M1
    refine ⟨M, isPosLightConeIsometry_mul (isPosLightConeIsometry_rotIso23 _) hM1, a, 1, ha,
      Or.inl rfl, Or.inr (Or.inr ⟨hsp, rfl, ?_⟩)⟩
    have hm1 : (M1 : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) v = ![0, a, 0] := by
      change (boostIso12 ψ : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) w = ![0, a, 0]
      simp only [boostIso12_apply, boostMat12_mulVec, hw0, hw1, hw2, hcosh, hsinh]
      ext i; fin_cases i
      · simp; field_simp [ha.ne']; ring
      · simp; field_simp [ha.ne']; linarith
      · simp
    change (rotIso23 (Real.pi / 2) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ))
      ((M1 : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) v) = a • e3Vec
    rw [hm1]
    ext i; fin_cases i <;> simp [e3Vec]
  · -- Timelike: `-v 0 ^ 2 + r ^ 2 < 0`, so `r < |v 0|`
    have hlt : r ^ 2 < v 0 ^ 2 := by
      rw [TauCeti.Manifold.isTimelikeVec_iff, minkowski3Inner_bilin, minkowski3Inner_apply] at htm
      linarith
    have hv0ne : v 0 ≠ 0 := fun h0 ↦ by rw [h0] at hlt; nlinarith [sq_nonneg r]
    set a := Real.sqrt (v 0 ^ 2 - r ^ 2)
    have ha : 0 < a := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
    have hasq : a ^ 2 = v 0 ^ 2 - r ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hlt.le)
    let σ : ℝ := if 0 < v 0 then 1 else -1
    have hσ : σ = 1 ∨ σ = -1 := by by_cases h : 0 < v 0 <;> simp [σ, h]
    have hσsq : σ ^ 2 = 1 := by rcases hσ with h | h <;> simp [h]
    have hσv0 : 0 < σ * v 0 := by
      by_cases h : 0 < v 0
      · simp [σ, h]
      · have := lt_of_le_of_ne (not_lt.mp h) hv0ne; simp [σ, h]; linarith
    have hr_lt : r < σ * v 0 := by
      have hsq' : r ^ 2 < (σ * v 0) ^ 2 := by
        calc r ^ 2 < v 0 ^ 2 := hlt
          _ = σ ^ 2 * v 0 ^ 2 := by rw [hσsq, one_mul]
          _ = (σ * v 0) ^ 2 := by ring
      exact (abs_lt_of_sq_lt_sq' hsq' hσv0.le).2
    have hdiff_pos : 0 < σ * v 0 - σ * r := by
      rcases hσ with h | h
      · rw [h, one_mul] at hr_lt ⊢; linarith
      · have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
        have h_abs : |σ * r| = r := by
          rw [h, abs_mul, abs_neg, abs_one, one_mul, abs_of_nonneg hr_nn]
        nlinarith [abs_lt.mp (by rw [h_abs]; exact hr_lt)]
    have hc_pos : 0 < (σ * v 0 - σ * r) / a := div_pos hdiff_pos ha
    have hc_inv : ((σ * v 0 - σ * r) / a)⁻¹ = (σ * v 0 + σ * r) / a := by
      have hprod : (σ * v 0 - σ * r) * (σ * v 0 + σ * r) = a ^ 2 := by
        calc (σ * v 0 - σ * r) * (σ * v 0 + σ * r) = σ ^ 2 * (v 0 ^ 2 - r ^ 2) := by ring
          _ = a ^ 2 := by rw [hσsq, one_mul, hasq]
      rw [inv_div, div_eq_div_iff hdiff_pos.ne' ha.ne']
      nlinarith [hprod]
    set ψ := Real.log ((σ * v 0 - σ * r) / a)
    have hcosh : Real.cosh ψ = (σ * v 0) / a := by
      rw [Real.cosh_eq, Real.exp_log hc_pos, Real.exp_neg, Real.exp_log hc_pos, hc_inv]; ring
    have hsinh : Real.sinh ψ = -(σ * r) / a := by
      rw [Real.sinh_eq, Real.exp_log hc_pos, Real.exp_neg, Real.exp_log hc_pos, hc_inv]; ring
    let M := boostIso12 ψ * rotIso23 φ
    refine ⟨M, isPosLightConeIsometry_mul (isPosLightConeIsometry_boostIso12 ψ)
      (isPosLightConeIsometry_rotIso23 φ), a, σ, ha, hσ, Or.inl ⟨htm, ?_⟩⟩
    change (boostIso12 ψ : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) w = (σ * a) • e1Vec
    simp only [boostIso12_apply, boostMat12_mulVec, hw0, hw1, hw2, hcosh, hsinh]
    ext i; fin_cases i
    · have h0 : σ * v 0 / a * v 0 + -(σ * r) / a * r = σ * a * 1 := by
        have hnum : σ * v 0 ^ 2 - σ * r ^ 2 = σ * a ^ 2 := by
          calc σ * v 0 ^ 2 - σ * r ^ 2 = σ * (v 0 ^ 2 - r ^ 2) := by ring
            _ = σ * a ^ 2 := by rw [hasq]
        field_simp [ha.ne']
        linarith [hnum]
      simpa [e1Vec] using h0
    · have h1 : -(σ * r) / a * v 0 + σ * v 0 / a * r = σ * a * 0 := by ring
      simpa [e1Vec] using h1
    · simp [e1Vec]
  · -- Null: `v 0 ^ 2 = r ^ 2`, `v ≠ 0` so `r > 0`
    have hsq : r ^ 2 = v 0 ^ 2 := by
      rw [TauCeti.Manifold.isNullVec_iff, minkowski3Inner_bilin, minkowski3Inner_apply] at hnl
      linarith
    have hr0 : r ≠ 0 := fun h ↦ hv (by
      have h0 : v 0 = 0 := by rw [h] at hsq; nlinarith [sq_nonneg (v 0)]
      have h12 : v 1 = 0 ∧ v 2 = 0 := by
        rw [h] at hrsq; exact ⟨by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)],
          by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]⟩
      ext i; fin_cases i <;> [exact h0; exact h12.1; exact h12.2])
    have hrpos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
    let σ : ℝ := if 0 < v 0 then 1 else -1
    have hv0_eq : v 0 = σ * r := by
      by_cases h : 0 < v 0
      · simp [σ, h]; nlinarith [hrpos, h, hsq]
      · have hv0neg : v 0 < 0 := lt_of_le_of_ne (not_lt.mp h) (fun h0 ↦ hr0 (by
          rw [h0] at hsq; nlinarith))
        simp [σ, h]; nlinarith [hrpos, hv0neg, hsq]
    have hcosh : Real.cosh (-Real.log r) = (r + r⁻¹) / 2 := by
      rw [Real.cosh_neg, Real.cosh_eq, Real.exp_log hrpos, Real.exp_neg, Real.exp_log hrpos]
    have hsinh : Real.sinh (-Real.log r) = (r⁻¹ - r) / 2 := by
      rw [Real.sinh_neg, Real.sinh_eq, Real.exp_log hrpos, Real.exp_neg, Real.exp_log hrpos]; ring
    by_cases hpos : 0 < v 0
    · refine ⟨boostIso12 (-Real.log r) * rotIso23 φ,
        isPosLightConeIsometry_mul
          (isPosLightConeIsometry_boostIso12 _) (isPosLightConeIsometry_rotIso23 _),
        1, 1, one_pos, Or.inl rfl, Or.inr (Or.inl ⟨hnl, ?_⟩)⟩
      change (boostIso12 (-Real.log r) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) w = (1 * 1) • e2Vec
      have hv0_r : v 0 = r := by simpa [σ, hpos] using hv0_eq
      simp only [boostIso12_apply, boostMat12_mulVec, hw0, hw1, hw2, hv0_r, hcosh, hsinh]
      ext i; fin_cases i
      · simp [e2Vec]; field_simp [hrpos.ne']; ring
      · simp [e2Vec]; field_simp [hrpos.ne']; ring
      · simp [e2Vec]
    · have hv0_nr : v 0 = -r := by simpa [σ, hpos] using hv0_eq
      refine ⟨boostIso12 (-Real.log r) * rotIso23 Real.pi * rotIso23 φ,
        isPosLightConeIsometry_mul (isPosLightConeIsometry_mul (isPosLightConeIsometry_boostIso12 _)
          (isPosLightConeIsometry_rotIso23 _)) (isPosLightConeIsometry_rotIso23 _),
        1, -1, one_pos, Or.inr rfl, Or.inr (Or.inl ⟨hnl, ?_⟩)⟩
      have hw' : (rotIso23 Real.pi : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) w = ![-r, -r, 0] := by
        simp only [rotIso23_apply, rotMat23_mulVec, hw0, hw1, hw2, hv0_nr, Real.cos_pi,
          Real.sin_pi]
        ext i; fin_cases i <;> simp
      change (boostIso12 (-Real.log r) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ))
        ((rotIso23 Real.pi : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) w) = (-1 * 1) • e2Vec
      rw [hw']
      simp only [boostIso12_apply, boostMat12_mulVec, hcosh, hsinh]
      ext i; fin_cases i
      · simp [e2Vec]; field_simp [hrpos.ne']; ring
      · simp [e2Vec]; field_simp [hrpos.ne']; ring
      · simp [e2Vec]

/-! ### 3. Spacelike Curves on $Q_+^2$, Moving Frame $\{X, T, Y\}$, and Curvature -/

/-- A smooth ($C^\infty$) spacelike curve $X : I \to Q_+^2$ on an open interval $I$. -/
def IsSpacelikeCurveOn (X : ℝ → Fin 3 → ℝ) (I : Set ℝ) : Prop :=
  IsOpen I ∧ I.OrdConnected ∧ I.Nonempty ∧ ContDiffOn ℝ ∞ X I ∧
    (∀ u ∈ I, X u ∈ posLightCone) ∧
    (∀ u ∈ I, 0 < minkowski3Inner (deriv X u) (deriv X u))

lemma isSpacelikeCurveOn_iff {X : ℝ → Fin 3 → ℝ} {I : Set ℝ} :
    IsSpacelikeCurveOn X I ↔
      IsOpen I ∧ I.OrdConnected ∧ I.Nonempty ∧ ContDiffOn ℝ ∞ X I ∧
        (∀ u ∈ I, X u ∈ posLightCone) ∧
        (∀ u ∈ I, 0 < minkowski3Inner (deriv X u) (deriv X u)) := Iff.rfl

lemma IsSpacelikeCurveOn.mk {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (h1 : IsOpen I) (h2 : I.OrdConnected) (h3 : I.Nonempty) (h4 : ContDiffOn ℝ ∞ X I)
    (h5 : ∀ u ∈ I, X u ∈ posLightCone)
    (h6 : ∀ u ∈ I, 0 < minkowski3Inner (deriv X u) (deriv X u)) :
    IsSpacelikeCurveOn X I := ⟨h1, h2, h3, h4, h5, h6⟩

lemma IsSpacelikeCurveOn.isOpen {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (h : IsSpacelikeCurveOn X I) : IsOpen I := h.1
lemma IsSpacelikeCurveOn.ordConnected {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (h : IsSpacelikeCurveOn X I) : I.OrdConnected := h.2.1
lemma IsSpacelikeCurveOn.nonempty {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (h : IsSpacelikeCurveOn X I) : I.Nonempty := h.2.2.1
lemma IsSpacelikeCurveOn.contDiffOn {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (h : IsSpacelikeCurveOn X I) : ContDiffOn ℝ ∞ X I := h.2.2.2.1
lemma IsSpacelikeCurveOn.mem_posLightCone {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (h : IsSpacelikeCurveOn X I) {u : ℝ} (hu : u ∈ I) : X u ∈ posLightCone := h.2.2.2.2.1 u hu
lemma IsSpacelikeCurveOn.inner_deriv_pos {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (h : IsSpacelikeCurveOn X I) {u : ℝ} (hu : u ∈ I) :
    0 < minkowski3Inner (deriv X u) (deriv X u) := h.2.2.2.2.2 u hu

/-- Arc-length parametrization: $\langle X'(s), X'(s) \rangle = 1$ for all $s \in I$. -/
def IsUnitSpeedOn (X : ℝ → Fin 3 → ℝ) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, minkowski3Inner (deriv X s) (deriv X s) = 1

@[simp] lemma isUnitSpeedOn_iff {X : ℝ → Fin 3 → ℝ} {I : Set ℝ} :
    IsUnitSpeedOn X I ↔ ∀ s ∈ I, minkowski3Inner (deriv X s) (deriv X s) = 1 := Iff.rfl

/-- Unit tangent vector field $T(u) = X'(u) / \sqrt{\langle X'(u), X'(u) \rangle}$. -/
noncomputable def unitTangent (X : ℝ → Fin 3 → ℝ) (u : ℝ) : Fin 3 → ℝ :=
  (Real.sqrt (minkowski3Inner (deriv X u) (deriv X u)))⁻¹ • deriv X u

lemma unitTangent_def (X : ℝ → Fin 3 → ℝ) (u : ℝ) :
    unitTangent X u = (Real.sqrt (minkowski3Inner (deriv X u) (deriv X u)))⁻¹ • deriv X u := by
  rfl

lemma unitTangent_eq_deriv_of_unitSpeed {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hU : IsUnitSpeedOn X I) {s : ℝ} (hs : s ∈ I) : unitTangent X s = deriv X s := by
  rw [unitTangent, hU s hs, Real.sqrt_one, inv_one, one_smul]

/-- Arc-length derivative $dT/ds = \|X'(u)\|^{-1} T'(u)$ for an arbitrary spacelike curve. -/
noncomputable def arcDerivUnitTangent (X : ℝ → Fin 3 → ℝ) (u : ℝ) : Fin 3 → ℝ :=
  (Real.sqrt (minkowski3Inner (deriv X u) (deriv X u)))⁻¹ • deriv (unitTangent X) u

lemma arcDerivUnitTangent_def (X : ℝ → Fin 3 → ℝ) (u : ℝ) :
    arcDerivUnitTangent X u =
      (Real.sqrt (minkowski3Inner (deriv X u) (deriv X u)))⁻¹ • deriv (unitTangent X) u := by
  rfl

/-- Curvature $k(u) = -\frac{1}{2} \langle dT/ds, dT/ds \rangle$ of a spacelike curve on $Q_+^2$. -/
noncomputable def curvature (X : ℝ → Fin 3 → ℝ) (u : ℝ) : ℝ :=
  -(1 / 2) * minkowski3Inner (arcDerivUnitTangent X u) (arcDerivUnitTangent X u)

lemma curvature_def (X : ℝ → Fin 3 → ℝ) (u : ℝ) :
    curvature X u = -(1 / 2) * minkowski3Inner (arcDerivUnitTangent X u)
      (arcDerivUnitTangent X u) := by rfl

/-- Unique associated lightlike curve $Y(u) = k(u) X(u) - dT/ds(u) \in Q_-^2$. -/
noncomputable def assocCurve (X : ℝ → Fin 3 → ℝ) (u : ℝ) : Fin 3 → ℝ :=
  curvature X u • X u - arcDerivUnitTangent X u

lemma assocCurve_def (X : ℝ → Fin 3 → ℝ) (u : ℝ) :
    assocCurve X u = curvature X u • X u - arcDerivUnitTangent X u := by rfl

lemma assocCurve_eq_of_unitSpeed {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) (hU : IsUnitSpeedOn X I) {s : ℝ} (hs : s ∈ I) :
    assocCurve X s = curvature X s • X s - deriv (deriv X) s := by
  have heq : unitTangent X =ᶠ[𝓝 s] deriv X := by
    filter_upwards [hX.1.mem_nhds hs] with t ht
    exact unitTangent_eq_deriv_of_unitSpeed hU ht
  rw [assocCurve, arcDerivUnitTangent, hU s hs, Real.sqrt_one, inv_one, one_smul,
    heq.deriv_eq]

private lemma contDiffOn_deriv_of_isSpacelike {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) : ContDiffOn ℝ ∞ (deriv X) I := by
  have h1 : ContDiffOn ℝ (∞ + 1) X I := by simpa using hX.2.2.2.1
  exact h1.deriv_of_isOpen hX.1 (by simp)

lemma IsSpacelikeCurveOn.hasDerivAt_X {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) {u : ℝ} (hu : u ∈ I) :
    HasDerivAt X (deriv X u) u :=
  ((hX.2.2.2.1.differentiableOn (by simp)) u hu).differentiableAt (hX.1.mem_nhds hu) |>.hasDerivAt

lemma IsSpacelikeCurveOn.hasDerivAt_deriv_X {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) {u : ℝ} (hu : u ∈ I) :
    HasDerivAt (deriv X) (deriv (deriv X) u) u :=
  (((contDiffOn_deriv_of_isSpacelike hX).differentiableOn (by simp)) u hu).differentiableAt
    (hX.1.mem_nhds hu) |>.hasDerivAt

lemma IsSpacelikeCurveOn.minkowski3Inner_X_deriv_eq_zero {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) {u : ℝ} (hu : u ∈ I) :
    minkowski3Inner (X u) (deriv X u) = 0 := by
  have hconst : (fun t ↦ minkowski3Inner (X t) (X t)) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hX.1.mem_nhds hu] with t ht
    exact (mem_posLightCone_iff.mp (hX.2.2.2.2.1 t ht)).2.1
  have h0 := hasDerivAt_minkowski3Inner (hX.hasDerivAt_X hu) (hX.hasDerivAt_X hu)
  have h1 := h0.unique ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hconst)
  rw [minkowski3Inner_comm (deriv X u) (X u)] at h1
  linarith

lemma IsSpacelikeCurveOn.minkowski3Inner_X_deriv2 {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) {u : ℝ} (hu : u ∈ I) :
    minkowski3Inner (X u) (deriv (deriv X) u) = -minkowski3Inner (deriv X u) (deriv X u) := by
  have hconst : (fun t ↦ minkowski3Inner (X t) (deriv X t)) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hX.1.mem_nhds hu] with t ht
    exact hX.minkowski3Inner_X_deriv_eq_zero ht
  have h0 := hasDerivAt_minkowski3Inner (hX.hasDerivAt_X hu) (hX.hasDerivAt_deriv_X hu)
  have h1 := h0.unique ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hconst)
  linarith

lemma IsSpacelikeCurveOn.hasDerivAt_unitTangent {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) {u : ℝ} (hu : u ∈ I) :
    let p := minkowski3Inner (deriv X u) (deriv X u)
    let q := minkowski3Inner (deriv X u) (deriv (deriv X) u)
    HasDerivAt (unitTangent X)
      ((Real.sqrt p)⁻¹ • deriv (deriv X) u - (q * (Real.sqrt p)⁻¹ ^ 3) • deriv X u) u := by
  intro p q
  set g : ℝ → ℝ := fun t ↦ minkowski3Inner (deriv X t) (deriv X t)
  have hg : HasDerivAt g (2 * q) u := by
    have h0 := hasDerivAt_minkowski3Inner (hX.hasDerivAt_deriv_X hu) (hX.hasDerivAt_deriv_X hu)
    rw [minkowski3Inner_comm (deriv (deriv X) u) (deriv X u), ← two_mul] at h0
    exact h0
  have hgp : 0 < g u := hX.2.2.2.2.2 u hu
  have hsqrt : HasDerivAt (fun t ↦ Real.sqrt (g t)) (2 * q / (2 * Real.sqrt (g u))) u :=
    hg.sqrt hgp.ne'
  have hinv : HasDerivAt (fun t ↦ (Real.sqrt (g t))⁻¹)
      (-(2 * q / (2 * Real.sqrt (g u))) / Real.sqrt (g u) ^ 2) u :=
    hsqrt.inv (Real.sqrt_pos.mpr hgp).ne'
  have hsmul := hinv.smul (hX.hasDerivAt_deriv_X hu)
  refine hsmul.congr_deriv ?_
  have hsq : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hgp).ne'
  rw [sub_eq_add_neg]
  congr 1
  rw [← neg_smul]
  congr 1
  change -(2 * q / (2 * Real.sqrt p)) / Real.sqrt p ^ 2 = -(q * (Real.sqrt p)⁻¹ ^ 3)
  field_simp [hsq]

/-- Expression `\eqref{c1e5}` for the curvature in an arbitrary parameter $u$. -/
theorem curvature_eq_c1e5 {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) {u : ℝ} (hu : u ∈ I) :
    curvature X u =
      ((minkowski3Inner (deriv X u) (deriv (deriv X) u)) ^ 2 -
        minkowski3Inner (deriv X u) (deriv X u) *
          minkowski3Inner (deriv (deriv X) u) (deriv (deriv X) u)) /
      (2 * (minkowski3Inner (deriv X u) (deriv X u)) ^ 3) := by
  have hp : 0 < minkowski3Inner (deriv X u) (deriv X u) := hX.2.2.2.2.2 u hu
  have hsp : Real.sqrt (minkowski3Inner (deriv X u) (deriv X u)) ^ 2 =
      minkowski3Inner (deriv X u) (deriv X u) := Real.sq_sqrt hp.le
  have hdT := (hX.hasDerivAt_unitTangent hu).deriv
  have hT_s : arcDerivUnitTangent X u =
      (Real.sqrt (minkowski3Inner (deriv X u) (deriv X u)))⁻¹ ^ 2 • deriv (deriv X) u -
        (minkowski3Inner (deriv X u) (deriv (deriv X) u) *
          (Real.sqrt (minkowski3Inner (deriv X u) (deriv X u)))⁻¹ ^ 4) • deriv X u := by
    rw [arcDerivUnitTangent, hdT, smul_sub, smul_smul, smul_smul]
    congr 1 <;> congr 1 <;> ring
  have hinner_sub : ∀ a b : Fin 3 → ℝ,
      minkowski3Inner (a - b) (a - b) =
        minkowski3Inner a a - 2 * minkowski3Inner a b + minkowski3Inner b b := fun a b ↦ by
    simp only [minkowski3Inner_sub_left, minkowski3Inner_sub_right, minkowski3Inner_comm b a]
    ring
  rw [curvature, hT_s, hinner_sub]
  simp only [minkowski3Inner_smul_left, minkowski3Inner_smul_right,
    minkowski3Inner_comm (deriv (deriv X) u) (deriv X u)]
  have h4 : (Real.sqrt (minkowski3Inner (deriv X u) (deriv X u)))⁻¹ ^ 2 =
      (minkowski3Inner (deriv X u) (deriv X u))⁻¹ := by
    rw [inv_pow, hsp]
  have h8 : (Real.sqrt (minkowski3Inner (deriv X u) (deriv X u)))⁻¹ ^ 4 =
      (minkowski3Inner (deriv X u) (deriv X u))⁻¹ ^ 2 := by
    rw [show (Real.sqrt (minkowski3Inner (deriv X u) (deriv X u)))⁻¹ ^ 4 =
      ((Real.sqrt (minkowski3Inner (deriv X u) (deriv X u)))⁻¹ ^ 2) ^ 2 by ring, h4]
  rw [h4, h8]
  field_simp [hp.ne']
  ring

lemma minkowski3Inner_unitTangent_self {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) {u : ℝ} (hu : u ∈ I) :
    minkowski3Inner (unitTangent X u) (unitTangent X u) = 1 := by
  set p := minkowski3Inner (deriv X u) (deriv X u)
  have hp : 0 < p := hX.2.2.2.2.2 u hu
  rw [unitTangent, minkowski3Inner_smul_left, minkowski3Inner_smul_right]
  change (Real.sqrt p)⁻¹ * ((Real.sqrt p)⁻¹ * p) = 1
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']

lemma minkowski3Inner_X_unitTangent {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) {u : ℝ} (hu : u ∈ I) :
    minkowski3Inner (X u) (unitTangent X u) = 0 := by
  rw [unitTangent, minkowski3Inner_smul_right, hX.minkowski3Inner_X_deriv_eq_zero hu, mul_zero]

lemma minkowski3Inner_unitTangent_arcDeriv {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) {u : ℝ} (hu : u ∈ I) :
    minkowski3Inner (unitTangent X u) (arcDerivUnitTangent X u) = 0 := by
  have hp : 0 < minkowski3Inner (deriv X u) (deriv X u) := hX.2.2.2.2.2 u hu
  have hdT := (hX.hasDerivAt_unitTangent hu).deriv
  rw [arcDerivUnitTangent, hdT, unitTangent]
  simp only [minkowski3Inner_sub_right, minkowski3Inner_smul_left, minkowski3Inner_smul_right]
  have hsq : Real.sqrt (minkowski3Inner (deriv X u) (deriv X u)) ^ 2 =
      minkowski3Inner (deriv X u) (deriv X u) := Real.sq_sqrt hp.le
  have hsne : Real.sqrt (minkowski3Inner (deriv X u) (deriv X u)) ≠ 0 :=
    (Real.sqrt_pos.mpr hp).ne'
  field_simp [hp.ne', hsne]
  rw [hsq, sub_self, mul_zero, mul_zero]

lemma minkowski3Inner_X_arcDeriv {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) {u : ℝ} (hu : u ∈ I) :
    minkowski3Inner (X u) (arcDerivUnitTangent X u) = -1 := by
  have hp : 0 < minkowski3Inner (deriv X u) (deriv X u) := hX.2.2.2.2.2 u hu
  have hdT := (hX.hasDerivAt_unitTangent hu).deriv
  rw [arcDerivUnitTangent, hdT]
  simp only [minkowski3Inner_sub_right, minkowski3Inner_smul_right,
    hX.minkowski3Inner_X_deriv_eq_zero hu, hX.minkowski3Inner_X_deriv2 hu]
  have hsq : Real.sqrt (minkowski3Inner (deriv X u) (deriv X u)) ^ 2 =
      minkowski3Inner (deriv X u) (deriv X u) := Real.sq_sqrt hp.le
  field_simp [hp.ne', (Real.sqrt_pos.mpr hp).ne']
  rw [show Real.sqrt (minkowski3Inner (deriv X u) (deriv X u)) ^ 4 =
    (Real.sqrt (minkowski3Inner (deriv X u) (deriv X u)) ^ 2) ^ 2 by ring, hsq]
  ring

/-- Defining properties of the associated lightlike curve $Y(u)$:
$\langle Y, Y \rangle = 0$, $\langle Y, T \rangle = 0$, $\langle X, Y \rangle = 1$,
and $Y \in Q_-^2$. -/
theorem minkowski3Inner_assocCurve_self {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) {u : ℝ} (hu : u ∈ I) :
    minkowski3Inner (assocCurve X u) (assocCurve X u) = 0 := by
  rw [assocCurve]
  set c := curvature X u
  set x := X u
  set d := arcDerivUnitTangent X u
  have hXX : minkowski3Inner x x = 0 := (mem_posLightCone_iff.mp (hX.2.2.2.2.1 u hu)).2.1
  have hXd : minkowski3Inner x d = -1 := minkowski3Inner_X_arcDeriv hX hu
  have hc : c = -(1 / 2) * minkowski3Inner d d := rfl
  simp only [minkowski3Inner_sub_left, minkowski3Inner_sub_right, minkowski3Inner_smul_left,
    minkowski3Inner_smul_right]
  rw [minkowski3Inner_comm d x, hXX, hXd, hc]
  ring

theorem minkowski3Inner_assocCurve_unitTangent {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) {u : ℝ} (hu : u ∈ I) :
    minkowski3Inner (assocCurve X u) (unitTangent X u) = 0 := by
  rw [assocCurve]
  have h1 := minkowski3Inner_X_unitTangent hX hu
  have h2 := minkowski3Inner_unitTangent_arcDeriv hX hu
  simp only [minkowski3Inner_sub_left, minkowski3Inner_smul_left]
  rw [h1, minkowski3Inner_comm, h2]
  ring

theorem minkowski3Inner_X_assocCurve {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) {u : ℝ} (hu : u ∈ I) :
    minkowski3Inner (X u) (assocCurve X u) = 1 := by
  rw [assocCurve]
  have h1 := (mem_posLightCone_iff.mp (hX.2.2.2.2.1 u hu)).2.1
  have h2 := minkowski3Inner_X_arcDeriv hX hu
  simp only [minkowski3Inner_sub_right, minkowski3Inner_smul_right]
  rw [h1, h2]
  ring

theorem assocCurve_mem_negLightCone {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) {u : ℝ} (hu : u ∈ I) :
    assocCurve X u ∈ negLightCone := by
  have h1 := minkowski3Inner_X_assocCurve hX hu
  have h0 := minkowski3Inner_assocCurve_self hX hu
  have hne : assocCurve X u ≠ 0 := fun h ↦ by
    rw [h, minkowski3Inner_apply] at h1; norm_num at h1
  have hlc : assocCurve X u ∈ lightCone := ⟨hne, h0⟩
  rcases lightCone_eq_union ▸ hlc with hpos | hneg
  · exfalso
    have hle := minkowski3Inner_nonpos_of_mem_posLightCone (hX.2.2.2.2.1 u hu) hpos
    linarith
  · exact hneg

/-- Coordinate expansion of any vector $w \in \mathbb{R}_1^3$ in the lightlike frame $\{X, T, Y\}$:
$w = \langle w, Y \rangle X + \langle w, T \rangle T + \langle w, X \rangle Y$. -/
theorem eq_frame_linearCombo {X T Y : Fin 3 → ℝ}
    (hXX : minkowski3Inner X X = 0) (hYY : minkowski3Inner Y Y = 0)
    (hTT : minkowski3Inner T T = 1) (hXT : minkowski3Inner X T = 0)
    (hTY : minkowski3Inner T Y = 0) (hXY : minkowski3Inner X Y = 1) (w : Fin 3 → ℝ) :
    w = minkowski3Inner w Y • X + minkowski3Inner w T • T + minkowski3Inner w X • Y := by
  let d := w - (minkowski3Inner w Y • X + minkowski3Inner w T • T + minkowski3Inner w X • Y)
  have hdX : minkowski3Inner d X = 0 := by
    dsimp only [d]
    simp only [minkowski3Inner_sub_left, minkowski3Inner_add_left, minkowski3Inner_smul_left]
    rw [minkowski3Inner_comm T X, minkowski3Inner_comm Y X, hXX, hXT, hXY]
    ring
  have hdT : minkowski3Inner d T = 0 := by
    dsimp only [d]
    simp only [minkowski3Inner_sub_left, minkowski3Inner_add_left, minkowski3Inner_smul_left]
    rw [minkowski3Inner_comm Y T, hXT, hTT, hTY]
    ring
  have hdY : minkowski3Inner d Y = 0 := by
    dsimp only [d]
    simp only [minkowski3Inner_sub_left, minkowski3Inner_add_left, minkowski3Inner_smul_left]
    rw [hXY, hTY, hYY]
    ring
  have hspan : Submodule.span ℝ (Set.range ![X, T, Y]) = ⊤ := by
    refine LinearIndependent.span_eq_top_of_card_eq_finrank ?_ (by simp)
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hx : minkowski3Inner (∑ j, c j • ![X, T, Y] j) X = 0 := by
      rw [hc, minkowski3Inner_zero_left]
    have ht : minkowski3Inner (∑ j, c j • ![X, T, Y] j) T = 0 := by
      rw [hc, minkowski3Inner_zero_left]
    have hy : minkowski3Inner (∑ j, c j • ![X, T, Y] j) Y = 0 := by
      rw [hc, minkowski3Inner_zero_left]
    rw [Fin.sum_univ_three] at hx ht hy
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, minkowski3Inner_add_left, minkowski3Inner_smul_left] at hx ht hy
    rw [minkowski3Inner_comm T X, hXT, minkowski3Inner_comm Y X, hXY, hXX] at hx
    rw [hXT, hTT, minkowski3Inner_comm Y T, hTY] at ht
    rw [hXY, hTY, hYY] at hy
    fin_cases i <;> dsimp <;> linarith
  have hzero : d = 0 := by
    refine PseudoEuclidean.eq_zero_of_forall_signedInner isCausalSignVec_minkowski3Sign fun v ↦ ?_
    have hv : v ∈ Submodule.span ℝ (Set.range ![X, T, Y]) := by rw [hspan]; trivial
    refine Submodule.span_induction ?_ (by simp [PseudoEuclidean.signedInner_apply]) ?_ ?_ hv
    · rintro _ ⟨j, rfl⟩; fin_cases j
      · rw [← minkowski3Inner_def]; exact hdX
      · rw [← minkowski3Inner_def]; exact hdT
      · rw [← minkowski3Inner_def]; exact hdY
    · intro u₁ u₂ _ _ h1 h2; rw [PseudoEuclidean.signedInner_add_right, h1, h2, add_zero]
    · intro a u _ hu; rw [PseudoEuclidean.signedInner_smul_right, hu, mul_zero]
  exact sub_eq_zero.mp hzero

/-- Uniqueness of the associated lightlike vector $Y$. -/
theorem eq_assocCurve_of_frame {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) {u : ℝ} (hu : u ∈ I) {W : Fin 3 → ℝ}
    (hWW : minkowski3Inner W W = 0) (hWT : minkowski3Inner W (unitTangent X u) = 0)
    (hXW : minkowski3Inner (X u) W = 1) : W = assocCurve X u := by
  have h := eq_frame_linearCombo (mem_posLightCone_iff.mp (hX.2.2.2.2.1 u hu)).2.1
    (minkowski3Inner_assocCurve_self hX hu) (minkowski3Inner_unitTangent_self hX hu)
    (minkowski3Inner_X_unitTangent hX hu)
    (by rw [minkowski3Inner_comm]; exact minkowski3Inner_assocCurve_unitTangent hX hu)
    (minkowski3Inner_X_assocCurve hX hu) W
  have hWY : minkowski3Inner W (assocCurve X u) = 0 := by
    have h1 := congrArg (fun v ↦ minkowski3Inner v W) h
    simp only [minkowski3Inner_add_left, minkowski3Inner_smul_left] at h1
    rw [hWW, minkowski3Inner_comm W (X u), hXW, minkowski3Inner_comm (unitTangent X u) W, hWT,
      minkowski3Inner_comm (assocCurve X u) W] at h1
    linarith
  rw [minkowski3Inner_comm W (X u)] at h
  rw [h, hWY, hWT, hXW, zero_smul, zero_smul, one_smul, zero_add, zero_add]

/-- Cross product orientation: for any lightlike frame $\{X, T, Y\}$, $X \times Y = \pm T$. -/
theorem minkowski3Cross_frame_eq_pos_or_neg {X T Y : Fin 3 → ℝ}
    (hXX : minkowski3Inner X X = 0) (hYY : minkowski3Inner Y Y = 0)
    (hTT : minkowski3Inner T T = 1) (hXT : minkowski3Inner X T = 0)
    (hTY : minkowski3Inner T Y = 0) (hXY : minkowski3Inner X Y = 1) :
    minkowski3Cross X Y = T ∨ minkowski3Cross X Y = -T := by
  have h1 := eq_frame_linearCombo hXX hYY hTT hXT hTY hXY (minkowski3Cross X Y)
  rw [minkowski3Inner_cross_right, minkowski3Inner_cross_left, zero_smul, zero_smul, zero_add,
    add_zero] at h1
  have hsq : minkowski3Inner (minkowski3Cross X Y) T ^ 2 = 1 := by
    have hn := minkowski3Inner_cross_self X Y
    rw [hXX, hYY, hXY] at hn
    conv_lhs => rw [← mul_one (minkowski3Inner (minkowski3Cross X Y) T ^ 2), ← hTT]
    have h2 : minkowski3Inner (minkowski3Cross X Y) (minkowski3Cross X Y) =
        minkowski3Inner (minkowski3Cross X Y) T ^ 2 * minkowski3Inner T T := by
      conv_lhs => rw [h1]
      simp [minkowski3Inner_apply]; ring
    linarith
  rcases sq_eq_one_iff.mp hsq with hpos | hneg
  · exact Or.inl (by rw [h1, hpos, one_smul])
  · exact Or.inr (by rw [h1, hneg, neg_one_smul])

/-- Frenet equation `\eqref{defk}` for a unit-speed curve: $T'(s) = k(s) X(s) - Y(s)$. -/
theorem hasDerivAt_unitTangent_of_unitSpeed {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) (hU : IsUnitSpeedOn X I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (unitTangent X) (curvature X s • X s - assocCurve X s) s := by
  have heq : unitTangent X =ᶠ[𝓝 s] deriv X := by
    filter_upwards [hX.1.mem_nhds hs] with t ht
    exact unitTangent_eq_deriv_of_unitSpeed hU ht
  have hd : HasDerivAt (unitTangent X) (deriv (deriv X) s) s :=
    (hX.hasDerivAt_deriv_X hs).congr_of_eventuallyEq heq
  rw [assocCurve_eq_of_unitSpeed hX hU hs]
  simpa only [sub_sub_cancel] using hd

/-- Smoothness of `curvature` and `assocCurve` on `I`. -/
lemma contDiffOn_curvature_of_isSpacelike {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) : ContDiffOn ℝ ∞ (curvature X) I := by
  have h1 : ContDiffOn ℝ ∞ (deriv X) I := contDiffOn_deriv_of_isSpacelike hX
  have h2 : ContDiffOn ℝ ∞ (deriv (deriv X)) I := by
    have : ContDiffOn ℝ (∞ + 1) (deriv X) I := by simpa using h1
    exact this.deriv_of_isOpen hX.1 (by simp)
  have h_eq : EqOn (curvature X) (fun u ↦
      ((minkowski3Inner (deriv X u) (deriv (deriv X) u)) ^ 2 -
        minkowski3Inner (deriv X u) (deriv X u) *
          minkowski3Inner (deriv (deriv X) u) (deriv (deriv X) u)) /
      (2 * (minkowski3Inner (deriv X u) (deriv X u)) ^ 3)) I :=
    fun u hu ↦ curvature_eq_c1e5 hX hu
  refine ContDiffOn.congr ?_ h_eq
  have hi : ∀ {f g : ℝ → Fin 3 → ℝ}, ContDiffOn ℝ ∞ f I → ContDiffOn ℝ ∞ g I →
      ContDiffOn ℝ ∞ (fun u ↦ minkowski3Inner (f u) (g u)) I := fun {f g} hf hg ↦ by
    have hc : ∀ (i : Fin 3) {h : ℝ → Fin 3 → ℝ}, ContDiffOn ℝ ∞ h I →
        ContDiffOn ℝ ∞ (fun u ↦ h u i) I := fun i {h} hh ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff.contDiffOn.comp
        hh (mapsTo_univ _ _)
    have heq : (fun u ↦ minkowski3Inner (f u) (g u)) =
        fun u ↦ -(f u 0 * g u 0) + f u 1 * g u 1 + f u 2 * g u 2 := by
      funext u; simp only [minkowski3Inner_apply]; ring
    rw [heq]
    exact ((((hc 0 hf).mul (hc 0 hg)).neg).add ((hc 1 hf).mul (hc 1 hg))).add
      ((hc 2 hf).mul (hc 2 hg))
  exact (((hi h1 h2).pow 2).sub ((hi h1 h1).mul (hi h2 h2))).div
    (contDiffOn_const.mul ((hi h1 h1).pow 3))
    (fun u hu ↦ by have := hX.2.2.2.2.2 u hu; positivity)

lemma contDiffOn_assocCurve_of_isSpacelike {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) (hU : IsUnitSpeedOn X I) :
    ContDiffOn ℝ ∞ (assocCurve X) I := by
  have h1 : ContDiffOn ℝ ∞ (deriv X) I := contDiffOn_deriv_of_isSpacelike hX
  have h2 : ContDiffOn ℝ ∞ (deriv (deriv X)) I := by
    have : ContDiffOn ℝ (∞ + 1) (deriv X) I := by simpa using h1
    exact this.deriv_of_isOpen hX.1 (by simp)
  exact ((contDiffOn_curvature_of_isSpacelike hX).smul hX.2.2.2.1).sub h2 |>.congr
    fun s hs ↦ assocCurve_eq_of_unitSpeed hX hU hs

/-- Frenet equation `\eqref{c4e3}` for `Y`: $Y'(s) = -k(s) T(s)$ for a unit-speed curve. -/
theorem hasDerivAt_assocCurve_of_unitSpeed {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) (hU : IsUnitSpeedOn X I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (assocCurve X) (-(curvature X s) • unitTangent X s) s := by
  have hYdiff : HasDerivAt (assocCurve X) (deriv (assocCurve X) s) s :=
    (((contDiffOn_assocCurve_of_isSpacelike hX hU).differentiableOn (by simp)) s
      hs).differentiableAt (hX.1.mem_nhds hs) |>.hasDerivAt
  have hTdiff := hasDerivAt_unitTangent_of_unitSpeed hX hU hs
  have hXdiff : HasDerivAt X (unitTangent X s) s := by
    rw [unitTangent_eq_deriv_of_unitSpeed hU hs]; exact hX.hasDerivAt_X hs
  have hXY_const : (fun t ↦ minkowski3Inner (X t) (assocCurve X t)) =ᶠ[𝓝 s] fun _ ↦ 1 := by
    filter_upwards [hX.1.mem_nhds hs] with t ht; exact minkowski3Inner_X_assocCurve hX ht
  have hYY_const : (fun t ↦ minkowski3Inner (assocCurve X t) (assocCurve X t)) =ᶠ[𝓝 s]
      fun _ ↦ 0 := by
    filter_upwards [hX.1.mem_nhds hs] with t ht; exact minkowski3Inner_assocCurve_self hX ht
  have hTY_const : (fun t ↦ minkowski3Inner (unitTangent X t) (assocCurve X t)) =ᶠ[𝓝 s]
      fun _ ↦ 0 := by
    filter_upwards [hX.1.mem_nhds hs] with t ht
    rw [minkowski3Inner_comm]; exact minkowski3Inner_assocCurve_unitTangent hX ht
  have hdXY := (hasDerivAt_minkowski3Inner hXdiff hYdiff).unique
    ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hXY_const)
  have hdYY := (hasDerivAt_minkowski3Inner hYdiff hYdiff).unique
    ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hYY_const)
  have hdTY := (hasDerivAt_minkowski3Inner hTdiff hYdiff).unique
    ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hTY_const)
  rw [minkowski3Inner_comm (unitTangent X s) (assocCurve X s),
    minkowski3Inner_assocCurve_unitTangent hX hs, zero_add] at hdXY
  rw [minkowski3Inner_comm (deriv (assocCurve X) s) (assocCurve X s)] at hdYY
  have hT'Y : minkowski3Inner (curvature X s • X s - assocCurve X s) (assocCurve X s) =
      curvature X s := by
    have h1 := minkowski3Inner_X_assocCurve hX hs
    have h0 := minkowski3Inner_assocCurve_self hX hs
    simp only [minkowski3Inner_sub_left, minkowski3Inner_smul_left, h1, h0]
    ring
  rw [hT'Y] at hdTY
  have hexp := eq_frame_linearCombo (mem_posLightCone_iff.mp (hX.2.2.2.2.1 s hs)).2.1
    (minkowski3Inner_assocCurve_self hX hs) (minkowski3Inner_unitTangent_self hX hs)
    (minkowski3Inner_X_unitTangent hX hs)
    (by rw [minkowski3Inner_comm]; exact minkowski3Inner_assocCurve_unitTangent hX hs)
    (minkowski3Inner_X_assocCurve hX hs) (deriv (assocCurve X) s)
  have h_X : minkowski3Inner (deriv (assocCurve X) s) (X s) = 0 := by
    rw [minkowski3Inner_comm]; exact hdXY
  have h_Y : minkowski3Inner (deriv (assocCurve X) s) (assocCurve X s) = 0 := by
    rw [minkowski3Inner_comm]; linarith
  have h_T : minkowski3Inner (deriv (assocCurve X) s) (unitTangent X s) = -curvature X s := by
    rw [minkowski3Inner_comm]; linarith
  rw [h_Y, h_T, h_X, zero_smul, zero_smul, zero_add, add_zero] at hexp
  rwa [← hexp]

/-! ### 4. Conic Sections on $Q_+^2$ and Closedness of Ellipses -/

/-- A spacelike curve on $Q_+^2$ is a parabola when $k \equiv 0$. -/
def IsParabolaOn (X : ℝ → Fin 3 → ℝ) (I : Set ℝ) : Prop :=
  IsSpacelikeCurveOn X I ∧ ∀ u ∈ I, curvature X u = 0

lemma isParabolaOn_iff {X : ℝ → Fin 3 → ℝ} {I : Set ℝ} :
    IsParabolaOn X I ↔ IsSpacelikeCurveOn X I ∧ ∀ u ∈ I, curvature X u = 0 := Iff.rfl

/-- A spacelike curve on $Q_+^2$ is an ellipse when $k$ is a negative constant. -/
def IsEllipseOn (X : ℝ → Fin 3 → ℝ) (I : Set ℝ) : Prop :=
  IsSpacelikeCurveOn X I ∧ ∃ k₀ < 0, ∀ u ∈ I, curvature X u = k₀

lemma isEllipseOn_iff {X : ℝ → Fin 3 → ℝ} {I : Set ℝ} :
    IsEllipseOn X I ↔ IsSpacelikeCurveOn X I ∧ ∃ k₀ < 0, ∀ u ∈ I, curvature X u = k₀ := Iff.rfl

/-- A spacelike curve on $Q_+^2$ is a hyperbola when $k$ is a positive constant. -/
def IsHyperbolaOn (X : ℝ → Fin 3 → ℝ) (I : Set ℝ) : Prop :=
  IsSpacelikeCurveOn X I ∧ ∃ k₀ > 0, ∀ u ∈ I, curvature X u = k₀

lemma isHyperbolaOn_iff {X : ℝ → Fin 3 → ℝ} {I : Set ℝ} :
    IsHyperbolaOn X I ↔ IsSpacelikeCurveOn X I ∧ ∃ k₀ > 0, ∀ u ∈ I, curvature X u = k₀ := Iff.rfl

/-- No periodic unit-speed spacelike curve on $Q_+^2$ is a hyperbola ($k \equiv k_0 > 0$). -/
theorem not_periodic_of_isHyperbolaOn {X : ℝ → Fin 3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hX : IsHyperbolaOn X Set.univ) (hU : IsUnitSpeedOn X Set.univ)
    (hper : Function.Periodic X L) : False := by
  obtain ⟨hXs, k₀, hk0, hcurv⟩ := hX
  let w : Fin 3 → ℝ := k₀ • X 0 + assocCurve X 0
  have hw_const : ∀ s : ℝ, k₀ • X s + assocCurve X s = w := by
    intro s
    have hd : ∀ t : ℝ, HasDerivAt (fun r ↦ k₀ • X r + assocCurve X r) 0 t := fun t ↦ by
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      have hx := (hasDerivAt_pi.mp (hXs.hasDerivAt_X (mem_univ t)) i).const_mul k₀
      have hy := hasDerivAt_pi.mp (hasDerivAt_assocCurve_of_unitSpeed hXs hU (mem_univ t)) i
      rw [unitTangent_eq_deriv_of_unitSpeed hU (mem_univ t), hcurv t (mem_univ t)] at hy
      exact (hx.fun_add hy).congr_deriv (by simp [Pi.smul_apply, smul_eq_mul])
    exact is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
      (fun t ↦ (hd t).deriv) s 0
  have hX_dd : ∀ s : ℝ, HasDerivAt (deriv X) ((2 * k₀) • X s - w) s := fun s ↦ by
    have hd := hasDerivAt_unitTangent_of_unitSpeed hXs hU (mem_univ s)
    have heq : unitTangent X = deriv X :=
      funext fun t ↦ unitTangent_eq_deriv_of_unitSpeed hU (mem_univ t)
    rw [heq, hcurv s (mem_univ s)] at hd
    have hw_eq : assocCurve X s = w - k₀ • X s := eq_sub_of_add_eq' (hw_const s)
    rw [hw_eq] at hd
    refine hd.congr_deriv ?_
    ext i; simp [two_mul]; ring
  have hconvex : ∀ i : Fin 3, ∀ s : ℝ,
      HasDerivAt (fun t ↦ 2 * (X t i - w i / (2 * k₀)) * deriv X t i)
        (2 * deriv X s i ^ 2 + 4 * k₀ * (X s i - w i / (2 * k₀)) ^ 2) s := by
    intro i s
    have hXi : HasDerivAt (fun t ↦ X t i - w i / (2 * k₀)) (deriv X s i) s :=
      ((hasDerivAt_pi.mp (hXs.hasDerivAt_X (mem_univ s))) i).sub_const _
    have hX'i : HasDerivAt (fun t ↦ deriv X t i) (2 * k₀ * X s i - w i) s := by
      simpa using (hasDerivAt_pi.mp (hX_dd s)) i
    refine ((hXi.const_mul 2).mul hX'i).congr_deriv ?_
    field_simp [hk0.ne']
    ring
  have hderiv_per : Function.Periodic (deriv X) L := by
    intro s
    have h : (fun t ↦ X (t + L)) = X := funext hper
    have harg : HasDerivAt (fun t : ℝ ↦ t + L) 1 s := by
      simpa using (hasDerivAt_id s).add_const L
    have hd : HasDerivAt (fun t ↦ X (t + L)) (deriv X (s + L)) s :=
      by simpa [Function.comp_def] using (hXs.hasDerivAt_X (mem_univ (s + L))).scomp s harg
    rw [← hd.deriv, h]
  let φ : ℝ → ℝ := fun s ↦ ∑ i : Fin 3, 2 * (X s i - w i / (2 * k₀)) * deriv X s i
  have hφ_per : Function.Periodic φ L := fun s ↦ by
    simp only [φ, hper s, hderiv_per s]
  have hφ_deriv : ∀ s : ℝ,
      HasDerivAt φ
        (∑ i : Fin 3, (2 * deriv X s i ^ 2 + 4 * k₀ * (X s i - w i / (2 * k₀)) ^ 2)) s :=
    fun s ↦ HasDerivAt.fun_sum fun i _ ↦ hconvex i s
  have hφ_mono : Monotone φ := monotone_of_deriv_nonneg
    (fun s ↦ (hφ_deriv s).differentiableAt) fun s ↦ by
      rw [(hφ_deriv s).deriv]
      exact Finset.sum_nonneg fun i _ ↦ by positivity
  have hφ_eq : φ L = φ 0 := by simpa using hφ_per 0
  have hφ_const : ∀ s ∈ Set.Icc 0 L, φ s = φ 0 := fun s hs ↦
    le_antisymm (hφ_eq ▸ hφ_mono hs.2) (hφ_mono hs.1)
  have hd0 : deriv φ (L / 2) = 0 := by
    have hcongr : φ =ᶠ[𝓝 (L / 2)] fun _ ↦ φ 0 := by
      filter_upwards [Ioo_mem_nhds (by linarith : (0 : ℝ) < L / 2)
        (by linarith : L / 2 < L)] with s hs
      exact hφ_const s ⟨hs.1.le, hs.2.le⟩
    exact ((hasDerivAt_const (L / 2) (φ 0)).congr_of_eventuallyEq hcongr).deriv
  rw [(hφ_deriv (L / 2)).deriv] at hd0
  have hzero : ∀ i : Fin 3, deriv X (L / 2) i = 0 := fun i ↦ by
    have hnonneg : ∀ j ∈ Finset.univ,
        0 ≤ 2 * deriv X (L / 2) j ^ 2 + 4 * k₀ * (X (L / 2) j - w j / (2 * k₀)) ^ 2 :=
      fun j _ ↦ by positivity
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hd0 i (Finset.mem_univ i)
    nlinarith [sq_nonneg (X (L / 2) i - w i / (2 * k₀)), sq_nonneg (deriv X (L / 2) i)]
  have h1 := hU (L / 2) (mem_univ _)
  simp only [minkowski3Inner_apply, hzero 0, hzero 1, hzero 2, neg_zero, mul_zero, add_zero] at h1
  norm_num at h1

end Papers.arxiv_2109_03677

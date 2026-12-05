module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justus Carlisle, Kyle Hammer, Robert
   Hingtgen, Gabriel Martins, "Skateboard Tricks and Topological Flips", arXiv:2108.06307 (v1),
   https://arxiv.org/abs/2108.06307. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Formal Framework and Explicit Skateboard Flip Formulas

This module formalizes Section 2 (Formal Framework) and Section 3 (Explicit Formulas) of
*Skateboard Tricks and Topological Flips* (`arXiv:2108.06307v1`).

A skateboard trick is modeled by a continuous curve $R : [0, 1] \to \mathrm{SO}(3)$ starting at
$R(0) = I_3$ and landing either at $R(1) = I_3$ or in the $180^\circ$ yaw-reversed orientation
$R(1) = \mathcal{O} = \mathrm{diag}(-1, -1, 1)$. Two topological flips are homotopic if there is
a continuous deformation through topological flips between them; by connectedness of $[0, 1]$, any
homotopy fixes the terminal configuration $R(1) = F(1)$.

## Main declarations

* `Papers.arxiv_2108_06307.SO3`: the special orthogonal group $\mathrm{SO}(3)$ of $3 \times 3$
  real matrices with topological group, compactness (`compactSpace_SO3`), and Hausdorff
  (`t2Space_SO3`) structure.
* `Papers.arxiv_2108_06307.flipO`: the $180^\circ$ $z$-axis half-turn matrix
  $\mathcal{O} = \mathrm{diag}(-1, -1, 1)$.
* `Papers.arxiv_2108_06307.TopologicalFlip`: continuous curves $[0, 1] \to \mathrm{SO}(3)$ from
  $I_3$ to $\{I_3, \mathcal{O}\}$.
* `Papers.arxiv_2108_06307.TopologicalFlip.Homotopy`,
  `Papers.arxiv_2108_06307.TopologicalFlip.Homotopic`,
  `Papers.arxiv_2108_06307.TopologicalFlipClass`: homotopies of topological flips, the induced
  equivalence relation, endpoint invariance (`TopologicalFlip.Homotopy.target_eq`), equivalence
  with relative homotopies (`TopologicalFlip.homotopic_iff_homotopicRel`), and the quotient
  `TopologicalFlipClass` with well-defined endpoint map `TopologicalFlipClass.target`.
* `Papers.arxiv_2108_06307.rotX`, `Papers.arxiv_2108_06307.rotY`,
  `Papers.arxiv_2108_06307.rotZ`: the elementary coordinate-axis rotation families in
  $\mathrm{SO}(3)$.
* Explicit Section 3 topological flips: `ollie`, `shoveIt`, `shoveIt360`, `frontsideShoveIt`,
  `shoveItPow`, `kickflip`, `doubleKickflip`, `heelflip`, `varialKickflip`, `flip360`,
  `varialHeelflip`, `xRotationCurve`, and `hardflip`, together with non-commutativity
  `shoveIt_kickflip_noncomm`.

## Source correspondence

* Section 2 (``): `SO3`, `flipO`, `TopologicalFlip`,
  `TopologicalFlip.Homotopy`, `TopologicalFlip.Homotopic`, `TopologicalFlip.Homotopy.target_eq`,
  `TopologicalFlipClass`.
* Section 3 (``): `rotX`, `rotY`, `rotZ`, `ollie`, `shoveIt`, `shoveIt360`,
  `frontsideShoveIt`, `shoveItPow`, `kickflip`, `doubleKickflip`, `heelflip`, `varialKickflip`,
  `shoveIt_kickflip_noncomm`, `flip360`, `varialHeelflip`, `xRotationCurve`, `hardflip`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_06307

noncomputable section

open scoped unitInterval
open Matrix Real

/-! ### The Special Orthogonal Group SO(3) -/

/-- The special orthogonal group $\mathrm{SO}(3)$ of $3 \times 3$ real orthogonal matrices with
determinant $1$. -/
abbrev SO3 : Type := Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- Entrywise coercion for elements of $\mathrm{SO}(3)$. -/
scoped instance instCoeFunSO3 : CoeFun SO3 (fun _ ↦ Fin 3 → Fin 3 → ℝ) where
  coe A := A.1

/-- Extensionality for elements of $\mathrm{SO}(3)$ in terms of matrix entries. -/
@[scoped ext]
theorem ext_SO3 {A B : SO3} (h : ∀ i j, A i j = B i j) : A = B :=
  Subtype.ext (Matrix.ext h)

@[scoped simp]
theorem coe_one_SO3 : ((1 : SO3) : Matrix (Fin 3) (Fin 3) ℝ) = 1 := rfl

@[scoped simp]
theorem one_SO3_apply (i j : Fin 3) : (1 : SO3) i j = if i = j then 1 else 0 := rfl

@[scoped simp]
theorem coe_mul_SO3 (A B : SO3) :
    ((A * B : SO3) : Matrix (Fin 3) (Fin 3) ℝ) =
      (A : Matrix (Fin 3) (Fin 3) ℝ) * (B : Matrix (Fin 3) (Fin 3) ℝ) := rfl

@[scoped simp]
theorem mul_SO3_apply (A B : SO3) (i j : Fin 3) :
    (A * B) i j = ∑ k : Fin 3, A i k * B k j := rfl

@[scoped simp]
theorem coe_inv_SO3 (A : SO3) :
    ((A⁻¹ : SO3) : Matrix (Fin 3) (Fin 3) ℝ) = (A : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := rfl

@[scoped simp]
theorem inv_SO3_apply (A : SO3) (i j : Fin 3) : A⁻¹ i j = A j i := rfl

/-- Inversion on $\mathrm{SO}(3)$ is continuous because it is given by matrix transposition. -/
scoped instance instContinuousInvSO3 : ContinuousInv SO3 where
  continuous_inv := continuous_induced_rng.mpr <|
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply i).comp ((continuous_apply j).comp continuous_subtype_val)

/-- $\mathrm{SO}(3)$ is a topological group with the subspace topology from
$M_{3 \times 3}(\mathbb{R})$. -/
scoped instance instIsTopologicalGroupSO3 : IsTopologicalGroup SO3 where

/-- $\mathrm{SO}(3)$ is a Hausdorff space. -/
theorem t2Space_SO3 : T2Space SO3 := inferInstance

/-- $\mathrm{SO}(3)$ is a closed subset of $M_{3 \times 3}(\mathbb{R})$. -/
theorem isClosed_SO3 :
    IsClosed (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) := by
  have hinter :
      (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) =
        {M : Matrix (Fin 3) (Fin 3) ℝ | M * Mᵀ = 1} ∩
          {M : Matrix (Fin 3) (Fin 3) ℝ | M.det = 1} := by
    ext M
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, SetLike.mem_coe,
      Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  rw [hinter]
  exact (isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose)
    continuous_const).inter (isClosed_eq continuous_id.matrix_det continuous_const)

/-- $\mathrm{SO}(3)$ is a compact subset of $M_{3 \times 3}(\mathbb{R})$. -/
theorem isCompact_SO3 :
    IsCompact (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) := by
  let box : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset isClosed_SO3 fun M hM i _ j _ ↦ ?_
  have horth : Mᵀ * M = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1
      (Matrix.mem_specialOrthogonalGroup_iff.1 hM).1
  have hdiag : ∑ k : Fin 3, M k j * M k j = 1 := by
    simpa [Matrix.mul_apply] using congr_fun (congr_fun horth j) j
  have hle : M i j * M i j ≤ ∑ k : Fin 3, M k j * M k j :=
    Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (M k j)) (Finset.mem_univ i)
  rw [hdiag] at hle
  exact ⟨by nlinarith, by nlinarith⟩

/-- $\mathrm{SO}(3)$ is a compact topological space. -/
scoped instance instCompactSpaceSO3 : CompactSpace SO3 :=
  isCompact_iff_compactSpace.mp isCompact_SO3

/-- $\mathrm{SO}(3)$ is a compact space. -/
theorem compactSpace_SO3 : CompactSpace SO3 := inferInstance

/-! ### The Reversed Landing Configuration -/

/-- The special orthogonal matrix $\mathcal{O} = \mathrm{diag}(-1, -1, 1)$ representing a
$180^\circ$ rotation about the $z$-axis. -/
def flipO : SO3 :=
  ⟨Matrix.diagonal ![-1, -1, 1], by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three]
    · rw [Matrix.det_diagonal]
      norm_num [Fin.prod_univ_three]⟩

@[simp]
theorem coe_flipO : (flipO : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal ![-1, -1, 1] := rfl

@[simp]
theorem flipO_apply (i j : Fin 3) :
    flipO i j = if i = j then ![-1, -1, 1] i else 0 := rfl

@[simp]
theorem flipO_mul_flipO : flipO * flipO = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem flipO_sq : flipO ^ 2 = 1 := by
  rw [sq, flipO_mul_flipO]

theorem flipO_zpow_two : flipO ^ (2 : ℤ) = 1 := by
  rw [zpow_two, flipO_mul_flipO]

@[simp]
theorem flipO_inv : flipO⁻¹ = flipO := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `flipO` is distinct from the identity matrix in $\mathrm{SO}(3)$. -/
theorem flipO_ne_one : flipO ≠ 1 := by
  intro h
  have h00 : flipO 0 0 = (1 : SO3) 0 0 := congr_arg (fun A : SO3 ↦ A 0 0) h
  norm_num at h00

/-! ### Topological Flips and Homotopies -/

/-- A topological flip is a continuous curve $R : [0, 1] \to \mathrm{SO}(3)$ starting at
$R(0) = I_3$ and ending at $R(1) = I_3$ or $R(1) = \mathcal{O}$. -/
@[ext]
structure TopologicalFlip where
  /-- The underlying continuous curve $[0, 1] \to \mathrm{SO}(3)$. -/
  toContinuousMap : C(unitInterval, SO3)
  /-- Initial orientation condition $R(0) = I_3$. -/
  source' : toContinuousMap 0 = 1
  /-- Landing orientation condition $R(1) = I_3$ or $R(1) = \mathcal{O}$. -/
  target' : toContinuousMap 1 = 1 ∨ toContinuousMap 1 = flipO

namespace TopologicalFlip

instance instFunLike : FunLike TopologicalFlip unitInterval SO3 where
  coe R := ⇑R.toContinuousMap
  coe_injective R F h := by
    obtain ⟨f, _, _⟩ := R
    obtain ⟨g, _, _⟩ := F
    congr 1
    exact DFunLike.coe_injective h

instance instContinuousMapClass : ContinuousMapClass TopologicalFlip unitInterval SO3 where
  map_continuous R := R.toContinuousMap.continuous

/-- Extensionality for topological flips in terms of pointwise evaluation. -/
@[ext]
theorem ext_fun {R F : TopologicalFlip} (h : ∀ t, R t = F t) : R = F :=
  DFunLike.ext R F h

@[simp]
theorem coe_toContinuousMap (R : TopologicalFlip) : ⇑R.toContinuousMap = R := rfl

@[simp]
theorem coe_mk (f : C(unitInterval, SO3)) (h0 : f 0 = 1) (h1 : f 1 = 1 ∨ f 1 = flipO) :
    ⇑(mk f h0 h1) = f := rfl

@[simp, grind =]
theorem at_zero (R : TopologicalFlip) : R 0 = 1 := R.source'

@[simp]
theorem at_one (R : TopologicalFlip) : R 1 = 1 ∨ R 1 = flipO := R.target'

@[simp, continuity, fun_prop]
protected theorem continuous (R : TopologicalFlip) : Continuous R :=
  R.toContinuousMap.continuous

/-- View a topological flip $R$ as a topological path in $\mathrm{SO}(3)$ from $1$ to $R(1)$. -/
def toPath (R : TopologicalFlip) : Path (1 : SO3) (R 1) where
  toContinuousMap := R.toContinuousMap
  source' := R.source'
  target' := rfl

@[simp]
theorem coe_toPath (R : TopologicalFlip) : ⇑R.toPath = R := rfl

@[simp]
theorem toPath_toContinuousMap (R : TopologicalFlip) :
    R.toPath.toContinuousMap = R.toContinuousMap := rfl

/-- A homotopy between two topological flips $R$ and $F$ is a continuous map
$H : [0, 1] \times [0, 1] \to \mathrm{SO}(3)$ with $H(0, t) = R(t)$, $H(1, t) = F(t)$,
$H(s, 0) = I_3$, and $H(s, 1) \in \{I_3, \mathcal{O}\}$ for all $s, t \in [0, 1]$. -/
@[ext]
structure Homotopy (R F : TopologicalFlip) where
  /-- The underlying continuous map on $[0, 1] \times [0, 1]$. -/
  toContinuousMap : C(↥unitInterval × ↥unitInterval, SO3)
  /-- Left boundary condition $H(0, t) = R(t)$. -/
  map_zero_left' : ∀ t, toContinuousMap (0, t) = R t
  /-- Right boundary condition $H(1, t) = F(t)$. -/
  map_one_left' : ∀ t, toContinuousMap (1, t) = F t
  /-- Initial-time condition $H(s, 0) = I_3$. -/
  at_zero' : ∀ s, toContinuousMap (s, 0) = 1
  /-- Terminal-time condition $H(s, 1) \in \{I_3, \mathcal{O}\}$. -/
  at_one' : ∀ s, toContinuousMap (s, 1) = 1 ∨ toContinuousMap (s, 1) = flipO

namespace Homotopy

section

variable {R F : TopologicalFlip}

instance instFunLike : FunLike (Homotopy R F) (↥unitInterval × ↥unitInterval) SO3 where
  coe H := ⇑H.toContinuousMap
  coe_injective H₁ H₂ h := by
    obtain ⟨f, _, _, _, _⟩ := H₁
    obtain ⟨g, _, _, _, _⟩ := H₂
    congr 1
    exact DFunLike.coe_injective h

instance instContinuousMapClass :
    ContinuousMapClass (Homotopy R F) (↥unitInterval × ↥unitInterval) SO3 where
  map_continuous H := H.toContinuousMap.continuous

/-- Extensionality for homotopies of topological flips in terms of pointwise evaluation. -/
@[ext]
theorem ext_fun {H₁ H₂ : Homotopy R F} (h : ∀ x, H₁ x = H₂ x) : H₁ = H₂ :=
  DFunLike.ext H₁ H₂ h

@[simp]
theorem coe_toContinuousMap (H : Homotopy R F) : ⇑H.toContinuousMap = H := rfl

@[simp]
theorem coe_mk {R F : TopologicalFlip} (f : C(↥unitInterval × ↥unitInterval, SO3))
    (h0 : ∀ t, f (0, t) = R t) (h1 : ∀ t, f (1, t) = F t)
    (hz : ∀ s, f (s, 0) = 1) (ho : ∀ s, f (s, 1) = 1 ∨ f (s, 1) = flipO) :
    ⇑(mk f h0 h1 hz ho : Homotopy R F) = f := rfl

@[simp, grind =]
theorem map_zero_left (H : Homotopy R F) (t : unitInterval) : H (0, t) = R t :=
  H.map_zero_left' t

@[simp, grind =]
theorem map_one_left (H : Homotopy R F) (t : unitInterval) : H (1, t) = F t :=
  H.map_one_left' t

@[simp, grind =]
theorem at_zero (H : Homotopy R F) (s : unitInterval) : H (s, 0) = 1 :=
  H.at_zero' s

@[simp]
theorem at_one (H : Homotopy R F) (s : unitInterval) : H (s, 1) = 1 ∨ H (s, 1) = flipO :=
  H.at_one' s

@[simp, continuity, fun_prop]
protected theorem continuous (H : Homotopy R F) : Continuous H :=
  H.toContinuousMap.continuous

/-- Evaluating a homotopy at $s \in [0, 1]$ yields an intermediate topological flip. -/
def eval (H : Homotopy R F) (s : unitInterval) : TopologicalFlip where
  toContinuousMap := ⟨fun t ↦ H (s, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  source' := H.at_zero s
  target' := H.at_one s

@[simp]
theorem eval_apply (H : Homotopy R F) (s t : unitInterval) : H.eval s t = H (s, t) := rfl

@[simp]
theorem eval_zero (H : Homotopy R F) : H.eval 0 = R := by ext t; simp

@[simp]
theorem eval_one (H : Homotopy R F) : H.eval 1 = F := by ext t; simp

/-- Along any homotopy $H$ between topological flips $R$ and $F$, the terminal value $H(s, 1)$
is constant and equals $R(1)$. -/
theorem at_one_eq (H : Homotopy R F) (s : unitInterval) : H (s, 1) = R 1 := by
  let u : Set unitInterval := (fun x : unitInterval ↦ H (x, 1)) ⁻¹' {1}
  let v : Set unitInterval := (fun x : unitInterval ↦ H (x, 1)) ⁻¹' {flipO}
  have hu : IsClosed u :=
    isClosed_singleton.preimage (H.continuous.comp (continuous_id.prodMk continuous_const))
  have hv : IsClosed v :=
    isClosed_singleton.preimage (H.continuous.comp (continuous_id.prodMk continuous_const))
  have huv : Set.univ ⊆ u ∪ v := fun x _ ↦ H.at_one x
  have hdisj : Disjoint u v := Set.disjoint_left.2 fun x hx1 hx2 ↦
    flipO_ne_one ((hx2 : H (x, 1) = flipO).symm.trans (hx1 : H (x, 1) = 1))
  rcases (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_univ).1
      isPreconnected_univ u v hu hv huv hdisj with h | h
  · have hs : H (s, 1) = 1 := h (Set.mem_univ s)
    have h0 : H (0, 1) = 1 := h (Set.mem_univ 0)
    rw [hs, ← h0, H.map_zero_left]
  · have hs : H (s, 1) = flipO := h (Set.mem_univ s)
    have h0 : H (0, 1) = flipO := h (Set.mem_univ 0)
    rw [hs, ← h0, H.map_zero_left]

/-- Any two homotopic topological flips $R$ and $F$ have the same landing configuration
$R(1) = F(1)$. -/
theorem target_eq (H : Homotopy R F) : R 1 = F 1 := by
  have h1 := H.at_one_eq 1
  rw [H.map_one_left] at h1
  exact h1.symm

/-- Convert a `TopologicalFlip.Homotopy` into a `ContinuousMap.HomotopyRel` fixing $\{0, 1\}$. -/
def toHomotopyRel (H : Homotopy R F) :
    R.toContinuousMap.HomotopyRel F.toContinuousMap {0, 1} where
  toContinuousMap := H.toContinuousMap
  map_zero_left := H.map_zero_left
  map_one_left := H.map_one_left
  prop' s t ht := by
    rcases ht with rfl | ht
    · change H (s, 0) = R 0
      simp
    · rw [Set.mem_singleton_iff] at ht
      subst ht
      exact H.at_one_eq s

@[simp]
theorem coe_toHomotopyRel (H : Homotopy R F) : ⇑H.toHomotopyRel = H := rfl

/-- Convert a `ContinuousMap.HomotopyRel` fixing $\{0, 1\}$ into a `TopologicalFlip.Homotopy`. -/
def ofHomotopyRel (H : R.toContinuousMap.HomotopyRel F.toContinuousMap {0, 1}) :
    Homotopy R F where
  toContinuousMap := H.toContinuousMap
  map_zero_left' := H.map_zero_left
  map_one_left' := H.map_one_left
  at_zero' s := by
    have h0 : H (s, 0) = R.toContinuousMap 0 := H.eq_fst s (Set.mem_insert 0 {1})
    change H (s, 0) = 1
    rw [h0]
    exact R.at_zero
  at_one' s := by
    have h1 : H (s, 1) = R.toContinuousMap 1 :=
      H.eq_fst s (Set.mem_insert_of_mem 0 (Set.mem_singleton 1))
    change H (s, 1) = 1 ∨ H (s, 1) = flipO
    rw [h1]
    exact R.at_one

@[simp]
theorem coe_ofHomotopyRel (H : R.toContinuousMap.HomotopyRel F.toContinuousMap {0, 1}) :
    ⇑(ofHomotopyRel H) = H := rfl

end

/-- The constant homotopy from a topological flip $R$ to itself. -/
def refl (R : TopologicalFlip) : Homotopy R R :=
  ofHomotopyRel (ContinuousMap.HomotopyRel.refl R.toContinuousMap {0, 1})

/-- Reversing a homotopy of topological flips. -/
def symm {R F : TopologicalFlip} (H : Homotopy R F) : Homotopy F R :=
  ofHomotopyRel H.toHomotopyRel.symm

/-- Concatenating two homotopies of topological flips. -/
def trans {R F G : TopologicalFlip} (H₁ : Homotopy R F) (H₂ : Homotopy F G) : Homotopy R G :=
  ofHomotopyRel (H₁.toHomotopyRel.trans H₂.toHomotopyRel)

end Homotopy

/-- Two topological flips $R$ and $F$ are homotopic if there exists a `TopologicalFlip.Homotopy`
between them. -/
def Homotopic (R F : TopologicalFlip) : Prop :=
  Nonempty (Homotopy R F)

/-- Definitional equality for `TopologicalFlip.Homotopic`. -/
theorem homotopic_def (R F : TopologicalFlip) :
    Homotopic R F = Nonempty (Homotopy R F) := rfl

/-- Characterization of `TopologicalFlip.Homotopic`. -/
theorem homotopic_iff (R F : TopologicalFlip) :
    R.Homotopic F ↔ Nonempty (Homotopy R F) := Iff.rfl

/-- Homotopic topological flips have the same terminal configuration $R(1) = F(1)$. -/
theorem Homotopic.target_eq {R F : TopologicalFlip} (h : R.Homotopic F) : R 1 = F 1 :=
  Nonempty.elim h Homotopy.target_eq

/-- Reflexivity of `TopologicalFlip.Homotopic`. -/
@[refl]
theorem Homotopic.refl (R : TopologicalFlip) : R.Homotopic R := ⟨Homotopy.refl R⟩

/-- Symmetry of `TopologicalFlip.Homotopic`. -/
@[symm]
theorem Homotopic.symm {R F : TopologicalFlip} (h : R.Homotopic F) : F.Homotopic R :=
  h.map Homotopy.symm

/-- Transitivity of `TopologicalFlip.Homotopic`. -/
@[trans]
theorem Homotopic.trans {R F G : TopologicalFlip} (h₁ : R.Homotopic F) (h₂ : F.Homotopic G) :
    R.Homotopic G :=
  h₁.map2 Homotopy.trans h₂

/-- Homotopy of topological flips is equivalent to continuous homotopy relative to $\{0, 1\}$. -/
theorem homotopic_iff_homotopicRel (R F : TopologicalFlip) :
    R.Homotopic F ↔ R.toContinuousMap.HomotopicRel F.toContinuousMap {0, 1} :=
  ⟨fun ⟨H⟩ ↦ ⟨H.toHomotopyRel⟩, fun ⟨H⟩ ↦ ⟨Homotopy.ofHomotopyRel H⟩⟩

/-- When $R(1) = F(1)$, homotopy of topological flips is equivalent to path homotopy between
`R.toPath` and `F.toPath`. -/
theorem homotopic_iff_path_homotopic {R F : TopologicalFlip} (h1 : R 1 = F 1) :
    R.Homotopic F ↔ (R.toPath.cast rfl h1.symm).Homotopic F.toPath :=
  homotopic_iff_homotopicRel R F

/-- Homotopy of topological flips is an equivalence relation. -/
theorem equivalence_homotopic : Equivalence Homotopic :=
  ⟨Homotopic.refl, @Homotopic.symm, @Homotopic.trans⟩

/-- The setoid on `TopologicalFlip` induced by homotopy of topological flips. -/
def setoid : Setoid TopologicalFlip where
  r := Homotopic
  iseqv := equivalence_homotopic

end TopologicalFlip

/-- The set $[TF]$ of homotopy classes of topological flips. -/
def TopologicalFlipClass : Type :=
  Quotient TopologicalFlip.setoid

namespace TopologicalFlip

/-- The homotopy class $[R]$ of a topological flip $R$. -/
def mkClass (R : TopologicalFlip) : TopologicalFlipClass :=
  Quotient.mk TopologicalFlip.setoid R

@[simp]
theorem mkClass_eq_iff {R F : TopologicalFlip} :
    R.mkClass = F.mkClass ↔ R.Homotopic F :=
  Quotient.eq

end TopologicalFlip

namespace TopologicalFlipClass

/-- Induction principle for `TopologicalFlipClass`. -/
@[induction_eliminator, cases_eliminator]
theorem ind {motive : TopologicalFlipClass → Prop}
    (mkClass : ∀ R : TopologicalFlip, motive R.mkClass) (x : TopologicalFlipClass) :
    motive x :=
  Quotient.ind mkClass x

/-- The well-defined terminal configuration $R(1) \in \{I_3, \mathcal{O}\}$ of a homotopy class
of topological flips. -/
def target : TopologicalFlipClass → SO3 :=
  Quotient.lift (fun R : TopologicalFlip ↦ R 1) (fun _ _ h ↦ h.target_eq)

@[simp]
theorem target_mkClass (R : TopologicalFlip) : R.mkClass.target = R 1 := rfl

/-- Every homotopy class of topological flips lands at either `1` or `flipO`. -/
theorem target_eq_one_or_flipO (x : TopologicalFlipClass) :
    x.target = 1 ∨ x.target = flipO := by
  induction x with
  | mkClass R => exact R.at_one

end TopologicalFlipClass

/-! ### Elementary Coordinate-Axis Rotation Families -/

private lemma mem_SO3_of_rows (M : Matrix (Fin 3) (Fin 3) ℝ)
    (h00 : M 0 0 * M 0 0 + M 0 1 * M 0 1 + M 0 2 * M 0 2 = 1)
    (h01 : M 0 0 * M 1 0 + M 0 1 * M 1 1 + M 0 2 * M 1 2 = 0)
    (h02 : M 0 0 * M 2 0 + M 0 1 * M 2 1 + M 0 2 * M 2 2 = 0)
    (h11 : M 1 0 * M 1 0 + M 1 1 * M 1 1 + M 1 2 * M 1 2 = 1)
    (h12 : M 1 0 * M 2 0 + M 1 1 * M 2 1 + M 1 2 * M 2 2 = 0)
    (h22 : M 2 0 * M 2 0 + M 2 1 * M 2 1 + M 2 2 * M 2 2 = 1)
    (hdet : M.det = 1) :
    M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, hdet⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three]
  · exact h00
  · exact h01
  · exact h02
  · change M 1 0 * M 0 0 + M 1 1 * M 0 1 + M 1 2 * M 0 2 = 0
    linear_combination h01
  · exact h11
  · exact h12
  · change M 2 0 * M 0 0 + M 2 1 * M 0 1 + M 2 2 * M 0 2 = 0
    linear_combination h02
  · change M 2 0 * M 1 0 + M 2 1 * M 1 1 + M 2 2 * M 1 2 = 0
    linear_combination h12
  · exact h22

private lemma continuous_SO3_of_entries (f : ℝ → SO3)
    (h00 : Continuous fun θ ↦ f θ 0 0) (h01 : Continuous fun θ ↦ f θ 0 1)
    (h02 : Continuous fun θ ↦ f θ 0 2) (h10 : Continuous fun θ ↦ f θ 1 0)
    (h11 : Continuous fun θ ↦ f θ 1 1) (h12 : Continuous fun θ ↦ f θ 1 2)
    (h20 : Continuous fun θ ↦ f θ 2 0) (h21 : Continuous fun θ ↦ f θ 2 1)
    (h22 : Continuous fun θ ↦ f θ 2 2) : Continuous f := by
  refine continuous_induced_rng.mpr (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h02
  · exact h10
  · exact h11
  · exact h12
  · exact h20
  · exact h21
  · exact h22

private lemma SO3_neg_of_add (f : ℝ → SO3) (h0 : f 0 = 1)
    (hadd : ∀ a b, f (a + b) = f a * f b) (θ : ℝ) : f (-θ) = (f θ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← hadd, add_neg_cancel, h0]

private lemma SO3_zpow_of_add (f : ℝ → SO3) (h0 : f 0 = 1)
    (hadd : ∀ a b, f (a + b) = f a * f b) (θ : ℝ) (n : ℤ) : (f θ) ^ n = f (n * θ) := by
  let φ : Multiplicative ℝ →* SO3 :=
    { toFun := fun x ↦ f x.toAdd
      map_one' := h0
      map_mul' := fun x y ↦ hadd x.toAdd y.toAdd }
  have hz : φ (Multiplicative.ofAdd θ ^ n) = (f θ) ^ n := map_zpow φ (Multiplicative.ofAdd θ) n
  rw [← hz]
  simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul]

/-- Right-handed rotation by angle $\theta$ about the $x$-axis in $\mathrm{SO}(3)$. -/
def rotX (θ : ℝ) : SO3 :=
  ⟨Matrix.of ![![1, 0, 0], ![0, Real.cos θ, -Real.sin θ], ![0, Real.sin θ, Real.cos θ]], by
    refine mem_SO3_of_rows _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [Matrix.det_fin_three]
    all_goals nlinarith [Real.cos_sq_add_sin_sq θ]⟩

@[simp]
theorem coe_rotX (θ : ℝ) :
    (rotX θ : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![1, 0, 0], ![0, Real.cos θ, -Real.sin θ], ![0, Real.sin θ, Real.cos θ]] := rfl

@[simp]
theorem rotX_apply (θ : ℝ) (i j : Fin 3) :
    rotX θ i j =
      ![![1, 0, 0], ![0, Real.cos θ, -Real.sin θ], ![0, Real.sin θ, Real.cos θ]] i j := rfl

/-- Continuity of `rotX`. -/
@[continuity, fun_prop]
theorem continuous_rotX : Continuous rotX :=
  continuous_SO3_of_entries rotX continuous_const continuous_const continuous_const
    continuous_const Real.continuous_cos Real.continuous_sin.neg
    continuous_const Real.continuous_sin Real.continuous_cos

@[simp]
theorem rotX_zero : rotX 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Additivity of $x$-axis rotations. -/
theorem rotX_add (θ₁ θ₂ : ℝ) : rotX (θ₁ + θ₂) = rotX θ₁ * rotX θ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring

@[simp]
theorem rotX_neg (θ : ℝ) : rotX (-θ) = (rotX θ)⁻¹ :=
  SO3_neg_of_add rotX rotX_zero rotX_add θ

/-- Integer powers of an $x$-axis rotation multiply the angle. -/
theorem rotX_zpow (θ : ℝ) (n : ℤ) : (rotX θ) ^ n = rotX (n * θ) :=
  SO3_zpow_of_add rotX rotX_zero rotX_add θ n

@[simp]
theorem rotX_two_pi : rotX (2 * π) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Left-handed rotation by angle $\theta$ about the $y$-axis in $\mathrm{SO}(3)$. -/
def rotY (θ : ℝ) : SO3 :=
  ⟨Matrix.of ![![Real.cos θ, 0, -Real.sin θ], ![0, 1, 0], ![Real.sin θ, 0, Real.cos θ]], by
    refine mem_SO3_of_rows _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [Matrix.det_fin_three]
    all_goals nlinarith [Real.cos_sq_add_sin_sq θ]⟩

@[simp]
theorem coe_rotY (θ : ℝ) :
    (rotY θ : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![Real.cos θ, 0, -Real.sin θ], ![0, 1, 0], ![Real.sin θ, 0, Real.cos θ]] :=
  rfl

@[simp]
theorem rotY_apply (θ : ℝ) (i j : Fin 3) :
    rotY θ i j =
      ![![Real.cos θ, 0, -Real.sin θ], ![0, 1, 0], ![Real.sin θ, 0, Real.cos θ]] i j := rfl

/-- Continuity of `rotY`. -/
@[continuity, fun_prop]
theorem continuous_rotY : Continuous rotY :=
  continuous_SO3_of_entries rotY Real.continuous_cos continuous_const Real.continuous_sin.neg
    continuous_const continuous_const continuous_const
    Real.continuous_sin continuous_const Real.continuous_cos

@[simp]
theorem rotY_zero : rotY 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Additivity of $y$-axis rotations. -/
theorem rotY_add (θ₁ θ₂ : ℝ) : rotY (θ₁ + θ₂) = rotY θ₁ * rotY θ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring

@[simp]
theorem rotY_neg (θ : ℝ) : rotY (-θ) = (rotY θ)⁻¹ :=
  SO3_neg_of_add rotY rotY_zero rotY_add θ

/-- Integer powers of a $y$-axis rotation multiply the angle. -/
theorem rotY_zpow (θ : ℝ) (n : ℤ) : (rotY θ) ^ n = rotY (n * θ) :=
  SO3_zpow_of_add rotY rotY_zero rotY_add θ n

@[simp]
theorem rotY_two_pi : rotY (2 * π) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Left-handed rotation by angle $\theta$ about the $z$-axis in $\mathrm{SO}(3)$. -/
def rotZ (θ : ℝ) : SO3 :=
  ⟨Matrix.of ![![Real.cos θ, Real.sin θ, 0], ![-Real.sin θ, Real.cos θ, 0], ![0, 0, 1]], by
    refine mem_SO3_of_rows _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [Matrix.det_fin_three]
    all_goals nlinarith [Real.cos_sq_add_sin_sq θ]⟩

@[simp]
theorem coe_rotZ (θ : ℝ) :
    (rotZ θ : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![Real.cos θ, Real.sin θ, 0], ![-Real.sin θ, Real.cos θ, 0], ![0, 0, 1]] :=
  rfl

@[simp]
theorem rotZ_apply (θ : ℝ) (i j : Fin 3) :
    rotZ θ i j =
      ![![Real.cos θ, Real.sin θ, 0], ![-Real.sin θ, Real.cos θ, 0], ![0, 0, 1]] i j := rfl

/-- Continuity of `rotZ`. -/
@[continuity, fun_prop]
theorem continuous_rotZ : Continuous rotZ :=
  continuous_SO3_of_entries rotZ Real.continuous_cos Real.continuous_sin continuous_const
    Real.continuous_sin.neg Real.continuous_cos continuous_const
    continuous_const continuous_const continuous_const

@[simp]
theorem rotZ_zero : rotZ 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Additivity of $z$-axis rotations. -/
theorem rotZ_add (θ₁ θ₂ : ℝ) : rotZ (θ₁ + θ₂) = rotZ θ₁ * rotZ θ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring

@[simp]
theorem rotZ_neg (θ : ℝ) : rotZ (-θ) = (rotZ θ)⁻¹ :=
  SO3_neg_of_add rotZ rotZ_zero rotZ_add θ

/-- Integer powers of a $z$-axis rotation multiply the angle. -/
theorem rotZ_zpow (θ : ℝ) (n : ℤ) : (rotZ θ) ^ n = rotZ (n * θ) :=
  SO3_zpow_of_add rotZ rotZ_zero rotZ_add θ n

@[simp]
theorem rotZ_pi : rotZ π = flipO := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem rotZ_two_pi : rotZ (2 * π) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem rotX_pi_mul_rotY_pi : rotX π * rotY π = flipO := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three]

/-! ### Explicit Skateboard Flip Tricks -/

/-- The ollie: the constant topological flip $O(t) = I_3$. -/
def ollie : TopologicalFlip where
  toContinuousMap := ContinuousMap.const unitInterval 1
  source' := rfl
  target' := Or.inl rfl

@[simp]
theorem ollie_apply (t : unitInterval) : ollie t = 1 := rfl

@[simp]
theorem ollie_one : ollie 1 = 1 := rfl

/-- The backside 180 shove-it: $S(t) = \mathrm{rotZ}(\pi t)$. -/
def shoveIt : TopologicalFlip where
  toContinuousMap := ⟨fun t ↦ rotZ (π * t), by fun_prop⟩
  source' := by simp
  target' := Or.inr (by simp)

@[simp]
theorem shoveIt_apply (t : unitInterval) : shoveIt t = rotZ (π * t) := rfl

theorem shoveIt_one : shoveIt 1 = flipO := by simp

/-- The 360 shove-it: $S(t)^2 = \mathrm{rotZ}(2\pi t)$. -/
def shoveIt360 : TopologicalFlip where
  toContinuousMap := ⟨fun t ↦ rotZ (2 * π * t), by fun_prop⟩
  source' := by simp
  target' := Or.inl (by simp)

@[simp]
theorem shoveIt360_apply (t : unitInterval) : shoveIt360 t = rotZ (2 * π * t) := rfl

/-- Pointwise identity $S(t)^2 = \mathrm{rotZ}(2\pi t)$ for the 360 shove-it. -/
theorem shoveIt360_apply_eq_sq (t : unitInterval) : shoveIt360 t = (shoveIt t) ^ 2 := by
  rw [shoveIt360_apply, shoveIt_apply, sq, ← rotZ_add]
  ring_nf

theorem shoveIt360_one : shoveIt360 1 = 1 := by simp

/-- The frontside 180 shove-it: $S(t)^{-1} = \mathrm{rotZ}(-\pi t)$. -/
def frontsideShoveIt : TopologicalFlip where
  toContinuousMap := ⟨fun t ↦ rotZ (-(π * t)), by fun_prop⟩
  source' := by simp
  target' := Or.inr (by simp)

@[simp]
theorem frontsideShoveIt_apply (t : unitInterval) : frontsideShoveIt t = rotZ (-(π * t)) := rfl

/-- Pointwise identity $S(t)^{-1} = \mathrm{rotZ}(-\pi t)$ for the frontside shove-it. -/
theorem frontsideShoveIt_apply_eq_inv (t : unitInterval) : frontsideShoveIt t = (shoveIt t)⁻¹ := by
  rw [frontsideShoveIt_apply, shoveIt_apply, rotZ_neg]

theorem frontsideShoveIt_one : frontsideShoveIt 1 = flipO := by simp

/-- The $n$-fold shove-it for $n \in \mathbb{Z}$: $S(t)^n = \mathrm{rotZ}(n\pi t)$. -/
def shoveItPow (n : ℤ) : TopologicalFlip where
  toContinuousMap := ⟨fun t ↦ rotZ (n * π * t), by fun_prop⟩
  source' := by simp
  target' := by
    change rotZ (n * π * ((1 : unitInterval) : ℝ)) = 1 ∨
      rotZ (n * π * ((1 : unitInterval) : ℝ)) = flipO
    rw [Set.Icc.coe_one, mul_one, ← rotZ_zpow, rotZ_pi]
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine Or.inl ?_
      rw [← two_mul, _root_.zpow_mul, flipO_zpow_two, _root_.one_zpow]
    · refine Or.inr ?_
      rw [_root_.zpow_add, _root_.zpow_mul, flipO_zpow_two, _root_.one_zpow, one_mul, zpow_one]

@[simp]
theorem shoveItPow_apply (n : ℤ) (t : unitInterval) : shoveItPow n t = rotZ (n * π * t) := rfl

/-- Pointwise identity $S(t)^n = \mathrm{rotZ}(n\pi t)$ for the $n$-fold shove-it. -/
theorem shoveItPow_apply_eq_zpow (n : ℤ) (t : unitInterval) :
    shoveItPow n t = (shoveIt t) ^ n := by
  rw [shoveItPow_apply, shoveIt_apply, rotZ_zpow]
  ring_nf

theorem shoveItPow_one (n : ℤ) : shoveItPow n 1 = flipO ^ n := by
  change rotZ (n * π * ((1 : unitInterval) : ℝ)) = flipO ^ n
  rw [Set.Icc.coe_one, mul_one, ← rotZ_zpow, rotZ_pi]

/-- An even-integer shove-it lands at the identity matrix. -/
theorem shoveItPow_one_even {n : ℤ} (hn : Even n) : shoveItPow n 1 = 1 := by
  obtain ⟨k, rfl⟩ := hn
  rw [shoveItPow_one, ← two_mul, _root_.zpow_mul, flipO_zpow_two, _root_.one_zpow]

/-- An odd-integer shove-it lands at `flipO`. -/
theorem shoveItPow_one_odd {n : ℤ} (hn : Odd n) : shoveItPow n 1 = flipO := by
  obtain ⟨k, rfl⟩ := hn
  rw [shoveItPow_one, _root_.zpow_add, _root_.zpow_mul, flipO_zpow_two, _root_.one_zpow, one_mul,
    zpow_one]

/-- The kickflip: $K(t) = \mathrm{rotY}(2\pi t)$. -/
def kickflip : TopologicalFlip where
  toContinuousMap := ⟨fun t ↦ rotY (2 * π * t), by fun_prop⟩
  source' := by simp
  target' := Or.inl (by simp)

@[simp]
theorem kickflip_apply (t : unitInterval) : kickflip t = rotY (2 * π * t) := rfl

theorem kickflip_one : kickflip 1 = 1 := by simp

/-- The double kickflip: $K(t)^2 = \mathrm{rotY}(4\pi t)$. -/
def doubleKickflip : TopologicalFlip where
  toContinuousMap := ⟨fun t ↦ rotY (4 * π * t), by fun_prop⟩
  source' := by simp
  target' := Or.inl (by
    change rotY (4 * π * ((1 : unitInterval) : ℝ)) = 1
    rw [Set.Icc.coe_one, mul_one,
      show (4 : ℝ) * π = ((2 : ℤ) : ℝ) * (2 * π) from by ring, ← rotY_zpow, rotY_two_pi,
      _root_.one_zpow])

@[simp]
theorem doubleKickflip_apply (t : unitInterval) : doubleKickflip t = rotY (4 * π * t) := rfl

/-- Pointwise identity $K(t)^2 = \mathrm{rotY}(4\pi t)$ for the double kickflip. -/
theorem doubleKickflip_apply_eq_sq (t : unitInterval) : doubleKickflip t = (kickflip t) ^ 2 := by
  rw [doubleKickflip_apply, kickflip_apply, sq, ← rotY_add]
  ring_nf

theorem doubleKickflip_one : doubleKickflip 1 = 1 := by
  rw [doubleKickflip_apply_eq_sq, kickflip_one, one_pow]

/-- The heelflip: $K(t)^{-1} = \mathrm{rotY}(-2\pi t)$. -/
def heelflip : TopologicalFlip where
  toContinuousMap := ⟨fun t ↦ rotY (-(2 * π * t)), by fun_prop⟩
  source' := by simp
  target' := Or.inl (by simp)

@[simp]
theorem heelflip_apply (t : unitInterval) : heelflip t = rotY (-(2 * π * t)) := rfl

/-- Pointwise identity $K(t)^{-1} = \mathrm{rotY}(-2\pi t)$ for the heelflip. -/
theorem heelflip_apply_eq_inv (t : unitInterval) : heelflip t = (kickflip t)⁻¹ := by
  rw [heelflip_apply, kickflip_apply, rotY_neg]

theorem heelflip_one : heelflip 1 = 1 := by simp

/-- The varial kickflip: $V(t) = S(t) K(t)$. -/
def varialKickflip : TopologicalFlip where
  toContinuousMap := ⟨fun t ↦ shoveIt t * kickflip t, by fun_prop⟩
  source' := by simp
  target' := Or.inr (by simp)

@[simp]
theorem varialKickflip_apply (t : unitInterval) : varialKickflip t = shoveIt t * kickflip t := rfl

theorem varialKickflip_one : varialKickflip 1 = flipO := by simp

/-- Simultaneous shove-it and kickflip do not commute in $\mathrm{SO}(3)$:
$S(1/2) K(1/2) \neq K(1/2) S(1/2)$. -/
theorem shoveIt_kickflip_noncomm :
    shoveIt ⟨1 / 2, by norm_num⟩ * kickflip ⟨1 / 2, by norm_num⟩ ≠
      kickflip ⟨1 / 2, by norm_num⟩ * shoveIt ⟨1 / 2, by norm_num⟩ := by
  intro h
  have h01 : Real.sin (π * (1 / 2)) = Real.cos (2 * π * (1 / 2)) * Real.sin (π * (1 / 2)) := by
    simpa [Fin.sum_univ_three] using congr_arg (fun A : SO3 ↦ A 0 1) h
  rw [show π * (1 / 2 : ℝ) = π / 2 from by ring, show 2 * π * (1 / 2 : ℝ) = π from by ring,
    Real.sin_pi_div_two, Real.cos_pi] at h01
  norm_num at h01

/-- The 360 flip: $S(t)^2 K(t)$. -/
def flip360 : TopologicalFlip where
  toContinuousMap := ⟨fun t ↦ (shoveIt t) ^ 2 * kickflip t, by fun_prop⟩
  source' := by simp
  target' := Or.inl (by simp)

@[simp]
theorem flip360_apply (t : unitInterval) : flip360 t = (shoveIt t) ^ 2 * kickflip t := rfl

/-- Pointwise expression of `flip360` in terms of `shoveIt360` and `kickflip`. -/
theorem flip360_apply_eq_shoveIt360_mul (t : unitInterval) :
    flip360 t = shoveIt360 t * kickflip t := by
  rw [flip360_apply, shoveIt360_apply_eq_sq]

theorem flip360_one : flip360 1 = 1 := by simp

/-- The varial heelflip: $S(t)^{-1} K(t)^{-1}$. -/
def varialHeelflip : TopologicalFlip where
  toContinuousMap := ⟨fun t ↦ (shoveIt t)⁻¹ * (kickflip t)⁻¹, by fun_prop⟩
  source' := by simp
  target' := Or.inr (by simp)

@[simp]
theorem varialHeelflip_apply (t : unitInterval) :
    varialHeelflip t = (shoveIt t)⁻¹ * (kickflip t)⁻¹ := rfl

/-- Pointwise expression of `varialHeelflip` in terms of `frontsideShoveIt` and `heelflip`. -/
theorem varialHeelflip_apply_eq_frontsideShoveIt_mul (t : unitInterval) :
    varialHeelflip t = frontsideShoveIt t * heelflip t := by
  rw [varialHeelflip_apply, frontsideShoveIt_apply_eq_inv, heelflip_apply_eq_inv]

theorem varialHeelflip_one : varialHeelflip 1 = flipO := by simp

/-- The $180^\circ$ $x$-axis rotation curve $U(t) = \mathrm{rotX}(\pi t)$ used in the hardflip. -/
def xRotationCurve (t : unitInterval) : SO3 := rotX (π * t)

@[simp]
theorem xRotationCurve_apply (t : unitInterval) : xRotationCurve t = rotX (π * t) := rfl

@[continuity, fun_prop]
theorem continuous_xRotationCurve : Continuous xRotationCurve := by
  unfold xRotationCurve
  fun_prop

theorem xRotationCurve_zero : xRotationCurve 0 = 1 := by simp

theorem xRotationCurve_one : xRotationCurve 1 = rotX π := by simp

/-- The hardflip: $U(t) K(t / 2) = \mathrm{rotX}(\pi t) \mathrm{rotY}(\pi t)$. -/
def hardflip : TopologicalFlip where
  toContinuousMap := ⟨fun t ↦ xRotationCurve t * rotY (π * t), by fun_prop⟩
  source' := by simp
  target' := Or.inr (by simp)

@[simp]
theorem hardflip_apply (t : unitInterval) : hardflip t = xRotationCurve t * rotY (π * t) := rfl

/-- Pointwise expression of `hardflip` as $U(t) K(t / 2)$. -/
theorem hardflip_apply_eq_mul_kickflip_half (t : unitInterval)
    (ht : (t : ℝ) / 2 ∈ unitInterval) :
    hardflip t = xRotationCurve t * kickflip ⟨(t : ℝ) / 2, ht⟩ := by
  simp only [hardflip_apply, kickflip_apply]
  congr 2
  ring

theorem hardflip_one : hardflip 1 = flipO := by simp

end

end Papers.arxiv_2108_06307

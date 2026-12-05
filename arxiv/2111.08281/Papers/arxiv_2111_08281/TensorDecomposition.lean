module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bin Liu,
"Invariants and dualities of a certain parabolic group",
arXiv:2111.08281 (v1), https://arxiv.org/abs/2111.08281.
Original paper copyright (c) 2021 Bin Liu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Papers.arxiv_2111_08281.EnhancedSpace
public import TauCeti.LinearAlgebra.PiTensorProduct.GeneralLinear
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Centralizer

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.RepresentationTheory.Maschke
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Symmetric.TensorAction.Faithful
import TauCeti.RingTheory.Semisimple.DoubleCentralizer

/-!
# Classical Schur-Weyl Duality and Set/Level Tensor Decomposition for Enhanced Spaces

Formalization of Sections 1.2 (eqs. `(1.5)`–`(1.7)`) and 1.3 (set-indexed and level-indexed tensor
subspace decomposition, lines 247–252) of Bin Liu, *Invariants and dualities of a certain parabolic
group* (`arXiv:2111.08281v1`, `main.tex`, lines 219–252).

## Main declarations

- `Papers.arxiv_2111_08281.glTensorPowerRep`, `permTensorRep`, `phiRep`, `psiRep`,
  `centralizer_glTensorPowerRep_eq_permRange`, `centralizer_permTensorRep_eq_glRange`,
  `permTensorRep_asAlgebraHom_injective_of_le`: coordinate-free classical Schur-Weyl duality over
  infinite fields with $(r!) \neq 0$ and in characteristic zero.
- `Papers.arxiv_2111_08281.setProj`, `setSubspace`, `directSum_isInternal_setSubspace`,
  `levelProj`, `levelSubspace`, `directSum_isInternal_levelSubspace`, `firstFinset`,
  `setSubspaceFirstEquiv`: orthogonal idempotent decomposition of $\underline{V}^{\otimes r}$ into
  $\underline{V}_I^{\otimes r}$ and $\underline{V}_l^{\otimes r}$, Levi/$\mathfrak{S}_r$
  intertwining, and $V^{\otimes l} \simeq \underline{V}_{\underline{l}}^{\otimes r}$.

## Source correspondence

- `main.tex`:
  - Section 1.2 (eqs. `(1.5)`–`(1.7)`): `glTensorPowerRep`, `permTensorRep`, `phiRep`, `psiRep`,
    `commute_permTensorRep_glTensorPowerRep`, `centralizer_glTensorPowerRep_eq_permRange`,
    `centralizer_permTensorRep_eq_glRange`, `permTensorRep_asAlgebraHom_injective_of_le`.
  - Section 1.3 (lines 247–252): `setProj`, `setSubspace`, `directSum_isInternal_setSubspace`,
    `levelProj`, `levelSubspace`, `directSum_isInternal_levelSubspace`, `firstFinset`,
    `setSubspaceFirstEquiv`.
-/

@[expose] public section

open scoped _root_.TensorProduct Nat

namespace Papers.arxiv_2111_08281

/-! ### 1. Classical Schur–Weyl Duality on Coordinate-Free Finite-Dimensional Spaces -/

section SchurWeylDuality
section General
variable (k W : Type*) [CommRing k] [AddCommGroup W] [Module k W] (r : ℕ)
/-- Diagonal action of `LinearMap.GeneralLinearGroup k W` on `⨂[k] _ : Fin r, W`. -/
noncomputable def glTensorPowerRep :
    Representation k (LinearMap.GeneralLinearGroup k W) (⨂[k] _ : Fin r, W) :=
  ⟨⟨fun g ↦ PiTensorProduct.map fun _ : Fin r ↦ (g : W →ₗ[k] W), by simp⟩,
    fun _ _ ↦ by rw [← PiTensorProduct.map_mul]; rfl⟩
lemma glTensorPowerRep_def (g : LinearMap.GeneralLinearGroup k W) :
    glTensorPowerRep k W r g = PiTensorProduct.map fun _ : Fin r ↦ (g : W →ₗ[k] W) := rfl
@[simp, grind =] lemma glTensorPowerRep_apply (g : LinearMap.GeneralLinearGroup k W) :
    glTensorPowerRep k W r g = PiTensorProduct.map fun _ : Fin r ↦ (g : W →ₗ[k] W) := rfl
/-- Permutation action of `Equiv.Perm (Fin r)` on `⨂[k] _ : Fin r, W`. -/
noncomputable def permTensorRep :
    Representation k (Equiv.Perm (Fin r)) (⨂[k] _ : Fin r, W) :=
  PiTensorProduct.reindexRepresentation k W (Fin r)
lemma permTensorRep_def :
    permTensorRep k W r = PiTensorProduct.reindexRepresentation k W (Fin r) := rfl
@[simp, grind =] lemma permTensorRep_apply (σ : Equiv.Perm (Fin r)) :
    permTensorRep k W r σ =
      (PiTensorProduct.reindex k (fun _ : Fin r ↦ W) σ).toLinearMap := by
  rw [permTensorRep_def, PiTensorProduct.reindexRepresentation_apply]
/-- `permTensorRep` commutes with `glTensorPowerRep`. -/
theorem commute_permTensorRep_glTensorPowerRep (σ : Equiv.Perm (Fin r))
    (g : LinearMap.GeneralLinearGroup k W) :
    Commute (permTensorRep k W r σ) (glTensorPowerRep k W r g) := by
  rw [permTensorRep_def, glTensorPowerRep_apply]
  exact PiTensorProduct.commute_reindexRepresentation_map k W (Fin r) σ (g : W →ₗ[k] W)
/-- The group-algebra action of `k[S_r]` commutes with `glTensorPowerRep`. -/
theorem commute_permTensorRep_asAlgebraHom_glTensorPowerRep
    (a : MonoidAlgebra k (Equiv.Perm (Fin r))) (g : LinearMap.GeneralLinearGroup k W) :
    Commute ((permTensorRep k W r).asAlgebraHom a) (glTensorPowerRep k W r g) := by
  rw [permTensorRep_def, glTensorPowerRep_apply]
  exact PiTensorProduct.commute_reindexRepresentation_asAlgebraHom_map k W (Fin r) a
    (g : W →ₗ[k] W)
end General

/-- Diagonal representation $\Phi$ of $\mathrm{GL}(\underline{V})$ on
$\underline{V}^{\otimes r}$. -/
noncomputable abbrev phiRep (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] (r : ℕ) :
    Representation k (LinearMap.GeneralLinearGroup k (EnhancedSpace k V))
      (⨂[k] _ : Fin r, EnhancedSpace k V) :=
  glTensorPowerRep k (EnhancedSpace k V) r
/-- Permutation representation $\Psi$ of $\mathfrak{S}_r$ on $\underline{V}^{\otimes r}$. -/
noncomputable abbrev psiRep (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] (r : ℕ) :
    Representation k (Equiv.Perm (Fin r)) (⨂[k] _ : Fin r, EnhancedSpace k V) :=
  permTensorRep k (EnhancedSpace k V) r

section DoubleCentralizer
variable {k W : Type*} [Field k] [AddCommGroup W] [Module k W] [FiniteDimensional k W] {r : ℕ}
private lemma toSubmodule_range_glTensorPowerRep_eq_span_map_const [Infinite k] :
    Subalgebra.toSubmodule (glTensorPowerRep k W r).asAlgebraHom.range =
      Submodule.span k (Set.range fun f : W →ₗ[k] W ↦
        PiTensorProduct.map fun _ : Fin r ↦ f) := by
  rw [Representation.toSubmodule_range_asAlgebraHom,
    ← PiTensorProduct.span_range_map_const_units_eq_span_range_map_const (K := k) (V := W)
      (ι := Fin r)]
  congr 1

/-- Commutant of `permTensorRep` equals the span of diagonal operators when `(r!)` is a unit. -/
theorem centralizer_permTensorRep_eq_span_map_const (hr : IsUnit (r ! : k)) :
    (Subalgebra.centralizer k (Set.range (permTensorRep k W r)) :
        Set (Module.End k (⨂[k] _ : Fin r, W))) =
      (Submodule.span k (Set.range fun f : W →ₗ[k] W ↦
        PiTensorProduct.map fun _ : Fin r ↦ f) : Set (Module.End k (⨂[k] _ : Fin r, W))) := by
  ext T
  rw [SetLike.mem_coe, SetLike.mem_coe, Subalgebra.mem_centralizer_iff,
    PiTensorProduct.mem_span_range_map_const_iff_forall_commute
      (by rwa [Fintype.card_fin] : IsUnit ((Fintype.card (Fin r))! : k))]
  exact ⟨fun h σ ↦ (h _ ⟨σ, rfl⟩).symm, fun h _ ⟨σ, hσ⟩ ↦ hσ ▸ (h σ).symm⟩

/-- **Classical Schur–Weyl duality (GL commutant)**: over an infinite field with `(r!) ≠ 0`, the
centralizer of `glTensorPowerRep k W r` is the image of `k[S_r]`. -/
theorem centralizer_glTensorPowerRep_eq_permRange [Infinite k] [NeZero (r ! : k)] :
    Subalgebra.centralizer k (Set.range (glTensorPowerRep k W r)) =
      (permTensorRep k W r).asAlgebraHom.range := by
  have hunit : IsUnit (r ! : k) := isUnit_iff_ne_zero.mpr (NeZero.ne (r ! : k))
  have hperm : Subalgebra.centralizer k ((permTensorRep k W r).asAlgebraHom.range :
      Set (Module.End k (⨂[k] _ : Fin r, W))) = (glTensorPowerRep k W r).asAlgebraHom.range := by
    apply SetLike.coe_injective
    have h1 : (Subalgebra.centralizer k ((permTensorRep k W r).asAlgebraHom.range :
        Set (Module.End k (⨂[k] _ : Fin r, W))) : Set (Module.End k (⨂[k] _ : Fin r, W))) =
        (Subalgebra.centralizer k (Set.range (permTensorRep k W r)) :
          Set (Module.End k (⨂[k] _ : Fin r, W))) := by
      ext T; rw [SetLike.mem_coe, SetLike.mem_coe, AlgHom.coe_range,
        Representation.mem_centralizer_range_asAlgebraHom_iff, Subalgebra.mem_centralizer_iff]
      exact ⟨fun h _ ⟨σ, hσ⟩ ↦ hσ ▸ (h σ).symm, fun h σ ↦ (h _ ⟨σ, rfl⟩).symm⟩
    rw [h1, centralizer_permTensorRep_eq_span_map_const hunit,
      ← toSubmodule_range_glTensorPowerRep_eq_span_map_const, Subalgebra.coe_toSubmodule]
  have : NeZero (Nat.card (Equiv.Perm (Fin r)) : k) := by
    rwa [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have : Module.Finite (Module.End ((permTensorRep k W r).asAlgebraHom.range)
      (⨂[k] _ : Fin r, W)) (⨂[k] _ : Fin r, W) := Module.Finite.of_restrictScalars_finite k _ _
  have hdc := AlgHom.centralizer_centralizer_range ((permTensorRep k W r).asAlgebraHom)
  rw [hperm] at hdc
  have hgl : Subalgebra.centralizer k (Set.range (glTensorPowerRep k W r)) =
      Subalgebra.centralizer k ((glTensorPowerRep k W r).asAlgebraHom.range :
        Set (Module.End k (⨂[k] _ : Fin r, W))) := by
    ext T; rw [Subalgebra.mem_centralizer_iff, AlgHom.coe_range,
      Representation.mem_centralizer_range_asAlgebraHom_iff]
    exact ⟨fun h g ↦ (h _ ⟨g, rfl⟩).symm, fun h _ ⟨g, hg⟩ ↦ hg ▸ (h g).symm⟩
  exact hgl.trans hdc

/-- **Classical Schur–Weyl duality (S_r commutant)**: over an infinite field with `(r!) ≠ 0`, the
centralizer of `permTensorRep k W r` is the image of `k[GL(W)]`. -/
theorem centralizer_permTensorRep_eq_glRange [Infinite k] [NeZero (r ! : k)] :
    Subalgebra.centralizer k (Set.range (permTensorRep k W r)) =
      (glTensorPowerRep k W r).asAlgebraHom.range := by
  apply SetLike.coe_injective
  rw [centralizer_permTensorRep_eq_span_map_const (isUnit_iff_ne_zero.mpr (NeZero.ne _)),
    ← toSubmodule_range_glTensorPowerRep_eq_span_map_const, Subalgebra.coe_toSubmodule]

/-- Characteristic-zero specialization of `centralizer_glTensorPowerRep_eq_permRange`. -/
theorem centralizer_glTensorPowerRep_eq_permRange_of_charZero [CharZero k] :
    Subalgebra.centralizer k (Set.range (glTensorPowerRep k W r)) =
      (permTensorRep k W r).asAlgebraHom.range :=
  let _ : NeZero (r ! : k) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)⟩
  centralizer_glTensorPowerRep_eq_permRange

/-- Characteristic-zero specialization of `centralizer_permTensorRep_eq_glRange`. -/
theorem centralizer_permTensorRep_eq_glRange_of_charZero [CharZero k] :
    Subalgebra.centralizer k (Set.range (permTensorRep k W r)) =
      (glTensorPowerRep k W r).asAlgebraHom.range :=
  let _ : NeZero (r ! : k) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)⟩
  centralizer_permTensorRep_eq_glRange

/-- Faithfulness of `k[S_r] → End_k(W^{⊗ r})` whenever `r ≤ Module.finrank k W`. -/
theorem permTensorRep_asAlgebraHom_injective_of_le (hr : r ≤ Module.finrank k W) :
    Function.Injective (permTensorRep k W r).asAlgebraHom := by
  let b := Module.finBasis k W
  let e : (⨂[k] _ : Fin r, Fin (Module.finrank k W) → k) ≃ₗ[k] (⨂[k] _ : Fin r, W) :=
    PiTensorProduct.congr fun _ ↦
      (Finsupp.linearEquivFunOnFinite k k (Fin (Module.finrank k W))).symm.trans b.repr.symm
  have hcomp : ∀ a : MonoidAlgebra k (Equiv.Perm (Fin r)),
      (permTensorRep k W r).asAlgebraHom a =
        e.conjAlgEquiv k (TauCeti.permTensorActionAlgHom k (Module.finrank k W) r a) := by
    intro a; induction a using MonoidAlgebra.induction_on with
    | of σ =>
      apply LinearMap.ext; intro x; obtain ⟨y, rfl⟩ := e.surjective x
      induction y using PiTensorProduct.induction_on with
      | smul_tprod c f =>
        rw [Representation.asAlgebraHom_of, TauCeti.permTensorActionAlgHom_def,
          Representation.asAlgebraHom_of, LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply,
          LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, e.symm_apply_apply,
          map_smul, map_smul, map_smul, permTensorRep_apply, TauCeti.permTensorAction_apply]
        simp [e]
      | add x₁ x₂ hx₁ hx₂ => simp only [map_add] at hx₁ hx₂ ⊢; rw [hx₁, hx₂]
    | add a₁ a₂ ha₁ ha₂ => simp only [map_add] at ha₁ ha₂ ⊢; rw [ha₁, ha₂]
    | smul c a ha => simp only [map_smul] at ha ⊢; rw [ha]
  intro a₁ a₂ h; rw [hcomp a₁, hcomp a₂] at h
  exact TauCeti.permTensorActionAlgHom_injective_of_le hr ((e.conjAlgEquiv k).injective h)
end DoubleCentralizer
end SchurWeylDuality

/-! ### 2. Slot-Subset Projections and Level Subspaces $\underline{V}_l^{\otimes r}$ -/

section SlotAndLevelDecomposition
private lemma directSum_isInternal_of_idempotents {R M ι : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [Fintype ι] [DecidableEq ι] (P : ι → Module.End R M)
    (hidem : ∀ i, P i * P i = P i) (horth : ∀ {i j}, i ≠ j → P i * P j = 0)
    (hsum : ∑ i : ι, P i = 1) :
    DirectSum.IsInternal (fun i ↦ LinearMap.range (P i)) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv h0 i hi
    have hi0 := congrArg (P i) h0; rw [map_zero, map_sum] at hi0
    have hterm : ∀ j ∈ s, P i (v j) = if j = i then v i else 0 := fun j hj ↦ by
      obtain ⟨w, hw⟩ := hv j hj
      by_cases hji : j = i
      · subst hji; rw [ite_eq_left rfl, ← hw, ← mul_apply_eq_comp, hidem]
      · rw [ite_eq_right (fun hc ↦ False.elim (hji hc)), ← hw, ← mul_apply_eq_comp,
          horth (Ne.symm hji), LinearMap.zero_apply]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hi] at hi0; exact hi0
  · rw [eq_top_iff]; intro x _
    have hx : x = ∑ i : ι, P i x := by rw [← LinearMap.sum_apply, hsum, one_apply_eq_self]
    rw [hx]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i (LinearMap.mem_range_self _ x)

section SetProjections
variable (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] (r : ℕ)
/-- Orthogonal projection `setProj k V r I` onto $\underline{V}_I^{\otimes r}$. -/
noncomputable def setProj (I : Finset (Fin r)) :
    Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V) :=
  PiTensorProduct.map fun i ↦ if i ∈ I then projVec k V else projEta k V
lemma setProj_def (I : Finset (Fin r)) :
    setProj k V r I = PiTensorProduct.map fun i ↦ if i ∈ I then projVec k V else projEta k V := rfl
@[simp] lemma setProj_tprod (I : Finset (Fin r)) (x : Fin r → EnhancedSpace k V) :
    setProj k V r I (PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k fun i ↦
        if i ∈ I then projVec k V (x i) else projEta k V (x i) := by
  classical
  rw [setProj_def, PiTensorProduct.map_tprod]; congr 1; ext i <;> by_cases hi : i ∈ I <;> simp [hi]
/-- The $I$-indexed tensor subspace $\underline{V}_I^{\otimes r} \le \underline{V}^{\otimes r}$. -/
noncomputable def setSubspace (I : Finset (Fin r)) :
    Submodule k (⨂[k] _ : Fin r, EnhancedSpace k V) := LinearMap.range (setProj k V r I)
lemma setSubspace_def (I : Finset (Fin r)) :
    setSubspace k V r I = LinearMap.range (setProj k V r I) := rfl
/-- Each `setProj k V r I` is idempotent. -/
@[simp] theorem setProj_mul_self (I : Finset (Fin r)) :
    setProj k V r I * setProj k V r I = setProj k V r I := by
  classical
  rw [setProj_def, ← PiTensorProduct.map_mul]; congr 1; ext i x <;>
    by_cases hi : i ∈ I <;> simp [hi]
/-- Distinct subsets yield orthogonal projections `setProj k V r I * setProj k V r J = 0`. -/
theorem setProj_mul_of_ne {I J : Finset (Fin r)} (hIJ : I ≠ J) :
    setProj k V r I * setProj k V r J = 0 := by
  classical
  rw [setProj_def, setProj_def, ← PiTensorProduct.map_mul]
  have hne : ∃ i : Fin r, (i ∈ I ∧ i ∉ J) ∨ (i ∉ I ∧ i ∈ J) := by
    by_contra h; push Not at h
    exact hIJ (Finset.ext fun i ↦ ⟨fun hi ↦ (h i).1 hi, fun hj ↦ by
      by_contra hni; exact (h i).2 hni hj⟩)
  ext x; obtain ⟨i, ⟨hI, hJ⟩ | ⟨hI, hJ⟩⟩ := hne
  · have hc : ((if i ∈ I then projVec k V else projEta k V) *
        (if i ∈ J then projVec k V else projEta k V)) (x i) = 0 := by
      rw [ite_eq_left hI, ite_eq_right (fun h ↦ False.elim (hJ h)), projVec_mul_projEta,
        LinearMap.zero_apply]
    simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, LinearMap.zero_apply]
    exact (PiTensorProduct.tprod k).map_coord_zero i hc
  · have hc : ((if i ∈ I then projVec k V else projEta k V) *
        (if i ∈ J then projVec k V else projEta k V)) (x i) = 0 := by
      rw [ite_eq_right (fun h ↦ False.elim (hI h)), ite_eq_left hJ, projEta_mul_projVec,
        LinearMap.zero_apply]
    simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, LinearMap.zero_apply]
    exact (PiTensorProduct.tprod k).map_coord_zero i hc
/-- Completeness of the family of projections `setProj k V r I`. -/
@[simp] theorem sum_setProj : ∑ I : Finset (Fin r), setProj k V r I = 1 := by
  classical
  ext x
  change (∑ I : Finset (Fin r), setProj k V r I) (PiTensorProduct.tprod k x) =
    (1 : Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)) (PiTensorProduct.tprod k x)
  rw [LinearMap.sum_apply, one_apply_eq_self]
  have hx : x = (fun i ↦ projVec k V (x i)) + fun i ↦ projEta k V (x i) := by ext i <;> simp
  conv_rhs => rw [hx]
  rw [(PiTensorProduct.tprod k).map_add_univ (fun i ↦ projVec k V (x i))
    (fun i ↦ projEta k V (x i))]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [setProj_tprod]; rfl
@[simp, grind =] theorem mem_setSubspace_iff_setProj_eq_self {I : Finset (Fin r)}
    {x : ⨂[k] _ : Fin r, EnhancedSpace k V} :
    x ∈ setSubspace k V r I ↔ setProj k V r I x = x := by
  rw [setSubspace_def, LinearMap.mem_range]
  exact ⟨by rintro ⟨y, rfl⟩; rw [← mul_apply_eq_comp, setProj_mul_self], fun hx ↦ ⟨x, hx⟩⟩
/-- Pure-tensor membership in `setSubspace k V r I`. -/
theorem tprod_mem_setSubspace (I : Finset (Fin r)) (u : Fin r → V) (c : Fin r → k) :
    PiTensorProduct.tprod k (fun i ↦ if i ∈ I then ofVec k V (u i) else c i • eta k V) ∈
      setSubspace k V r I := by
  classical
  rw [mem_setSubspace_iff_setProj_eq_self, setProj_tprod]; congr 1; ext i <;>
    by_cases hi : i ∈ I <;> simp [hi]
theorem tprod_ofVec_eta_mem_setSubspace (I : Finset (Fin r)) (u : Fin r → V) :
    PiTensorProduct.tprod k (fun i ↦ if i ∈ I then ofVec k V (u i) else eta k V) ∈
      setSubspace k V r I := by
  simpa using tprod_mem_setSubspace k V r I u (fun _ ↦ 1)
/-- Internal direct sum decomposition of $\underline{V}^{\otimes r}$ into `setSubspace k V r I`. -/
theorem directSum_isInternal_setSubspace : DirectSum.IsInternal (setSubspace k V r) := by
  classical
  exact directSum_isInternal_of_idempotents (setProj k V r) (setProj_mul_self k V r)
    (fun h ↦ setProj_mul_of_ne k V r h) (sum_setProj k V r)
/-- Permutation intertwining for `setProj`. -/
theorem psiRep_mul_setProj (τ : Equiv.Perm (Fin r)) (I : Finset (Fin r)) :
    psiRep k V r τ * setProj k V r I = setProj k V r (I.map τ.toEmbedding) * psiRep k V r τ := by
  classical
  ext x
  simp only [LinearMap.compMultilinearMap_apply, mul_apply_eq_comp, psiRep, permTensorRep_apply,
    LinearEquiv.coe_toLinearMap, setProj_tprod, PiTensorProduct.reindex_tprod]
  congr 1; funext i
  have hmem : (i ∈ I.map τ.toEmbedding) ↔ τ.symm i ∈ I := by
    rw [Finset.mem_map]
    exact ⟨by rintro ⟨j, hj, rfl⟩; simpa using hj, fun hi ↦ ⟨τ.symm i, hi, by simp⟩⟩
  by_cases hi : τ.symm i ∈ I
  · rw [ite_eq_left hi, ite_eq_left (hmem.mpr hi)]
  · rw [ite_eq_right (fun hc ↦ False.elim (hi hc)),
      ite_eq_right (fun hc ↦ False.elim (hi (hmem.mp hc)))]
/-- Permutation intertwining for `setSubspace`. -/
theorem map_psiRep_setSubspace (τ : Equiv.Perm (Fin r)) (I : Finset (Fin r)) :
    (setSubspace k V r I).map (psiRep k V r τ) = setSubspace k V r (I.map τ.toEmbedding) := by
  ext y; rw [Submodule.mem_map]; refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩; rw [mem_setSubspace_iff_setProj_eq_self] at hx ⊢
    calc setProj k V r (I.map τ.toEmbedding) (psiRep k V r τ x)
        = (setProj k V r (I.map τ.toEmbedding) * psiRep k V r τ) x := rfl
      _ = (psiRep k V r τ * setProj k V r I) x := by rw [psiRep_mul_setProj]
      _ = psiRep k V r τ x := by rw [mul_apply_eq_comp, hx]
  · rw [mem_setSubspace_iff_setProj_eq_self] at hy
    refine ⟨psiRep k V r τ⁻¹ y, ?_, ?_⟩
    · rw [mem_setSubspace_iff_setProj_eq_self]
      have hmap : (I.map τ.toEmbedding).map τ⁻¹.toEmbedding = I := by
        ext j; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
        exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha,
          fun hj ↦ ⟨τ j, ⟨j, hj, rfl⟩, by simp⟩⟩
      have hcomm : psiRep k V r τ⁻¹ * setProj k V r (I.map τ.toEmbedding) =
          setProj k V r I * psiRep k V r τ⁻¹ := by
        simpa [hmap] using psiRep_mul_setProj k V r τ⁻¹ (I.map τ.toEmbedding)
      calc setProj k V r I (psiRep k V r τ⁻¹ y)
          = (setProj k V r I * psiRep k V r τ⁻¹) y := rfl
        _ = (psiRep k V r τ⁻¹ * setProj k V r (I.map τ.toEmbedding)) y := by rw [← hcomm]
        _ = psiRep k V r τ⁻¹ y := by rw [mul_apply_eq_comp, hy]
    · rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
/-- `phiRep k V r (glEmbed k V g)` commutes with `setProj k V r I`. -/
theorem commute_phiRep_glEmbed_setProj (g : LinearMap.GeneralLinearGroup k V)
    (I : Finset (Fin r)) : Commute (phiRep k V r (glEmbed k V g)) (setProj k V r I) := by
  classical
  apply LinearMap.ext; intro t; induction t using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul, mul_apply_eq_comp, phiRep, glTensorPowerRep_apply, setProj_tprod,
      PiTensorProduct.map_tprod]; congr 2; ext i <;> by_cases hi : i ∈ I <;> simp [hi]
  | add t₁ t₂ ht₁ ht₂ => simp only [map_add] at ht₁ ht₂ ⊢; rw [ht₁, ht₂]
/-- `G_m`-weight action on `setProj k V r I`. -/
theorem phiRep_gmEmbed_mul_setProj (c : kˣ) (I : Finset (Fin r)) :
    phiRep k V r (gmEmbed k V c) * setProj k V r I =
      ((c : k) ^ (r - I.card)) • setProj k V r I := by
  classical
  ext x
  simp only [LinearMap.compMultilinearMap_apply, mul_apply_eq_comp, LinearMap.smul_apply, phiRep,
    glTensorPowerRep_apply, setProj_tprod, PiTensorProduct.map_tprod]
  have hfactor : ∀ i : Fin r,
      (gmEmbed k V c : EnhancedSpace k V →ₗ[k] EnhancedSpace k V)
          (if i ∈ I then projVec k V (x i) else projEta k V (x i)) =
        (if i ∈ I then (1 : k) else (c : k)) •
          (if i ∈ I then projVec k V (x i) else projEta k V (x i)) := fun i ↦ by
    ext <;> by_cases hi : i ∈ I <;> simp [hi]
  have hmult :
      PiTensorProduct.tprod k (fun i ↦
          (gmEmbed k V c : EnhancedSpace k V →ₗ[k] EnhancedSpace k V)
            (if i ∈ I then projVec k V (x i) else projEta k V (x i))) =
        (∏ i : Fin r, if i ∈ I then (1 : k) else (c : k)) •
          PiTensorProduct.tprod k (fun i ↦
            if i ∈ I then projVec k V (x i) else projEta k V (x i)) := by
    conv_lhs => arg 2; ext i; rw [hfactor i]
    exact (PiTensorProduct.tprod k).map_smul_univ _ _
  rw [hmult]; congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]; congr 1
  have hcompl : Finset.univ.filter (fun i : Fin r ↦ i ∉ I) = Finset.univ \ I := by ext i; simp
  rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ,
    Fintype.card_fin]
/-- Right-multiplication version of `phiRep_gmEmbed_mul_setProj`. -/
theorem setProj_mul_phiRep_gmEmbed (c : kˣ) (I : Finset (Fin r)) :
    setProj k V r I * phiRep k V r (gmEmbed k V c) =
      ((c : k) ^ (r - I.card)) • setProj k V r I := by
  classical
  rw [← phiRep_gmEmbed_mul_setProj]; ext x
  simp only [LinearMap.compMultilinearMap_apply, mul_apply_eq_comp, phiRep, glTensorPowerRep_apply,
    setProj_tprod, PiTensorProduct.map_tprod]; congr 1; ext i <;> by_cases hi : i ∈ I <;> simp [hi]
end SetProjections

section LevelProjections
variable (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] (r : ℕ)
/-- Level-$l$ projection `levelProj k V r l` onto $\underline{V}_l^{\otimes r}$. -/
noncomputable def levelProj (l : ℕ) : Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V) :=
  ∑ I ∈ Finset.powersetCard l (Finset.univ : Finset (Fin r)), setProj k V r I
lemma levelProj_def (l : ℕ) :
    levelProj k V r l =
      ∑ I ∈ Finset.powersetCard l (Finset.univ : Finset (Fin r)), setProj k V r I := rfl
/-- The level-$l$ subspace $\underline{V}_l^{\otimes r}$. -/
noncomputable def levelSubspace (l : ℕ) : Submodule k (⨂[k] _ : Fin r, EnhancedSpace k V) :=
  ⨆ I ∈ Finset.powersetCard l (Finset.univ : Finset (Fin r)), setSubspace k V r I
lemma levelSubspace_def (l : ℕ) :
    levelSubspace k V r l =
      ⨆ I ∈ Finset.powersetCard l (Finset.univ : Finset (Fin r)), setSubspace k V r I := rfl
/-- `levelProj k V r l` is idempotent. -/
@[simp] theorem levelProj_mul_self (l : ℕ) :
    levelProj k V r l * levelProj k V r l = levelProj k V r l := by
  classical
  rw [levelProj_def, Finset.sum_mul]; refine Finset.sum_congr rfl fun I hI ↦ ?_
  rw [Finset.mul_sum]
  have hterm : ∀ J ∈ Finset.powersetCard l (Finset.univ : Finset (Fin r)),
      setProj k V r I * setProj k V r J = if J = I then setProj k V r I else 0 := fun J _ ↦ by
    by_cases hJI : J = I
    · subst hJI; simp
    · simp [hJI, setProj_mul_of_ne k V r (Ne.symm hJI)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hI]
/-- Distinct levels yield orthogonal projections `levelProj k V r l₁ * levelProj k V r l₂ = 0`. -/
theorem levelProj_mul_of_ne {l₁ l₂ : ℕ} (h : l₁ ≠ l₂) :
    levelProj k V r l₁ * levelProj k V r l₂ = 0 := by
  classical
  rw [levelProj_def, levelProj_def, Finset.sum_mul]
  refine Finset.sum_eq_zero fun I hI ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun J hJ ↦ ?_
  rw [Finset.mem_powersetCard] at hI hJ
  exact setProj_mul_of_ne k V r fun heq ↦ h (hI.2.symm.trans (heq ▸ hJ.2))
/-- Level projections over `Fin (r + 1)` sum to `1`. -/
@[simp] theorem sum_levelProj_fin : ∑ l : Fin (r + 1), levelProj k V r l.1 = 1 := by
  classical
  rw [← sum_setProj k V r]; simp_rw [levelProj_def]
  let g : Finset (Fin r) → Fin (r + 1) := fun I ↦
    ⟨I.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ I)⟩
  have hpart := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Finset (Fin r))))
    (t := (Finset.univ : Finset (Fin (r + 1))))
    (g := g) (fun _ _ ↦ Finset.mem_univ _) (fun I ↦ setProj k V r I)
  rw [← hpart]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext I; simp [g, Fin.ext_iff]
/-- `levelSubspace k V r l` equals `LinearMap.range (levelProj k V r l)`. -/
theorem levelSubspace_eq_range_levelProj (l : ℕ) :
    levelSubspace k V r l = LinearMap.range (levelProj k V r l) := by
  classical
  refine le_antisymm (iSup₂_le fun I hI ↦ ?_) ?_
  · rintro _ ⟨x, rfl⟩; refine ⟨setProj k V r I x, ?_⟩
    change (levelProj k V r l * setProj k V r I) x = setProj k V r I x
    rw [levelProj_def, Finset.sum_mul]
    have hterm : ∀ J ∈ Finset.powersetCard l (Finset.univ : Finset (Fin r)),
        setProj k V r J * setProj k V r I = if J = I then setProj k V r I else 0 := fun J _ ↦ by
      by_cases hJI : J = I
      · subst hJI; simp
      · simp [hJI, setProj_mul_of_ne k V r hJI]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hI]
  · rintro _ ⟨x, rfl⟩; rw [levelProj_def, LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun I hI ↦ Submodule.mem_iSup_of_mem I
      (Submodule.mem_iSup_of_mem hI (LinearMap.mem_range_self (setProj k V r I) x))
@[simp, grind =] theorem mem_levelSubspace_iff_levelProj_eq_self {l : ℕ}
    {x : ⨂[k] _ : Fin r, EnhancedSpace k V} :
    x ∈ levelSubspace k V r l ↔ levelProj k V r l x = x := by
  rw [levelSubspace_eq_range_levelProj, LinearMap.mem_range]
  exact ⟨by rintro ⟨y, rfl⟩; rw [← mul_apply_eq_comp, levelProj_mul_self], fun hx ↦ ⟨x, hx⟩⟩
/-- Internal direct sum decomposition of $\underline{V}^{\otimes r}$ into `levelSubspace`. -/
theorem directSum_isInternal_levelSubspace :
    DirectSum.IsInternal (fun l : Fin (r + 1) ↦ levelSubspace k V r l.1) := by
  have heq : (fun l : Fin (r + 1) ↦ levelSubspace k V r l.1) =
      fun l : Fin (r + 1) ↦ LinearMap.range (levelProj k V r l.1) :=
    funext fun l ↦ levelSubspace_eq_range_levelProj k V r l.1
  rw [heq]
  exact directSum_isInternal_of_idempotents (fun l : Fin (r + 1) ↦ levelProj k V r l.1)
    (fun l ↦ levelProj_mul_self k V r l.1)
    (fun h ↦ levelProj_mul_of_ne k V r fun hv ↦ h (Fin.ext hv))
    (sum_levelProj_fin k V r)
/-- Every `τ ∈ S_r` commutes with `levelProj k V r l`. -/
theorem commute_psiRep_levelProj (τ : Equiv.Perm (Fin r)) (l : ℕ) :
    Commute (psiRep k V r τ) (levelProj k V r l) := by
  classical
  change psiRep k V r τ * levelProj k V r l = levelProj k V r l * psiRep k V r τ
  rw [levelProj_def, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_congr rfl fun I _ ↦ psiRep_mul_setProj k V r τ I]
  let eFinset : Finset (Fin r) ≃ Finset (Fin r) :=
    { toFun := fun I ↦ I.map τ.toEmbedding
      invFun := fun I ↦ I.map τ.symm.toEmbedding
      left_inv := fun I ↦ by
        ext j; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
        exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha,
          fun hj ↦ ⟨τ j, ⟨j, hj, rfl⟩, by simp⟩⟩
      right_inv := fun I ↦ by
        ext j; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
        exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha,
          fun hj ↦ ⟨τ.symm j, ⟨j, hj, rfl⟩, by simp⟩⟩ }
  refine Finset.sum_equiv eFinset ?_ (fun _ _ ↦ rfl)
  intro I; simp [eFinset, Finset.mem_powersetCard]
/-- Every element of `k[S_r]` commutes with `levelProj k V r l`. -/
theorem commute_psiRep_asAlgebraHom_levelProj (a : MonoidAlgebra k (Equiv.Perm (Fin r)))
    (l : ℕ) : Commute ((psiRep k V r).asAlgebraHom a) (levelProj k V r l) := by
  induction a using MonoidAlgebra.induction_on with
  | of τ => simpa only [Representation.asAlgebraHom_of] using commute_psiRep_levelProj k V r τ l
  | add _ _ ha hb => simpa only [map_add] using ha.add_left hb
  | smul c _ ha => simpa only [map_smul] using ha.smul_left c
/-- `phiRep k V r (glEmbed k V g)` commutes with `levelProj k V r l`. -/
theorem commute_phiRep_glEmbed_levelProj (g : LinearMap.GeneralLinearGroup k V) (l : ℕ) :
    Commute (phiRep k V r (glEmbed k V g)) (levelProj k V r l) := by
  rw [levelProj_def]
  exact Commute.sum_right _ _ _ fun I _ ↦ commute_phiRep_glEmbed_setProj k V r g I
/-- `G_m`-eigenvalue formula on `levelProj k V r l`. -/
theorem phiRep_gmEmbed_mul_levelProj (c : kˣ) (l : ℕ) :
    phiRep k V r (gmEmbed k V c) * levelProj k V r l =
      ((c : k) ^ (r - l)) • levelProj k V r l := by
  rw [levelProj_def, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  rw [Finset.mem_powersetCard] at hI
  rw [phiRep_gmEmbed_mul_setProj k V r c I, hI.2]
/-- Right-multiplication version of `phiRep_gmEmbed_mul_levelProj`. -/
theorem levelProj_mul_phiRep_gmEmbed (c : kˣ) (l : ℕ) :
    levelProj k V r l * phiRep k V r (gmEmbed k V c) =
      ((c : k) ^ (r - l)) • levelProj k V r l := by
  rw [levelProj_def, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  rw [Finset.mem_powersetCard] at hI
  rw [setProj_mul_phiRep_gmEmbed k V r c I, hI.2]
end LevelProjections

section FirstFinsetEquiv
/-- Canonical initial $l$-element subset $\underline{l} = \{i \in \mathrm{Fin}\, r \mid i < l\}$. -/
def firstFinset (r l : ℕ) : Finset (Fin r) := Finset.univ.filter (fun i : Fin r ↦ i.1 < l)
lemma firstFinset_def (r l : ℕ) :
    firstFinset r l = Finset.univ.filter (fun i : Fin r ↦ i.1 < l) := rfl
@[simp, grind =] lemma mem_firstFinset_iff {r l : ℕ} {i : Fin r} :
    i ∈ firstFinset r l ↔ i.1 < l := by simp [firstFinset_def]
@[simp] lemma card_firstFinset_of_le {r l : ℕ} (hl : l ≤ r) : (firstFinset r l).card = l := by
  have heq : firstFinset r l = Finset.univ.map (Fin.castLEEmb hl) := by
    ext i; simp only [mem_firstFinset_iff, Finset.mem_map, Finset.mem_univ, Fin.castLEEmb_apply,
      true_and]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

variable (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
private lemma update_embed_vec {r l : ℕ} [DecidableEq (Fin l)] [DecidableEq (Fin r)] (hl : l ≤ r)
    (u : Fin l → V) (j : Fin l) (z : V) :
    (fun i : Fin r ↦ if h : i.1 < l then ofVec k V (Function.update u j z ⟨i.1, h⟩) else eta k V) =
      Function.update (fun i : Fin r ↦ if h : i.1 < l then ofVec k V (u ⟨i.1, h⟩) else eta k V)
        (Fin.castLE hl j) (ofVec k V z) := by
  ext i
  · by_cases hi : i = Fin.castLE hl j
    · subst hi; simp [j.isLt]
    · have hne : ∀ h : i.1 < l, (⟨i.1, h⟩ : Fin l) ≠ j := fun h heq ↦
        hi (Fin.ext (by simpa using congrArg Fin.val heq))
      by_cases hil : i.1 < l
      · simp [hil, hi, Function.update_of_ne (hne hil)]
      · simp [hil, hi]
  · by_cases hi : i = Fin.castLE hl j
    · subst hi; simp [j.isLt]
    · by_cases hil : i.1 < l <;> simp [hil, hi]

/-- Multilinear map from `Fin l → V` to `setSubspace k V r (firstFinset r l)`. -/
noncomputable def setSubspaceFirstMultilinear (r l : ℕ) (hl : l ≤ r) :
    MultilinearMap (RingHom.id k) (fun _ : Fin l ↦ V) (setSubspace k V r (firstFinset r l)) where
  toFun u :=
    ⟨PiTensorProduct.tprod k (fun i : Fin r ↦
        if h : i.1 < l then ofVec k V (u ⟨i.1, h⟩) else eta k V),
      by classical rw [mem_setSubspace_iff_setProj_eq_self, setProj_tprod]; congr 1; ext i <;>
          by_cases h : i.1 < l <;> simp [h]⟩
  map_update_add' := fun u j x y ↦ Subtype.ext <| by
    change PiTensorProduct.tprod k (fun i : Fin r ↦
        if h : i.1 < l then ofVec k V (Function.update u j (x + y) ⟨i.1, h⟩) else eta k V) =
      PiTensorProduct.tprod k (fun i : Fin r ↦
          if h : i.1 < l then ofVec k V (Function.update u j x ⟨i.1, h⟩) else eta k V) +
        PiTensorProduct.tprod k (fun i : Fin r ↦
          if h : i.1 < l then ofVec k V (Function.update u j y ⟨i.1, h⟩) else eta k V)
    rw [update_embed_vec k V hl u j (x + y), update_embed_vec k V hl u j x,
      update_embed_vec k V hl u j y, map_add, MultilinearMap.map_update_add]
  map_update_smul' := fun u j c x ↦ Subtype.ext <| by
    change PiTensorProduct.tprod k (fun i : Fin r ↦
        if h : i.1 < l then ofVec k V (Function.update u j (c • x) ⟨i.1, h⟩) else eta k V) =
      c • PiTensorProduct.tprod k (fun i : Fin r ↦
        if h : i.1 < l then ofVec k V (Function.update u j x ⟨i.1, h⟩) else eta k V)
    rw [update_embed_vec k V hl u j (c • x), update_embed_vec k V hl u j x, map_smul,
      MultilinearMap.map_update_smul, RingHom.id_apply]

omit [AddCommGroup V] [Module k V] in
private lemma update_inv_lt_prod {r l : ℕ} [DecidableEq (Fin r)] {i : Fin r} (hi : i.1 < l)
    (y : Fin r → EnhancedSpace k V) (z : EnhancedSpace k V) :
    (∏ t ∈ Finset.univ.filter (fun t : Fin r ↦ ¬ t.1 < l), (Function.update y i z t).etaCoeff) =
      ∏ t ∈ Finset.univ.filter (fun t : Fin r ↦ ¬ t.1 < l), (y t).etaCoeff :=
  Finset.prod_congr rfl fun t ht ↦ by
    simp [Function.update_of_ne (fun h : t = i ↦ (Finset.mem_filter.mp ht).2 (h ▸ hi))]

omit [CommRing k] [AddCommGroup V] [Module k V] in
private lemma update_inv_lt_vec {r l : ℕ} [DecidableEq (Fin r)] (hl : l ≤ r) {i : Fin r}
    (hi : i.1 < l) (y : Fin r → EnhancedSpace k V) (z : EnhancedSpace k V) :
    (fun j : Fin l ↦ (Function.update y i z (Fin.castLE hl j)).vec) =
      Function.update (fun j : Fin l ↦ (y (Fin.castLE hl j)).vec) ⟨i.1, hi⟩ z.vec := by
  ext j; by_cases hj : j = ⟨i.1, hi⟩
  · subst hj; have hcast : Fin.castLE hl ⟨i.1, hi⟩ = i := Fin.ext rfl; simp [hcast]
  · have hne : Fin.castLE hl j ≠ i := fun h ↦ hj (Fin.ext (by simpa using congrArg Fin.val h))
    simp [hj, Function.update_of_ne hne]

omit [CommRing k] [AddCommGroup V] [Module k V] in
private lemma update_inv_ge_vec {r l : ℕ} [DecidableEq (Fin r)] (hl : l ≤ r) {i : Fin r}
    (hi : ¬ i.1 < l) (y : Fin r → EnhancedSpace k V) (z : EnhancedSpace k V) :
    (fun j : Fin l ↦ (Function.update y i z (Fin.castLE hl j)).vec) =
      fun j : Fin l ↦ (y (Fin.castLE hl j)).vec := by
  ext j; simp [Function.update_of_ne (fun h : Fin.castLE hl j = i ↦ hi (h ▸ j.isLt))]

omit [AddCommGroup V] [Module k V] in
private lemma update_inv_ge_prod {r l : ℕ} [DecidableEq (Fin r)] {i : Fin r} (hi : ¬ i.1 < l)
    (y : Fin r → EnhancedSpace k V) (z : EnhancedSpace k V) :
    (∏ t ∈ Finset.univ.filter (fun t : Fin r ↦ ¬ t.1 < l), (Function.update y i z t).etaCoeff) =
      z.etaCoeff * ∏ t ∈ (Finset.univ.filter (fun t : Fin r ↦ ¬ t.1 < l)).erase i,
        (y t).etaCoeff := by
  let S : Finset (Fin r) := Finset.univ.filter (fun t : Fin r ↦ ¬ t.1 < l)
  have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  rw [← Finset.mul_prod_erase S _ hmem, Function.update_self]
  congr 1; exact Finset.prod_congr rfl fun t ht ↦ by
    simp [Function.update_of_ne (Finset.ne_of_mem_erase ht)]

/-- Multilinear map from `Fin r → EnhancedSpace k V` to `⨂[k] _ : Fin l, V` used as the inverse
of `setSubspaceFirstEquiv`. -/
noncomputable def setSubspaceFirstInvMultilinear (r l : ℕ) (hl : l ≤ r) :
    MultilinearMap (RingHom.id k) (fun _ : Fin r ↦ EnhancedSpace k V) (⨂[k] _ : Fin l, V) where
  toFun y :=
    (∏ i ∈ Finset.univ.filter (fun i : Fin r ↦ ¬ i.1 < l), (y i).etaCoeff) •
      PiTensorProduct.tprod k (fun j : Fin l ↦ (y (Fin.castLE hl j)).vec)
  map_update_add' := fun y i x₁ x₂ ↦ by
    by_cases hi : i.1 < l
    · rw [update_inv_lt_prod k V hi, update_inv_lt_prod k V hi, update_inv_lt_prod k V hi,
        update_inv_lt_vec k V hl hi, update_inv_lt_vec k V hl hi, update_inv_lt_vec k V hl hi,
        EnhancedSpace.add_vec, MultilinearMap.map_update_add, smul_add]
    · rw [update_inv_ge_vec k V hl hi, update_inv_ge_vec k V hl hi, update_inv_ge_vec k V hl hi,
        update_inv_ge_prod k V hi, update_inv_ge_prod k V hi, update_inv_ge_prod k V hi,
        EnhancedSpace.add_etaCoeff, add_mul, add_smul]
  map_update_smul' := fun y i c x ↦ by
    by_cases hi : i.1 < l
    · rw [update_inv_lt_prod k V hi, update_inv_lt_prod k V hi,
        update_inv_lt_vec k V hl hi, update_inv_lt_vec k V hl hi,
        EnhancedSpace.smul_vec, MultilinearMap.map_update_smul, smul_comm]
    · rw [update_inv_ge_vec k V hl hi, update_inv_ge_vec k V hl hi,
        update_inv_ge_prod k V hi, update_inv_ge_prod k V hi,
        EnhancedSpace.smul_etaCoeff, smul_eq_mul, mul_assoc, mul_smul, RingHom.id_apply]

private lemma lift_first_comp_inv_on_setProj (r l : ℕ) (hl : l ≤ r)
    (y : ⨂[k] _ : Fin r, EnhancedSpace k V) :
    (PiTensorProduct.lift (setSubspaceFirstMultilinear k V r l hl)
        (PiTensorProduct.lift (setSubspaceFirstInvMultilinear k V r l hl)
          (setProj k V r (firstFinset r l) y)) : ⨂[k] _ : Fin r, EnhancedSpace k V) =
      setProj k V r (firstFinset r l) y := by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    rw [map_smul, map_smul, map_smul, Submodule.coe_smul, setProj_tprod]; congr 1
    simp only [mem_firstFinset_iff]
    have hlift :
        PiTensorProduct.lift (setSubspaceFirstInvMultilinear k V r l hl)
            (PiTensorProduct.tprod k fun i : Fin r ↦
              if i.1 < l then projVec k V (x i) else projEta k V (x i)) =
          (∏ i ∈ Finset.univ.filter (fun i : Fin r ↦ ¬ i.1 < l), (x i).etaCoeff) •
            PiTensorProduct.tprod k (fun j : Fin l ↦ (x (Fin.castLE hl j)).vec) := by
      rw [PiTensorProduct.lift.tprod]; dsimp [setSubspaceFirstInvMultilinear]; congr 1
      · exact Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
      · congr 1; ext j; simp [j.isLt]
    rw [hlift, map_smul, Submodule.coe_smul, PiTensorProduct.lift.tprod]
    change (∏ i ∈ Finset.univ.filter (fun i : Fin r ↦ ¬ i.1 < l), (x i).etaCoeff) •
        PiTensorProduct.tprod k (fun i : Fin r ↦
          if h : i.1 < l then ofVec k V (x (Fin.castLE hl ⟨i.1, h⟩)).vec else eta k V) =
      PiTensorProduct.tprod k (fun i : Fin r ↦
        if i.1 < l then projVec k V (x i) else projEta k V (x i))
    have hfact :
        (fun i : Fin r ↦ if i.1 < l then projVec k V (x i) else projEta k V (x i)) =
          fun i : Fin r ↦ (if i.1 < l then (1 : k) else (x i).etaCoeff) •
            (if h : i.1 < l then ofVec k V (x (Fin.castLE hl ⟨i.1, h⟩)).vec else eta k V) := by
      ext i <;> by_cases hi : i.1 < l <;> simp [hi]
    rw [hfact, (PiTensorProduct.tprod k).map_smul_univ]
    congr 1; simp_rw [RingHom.id_apply]; rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
  | add y₁ y₂ hy₁ hy₂ => rw [map_add, map_add, map_add, Submodule.coe_add, hy₁, hy₂]

/-- Canonical linear equivalence `V^{⊗ l} ≃ₗ[k] V_{firstFinset r l}^{⊗ r}`. -/
noncomputable def setSubspaceFirstEquiv (r l : ℕ) (hl : l ≤ r) :
    (⨂[k] _ : Fin l, V) ≃ₗ[k] setSubspace k V r (firstFinset r l) :=
  LinearEquiv.ofLinearMap
    (PiTensorProduct.lift (setSubspaceFirstMultilinear k V r l hl))
    ((PiTensorProduct.lift (setSubspaceFirstInvMultilinear k V r l hl)).comp
      (Submodule.subtype _))
    (LinearMap.ext fun z ↦ Subtype.ext <| by
      obtain ⟨y, hy⟩ := z.2
      change (PiTensorProduct.lift (setSubspaceFirstMultilinear k V r l hl)
          (PiTensorProduct.lift (setSubspaceFirstInvMultilinear k V r l hl) z.1) :
          ⨂[k] _ : Fin r, EnhancedSpace k V) = z.1
      rw [← hy]; exact lift_first_comp_inv_on_setProj k V r l hl y)
    (PiTensorProduct.ext <| MultilinearMap.ext fun u ↦ by
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
        Submodule.subtype_apply, PiTensorProduct.lift.tprod, LinearMap.id_apply]
      change PiTensorProduct.lift (setSubspaceFirstInvMultilinear k V r l hl)
          (PiTensorProduct.tprod k fun i : Fin r ↦
            if h : i.1 < l then ofVec k V (u ⟨i.1, h⟩) else eta k V) =
        PiTensorProduct.tprod k u
      rw [PiTensorProduct.lift.tprod]; dsimp [setSubspaceFirstInvMultilinear]
      have hprod :
          (∏ i ∈ Finset.univ.filter (fun i : Fin r ↦ ¬ i.1 < l),
            (if h : i.1 < l then ofVec k V (u ⟨i.1, h⟩) else eta k V).etaCoeff) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
      rw [hprod, one_smul]; congr 1; ext j; simp [j.isLt])

/-- Evaluation of `setSubspaceFirstEquiv` on a pure tensor. -/
@[simp] theorem coe_setSubspaceFirstEquiv_tprod (r l : ℕ) (hl : l ≤ r) (u : Fin l → V) :
    (setSubspaceFirstEquiv k V r l hl (PiTensorProduct.tprod k u) :
        ⨂[k] _ : Fin r, EnhancedSpace k V) =
      PiTensorProduct.tprod k (fun i : Fin r ↦
        if h : i.1 < l then ofVec k V (u ⟨i.1, h⟩) else eta k V) := by
  change (PiTensorProduct.lift (setSubspaceFirstMultilinear k V r l hl)
      (PiTensorProduct.tprod k u) : ⨂[k] _ : Fin r, EnhancedSpace k V) = _
  rw [PiTensorProduct.lift.tprod]; rfl

/-- `setSubspaceFirstEquiv` intertwines `glTensorPowerRep` with `phiRep (glEmbed g)`. -/
theorem coe_setSubspaceFirstEquiv_glTensorPowerRep (r l : ℕ) (hl : l ≤ r)
    (g : LinearMap.GeneralLinearGroup k V) (t : ⨂[k] _ : Fin l, V) :
    (setSubspaceFirstEquiv k V r l hl (glTensorPowerRep k V l g t) :
        ⨂[k] _ : Fin r, EnhancedSpace k V) =
      phiRep k V r (glEmbed k V g)
        (setSubspaceFirstEquiv k V r l hl t : ⨂[k] _ : Fin r, EnhancedSpace k V) := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod c u =>
    simp only [map_smul, Submodule.coe_smul, glTensorPowerRep_apply,
      PiTensorProduct.map_tprod, coe_setSubspaceFirstEquiv_tprod]
    congr 1; congr 1; ext i <;> by_cases hi : i.1 < l <;> simp [hi]
  | add t₁ t₂ ht₁ ht₂ => simp only [map_add, Submodule.coe_add] at ht₁ ht₂ ⊢; rw [ht₁, ht₂]

/-- `setSubspaceFirstEquiv` intertwines `permTensorRep` with `psiRep` of the extended
permutation. -/
theorem coe_setSubspaceFirstEquiv_permTensorRep (r l : ℕ) (hl : l ≤ r)
    (σ : Equiv.Perm (Fin l)) (t : ⨂[k] _ : Fin l, V) :
    (setSubspaceFirstEquiv k V r l hl (permTensorRep k V l σ t) :
        ⨂[k] _ : Fin r, EnhancedSpace k V) =
      psiRep k V r (σ.viaEmbedding (Fin.castLEEmb hl))
        (setSubspaceFirstEquiv k V r l hl t : ⨂[k] _ : Fin r, EnhancedSpace k V) := by
  classical
  have hinv : (σ.viaEmbedding (Fin.castLEEmb hl)).symm =
      σ⁻¹.viaEmbedding (Fin.castLEEmb hl) := by
    change (Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb hl) σ)⁻¹ =
      Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb hl) σ⁻¹
    exact (map_inv (Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb hl)) σ).symm
  induction t using PiTensorProduct.induction_on with
  | smul_tprod c u =>
    simp only [map_smul, Submodule.coe_smul, permTensorRep_apply, LinearEquiv.coe_toLinearMap,
      PiTensorProduct.reindex_tprod, coe_setSubspaceFirstEquiv_tprod, psiRep]
    congr 1; congr 1; funext i; rw [hinv]
    by_cases hi : i.1 < l
    · have hval : (σ⁻¹.viaEmbedding (Fin.castLEEmb hl) i).1 = (σ.symm ⟨i.1, hi⟩).1 := by
        have hi' : i = Fin.castLEEmb hl ⟨i.1, hi⟩ := Fin.ext rfl
        have happ := Equiv.Perm.viaEmbedding_apply σ⁻¹ (Fin.castLEEmb hl) ⟨i.1, hi⟩
        rw [← hi'] at happ; exact congrArg Fin.val happ
      have his : (σ⁻¹.viaEmbedding (Fin.castLEEmb hl) i).1 < l :=
        hval ▸ (σ.symm ⟨i.1, hi⟩).isLt
      rw [dite_eq_left hi, dite_eq_left his]
      have hidx : (⟨(σ⁻¹.viaEmbedding (Fin.castLEEmb hl) i).1, his⟩ : Fin l) =
          σ.symm ⟨i.1, hi⟩ := Fin.ext hval
      rw [hidx]
    · have hinot : i ∉ Set.range (Fin.castLEEmb hl) := by rintro ⟨a, rfl⟩; exact hi a.isLt
      rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ i hinot]; simp [hi]
  | add t₁ t₂ ht₁ ht₂ => simp only [map_add, Submodule.coe_add] at ht₁ ht₂ ⊢; rw [ht₁, ht₂]
end FirstFinsetEquiv
end SlotAndLevelDecomposition
end Papers.arxiv_2111_08281

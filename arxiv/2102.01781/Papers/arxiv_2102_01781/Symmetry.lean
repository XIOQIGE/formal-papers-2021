module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. J. P. T. de Keijzer, V. E. Colussi, B.
   Škorić, S. J. J. M. F. Kokkelmans, "Optimization of the Variational Quantum Eigensolver for
   Quantum Chemistry Applications", arXiv:2102.01781, https://arxiv.org/abs/2102.01781, DOI:
   https://doi.org/10.1116/5.0076435. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01781.Pauli
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Group

/-!
# Symmetry Groups, Lemmas 1–3, Stabilizer Bound, Parity-Check Matrix, and Maximal Abelian Algorithm

This module formalizes the first half of Section 4 (`main.tex`,
lines 280–369) of de Keijzer, Colussi, Škorić, and Kokkelmans (`arXiv:2102.01781`).

## Main definitions

* `Papers.«arxiv-2102.01781».IsSymmetrySubgroup`, `IsSymmetryGroup`: Definition 4
  (`main.tex:280-283`).
* `Papers.«arxiv-2102.01781».groupCenter`, `groupCentralizer`: Definition 5 (`main.tex:285-295`),
  directly referencing `Subgroup.center` and `Subgroup.centralizer`.
* `Papers.«arxiv-2102.01781».symplecticSubspace`, `symplecticOrth`: binary symplectic subspace of a
  symmetry group and its symplectic orthogonal complement.
* `Papers.«arxiv-2102.01781».generatorMatrixG`, `parityCheckMatrixE`, `parityCheckKer`: binary
  encoding matrix `G`, parity-check matrix `E`, and `ker(E)` (`main.tex:341-359`).
* `Papers.«arxiv-2102.01781».maximalAbelianSubgroup`, `maximalIsotropicSubspace`: constructive
  maximal abelian subgroup algorithm (`main.tex:363-369`).

## Main results

* `Papers.«arxiv-2102.01781».lemma_one_symmetry_commutes_hamiltonian`: Lemma 1 (`main.tex:297-304`).
* `Papers.«arxiv-2102.01781».vqe_expectation_pauli_sum`: Eq. (11) (`main.tex:264-270`).
* `Papers.«arxiv-2102.01781».lemma_two_redefine_generators`: Lemma 2 (`main.tex:306-312`).
* `Papers.«arxiv-2102.01781».lemma_three_commutation_of_product`: Lemma 3 (`main.tex:314-320`).
* `Papers.«arxiv-2102.01781».finrank_symplecticSubspace_le`, `card_symmetryGroup_le`,
  `stabilizer_generator_bound`: every symmetry group `S ≤ P_m` has at most `m` independent
  generators and `|S| ≤ 2^m` (`main.tex:323, 369`).
* `Papers.«arxiv-2102.01781».mem_ker_parityCheckMatrixE_iff` and
  `parityCheckMatrixE_mul_transpose_G_ne_zero_counterexample`: kernel characterization and
  counterexample for the aside `E Gᵀ = 0` (`main.tex:350-359`).
* `Papers.«arxiv-2102.01781».maximalAbelianSubgroup_isMaximal` and
  `exists_maximal_symmetryGroup_of_hamiltonian`: correctness and termination of the maximal abelian
  subgroup algorithm (`main.tex:363-369`), plus `phased_center_contains_negOne`.
-/

public section

namespace Papers.arxiv_2102_01781

open Matrix Finset

/-! ### Definition 4: Symmetry Group (`main.tex:280-283`) -/

/-- Definition 4 (`main.tex:280-283`): a symmetry group `S` of a group `G` with distinguished
element `negOne` (representing `-I`) is an abelian subgroup of `G` such that `negOne ∉ S`. -/
def IsSymmetrySubgroup {G : Type*} [Group G] (negOne : G) (S : Subgroup G) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, a * b = b * a) ∧ negOne ∉ S

/-- Definition 4 specialized to `P_m = pauliGroupSubgroup m`: an abelian subgroup `S ≤ P_m`
satisfying `-I ∉ S`. -/
def IsSymmetryGroup {m : ℕ} (S : Subgroup (pauliGroupSubgroup m)) : Prop :=
  IsSymmetrySubgroup (negOnePauli m) S

/-- Any two elements of a symmetry group commute. -/
theorem IsSymmetryGroup.commute {m : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (hS : IsSymmetryGroup S) {a b : pauliGroupSubgroup m} (ha : a ∈ S) (hb : b ∈ S) :
    Commute a b :=
  hS.1 a ha b hb

/-- `-I` is not in a symmetry group `S ≤ P_m`. -/
theorem IsSymmetryGroup.negOne_not_mem {m : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (hS : IsSymmetryGroup S) : negOnePauli m ∉ S :=
  hS.2

/-- Every element of a symmetry group `S ≤ P_m` has real phase `±1` (`pauliPhase g ∈ {0, 2}`). -/
theorem IsSymmetryGroup.phase_zero_or_two {m : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (hS : IsSymmetryGroup S) {g : pauliGroupSubgroup m} (hg : g ∈ S) :
    pauliPhase g = 0 ∨ pauliPhase g = 2 := by
  have hsq : g * g ∈ S := S.mul_mem hg hg
  rw [pauliElem_sq] at hsq
  rcases zmod4_cases (pauliPhase g) with hp | hp | hp | hp
  · exact Or.inl hp
  · exfalso
    rw [hp] at hsq
    have hneg : mkPauliElem (1 + 1 : ZMod 4) (fun _ : Fin m ↦ PauliLabel.I) = negOnePauli m := by
      apply pauliMat_injective
      have h11 : (1 + 1 : ZMod 4) = 2 := by decide
      rw [mkPauliElem_coe, h11, phaseScalar_two, pauliWord_const_I, negOnePauli_coe, neg_one_smul]
    rw [hneg] at hsq
    exact hS.negOne_not_mem hsq
  · exact Or.inr hp
  · exfalso
    rw [hp] at hsq
    have hneg : mkPauliElem (3 + 3 : ZMod 4) (fun _ : Fin m ↦ PauliLabel.I) = negOnePauli m := by
      apply pauliMat_injective
      have h33 : (3 + 3 : ZMod 4) = 2 := by decide
      rw [mkPauliElem_coe, h33, phaseScalar_two, pauliWord_const_I, negOnePauli_coe, neg_one_smul]
    rw [hneg] at hsq
    exact hS.negOne_not_mem hsq

/-- Every element of a symmetry group `S ≤ P_m` is an involution (`g * g = 1`). -/
theorem IsSymmetryGroup.mul_self {m : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (hS : IsSymmetryGroup S) {g : pauliGroupSubgroup m} (hg : g ∈ S) :
    g * g = 1 := by
  rw [pauliElem_sq]
  rcases hS.phase_zero_or_two hg with h0 | h2
  · rw [h0]
    apply pauliMat_injective
    simp [mkPauliElem_coe, pauliWord_const_I]
  · rw [h2]
    apply pauliMat_injective
    have h22 : (2 + 2 : ZMod 4) = 0 := by decide
    simp [mkPauliElem_coe, h22, pauliWord_const_I]

/-- Every element of a symmetry group `S ≤ P_m` is its own inverse (`g⁻¹ = g`). -/
theorem IsSymmetryGroup.inv_eq_self {m : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (hS : IsSymmetryGroup S) {g : pauliGroupSubgroup m} (hg : g ∈ S) :
    g⁻¹ = g :=
  inv_eq_of_mul_eq_one_left (hS.mul_self hg)

/-- Every element of a symmetry group `S ≤ P_m` has a Hermitian matrix representation. -/
theorem IsSymmetryGroup.isHermitian {m : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (hS : IsSymmetryGroup S) {g : pauliGroupSubgroup m} (hg : g ∈ S) :
    (pauliMat g).IsHermitian := by
  rw [pauliElem_coe_eq g, Matrix.IsHermitian, Matrix.conjTranspose_smul,
    (pauliWord_isHermitian (pauliWordOf g)).eq, star_phaseScalar]
  rcases hS.phase_zero_or_two hg with h0 | h2
  · rw [h0]; simp
  · rw [h2]
    have hneg2 : -(2 : ZMod 4) = 2 := by decide
    rw [hneg2]

/-- Matrix square of every element of a symmetry group `S ≤ P_m` is `1`. -/
theorem IsSymmetryGroup.coe_mul_self {m : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (hS : IsSymmetryGroup S) {g : pauliGroupSubgroup m} (hg : g ∈ S) :
    pauliMat g * pauliMat g = 1 :=
  congrArg pauliMat (hS.mul_self hg)

/-- On any symmetry group `S ≤ P_m`, the binary symplectic encoding `pauliToVec` is injective. -/
theorem IsSymmetryGroup.pauliToVec_injective {m : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (hS : IsSymmetryGroup S) {a b : pauliGroupSubgroup m} (ha : a ∈ S) (hb : b ∈ S)
    (hvec : pauliToVec a = pauliToVec b) : a = b := by
  have hab : a * b⁻¹ ∈ S := S.mul_mem ha (S.inv_mem hb)
  have hvec0 : pauliToVec (a * b⁻¹) = 0 := by
    rw [pauliToVec_mul, pauliToVec_inv, hvec]
    ext k <;> simp [CharTwo.add_self_eq_zero]
  have hword : pauliWordOf (a * b⁻¹) = fun _ ↦ PauliLabel.I := by
    funext k
    have hx : (pauliWordOf (a * b⁻¹) k).equivBits.1 = 0 := by
      rw [← pauliToVec_fst]
      exact congrFun (congrArg Prod.fst hvec0) k
    have hz : (pauliWordOf (a * b⁻¹) k).equivBits.2 = 0 := by
      rw [← pauliToVec_snd]
      exact congrFun (congrArg Prod.snd hvec0) k
    have h1 : (pauliWordOf (a * b⁻¹) k).equivBits = PauliLabel.I.equivBits := by
      rw [PauliLabel.equivBits_I]
      exact Prod.ext hx hz
    exact PauliLabel.equivBits.injective h1
  have hph : pauliPhase (a * b⁻¹) = 0 := by
    rcases hS.phase_zero_or_two hab with h0 | h2
    · exact h0
    · exfalso
      have heq : a * b⁻¹ = negOnePauli m := by
        rw [← mkPauliElem_pauliPhase_pauliWordOf (a * b⁻¹), h2, hword, negOnePauli_eq]
      rw [heq] at hab
      exact hS.negOne_not_mem hab
  have h1 : a * b⁻¹ = 1 := by
    rw [← mkPauliElem_pauliPhase_pauliWordOf (a * b⁻¹), hph, hword]
    apply pauliMat_injective
    simp [mkPauliElem_coe, pauliWord_const_I]
  exact eq_of_mul_inv_eq_one h1

/-- An element `g ∈ S` of a symmetry group equals `1` iff its binary vector is `0`. -/
theorem IsSymmetryGroup.eq_one_iff_pauliToVec_eq_zero {m : ℕ}
    {S : Subgroup (pauliGroupSubgroup m)} (hS : IsSymmetryGroup S)
    {g : pauliGroupSubgroup m} (hg : g ∈ S) :
    g = 1 ↔ pauliToVec g = 0 := by
  constructor
  · rintro rfl; exact pauliToVec_one
  · intro hv; exact hS.pauliToVec_injective hg S.one_mem (hv.trans pauliToVec_one.symm)

/-! ### Definition 5: Center and Centralizer (`main.tex:285-295`) -/

/-- Definition 5 (`main.tex:287-290`): the center `Z(G)` of a group `G`, directly referencing
Mathlib's `Subgroup.center`. -/
public abbrev groupCenter (G : Type*) [Group G] : Subgroup G :=
  Subgroup.center G

/-- Definition 5 (`main.tex:291-294`): the centralizer `C_G(A)` of a subset `A ⊆ G`, directly
referencing Mathlib's `Subgroup.centralizer`. -/
public abbrev groupCentralizer {G : Type*} [Group G] (A : Set G) : Subgroup G :=
  Subgroup.centralizer A

/-- Set characterization of `groupCenter G` matching Eq. (9) (`main.tex:289`):
`z ∈ Z(G) ↔ ∀ g ∈ G, z * g = g * z`. -/
theorem mem_groupCenter_iff {G : Type*} [Group G] (z : G) :
    z ∈ groupCenter G ↔ ∀ g : G, z * g = g * z := by
  rw [Subgroup.mem_center_iff]
  constructor <;> intro h g <;> exact (h g).symm

/-- Set characterization of `groupCentralizer A` matching Eq. (10) (`main.tex:293`):
`g ∈ C_G(A) ↔ ∀ a ∈ A, a * g = g * a`. -/
theorem mem_groupCentralizer_iff {G : Type*} [Group G] (A : Set G) (g : G) :
    g ∈ groupCentralizer A ↔ ∀ a ∈ A, a * g = g * a :=
  Subgroup.mem_centralizer_iff

/-! ### Lemma 1: Symmetry group commuting with a Hamiltonian (`main.tex:297-304`) -/

/-- Lemma 1 (`main.tex:297-304`): if every element of a subgroup `S ≤ P_m` (in particular, any
symmetry group) commutes with every Pauli operator `σ k` appearing in the decomposition
`H = ∑ k, h k • σ k`, then `S` commutes with `H`. -/
theorem lemma_one_symmetry_commutes_hamiltonian {m : ℕ} {ι : Type*}
    {S : Subgroup (pauliGroupSubgroup m)}
    (idx : Finset ι) (h : ι → ℂ) (σ : ι → Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
    (hcomm : ∀ s ∈ S, ∀ k ∈ idx, pauliMat s * σ k = σ k * pauliMat s) :
    ∀ s ∈ S,
      pauliMat s * (∑ k ∈ idx, h k • σ k) = (∑ k ∈ idx, h k • σ k) * pauliMat s := by
  intro s hs
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, hcomm s hs k hk]

/-- Linearity of VQE Hamiltonian expectation value (`main.tex:267`, Eq. `hamiltonianeval`):
`⟨ψ | (∑ k, h k • P_{w k}) | ψ⟩ = ∑ k, h k * ⟨ψ | P_{w k} | ψ⟩`. -/
theorem vqe_expectation_pauli_sum {m : ℕ} {ι : Type*} (idx : Finset ι) (h : ι → ℂ)
    (w : ι → Fin m → PauliLabel) (ψ : (Fin m → Bool) → ℂ) :
    star ψ ⬝ᵥ ((∑ k ∈ idx, h k • pauliWord (w k)) *ᵥ ψ) =
      ∑ k ∈ idx, h k * (star ψ ⬝ᵥ (pauliWord (w k) *ᵥ ψ)) := by
  simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-! ### Lemma 2: Redefining of generators (`main.tex:306-312`) -/

/-- Lemma 2 (`main.tex:306-312`): replacing generator `τ j` by `τ i * τ j` (for `i ≠ j`) generates
the exact same subgroup. Holds in any group `G` (in particular for abelian subgroups of `P_m`). -/
theorem lemma_two_redefine_generators {G : Type*} [Group G] {r : ℕ} (τ : Fin r → G)
    {i j : Fin r} (hij : i ≠ j) :
    Subgroup.closure (Set.range τ) =
      Subgroup.closure (Set.range (Function.update τ j (τ i * τ j))) := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨k, rfl⟩
    by_cases hkj : k = j
    · subst hkj
      have hi : τ i ∈ Subgroup.closure (Set.range (Function.update τ k (τ i * τ k))) := by
        apply Subgroup.subset_closure
        exact ⟨i, Function.update_of_ne hij _ _⟩
      have hij_mem :
          τ i * τ k ∈ Subgroup.closure (Set.range (Function.update τ k (τ i * τ k))) := by
        apply Subgroup.subset_closure
        exact ⟨k, Function.update_self k (τ i * τ k) τ⟩
      have hmul := Subgroup.mul_mem _ (Subgroup.inv_mem _ hi) hij_mem
      simpa using hmul
    · apply Subgroup.subset_closure
      exact ⟨k, Function.update_of_ne hkj _ _⟩
  · rw [Subgroup.closure_le]
    rintro _ ⟨k, rfl⟩
    by_cases hkj : k = j
    · subst hkj
      rw [Function.update_self]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨i, rfl⟩)
        (Subgroup.subset_closure ⟨k, rfl⟩)
    · rw [Function.update_of_ne hkj]
      exact Subgroup.subset_closure ⟨k, rfl⟩

/-! ### Lemma 3: Commutation of product (`main.tex:314-320`) -/

/-- Lemma 3 (`main.tex:314-320`): if `A` commutes with `B₁` and anticommutes with `B₂` and `B₃`,
then `B₁ B₂` and `B₂ B₁` anticommute with `A`, while `B₂ B₃` and `B₃ B₂` commute with `A`. -/
theorem lemma_three_commutation_of_product {R : Type*} [Ring R] {A B₁ B₂ B₃ : R}
    (h1 : A * B₁ = B₁ * A) (h2 : A * B₂ = -(B₂ * A)) (h3 : A * B₃ = -(B₃ * A)) :
    (A * (B₁ * B₂) = -((B₁ * B₂) * A)) ∧
    (A * (B₂ * B₁) = -((B₂ * B₁) * A)) ∧
    (A * (B₂ * B₃) = (B₂ * B₃) * A) ∧
    (A * (B₃ * B₂) = (B₃ * B₂) * A) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc A * (B₁ * B₂) = (A * B₁) * B₂ := (mul_assoc _ _ _).symm
      _ = B₁ * (A * B₂) := by rw [h1, mul_assoc]
      _ = B₁ * -(B₂ * A) := by rw [h2]
      _ = -((B₁ * B₂) * A) := by rw [mul_neg, mul_assoc]
  · calc A * (B₂ * B₁) = (A * B₂) * B₁ := (mul_assoc _ _ _).symm
      _ = -(B₂ * (A * B₁)) := by rw [h2, neg_mul, mul_assoc]
      _ = -((B₂ * B₁) * A) := by rw [h1, mul_assoc]
  · calc A * (B₂ * B₃) = (A * B₂) * B₃ := (mul_assoc _ _ _).symm
      _ = -(B₂ * (A * B₃)) := by rw [h2, neg_mul, mul_assoc]
      _ = -(B₂ * -(B₃ * A)) := by rw [h3]
      _ = (B₂ * B₃) * A := by rw [mul_neg, neg_neg, mul_assoc]
  · calc A * (B₃ * B₂) = (A * B₃) * B₂ := (mul_assoc _ _ _).symm
      _ = -(B₃ * (A * B₂)) := by rw [h3, neg_mul, mul_assoc]
      _ = -(B₃ * -(B₂ * A)) := by rw [h2]
      _ = (B₃ * B₂) * A := by rw [mul_neg, neg_neg, mul_assoc]

/-! ### Symplectic subspace, orthogonality, and stabilizer generator bound (`main.tex:323, 369`) -/

/-- The `𝔽₂`-subspace `pauliToVec(S) ≤ SymplecticVec m` associated to a subgroup `S ≤ P_m`. -/
noncomputable def symplecticSubspace {m : ℕ} (S : Subgroup (pauliGroupSubgroup m)) :
    Submodule (ZMod 2) (SymplecticVec m) where
  carrier := pauliToVec '' (S : Set (pauliGroupSubgroup m))
  add_mem' := by
    rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨g * h, S.mul_mem hg hh, pauliToVec_mul g h⟩
  zero_mem' := ⟨1, S.one_mem, pauliToVec_one⟩
  smul_mem' := by
    rintro c _ ⟨g, hg, rfl⟩
    rcases zmod2_cases c with rfl | rfl
    · simpa using (⟨1, S.one_mem, pauliToVec_one⟩ :
        (0 : SymplecticVec m) ∈ pauliToVec '' (S : Set (pauliGroupSubgroup m)))
    · simpa using (⟨g, hg, rfl⟩ :
        pauliToVec g ∈ pauliToVec '' (S : Set (pauliGroupSubgroup m)))

/-- The symplectic orthogonal complement `Vᗮ = {u | ∀ v ∈ V, u × v = 0}` in `SymplecticVec m`. -/
def symplecticOrth {m : ℕ} (V : Submodule (ZMod 2) (SymplecticVec m)) :
    Submodule (ZMod 2) (SymplecticVec m) where
  carrier := { u | ∀ v ∈ V, symplecticProd u v = 0 }
  add_mem' := by
    intro u₁ u₂ hu₁ hu₂ v hv
    rw [symplecticProd_add_left, hu₁ v hv, hu₂ v hv, add_zero]
  zero_mem' := fun _ _ ↦ symplecticProd_zero_left _
  smul_mem' := by
    intro c u hu v hv
    rw [symplecticProd_smul_left, hu v hv, mul_zero]

/-- Membership characterization for `symplecticOrth V`. -/
theorem mem_symplecticOrth_iff {m : ℕ} {V : Submodule (ZMod 2) (SymplecticVec m)}
    {u : SymplecticVec m} :
    u ∈ symplecticOrth V ↔ ∀ v ∈ V, symplecticProd u v = 0 := Iff.rfl

/-- For any symmetry group `S ≤ P_m`, `symplecticSubspace S` is totally isotropic
(`V ≤ symplecticOrth V`). -/
theorem symplecticSubspace_le_orth {m : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (hS : IsSymmetryGroup S) :
    symplecticSubspace S ≤ symplecticOrth (symplecticSubspace S) := by
  rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
  exact (commute_pauliElem_iff g h).mp (hS.commute hg hh)

/-- The non-degenerate symplectic duality linear map
`SymplecticVec m →ₗ[ZMod 2] Module.Dual (ZMod 2) (SymplecticVec m)`. -/
def symplecticDualMap (m : ℕ) :
    SymplecticVec m →ₗ[ZMod 2] Module.Dual (ZMod 2) (SymplecticVec m) where
  toFun u :=
    { toFun := fun v ↦ symplecticProd u v
      map_add' := fun v₁ v₂ ↦ symplecticProd_add_right u v₁ v₂
      map_smul' := fun c v ↦ by simp [symplecticProd_smul_right] }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ symplecticProd_add_left u₁ u₂ v
  map_smul' c u := LinearMap.ext fun v ↦ by simp [symplecticProd_smul_left]

/-- `symplecticDualMap m` is injective (non-degeneracy of the binary symplectic form). -/
theorem symplecticDualMap_injective (m : ℕ) : Function.Injective (symplecticDualMap m) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  ext k
  · have h1 := LinearMap.congr_fun hu (0, Pi.single k 1)
    change symplecticProd u (0, Pi.single k 1) = 0 at h1
    rw [symplecticProd_apply, dotProduct_zero, add_zero, dotProduct, Finset.sum_eq_single k] at h1
    · simpa [Pi.single_eq_same] using h1
    · intro j _ hjk
      dsimp only
      rw [Pi.single_eq_of_ne hjk, mul_zero]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  · have h2 := LinearMap.congr_fun hu (Pi.single k 1, 0)
    change symplecticProd u (Pi.single k 1, 0) = 0 at h2
    rw [symplecticProd_apply, dotProduct_zero, zero_add, dotProduct, Finset.sum_eq_single k] at h2
    · simpa [Pi.single_eq_same] using h2
    · intro j _ hjk
      dsimp only
      rw [Pi.single_eq_of_ne hjk, mul_zero]
    · intro hk
      exact absurd (Finset.mem_univ k) hk

/-- `finrank (ZMod 2) (SymplecticVec m) = 2 * m`. -/
theorem finrank_symplecticVec (m : ℕ) :
    Module.finrank (ZMod 2) (SymplecticVec m) = 2 * m := by
  rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]
  omega

/-- `symplecticDualMap m` is surjective (hence a linear isomorphism). -/
theorem symplecticDualMap_surjective (m : ℕ) : Function.Surjective (symplecticDualMap m) := by
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  have hinj := LinearMap.finrank_range_of_inj (symplecticDualMap_injective m)
  rw [hinj, Subspace.dual_finrank_eq]

/-- Dimension identity `dim(V) + dim(Vᗮ) = 2 * m` for every subspace `V ≤ SymplecticVec m`. -/
theorem finrank_add_finrank_symplecticOrth {m : ℕ}
    (V : Submodule (ZMod 2) (SymplecticVec m)) :
    Module.finrank (ZMod 2) V + Module.finrank (ZMod 2) (symplecticOrth V) = 2 * m := by
  let rest : Module.Dual (ZMod 2) (SymplecticVec m) →ₗ[ZMod 2] Module.Dual (ZMod 2) V :=
    V.subtype.dualMap
  let φ : SymplecticVec m →ₗ[ZMod 2] Module.Dual (ZMod 2) V := rest.comp (symplecticDualMap m)
  have hker : LinearMap.ker φ = symplecticOrth V := by
    ext u
    simp only [LinearMap.mem_ker, φ, rest, LinearMap.comp_apply, mem_symplecticOrth_iff]
    constructor
    · intro hu v hv
      exact LinearMap.congr_fun hu ⟨v, hv⟩
    · intro hu
      ext ⟨v, hv⟩
      exact hu v hv
  have hsurj : Function.Surjective φ := by
    have hrest : Function.Surjective rest := by
      intro f
      rcases LinearMap.exists_extend f with ⟨g, hg⟩
      exact ⟨g, hg⟩
    exact hrest.comp (symplecticDualMap_surjective m)
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker,
    finrank_symplecticVec] at hrn
  exact hrn

/-- Every totally isotropic subspace `V ≤ Vᗮ` of `SymplecticVec m` has dimension at most `m`. -/
theorem finrank_le_of_isotropic {m : ℕ} {V : Submodule (ZMod 2) (SymplecticVec m)}
    (hV : V ≤ symplecticOrth V) :
    Module.finrank (ZMod 2) V ≤ m := by
  have hle : Module.finrank (ZMod 2) V ≤ Module.finrank (ZMod 2) (symplecticOrth V) :=
    Submodule.finrank_mono hV
  have hsum := finrank_add_finrank_symplecticOrth V
  omega

/-- Stabilizer dimension bound (`main.tex:323, 369`): the symplectic subspace of any symmetry
group `S ≤ P_m` has dimension at most `m`. -/
theorem finrank_symplecticSubspace_le {m : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (hS : IsSymmetryGroup S) :
    Module.finrank (ZMod 2) (symplecticSubspace S) ≤ m :=
  finrank_le_of_isotropic (symplecticSubspace_le_orth hS)

/-- Cardinality bound (`main.tex:323`): any symmetry group `S ≤ P_m` satisfies `|S| ≤ 2^m`. -/
theorem card_symmetryGroup_le {m : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (hS : IsSymmetryGroup S) :
    Nat.card S ≤ 2 ^ m := by
  have heq : Nat.card S = Nat.card (symplecticSubspace S) := by
    refine Nat.card_congr (Equiv.ofBijective
      (fun x : S ↦ (⟨pauliToVec x.1, ⟨x.1, x.2, rfl⟩⟩ : symplecticSubspace S))
      ⟨fun x y hxy ↦ Subtype.ext (hS.pauliToVec_injective x.2 y.2 (congrArg Subtype.val hxy)),
       by rintro ⟨_, g, hg, rfl⟩; exact ⟨⟨g, hg⟩, rfl⟩⟩)
  rw [heq]
  have hcard : Nat.card (symplecticSubspace S) =
      2 ^ Module.finrank (ZMod 2) (symplecticSubspace S) := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := symplecticSubspace S)
    simpa [Nat.card_zmod] using h
  rw [hcard]
  exact Nat.pow_le_pow_right (by norm_num) (finrank_symplecticSubspace_le hS)

/-- Stabilizer generator bound (`main.tex:323, 369`): any independent generating set
`τ : Fin r → P_m` of a symmetry group `S ≤ P_m` has `r ≤ m`. -/
theorem stabilizer_generator_bound {m r : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (hS : IsSymmetryGroup S) (τ : Fin r → pauliGroupSubgroup m)
    (hmem : ∀ i, τ i ∈ S)
    (hind : LinearIndependent (ZMod 2) (fun i ↦ pauliToVec (τ i))) :
    r ≤ m := by
  have hle : Submodule.span (ZMod 2) (Set.range fun i ↦ pauliToVec (τ i)) ≤
      symplecticSubspace S := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨τ i, hmem i, rfl⟩
  have hfin : Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range fun i ↦ pauliToVec (τ i))) = r := by
    rw [finrank_span_eq_card hind, Fintype.card_fin]
  have hmono := Submodule.finrank_mono hle
  rw [hfin] at hmono
  exact le_trans hmono (finrank_symplecticSubspace_le hS)

private noncomputable def commProd {G : Type*} [Group G] {r : ℕ} (τ : Fin r → G)
    (hcomm : ∀ i j, Commute (τ i) (τ j)) (s : Finset (Fin r)) : G :=
  s.noncommProd τ (fun i _ j _ _ ↦ hcomm i j)

private theorem commProd_empty {G : Type*} [Group G] {r : ℕ} (τ : Fin r → G)
    (hcomm : ∀ i j, Commute (τ i) (τ j)) : commProd τ hcomm ∅ = 1 :=
  Finset.noncommProd_empty τ _

private theorem commProd_singleton {G : Type*} [Group G] {r : ℕ} (τ : Fin r → G)
    (hcomm : ∀ i j, Commute (τ i) (τ j)) (i : Fin r) : commProd τ hcomm {i} = τ i :=
  Finset.noncommProd_singleton i τ

private theorem commProd_insert {G : Type*} [Group G] {r : ℕ} (τ : Fin r → G)
    (hcomm : ∀ i j, Commute (τ i) (τ j)) {i : Fin r} {s : Finset (Fin r)} (hi : i ∉ s) :
    commProd τ hcomm (insert i s) = τ i * commProd τ hcomm s :=
  Finset.noncommProd_insert_of_notMem s i τ _ hi

private theorem commProd_commute {G : Type*} [Group G] {r : ℕ} (τ : Fin r → G)
    (hcomm : ∀ i j, Commute (τ i) (τ j)) (s : Finset (Fin r)) (i : Fin r) :
    Commute (commProd τ hcomm s) (τ i) :=
  (Finset.noncommProd_commute s τ _ (τ i) fun j _ ↦ hcomm i j).symm

/-- Lifting an `𝔽₂`-linearly independent commuting family of Hermitian Pauli operators
`τ : Fin r → P_m` (all involutory: `τ i * τ i = 1`) produces a genuine symmetry group
`S ≤ P_m` with `-I ∉ S`. -/
theorem isSymmetryGroup_closure_of_linearIndependent {m r : ℕ}
    (τ : Fin r → pauliGroupSubgroup m)
    (hcomm : ∀ i j, Commute (τ i) (τ j))
    (hsq : ∀ i, τ i * τ i = 1)
    (hind : LinearIndependent (ZMod 2) (fun i ↦ pauliToVec (τ i))) :
    IsSymmetryGroup (Subgroup.closure (Set.range τ)) := by
  have habel : ∀ a ∈ Subgroup.closure (Set.range τ),
      ∀ b ∈ Subgroup.closure (Set.range τ), a * b = b * a := by
    intro a ha b hb
    induction ha using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      induction hb using Subgroup.closure_induction with
      | mem y hy =>
        rcases hy with ⟨j, rfl⟩
        exact hcomm i j
      | one => simp
      | mul y₁ y₂ _ _ ih₁ ih₂ =>
        rw [← mul_assoc, ih₁, mul_assoc, ih₂, ← mul_assoc]
      | inv y _ ih =>
        have h1 : y⁻¹ * (τ i * y) * y⁻¹ = y⁻¹ * (y * τ i) * y⁻¹ := by rw [ih]
        simpa [mul_assoc] using h1.symm
    | one => simp
    | mul x₁ x₂ _ _ ih₁ ih₂ =>
      rw [mul_assoc, ih₂, ← mul_assoc, ih₁, mul_assoc]
    | inv x _ ih =>
      have h1 : x⁻¹ * (x * b) * x⁻¹ = x⁻¹ * (b * x) * x⁻¹ := by rw [ih]
      simpa [mul_assoc] using h1.symm
  refine ⟨habel, ?_⟩
  have hprod_form : ∀ g ∈ Subgroup.closure (Set.range τ),
      ∃ s : Finset (Fin r), g = commProd τ hcomm s := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      exact ⟨{i}, (commProd_singleton τ hcomm i).symm⟩
    | one => exact ⟨∅, (commProd_empty τ hcomm).symm⟩
    | mul x y hx hy ihx ihy =>
      clear hx hy
      rcases ihx with ⟨sx, rfl⟩
      rcases ihy with ⟨sy, rfl⟩
      classical
      refine ⟨symmDiff sx sy, ?_⟩
      induction sy using Finset.induction generalizing sx with
      | empty =>
        rw [commProd_empty, mul_one]
        congr 1
        ext a
        simp [Finset.mem_symmDiff]
      | insert i t hi iht =>
        rw [commProd_insert τ hcomm hi, ← mul_assoc]
        by_cases his : i ∈ sx
        · have hmem_eq :
              commProd τ hcomm sx * τ i = commProd τ hcomm (sx.erase i) := by
            have h1 : commProd τ hcomm sx = τ i * commProd τ hcomm (sx.erase i) := by
              conv_lhs => rw [← Finset.insert_erase his]
              exact commProd_insert τ hcomm (Finset.notMem_erase i sx)
            rw [h1, mul_assoc, (commProd_commute τ hcomm (sx.erase i) i).eq, ← mul_assoc,
              hsq i, one_mul]
          rw [hmem_eq, iht (sx.erase i)]
          congr 1
          ext k
          simp only [Finset.mem_symmDiff, Finset.mem_erase, Finset.mem_insert]
          by_cases hki : k = i
          · subst hki; simp [his, hi]
          · simp [hki]
        · have hmem_eq :
              commProd τ hcomm sx * τ i = commProd τ hcomm (insert i sx) := by
            rw [(commProd_commute τ hcomm sx i).eq, commProd_insert τ hcomm his]
          rw [hmem_eq, iht (insert i sx)]
          congr 1
          ext k
          simp only [Finset.mem_symmDiff, Finset.mem_insert]
          by_cases hki : k = i
          · subst hki; simp [his, hi]
          · simp [hki]
    | inv x hx ihx =>
      clear hx
      rcases ihx with ⟨sx, rfl⟩
      refine ⟨sx, ?_⟩
      apply inv_eq_of_mul_eq_one_left
      classical
      induction sx using Finset.induction with
      | empty => rw [commProd_empty, mul_one]
      | insert i t hi iht =>
        rw [commProd_insert τ hcomm hi, mul_assoc, ← mul_assoc _ (τ i),
          (commProd_commute τ hcomm t i).eq, mul_assoc, ← mul_assoc (τ i) (τ i),
          hsq i, one_mul, iht]
  intro hneg
  rcases hprod_form (negOnePauli m) hneg with ⟨s, hs⟩
  have hvec_prod : ∀ t : Finset (Fin r),
      pauliToVec (commProd τ hcomm t) = ∑ i ∈ t, pauliToVec (τ i) := by
    intro t
    classical
    induction t using Finset.induction with
    | empty => rw [commProd_empty, pauliToVec_one, Finset.sum_empty]
    | insert a t ha iht =>
      rw [commProd_insert τ hcomm ha, pauliToVec_mul, iht, Finset.sum_insert ha]
  have hsum0 : ∑ i ∈ s, pauliToVec (τ i) = 0 := by
    rw [← hvec_prod s, ← hs, pauliToVec_negOnePauli]
  have hsum_full : (∑ i : Fin r, (if i ∈ s then (1 : ZMod 2) else 0) • pauliToVec (τ i)) = 0 := by
    rw [← hsum0]
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
  have hc0 := Fintype.linearIndependent_iff.mp hind
    (fun i ↦ if i ∈ s then (1 : ZMod 2) else 0) hsum_full
  have hs_empty : s = ∅ := by
    ext i
    simp only [Finset.notMem_empty, iff_false]
    intro hi
    have h1 := hc0 i
    simp [hi] at h1
  subst hs_empty
  rw [commProd_empty] at hs
  have hmat := congrArg pauliMat hs
  rw [negOnePauli_coe, pauliMat_one] at hmat
  have h00 := congrFun (congrFun hmat (fun _ ↦ false)) (fun _ ↦ false)
  simp only [Matrix.neg_apply, Matrix.one_apply_eq] at h00
  norm_num at h00

/-! ### Generator matrix `G`, parity-check matrix `E`, and `ker(E)` (`main.tex:341-360`) -/

/-- Convert `SymplecticVec m` to a length-`2m` row/column vector `Fin m ⊕ Fin m → ZMod 2`. -/
def toSum {m : ℕ} (v : SymplecticVec m) : Fin m ⊕ Fin m → ZMod 2 :=
  Sum.elim v.1 v.2

/-- Binary generator matrix `G` (`main.tex:343-348`) with rows `(a_x^i | a_z^i)`. -/
def generatorMatrixG {m k : ℕ} (a : Fin k → SymplecticVec m) :
    Matrix (Fin k) (Fin m ⊕ Fin m) (ZMod 2) :=
  fun i ↦ Sum.elim (a i).1 (a i).2

/-- Parity-check matrix `E` (`main.tex:352-357`) with rows `(a_z^i | a_x^i)`. -/
def parityCheckMatrixE {m k : ℕ} (a : Fin k → SymplecticVec m) :
    Matrix (Fin k) (Fin m ⊕ Fin m) (ZMod 2) :=
  fun i ↦ Sum.elim (a i).2 (a i).1

/-- Row `i` of `E *ᵥ (b_x | b_z)` equals the symplectic inner product `a_i × b`. -/
theorem parityCheckMatrixE_mulVec_apply {m k : ℕ} (a : Fin k → SymplecticVec m)
    (b : SymplecticVec m) (i : Fin k) :
    (parityCheckMatrixE a *ᵥ toSum b) i = symplecticProd (a i) b := by
  rw [symplecticProd_apply]
  simp only [Matrix.mulVec, dotProduct, parityCheckMatrixE, toSum, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, add_comm]

/-- Kernel characterization (`main.tex:350, 359`): `b ∈ ker(E)` iff `pauliWordOfVec b` commutes
with every Hamiltonian Pauli term `pauliWordOfVec (a i)`. -/
theorem mem_ker_parityCheckMatrixE_iff {m k : ℕ} (a : Fin k → SymplecticVec m)
    (b : SymplecticVec m) :
    parityCheckMatrixE a *ᵥ toSum b = 0 ↔
      ∀ i : Fin k, Commute (pauliWordOfVec (a i)) (pauliWordOfVec b) := by
  constructor
  · intro h i
    have hi : symplecticProd (a i) b = 0 := by
      rw [← parityCheckMatrixE_mulVec_apply a b i, h, Pi.zero_apply]
    rw [Commute, SemiconjBy, pauliWordOfVec_mul_comm, hi]
    simp
  · intro h
    funext i
    rw [Pi.zero_apply, parityCheckMatrixE_mulVec_apply]
    have hc : Commute (mkPauliElem 0 (vecToWord (a i))) (mkPauliElem 0 (vecToWord b)) := by
      apply pauliMat_injective
      simpa [pauliMat_mul, mkPauliElem_coe, pauliWordOfVec_eq] using (h i).eq
    simpa [commute_pauliElem_iff] using hc

/-- Subspace `ker(E) ≤ SymplecticVec m` of all symplectic vectors commuting with every row `a i`. -/
def parityCheckKer {m k : ℕ} (a : Fin k → SymplecticVec m) :
    Submodule (ZMod 2) (SymplecticVec m) where
  carrier := { b | parityCheckMatrixE a *ᵥ toSum b = 0 }
  add_mem' := by
    intro b₁ b₂ h₁ h₂
    funext i
    rw [Pi.zero_apply, parityCheckMatrixE_mulVec_apply, symplecticProd_add_right,
      ← parityCheckMatrixE_mulVec_apply a b₁ i, ← parityCheckMatrixE_mulVec_apply a b₂ i,
      h₁, h₂, Pi.zero_apply, add_zero]
  zero_mem' := by
    funext i
    rw [Pi.zero_apply, parityCheckMatrixE_mulVec_apply, symplecticProd_zero_right]
  smul_mem' := by
    intro c b hb
    funext i
    rw [Pi.zero_apply, parityCheckMatrixE_mulVec_apply, symplecticProd_smul_right,
      ← parityCheckMatrixE_mulVec_apply a b i, hb, Pi.zero_apply, mul_zero]

/-- Entry `(i, j)` of `E * Gᵀ` is `a_i × a_j`. -/
theorem parityCheckMatrixE_mul_transpose_G_apply {m k : ℕ} (a : Fin k → SymplecticVec m)
    (i j : Fin k) :
    (parityCheckMatrixE a * (generatorMatrixG a)ᵀ) i j = symplecticProd (a i) (a j) := by
  rw [symplecticProd_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, parityCheckMatrixE, generatorMatrixG,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, dotProduct, add_comm]

/-- Counterexample for the aside `E Gᵀ = 0` (`main.tex:359`): for the 1-qubit Hamiltonian
`H = X + Z` (`a₀ = (1|0)`, `a₁ = (0|1)`), `(E Gᵀ)₀₁ = 1 ≠ 0`. -/
theorem parityCheckMatrixE_mul_transpose_G_ne_zero_counterexample :
    let a : Fin 2 → SymplecticVec 1 := ![(fun _ ↦ 1, 0), (0, fun _ ↦ 1)]
    parityCheckMatrixE a * (generatorMatrixG a)ᵀ ≠ 0 := by
  intro a h0
  have h01 := congrFun (congrFun h0 0) 1
  rw [parityCheckMatrixE_mul_transpose_G_apply, Matrix.zero_apply, symplecticProd_apply] at h01
  simp [a, dotProduct] at h01

/-! ### Maximal abelian subgroup algorithm (`main.tex:363-369`) -/

/-- Recursive step of the maximal abelian subgroup algorithm (`main.tex:364-368`) on any finite
group `G`: starting from an abelian subgroup `A ≤ G`, if `C_G(A) ≠ A`, pick `a ∈ C_G(A) \ A`,
adjoin `a` to `A`, and repeat. -/
noncomputable def maximalAbelianLoop {G : Type*} [Group G] [Fintype G]
    (A : Subgroup G) (hA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) :
    { M : Subgroup G // A ≤ M ∧ (∀ x ∈ M, ∀ y ∈ M, x * y = y * x) ∧
      groupCentralizer (M : Set G) = M } := by
  classical
  by_cases hdone : groupCentralizer (A : Set G) = A
  · exact ⟨A, le_rfl, hA, hdone⟩
  · have hle : A ≤ groupCentralizer (A : Set G) := by
      intro x hx
      rw [mem_groupCentralizer_iff]
      intro y hy
      exact hA y hy x hx
    have hlt : A < groupCentralizer (A : Set G) := lt_of_le_of_ne hle (Ne.symm hdone)
    have hex : ∃ a : G, a ∈ groupCentralizer (A : Set G) ∧ a ∉ A := by
      by_contra hall
      push Not at hall
      exact hlt.ne (le_antisymm hle hall)
    let a := Classical.choose hex
    have haC : a ∈ groupCentralizer (A : Set G) := (Classical.choose_spec hex).1
    have haA : a ∉ A := (Classical.choose_spec hex).2
    let A' : Subgroup G := Subgroup.closure (insert a (A : Set G))
    have hAA' : A ≤ A' := fun x hx ↦ Subgroup.subset_closure (Set.mem_insert_of_mem a hx)
    have haA' : a ∈ A' := Subgroup.subset_closure (Set.mem_insert a _)
    have hA'_abel : ∀ x ∈ A', ∀ y ∈ A', x * y = y * x := by
      have hgens : ∀ u ∈ insert a (A : Set G), ∀ v ∈ insert a (A : Set G), u * v = v * u := by
        intro u hu v hv
        rcases hu with rfl | huA
        · rcases hv with rfl | hvA
          · rfl
          · exact ((mem_groupCentralizer_iff (A : Set G) a).mp haC v hvA).symm
        · rcases hv with rfl | hvA
          · exact (mem_groupCentralizer_iff (A : Set G) a).mp haC u huA
          · exact hA u huA v hvA
      intro x hx y hy
      induction hx using Subgroup.closure_induction with
      | mem u hu =>
        induction hy using Subgroup.closure_induction with
        | mem v hv => exact hgens u hu v hv
        | one => simp
        | mul v₁ v₂ _ _ ih₁ ih₂ => rw [← mul_assoc, ih₁, mul_assoc, ih₂, ← mul_assoc]
        | inv v _ ih =>
          have h1 : v⁻¹ * (u * v) * v⁻¹ = v⁻¹ * (v * u) * v⁻¹ := by rw [ih]
          simpa [mul_assoc] using h1.symm
      | one => simp
      | mul u₁ u₂ _ _ ih₁ ih₂ => rw [mul_assoc, ih₂, ← mul_assoc, ih₁, mul_assoc]
      | inv u _ ih =>
        have h1 : u⁻¹ * (u * y) * u⁻¹ = u⁻¹ * (y * u) * u⁻¹ := by rw [ih]
        simpa [mul_assoc] using h1.symm
    have hstrict : Nat.card A < Nat.card A' := by
      have hssub : (A : Set G) ⊂ (A' : Set G) :=
        Set.ssubset_iff_subset_ne.mpr ⟨hAA', fun heq ↦
          haA (show a ∈ (A : Set G) from heq ▸ (haA' : a ∈ (A' : Set G)))⟩
      have hcard_lt : (Set.toFinset (A : Set G)).card < (Set.toFinset (A' : Set G)).card :=
        Finset.card_lt_card (Set.toFinset_ssubset_toFinset.mpr hssub)
      simpa [Nat.card_eq_fintype_card, Set.toFinset_card] using hcard_lt
    have hle_G : Nat.card A' ≤ Fintype.card G := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_subtype_le _
    have hdec : Fintype.card G - Nat.card A' < Fintype.card G - Nat.card A := by omega
    let res := maximalAbelianLoop A' hA'_abel
    exact ⟨res.1, le_trans hAA' res.2.1, res.2.2.1, res.2.2.2⟩
termination_by Fintype.card G - Nat.card A
decreasing_by exact hdec

/-- Full maximal abelian subgroup algorithm (`main.tex:363-369`): initializes `A := Z(G)` and
iterates `maximalAbelianLoop` until `C_G(A) = A`. -/
noncomputable def maximalAbelianSubgroup (G : Type*) [Group G] [Fintype G] : Subgroup G :=
  (maximalAbelianLoop (groupCenter G) (fun a ha b _ ↦ (mem_groupCenter_iff a).mp ha b)).1

/-- The output of `maximalAbelianSubgroup G` is abelian. -/
theorem maximalAbelianSubgroup_isAbelian (G : Type*) [Group G] [Fintype G] :
    ∀ x ∈ maximalAbelianSubgroup G, ∀ y ∈ maximalAbelianSubgroup G, x * y = y * x :=
  (maximalAbelianLoop (groupCenter G) _).2.2.1

/-- The output of `maximalAbelianSubgroup G` satisfies `C_G(A) = A`. -/
theorem maximalAbelianSubgroup_centralizer_eq (G : Type*) [Group G] [Fintype G] :
    groupCentralizer (maximalAbelianSubgroup G : Set G) = maximalAbelianSubgroup G :=
  (maximalAbelianLoop (groupCenter G) _).2.2.2

/-- Maximality (`main.tex:367`): no strictly larger abelian subgroup of `G` contains
`maximalAbelianSubgroup G`. -/
theorem maximalAbelianSubgroup_isMaximal (G : Type*) [Group G] [Fintype G]
    {B : Subgroup G} (hB : ∀ x ∈ B, ∀ y ∈ B, x * y = y * x)
    (hle : maximalAbelianSubgroup G ≤ B) :
    B = maximalAbelianSubgroup G := by
  apply le_antisymm _ hle
  intro b hb
  rw [← maximalAbelianSubgroup_centralizer_eq G, mem_groupCentralizer_iff]
  intro a ha
  exact hB a (hle ha) b hb

/-- Formalization-note witness: if a subgroup `G ≤ P_m` of the phased Pauli group is non-abelian,
then `-I ∈ Z(G)` (and hence `-I` lies in any subgroup containing `Z(G)`), explaining why the
paper's phase-free convention (`main.tex:276`) is needed before lifting `A` to a symmetry group
`S ≤ P_m` with `-I ∉ S`. -/
theorem phased_center_contains_negOne {m : ℕ} (G : Subgroup (pauliGroupSubgroup m))
    (hnonab : ∃ g ∈ G, ∃ h ∈ G, g * h ≠ h * g) :
    (⟨negOnePauli m, by
      rcases hnonab with ⟨g, hg, h, hh, hne⟩
      have hcomm_ne : ¬ Commute g h := hne
      have hsymp : symplecticProd (pauliToVec g) (pauliToVec h) = 1 := by
        have h0 : symplecticProd (pauliToVec g) (pauliToVec h) ≠ 0 :=
          mt (commute_pauliElem_iff g h).mpr hcomm_ne
        rcases zmod2_cases (symplecticProd (pauliToVec g) (pauliToVec h)) with hs | hs
        · exact absurd hs h0
        · exact hs
      have hanti : pauliMat g * pauliMat h = -(pauliMat h * pauliMat g) :=
        (anticommute_pauliElem_iff g h).mpr hsymp
      have hcomm_eq : g * h * g⁻¹ * h⁻¹ = negOnePauli m := by
        apply pauliMat_injective
        have hprod : pauliMat (g * h * g⁻¹ * h⁻¹) =
            (pauliMat g * pauliMat h) * pauliMat (g⁻¹ * h⁻¹) := by
          simp [pauliMat_mul, Matrix.mul_assoc]
        rw [hprod, hanti, Matrix.neg_mul, negOnePauli_coe]
        have hcancel : (h * g) * (g⁻¹ * h⁻¹) = (1 : pauliGroupSubgroup m) := by group
        have hcancel_m := congrArg pauliMat hcancel
        rw [pauliMat_mul, pauliMat_mul, pauliMat_one] at hcancel_m
        exact congrArg Neg.neg hcancel_m
      rw [← hcomm_eq]
      exact G.mul_mem (G.mul_mem (G.mul_mem hg hh) (G.inv_mem hg)) (G.inv_mem hh)⟩ : G) ∈
      groupCenter G := by
  rw [mem_groupCenter_iff]
  intro ⟨x, _⟩
  apply Subtype.ext; apply pauliMat_injective
  change pauliMat (negOnePauli m) * pauliMat x = pauliMat x * pauliMat (negOnePauli m)
  simp [negOnePauli_coe]

/-- Phase-free symplectic version of the maximal abelian subgroup algorithm (`main.tex:363-369`):
given a subspace `V ≤ SymplecticVec m` (such as `ker(E)`), grows an isotropic subspace
`A ≤ V ⊓ symplecticOrth A` until `V ⊓ symplecticOrth A = A`. -/
noncomputable def maximalIsotropicLoop {m : ℕ} (V : Submodule (ZMod 2) (SymplecticVec m))
    (A : Submodule (ZMod 2) (SymplecticVec m))
    (hAV : A ≤ V) (hiso : A ≤ symplecticOrth A) :
    { M : Submodule (ZMod 2) (SymplecticVec m) //
      A ≤ M ∧ M ≤ V ∧ M ≤ symplecticOrth M ∧ V ⊓ symplecticOrth M = M } := by
  classical
  by_cases hdone : V ⊓ symplecticOrth A = A
  · exact ⟨A, le_rfl, hAV, hiso, hdone⟩
  · have hle : A ≤ V ⊓ symplecticOrth A := le_inf hAV hiso
    have hlt : A < V ⊓ symplecticOrth A := lt_of_le_of_ne hle (Ne.symm hdone)
    have hex : ∃ a : SymplecticVec m, a ∈ V ⊓ symplecticOrth A ∧ a ∉ A := by
      by_contra hall
      push Not at hall
      exact hlt.ne (le_antisymm hle hall)
    let a := Classical.choose hex
    have haV : a ∈ V := (Classical.choose_spec hex).1.1
    have haOrth : a ∈ symplecticOrth A := (Classical.choose_spec hex).1.2
    have haA : a ∉ A := (Classical.choose_spec hex).2
    let A' : Submodule (ZMod 2) (SymplecticVec m) := A ⊔ Submodule.span (ZMod 2) {a}
    have hAA' : A ≤ A' := le_sup_left
    have hA'V : A' ≤ V := sup_le hAV (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr haV))
    have hA'iso : A' ≤ symplecticOrth A' := by
      intro x hx y hy
      rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
      rcases Submodule.mem_span_singleton.mp hx₂ with ⟨cx, rfl⟩
      rcases Submodule.mem_span_singleton.mp hy₂ with ⟨cy, rfl⟩
      rw [symplecticProd_add_left, symplecticProd_add_right, symplecticProd_add_right,
        symplecticProd_smul_left, symplecticProd_smul_right, symplecticProd_smul_left,
        symplecticProd_smul_right]
      have h11 : symplecticProd x₁ y₁ = 0 := hiso hx₁ y₁ hy₁
      have h12 : symplecticProd x₁ a = 0 := by
        rw [symplecticProd_comm]; exact haOrth x₁ hx₁
      have h21 : symplecticProd a y₁ = 0 := haOrth y₁ hy₁
      have h22 : symplecticProd a a = 0 := symplecticProd_self a
      simp [h11, h12, h21, h22]
    have hstrict : Module.finrank (ZMod 2) A < Module.finrank (ZMod 2) A' := by
      apply Submodule.finrank_lt_finrank_of_lt
      exact lt_of_le_of_ne hAA' fun heq ↦
        haA (heq ▸ (le_sup_right (a := A) (Submodule.subset_span (Set.mem_singleton a))))
    have hle_top : Module.finrank (ZMod 2) A' ≤ 2 * m := by
      rw [← finrank_symplecticVec m]
      exact Submodule.finrank_le A'
    have hdec : 2 * m - Module.finrank (ZMod 2) A' < 2 * m - Module.finrank (ZMod 2) A := by omega
    let res := maximalIsotropicLoop V A' hA'V hA'iso
    exact ⟨res.1, le_trans hAA' res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2⟩
termination_by 2 * m - Module.finrank (ZMod 2) A
decreasing_by exact hdec

/-- Maximal isotropic subspace of `V ≤ SymplecticVec m`, starting from the radical `V ⊓ Vᗮ`. -/
noncomputable def maximalIsotropicSubspace {m : ℕ}
    (V : Submodule (ZMod 2) (SymplecticVec m)) : Submodule (ZMod 2) (SymplecticVec m) :=
  (maximalIsotropicLoop V (V ⊓ symplecticOrth V) inf_le_left
    (fun _ hx _ hy ↦ hx.2 _ hy.1)).1

/-- End-to-end constructive existence of a maximal symmetry group `S ≤ P_m` commuting with every
Pauli term of `H` (`main.tex:350-369`), with `r ≤ m` independent generators. -/
theorem exists_maximal_symmetryGroup_of_hamiltonian {m k : ℕ}
    (a : Fin k → SymplecticVec m) :
    ∃ (r : ℕ) (τ : Fin r → pauliGroupSubgroup m),
      r ≤ m ∧
      IsSymmetryGroup (Subgroup.closure (Set.range τ)) ∧
      LinearIndependent (ZMod 2) (fun i ↦ pauliToVec (τ i)) ∧
      (∀ i : Fin r, ∀ j : Fin k,
        Commute (pauliMat (τ i)) (pauliWordOfVec (a j))) ∧
      (∀ b ∈ parityCheckKer a,
        (∀ i : Fin r, symplecticProd (pauliToVec (τ i)) b = 0) →
          b ∈ symplecticSubspace (Subgroup.closure (Set.range τ))) := by
  let V := parityCheckKer a
  let res := maximalIsotropicLoop V (V ⊓ symplecticOrth V) inf_le_left
    (fun _ hx _ hy ↦ hx.2 _ hy.1)
  let M := res.1
  have hMV : M ≤ V := res.2.2.1
  have hMiso : M ≤ symplecticOrth M := res.2.2.2.1
  have hMmax : V ⊓ symplecticOrth M = M := res.2.2.2.2
  let r := Module.finrank (ZMod 2) M
  let b : Module.Basis (Fin r) (ZMod 2) M := Module.finBasis (ZMod 2) M
  let τ : Fin r → pauliGroupSubgroup m := fun i ↦ mkPauliElem 0 (vecToWord (b i).1)
  have hvec : ∀ i, pauliToVec (τ i) = (b i).1 := fun i ↦ pauliToVec_mkPauliElem 0 (b i).1
  have hcomm : ∀ i j, Commute (τ i) (τ j) := by
    intro i j
    rw [commute_pauliElem_iff, hvec i, hvec j]
    exact hMiso (b i).2 (b j).1 (b j).2
  have hsq : ∀ i, τ i * τ i = 1 := by
    intro i
    rw [pauliElem_sq, pauliPhase_mkPauliElem]
    apply pauliMat_injective
    simp [mkPauliElem_coe, pauliWord_const_I]
  have hind : LinearIndependent (ZMod 2) (fun i ↦ pauliToVec (τ i)) := by
    have hcomp : (fun i ↦ pauliToVec (τ i)) = M.subtype ∘ b := by
      funext i; exact hvec i
    rw [hcomp]
    exact b.linearIndependent.map' M.subtype (Submodule.ker_subtype M)
  have hS : IsSymmetryGroup (Subgroup.closure (Set.range τ)) :=
    isSymmetryGroup_closure_of_linearIndependent τ hcomm hsq hind
  refine ⟨r, τ, finrank_le_of_isotropic hMiso, hS, hind, ?_, ?_⟩
  · intro i j
    have hker : parityCheckMatrixE a *ᵥ toSum (b i).1 = 0 := hMV (b i).2
    have hc := (mem_ker_parityCheckMatrixE_iff a (b i).1).mp hker j
    have hmat : pauliMat (τ i) = pauliWordOfVec (b i).1 := by
      rw [pauliWordOfVec_eq]
      simp [τ, mkPauliElem_coe]
    rw [hmat]
    exact hc.symm
  · intro v hv hvorth
    have hvM : v ∈ M := by
      rw [← hMmax]
      refine ⟨hv, ?_⟩
      intro w hw
      have hw_span : (⟨w, hw⟩ : M) = ∑ i : Fin r, b.repr ⟨w, hw⟩ i • b i := (b.sum_repr _).symm
      have hw_eq : w = ∑ i : Fin r, b.repr ⟨w, hw⟩ i • (b i).1 := by
        have hval := congrArg M.subtype hw_span
        rw [map_sum] at hval
        simpa only [Submodule.coe_subtype, map_smul] using hval
      rw [hw_eq]
      have hsum_prod : ∀ s : Finset (Fin r),
          symplecticProd v (∑ i ∈ s, b.repr ⟨w, hw⟩ i • (b i).1) = 0 := by
        intro s
        classical
        induction s using Finset.induction with
        | empty => simp
        | insert i t hi iht =>
          rw [Finset.sum_insert hi, symplecticProd_add_right, symplecticProd_smul_right,
            symplecticProd_comm v (b i).1, ← hvec i, hvorth i, mul_zero, zero_add, iht]
      exact hsum_prod Finset.univ
    have hv_span : (⟨v, hvM⟩ : M) = ∑ i : Fin r, b.repr ⟨v, hvM⟩ i • b i := (b.sum_repr _).symm
    have hv_eq : v = ∑ i : Fin r, b.repr ⟨v, hvM⟩ i • pauliToVec (τ i) := by
      have hval := congrArg M.subtype hv_span
      rw [map_sum] at hval
      simpa only [Submodule.coe_subtype, map_smul, hvec] using hval
    rw [hv_eq]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    exact ⟨τ i, Subgroup.subset_closure ⟨i, rfl⟩, rfl⟩

end Papers.arxiv_2102_01781

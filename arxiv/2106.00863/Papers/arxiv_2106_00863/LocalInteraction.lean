module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tohru Koma, "Bose-Einstein Condensation for
   Lattice Bosons", arXiv:2106.00863 (v1), https://arxiv.org/abs/2106.00863. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00863.MainTheorem

/-!
# General Zero-Sum Local Interaction Models and Complete BEC Uniqueness

Formalizes the general local interaction class
$H_{\mathrm{int}}^{(N)} = g \sum_{x \in \Lambda} C_x^\dagger A_x C_x$ built from positive local
operators $A_x \ge 0$ and zero-sum local annihilation combinations
$C_x = \sum_{j \in s} \alpha_j(x) a_{x_j}$ ($\sum_{j \in s} \alpha_j(x) = 0$), together with
uniqueness of the complete Bose–Einstein condensation ground state $\Phi_{\mathrm{BEC}}^{(N)}$,
from Tohru Koma, *Bose-Einstein Condensation for Lattice Bosons* (`arXiv:2106.00863v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_00863.localComboAnnihil`, `Papers.arxiv_2106_00863.localComboCreate`,
  `Papers.arxiv_2106_00863.localComboWave`: local linear combinations
  $C_x = \sum_{j \in s} \alpha_j(x) a_{x_j}$ and their formal adjoints and stencil wavefunctions.
* `Papers.arxiv_2106_00863.extendedInteractionFock`,
  `Papers.arxiv_2106_00863.extendedInteractionSector`,
  `Papers.arxiv_2106_00863.extendedHamiltonianFock`,
  `Papers.arxiv_2106_00863.extendedHamiltonianSector`: extended interaction and total
  Hamiltonians on `FockCore d L` and `BosonSector d L N`, intertwined via
  `sectorToCore_extendedHamiltonianSector`.
* `Papers.arxiv_2106_00863.extendedInteractionFock_nonneg`,
  `Papers.arxiv_2106_00863.extendedInteractionSector_nonneg`,
  `Papers.arxiv_2106_00863.localComboAnnihil_phiBECFock`,
  `Papers.arxiv_2106_00863.extendedInteractionFock_phiBECFock`,
  `Papers.arxiv_2106_00863.extendedInteractionSector_phiBECSector`: Loewner positivity for
  $g \ge 0, A_x \ge 0$ and annihilation of $\Phi_{\mathrm{BEC}}^{(N)}$ when
  $\sum_{j \in s} \alpha_j(x) = 0$.
* `Papers.arxiv_2106_00863.extendedModel_groundEnergy`,
  `Papers.arxiv_2106_00863.extendedModel_isSimpleGroundState`,
  `Papers.arxiv_2106_00863.extendedModel_ker_eq_span`,
  `Papers.arxiv_2106_00863.extendedModel_fock_constrained`: ground-state energy zero and
  uniqueness of the complete BEC ground state $\Phi_{\mathrm{BEC}}^{(N)}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.00863v1`),
`` (`main.tex:195–209`), including `` and `(3.2)`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_00863

open Complex SymmetricFock
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace

private lemma end_mul_apply {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (f g : Module.End ℂ M) (x : M) : (f * g) x = f (g x) := rfl

private lemma inner_siteBasisVec_momBasisVec_zero {d L : ℕ} [NeZero L] (y : LatticeSite d L) :
    ⟪siteBasisVec d L y, momBasisVec d L 0⟫_ℂ =
      ((Real.sqrt (Fintype.card (LatticeSite d L)) : ℝ) : ℂ)⁻¹ := by
  conv_lhs => rw [singleBoson_eq_sum_siteBasisVec (momBasisVec d L 0)]
  rw [inner_sum, Finset.sum_eq_single y]
  · simp [momBasisVec_apply]
  · intro z _ hzy
    rw [inner_smul_right, inner_siteBasisVec]
    split_ifs with hyz
    · exact absurd hyz.symm hzy
    · exact mul_zero _
  · intro hy; exact absurd (Finset.mem_univ y) hy

/-- Local annihilation combination $C_x = \sum_{j \in s} \alpha_j(x) \, a_{x_j}$ on
`FockCore d L`. -/
def localComboAnnihil (d L : ℕ) [NeZero L] {ι : Type*} (s : Finset ι)
    (siteMap : LatticeSite d L → ι → LatticeSite d L)
    (α : LatticeSite d L → ι → ℂ) (x : LatticeSite d L) : Module.End ℂ (FockCore d L) :=
  ∑ j ∈ s, α x j • aSite d L (siteMap x j)

theorem localComboAnnihil_def (d L : ℕ) [NeZero L] {ι : Type*} (s : Finset ι)
    (siteMap : LatticeSite d L → ι → LatticeSite d L)
    (α : LatticeSite d L → ι → ℂ) (x : LatticeSite d L) :
    localComboAnnihil d L s siteMap α x = ∑ j ∈ s, α x j • aSite d L (siteMap x j) := by rfl

/-- Formal adjoint creation combination
$C_x^\dagger = \sum_{j \in s} \overline{\alpha_j(x)} \, a_{x_j}^\dagger$ on `FockCore d L`. -/
def localComboCreate (d L : ℕ) [NeZero L] {ι : Type*} (s : Finset ι)
    (siteMap : LatticeSite d L → ι → LatticeSite d L)
    (α : LatticeSite d L → ι → ℂ) (x : LatticeSite d L) : Module.End ℂ (FockCore d L) :=
  ∑ j ∈ s, conj (α x j) • aSiteDag d L (siteMap x j)

theorem localComboCreate_def (d L : ℕ) [NeZero L] {ι : Type*} (s : Finset ι)
    (siteMap : LatticeSite d L → ι → LatticeSite d L)
    (α : LatticeSite d L → ι → ℂ) (x : LatticeSite d L) :
    localComboCreate d L s siteMap α x =
      ∑ j ∈ s, conj (α x j) • aSiteDag d L (siteMap x j) := by rfl

/-- Single-boson stencil wavefunction $\sum_{j \in s} \overline{\alpha_j(x)} \, \delta_{x_j}$
associated with the local combination $C_x$. -/
def localComboWave (d L : ℕ) [NeZero L] {ι : Type*} (s : Finset ι)
    (siteMap : LatticeSite d L → ι → LatticeSite d L)
    (α : LatticeSite d L → ι → ℂ) (x : LatticeSite d L) : SingleBosonSpace d L :=
  ∑ j ∈ s, conj (α x j) • siteBasisVec d L (siteMap x j)

theorem localComboWave_def (d L : ℕ) [NeZero L] {ι : Type*} (s : Finset ι)
    (siteMap : LatticeSite d L → ι → LatticeSite d L)
    (α : LatticeSite d L → ι → ℂ) (x : LatticeSite d L) :
    localComboWave d L s siteMap α x =
      ∑ j ∈ s, conj (α x j) • siteBasisVec d L (siteMap x j) := by rfl

/-- Identification of `localComboAnnihil` with `annihilCore` along `localComboWave`. -/
theorem localComboAnnihil_eq_annihilCore (d L : ℕ) [NeZero L] {ι : Type*} (s : Finset ι)
    (siteMap : LatticeSite d L → ι → LatticeSite d L)
    (α : LatticeSite d L → ι → ℂ) (x : LatticeSite d L) :
    localComboAnnihil d L s siteMap α x = annihilCore (localComboWave d L s siteMap α x) := by
  rw [localComboWave_def, annihilCore_sum, localComboAnnihil_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [annihilCore_smul, starRingEnd_self_apply, aSite_def]

/-- Identification of `localComboCreate` with `createCore` along `localComboWave`. -/
theorem localComboCreate_eq_createCore (d L : ℕ) [NeZero L] {ι : Type*} (s : Finset ι)
    (siteMap : LatticeSite d L → ι → LatticeSite d L)
    (α : LatticeSite d L → ι → ℂ) (x : LatticeSite d L) :
    localComboCreate d L s siteMap α x = createCore (localComboWave d L s siteMap α x) := by
  rw [localComboWave_def, createCore_sum, localComboCreate_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [createCore_smul, aSiteDag_def]

/-- Formal adjointness between `localComboCreate` and `localComboAnnihil` on `FockCore d L`. -/
theorem inner_localComboCreate_left (d L : ℕ) [NeZero L] {ι : Type*} (s : Finset ι)
    (siteMap : LatticeSite d L → ι → LatticeSite d L)
    (α : LatticeSite d L → ι → ℂ) (x : LatticeSite d L) (Ψ Φ : FockCore d L) :
    ⟪localComboCreate d L s siteMap α x Ψ, Φ⟫_ℂ =
      ⟪Ψ, localComboAnnihil d L s siteMap α x Φ⟫_ℂ := by
  rw [localComboCreate_eq_createCore, localComboAnnihil_eq_annihilCore]
  exact inner_createCore_left (localComboWave d L s siteMap α x) Ψ Φ

/-- Extended positive interaction Hamiltonian
$H_{\mathrm{int}} = g \sum_{x \in \Lambda} C_x^\dagger A_x C_x$ on `FockCore d L`. -/
def extendedInteractionFock (d L : ℕ) [NeZero L] {ι : Type*} (s : Finset ι)
    (siteMap : LatticeSite d L → ι → LatticeSite d L) (α : LatticeSite d L → ι → ℂ)
    (A : LatticeSite d L → Module.End ℂ (FockCore d L)) (g : ℝ) : Module.End ℂ (FockCore d L) :=
  (g : ℂ) • ∑ x : LatticeSite d L,
    localComboCreate d L s siteMap α x * A x * localComboAnnihil d L s siteMap α x

theorem extendedInteractionFock_def (d L : ℕ) [NeZero L] {ι : Type*} (s : Finset ι)
    (siteMap : LatticeSite d L → ι → LatticeSite d L) (α : LatticeSite d L → ι → ℂ)
    (A : LatticeSite d L → Module.End ℂ (FockCore d L)) (g : ℝ) :
    extendedInteractionFock d L s siteMap α A g =
      (g : ℂ) • ∑ x : LatticeSite d L,
        localComboCreate d L s siteMap α x * A x * localComboAnnihil d L s siteMap α x := by rfl

/-- Extended full Hamiltonian $H_g = H_0 + g \sum_{x \in \Lambda} C_x^\dagger A_x C_x$ on
`FockCore d L`. -/
def extendedHamiltonianFock (d L : ℕ) [NeZero L] {ι : Type*} (s : Finset ι)
    (siteMap : LatticeSite d L → ι → LatticeSite d L) (α : LatticeSite d L → ι → ℂ)
    (A : LatticeSite d L → Module.End ℂ (FockCore d L)) (g : ℝ) : Module.End ℂ (FockCore d L) :=
  kineticHamiltonianFock d L + extendedInteractionFock d L s siteMap α A g

theorem extendedHamiltonianFock_def (d L : ℕ) [NeZero L] {ι : Type*} (s : Finset ι)
    (siteMap : LatticeSite d L → ι → LatticeSite d L) (α : LatticeSite d L → ι → ℂ)
    (A : LatticeSite d L → Module.End ℂ (FockCore d L)) (g : ℝ) :
    extendedHamiltonianFock d L s siteMap α A g =
      kineticHamiltonianFock d L + extendedInteractionFock d L s siteMap α A g := by rfl

/-- Extended interaction Hamiltonian
$H_{\mathrm{int}}^{(N)} = g \sum_{x \in \Lambda} C_x^\dagger A_x C_x$ restricted to the $N$-boson
Hilbert sector `BosonSector d L N`, parameterized by sector-preserving operators `A n x` on each
$n$-boson sector. -/
def extendedInteractionSector (d L : ℕ) [NeZero L] {ι : Type*} (s : Finset ι)
    (siteMap : LatticeSite d L → ι → LatticeSite d L) (α : LatticeSite d L → ι → ℂ) (N : ℕ)
    (A : ∀ n : ℕ, LatticeSite d L → BosonSector d L n →L[ℂ] BosonSector d L n) (g : ℝ) :
    BosonSector d L N →L[ℂ] BosonSector d L N :=
  match N with
  | 0 => 0
  | m + 1 =>
    (g : ℂ) • ∑ x : LatticeSite d L,
      (SymmetricFock.annihilSector m (localComboWave d L s siteMap α x)).adjoint ∘L
        A m x ∘L SymmetricFock.annihilSector m (localComboWave d L s siteMap α x)

@[simp] theorem extendedInteractionSector_zero (d L : ℕ) [NeZero L] {ι : Type*} (s : Finset ι)
    (siteMap : LatticeSite d L → ι → LatticeSite d L) (α : LatticeSite d L → ι → ℂ)
    (A : ∀ n : ℕ, LatticeSite d L → BosonSector d L n →L[ℂ] BosonSector d L n) (g : ℝ) :
    extendedInteractionSector d L s siteMap α 0 A g = 0 := by rfl

@[simp] theorem extendedInteractionSector_succ (d L : ℕ) [NeZero L] {ι : Type*} (s : Finset ι)
    (siteMap : LatticeSite d L → ι → LatticeSite d L) (α : LatticeSite d L → ι → ℂ) (m : ℕ)
    (A : ∀ n : ℕ, LatticeSite d L → BosonSector d L n →L[ℂ] BosonSector d L n) (g : ℝ) :
    extendedInteractionSector d L s siteMap α (m + 1) A g =
      (g : ℂ) • ∑ x : LatticeSite d L,
        (SymmetricFock.annihilSector m (localComboWave d L s siteMap α x)).adjoint ∘L
          A m x ∘L SymmetricFock.annihilSector m (localComboWave d L s siteMap α x) := by rfl

/-- Extended full Hamiltonian $H_g^{(N)} = H_0^{(N)} + H_{\mathrm{int}}^{(N)}$ on
`BosonSector d L N`. -/
def extendedHamiltonianSector (d L : ℕ) [NeZero L] {ι : Type*} (s : Finset ι)
    (siteMap : LatticeSite d L → ι → LatticeSite d L) (α : LatticeSite d L → ι → ℂ) (N : ℕ)
    (A : ∀ n : ℕ, LatticeSite d L → BosonSector d L n →L[ℂ] BosonSector d L n) (g : ℝ) :
    BosonSector d L N →L[ℂ] BosonSector d L N :=
  kineticHamiltonianSector d L N + extendedInteractionSector d L s siteMap α N A g

theorem extendedHamiltonianSector_def (d L : ℕ) [NeZero L] {ι : Type*} (s : Finset ι)
    (siteMap : LatticeSite d L → ι → LatticeSite d L) (α : LatticeSite d L → ι → ℂ) (N : ℕ)
    (A : ∀ n : ℕ, LatticeSite d L → BosonSector d L n →L[ℂ] BosonSector d L n) (g : ℝ) :
    extendedHamiltonianSector d L s siteMap α N A g =
      kineticHamiltonianSector d L N + extendedInteractionSector d L s siteMap α N A g := by rfl

/-- Intertwining between `extendedInteractionSector` and `extendedInteractionFock` when `A`
intertwines with `AFock` on each boson-number sector. -/
theorem sectorToCore_extendedInteractionSector (d L : ℕ) [NeZero L] {ι : Type*} (s : Finset ι)
    (siteMap : LatticeSite d L → ι → LatticeSite d L) (α : LatticeSite d L → ι → ℂ)
    {A : ∀ n : ℕ, LatticeSite d L → BosonSector d L n →L[ℂ] BosonSector d L n}
    {AFock : LatticeSite d L → Module.End ℂ (FockCore d L)}
    (hA : ∀ n (x : LatticeSite d L) (φ : BosonSector d L n),
      sectorToCore d L n (A n x φ) = AFock x (sectorToCore d L n φ))
    (N : ℕ) (g : ℝ) (ψ : BosonSector d L N) :
    sectorToCore d L N (extendedInteractionSector d L s siteMap α N A g ψ) =
      extendedInteractionFock d L s siteMap α AFock g (sectorToCore d L N ψ) := by
  cases N with
  | zero =>
    rw [extendedInteractionSector_zero, zero_apply, map_zero, extendedInteractionFock_def,
      LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_eq_zero, smul_zero]
    intro x _; rw [end_mul_apply, end_mul_apply, localComboAnnihil_eq_annihilCore,
      annihilCore_sectorToCore_zero, map_zero, map_zero]
  | succ m =>
    rw [extendedInteractionSector_succ, extendedInteractionFock_def, smul_apply,
      LinearMap.smul_apply, map_smul, sum_apply, LinearMap.sum_apply, map_sum]; congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, end_mul_apply,
      end_mul_apply, localComboAnnihil_eq_annihilCore, localComboCreate_eq_createCore,
      annihilCore_sectorToCore_succ, ← hA m x, SymmetricFock.annihilSector_adjoint,
      createCore_sectorToCore]

theorem sectorToCore_extendedHamiltonianSector (d L : ℕ) [NeZero L] {ι : Type*} (s : Finset ι)
    (siteMap : LatticeSite d L → ι → LatticeSite d L) (α : LatticeSite d L → ι → ℂ)
    {A : ∀ n : ℕ, LatticeSite d L → BosonSector d L n →L[ℂ] BosonSector d L n}
    {AFock : LatticeSite d L → Module.End ℂ (FockCore d L)}
    (hA : ∀ n (x : LatticeSite d L) (φ : BosonSector d L n),
      sectorToCore d L n (A n x φ) = AFock x (sectorToCore d L n φ))
    (N : ℕ) (g : ℝ) (ψ : BosonSector d L N) :
    sectorToCore d L N (extendedHamiltonianSector d L s siteMap α N A g ψ) =
      extendedHamiltonianFock d L s siteMap α AFock g (sectorToCore d L N ψ) := by
  rw [extendedHamiltonianSector_def, extendedHamiltonianFock_def, add_apply, LinearMap.add_apply,
    map_add, sectorToCore_kineticHamiltonianSector,
    sectorToCore_extendedInteractionSector d L s siteMap α hA]

/-- Positivity of the Fock-core extended interaction Hamiltonian $H_{\mathrm{int}} \ge 0$ for
nonnegative coupling $g \ge 0$ and positive local operators $A_x \ge 0$. -/
theorem extendedInteractionFock_nonneg (d L : ℕ) [NeZero L] {ι : Type*} (s : Finset ι)
    (siteMap : LatticeSite d L → ι → LatticeSite d L) (α : LatticeSite d L → ι → ℂ)
    {A : LatticeSite d L → Module.End ℂ (FockCore d L)} {g : ℝ}
    (hg : 0 ≤ g) (hA : ∀ x : LatticeSite d L, 0 ≤ A x) :
    0 ≤ extendedInteractionFock d L s siteMap α A g := by
  rw [LinearMap.nonneg_iff_isPositive, extendedInteractionFock_def]
  refine LinearMap.IsPositive.smul_of_nonneg ?_ (RCLike.ofReal_nonneg.mpr hg)
  refine LinearMap.isPositive_sum Finset.univ fun x _ ↦ ?_
  rw [LinearMap.isPositive_iff_complex]; intro Ψ
  have hAx : (A x).IsPositive := LinearMap.nonneg_iff_isPositive.mp (hA x)
  rw [end_mul_apply, end_mul_apply, inner_localComboCreate_left]
  exact ((A x).isPositive_iff_complex.mp hAx) (localComboAnnihil d L s siteMap α x Ψ)

/-- Positivity of the $N$-boson extended interaction Hamiltonian $H_{\mathrm{int}}^{(N)} \ge 0$
for nonnegative coupling $g \ge 0$ and positive operators $A_x \ge 0$. -/
theorem extendedInteractionSector_nonneg (d L : ℕ) [NeZero L] {ι : Type*} (s : Finset ι)
    (siteMap : LatticeSite d L → ι → LatticeSite d L) (α : LatticeSite d L → ι → ℂ) (N : ℕ)
    {A : ∀ n : ℕ, LatticeSite d L → BosonSector d L n →L[ℂ] BosonSector d L n} {g : ℝ}
    (hg : 0 ≤ g) (hA : ∀ n (x : LatticeSite d L), 0 ≤ A n x) :
    0 ≤ extendedInteractionSector d L s siteMap α N A g := by
  cases N with
  | zero => simp
  | succ m =>
    rw [ContinuousLinearMap.nonneg_iff_isPositive, extendedInteractionSector_succ]
    refine ContinuousLinearMap.IsPositive.smul_of_nonneg ?_ (RCLike.ofReal_nonneg.mpr hg)
    refine ContinuousLinearMap.isPositive_sum Finset.univ fun x _ ↦ ?_
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (hA m x)).adjoint_conj
      (SymmetricFock.annihilSector m (localComboWave d L s siteMap α x))

private lemma inner_localComboWave_momBasisVec_zero {d L : ℕ} [NeZero L] {ι : Type*} (s : Finset ι)
    (siteMap : LatticeSite d L → ι → LatticeSite d L)
    (α : LatticeSite d L → ι → ℂ) (x : LatticeSite d L) :
    ⟪localComboWave d L s siteMap α x, momBasisVec d L 0⟫_ℂ =
      (∑ j ∈ s, α x j) * ((Real.sqrt (Fintype.card (LatticeSite d L)) : ℝ) : ℂ)⁻¹ := by
  rw [localComboWave_def, sum_inner, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_left, starRingEnd_self_apply, inner_siteBasisVec_momBasisVec_zero]

private lemma annihilSector_localComboWave_phiBECSector {d L : ℕ} [NeZero L] {ι : Type*}
    (s : Finset ι) (siteMap : LatticeSite d L → ι → LatticeSite d L)
    (α : LatticeSite d L → ι → ℂ) (x : LatticeSite d L) (m : ℕ) (hα : ∑ j ∈ s, α x j = 0) :
    SymmetricFock.annihilSector m (localComboWave d L s siteMap α x)
      (phiBECSector d L (m + 1)) = 0 := by
  rw [phiBECSector_def, SymmetricFock.annihilSector_symPow,
    inner_localComboWave_momBasisVec_zero, hα, zero_mul, mul_zero, zero_smul]

/-- Any zero-sum local combination $C_x = \sum_{j \in s} \alpha_j a_{x_j}$ ($\sum_{j \in s} \alpha_j
= 0$) annihilates $\Phi_{\mathrm{BEC}}^{(N)}$ on `FockCore d L`. -/
theorem localComboAnnihil_phiBECFock (d L : ℕ) [NeZero L] {ι : Type*} (s : Finset ι)
    (siteMap : LatticeSite d L → ι → LatticeSite d L)
    (α : LatticeSite d L → ι → ℂ) (x : LatticeSite d L) (N : ℕ) (hα : ∑ j ∈ s, α x j = 0) :
    localComboAnnihil d L s siteMap α x (phiBECFock d L N) = 0 := by
  rw [localComboAnnihil_eq_annihilCore, ← sectorToCore_phiBECSector]
  cases N with
  | zero => exact annihilCore_sectorToCore_zero _ _
  | succ m =>
    rw [annihilCore_sectorToCore_succ,
      annihilSector_localComboWave_phiBECSector s siteMap α x m hα, map_zero]

/-- When every stencil satisfies $\sum_{j \in s} \alpha_j(x) = 0$, the extended interaction
Hamiltonian on `FockCore d L` annihilates $\Phi_{\mathrm{BEC}}^{(N)}$. -/
theorem extendedInteractionFock_phiBECFock (d L : ℕ) [NeZero L] {ι : Type*} (s : Finset ι)
    (siteMap : LatticeSite d L → ι → LatticeSite d L) (α : LatticeSite d L → ι → ℂ)
    (A : LatticeSite d L → Module.End ℂ (FockCore d L)) (g : ℝ) (N : ℕ)
    (hα : ∀ x : LatticeSite d L, ∑ j ∈ s, α x j = 0) :
    extendedInteractionFock d L s siteMap α A g (phiBECFock d L N) = 0 := by
  rw [extendedInteractionFock_def, LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.sum_eq_zero fun x _ ↦ by
      rw [end_mul_apply, end_mul_apply, localComboAnnihil_phiBECFock d L s siteMap α x N (hα x),
        map_zero, map_zero], smul_zero]

/-- When every stencil satisfies $\sum_{j \in s} \alpha_j(x) = 0$, the extended interaction
Hamiltonian on `BosonSector d L N` annihilates $\Phi_{\mathrm{BEC}}^{(N)}$. -/
theorem extendedInteractionSector_phiBECSector (d L : ℕ) [NeZero L] {ι : Type*} (s : Finset ι)
    (siteMap : LatticeSite d L → ι → LatticeSite d L) (α : LatticeSite d L → ι → ℂ) (N : ℕ)
    (A : ∀ n : ℕ, LatticeSite d L → BosonSector d L n →L[ℂ] BosonSector d L n)
    (g : ℝ) (hα : ∀ x : LatticeSite d L, ∑ j ∈ s, α x j = 0) :
    extendedInteractionSector d L s siteMap α N A g (phiBECSector d L N) = 0 := by
  cases N with
  | zero => simp
  | succ m =>
    rw [extendedInteractionSector_succ, smul_apply, sum_apply,
      Finset.sum_eq_zero fun x _ ↦ by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          annihilSector_localComboWave_phiBECSector s siteMap α x m (hα x), map_zero, map_zero],
      smul_zero]

/-- Ground-state energy zero for the general zero-sum local interaction model
$H_0^{(N)} + g \sum_{x \in \Lambda} C_x^\dagger A_x C_x$. -/
theorem extendedModel_groundEnergy (d L : ℕ) [NeZero L] {ι : Type*} (s : Finset ι)
    (siteMap : LatticeSite d L → ι → LatticeSite d L) (α : LatticeSite d L → ι → ℂ) (N : ℕ)
    {A : ∀ n : ℕ, LatticeSite d L → BosonSector d L n →L[ℂ] BosonSector d L n} {g : ℝ}
    (hg : 0 ≤ g) (hA : ∀ n (x : LatticeSite d L), 0 ≤ A n x)
    (hα : ∀ x : LatticeSite d L, ∑ j ∈ s, α x j = 0) :
    (((extendedHamiltonianSector d L s siteMap α N A g :
          BosonSector d L N →L[ℂ] BosonSector d L N) :
        BosonSector d L N →ₗ[ℂ] BosonSector d L N).toPMap ⊤).groundEnergy = 0 :=
  extendedHamiltonianSector_def d L s siteMap α N A g ▸
    groundEnergy_kinetic_add_of_nonneg d L N
      (extendedInteractionSector_nonneg d L s siteMap α N hg hA)
      (extendedInteractionSector_phiBECSector d L s siteMap α N A g hα)

/-- For the general zero-sum local interaction model with $g \ge 0$, $A_x \ge 0$, and
$\sum_{j \in s} \alpha_j(x) = 0$, the complete BEC state $\Phi_{\mathrm{BEC}}^{(N)}$ is the unique
(simple) ground state of $H_0^{(N)} + g \sum_{x \in \Lambda} C_x^\dagger A_x C_x$. -/
theorem extendedModel_isSimpleGroundState (d L : ℕ) [NeZero L] {ι : Type*} (s : Finset ι)
    (siteMap : LatticeSite d L → ι → LatticeSite d L) (α : LatticeSite d L → ι → ℂ) (N : ℕ)
    {A : ∀ n : ℕ, LatticeSite d L → BosonSector d L n →L[ℂ] BosonSector d L n} {g : ℝ}
    (hg : 0 ≤ g) (hA : ∀ n (x : LatticeSite d L), 0 ≤ A n x)
    (hα : ∀ x : LatticeSite d L, ∑ j ∈ s, α x j = 0) :
    (((extendedHamiltonianSector d L s siteMap α N A g :
          BosonSector d L N →L[ℂ] BosonSector d L N) :
        BosonSector d L N →ₗ[ℂ] BosonSector d L N).toPMap ⊤).IsSimpleGroundState
      ⟨phiBECSector d L N, trivial⟩ :=
  extendedHamiltonianSector_def d L s siteMap α N A g ▸
    isSimpleGroundState_kinetic_add_of_nonneg d L N
      (extendedInteractionSector_nonneg d L s siteMap α N hg hA)
      (extendedInteractionSector_phiBECSector d L s siteMap α N A g hα)

theorem extendedModel_ker_eq_span (d L : ℕ) [NeZero L] {ι : Type*} (s : Finset ι)
    (siteMap : LatticeSite d L → ι → LatticeSite d L) (α : LatticeSite d L → ι → ℂ) (N : ℕ)
    {A : ∀ n : ℕ, LatticeSite d L → BosonSector d L n →L[ℂ] BosonSector d L n} {g : ℝ}
    (hg : 0 ≤ g) (hA : ∀ n (x : LatticeSite d L), 0 ≤ A n x)
    (hα : ∀ x : LatticeSite d L, ∑ j ∈ s, α x j = 0) :
    LinearMap.ker (extendedHamiltonianSector d L s siteMap α N A g :
        BosonSector d L N →ₗ[ℂ] BosonSector d L N) =
      Submodule.span ℂ {phiBECSector d L N} := by
  ext ψ; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, extendedHamiltonianSector_def]
  exact kinetic_add_eq_zero_iff_mem_span d L N
    (extendedInteractionSector_nonneg d L s siteMap α N hg hA)
    (extendedInteractionSector_phiBECSector d L s siteMap α N A g hα) ψ

/-- Fock-core formulation of BEC ground-state uniqueness for `extendedHamiltonianFock` under the
$N$-boson constraint $\sum_x n_x \Psi = N \Psi$. -/
theorem extendedModel_fock_constrained (d L : ℕ) [NeZero L] {ι : Type*} (s : Finset ι)
    (siteMap : LatticeSite d L → ι → LatticeSite d L) (α : LatticeSite d L → ι → ℂ) (N : ℕ)
    {A : LatticeSite d L → Module.End ℂ (FockCore d L)} {g : ℝ}
    (hg : 0 ≤ g) (hA : ∀ x : LatticeSite d L, 0 ≤ A x)
    (hα : ∀ x : LatticeSite d L, ∑ j ∈ s, α x j = 0)
    (Ψ : FockCore d L) (hN : totalNumberOp d L Ψ = (N : ℂ) • Ψ) :
    0 ≤ (⟪Ψ, extendedHamiltonianFock d L s siteMap α A g Ψ⟫_ℂ).re ∧
      ((⟪Ψ, extendedHamiltonianFock d L s siteMap α A g Ψ⟫_ℂ).re = 0 ↔
        ∃ c : ℂ, Ψ = c • phiBECFock d L N) ∧
      (‖Ψ‖ = 1 → ((⟪Ψ, extendedHamiltonianFock d L s siteMap α A g Ψ⟫_ℂ).re = 0 ↔
        ∃ u : Circle, Ψ = (u : ℂ) • phiBECFock d L N)) :=
  extendedHamiltonianFock_def d L s siteMap α A g ▸
    fock_constrained_kinetic_add_of_nonneg d L N
      (extendedInteractionFock_nonneg d L s siteMap α hg hA)
      (extendedInteractionFock_phiBECFock d L s siteMap α A g N hα) Ψ hN

end Papers.arxiv_2106_00863

end

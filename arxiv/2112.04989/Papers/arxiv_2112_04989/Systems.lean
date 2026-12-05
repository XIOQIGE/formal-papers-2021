module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Neri, Paolo Santonastaso,
   Ferdinando Zullo, "The geometry of one-weight codes in the sum-rank metric",
   arXiv:2112.04989, https://arxiv.org/abs/2112.04989, DOI:
   https://doi.org/10.1016/j.jcta.2022.105703. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ProjectiveMultiset
public import Papers.arxiv_2112_04989.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Geometry of Sum-Rank Metric Codes and `[n, k, d]_{q^m/q}` Systems

Formalization of Section 3 (`sec:3`) of Alessandro Neri, Paolo Santonastaso, and Ferdinando Zullo,
"The geometry of one-weight codes in the sum-rank metric" (`arXiv:2112.04989`, JCTA 2023),
under standard Lean axioms.

## Main declarations

* `genBlockSubspace`, `psiBlock`, `psiMap`, `preimage_psiBlock_inter_orthHyperplane`,
  `vecSumRankSupportSubmodule_dual_eq_comap_psiMap`, `vecSumRankWeight_mulVec_eq_sub_sum_finrank`
  (Theorem 3.1 / `th:connection` and `eq:weight_dimension`).
* `IsSumRankSystem`, `systemSection`, `systemDimList`, `systemDimProfile`, `AreEquivalentSystems`
  (Definitions 3.3, 3.4, and 3.5 / `def:equiv_systems`).
* `systemOfGeneratorMatrix`, `genMatOfSystemBasis`, `codeOfSystemBasis`,
  `isSumRankSystem_systemOfGeneratorMatrix`, `NondegenerateCode`, `SumRankSystem`,
  `codeSetoid`, `systemSetoid`
  (forward map and equivalence setoids of Theorem 3.7 / `thm:1-1corr`; backward map and quotient
  bijection continue in `SystemSections.lean`).
* `systemSection_orthHyperplane_eq_map_dual` (Corollary 3.8 / `cor:duality_supports_sections`).
* `isMSRD_iff_forall_hyperplane_sum_finrank_le` (Corollary 3.10 / `teo:designMSRD`).

## Source correspondence

* `main.tex` (Section 3, Theorem `th:connection`,
  Definitions 3.3–3.5, Theorem `thm:1-1corr`, Corollary `cor:duality_supports_sections`,
  and Corollary `teo:designMSRD`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_04989

open Matrix

/-! ### 1. Generator column subspaces, evaluation maps, and Theorem 3.1 -/

section Connection

/-- The $F$-subspace $\mathcal{U}_i \le E^k$ spanned by the columns of a generator block
$G_i \in E^{k \times n_i}$. -/
def genBlockSubspace (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {k n₀ : ℕ}
    (G : Matrix (Fin k) (Fin n₀) E) : Submodule F (Fin k → E) :=
  Submodule.span F (Set.range G.col)

/-- The $F$-linear map $\psi_{G_i} : F^{n_i} \to_F E^k$ sending
$\lambda \mapsto G_i \lambda^\top$. -/
def psiBlock (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {k n₀ : ℕ}
    (G : Matrix (Fin k) (Fin n₀) E) : (Fin n₀ → F) →ₗ[F] (Fin k → E) :=
  Fintype.linearCombination F G.col

/-- Product evaluation map $\psi_G : \mathrm{VecSumRank}\,F\,n \to_F \prod_i E^k$. -/
def psiMap (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {k t : ℕ} {n : Fin t → ℕ}
    (G : (i : Fin t) → Matrix (Fin k) (Fin (n i)) E) :
    VecSumRank F n →ₗ[F] ((i : Fin t) → (Fin k → E)) :=
  LinearMap.pi fun i ↦ (psiBlock F (G i)).comp (LinearMap.proj i)

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

omit [Field E] in
private theorem blockMatrix_apply_local {k t : ℕ} {n : Fin t → ℕ}
    (G : (i : Fin t) → Matrix (Fin k) (Fin (n i)) E) (r : Fin k) (p : (i : Fin t) × Fin (n i)) :
    blockMatrix G r p = G p.1 r p.2 := rfl

private theorem vecSumRankSupport_apply_local {t : ℕ} {n : Fin t → ℕ}
    (x : VecSumRank E n) (i : Fin t) :
    vecSumRankSupport F x i = vecBlockSupport F (x i) := rfl

private theorem vecSumRankSupportSubmodule_def_local {t : ℕ} {n : Fin t → ℕ}
    (x : VecSumRank E n) :
    vecSumRankSupportSubmodule F x = Submodule.pi Set.univ (vecSumRankSupport F x) := rfl

theorem genBlockSubspace_def {k n₀ : ℕ} (G : Matrix (Fin k) (Fin n₀) E) :
    genBlockSubspace F G = Submodule.span F (Set.range G.col) := rfl

theorem psiBlock_def {k n₀ : ℕ} (G : Matrix (Fin k) (Fin n₀) E) :
    psiBlock F G = Fintype.linearCombination F G.col := rfl

@[simp] theorem psiBlock_apply {k n₀ : ℕ} (G : Matrix (Fin k) (Fin n₀) E)
    (lam : Fin n₀ → F) (r : Fin k) :
    psiBlock F G lam r = ∑ j : Fin n₀, lam j • G r j := by
  simp [psiBlock_def, Fintype.linearCombination_apply]

@[simp] theorem psiMap_apply {k t : ℕ} {n : Fin t → ℕ}
    (G : (i : Fin t) → Matrix (Fin k) (Fin (n i)) E) (x : VecSumRank F n) (i : Fin t) :
    psiMap F G x i = psiBlock F (G i) (x i) := rfl

theorem range_psiBlock {k n₀ : ℕ} (G : Matrix (Fin k) (Fin n₀) E) :
    LinearMap.range (psiBlock F G) = genBlockSubspace F G :=
  Fintype.range_linearCombination F G.col

theorem psiBlock_injective_of_linearIndependent {k n₀ : ℕ} {G : Matrix (Fin k) (Fin n₀) E}
    (hli : LinearIndependent F G.col) : Function.Injective (psiBlock F G) := by
  intro lam₁ lam₂ h
  have hsub : psiBlock F G (lam₁ - lam₂) = 0 := by rw [map_sub, h, sub_self]
  exact sub_eq_zero.mp (funext (Fintype.linearIndependent_iff.mp hli (lam₁ - lam₂)
    (by simpa [psiBlock_def, Fintype.linearCombination_apply] using hsub)))

theorem finrank_genBlockSubspace_eq {k n₀ : ℕ} {G : Matrix (Fin k) (Fin n₀) E}
    (hli : LinearIndependent F G.col) : Module.finrank F (genBlockSubspace F G) = n₀ := by
  rw [← range_psiBlock,
    LinearMap.finrank_range_of_inj (psiBlock_injective_of_linearIndependent hli),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

theorem dotProduct_psiBlock_eq {k n₀ : ℕ} (G : Matrix (Fin k) (Fin n₀) E)
    (v : Fin k → E) (lam : Fin n₀ → F) :
    v ⬝ᵥ psiBlock F G lam = Fintype.linearCombination F (v ᵥ* G) lam := by
  simp only [dotProduct, psiBlock_apply, Algebra.smul_def, Finset.mul_sum,
    Fintype.linearCombination_apply, vecMul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  ring

theorem mem_orthHyperplane_psiBlock_iff {k n₀ : ℕ} (G : Matrix (Fin k) (Fin n₀) E)
    (v : Fin k → E) (lam : Fin n₀ → F) :
    psiBlock F G lam ∈ TauCeti.orthHyperplane v ↔
      lam ∈ LinearMap.ker (Fintype.linearCombination F (v ᵥ* G)) := by
  rw [TauCeti.mem_orthHyperplane, LinearMap.mem_ker, dotProduct_psiBlock_eq]

/-- **Theorem 3.1(1) (`th:connection`)**: for each block $G_i$, the preimage of
$\mathcal{U}_i \cap v^\perp$ under $\psi_{G_i}$ equals $\mathrm{supp}_{n_i}(v G_i)^\perp$. -/
theorem preimage_psiBlock_inter_orthHyperplane {k n₀ : ℕ} (G : Matrix (Fin k) (Fin n₀) E)
    (v : Fin k → E) :
    ((genBlockSubspace F G) ⊓ (TauCeti.orthHyperplane v).restrictScalars F).comap
        (psiBlock F G) =
      (vecBlockSupport F (v ᵥ* G)).euclideanDual := by
  ext lam
  have hmem : psiBlock F G lam ∈ genBlockSubspace F G :=
    range_psiBlock (F := F) G ▸ LinearMap.mem_range_self _ lam
  simp only [Submodule.mem_comap, Submodule.mem_inf, Submodule.restrictScalars_mem, hmem, true_and,
    mem_orthHyperplane_psiBlock_iff, vecBlockSupport_def, Submodule.euclideanDual_euclideanDual]

/-- **Theorem 3.1(2) (`th:connection`)**: the dual of the sum-rank support of $v G$ equals the
preimage under $\psi_G$ of $(\mathcal{U}_1 \cap v^\perp, \dots, \mathcal{U}_t \cap v^\perp)$. -/
theorem vecSumRankSupportSubmodule_dual_eq_comap_psiMap {k t : ℕ} {n : Fin t → ℕ}
    (G : (i : Fin t) → Matrix (Fin k) (Fin (n i)) E) (v : Fin k → E) :
    ((vecSumRankSupportSubmodule F (vecFlatEquiv.symm (v ᵥ* blockMatrix G))).map
        vecFlatEquiv.toLinearMap).euclideanDual.map vecFlatEquiv.symm.toLinearMap =
      (Submodule.pi Set.univ fun i : Fin t ↦
        (genBlockSubspace F (G i) ⊓ (TauCeti.orthHyperplane v).restrictScalars F :
          Submodule F (Fin k → E))).comap
        (psiMap F G) := by
  ext lam
  simp only [Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ, forall_true_left, psiMap_apply]
  simp only [← Submodule.mem_comap, preimage_psiBlock_inter_orthHyperplane]
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap,
    Submodule.mem_euclideanDual, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    vecSumRankSupportSubmodule_def_local, dotProduct, vecFlatEquiv_apply]
  constructor
  · rintro ⟨w, hw, hlam⟩ i u hu
    have hlam' : w = vecFlatEquiv lam := by
      rw [← hlam, LinearEquiv.apply_symm_apply]
    subst hlam'
    have hblock : (vecFlatEquiv.symm (v ᵥ* blockMatrix G)) i = v ᵥ* G i :=
      funext fun j ↦ by simp [vecMul, dotProduct]
    have hsingle : LinearMap.single F (fun j ↦ Fin (n j) → F) i u ∈
        Submodule.pi Set.univ (vecSumRankSupport F (vecFlatEquiv.symm (v ᵥ* blockMatrix G))) := by
      intro j _; by_cases hj : j = i
      · subst hj
        simp only [LinearMap.single_apply, Pi.single_eq_same, vecSumRankSupport_apply_local]
        rw [hblock]
        exact hu
      · simp [hj]
    have h0 := hw (LinearMap.single F (fun j ↦ Fin (n j) → F) i u) hsingle
    rw [Fintype.sum_sigma, Finset.sum_eq_single i] at h0
    · simpa [dotProduct, mul_comm, blockMatrix_apply_local] using h0
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro h
    refine ⟨vecFlatEquiv lam, fun x hx ↦ ?_, LinearEquiv.symm_apply_apply vecFlatEquiv lam⟩
    rw [Fintype.sum_sigma]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simpa [dotProduct, mul_comm, blockMatrix_apply_local] using h i (x i) (hx i (Set.mem_univ i))

/-- **Theorem 3.1(3) (`eq:weight_dimension`)**: for a nondegenerate code with generator matrix
$G = (G_1 \mid \dots \mid G_t)$,
$\mathrm{w}(v G) = N - \sum_{i=1}^t \dim_F(\mathcal{U}_i \cap v^\perp)$. -/
theorem vecSumRankWeight_mulVec_eq_sub_sum_finrank {k t : ℕ} {n : Fin t → ℕ}
    {C : Submodule E (VecSumRank E n)} (hnd : IsVecSumRankNondegenerate F C)
    (G : (i : Fin t) → Matrix (Fin k) (Fin (n i)) E)
    (hG : (flatCode C).IsGeneratorMatrix (blockMatrix G)) (v : Fin k → E) :
    vecSumRankWeight F (vecFlatEquiv.symm (v ᵥ* blockMatrix G)) =
      (∑ i : Fin t, n i) - ∑ i : Fin t, Module.finrank F
        ↥(genBlockSubspace F (G i) ⊓ (TauCeti.orthHyperplane v).restrictScalars F) := by
  have hli := (isVecSumRankNondegenerate_iff_forall_generatorMatrix_linearIndependent
    (F := F) C).mp hnd G hG
  have hterm (i : Fin t) :
      vecRank F ((vecFlatEquiv.symm (v ᵥ* blockMatrix G)) i) + Module.finrank F
        ↥(genBlockSubspace F (G i) ⊓ (TauCeti.orthHyperplane v).restrictScalars F) = n i := by
    have hblock : (vecFlatEquiv.symm (v ᵥ* blockMatrix G)) i = v ᵥ* G i :=
      funext fun j ↦ by simp [vecMul, dotProduct]
    rw [hblock, ← finrank_vecBlockSupport (F := F)]
    have hdual := Submodule.finrank_add_finrank_euclideanDual (vecBlockSupport F (v ᵥ* G i))
    rw [Fintype.card_fin] at hdual
    have heq : Module.finrank F ↥(vecBlockSupport F (v ᵥ* G i)).euclideanDual = Module.finrank F
        ↥(genBlockSubspace F (G i) ⊓ (TauCeti.orthHyperplane v).restrictScalars F) := by
      rw [← preimage_psiBlock_inter_orthHyperplane]
      have hsub : (genBlockSubspace F (G i) ⊓ (TauCeti.orthHyperplane v).restrictScalars F) ≤
          LinearMap.range (psiBlock F (G i)) := by rw [range_psiBlock]; exact inf_le_left
      have hinj := psiBlock_injective_of_linearIndependent (hli i)
      let S_pre := (genBlockSubspace F (G i) ⊓
        (TauCeti.orthHyperplane v).restrictScalars F).comap (psiBlock F (G i))
      have hmap_eq : LinearMap.range ((psiBlock F (G i)).comp S_pre.subtype) =
          genBlockSubspace F (G i) ⊓ (TauCeti.orthHyperplane v).restrictScalars F := by
        rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_comap_eq_of_le hsub]
      conv_rhs => rw [← hmap_eq]
      exact (LinearMap.finrank_range_of_inj
        (f := (psiBlock F (G i)).comp S_pre.subtype) fun x y h ↦ Subtype.ext (hinj h)).symm
    omega
  rw [vecSumRankWeight_def]
  have hsum : ∑ i : Fin t, (vecRank F ((vecFlatEquiv.symm (v ᵥ* blockMatrix G)) i) +
      Module.finrank F
        ↥(genBlockSubspace F (G i) ⊓ (TauCeti.orthHyperplane v).restrictScalars F)) =
      ∑ i : Fin t, n i := Finset.sum_congr rfl fun i _ ↦ hterm i
  rw [Finset.sum_add_distrib] at hsum; omega

end Connection

/-! ### 2. `[n, k, d]_{q^m/q}` systems and equivalence -/

section Systems

/-- **Definition 3.3**: an ordered tuple $\mathcal{U} = (\mathcal{U}_1, \dots, \mathcal{U}_t)$ of
$F$-subspaces of $E^k$ is an $[\mathbf{n}, k, d]_{E/F}$ *system* if $k \ge 1$,
$\dim_F(\mathcal{U}_i) = n_i$, $\langle \mathcal{U}_1, \dots, \mathcal{U}_t \rangle_E = E^k$,
and $d = N - \max_{\mathcal{H}} \sum_{i=1}^t \dim_F(\mathcal{U}_i \cap \mathcal{H})$ over all
$E$-hyperplanes $\mathcal{H} \le E^k$. -/
def IsSumRankSystem (F E : Type*) [Field F] [Field E] [Algebra F E] {t : ℕ} (n : Fin t → ℕ)
    (k d : ℕ) (U : (i : Fin t) → Submodule F (Fin k → E)) : Prop :=
  1 ≤ k ∧
  (∀ i : Fin t, Module.finrank F (U i) = n i) ∧
  (⨆ i : Fin t, Submodule.span E (U i : Set (Fin k → E))) = ⊤ ∧
  (∃ H : Submodule E (Fin k → E), Module.finrank E H + 1 = k ∧
    d + ∑ i : Fin t, Module.finrank F ↥(U i ⊓ H.restrictScalars F) = ∑ i : Fin t, n i) ∧
  (∀ H : Submodule E (Fin k → E), Module.finrank E H + 1 = k →
    d + ∑ i : Fin t, Module.finrank F ↥(U i ⊓ H.restrictScalars F) ≤ ∑ i : Fin t, n i)

/-- **Definition 3.4(1)**: the subspace section $\chi_{\mathcal{U}}(H) = (\mathcal{U}_i \cap H)_i$
of an $E$-subspace $H \le E^k$ in $\mathcal{U}$. -/
def systemSection {F E : Type*} [Field F] [Field E] [Algebra F E] {t k : ℕ}
    (U : (i : Fin t) → Submodule F (Fin k → E)) (H : Submodule E (Fin k → E)) :
    (i : Fin t) → Submodule F (Fin k → E) :=
  fun i ↦ U i ⊓ H.restrictScalars F

/-- **Definition 3.4(2)**: the dimension-list
$\nu_{\mathcal{U}}(H) = (\dim_F(\mathcal{U}_i \cap H))_i$. -/
noncomputable def systemDimList (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {t k : ℕ}
    (U : (i : Fin t) → Submodule F (Fin k → E)) (H : Submodule E (Fin k → E)) : Fin t → ℕ :=
  fun i ↦ Module.finrank F ↥(systemSection U H i)

/-- **Definition 3.4(3)**: the dimension-profile of $H$ in $\mathcal{U}$, obtained by sorting
$\nu_{\mathcal{U}}(H)$ in non-increasing order. -/
noncomputable def systemDimProfile (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {t k : ℕ} (U : (i : Fin t) → Submodule F (Fin k → E)) (H : Submodule E (Fin k → E)) :
    Fin t → ℕ :=
  systemDimList F U H ∘ Tuple.sortDesc (systemDimList F U H)

/-- **Definition 3.5 (`def:equiv_systems`)**: two tuples $\mathcal{U}, \mathcal{V}$ of
$F$-subspaces of $E^k$ are *equivalent* if there exist $\varphi \in \mathrm{GL}_k(E)$,
$\mathbf{a} \in (E^\times)^t$, and $\sigma \in \mathcal{S}_t$ with
$\varphi(\mathcal{U}_i) = a_i \mathcal{V}_{\sigma(i)}$ for every $i$. -/
def AreEquivalentSystems (F E : Type*) [Field F] [Field E] [Algebra F E] {t k : ℕ}
    (U V : (i : Fin t) → Submodule F (Fin k → E)) : Prop :=
  ∃ (φ : (Fin k → E) ≃ₗ[E] (Fin k → E)) (a : Fin t → Eˣ) (σ : Equiv.Perm (Fin t)),
    ∀ i : Fin t,
      (U i).map (φ.restrictScalars F).toLinearMap =
        (V (σ i)).map
          (((a i : E) • (LinearMap.id : (Fin k → E) →ₗ[E] (Fin k → E))).restrictScalars F)

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

theorem isSumRankSystem_def {t k d : ℕ} {n : Fin t → ℕ}
    (U : (i : Fin t) → Submodule F (Fin k → E)) :
    IsSumRankSystem F E n k d U ↔
      1 ≤ k ∧
      (∀ i : Fin t, Module.finrank F (U i) = n i) ∧
      (⨆ i : Fin t, Submodule.span E (U i : Set (Fin k → E))) = ⊤ ∧
      (∃ H : Submodule E (Fin k → E), Module.finrank E H + 1 = k ∧
        d + ∑ i : Fin t, Module.finrank F ↥(U i ⊓ H.restrictScalars F) = ∑ i : Fin t, n i) ∧
      (∀ H : Submodule E (Fin k → E), Module.finrank E H + 1 = k →
        d + ∑ i : Fin t, Module.finrank F ↥(U i ⊓ H.restrictScalars F) ≤ ∑ i : Fin t, n i) :=
  Iff.rfl

theorem systemSection_apply {t k : ℕ} (U : (i : Fin t) → Submodule F (Fin k → E))
    (H : Submodule E (Fin k → E)) (i : Fin t) :
    systemSection U H i = U i ⊓ H.restrictScalars F := rfl

theorem systemDimList_apply {t k : ℕ} (U : (i : Fin t) → Submodule F (Fin k → E))
    (H : Submodule E (Fin k → E)) (i : Fin t) :
    systemDimList F U H i = Module.finrank F ↥(systemSection U H i) := rfl

theorem systemDimProfile_def {t k : ℕ} (U : (i : Fin t) → Submodule F (Fin k → E))
    (H : Submodule E (Fin k → E)) :
    systemDimProfile F U H = systemDimList F U H ∘ Tuple.sortDesc (systemDimList F U H) := rfl

theorem antitone_systemDimProfile {t k : ℕ} (U : (i : Fin t) → Submodule F (Fin k → E))
    (H : Submodule E (Fin k → E)) : Antitone (systemDimProfile F U H) :=
  Tuple.antitone_sortDesc (systemDimList F U H)

theorem areEquivalentSystems_def {t k : ℕ} (U V : (i : Fin t) → Submodule F (Fin k → E)) :
    AreEquivalentSystems F E U V ↔
      ∃ (φ : (Fin k → E) ≃ₗ[E] (Fin k → E)) (a : Fin t → Eˣ) (σ : Equiv.Perm (Fin t)),
        ∀ i : Fin t,
          (U i).map (φ.restrictScalars F).toLinearMap =
            (V (σ i)).map
              (((a i : E) • (LinearMap.id : (Fin k → E) →ₗ[E] (Fin k → E))).restrictScalars F) :=
  Iff.rfl

theorem AreEquivalentSystems.refl {t k : ℕ} (U : (i : Fin t) → Submodule F (Fin k → E)) :
    AreEquivalentSystems F E U U :=
  ⟨LinearEquiv.refl E _, 1, 1, fun i ↦ by ext x; simp⟩

theorem AreEquivalentSystems.symm {t k : ℕ} {U V : (i : Fin t) → Submodule F (Fin k → E)}
    (h : AreEquivalentSystems F E U V) : AreEquivalentSystems F E V U := by
  obtain ⟨φ, a, σ, hφ⟩ := h
  refine ⟨φ.symm, fun i ↦ (a (σ⁻¹ i))⁻¹, σ⁻¹, fun i ↦ ?_⟩
  have h1 := hφ (σ⁻¹ i)
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h1
  ext x
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply,
    LinearMap.restrictScalars_apply, LinearMap.smul_apply, LinearMap.id_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : ∃ u ∈ U (σ⁻¹ i), φ u = (a (σ⁻¹ i) : E) • y := by
      have : (a (σ⁻¹ i) : E) • y ∈
          Submodule.map
            (((a (σ⁻¹ i) : E) •
              (LinearMap.id : (Fin k → E) →ₗ[E] (Fin k → E))).restrictScalars F) (V i) :=
        ⟨y, hy, rfl⟩
      rw [← h1] at this
      simpa [Submodule.mem_map] using this
    rcases hy' with ⟨u, hu, hu_eq⟩
    refine ⟨u, hu, ?_⟩
    have hu_symm : u = φ.symm ((a (σ⁻¹ i) : E) • y) := by
      rw [← hu_eq]; exact (φ.symm_apply_apply u).symm
    rw [hu_symm, φ.symm.map_smul, smul_smul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_smul]
  · rintro ⟨u, hu, rfl⟩
    have hu' : ∃ y ∈ V i, (a (σ⁻¹ i) : E) • y = φ u := by
      have : φ u ∈ Submodule.map (LinearEquiv.restrictScalars F φ).toLinearMap (U (σ⁻¹ i)) :=
        ⟨u, hu, rfl⟩
      rw [h1] at this
      simpa [Submodule.mem_map] using this
    rcases hu' with ⟨y, hy, hyu⟩
    refine ⟨y, hy, ?_⟩
    have hy_eq : y = ((a (σ⁻¹ i))⁻¹ : E) • φ u := by
      rw [← hyu, smul_smul, inv_mul_cancel₀ (a (σ⁻¹ i)).ne_zero, one_smul]
    rw [hy_eq, φ.symm.map_smul, φ.symm_apply_apply, Units.val_inv_eq_inv_val]

theorem AreEquivalentSystems.trans {t k : ℕ} {U V W : (i : Fin t) → Submodule F (Fin k → E)}
    (h₁₂ : AreEquivalentSystems F E U V) (h₂₃ : AreEquivalentSystems F E V W) :
    AreEquivalentSystems F E U W := by
  obtain ⟨φ₁, a₁, σ₁, h₁⟩ := h₁₂
  obtain ⟨φ₂, a₂, σ₂, h₂⟩ := h₂₃
  refine ⟨φ₁.trans φ₂, fun i ↦ a₁ i * a₂ (σ₁ i), σ₁.trans σ₂, fun i ↦ ?_⟩
  have hstep := congrArg (Submodule.map (φ₂.restrictScalars F).toLinearMap) (h₁ i)
  rw [← Submodule.map_comp] at hstep
  have hcomp1 : (φ₂.restrictScalars F).toLinearMap.comp (φ₁.restrictScalars F).toLinearMap =
      ((φ₁.trans φ₂).restrictScalars F).toLinearMap := rfl
  rw [hcomp1] at hstep
  have hcomm : (φ₂.restrictScalars F).toLinearMap.comp
      (((a₁ i : E) • (LinearMap.id : (Fin k → E) →ₗ[E] (Fin k → E))).restrictScalars F) =
      (((a₁ i : E) • (LinearMap.id : (Fin k → E) →ₗ[E] (Fin k → E))).restrictScalars F).comp
        (φ₂.restrictScalars F).toLinearMap := by
    ext x r; simp [map_smul]
  rw [← Submodule.map_comp, hcomm, Submodule.map_comp, h₂ (σ₁ i), ← Submodule.map_comp] at hstep
  rw [hstep]
  congr 1
  ext x r
  simp [mul_assoc]

private theorem map_span_E_eq_of_system_eq {k : ℕ} {U V : Submodule F (Fin k → E)}
    {φ : (Fin k → E) ≃ₗ[E] (Fin k → E)} {c : Eˣ}
    (h : U.map (φ.restrictScalars F).toLinearMap =
      V.map (((c : E) • (LinearMap.id : (Fin k → E) →ₗ[E] (Fin k → E))).restrictScalars F)) :
    (Submodule.span E (U : Set (Fin k → E))).map φ.toLinearMap =
      Submodule.span E (V : Set (Fin k → E)) := by
  let sLin : (Fin k → E) →ₗ[E] (Fin k → E) := (c : E) • LinearMap.id
  rw [Submodule.map_span]
  have hset : φ.toLinearMap '' (U : Set (Fin k → E)) =
      sLin '' (V : Set (Fin k → E)) := by
    ext y
    have hy := SetLike.ext_iff.mp h y
    simpa [Submodule.mem_map, sLin] using hy
  rw [hset, ← Submodule.map_span]
  ext y; simp only [Submodule.mem_map, sLin, LinearMap.smul_apply, LinearMap.id_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact Submodule.smul_mem _ (c : E) hx
  · intro hy
    refine ⟨(c⁻¹ : Eˣ).1 • y, Submodule.smul_mem _ _ hy, ?_⟩
    simp [smul_smul]

private def scalarLinearEquiv (k : ℕ) (c : Eˣ) : (Fin k → E) ≃ₗ[F] (Fin k → E) where
  toFun x := (c : E) • x
  invFun x := (c⁻¹ : Eˣ).1 • x
  left_inv x := by simp [smul_smul]
  right_inv x := by simp [smul_smul]
  map_add' x y := smul_add (c : E) x y
  map_smul' r x := by
    ext j
    simp [Algebra.smul_def, mul_left_comm]

private theorem finrank_inter_hyperplane_eq_of_system_eq {k : ℕ} {U V : Submodule F (Fin k → E)}
    {φ : (Fin k → E) ≃ₗ[E] (Fin k → E)} {c : Eˣ}
    (h : U.map (φ.restrictScalars F).toLinearMap =
      V.map (((c : E) • (LinearMap.id : (Fin k → E) →ₗ[E] (Fin k → E))).restrictScalars F))
    (H : Submodule E (Fin k → E)) :
    Module.finrank F ↥(U ⊓ H.restrictScalars F) =
      Module.finrank F ↥(V ⊓ (H.map φ.toLinearMap).restrictScalars F) := by
  let ψF : (Fin k → E) ≃ₗ[F] (Fin k → E) := φ.restrictScalars F
  let sE : (Fin k → E) ≃ₗ[F] (Fin k → E) := scalarLinearEquiv k c
  have hs_eq : sE.toLinearMap =
      (((c : E) • (LinearMap.id : (Fin k → E) →ₗ[E] (Fin k → E))).restrictScalars F) := rfl
  have hmap1 : (U ⊓ H.restrictScalars F).map ψF.toLinearMap =
      U.map ψF.toLinearMap ⊓ (H.map φ.toLinearMap).restrictScalars F := by
    ext y; simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.restrictScalars_mem,
      LinearEquiv.coe_coe]
    constructor
    · rintro ⟨x, ⟨hxU, hxH⟩, rfl⟩
      exact ⟨⟨x, hxU, rfl⟩, ⟨x, hxH, rfl⟩⟩
    · rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx₁₂⟩⟩
      have heq : x₁ = x₂ := ψF.injective hx₁₂.symm
      subst heq; exact ⟨x₁, ⟨hx₁, hx₂⟩, rfl⟩
  have hmap2 : (V ⊓ (H.map φ.toLinearMap).restrictScalars F).map sE.toLinearMap =
      V.map sE.toLinearMap ⊓ (H.map φ.toLinearMap).restrictScalars F := by
    ext y; simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.restrictScalars_mem,
      LinearEquiv.coe_coe]
    constructor
    · rintro ⟨x, ⟨hxV, hxH⟩, rfl⟩
      refine ⟨⟨x, hxV, rfl⟩, ?_⟩
      change (c : E) • x ∈ H.map φ.toLinearMap
      exact (H.map φ.toLinearMap).smul_mem (c : E) hxH
    · rintro ⟨⟨x₁, hx₁, rfl⟩, hxH⟩
      refine ⟨x₁, ⟨hx₁, ?_⟩, rfl⟩
      have hsmul : (c⁻¹ : Eˣ).1 • sE x₁ ∈ H.map φ.toLinearMap :=
        (H.map φ.toLinearMap).smul_mem _ hxH
      have hcancel : (c⁻¹ : Eˣ).1 • sE x₁ = x₁ := sE.symm_apply_apply x₁
      rwa [hcancel] at hsmul
  have h1 := ψF.finrank_map_eq (U ⊓ H.restrictScalars F)
  have h2 := sE.finrank_map_eq (V ⊓ (H.map φ.toLinearMap).restrictScalars F)
  rw [← h1, ← h2, hmap1, hmap2, hs_eq, h]

theorem IsSumRankSystem.of_areEquivalentSystems_of_finrank {t k d : ℕ} {n : Fin t → ℕ}
    {U V : (i : Fin t) → Submodule F (Fin k → E)}
    (hU : IsSumRankSystem F E n k d U) (heq : AreEquivalentSystems F E U V)
    (hdimV : ∀ i : Fin t, Module.finrank F (V i) = n i) :
    IsSumRankSystem F E n k d V := by
  obtain ⟨hk, _, hspanU, ⟨H₀, hH₀, hd₀⟩, hmaxU⟩ := hU
  obtain ⟨φ, a, σ, hφ⟩ := heq
  refine ⟨hk, hdimV, ?_, ?_, ?_⟩
  · have hmap : (⨆ i : Fin t, Submodule.span E (U i : Set (Fin k → E))).map φ.toLinearMap =
        ⨆ i : Fin t, Submodule.span E (V i : Set (Fin k → E)) := by
      rw [Submodule.map_iSup]
      symm
      rw [← σ.iSup_comp]
      exact iSup_congr fun i ↦ (map_span_E_eq_of_system_eq (hφ i)).symm
    rw [← hmap, hspanU, Submodule.map_top, LinearEquiv.range]
  · refine ⟨H₀.map φ.toLinearMap, by rwa [φ.finrank_map_eq], ?_⟩
    have hsum : ∑ i : Fin t,
        Module.finrank F ↥(V i ⊓ (H₀.map φ.toLinearMap).restrictScalars F) =
        ∑ i : Fin t, Module.finrank F ↥(U i ⊓ H₀.restrictScalars F) := by
      rw [← Fintype.sum_equiv σ (fun i ↦
          Module.finrank F ↥(V (σ i) ⊓ (H₀.map φ.toLinearMap).restrictScalars F))
        (fun i ↦ Module.finrank F ↥(V i ⊓ (H₀.map φ.toLinearMap).restrictScalars F))
        (fun _ ↦ rfl)]
      exact Finset.sum_congr rfl fun i _ ↦ (finrank_inter_hyperplane_eq_of_system_eq (hφ i) H₀).symm
    rw [hsum]; exact hd₀
  · intro H hH
    let H' := H.map φ.symm.toLinearMap
    have hH' : Module.finrank E H' + 1 = k := by rwa [φ.symm.finrank_map_eq]
    have hH'_map : H'.map φ.toLinearMap = H := by
      ext x; simp [H']
    have hsum : ∑ i : Fin t, Module.finrank F ↥(V i ⊓ H.restrictScalars F) =
        ∑ i : Fin t, Module.finrank F ↥(U i ⊓ H'.restrictScalars F) := by
      rw [← Fintype.sum_equiv σ (fun i ↦ Module.finrank F ↥(V (σ i) ⊓ H.restrictScalars F))
        (fun i ↦ Module.finrank F ↥(V i ⊓ H.restrictScalars F)) (fun _ ↦ rfl)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hH'_map]
      exact (finrank_inter_hyperplane_eq_of_system_eq (hφ i) H').symm
    rw [hsum]; exact hmaxU H' hH'

end Systems

/-! ### 3. One-to-one correspondence `Ψ` and `Phi` (Theorem 3.7) and Corollaries 3.8 & 3.10 -/

section Correspondence

/-- Construct the subspace tuple
$\mathcal{U} = (\mathrm{colsp}_F(G_1), \dots, \mathrm{colsp}_F(G_t))$
from a block generator matrix $G = (G_1 \mid \dots \mid G_t)$. -/
def systemOfGeneratorMatrix (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {k t : ℕ} {n : Fin t → ℕ} (G : (i : Fin t) → Matrix (Fin k) (Fin (n i)) E) :
    (i : Fin t) → Submodule F (Fin k → E) :=
  fun i ↦ genBlockSubspace F (G i)

/-- Construct the block generator matrix $G = (G_1 \mid \dots \mid G_t)$ whose $i$-th block columns
are a chosen $F$-basis $b_i$ of $\mathcal{U}_i$. -/
noncomputable def genMatOfSystemBasis {F E : Type*} [Field F] [Field E] [Algebra F E]
    {k t : ℕ} {n : Fin t → ℕ} (U : (i : Fin t) → Submodule F (Fin k → E))
    (b : (i : Fin t) → Module.Basis (Fin (n i)) F (U i)) :
    (i : Fin t) → Matrix (Fin k) (Fin (n i)) E :=
  fun i ↦ Matrix.of fun r j ↦ (b i j).1 r

/-- Construct the vector sum-rank code generated by the rows of `genMatOfSystemBasis U b`. -/
noncomputable def codeOfSystemBasis {F E : Type*} [Field F] [Field E] [Algebra F E]
    {k t : ℕ} {n : Fin t → ℕ} (U : (i : Fin t) → Submodule F (Fin k → E))
    (b : (i : Fin t) → Module.Basis (Fin (n i)) F (U i)) :
    Submodule E (VecSumRank E n) :=
  Submodule.span E (Set.range fun r : Fin k ↦ fun i : Fin t ↦ fun j : Fin (n i) ↦ (b i j).1 r)

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

theorem systemOfGeneratorMatrix_apply {k t : ℕ} {n : Fin t → ℕ}
    (G : (i : Fin t) → Matrix (Fin k) (Fin (n i)) E) (i : Fin t) :
    systemOfGeneratorMatrix F G i = genBlockSubspace F (G i) := rfl

@[simp] theorem genMatOfSystemBasis_apply {k t : ℕ} {n : Fin t → ℕ}
    (U : (i : Fin t) → Submodule F (Fin k → E))
    (b : (i : Fin t) → Module.Basis (Fin (n i)) F (U i))
    (i : Fin t) (r : Fin k) (j : Fin (n i)) :
    genMatOfSystemBasis U b i r j = (b i j).1 r := rfl

theorem codeOfSystemBasis_def {k t : ℕ} {n : Fin t → ℕ}
    (U : (i : Fin t) → Submodule F (Fin k → E))
    (b : (i : Fin t) → Module.Basis (Fin (n i)) F (U i)) :
    codeOfSystemBasis U b =
      Submodule.span E
        (Set.range fun r : Fin k ↦ fun i : Fin t ↦ fun j : Fin (n i) ↦ (b i j).1 r) :=
  rfl

private theorem vecMulLinear_injective_of_isGeneratorMatrix {k t : ℕ} {n : Fin t → ℕ}
    {C : Submodule E (VecSumRank E n)} (hk : Module.finrank E C = k)
    {G : (i : Fin t) → Matrix (Fin k) (Fin (n i)) E}
    (hG : (flatCode C).IsGeneratorMatrix (blockMatrix G)) :
    Function.Injective (blockMatrix G).vecMulLinear := by
  have hrange : LinearMap.range (blockMatrix G).vecMulLinear = flatCode C := by
    rw [← (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp hG]
    ext y
    simp [LinearMap.mem_range, Matrix.mem_generatedBy_iff]
  have hdim := (blockMatrix G).vecMulLinear.finrank_range_add_finrank_ker
  rw [hrange, finrank_flatCode, hk, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

private theorem mulVec_blockMatrix_apply_local_eq_zero_iff_orthHyperplane {k t : ℕ} {n : Fin t → ℕ}
    (G : (i : Fin t) → Matrix (Fin k) (Fin (n i)) E) (v : Fin k → E) :
    v ᵥ* blockMatrix G = 0 ↔
      (⨆ i : Fin t, Submodule.span E
        (genBlockSubspace F (G i) : Set (Fin k → E))) ≤ TauCeti.orthHyperplane v := by
  rw [iSup_le_iff]
  simp only [Submodule.span_le, genBlockSubspace_def, Set.subset_def, SetLike.mem_coe,
    TauCeti.mem_orthHyperplane]
  constructor
  · intro hv i u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      have h0 := congrFun hv ⟨i, j⟩
      simpa [vecMul, dotProduct, blockMatrix_apply_local, Matrix.col_apply] using h0
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul a x _ hx => rw [dotProduct_smul, Algebra.smul_def, hx, mul_zero]
  · intro h
    ext ⟨i, j⟩
    have hj := h i (G i |>.col j) (Submodule.subset_span (Set.mem_range_self j))
    simpa [vecMul, dotProduct, blockMatrix_apply_local, Matrix.col_apply] using hj

private theorem exists_hyperplane_ge_of_ne_top {k : ℕ} {S : Submodule E (Fin k → E)}
    (hS : S ≠ ⊤) : ∃ H : Submodule E (Fin k → E), S ≤ H ∧ Module.finrank E H + 1 = k := by
  have hk1 : 1 ≤ k := by
    by_contra hk0; push Not at hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    apply hS; ext x
    simp only [Submodule.mem_top, iff_true]
    have hx : x = 0 := Subsingleton.elim x 0
    rw [hx]; exact S.zero_mem
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl S
  have hKne : K ≠ ⊥ := fun hbot ↦ hS (by
    have htop := hK.sup_eq_top
    rwa [hbot, sup_bot_eq] at htop)
  obtain ⟨x, hxK, hx0⟩ := K.ne_bot_iff.mp hKne
  have hxS : x ∉ S := fun hxS ↦ hx0 (Submodule.disjoint_def.mp hK.disjoint x hxS hxK)
  have hsupp : Submodule.span E {x} ⊓ S = ⊥ := by
    rw [eq_bot_iff]; intro y ⟨hyx, hyS⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hyx
    by_cases hc : c = 0
    · simp [hc]
    · exfalso; apply hxS
      have h1 := S.smul_mem c⁻¹ hyS
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1
  let W := S ⊔ Submodule.span E {x}
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl W
  refine ⟨S ⊔ C, le_sup_left, ?_⟩
  have hsum1 := Submodule.finrank_sup_add_finrank_inf_eq W C
  rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, add_zero,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hsum1
  have hsum2 := Submodule.finrank_sup_add_finrank_inf_eq S (Submodule.span E {x})
  rw [inf_comm, hsupp, finrank_bot, add_zero, finrank_span_singleton hx0] at hsum2
  have hdisj_SC : Disjoint S C :=
    disjoint_iff.mpr (le_bot_iff.mp (hC.inf_eq_bot ▸ inf_le_inf_right C le_sup_left))
  have hsum3 := Submodule.finrank_sup_add_finrank_inf_eq S C
  rw [disjoint_iff.mp hdisj_SC, finrank_bot, add_zero] at hsum3
  linarith

/-- Forward direction of **Theorem 3.7 (`thm:1-1corr`)**: any generator matrix of a nondegenerate
$[\mathbf{n}, k, d]_{E/F}$ code defines an $[\mathbf{n}, k, d]_{E/F}$ system. -/
theorem isSumRankSystem_systemOfGeneratorMatrix {k t : ℕ} {n : Fin t → ℕ}
    {C : Submodule E (VecSumRank E n)} (hnd : IsVecSumRankNondegenerate F C)
    (hk : Module.finrank E C = k) (hk1 : 1 ≤ k)
    (G : (i : Fin t) → Matrix (Fin k) (Fin (n i)) E)
    (hG : (flatCode C).IsGeneratorMatrix (blockMatrix G)) :
    IsSumRankSystem F E n k (vecCodeMinDist F C) (systemOfGeneratorMatrix F G) := by
  have hli := (isVecSumRankNondegenerate_iff_forall_generatorMatrix_linearIndependent
    (F := F) C).mp hnd G hG
  have hspan_top :
      (⨆ i : Fin t, Submodule.span E
        (genBlockSubspace F (G i) : Set (Fin k → E))) = ⊤ := by
    by_contra hne
    obtain ⟨H, hH_le, hH_fin⟩ := exists_hyperplane_ge_of_ne_top hne
    obtain ⟨v, hv0, hvH⟩ := TauCeti.exists_orthHyperplane_eq hH_fin
    have hmul0 : v ᵥ* blockMatrix G = 0 :=
      (mulVec_blockMatrix_apply_local_eq_zero_iff_orthHyperplane (F := F) G v).mpr (hvH ▸ hH_le)
    have hrow_inj := vecMulLinear_injective_of_isGeneratorMatrix hk hG
    exact hv0 (hrow_inj (by simpa [Matrix.vecMulLinear_apply] using hmul0))
  have hle_sum (H : Submodule E (Fin k → E)) :
      ∑ i : Fin t, Module.finrank F
        ↥(genBlockSubspace F (G i) ⊓ H.restrictScalars F) ≤ ∑ i : Fin t, n i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have : Module.Finite F ↥(genBlockSubspace F (G i)) :=
      Module.Finite.span_of_finite F (Set.finite_range _)
    exact (Submodule.finrank_mono inf_le_left).trans_eq (finrank_genBlockSubspace_eq (hli i))
  have hCne : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hk; omega
  obtain ⟨c₀, hc₀, hc₀0, hwt₀⟩ := exists_vecSumRankWeight_eq_vecCodeMinDist (F := F) hCne
  have hc₀_gen : vecFlatEquiv c₀ ∈ (blockMatrix G).generatedBy := by
    rw [(TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp hG]
    exact mem_flatCode_iff.mpr (by simpa using hc₀)
  obtain ⟨v₀, hv₀_eq⟩ := Matrix.mem_generatedBy_iff.mp hc₀_gen
  have hv₀0 : v₀ ≠ 0 := fun h0 ↦ hc₀0 (by
    apply vecFlatEquiv.injective; rw [map_zero, ← hv₀_eq, h0, Matrix.zero_vecMul])
  refine ⟨hk1, fun i ↦ finrank_genBlockSubspace_eq (hli i), hspan_top, ?_, ?_⟩
  · refine ⟨TauCeti.orthHyperplane v₀, TauCeti.finrank_orthHyperplane_add_one hv₀0, ?_⟩
    have hw := vecSumRankWeight_mulVec_eq_sub_sum_finrank hnd G hG v₀
    have hc₀_eq : vecFlatEquiv.symm (v₀ ᵥ* blockMatrix G) = c₀ := by
      rw [hv₀_eq, LinearEquiv.symm_apply_apply]
    rw [hc₀_eq, hwt₀] at hw
    have hle₀ := hle_sum (TauCeti.orthHyperplane v₀)
    have hsum_eq : (∑ i : Fin t, Module.finrank F
        ↥(systemOfGeneratorMatrix F G i ⊓ (TauCeti.orthHyperplane v₀).restrictScalars F)) =
        ∑ i : Fin t, Module.finrank F
          ↥(genBlockSubspace F (G i) ⊓ (TauCeti.orthHyperplane v₀).restrictScalars F) := rfl
    rw [hsum_eq]; omega
  · intro H hH
    obtain ⟨v, hv0, rfl⟩ := TauCeti.exists_orthHyperplane_eq hH
    have hmul_ne : v ᵥ* blockMatrix G ≠ 0 := fun h0 ↦ hv0 (by
      have hle := (mulVec_blockMatrix_apply_local_eq_zero_iff_orthHyperplane (F := F) G v).mp h0
      rw [hspan_top, top_le_iff] at hle
      have hfin : Module.finrank E ↥(TauCeti.orthHyperplane v) = Module.finrank E (Fin k → E) := by
        rw [← finrank_top E (Fin k → E), ← hle]
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hfin
      have horth := TauCeti.finrank_orthHyperplane_add_one hv0
      omega)
    have hxC : vecFlatEquiv.symm (v ᵥ* blockMatrix G) ∈ C := by
      rw [← mem_flatCode_iff,
        ← (TauCeti.LinearCode.isGeneratorMatrix_def (flatCode C) (blockMatrix G)).mp hG]
      exact Matrix.mem_generatedBy_iff.mpr ⟨v, rfl⟩
    have hx0 : vecFlatEquiv.symm (v ᵥ* blockMatrix G) ≠ 0 := fun h0 ↦
      hmul_ne (by simpa using congrArg vecFlatEquiv h0)
    have hmin := vecCodeMinDist_le (F := F) hxC hx0
    rw [vecSumRankWeight_mulVec_eq_sub_sum_finrank hnd G hG v] at hmin
    have hlev := hle_sum (TauCeti.orthHyperplane v)
    have hsum_eq : (∑ i : Fin t, Module.finrank F
        ↥(systemOfGeneratorMatrix F G i ⊓ (TauCeti.orthHyperplane v).restrictScalars F)) =
        ∑ i : Fin t, Module.finrank F
          ↥(genBlockSubspace F (G i) ⊓ (TauCeti.orthHyperplane v).restrictScalars F) := rfl
    rw [hsum_eq]; omega

theorem isVecSumRankNondegenerate_of_generatorMatrix_col_linearIndependent
    {k t : ℕ} {n : Fin t → ℕ} {C : Submodule E (VecSumRank E n)}
    (G : (i : Fin t) → Matrix (Fin k) (Fin (n i)) E)
    (hG : (flatCode C).IsGeneratorMatrix (blockMatrix G))
    (hli : ∀ i : Fin t, LinearIndependent F (G i).col) :
    IsVecSumRankNondegenerate F C := by
  rw [isVecSumRankNondegenerate_iff_forall_blockAct_isFullLength]
  intro A; rw [TauCeti.LinearCode.isFullLength_iff]; rintro ⟨i, j⟩
  by_contra hzero; push Not at hzero
  have hdep : ∑ s : Fin (n i), (A i).1 s j • (G i).col s = 0 := by
    ext r
    have hrow_mem : (blockMatrix G).row r ∈ flatCode C :=
      SetLike.ext_iff.mp ((TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp hG)
        ((blockMatrix G).row r) |>.mp (Matrix.row_mem_generatedBy (blockMatrix G) r)
    have h0 := hzero (vecFlatEquiv (sumRankBlockAct A (vecFlatEquiv.symm ((blockMatrix G).row r))))
      (by rw [mem_flatCode_iff, LinearEquiv.symm_apply_apply]
          exact Submodule.mem_map_of_mem (mem_flatCode_iff.mp hrow_mem))
    simpa [vecFlatEquiv_apply, sumRankBlockAct_apply, vecMul, dotProduct, Algebra.smul_def,
      Finset.sum_apply, Pi.smul_apply, mul_comm, blockMatrix_apply_local] using h0
  have hcol0 : (A i).1.col j = 0 :=
    funext ((Fintype.linearIndependent_iff.mp (hli i)) (fun s ↦ (A i).1 s j) hdep)
  have he0 : Pi.single j (1 : F) = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr (A i).isUnit)
    (by rw [Matrix.mulVec_single_one, hcol0, Matrix.mulVec_zero])
  have h1 : (1 : F) = 0 := by simpa using congrFun he0 j
  exact one_ne_zero h1

/-- **Corollary 3.8 (`cor:duality_supports_sections`)**: for every generator matrix $G$ of a
nondegenerate code $C$ with associated system $\mathcal{U}$ and every $v \in E^k$, the hyperplane
section $\chi_{\mathcal{U}}(v^\perp)$ is the image under $\psi_G$ of
$\mathrm{supp}_{\mathbf{n}}(v G)^\perp$. -/
theorem systemSection_orthHyperplane_eq_map_dual {k t : ℕ} {n : Fin t → ℕ}
    (G : (i : Fin t) → Matrix (Fin k) (Fin (n i)) E) (v : Fin k → E) (i : Fin t) :
    systemSection (systemOfGeneratorMatrix F G) (TauCeti.orthHyperplane v) i =
      (vecBlockSupport F ((vecFlatEquiv.symm (v ᵥ* blockMatrix G)) i)).euclideanDual.map
        (psiBlock F (G i)) := by
  have hblock : (vecFlatEquiv.symm (v ᵥ* blockMatrix G)) i = v ᵥ* G i :=
    funext fun j ↦ by simp [vecMul, dotProduct]
  rw [hblock, ← preimage_psiBlock_inter_orthHyperplane, Submodule.map_comap_eq,
    range_psiBlock, systemSection_apply, systemOfGeneratorMatrix_apply]
  exact (inf_of_le_right inf_le_left).symm

/-- **Corollary 3.10 (`teo:designMSRD`)**: a nondegenerate $[\mathbf{n}, k, d]_{E/F}$ code $C$
($k \ge 1$) with associated system $\mathcal{U}$ is MSRD if and only if
$\sum_{i=1}^t \dim_F(\mathcal{U}_i \cap \mathcal{H}) \le k - 1$ for every $E$-hyperplane
$\mathcal{H} \le E^k$. -/
theorem isMSRD_iff_forall_hyperplane_sum_finrank_le {k t : ℕ} {n : Fin t → ℕ}
    {C : Submodule E (VecSumRank E n)}
    (hk : Module.finrank E C = k) (hk1 : 1 ≤ k)
    {U : (i : Fin t) → Submodule F (Fin k → E)}
    (hU : IsSumRankSystem F E n k (vecCodeMinDist F C) U) :
    IsMSRD F C ↔
      ∀ H : Submodule E (Fin k → E), Module.finrank E H + 1 = k →
        ∑ i : Fin t, Module.finrank F ↥(U i ⊓ H.restrictScalars F) ≤ k - 1 := by
  obtain ⟨_, _, _, ⟨H₀, hH₀, hd₀⟩, hmax⟩ := hU
  have hsing := singleton_bound_sumRank (F := F) (C := C) (hk.symm ▸ hk1)
  rw [hk] at hsing
  have hCne : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hk; omega
  obtain ⟨c₀, _, hc₀0, hwt₀⟩ := exists_vecSumRankWeight_eq_vecCodeMinDist (F := F) hCne
  have hd1 : 1 ≤ vecCodeMinDist F C := by
    rw [← hwt₀]
    exact Nat.pos_of_ne_zero fun h0 ↦ hc₀0 (vecSumRankWeight_eq_zero_iff.mp h0)
  rw [isMSRD_def (F := F) C, hk]
  refine ⟨fun ⟨_, hd_eq⟩ H hH ↦ ?_, fun hall ↦ ⟨hk1, ?_⟩⟩
  · have hm := hmax H hH
    omega
  · have hm₀ := hall H₀ hH₀
    omega

/-- Subtype of nondegenerate $[\mathbf{n}, k, d]_{E/F}$ vector sum-rank codes. -/
structure NondegenerateCode {t : ℕ} (n : Fin t → ℕ) (k d : ℕ) where
  /-- The underlying $E$-linear vector sum-rank code $C \le \mathrm{VecSumRank}\,E\,n$. -/
  code : Submodule E (VecSumRank E n)
  /-- Sum-rank nondegeneracy of `code` over $F$. -/
  nondegenerate : IsVecSumRankNondegenerate F code
  /-- Dimension $\dim_E(C) = k$. -/
  finrank_eq : Module.finrank E code = k
  /-- Minimum sum-rank distance $d_F(C) = d$. -/
  minDist_eq : vecCodeMinDist F code = d

/-- Subtype of $[\mathbf{n}, k, d]_{E/F}$ systems. -/
structure SumRankSystem {t : ℕ} (n : Fin t → ℕ) (k d : ℕ) where
  /-- Ordered tuple $(\mathcal{U}_1, \dots, \mathcal{U}_t)$ of $F$-subspaces of $E^k$. -/
  subspaces : (i : Fin t) → Submodule F (Fin k → E)
  /-- Proof that `subspaces` forms an $[\mathbf{n}, k, d]_{E/F}$ system. -/
  isSystem : IsSumRankSystem F E n k d subspaces

/-- Setoid of sum-rank equivalence on nondegenerate $[\mathbf{n}, k, d]_{E/F}$ codes. -/
def codeSetoid {t : ℕ} (n : Fin t → ℕ) (k d : ℕ) :
    Setoid (NondegenerateCode (F := F) (E := E) n k d) where
  r C₁ C₂ := AreSumRankEquivalent F C₁.code C₂.code
  iseqv := ⟨fun C ↦ AreSumRankEquivalent.refl C.code, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Setoid of system equivalence on $[\mathbf{n}, k, d]_{E/F}$ systems. -/
def systemSetoid {t : ℕ} (n : Fin t → ℕ) (k d : ℕ) :
    Setoid (SumRankSystem (F := F) (E := E) n k d) where
  r U₁ U₂ := AreEquivalentSystems F E U₁.subspaces U₂.subspaces
  iseqv := ⟨fun U ↦ AreEquivalentSystems.refl U.subspaces, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
end Correspondence
end Papers.arxiv_2112_04989

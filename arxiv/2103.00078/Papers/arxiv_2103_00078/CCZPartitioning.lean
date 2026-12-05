module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne Canteaut, Alain Couvreur, Léo Perrin,
   "Recovering or Testing Extended-Affine Equivalence", arXiv:2103.00078,
   https://arxiv.org/abs/2103.00078. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_00078.DegreeAndPolarization
public import Papers.arxiv_2103_00078.SpectralInvariants

/-!
# CCZ-to-EA Partitioning and Permutation Construction via Walsh Zeroes

Formalizes the theoretical CCZ-to-EA partitioning framework, two-step bucket partitioning
correctness, complementary-subspace permutation constructions, and cardinality bounds from
Sections 4.1–4.4 of `arXiv:2103.00078` (`ArXiv_final_2.tex`),
together with a counterexample and repair for the transpose/inverse prose discrepancy in
Sections 4.3–4.4.

## Main declarations

* `Papers.arxiv_2103_00078.prodTranspose_prodTranspose`,
  `Papers.arxiv_2103_00078.prodTransposeEquiv_prodTransposeEquiv`: involution property of the
  product-space transpose `(·)ᵀ` on $\mathbb{F}_2^n \times \mathbb{F}_2^m$.
* `Papers.arxiv_2103_00078.cczImageFun`, `Papers.arxiv_2103_00078.graphSet_cczImageFun`,
  `Papers.arxiv_2103_00078.eq_cczImageFun_of_graphSet_eq`,
  `Papers.arxiv_2103_00078.cczImageFun_isCCZEquiv`: the CCZ-equivalent function induced by
  an admissible affine permutation $\mathcal{A}$ of $\mathbb{F}_2^n \times \mathbb{F}_2^m$.
* `Papers.arxiv_2103_00078.not_isExtendedAffineEquiv_of_invariant_ne`,
  `Papers.arxiv_2103_00078.twoStepEAPartition_iff`: correctness of two-step EA-partitioning by an
  EA-invariant bucket label and false-negative-free EA-recovery inside buckets.
* `Papers.arxiv_2103_00078.exists_linearEquiv_prodTranspose_map_inputSubspace_eq`,
  `Papers.arxiv_2103_00078.isExtendedAffineEquiv_of_map_inputSubspace_eq`,
  `Papers.arxiv_2103_00078.card_le_card_walshZeroSubspaces_of_pairwise_not_ea`,
  `Papers.arxiv_2103_00078.exists_ccz_rep_family_of_walshZeroSubspaces`,
  `Papers.arxiv_2103_00078.card_image_thicknessSpectrum_le_of_ccz`,
  `Papers.arxiv_2103_00078.eaPartition_bounds_of_maximal`: realization of every
  $n$-dimensional subspace $V \subseteq \mathcal{Z}_F$ by an admissible linear permutation,
  EA-equivalence of images sharing the same subspace $\mathcal{A}_0^T(\mathcal{V})$, upper bound
  `#(walshZeroSubspaces F)` on pairwise EA-inequivalent CCZ-equivalent functions, and
  thickness-spectrum lower bound on maximal pairwise EA-inequivalent sets.
* `Papers.arxiv_2103_00078.bijective_cczImageFun_of_isCompl`,
  `Papers.arxiv_2103_00078.bijective_cczImageFun_of_isCompl_map_eq`,
  `Papers.arxiv_2103_00078.isCompl_of_map_inputSubspace_outputSubspace`,
  `Papers.arxiv_2103_00078.exists_linearEquiv_isCompl_perm`,
  `Papers.arxiv_2103_00078.exists_isCompl_walshZeroSubspaces_of_bijective`: characterization and
  construction of CCZ-equivalent permutations from complementary pairs
  $U, V \in \mathrm{walshZeroSubspaces}(F)$.
* `Papers.arxiv_2103_00078.not_forall_compl_walshZeroSubspaces_transpose_admissible`: explicit
  $n = 3$ quadratic APN permutation counterexample disproving the Section 4.3–4.4 prose claim
  that applying $L^T$ (when $L(U) = \mathcal{V}$, $L(V) = \mathcal{V}^\perp$) or $\mathcal{L}$
  (when $\mathcal{L}(\mathcal{V}) = U$) to $\Gamma_F$ always yields a function graph, while
  verifying that $(L^T)^{-1} = (L^{-1})^T$ yields a permutation.

## Source correspondence

From `ArXiv_final_2.tex`:

* `` (Section 4.1, lines 2255–2268): two-step EA-partitioning
  correctness.
* Section 4.2 (lines 2609–2639): subspace-to-admissible-map realization and same-subspace
  EA-equivalence.
* Section 4.3 (``, lines 2640–2768): upper bound
  `#(walshZeroSubspaces F)` on EA-classes in a CCZ-class, complementary-subspace construction of
  CCZ-equivalent permutations, and converse.
* Section 4.4 (``, lines 2921–2945): thickness-spectrum lower bound on the number
  of EA-classes in a CCZ-class.

## Formalization notes

* Section 4.3 (lines 2709–2714 and 2757–2760) of `arXiv:2103.00078` states that given
  complementary $n$-dimensional subspaces $U, V \subseteq \mathcal{Z}_F$ and a linear permutation
  $L$ with $L(U) = \mathcal{V}$ and $L(V) = \mathcal{V}^\perp$, applying $L^T$ to $\Gamma_F$
  yields the graph of a permutation $G$. Because admissibility of $L^T$ requires
  $(L^T)^T(\mathcal{V}) = L(\mathcal{V}) \subseteq \mathcal{Z}_F$ rather than
  $L^{-1}(\mathcal{V}) = U \subseteq \mathcal{Z}_F$, $L^T(\Gamma_F)$ need not be the graph of
  a function; the valid map is $(L^T)^{-1} = (L^{-1})^T$. Similarly, Section 4.4 (lines 2933–2937)
  writes $\mathcal{L}(\mathcal{V}) = V_i$ and $\Gamma_G = \mathcal{L}(\Gamma_F)$ instead of
  $\Gamma_G = \mathcal{L}^T(\Gamma_F)$. Both prose discrepancies are witnessed on the $3$-bit
  quadratic APN permutation $x \mapsto x^3$ over $\mathbb{F}_8$ in
  `Papers.arxiv_2103_00078.not_forall_compl_walshZeroSubspaces_transpose_admissible`, alongside
  the valid constructions `Papers.arxiv_2103_00078.bijective_cczImageFun_of_isCompl` and
  `Papers.arxiv_2103_00078.exists_linearEquiv_isCompl_perm`. Note also that in
  `Papers.arxiv_2103_00078.bijective_cczImageFun_of_isCompl`, `IsCompl U V` follows
  automatically from the linear-automorphism hypotheses and is omitted as redundant (while
  genuinely assumed and used in `Papers.arxiv_2103_00078.exists_linearEquiv_isCompl_perm`).
-/

@[expose] public section

namespace Papers.arxiv_2103_00078

open Finset BooleanFunction
open scoped BigOperators

section LinearTransposeAndCCZImage

private lemma add_self_zmod2 {α : Type*} [AddCommGroup α] [Module (ZMod 2) α] (x : α) :
    x + x = 0 := by
  have h : ((1 : ZMod 2) + 1) • x = 0 := by
    rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
  simpa [add_smul] using h

private lemma prodDot_comm {n m : ℕ} (p q : (Fin n → ZMod 2) × (Fin m → ZMod 2)) :
    prodDot p q = prodDot q p := by
  rw [prodDot_def, prodDot_def, dotProduct_comm p.1 q.1, dotProduct_comm p.2 q.2]

/-- The product-space transpose `prodTranspose` is an involution on linear endomorphisms of
$\mathbb{F}_2^n \times \mathbb{F}_2^m$. -/
@[simp]
lemma prodTranspose_prodTranspose {n m : ℕ}
    (L : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) →ₗ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2))) :
    prodTranspose (prodTranspose L) = L := by
  refine LinearMap.ext fun p ↦ Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · have h1 : (prodTranspose (prodTranspose L) p).1 i =
        prodDot p (prodTranspose L (Pi.single i 1, 0)) := by
      rw [prodTranspose_apply]
    have h2 : prodDot p (prodTranspose L (Pi.single i 1, 0)) =
        prodDot (Pi.single i 1, 0) (L p) := by
      rw [prodDot_comm, ← prodDot_left_prodTranspose, prodDot_comm]
    have h3 : prodDot (Pi.single i (1 : ZMod 2), (0 : Fin m → ZMod 2)) (L p) = (L p).1 i := by
      rw [prodDot_def, zero_dotProduct, add_zero, single_one_dotProduct]
    exact h1.trans (h2.trans h3)
  · have h1 : (prodTranspose (prodTranspose L) p).2 j =
        prodDot p (prodTranspose L (0, Pi.single j 1)) := by
      rw [prodTranspose_apply]
    have h2 : prodDot p (prodTranspose L (0, Pi.single j 1)) =
        prodDot (0, Pi.single j 1) (L p) := by
      rw [prodDot_comm, ← prodDot_left_prodTranspose, prodDot_comm]
    have h3 : prodDot ((0 : Fin n → ZMod 2), Pi.single j (1 : ZMod 2)) (L p) = (L p).2 j := by
      rw [prodDot_def, zero_dotProduct, zero_add, single_one_dotProduct]
    exact h1.trans (h2.trans h3)

/-- The product-space transpose `prodTransposeEquiv` is an involution on linear automorphisms of
$\mathbb{F}_2^n \times \mathbb{F}_2^m$. -/
@[simp]
lemma prodTransposeEquiv_prodTransposeEquiv {n m : ℕ}
    (L : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ₗ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2))) :
    prodTransposeEquiv (prodTransposeEquiv L) = L := by
  refine LinearEquiv.ext fun p ↦ ?_
  rw [prodTransposeEquiv_apply]
  have hcoe : (prodTransposeEquiv L).toLinearMap = prodTranspose L.toLinearMap :=
    LinearMap.ext fun q ↦ prodTransposeEquiv_apply L q
  rw [hcoe, prodTranspose_prodTranspose]
  rfl

/-- Taking the inverse commutes with `prodTransposeEquiv`. -/
lemma prodTransposeEquiv_symm {n m : ℕ}
    (L : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ₗ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2))) :
    (prodTransposeEquiv L).symm = prodTransposeEquiv L.symm := by
  refine LinearEquiv.ext fun p ↦ ?_
  rw [LinearEquiv.symm_apply_eq, prodTransposeEquiv_apply, prodTransposeEquiv_apply]
  change p = ((prodTranspose L.toLinearMap).comp (prodTranspose L.symm.toLinearMap)) p
  rw [← prodTranspose_comp, LinearEquiv.symm_comp, prodTranspose_id, LinearMap.id_apply]

/-- Reversal law for `prodTransposeEquiv` under composition of linear automorphisms. -/
lemma prodTransposeEquiv_trans {n m : ℕ}
    (L₁ L₂ : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ₗ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2))) :
    prodTransposeEquiv (L₁.trans L₂) =
      (prodTransposeEquiv L₂).trans (prodTransposeEquiv L₁) := by
  refine LinearEquiv.ext fun p ↦ ?_
  rw [LinearEquiv.trans_apply, prodTransposeEquiv_apply, prodTransposeEquiv_apply,
    prodTransposeEquiv_apply]
  have hcomp : (L₁.trans L₂).toLinearMap = L₂.toLinearMap.comp L₁.toLinearMap := rfl
  rw [hcomp, prodTranspose_comp, LinearMap.comp_apply]

/-- The vectorial Boolean function $G : \mathbb{F}_2^n \to \mathbb{F}_2^m$ whose graph equals
$\mathcal{A}(\Gamma_F)$ for an admissible affine permutation $\mathcal{A}$ of
$\mathbb{F}_2^n \times \mathbb{F}_2^m$. -/
noncomputable def cczImageFun {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (𝒜 : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ᵃ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2)))
    (h𝒜 : IsAdmissibleAffine F 𝒜) : (Fin n → ZMod 2) → (Fin m → ZMod 2) :=
  Classical.choose ((isAdmissibleAffine_def F 𝒜).mp h𝒜)

/-- The graph of `cczImageFun F 𝒜 h𝒜` equals $\mathcal{A}(\Gamma_F)$. -/
theorem graphSet_cczImageFun {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (𝒜 : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ᵃ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2)))
    (h𝒜 : IsAdmissibleAffine F 𝒜) :
    𝒜 '' graphSet F = graphSet (cczImageFun F 𝒜 h𝒜) :=
  Classical.choose_spec ((isAdmissibleAffine_def F 𝒜).mp h𝒜)

/-- Uniqueness of the function determined by an admissible affine image of $\Gamma_F$. -/
theorem eq_cczImageFun_of_graphSet_eq {n m : ℕ} {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    {𝒜 : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ᵃ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2))}
    (h𝒜 : IsAdmissibleAffine F 𝒜) (hG : 𝒜 '' graphSet F = graphSet G) :
    G = cczImageFun F 𝒜 h𝒜 := by
  have hgr : graphSet G = graphSet (cczImageFun F 𝒜 h𝒜) :=
    hG.symm.trans (graphSet_cczImageFun F 𝒜 h𝒜)
  ext x i
  have hx : (x, G x) ∈ graphSet (cczImageFun F 𝒜 h𝒜) := by
    rw [← hgr]
    exact (mem_graphSet_iff G (x, G x)).mpr rfl
  exact congrFun ((mem_graphSet_iff (cczImageFun F 𝒜 h𝒜) (x, G x)).mp hx).symm i

/-- Every admissible affine permutation produces a CCZ-equivalent function `cczImageFun`. -/
theorem cczImageFun_isCCZEquiv {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (𝒜 : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ᵃ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2)))
    (h𝒜 : IsAdmissibleAffine F 𝒜) :
    IsCCZEquiv F (cczImageFun F 𝒜 h𝒜) :=
  (isCCZEquiv_def F (cczImageFun F 𝒜 h𝒜)).mpr ⟨𝒜, graphSet_cczImageFun F 𝒜 h𝒜⟩

end LinearTransposeAndCCZImage

section TwoStepEAPartitioning

/-- Bucket separation for EA-invariants: if `inv` is invariant under EA-equivalence and takes
distinct values on $F$ and $G$, then $F$ and $G$ cannot be EA-equivalent. -/
theorem not_isExtendedAffineEquiv_of_invariant_ne {n m : ℕ} {β : Type*}
    (inv : ((Fin n → ZMod 2) → (Fin m → ZMod 2)) → β)
    (hinv : ∀ {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)},
      IsExtendedAffineEquiv F G → inv F = inv G)
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hne : inv F ≠ inv G) :
    ¬ IsExtendedAffineEquiv F G :=
  fun h ↦ hne (hinv h)

/-- Correctness of the two-step EA-partitioning procedure: given an EA-invariant bucket label
`inv` and a pairwise recovery predicate `eaTest` that is sound and false-negative-free within each
bucket, two functions are grouped together if and only if they are EA-equivalent. -/
theorem twoStepEAPartition_iff {n m : ℕ} {β : Type*}
    (inv : ((Fin n → ZMod 2) → (Fin m → ZMod 2)) → β)
    (hinv : ∀ {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)},
      IsExtendedAffineEquiv F G → inv F = inv G)
    (eaTest : ((Fin n → ZMod 2) → (Fin m → ZMod 2)) →
      ((Fin n → ZMod 2) → (Fin m → ZMod 2)) → Prop)
    (hsound : ∀ {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)},
      inv F = inv G → eaTest F G → IsExtendedAffineEquiv F G)
    (hcomplete : ∀ {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)},
      inv F = inv G → IsExtendedAffineEquiv F G → eaTest F G)
    (F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    (inv F = inv G ∧ eaTest F G) ↔ IsExtendedAffineEquiv F G :=
  ⟨fun ⟨hb, ht⟩ ↦ hsound hb ht, fun h ↦ ⟨hinv h, hcomplete (hinv h) h⟩⟩

end TwoStepEAPartitioning

section SubspaceRealizationAndEAEquivalence

private noncomputable def linearEquivOfIsCompl {n m : ℕ}
    {U₁ U₂ V₁ V₂ : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin m → ZMod 2))}
    (hU : IsCompl U₁ U₂) (hV : IsCompl V₁ V₂)
    (e₁ : U₁ ≃ₗ[ZMod 2] V₁) (e₂ : U₂ ≃ₗ[ZMod 2] V₂) :
    ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ₗ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2)) :=
  ((Submodule.prodEquivOfIsCompl U₁ U₂ hU).symm.trans (e₁.prodCongr e₂)).trans
    (Submodule.prodEquivOfIsCompl V₁ V₂ hV)

private lemma map_left_linearEquivOfIsCompl {n m : ℕ}
    {U₁ U₂ V₁ V₂ : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin m → ZMod 2))}
    (hU : IsCompl U₁ U₂) (hV : IsCompl V₁ V₂)
    (e₁ : U₁ ≃ₗ[ZMod 2] V₁) (e₂ : U₂ ≃ₗ[ZMod 2] V₂) :
    U₁.map (linearEquivOfIsCompl hU hV e₁ e₂ :
      ((Fin n → ZMod 2) × (Fin m → ZMod 2)) →ₗ[ZMod 2]
        ((Fin n → ZMod 2) × (Fin m → ZMod 2))) = V₁ := by
  ext w
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    let u₁ : U₁ := ⟨u, hu⟩
    have hu' : (Submodule.prodEquivOfIsCompl U₁ U₂ hU).symm (u₁ : _) = (u₁, 0) :=
      Submodule.prodEquivOfIsCompl_symm_apply_left U₁ U₂ hU u₁
    change (Submodule.prodEquivOfIsCompl V₁ V₂ hV
      ((e₁.prodCongr e₂) ((Submodule.prodEquivOfIsCompl U₁ U₂ hU).symm (u₁ : _)))) ∈ V₁
    rw [hu', LinearEquiv.prodCongr_apply, map_zero, Submodule.coe_prodEquivOfIsCompl',
      Submodule.coe_zero, add_zero]
    exact (e₁ u₁).2
  · intro hw
    refine ⟨(e₁.symm ⟨w, hw⟩ : (Fin n → ZMod 2) × (Fin m → ZMod 2)), (e₁.symm ⟨w, hw⟩).2, ?_⟩
    change (Submodule.prodEquivOfIsCompl V₁ V₂ hV ((e₁.prodCongr e₂)
      ((Submodule.prodEquivOfIsCompl U₁ U₂ hU).symm (e₁.symm ⟨w, hw⟩ : U₁)))) = w
    simp only [Submodule.prodEquivOfIsCompl_symm_apply_left, LinearEquiv.prodCongr_apply,
      map_zero, LinearEquiv.apply_symm_apply, Submodule.coe_prodEquivOfIsCompl',
      Submodule.coe_zero, add_zero]

private lemma map_right_linearEquivOfIsCompl {n m : ℕ}
    {U₁ U₂ V₁ V₂ : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin m → ZMod 2))}
    (hU : IsCompl U₁ U₂) (hV : IsCompl V₁ V₂)
    (e₁ : U₁ ≃ₗ[ZMod 2] V₁) (e₂ : U₂ ≃ₗ[ZMod 2] V₂) :
    U₂.map (linearEquivOfIsCompl hU hV e₁ e₂ :
      ((Fin n → ZMod 2) × (Fin m → ZMod 2)) →ₗ[ZMod 2]
        ((Fin n → ZMod 2) × (Fin m → ZMod 2))) = V₂ := by
  ext w
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    let u₂ : U₂ := ⟨u, hu⟩
    have hu' : (Submodule.prodEquivOfIsCompl U₁ U₂ hU).symm (u₂ : _) = (0, u₂) :=
      Submodule.prodEquivOfIsCompl_symm_apply_right U₁ U₂ hU u₂
    change (Submodule.prodEquivOfIsCompl V₁ V₂ hV
      ((e₁.prodCongr e₂) ((Submodule.prodEquivOfIsCompl U₁ U₂ hU).symm (u₂ : _)))) ∈ V₂
    rw [hu', LinearEquiv.prodCongr_apply, map_zero, Submodule.coe_prodEquivOfIsCompl',
      Submodule.coe_zero, zero_add]
    exact (e₂ u₂).2
  · intro hw
    refine ⟨(e₂.symm ⟨w, hw⟩ : (Fin n → ZMod 2) × (Fin m → ZMod 2)), (e₂.symm ⟨w, hw⟩).2, ?_⟩
    change (Submodule.prodEquivOfIsCompl V₁ V₂ hV ((e₁.prodCongr e₂)
      ((Submodule.prodEquivOfIsCompl U₁ U₂ hU).symm (e₂.symm ⟨w, hw⟩ : U₂)))) = w
    simp only [Submodule.prodEquivOfIsCompl_symm_apply_right, LinearEquiv.prodCongr_apply,
      map_zero, LinearEquiv.apply_symm_apply, Submodule.coe_prodEquivOfIsCompl',
      Submodule.coe_zero, zero_add]

/-- Every $n$-dimensional subspace $V$ contained in $\mathcal{Z}_F$ is realized as
$\mathcal{L}^T(\mathcal{V}) = V$ by an admissible linear permutation $\mathcal{L}$ for $F$. -/
theorem exists_linearEquiv_prodTranspose_map_inputSubspace_eq {n m : ℕ}
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    {V : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin m → ZMod 2))}
    (hV : V ∈ walshZeroSubspaces F) :
    ∃ ℒ : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ₗ[ZMod 2]
        ((Fin n → ZMod 2) × (Fin m → ZMod 2)),
      (inputSubspace n m).map (prodTransposeEquiv ℒ :
        ((Fin n → ZMod 2) × (Fin m → ZMod 2)) →ₗ[ZMod 2]
          ((Fin n → ZMod 2) × (Fin m → ZMod 2))) = V ∧
      IsAdmissibleAffine F ℒ.toAffineEquiv := by
  rw [mem_walshZeroSubspaces_iff] at hV
  obtain ⟨V', hVV'⟩ := Submodule.exists_isCompl V
  have hsum := Submodule.finrank_add_eq_of_isCompl hVV'
  have hdimW : Module.finrank (ZMod 2) ((Fin n → ZMod 2) × (Fin m → ZMod 2)) = n + m := by
    simp [Module.finrank_prod, Module.finrank_fintype_fun_eq_card]
  have hV'_dim : Module.finrank (ZMod 2) V' = m := by omega
  let e₁ : inputSubspace n m ≃ₗ[ZMod 2] V :=
    LinearEquiv.ofFinrankEq (inputSubspace n m) V (by rw [finrank_inputSubspace, hV.1])
  let e₂ : outputSubspace n m ≃ₗ[ZMod 2] V' :=
    LinearEquiv.ofFinrankEq (outputSubspace n m) V' (by rw [finrank_outputSubspace, hV'_dim])
  let E := linearEquivOfIsCompl (isCompl_inputSubspace_outputSubspace n m) hVV' e₁ e₂
  let ℒ := prodTransposeEquiv E
  have hmap : (inputSubspace n m).map (prodTransposeEquiv ℒ :
      ((Fin n → ZMod 2) × (Fin m → ZMod 2)) →ₗ[ZMod 2]
        ((Fin n → ZMod 2) × (Fin m → ZMod 2))) = V := by
    have hE : prodTransposeEquiv ℒ = E := prodTransposeEquiv_prodTransposeEquiv E
    rw [hE]
    exact map_left_linearEquivOfIsCompl (isCompl_inputSubspace_outputSubspace n m) hVV' e₁ e₂
  refine ⟨ℒ, hmap, ?_⟩
  rw [isAdmissibleAffine_linear_iff_map_inputSubspace_subset_walshZeroes, hmap]
  exact hV.2

private lemma isExtendedAffineEquiv_of_graphSet_eq_of_map_inputSubspace_eq {n m : ℕ}
    {G₁ G₂ : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    {𝒜 : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ᵃ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2))}
    (h𝒜 : 𝒜 '' graphSet G₁ = graphSet G₂)
    (hmap : (inputSubspace n m).map (prodTransposeEquiv 𝒜.linear :
        ((Fin n → ZMod 2) × (Fin m → ZMod 2)) →ₗ[ZMod 2]
          ((Fin n → ZMod 2) × (Fin m → ZMod 2))) = inputSubspace n m) :
    IsExtendedAffineEquiv G₁ G₂ := by
  have hzero_fst : ∀ y : Fin m → ZMod 2, (𝒜.linear (0, y)).1 = 0 := fun y ↦ by
    ext i
    let a : Fin n → ZMod 2 := Pi.single i 1
    have ha_mem : prodTransposeEquiv 𝒜.linear (a, 0) ∈ inputSubspace n m := by
      rw [← hmap]
      exact Submodule.mem_map_of_mem (mem_inputSubspace_iff (a, 0) |>.mpr rfl)
    rw [mem_inputSubspace_iff] at ha_mem
    have hdot := prodDot_left_prodTransposeEquiv 𝒜.linear (a, 0) (0, y)
    rw [prodDot_def, prodDot_def, zero_dotProduct, add_zero, ha_mem, dotProduct_zero,
      zero_dotProduct, add_zero] at hdot
    have heq : a ⬝ᵥ (𝒜.linear (0, y)).1 = 0 := hdot
    rwa [single_one_dotProduct] at heq
  let L₁map : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun x ↦ (𝒜.linear (x, 0)).1
      map_add' := fun x₁ x₂ ↦ by
        have h : (x₁ + x₂, (0 : Fin m → ZMod 2)) = (x₁, 0) + (x₂, 0) := by simp
        rw [h, map_add, Prod.fst_add]
      map_smul' := fun c x ↦ by
        have h : (c • x, (0 : Fin m → ZMod 2)) = c • (x, 0) := by simp
        rw [h, map_smul, Prod.smul_fst, RingHom.id_apply] }
  let L₂map : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := fun y ↦ (𝒜.linear (0, y)).2
      map_add' := fun y₁ y₂ ↦ by
        have h : ((0 : Fin n → ZMod 2), y₁ + y₂) = (0, y₁) + (0, y₂) := by simp
        rw [h, map_add, Prod.snd_add]
      map_smul' := fun c y ↦ by
        have h : ((0 : Fin n → ZMod 2), c • y) = c • (0, y) := by simp
        rw [h, map_smul, Prod.smul_snd, RingHom.id_apply] }
  let L₃map : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := fun x ↦ (𝒜.linear (x, 0)).2
      map_add' := fun x₁ x₂ ↦ by
        have h : (x₁ + x₂, (0 : Fin m → ZMod 2)) = (x₁, 0) + (x₂, 0) := by simp
        rw [h, map_add, Prod.snd_add]
      map_smul' := fun c x ↦ by
        have h : (c • x, (0 : Fin m → ZMod 2)) = c • (x, 0) := by simp
        rw [h, map_smul, Prod.smul_snd, RingHom.id_apply] }
  have hL₂_inj : Function.Injective L₂map := by
    intro y₁ y₂ hy
    have h0 : L₂map (y₁ - y₂) = 0 := by rw [map_sub, hy, sub_self]
    have hpair : 𝒜.linear (0, y₁ - y₂) = (0, 0) :=
      Prod.ext (hzero_fst (y₁ - y₂)) h0
    have hsub : ((0 : Fin n → ZMod 2), y₁ - y₂) = (0, 0) :=
      𝒜.linear.injective (hpair.trans (map_zero 𝒜.linear).symm)
    exact sub_eq_zero.mp (congrArg Prod.snd hsub)
  have hL₁_surj : Function.Surjective L₁map := fun u ↦ by
    obtain ⟨⟨x, y⟩, hxy⟩ := 𝒜.linear.surjective (u, 0)
    refine ⟨x, ?_⟩
    have hsplit : (x, y) = (x, (0 : Fin m → ZMod 2)) + ((0 : Fin n → ZMod 2), y) := by simp
    have hfst := congrArg Prod.fst hxy
    rw [hsplit, map_add, Prod.fst_add, hzero_fst y, add_zero] at hfst
    exact hfst
  let L₁ : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
    LinearEquiv.ofBijective L₁map (Finite.surjective_iff_bijective.mp hL₁_surj)
  let L₂ : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
    LinearEquiv.ofBijective L₂map (Finite.injective_iff_bijective.mp hL₂_inj)
  let B₀ : (Fin n → ZMod 2) ≃ᵃ[ZMod 2] (Fin n → ZMod 2) :=
    L₁.toAffineEquiv.trans (AffineEquiv.constVAdd (ZMod 2) (Fin n → ZMod 2) (𝒜 0).1)
  let B : (Fin n → ZMod 2) ≃ᵃ[ZMod 2] (Fin n → ZMod 2) := B₀.symm
  let A : (Fin m → ZMod 2) ≃ᵃ[ZMod 2] (Fin m → ZMod 2) := L₂.toAffineEquiv
  let C : (Fin n → ZMod 2) →ᵃ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := fun y ↦ L₃map (B y) + (𝒜 0).2
      linear := L₃map.comp B.linear.toLinearMap
      map_vadd' := fun y v ↦ by
        have hB : B (v +ᵥ y) = B.linear v +ᵥ B y := B.map_vadd y v
        change L₃map (B (v + y)) + (𝒜 0).2 = L₃map (B.linear v) + (L₃map (B y) + (𝒜 0).2)
        rw [vadd_eq_add] at hB
        rw [hB, vadd_eq_add, map_add, add_assoc] }
  refine (isExtendedAffineEquiv_def _ _).mpr ⟨A, B, C, ?_⟩
  ext y i
  let x := B y
  have hx_mem : 𝒜 (x, G₁ x) ∈ graphSet G₂ :=
    h𝒜 ▸ Set.mem_image_of_mem 𝒜 ((mem_graphSet_iff G₁ (x, G₁ x)).mpr rfl)
  have hdec : 𝒜 (x, G₁ x) = 𝒜.linear (x, G₁ x) + 𝒜 0 :=
    AffineEquiv.apply_eq_linear_add 𝒜 (x, G₁ x)
  have hsplit : (x, G₁ x) = (x, (0 : Fin m → ZMod 2)) + ((0 : Fin n → ZMod 2), G₁ x) := by simp
  have hfst : (𝒜 (x, G₁ x)).1 = y := by
    have h1 : (𝒜 (x, G₁ x)).1 = L₁ x + (𝒜 0).1 := by
      rw [hdec, Prod.fst_add, hsplit, map_add, Prod.fst_add, hzero_fst, add_zero]
      rfl
    have h2 : B₀ x = (𝒜 0).1 +ᵥ L₁ x := rfl
    rw [h1, add_comm (L₁ x) (𝒜 0).1, ← vadd_eq_add, ← h2]
    exact B₀.apply_symm_apply y
  have hsnd : G₂ (𝒜 (x, G₁ x)).1 = (𝒜 (x, G₁ x)).2 := (mem_graphSet_iff G₂ _).mp hx_mem
  rw [hfst] at hsnd
  have hsnd2 : (𝒜 (x, G₁ x)).2 = L₂ (G₁ x) + (L₃map x + (𝒜 0).2) := by
    rw [hdec, Prod.snd_add, hsplit, map_add, Prod.snd_add]
    change L₃map x + L₂ (G₁ x) + (𝒜 0).2 = L₂ (G₁ x) + (L₃map x + (𝒜 0).2)
    abel
  exact congrFun (hsnd.trans hsnd2) i

/-- Two admissible CCZ transforms of $F$ whose linear transposes map $\mathcal{V}$ onto the same
$n$-dimensional subspace of $\mathcal{Z}_F$ produce EA-equivalent functions. -/
theorem isExtendedAffineEquiv_of_map_inputSubspace_eq {n m : ℕ}
    {F G₁ G₂ : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    {𝒜₁ 𝒜₂ : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ᵃ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2))}
    (h₁ : 𝒜₁ '' graphSet F = graphSet G₁)
    (h₂ : 𝒜₂ '' graphSet F = graphSet G₂)
    (hmap : (inputSubspace n m).map (prodTransposeEquiv 𝒜₁.linear :
        ((Fin n → ZMod 2) × (Fin m → ZMod 2)) →ₗ[ZMod 2]
          ((Fin n → ZMod 2) × (Fin m → ZMod 2))) =
      (inputSubspace n m).map (prodTransposeEquiv 𝒜₂.linear :
        ((Fin n → ZMod 2) × (Fin m → ZMod 2)) →ₗ[ZMod 2]
          ((Fin n → ZMod 2) × (Fin m → ZMod 2)))) :
    IsExtendedAffineEquiv G₁ G₂ := by
  let 𝒜 : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ᵃ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2)) := 𝒜₁.symm.trans 𝒜₂
  have h𝒜 : 𝒜 '' graphSet G₁ = graphSet G₂ := by
    have hsym : 𝒜₁.symm '' graphSet G₁ = graphSet F := by
      rw [← h₁, Set.image_image]
      simp
    rw [AffineEquiv.coe_trans, Set.image_comp, hsym, h₂]
  have hmap' : (inputSubspace n m).map (prodTransposeEquiv 𝒜.linear :
      ((Fin n → ZMod 2) × (Fin m → ZMod 2)) →ₗ[ZMod 2]
        ((Fin n → ZMod 2) × (Fin m → ZMod 2))) = inputSubspace n m := by
    have hlin : 𝒜.linear = 𝒜₁.linear.symm.trans 𝒜₂.linear := rfl
    rw [hlin, prodTransposeEquiv_trans, ← prodTransposeEquiv_symm, LinearEquiv.coe_trans,
      Submodule.map_comp, ← hmap, ← Submodule.map_comp]
    ext p
    simp
  exact isExtendedAffineEquiv_of_graphSet_eq_of_map_inputSubspace_eq h𝒜 hmap'

/-- Upper bound on EA-classes inside a CCZ-class: any finite family of pairwise EA-inequivalent
functions CCZ-equivalent to $F$ has cardinality at most `#(walshZeroSubspaces F)`. -/
theorem card_le_card_walshZeroSubspaces_of_pairwise_not_ea {n m : ℕ} {ι : Type*}
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (s : Finset ι) (G : ι → (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (hccz : ∀ i ∈ s, IsCCZEquiv F (G i))
    (hnea : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ IsExtendedAffineEquiv (G i) (G j)) :
    s.card ≤ #(walshZeroSubspaces F) := by
  classical
  let 𝒜 : ∀ i : ι, ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ᵃ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2)) := fun i ↦
    if hi : i ∈ s then Classical.choose ((isCCZEquiv_def F (G i)).mp (hccz i hi))
    else AffineEquiv.refl _ _
  have h𝒜 : ∀ i (hi : i ∈ s), (𝒜 i) '' graphSet F = graphSet (G i) := fun i hi ↦ by
    simp only [𝒜, hi, ↓reduceDIte]
    exact Classical.choose_spec ((isCCZEquiv_def F (G i)).mp (hccz i hi))
  let φ : ι → Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin m → ZMod 2)) := fun i ↦
    (inputSubspace n m).map (prodTransposeEquiv (𝒜 i).linear :
      ((Fin n → ZMod 2) × (Fin m → ZMod 2)) →ₗ[ZMod 2]
        ((Fin n → ZMod 2) × (Fin m → ZMod 2)))
  refine Finset.card_le_card_of_injOn φ (fun i hi ↦ ?_) (fun i hi j hj hij ↦ ?_)
  · rw [Finset.mem_coe, mem_walshZeroSubspaces_iff]
    refine ⟨?_, ?_⟩
    · rw [LinearEquiv.finrank_map_eq, finrank_inputSubspace]
    · exact (isAdmissibleAffine_iff_map_inputSubspace_subset_walshZeroes F (𝒜 i)).mp
        ⟨G i, h𝒜 i hi⟩
  · by_contra hne
    exact hnea i hi j hj hne
      (isExtendedAffineEquiv_of_map_inputSubspace_eq (h𝒜 i hi) (h𝒜 j hj) hij)

/-- Every $n$-dimensional subspace $V \in \mathrm{walshZeroSubspaces}(F)$ yields an admissible
linear permutation realizing $V$, and the resulting family covers every EA-equivalence class inside
the CCZ-equivalence class of $F$. -/
theorem exists_ccz_rep_family_of_walshZeroSubspaces {n m : ℕ}
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    ∃ G : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin m → ZMod 2)) →
        (Fin n → ZMod 2) → (Fin m → ZMod 2),
      (∀ V ∈ walshZeroSubspaces F, IsCCZEquiv F (G V)) ∧
      (∀ G', IsCCZEquiv F G' → ∃ V ∈ walshZeroSubspaces F, IsExtendedAffineEquiv G' (G V)) := by
  classical
  let ℒ : ∀ V : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin m → ZMod 2)),
      ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ₗ[ZMod 2]
        ((Fin n → ZMod 2) × (Fin m → ZMod 2)) := fun V ↦
    if hV : V ∈ walshZeroSubspaces F then
      Classical.choose (exists_linearEquiv_prodTranspose_map_inputSubspace_eq F hV)
    else LinearEquiv.refl _ _
  have hℒ_spec : ∀ V (hV : V ∈ walshZeroSubspaces F),
      (inputSubspace n m).map (prodTransposeEquiv (ℒ V) :
        ((Fin n → ZMod 2) × (Fin m → ZMod 2)) →ₗ[ZMod 2]
          ((Fin n → ZMod 2) × (Fin m → ZMod 2))) = V ∧
      IsAdmissibleAffine F (ℒ V).toAffineEquiv := fun V hV ↦ by
    simp only [ℒ, hV, ↓reduceDIte]
    exact Classical.choose_spec (exists_linearEquiv_prodTranspose_map_inputSubspace_eq F hV)
  let G : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin m → ZMod 2)) →
      (Fin n → ZMod 2) → (Fin m → ZMod 2) := fun V ↦
    if hV : V ∈ walshZeroSubspaces F then
      cczImageFun F (ℒ V).toAffineEquiv (hℒ_spec V hV).2
    else F
  refine ⟨G, fun V hV ↦ ?_, fun G' hG' ↦ ?_⟩
  · simp only [G, hV, ↓reduceDIte]
    exact cczImageFun_isCCZEquiv F (ℒ V).toAffineEquiv (hℒ_spec V hV).2
  · rcases (isCCZEquiv_def F G').mp hG' with ⟨𝒜, h𝒜⟩
    let V := (inputSubspace n m).map (prodTransposeEquiv 𝒜.linear :
      ((Fin n → ZMod 2) × (Fin m → ZMod 2)) →ₗ[ZMod 2]
        ((Fin n → ZMod 2) × (Fin m → ZMod 2)))
    have hV : V ∈ walshZeroSubspaces F := by
      rw [mem_walshZeroSubspaces_iff]
      refine ⟨by rw [LinearEquiv.finrank_map_eq, finrank_inputSubspace], ?_⟩
      exact (isAdmissibleAffine_iff_map_inputSubspace_subset_walshZeroes F 𝒜).mp ⟨G', h𝒜⟩
    refine ⟨V, hV, ?_⟩
    have hGV : (ℒ V).toAffineEquiv '' graphSet F = graphSet (G V) := by
      simp only [G, hV, ↓reduceDIte]
      exact graphSet_cczImageFun F (ℒ V).toAffineEquiv (hℒ_spec V hV).2
    exact isExtendedAffineEquiv_of_map_inputSubspace_eq h𝒜 hGV (hℒ_spec V hV).1.symm

/-- Thickness-spectrum lower bound: the number of distinct thickness spectra achieved by any
finite family of functions CCZ-equivalent to $F$ is at most the cardinality of any family hitting
every EA-class in the CCZ-class of $F$ (in particular, any maximal pairwise EA-inequivalent
subset of the CCZ-class). -/
theorem card_image_thicknessSpectrum_le_of_ccz {n m : ℕ} {ι κ : Type*}
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (s : Finset ι) (G : ι → (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (hs : ∀ i ∈ s, IsCCZEquiv F (G i))
    (t : Finset κ) (H : κ → (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (ht : ∀ G', IsCCZEquiv F G' → ∃ k ∈ t, IsExtendedAffineEquiv G' (H k)) :
    #(s.image fun i ↦ thicknessSpectrum (G i)) ≤ t.card := by
  classical
  have hsub : (s.image fun i ↦ thicknessSpectrum (G i)) ⊆
      t.image fun k ↦ thicknessSpectrum (H k) := by
    intro sp hsp
    rw [Finset.mem_image] at hsp ⊢
    rcases hsp with ⟨i, hi, rfl⟩
    obtain ⟨k, hk, hEA⟩ := ht (G i) (hs i hi)
    exact ⟨k, hk, hEA.thicknessSpectrum_eq.symm⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Combined lower and upper bounds on any maximal pairwise EA-inequivalent set `t` inside the
CCZ-class of $F$. -/
theorem eaPartition_bounds_of_maximal {n m : ℕ} {ι κ : Type*}
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (s : Finset ι) (G : ι → (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (hs : ∀ i ∈ s, IsCCZEquiv F (G i))
    (t : Finset κ) (H : κ → (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (ht_ccz : ∀ k ∈ t, IsCCZEquiv F (H k))
    (ht_nea : ∀ k₁ ∈ t, ∀ k₂ ∈ t, k₁ ≠ k₂ → ¬ IsExtendedAffineEquiv (H k₁) (H k₂))
    (ht_max : ∀ G', IsCCZEquiv F G' → ¬ (∀ k ∈ t, ¬ IsExtendedAffineEquiv G' (H k))) :
    #(s.image fun i ↦ thicknessSpectrum (G i)) ≤ t.card ∧ t.card ≤ #(walshZeroSubspaces F) := by
  have hcover : ∀ G', IsCCZEquiv F G' → ∃ k ∈ t, IsExtendedAffineEquiv G' (H k) := fun G' hG' ↦ by
    by_contra hnone
    push Not at hnone
    exact ht_max G' hG' hnone
  exact ⟨card_image_thicknessSpectrum_le_of_ccz F s G hs t H hcover,
    card_le_card_walshZeroSubspaces_of_pairwise_not_ea F t H ht_ccz ht_nea⟩

end SubspaceRealizationAndEAEquivalence

section ComplementaryPermutationsAndErratum

/-- Admissibility of a linear permutation $\mathcal{L}$ whose transpose maps $\mathcal{V}$ into
`walshZeroSubspaces F`. -/
theorem isAdmissibleAffine_of_map_inputSubspace_mem {n m : ℕ}
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    {U : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin m → ZMod 2))}
    (hU : U ∈ walshZeroSubspaces F)
    {ℒ : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ₗ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2))}
    (hmapU : (inputSubspace n m).map (prodTransposeEquiv ℒ :
        ((Fin n → ZMod 2) × (Fin m → ZMod 2)) →ₗ[ZMod 2]
          ((Fin n → ZMod 2) × (Fin m → ZMod 2))) = U) :
    IsAdmissibleAffine F ℒ.toAffineEquiv := by
  rw [isAdmissibleAffine_linear_iff_map_inputSubspace_subset_walshZeroes, hmapU]
  exact ((mem_walshZeroSubspaces_iff F U).mp hU).2

/-- Any linear automorphism mapping $\mathcal{V}$ and $\mathcal{V}^\perp$ onto subspaces $U$ and
$V$ produces complementary subspaces `IsCompl U V`. -/
theorem isCompl_of_map_inputSubspace_outputSubspace {n m : ℕ}
    {U V : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin m → ZMod 2))}
    {E : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ₗ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2))}
    (hU : (inputSubspace n m).map (E : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) →ₗ[ZMod 2]
        ((Fin n → ZMod 2) × (Fin m → ZMod 2))) = U)
    (hV : (outputSubspace n m).map (E : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) →ₗ[ZMod 2]
        ((Fin n → ZMod 2) × (Fin m → ZMod 2))) = V) :
    IsCompl U V := by
  have h0 := isCompl_inputSubspace_outputSubspace n m
  rw [isCompl_iff, disjoint_iff, codisjoint_iff] at h0 ⊢
  constructor
  · rw [eq_bot_iff]
    intro p hp
    rw [Submodule.mem_inf, ← hU, ← hV] at hp
    rcases Submodule.mem_map.mp hp.1 with ⟨a, ha, rfl⟩
    rcases Submodule.mem_map.mp hp.2 with ⟨b, hb, hba⟩
    have hab : b = a := E.injective hba
    rw [hab] at hb
    have hbot : a ∈ inputSubspace n m ⊓ outputSubspace n m := Submodule.mem_inf.mpr ⟨ha, hb⟩
    rw [h0.1, Submodule.mem_bot] at hbot
    rw [hbot, map_zero, Submodule.mem_bot]
  · rw [eq_top_iff]
    intro p _
    have htop : E.symm p ∈ inputSubspace n m ⊔ outputSubspace n m := by rw [h0.2]; trivial
    rcases Submodule.mem_sup.mp htop with ⟨a, ha, b, hb, hab⟩
    rw [Submodule.mem_sup, ← hU, ← hV]
    refine ⟨E a, Submodule.mem_map_of_mem ha, E b, Submodule.mem_map_of_mem hb, ?_⟩
    rw [← map_add, hab, E.apply_symm_apply]

/-- Permutation criterion for CCZ images: if $U, V \in \mathrm{walshZeroSubspaces}(F)$ and
$\mathcal{L}$ is a linear automorphism such that $\mathcal{L}^T(\mathcal{V}) = U$ and
$\mathcal{L}^T(\mathcal{V}^\perp) = V$, then $\mathcal{L}$ is admissible for $F$ and
`cczImageFun F ℒ.toAffineEquiv hAdm` is a permutation. -/
theorem bijective_cczImageFun_of_isCompl {n : ℕ}
    {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)}
    {U V : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))}
    (hU : U ∈ walshZeroSubspaces F) (hV : V ∈ walshZeroSubspaces F)
    {ℒ : ((Fin n → ZMod 2) × (Fin n → ZMod 2)) ≃ₗ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin n → ZMod 2))}
    (hmapU : (inputSubspace n n).map (prodTransposeEquiv ℒ :
        ((Fin n → ZMod 2) × (Fin n → ZMod 2)) →ₗ[ZMod 2]
          ((Fin n → ZMod 2) × (Fin n → ZMod 2))) = U)
    (hmapV : (outputSubspace n n).map (prodTransposeEquiv ℒ :
        ((Fin n → ZMod 2) × (Fin n → ZMod 2)) →ₗ[ZMod 2]
          ((Fin n → ZMod 2) × (Fin n → ZMod 2))) = V) :
    ∃ hAdm : IsAdmissibleAffine F ℒ.toAffineEquiv,
      Function.Bijective (cczImageFun F ℒ.toAffineEquiv hAdm) := by
  have hAdm : IsAdmissibleAffine F ℒ.toAffineEquiv :=
    isAdmissibleAffine_of_map_inputSubspace_mem hU hmapU
  refine ⟨hAdm, ?_⟩
  let G := cczImageFun F ℒ.toAffineEquiv hAdm
  have hgr : ℒ.toAffineEquiv '' graphSet F = graphSet G :=
    graphSet_cczImageFun F ℒ.toAffineEquiv hAdm
  rw [bijective_iff_inputSubspace_and_outputSubspace_subset_walshZeroes]
  constructor
  · intro p hp
    rw [mem_walshZeroes_iff_of_graphSet_image_eq hgr p]
    have hmemU : prodTransposeEquiv ℒ p ∈ U := by rw [← hmapU]; exact Submodule.mem_map_of_mem hp
    exact ((mem_walshZeroSubspaces_iff F U).mp hU).2 hmemU
  · intro p hp
    rw [mem_walshZeroes_iff_of_graphSet_image_eq hgr p]
    have hmemV : prodTransposeEquiv ℒ p ∈ V := by rw [← hmapV]; exact Submodule.mem_map_of_mem hp
    exact ((mem_walshZeroSubspaces_iff F V).mp hV).2 hmemV

/-- Equivalent $(L^T)^{-1}$ formulation of the complementary-subspace permutation construction:
if $L(U) = \mathcal{V}$ and $L(V) = \mathcal{V}^\perp$, then applying $(L^T)^{-1} =
\mathrm{prodTransposeEquiv}(L^{-1})$ to $\Gamma_F$ is admissible and yields a permutation. -/
theorem bijective_cczImageFun_of_isCompl_map_eq {n : ℕ}
    {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)}
    {U V : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))}
    (hU : U ∈ walshZeroSubspaces F) (hV : V ∈ walshZeroSubspaces F)
    {L : ((Fin n → ZMod 2) × (Fin n → ZMod 2)) ≃ₗ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin n → ZMod 2))}
    (hLU : U.map (L : ((Fin n → ZMod 2) × (Fin n → ZMod 2)) →ₗ[ZMod 2]
        ((Fin n → ZMod 2) × (Fin n → ZMod 2))) = inputSubspace n n)
    (hLV : V.map (L : ((Fin n → ZMod 2) × (Fin n → ZMod 2)) →ₗ[ZMod 2]
        ((Fin n → ZMod 2) × (Fin n → ZMod 2))) = outputSubspace n n) :
    ∃ hAdm : IsAdmissibleAffine F (prodTransposeEquiv L.symm).toAffineEquiv,
      Function.Bijective (cczImageFun F (prodTransposeEquiv L.symm).toAffineEquiv hAdm) := by
  have hmapU : (inputSubspace n n).map (prodTransposeEquiv (prodTransposeEquiv L.symm) :
      ((Fin n → ZMod 2) × (Fin n → ZMod 2)) →ₗ[ZMod 2]
        ((Fin n → ZMod 2) × (Fin n → ZMod 2))) = U := by
    rw [prodTransposeEquiv_prodTransposeEquiv, ← hLU]
    ext p; simp
  have hmapV : (outputSubspace n n).map (prodTransposeEquiv (prodTransposeEquiv L.symm) :
      ((Fin n → ZMod 2) × (Fin n → ZMod 2)) →ₗ[ZMod 2]
        ((Fin n → ZMod 2) × (Fin n → ZMod 2))) = V := by
    rw [prodTransposeEquiv_prodTransposeEquiv, ← hLV]
    ext p; simp
  exact bijective_cczImageFun_of_isCompl hU hV hmapU hmapV

/-- Existence of a CCZ-equivalent permutation for every complementary pair
$U, V \in \mathrm{walshZeroSubspaces}(F)$. -/
theorem exists_linearEquiv_isCompl_perm {n : ℕ}
    (F : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    {U V : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))}
    (hU : U ∈ walshZeroSubspaces F) (hV : V ∈ walshZeroSubspaces F)
    (hUV : IsCompl U V) :
    ∃ (ℒ : ((Fin n → ZMod 2) × (Fin n → ZMod 2)) ≃ₗ[ZMod 2]
          ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
      (hAdm : IsAdmissibleAffine F ℒ.toAffineEquiv),
      (inputSubspace n n).map (prodTransposeEquiv ℒ :
          ((Fin n → ZMod 2) × (Fin n → ZMod 2)) →ₗ[ZMod 2]
            ((Fin n → ZMod 2) × (Fin n → ZMod 2))) = U ∧
      (outputSubspace n n).map (prodTransposeEquiv ℒ :
          ((Fin n → ZMod 2) × (Fin n → ZMod 2)) →ₗ[ZMod 2]
            ((Fin n → ZMod 2) × (Fin n → ZMod 2))) = V ∧
      Function.Bijective (cczImageFun F ℒ.toAffineEquiv hAdm) := by
  have hU_dim : Module.finrank (ZMod 2) U = n := ((mem_walshZeroSubspaces_iff F U).mp hU).1
  have hV_dim : Module.finrank (ZMod 2) V = n := ((mem_walshZeroSubspaces_iff F V).mp hV).1
  let e₁ : inputSubspace n n ≃ₗ[ZMod 2] U :=
    LinearEquiv.ofFinrankEq (inputSubspace n n) U (by rw [finrank_inputSubspace, hU_dim])
  let e₂ : outputSubspace n n ≃ₗ[ZMod 2] V :=
    LinearEquiv.ofFinrankEq (outputSubspace n n) V (by rw [finrank_outputSubspace, hV_dim])
  let E := linearEquivOfIsCompl (isCompl_inputSubspace_outputSubspace n n) hUV e₁ e₂
  let ℒ := prodTransposeEquiv E
  have hmapU : (inputSubspace n n).map (prodTransposeEquiv ℒ :
      ((Fin n → ZMod 2) × (Fin n → ZMod 2)) →ₗ[ZMod 2]
        ((Fin n → ZMod 2) × (Fin n → ZMod 2))) = U := by
    rw [prodTransposeEquiv_prodTransposeEquiv]
    exact map_left_linearEquivOfIsCompl (isCompl_inputSubspace_outputSubspace n n) hUV e₁ e₂
  have hmapV : (outputSubspace n n).map (prodTransposeEquiv ℒ :
      ((Fin n → ZMod 2) × (Fin n → ZMod 2)) →ₗ[ZMod 2]
        ((Fin n → ZMod 2) × (Fin n → ZMod 2))) = V := by
    rw [prodTransposeEquiv_prodTransposeEquiv]
    exact map_right_linearEquivOfIsCompl (isCompl_inputSubspace_outputSubspace n n) hUV e₁ e₂
  obtain ⟨hAdm, hbij⟩ := bijective_cczImageFun_of_isCompl hU hV hmapU hmapV
  exact ⟨ℒ, hAdm, hmapU, hmapV, hbij⟩

/-- Converse permutation criterion: any permutation $G$ CCZ-equivalent to $F$ via $\mathcal{A}$
induces complementary subspaces $U, V \in \mathrm{walshZeroSubspaces}(F)$ via
$U = \mathcal{A}_0^T(\mathcal{V})$ and $V = \mathcal{A}_0^T(\mathcal{V}^\perp)$. -/
theorem exists_isCompl_walshZeroSubspaces_of_bijective {n : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin n → ZMod 2)}
    {𝒜 : ((Fin n → ZMod 2) × (Fin n → ZMod 2)) ≃ᵃ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin n → ZMod 2))}
    (h𝒜 : 𝒜 '' graphSet F = graphSet G) (hG : Function.Bijective G) :
    ∃ U V : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)),
      U ∈ walshZeroSubspaces F ∧ V ∈ walshZeroSubspaces F ∧ IsCompl U V ∧
      (inputSubspace n n).map (prodTransposeEquiv 𝒜.linear :
          ((Fin n → ZMod 2) × (Fin n → ZMod 2)) →ₗ[ZMod 2]
            ((Fin n → ZMod 2) × (Fin n → ZMod 2))) = U ∧
      (outputSubspace n n).map (prodTransposeEquiv 𝒜.linear :
          ((Fin n → ZMod 2) × (Fin n → ZMod 2)) →ₗ[ZMod 2]
            ((Fin n → ZMod 2) × (Fin n → ZMod 2))) = V := by
  let E := prodTransposeEquiv 𝒜.linear
  let U := (inputSubspace n n).map (E :
    ((Fin n → ZMod 2) × (Fin n → ZMod 2)) →ₗ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
  let V := (outputSubspace n n).map (E :
    ((Fin n → ZMod 2) × (Fin n → ZMod 2)) →ₗ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
  have hsub := (bijective_iff_inputSubspace_and_outputSubspace_subset_walshZeroes G).mp hG
  have hU : U ∈ walshZeroSubspaces F := by
    rw [mem_walshZeroSubspaces_iff]
    refine ⟨by rw [LinearEquiv.finrank_map_eq, finrank_inputSubspace], ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact (mem_walshZeroes_iff_of_graphSet_image_eq h𝒜 p).mp (hsub.1 hp)
  have hV : V ∈ walshZeroSubspaces F := by
    rw [mem_walshZeroSubspaces_iff]
    refine ⟨by rw [LinearEquiv.finrank_map_eq, finrank_outputSubspace], ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact (mem_walshZeroes_iff_of_graphSet_image_eq h𝒜 p).mp (hsub.2 hp)
  exact ⟨U, V, hU, hV, isCompl_of_map_inputSubspace_outputSubspace rfl rfl, rfl, rfl⟩

private lemma fin3_vec_eq_tuple (x : Fin 3 → ZMod 2) : x = ![x 0, x 1, x 2] := by
  ext i; fin_cases i <;> rfl

private lemma forall_fin3_zmod2 (P : (Fin 3 → ZMod 2) → Prop) :
    (∀ x, P x) ↔ ∀ a b c : ZMod 2, P ![a, b, c] :=
  ⟨fun h a b c ↦ h ![a, b, c], fun h x ↦ fin3_vec_eq_tuple x ▸ h (x 0) (x 1) (x 2)⟩

private lemma sum_fin3_zmod2 (f : (Fin 3 → ZMod 2) → ℤ) :
    (∑ x : Fin 3 → ZMod 2, f x) =
      ∑ a : ZMod 2, ∑ b : ZMod 2, ∑ c : ZMod 2, f ![a, b, c] := by
  let e : (ZMod 2 × ZMod 2 × ZMod 2) ≃ (Fin 3 → ZMod 2) :=
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2]
      invFun := fun x ↦ (x 0, x 1, x 2)
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ (fin3_vec_eq_tuple x).symm }
  rw [← Fintype.sum_equiv e (fun p ↦ f (e p)) f (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_prod_type]
  rfl

private def cubeFin3 (x : Fin 3 → ZMod 2) : Fin 3 → ZMod 2 :=
  ![x 0 + x 1 + x 2 + x 1 * x 2, x 1 + x 0 * x 1 + x 0 * x 2, x 2 + x 0 * x 1]

private def cubeFin3Inv (y : Fin 3 → ZMod 2) : Fin 3 → ZMod 2 :=
  ![y 0 + y 1 + y 2 + y 1 * y 2, y 1 + y 2 + y 0 * y 2, y 1 + y 0 * y 1 + y 0 * y 2]

private lemma vecBoolDeg_cubeFin3 : vecBoolDeg cubeFin3 = 2 := by
  refine le_antisymm ?_ ?_
  · rw [vecBoolDeg_le_iff]
    intro i
    let P : Fin 3 → MvPolynomial (Fin 3) (ZMod 2) :=
      ![MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 +
          MvPolynomial.X 1 * MvPolynomial.X 2,
        MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1 +
          MvPolynomial.X 0 * MvPolynomial.X 2,
        MvPolynomial.X 2 + MvPolynomial.X 0 * MvPolynomial.X 1]
    have hev : (fun x ↦ MvPolynomial.eval x (P i)) = fun x ↦ cubeFin3 x i := by
      ext x; fin_cases i <;> simp [P, cubeFin3]
    rw [← hev]
    refine (boolDeg_eval_le (P i)).trans ?_
    fin_cases i
    · exact (MvPolynomial.totalDegree_add _ _).trans (max_le
        ((MvPolynomial.totalDegree_add _ _).trans (max_le
          ((MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (by simp))) (by simp)))
        ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))
    · exact (MvPolynomial.totalDegree_add _ _).trans (max_le
        ((MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
          ((MvPolynomial.totalDegree_mul _ _).trans (by simp))))
        ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))
    · exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
        ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))
  · by_contra hlt
    have hle1 : vecBoolDeg cubeFin3 ≤ 1 := by omega
    have hzero := polarizedDeriv_eq_zero_of_vecBoolDeg_le_one hle1
      (Pi.single 0 1) (Pi.single 1 1)
    have h2 := congrArg (· (2 : Fin 3)) hzero
    revert h2
    decide

private lemma isAlmostPerfectNonlinear_cubeFin3 : IsAlmostPerfectNonlinear cubeFin3 := by
  rw [isAlmostPerfectNonlinear_iff_polarizedDeriv_eq_zero_of_vecBoolDeg_le_two
    (by decide : 1 ≤ 3) (vecBoolDeg_cubeFin3.le), forall_fin3_zmod2]
  intro a₀ a₁ a₂ ha
  rw [forall_fin3_zmod2]
  intro x₀ x₁ x₂ hpd
  have h : ∀ a₀ a₁ a₂ x₀ x₁ x₂ : ZMod 2,
      ![a₀, a₁, a₂] ≠ 0 →
      polarizedDeriv cubeFin3 ![x₀, x₁, x₂] ![a₀, a₁, a₂] = 0 →
      ![x₀, x₁, x₂] = 0 ∨ ![x₀, x₁, x₂] = ![a₀, a₁, a₂] := by decide
  exact h a₀ a₁ a₂ x₀ x₁ x₂ ha hpd

private lemma bijective_cubeFin3 : Function.Bijective cubeFin3 := by
  refine Function.bijective_iff_has_inverse.mpr ⟨cubeFin3Inv, fun x ↦ ?_, fun y ↦ ?_⟩
  · have h : ∀ a b c : ZMod 2, cubeFin3Inv (cubeFin3 ![a, b, c]) = ![a, b, c] := by decide
    rw [fin3_vec_eq_tuple x]
    exact h (x 0) (x 1) (x 2)
  · have h : ∀ a b c : ZMod 2, cubeFin3 (cubeFin3Inv ![a, b, c]) = ![a, b, c] := by decide
    rw [fin3_vec_eq_tuple y]
    exact h (y 0) (y 1) (y 2)

private def erratumU : Submodule (ZMod 2) ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) where
  carrier := {p | p.1 2 = 0 ∧ p.2 0 = 0 ∧ p.2 1 = 0}
  zero_mem' := ⟨rfl, rfl, rfl⟩
  add_mem' {p q} hp hq :=
    ⟨by change p.1 2 + q.1 2 = 0; rw [hp.1, hq.1, add_zero],
     by change p.2 0 + q.2 0 = 0; rw [hp.2.1, hq.2.1, add_zero],
     by change p.2 1 + q.2 1 = 0; rw [hp.2.2, hq.2.2, add_zero]⟩
  smul_mem' c {p} hp :=
    ⟨by change c * p.1 2 = 0; rw [hp.1, mul_zero],
     by change c * p.2 0 = 0; rw [hp.2.1, mul_zero],
     by change c * p.2 1 = 0; rw [hp.2.2, mul_zero]⟩

private def erratumV : Submodule (ZMod 2) ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) where
  carrier := {p | p.1 0 = 0 ∧ p.1 1 = 0 ∧ p.2 1 = p.2 2}
  zero_mem' := ⟨rfl, rfl, rfl⟩
  add_mem' {p q} hp hq :=
    ⟨by change p.1 0 + q.1 0 = 0; rw [hp.1, hq.1, add_zero],
     by change p.1 1 + q.1 1 = 0; rw [hp.2.1, hq.2.1, add_zero],
     by change p.2 1 + q.2 1 = p.2 2 + q.2 2; rw [hp.2.2, hq.2.2]⟩
  smul_mem' c {p} hp :=
    ⟨by change c * p.1 0 = 0; rw [hp.1, mul_zero],
     by change c * p.1 1 = 0; rw [hp.2.1, mul_zero],
     by change c * p.2 1 = c * p.2 2; rw [hp.2.2]⟩

private def erratumL :
    ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) ≃ₗ[ZMod 2]
      ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) where
  toFun p := (![p.2 1 + p.2 2, p.1 1, p.1 0], ![p.2 0, p.2 1, p.1 2])
  map_add' p q := by ext i <;> fin_cases i <;> simp; ring
  map_smul' c p := by ext i <;> fin_cases i <;> simp; ring
  invFun q := (![q.1 2, q.1 1, q.2 2], ![q.2 0, q.2 1, q.1 0 + q.2 1])
  left_inv p := by ext i <;> fin_cases i <;> dsimp; rw [add_right_comm, add_self_zmod2, zero_add]
  right_inv q := by ext i <;> fin_cases i <;> dsimp; rw [add_left_comm, add_self_zmod2, add_zero]

private lemma erratumU_map_erratumL :
    erratumU.map (erratumL : ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) →ₗ[ZMod 2]
        ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2))) = inputSubspace 3 3 := by
  ext q
  rw [Submodule.mem_map, mem_inputSubspace_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    ext i; fin_cases i <;> [exact hp.2.1; exact hp.2.2; exact hp.1]
  · intro hq
    refine ⟨erratumL.symm q, ⟨?_, ?_, ?_⟩, erratumL.apply_symm_apply q⟩ <;>
      [change q.2 2 = 0; change q.2 0 = 0; change q.2 1 = 0] <;> rw [hq] <;> rfl

private lemma erratumV_map_erratumL :
    erratumV.map (erratumL : ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) →ₗ[ZMod 2]
        ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2))) = outputSubspace 3 3 := by
  ext q
  rw [Submodule.mem_map, mem_outputSubspace_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    ext i; fin_cases i
    · change p.2 1 + p.2 2 = 0; rw [hp.2.2, add_self_zmod2]
    · exact hp.2.1
    · exact hp.1
  · intro hq
    refine ⟨erratumL.symm q, ⟨?_, ?_, ?_⟩, erratumL.apply_symm_apply q⟩
    · change q.1 2 = 0; rw [hq]; rfl
    · change q.1 1 = 0; rw [hq]; rfl
    · change q.2 1 = q.1 0 + q.2 1; rw [hq]; simp

/-- Source-prose discrepancy counterexample: on the $3$-bit quadratic APN permutation
$x \mapsto x^3$ over $\mathbb{F}_8$, there exist complementary subspaces
$U, V \in \mathrm{walshZeroSubspaces}(F)$ and a linear permutation $L$ satisfying
$L(U) = \mathcal{V}$ and $L(V) = \mathcal{V}^\perp$ such that neither $L^T$ nor $L^{-1}$ is
admissible for $F$, whereas $(L^T)^{-1} = (L^{-1})^T$ is admissible and produces a permutation. -/
theorem not_forall_compl_walshZeroSubspaces_transpose_admissible :
    ∃ (F : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2))
      (U V : Submodule (ZMod 2) ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)))
      (L : ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) ≃ₗ[ZMod 2]
        ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2))),
      vecBoolDeg F = 2 ∧ IsAlmostPerfectNonlinear F ∧ Function.Bijective F ∧
      U ∈ walshZeroSubspaces F ∧ V ∈ walshZeroSubspaces F ∧ IsCompl U V ∧
      U.map (L : ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) →ₗ[ZMod 2]
        ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2))) = inputSubspace 3 3 ∧
      V.map (L : ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) →ₗ[ZMod 2]
        ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2))) = outputSubspace 3 3 ∧
      ¬ IsAdmissibleAffine F (prodTransposeEquiv L).toAffineEquiv ∧
      ¬ IsAdmissibleAffine F L.symm.toAffineEquiv ∧
      ∃ hAdm : IsAdmissibleAffine F (prodTransposeEquiv L.symm).toAffineEquiv,
        Function.Bijective (cczImageFun F (prodTransposeEquiv L.symm).toAffineEquiv hAdm) := by
  have hU_dim : Module.finrank (ZMod 2) erratumU = 3 := by
    have he := (Submodule.equivMapOfInjective erratumL.toLinearMap
      erratumL.injective erratumU).finrank_eq
    rwa [erratumU_map_erratumL, finrank_inputSubspace] at he
  have hV_dim : Module.finrank (ZMod 2) erratumV = 3 := by
    have he := (Submodule.equivMapOfInjective erratumL.toLinearMap
      erratumL.injective erratumV).finrank_eq
    rwa [erratumV_map_erratumL, finrank_outputSubspace] at he
  have hU_zero : ∀ u : Fin 3 → ZMod 2,
      walshTransform cubeFin3 (erratumL.symm (u, 0)).1 (erratumL.symm (u, 0)).2 = 0 ∨
        erratumL.symm (u, 0) = (0, 0) := by
    rw [forall_fin3_zmod2]; intro u₀ u₁ u₂; rw [walshTransform_def, sum_fin3_zmod2]
    fin_cases u₀ <;> fin_cases u₁ <;> fin_cases u₂ <;>
      first | exact Or.inl (by decide) | exact Or.inr (by decide)
  have hV_zero : ∀ v : Fin 3 → ZMod 2,
      walshTransform cubeFin3 (erratumL.symm (0, v)).1 (erratumL.symm (0, v)).2 = 0 ∨
        erratumL.symm (0, v) = (0, 0) := by
    rw [forall_fin3_zmod2]; intro v₀ v₁ v₂; rw [walshTransform_def, sum_fin3_zmod2]
    fin_cases v₀ <;> fin_cases v₁ <;> fin_cases v₂ <;>
      first | exact Or.inl (by decide) | exact Or.inr (by decide)
  have hU_mem : erratumU ∈ walshZeroSubspaces cubeFin3 := by
    rw [mem_walshZeroSubspaces_iff]
    refine ⟨hU_dim, fun p hp ↦ ?_⟩
    have hL : erratumL p ∈ inputSubspace 3 3 :=
      erratumU_map_erratumL ▸ Submodule.mem_map_of_mem hp
    rw [mem_inputSubspace_iff] at hL
    have hp_eq : p = erratumL.symm ((erratumL p).1, 0) :=
      (erratumL.symm_apply_apply p).symm.trans (congrArg erratumL.symm (Prod.ext rfl hL))
    rw [hp_eq, mem_walshZeroes_iff]
    exact hU_zero (erratumL p).1
  have hV_mem : erratumV ∈ walshZeroSubspaces cubeFin3 := by
    rw [mem_walshZeroSubspaces_iff]
    refine ⟨hV_dim, fun p hp ↦ ?_⟩
    have hL : erratumL p ∈ outputSubspace 3 3 :=
      erratumV_map_erratumL ▸ Submodule.mem_map_of_mem hp
    rw [mem_outputSubspace_iff] at hL
    have hp_eq : p = erratumL.symm (0, (erratumL p).2) :=
      (erratumL.symm_apply_apply p).symm.trans (congrArg erratumL.symm (Prod.ext hL rfl))
    rw [hp_eq, mem_walshZeroes_iff]
    exact hV_zero (erratumL p).2
  have hmap_symmU : (inputSubspace 3 3).map (erratumL.symm : _ →ₗ[ZMod 2] _) = erratumU := by
    rw [← erratumU_map_erratumL]; ext p; simp
  have hmap_symmV : (outputSubspace 3 3).map (erratumL.symm : _ →ₗ[ZMod 2] _) = erratumV := by
    rw [← erratumV_map_erratumL]; ext p; simp
  have hUV : IsCompl erratumU erratumV :=
    isCompl_of_map_inputSubspace_outputSubspace hmap_symmU hmap_symmV
  have hnot_LT : ¬ IsAdmissibleAffine cubeFin3 (prodTransposeEquiv erratumL).toAffineEquiv := by
    intro hadm
    rw [isAdmissibleAffine_linear_iff_map_inputSubspace_subset_walshZeroes,
      prodTransposeEquiv_prodTransposeEquiv] at hadm
    have hmem : erratumL (![1, 0, 1], 0) ∈ walshZeroes cubeFin3 :=
      hadm (Submodule.mem_map_of_mem (rfl : ((![1, 0, 1], 0) : _ × _) ∈ inputSubspace 3 3))
    rw [mem_walshZeroes_iff, walshTransform_def, sum_fin3_zmod2] at hmem
    revert hmem; decide
  have hnot_Linv : ¬ IsAdmissibleAffine cubeFin3 erratumL.symm.toAffineEquiv := by
    intro hadm
    rw [isAdmissibleAffine_linear_iff_map_inputSubspace_subset_walshZeroes] at hadm
    have hmem : prodTransposeEquiv erratumL.symm (![1, 0, 1], 0) ∈ walshZeroes cubeFin3 :=
      hadm (Submodule.mem_map_of_mem (rfl : ((![1, 0, 1], 0) : _ × _) ∈ inputSubspace 3 3))
    rw [mem_walshZeroes_iff, walshTransform_def, sum_fin3_zmod2] at hmem
    revert hmem; decide
  obtain ⟨hAdm, hbij⟩ := bijective_cczImageFun_of_isCompl_map_eq
    hU_mem hV_mem erratumU_map_erratumL erratumV_map_erratumL
  exact ⟨cubeFin3, erratumU, erratumV, erratumL, vecBoolDeg_cubeFin3,
    isAlmostPerfectNonlinear_cubeFin3, bijective_cubeFin3, hU_mem, hV_mem, hUV,
    erratumU_map_erratumL, erratumV_map_erratumL, hnot_LT, hnot_Linv, hAdm, hbij⟩

end ComplementaryPermutationsAndErratum

end Papers.arxiv_2103_00078

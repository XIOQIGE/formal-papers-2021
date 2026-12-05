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

public import PaperLib.Combinatorics.BooleanFunction.BentFunction
public import Papers.arxiv_2103_00078.EquivalenceAndSpectra

/-!
# Walsh Zeroes, Thickness Spectrum, $\Sigma^k$-Multiplicities, and Subspace Invariants

Formalizes Sections 4.1.1 and 4.2 of `arXiv:2103.00078`
(`ArXiv_final_2.tex`):

* The Walsh zeroes $\mathcal{Z}_F$, the canonical input and output subspaces $\mathcal{V}$ and
  $\mathcal{V}^\perp$, and the thickness spectrum $\{N_j\}_{0 \le j \le n}$ of $n$-dimensional
  subspaces in $\mathcal{Z}_F$, together with CCZ-invariance of the subspace count and
  EA-invariance of the thickness spectrum.
* Kaleyski's $\Sigma^k$-multiplicities for even $k$ and their EA-invariance.
* Subspace counts in the set of bent and non-bent components of $F$ (connected to
  `BooleanFunction.IsBentFunction`) and their EA-invariance.
* Canteaut–Perrin characterizations of admissible affine/linear permutations via
  $\mathcal{A}^T(\mathcal{V}) \subseteq \mathcal{Z}_F$ and permutations via
  $\mathcal{V}, \mathcal{V}^\perp \subseteq \mathcal{Z}_F$, together with the affine-equivalence
  criterion for EA-equivalence via maximal families of linear shifts yielding permutations.

## Main declarations

* `Papers.arxiv_2103_00078.walshZeroes`, `Papers.arxiv_2103_00078.inputSubspace`,
  `Papers.arxiv_2103_00078.outputSubspace`: the Walsh zero set $\mathcal{Z}_F$, input subspace
  $\mathcal{V}$, and output subspace $\mathcal{V}^\perp$.
* `Papers.arxiv_2103_00078.subspaceThickness`, `Papers.arxiv_2103_00078.walshZeroSubspaces`,
  `Papers.arxiv_2103_00078.thicknessCount`, `Papers.arxiv_2103_00078.thicknessSpectrum`,
  `Papers.arxiv_2103_00078.IsCCZEquiv.card_walshZeroSubspaces_eq`,
  `Papers.arxiv_2103_00078.IsExtendedAffineEquiv.thicknessCount_eq`,
  `Papers.arxiv_2103_00078.IsExtendedAffineEquiv.thicknessSpectrum_eq`: thickness spectrum and
  its CCZ/EA invariance.
* `Papers.arxiv_2103_00078.sigmaSumMultiset`, `Papers.arxiv_2103_00078.sigmaMultiplicities`,
  `Papers.arxiv_2103_00078.IsExtendedAffineEquiv.sigmaMultiplicities_eq`:
  $\Sigma^k$-multiplicities and their EA-invariance for even $k$.
* `Papers.arxiv_2103_00078.IsBentComponent`, `Papers.arxiv_2103_00078.bentComponentSubspaces`,
  `Papers.arxiv_2103_00078.bentComponentSubspaceCount`,
  `Papers.arxiv_2103_00078.nonBentComponentSubspaces`,
  `Papers.arxiv_2103_00078.nonBentComponentSubspaceCount`,
  `Papers.arxiv_2103_00078.IsExtendedAffineEquiv.bentComponentSubspaceCount_eq`,
  `Papers.arxiv_2103_00078.IsExtendedAffineEquiv.nonBentComponentSubspaceCount_eq`: bent and
  non-bent component subspace counts and EA-invariance.
* `Papers.arxiv_2103_00078.isAdmissibleAffine_iff_map_inputSubspace_subset_walshZeroes`,
  `Papers.arxiv_2103_00078.isAdmissibleAffine_linear_iff_map_inputSubspace_subset_walshZeroes`,
  `Papers.arxiv_2103_00078.bijective_iff_inputSubspace_and_outputSubspace_subset_walshZeroes`,
  `Papers.arxiv_2103_00078.isExtendedAffineEquiv_iff_perm_affineEquiv`: admissible subspace
  characterization, permutation criterion, and permutation-shift EA-equivalence criterion.

## Source correspondence

From `ArXiv_final_2.tex`:

* `` (lines 2255–2268) and ``
  (lines 2352–2423): Walsh Zeroes (lines 2357–2366), Thickness Spectrum (lines 2370–2380),
  $\Sigma^k$-multiplicities (lines 2385–2406), and bent/non-bent component subspace counts
  (lines 2415–2423).
* `` (lines 2616–2622), ``
  (lines 2641–2661), and `` / ``
  (lines 2662–2753).

## Formalization notes

In `` (lines 2727–2746), the ambient CCZ-equivalence assumption on $F$ and $F'$
is redundant and omitted, strictly generalizing the statement.
-/

@[expose] public section

namespace Papers.arxiv_2103_00078

open Finset BooleanFunction
open scoped BigOperators

section WalshZeroesAndSubspaces

private lemma add_self_zmod2 {α : Type*} [AddCommGroup α] [Module (ZMod 2) α] (x : α) :
    x + x = 0 := by
  have h : ((1 : ZMod 2) + 1) • x = 0 := by
    rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
  simpa [add_smul] using h

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Walsh zeroes of $F : \mathbb{F}_2^n \to \mathbb{F}_2^m$:
$\mathcal{Z}_F := \{(a, b) \in \mathbb{F}_2^n \times \mathbb{F}_2^m \mid W_F(a, b) = 0\} \cup
\{(0, 0)\}$. -/
def walshZeroes {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    Set ((Fin n → ZMod 2) × (Fin m → ZMod 2)) :=
  {p | walshTransform F p.1 p.2 = 0} ∪ {(0, 0)}

lemma walshZeroes_def {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    walshZeroes F = {p | walshTransform F p.1 p.2 = 0} ∪ {(0, 0)} :=
  rfl

@[simp, grind =]
lemma mem_walshZeroes_iff {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (p : (Fin n → ZMod 2) × (Fin m → ZMod 2)) :
    p ∈ walshZeroes F ↔ walshTransform F p.1 p.2 = 0 ∨ p = (0, 0) :=
  Iff.rfl

lemma zero_mem_walshZeroes {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    (0, 0) ∈ walshZeroes F :=
  Or.inr rfl

/-- The canonical input subspace $\mathcal{V} = \{(x, 0) \mid x \in \mathbb{F}_2^n\} \le
\mathbb{F}_2^n \times \mathbb{F}_2^m$. -/
def inputSubspace (n m : ℕ) : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin m → ZMod 2)) where
  carrier := {p | p.2 = 0}
  zero_mem' := rfl
  add_mem' {p q} hp hq := by
    change p.2 + q.2 = 0
    rw [show p.2 = 0 from hp, show q.2 = 0 from hq, add_zero]
  smul_mem' c {p} hp := by
    change c • p.2 = 0
    rw [show p.2 = 0 from hp, smul_zero]

@[simp, grind =]
lemma mem_inputSubspace_iff {n m : ℕ} (p : (Fin n → ZMod 2) × (Fin m → ZMod 2)) :
    p ∈ inputSubspace n m ↔ p.2 = 0 :=
  Iff.rfl

/-- The canonical output subspace $\mathcal{V}^\perp = \{(0, y) \mid y \in \mathbb{F}_2^m\} \le
\mathbb{F}_2^n \times \mathbb{F}_2^m$. -/
def outputSubspace (n m : ℕ) : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin m → ZMod 2)) where
  carrier := {p | p.1 = 0}
  zero_mem' := rfl
  add_mem' {p q} hp hq := by
    change p.1 + q.1 = 0
    rw [show p.1 = 0 from hp, show q.1 = 0 from hq, add_zero]
  smul_mem' c {p} hp := by
    change c • p.1 = 0
    rw [show p.1 = 0 from hp, smul_zero]

@[simp, grind =]
lemma mem_outputSubspace_iff {n m : ℕ} (p : (Fin n → ZMod 2) × (Fin m → ZMod 2)) :
    p ∈ outputSubspace n m ↔ p.1 = 0 :=
  Iff.rfl

/-- The canonical input subspace $\mathcal{V} \le \mathbb{F}_2^n \times \mathbb{F}_2^m$ has
dimension $n$. -/
theorem finrank_inputSubspace (n m : ℕ) :
    Module.finrank (ZMod 2) (inputSubspace n m) = n := by
  let e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] inputSubspace n m :=
    { toFun := fun x ↦ ⟨(x, 0), rfl⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun p ↦ p.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ Subtype.ext (Prod.ext rfl p.2.symm) }
  rw [← LinearEquiv.finrank_eq e, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- The canonical output subspace $\mathcal{V}^\perp \le \mathbb{F}_2^n \times \mathbb{F}_2^m$
has dimension $m$. -/
theorem finrank_outputSubspace (n m : ℕ) :
    Module.finrank (ZMod 2) (outputSubspace n m) = m := by
  let e : (Fin m → ZMod 2) ≃ₗ[ZMod 2] outputSubspace n m :=
    { toFun := fun y ↦ ⟨(0, y), rfl⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun p ↦ p.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ Subtype.ext (Prod.ext p.2.symm rfl) }
  rw [← LinearEquiv.finrank_eq e, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- The input and output subspaces $\mathcal{V}$ and $\mathcal{V}^\perp$ are complementary in
$\mathbb{F}_2^n \times \mathbb{F}_2^m$. -/
theorem isCompl_inputSubspace_outputSubspace (n m : ℕ) :
    IsCompl (inputSubspace n m) (outputSubspace n m) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · rw [eq_bot_iff]
    intro p hp
    rw [Submodule.mem_inf, mem_inputSubspace_iff, mem_outputSubspace_iff] at hp
    rw [Submodule.mem_bot]
    exact Prod.ext hp.2 hp.1
  · rw [eq_top_iff]
    intro p _
    rw [Submodule.mem_sup]
    refine ⟨(p.1, 0), rfl, (0, p.2), rfl, ?_⟩
    ext i <;> simp

/-- Under an affine graph isomorphism $\mathcal{A}(\Gamma_F) = \Gamma_G$, the linear transpose
`prodTransposeEquiv 𝒜.linear` maps $\mathcal{Z}_G$ bijectively onto $\mathcal{Z}_F$. -/
theorem mem_walshZeroes_iff_of_graphSet_image_eq {n m : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    {𝒜 : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ᵃ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2))}
    (h𝒜 : 𝒜 '' graphSet F = graphSet G)
    (p : (Fin n → ZMod 2) × (Fin m → ZMod 2)) :
    p ∈ walshZeroes G ↔ prodTransposeEquiv 𝒜.linear p ∈ walshZeroes F := by
  let E := prodTransposeEquiv 𝒜.linear
  have hw := walshTransform_of_graphSet_image_eq h𝒜 p.1 p.2
  have hsign : signZMod2 (prodDot (p.1, p.2) (𝒜 0)) ≠ 0 := by
    intro h0
    have h1 := natAbs_signZMod2 (prodDot (p.1, p.2) (𝒜 0))
    rw [h0] at h1
    simp at h1
  have hzero : walshTransform G p.1 p.2 = 0 ↔ walshTransform F (E p).1 (E p).2 = 0 := by
    rw [hw, mul_eq_zero]
    exact or_iff_right hsign
  have h00 : p = (0, 0) ↔ E p = (0, 0) := by
    change p = 0 ↔ E p = 0
    exact (map_eq_zero_iff E E.injective).symm
  rw [mem_walshZeroes_iff, mem_walshZeroes_iff, hzero, h00]

end WalshZeroesAndSubspaces

section ThicknessSpectrumAndSubspaceCount

/-- Thickness of a subspace $V \le \mathbb{F}_2^n \times \mathbb{F}_2^m$, defined as the
dimension of its projection onto $\mathbb{F}_2^m$ (equivalently onto $\mathcal{V}^\perp$). -/
noncomputable def subspaceThickness {n m : ℕ}
    (V : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin m → ZMod 2))) : ℕ :=
  Module.finrank (ZMod 2) (V.map (LinearMap.snd (ZMod 2) (Fin n → ZMod 2) (Fin m → ZMod 2)))

lemma subspaceThickness_def {n m : ℕ}
    (V : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin m → ZMod 2))) :
    subspaceThickness V =
      Module.finrank (ZMod 2)
        (V.map (LinearMap.snd (ZMod 2) (Fin n → ZMod 2) (Fin m → ZMod 2))) :=
  rfl

/-- The thickness of $V$ equals the dimension of its projection onto $\mathcal{V}^\perp$. -/
theorem subspaceThickness_eq_finrank_map_output {n m : ℕ}
    (V : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin m → ZMod 2))) :
    subspaceThickness V =
      Module.finrank (ZMod 2)
        (V.map ((LinearMap.inr (ZMod 2) (Fin n → ZMod 2) (Fin m → ZMod 2)).comp
          (LinearMap.snd (ZMod 2) (Fin n → ZMod 2) (Fin m → ZMod 2)))) := by
  have hinj : Function.Injective (LinearMap.inr (ZMod 2) (Fin n → ZMod 2) (Fin m → ZMod 2)) :=
    fun _ _ h ↦ congrArg Prod.snd h
  rw [subspaceThickness_def, Submodule.map_comp]
  exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq

/-- The thickness of any subspace $V \le \mathbb{F}_2^n \times \mathbb{F}_2^m$ is at most $m$. -/
theorem subspaceThickness_le_right {n m : ℕ}
    (V : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin m → ZMod 2))) :
    subspaceThickness V ≤ m := by
  rw [subspaceThickness_def]
  exact (Submodule.finrank_le _).trans (by simp [Module.finrank_fintype_fun_eq_card])

/-- The thickness of $V$ is at most $\dim V$. -/
theorem subspaceThickness_le_finrank {n m : ℕ}
    (V : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin m → ZMod 2))) :
    subspaceThickness V ≤ Module.finrank (ZMod 2) V := by
  rw [subspaceThickness_def, ← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_le _

/-- Finite set of all $n$-dimensional $\mathbb{F}_2$-linear subspaces contained in
$\mathcal{Z}_F$. -/
noncomputable def walshZeroSubspaces {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    Finset (Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin m → ZMod 2))) := by
  classical
  exact (@Finset.univ (Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin m → ZMod 2)))
    (Fintype.ofFinite _)).filter fun V ↦
      Module.finrank (ZMod 2) V = n ∧ (V : Set _) ⊆ walshZeroes F

lemma mem_walshZeroSubspaces_iff {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (V : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin m → ZMod 2))) :
    V ∈ walshZeroSubspaces F ↔ Module.finrank (ZMod 2) V = n ∧ (V : Set _) ⊆ walshZeroes F := by
  rw [walshZeroSubspaces]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The thickness count $N_j(F)$: number of $n$-dimensional subspaces contained in
$\mathcal{Z}_F$ of thickness $j$. -/
noncomputable def thicknessCount {n m : ℕ}
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (j : ℕ) : ℕ :=
  #((walshZeroSubspaces F).filter fun V ↦ subspaceThickness V = j)

lemma thicknessCount_def {n m : ℕ}
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (j : ℕ) :
    thicknessCount F j = #((walshZeroSubspaces F).filter fun V ↦ subspaceThickness V = j) :=
  rfl

/-- Thickness spectrum of $F$, represented as the multiset of thicknesses of all $n$-dimensional
subspaces contained in $\mathcal{Z}_F$. -/
noncomputable def thicknessSpectrum {n m : ℕ}
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) : Multiset ℕ :=
  (walshZeroSubspaces F).val.map subspaceThickness

lemma thicknessSpectrum_def {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    thicknessSpectrum F = (walshZeroSubspaces F).val.map subspaceThickness :=
  rfl

lemma count_thicknessSpectrum {n m : ℕ}
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (j : ℕ) :
    (thicknessSpectrum F).count j = thicknessCount F j := by
  rw [thicknessSpectrum_def, thicknessCount_def, Multiset.count_map]
  change _ = Multiset.card ((walshZeroSubspaces F).filter fun V ↦ subspaceThickness V = j).val
  rw [Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun _ _ ↦ eq_comm

/-- CCZ-equivalence preserves the number of $n$-dimensional linear subspaces contained in
$\mathcal{Z}_F$. -/
theorem IsCCZEquiv.card_walshZeroSubspaces_eq {n m : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (h : IsCCZEquiv F G) :
    #(walshZeroSubspaces F) = #(walshZeroSubspaces G) := by
  rcases (isCCZEquiv_def _ _).mp h with ⟨𝒜, h𝒜⟩
  let E := prodTransposeEquiv 𝒜.linear
  refine (Finset.card_bij (fun V _ ↦ V.map E.toLinearMap) (fun V hV ↦ ?_)
    (fun V₁ _ V₂ _ hEq ↦ ?_) (fun W hW ↦ ?_)).symm
  · rw [mem_walshZeroSubspaces_iff] at hV ⊢
    refine ⟨?_, ?_⟩
    · rw [LinearEquiv.finrank_map_eq E V, hV.1]
    · rintro _ ⟨p, hp, rfl⟩
      exact (mem_walshZeroes_iff_of_graphSet_image_eq h𝒜 p).mp (hV.2 hp)
  · ext p
    have hmem : E p ∈ V₁.map E.toLinearMap ↔ E p ∈ V₂.map E.toLinearMap := by rw [hEq]
    simpa only [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply] using hmem
  · refine ⟨W.map E.symm.toLinearMap, ?_, ?_⟩
    · rw [mem_walshZeroSubspaces_iff] at hW ⊢
      refine ⟨?_, ?_⟩
      · rw [LinearEquiv.finrank_map_eq E.symm W, hW.1]
      · rintro p hp
        rw [SetLike.mem_coe, Submodule.mem_map_equiv, LinearEquiv.symm_symm] at hp
        exact (mem_walshZeroes_iff_of_graphSet_image_eq h𝒜 p).mpr (hW.2 hp)
    · ext p
      simp

/-- Extended-affine equivalence preserves every thickness multiplicity $N_j$. -/
theorem IsExtendedAffineEquiv.thicknessCount_eq {n m : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (h : IsExtendedAffineEquiv F G) (j : ℕ) :
    thicknessCount F j = thicknessCount G j := by
  rcases (isExtendedAffineEquiv_def _ _).mp h with ⟨A, B, C, rfl⟩
  let 𝒜lin : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ₗ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2)) :=
    { toFun := fun p ↦ (B.symm.linear p.1, A.linear p.2 + C.linear (B.symm.linear p.1))
      map_add' := fun p q ↦ by ext <;> simp [map_add, add_assoc, add_left_comm]
      map_smul' := fun c p ↦ by ext <;> simp [map_smul, smul_add]
      invFun := fun q ↦ (B.linear q.1, A.symm.linear (q.2 - C.linear q.1))
      left_inv := fun ⟨x, y⟩ ↦ by ext <;> simp
      right_inv := fun ⟨x, y⟩ ↦ by ext <;> simp }
  let 𝒜 : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ᵃ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2)) :=
    { toFun := fun p ↦ (B.symm p.1, A p.2 + C (B.symm p.1))
      invFun := fun q ↦ (B q.1, A.symm (q.2 - C q.1))
      left_inv := fun ⟨x, y⟩ ↦ by ext <;> simp
      right_inv := fun ⟨x, y⟩ ↦ by ext <;> simp
      linear := 𝒜lin
      map_vadd' := fun ⟨x, y⟩ ⟨v, w⟩ ↦ by
        have hB : B.symm (v + x) = B.symm.linear v + B.symm x := by
          simpa [vadd_eq_add] using B.symm.map_vadd x v
        have hA : A (w + y) = A.linear w + A y := by
          simpa [vadd_eq_add] using A.map_vadd y w
        have hC : ∀ u z, C (u + z) = C.linear u + C z := fun u z ↦ by
          simpa [vadd_eq_add] using C.map_vadd z u
        change (B.symm (v + x), A (w + y) + C (B.symm (v + x))) =
          (B.symm.linear v, A.linear w + C.linear (B.symm.linear v)) +
            (B.symm x, A y + C (B.symm x))
        refine Prod.ext hB ?_
        change A (w + y) + C (B.symm (v + x)) =
          A.linear w + C.linear (B.symm.linear v) + (A y + C (B.symm x))
        rw [hA, hB, hC]
        abel }
  have h𝒜 : 𝒜 '' graphSet F = graphSet (fun x ↦ A (F (B x)) + C x) := by
    ext ⟨y, z⟩
    simp only [Set.mem_image, mem_graphSet_iff, Prod.exists]
    constructor
    · rintro ⟨x, y₀, hy₀, hxy⟩
      have h1 : B.symm x = y := congrArg Prod.fst hxy
      have h2 : A y₀ + C (B.symm x) = z := congrArg Prod.snd hxy
      have hx : x = B y := B.symm_apply_eq.mp h1
      rw [← h2, h1, ← hy₀, hx]
    · intro hyz
      refine ⟨B y, F (B y), rfl, Prod.ext (B.symm_apply_apply y) ?_⟩
      change A (F (B y)) + C (B.symm (B y)) = z
      rw [B.symm_apply_apply, hyz]
  let E := prodTransposeEquiv 𝒜.linear
  have hE_snd : ∀ p q : (Fin n → ZMod 2) × (Fin m → ZMod 2), p.2 = q.2 → (E p).2 = (E q).2 := by
    intro p q hpq
    ext k
    change prodDot p (𝒜.linear (0, Pi.single k 1)) = prodDot q (𝒜.linear (0, Pi.single k 1))
    have h0 : 𝒜.linear (0, Pi.single k 1) = (0, A.linear (Pi.single k 1)) := by
      ext i <;> simp [𝒜, 𝒜lin]
    rw [h0, prodDot_def, prodDot_def, dotProduct_zero, dotProduct_zero, zero_add, zero_add, hpq]
  let ψmap : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := fun v ↦ (E (0, v)).2
      map_add' := fun v₁ v₂ ↦ by
        have hp : (0, v₁ + v₂) = (0, v₁) + ((0 : Fin n → ZMod 2), v₂) := by simp
        rw [hp, map_add, Prod.snd_add]
      map_smul' := fun c v ↦ by
        have hp : (0, c • v) = c • ((0 : Fin n → ZMod 2), v) := by simp
        rw [hp, map_smul]
        rfl }
  have hψ_inj : Function.Injective ψmap := by
    intro v₁ v₂ hv
    have hv' : ψmap (v₁ - v₂) = 0 := by
      rw [map_sub, hv, sub_self]
    have h0' : (E (0, v₁ - v₂)).2 = 0 := hv'
    have hkill : ∀ y : Fin m → ZMod 2, (v₁ - v₂) ⬝ᵥ (A.linear y) = 0 := fun y ↦ by
      have hdot := prodDot_left_prodTransposeEquiv 𝒜.linear (0, v₁ - v₂) (0, y)
      have h𝒜0 : 𝒜.linear (0, y) = (0, A.linear y) := by
        ext i <;> simp [𝒜, 𝒜lin]
      rw [h𝒜0, prodDot_def, prodDot_def, dotProduct_zero, dotProduct_zero, zero_add, zero_add]
        at hdot
      dsimp only at hdot
      rw [h0', zero_dotProduct] at hdot
      exact hdot
    have hzero : v₁ - v₂ = 0 := by
      ext j
      have hj := hkill (A.linear.symm (Pi.single j 1))
      rw [A.linear.apply_symm_apply] at hj
      simpa [dotProduct_single] using hj
    exact sub_eq_zero.mp hzero
  have hE_proj : ∀ p : (Fin n → ZMod 2) × (Fin m → ZMod 2), (E p).2 = ψmap p.2 := fun p ↦
    hE_snd p (0, p.2) rfl
  have hthick : ∀ V : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin m → ZMod 2)),
      subspaceThickness (V.map E.toLinearMap) = subspaceThickness V := fun V ↦ by
    let π₂ := LinearMap.snd (ZMod 2) (Fin n → ZMod 2) (Fin m → ZMod 2)
    have hcomp : (π₂.comp E.toLinearMap) = ψmap.comp π₂ :=
      LinearMap.ext fun p ↦ hE_proj p
    rw [subspaceThickness_def, subspaceThickness_def, ← Submodule.map_comp, hcomp,
      Submodule.map_comp]
    exact (Submodule.equivMapOfInjective ψmap hψ_inj (V.map π₂)).finrank_eq.symm
  rw [thicknessCount_def, thicknessCount_def]
  refine (Finset.card_bij (fun V _ ↦ V.map E.toLinearMap) (fun V hV ↦ ?_)
    (fun V₁ _ V₂ _ hEq ↦ ?_) (fun W hW ↦ ?_)).symm
  · rw [Finset.mem_filter, mem_walshZeroSubspaces_iff] at hV ⊢
    refine ⟨⟨?_, ?_⟩, (hthick V).trans hV.2⟩
    · rw [LinearEquiv.finrank_map_eq E V, hV.1.1]
    · rintro _ ⟨p, hp, rfl⟩
      exact (mem_walshZeroes_iff_of_graphSet_image_eq h𝒜 p).mp (hV.1.2 hp)
  · ext p
    have hmem : E p ∈ V₁.map E.toLinearMap ↔ E p ∈ V₂.map E.toLinearMap := by rw [hEq]
    simpa only [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply] using hmem
  · refine ⟨W.map E.symm.toLinearMap, ?_, ?_⟩
    · rw [Finset.mem_filter, mem_walshZeroSubspaces_iff] at hW ⊢
      have hW' : (W.map E.symm.toLinearMap).map E.toLinearMap = W := by
        ext p
        simp
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [LinearEquiv.finrank_map_eq E.symm W, hW.1.1]
      · rintro p hp
        rw [SetLike.mem_coe, Submodule.mem_map_equiv, LinearEquiv.symm_symm] at hp
        exact (mem_walshZeroes_iff_of_graphSet_image_eq h𝒜 p).mpr (hW.1.2 hp)
      · rw [← hthick (W.map E.symm.toLinearMap), hW', hW.2]
    · ext p
      simp

/-- Extended-affine equivalence preserves the thickness spectrum. -/
theorem IsExtendedAffineEquiv.thicknessSpectrum_eq {n m : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (h : IsExtendedAffineEquiv F G) :
    thicknessSpectrum F = thicknessSpectrum G := by
  ext j
  rw [count_thicknessSpectrum, count_thicknessSpectrum]
  exact h.thicknessCount_eq j

end ThicknessSpectrumAndSubspaceCount

section SigmaMultiplicities

/-- The multiset $\Sigma_k^F(t)$ of sums $\sum_{x \in S} F(x)$ over all $k$-element subsets
$S \subseteq \mathbb{F}_2^n$ with $\sum_{x \in S} x = t$. -/
def sigmaSumMultiset {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (k : ℕ) (t : Fin n → ZMod 2) : Multiset (Fin m → ZMod 2) :=
  (((Finset.univ : Finset (Fin n → ZMod 2)).powersetCard k).filter
    fun S ↦ ∑ x ∈ S, x = t).val.map fun S ↦ ∑ x ∈ S, F x

lemma sigmaSumMultiset_def {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (k : ℕ) (t : Fin n → ZMod 2) :
    sigmaSumMultiset F k t =
      (((Finset.univ : Finset (Fin n → ZMod 2)).powersetCard k).filter
        fun S ↦ ∑ x ∈ S, x = t).val.map fun S ↦ ∑ x ∈ S, F x :=
  rfl

/-- Kaleyski's $\Sigma^k$-multiplicities of $F$: the multiset of multiplicities of elements of
$\mathbb{F}_2^m$ in $\Sigma_k^F(0)$. -/
def sigmaMultiplicities {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (k : ℕ) : Multiset ℕ :=
  (Finset.univ : Finset (Fin m → ZMod 2)).val.map fun y ↦ (sigmaSumMultiset F k 0).count y

lemma sigmaMultiplicities_def {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (k : ℕ) :
    sigmaMultiplicities F k =
      (Finset.univ : Finset (Fin m → ZMod 2)).val.map fun y ↦
        (sigmaSumMultiset F k 0).count y :=
  rfl

private lemma even_nsmul_zmod2 {α : Type*} [AddCommGroup α] [Module (ZMod 2) α]
    {k : ℕ} (hk : Even k) (a : α) : k • a = 0 := by
  rcases hk with ⟨r, rfl⟩
  rw [← two_mul r, mul_nsmul', two_nsmul, add_self_zmod2]

/-- For an extended-affine transform $G = A \circ F \circ B + C$ and even $k$, $\Sigma_k^G(0)$
equals the image of $\Sigma_k^F(0)$ under the linear part $A_0$. -/
theorem sigmaSumMultiset_ea_zero {n m : ℕ}
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (A : (Fin m → ZMod 2) ≃ᵃ[ZMod 2] (Fin m → ZMod 2))
    (B : (Fin n → ZMod 2) ≃ᵃ[ZMod 2] (Fin n → ZMod 2))
    (C : (Fin n → ZMod 2) →ᵃ[ZMod 2] (Fin m → ZMod 2))
    {k : ℕ} (hk : Even k) :
    sigmaSumMultiset (fun x ↦ A (F (B x)) + C x) k 0 =
      (sigmaSumMultiset F k 0).map A.linear := by
  let sF : Finset (Finset (Fin n → ZMod 2)) :=
    ((Finset.univ : Finset (Fin n → ZMod 2)).powersetCard k).filter fun S ↦ ∑ x ∈ S, x = 0
  let sG : Finset (Finset (Fin n → ZMod 2)) :=
    ((Finset.univ : Finset (Fin n → ZMod 2)).powersetCard k).filter fun S ↦ ∑ x ∈ S, x = 0
  have hsum_img : ∀ S : Finset (Fin n → ZMod 2), S.card = k → ∑ x ∈ S, x = 0 →
      ∑ y ∈ S.image B, y = 0 := fun S hSk hS0 ↦ by
    rw [Finset.sum_image (fun x _ y _ hxy ↦ B.injective hxy)]
    have hdec : ∀ x, B x = B.linear x + B 0 := fun x ↦ AffineEquiv.apply_eq_linear_add B x
    rw [Finset.sum_congr rfl (fun x _ ↦ hdec x), Finset.sum_add_distrib, Finset.sum_const, hSk,
      even_nsmul_zmod2 hk, add_zero, ← map_sum, hS0, map_zero]
  have hmap_mem : ∀ S ∈ sG, S.image B ∈ sF := fun S hS ↦ by
    simp only [sG, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
    simp only [sF, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨(Finset.card_image_of_injective S B.injective).trans hS.1, hsum_img S hS.1 hS.2⟩
  have hinj : Function.Injective (fun S : Finset (Fin n → ZMod 2) ↦ S.image B) :=
    fun S₁ S₂ h ↦ Finset.image_injective B.injective h
  have hsurj : (sG.image fun S ↦ S.image B) = sF := by
    ext T
    rw [Finset.mem_image]
    constructor
    · rintro ⟨S, hS, rfl⟩
      exact hmap_mem S hS
    · intro hT
      simp only [sF, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
      refine ⟨T.image B.symm, ?_, ?_⟩
      · simp only [sG, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        refine ⟨(Finset.card_image_of_injective T B.symm.injective).trans hT.1, ?_⟩
        rw [Finset.sum_image (fun x _ y _ hxy ↦ B.symm.injective hxy)]
        have hdec : ∀ y, B.symm y = B.symm.linear y + B.symm 0 :=
          fun y ↦ AffineEquiv.apply_eq_linear_add B.symm y
        rw [Finset.sum_congr rfl (fun y _ ↦ hdec y), Finset.sum_add_distrib, Finset.sum_const,
          hT.1, even_nsmul_zmod2 hk, add_zero, ← map_sum, hT.2, map_zero]
      · ext x
        simp
  have hsum_val : ∀ S : Finset (Fin n → ZMod 2), S.card = k → ∑ x ∈ S, x = 0 →
      (∑ x ∈ S, (A (F (B x)) + C x)) = A.linear (∑ y ∈ S.image B, F y) := fun S hSk hS0 ↦ by
    have hA : ∀ z, A z = A.linear z + A 0 := fun z ↦ AffineEquiv.apply_eq_linear_add A z
    have hC : ∀ x, C x = C.linear x + C 0 := fun x ↦ congrFun C.decomp x
    rw [Finset.sum_add_distrib]
    have h1 : ∑ x ∈ S, A (F (B x)) = A.linear (∑ y ∈ S.image B, F y) := by
      rw [Finset.sum_congr rfl (fun x _ ↦ hA (F (B x))), Finset.sum_add_distrib, Finset.sum_const,
        hSk, even_nsmul_zmod2 hk, add_zero, ← map_sum,
        ← Finset.sum_image (fun x _ y _ hxy ↦ B.injective hxy)]
    have h2 : ∑ x ∈ S, C x = 0 := by
      rw [Finset.sum_congr rfl (fun x _ ↦ hC x), Finset.sum_add_distrib, Finset.sum_const, hSk,
        even_nsmul_zmod2 hk, add_zero, ← map_sum, hS0, map_zero]
    rw [h1, h2, add_zero]
  have hmult : sG.val.map (fun S ↦ S.image B) = sF.val := by
    have hmap : (sG.map ⟨fun S ↦ S.image B, hinj⟩).val = sF.val := by
      congr 1
      ext T
      rw [Finset.mem_map]
      simpa using (congrArg (T ∈ ·) hsurj)
    simpa [Finset.map_val] using hmap
  calc
    sigmaSumMultiset (fun x ↦ A (F (B x)) + C x) k 0
      = sG.val.map (fun S ↦ ∑ x ∈ S, (A (F (B x)) + C x)) := rfl
    _ = sG.val.map (fun S ↦ A.linear (∑ y ∈ S.image B, F y)) := by
        refine Multiset.map_congr rfl fun S hS ↦ ?_
        rw [Finset.mem_val] at hS
        simp only [sG, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          at hS
        exact hsum_val S hS.1 hS.2
    _ = (sG.val.map (fun S ↦ S.image B)).map (fun T ↦ A.linear (∑ y ∈ T, F y)) := by
        rw [Multiset.map_map]
        rfl
    _ = (sigmaSumMultiset F k 0).map A.linear := by
        rw [hmult, sigmaSumMultiset_def, Multiset.map_map]
        rfl

/-- Extended-affine equivalence preserves Kaleyski's $\Sigma^k$-multiplicities for every even
$k$. -/
theorem IsExtendedAffineEquiv.sigmaMultiplicities_eq {n m : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (h : IsExtendedAffineEquiv F G)
    {k : ℕ} (hk : Even k) :
    sigmaMultiplicities F k = sigmaMultiplicities G k := by
  rcases (isExtendedAffineEquiv_def _ _).mp h with ⟨A, B, C, rfl⟩
  rw [sigmaMultiplicities_def, sigmaMultiplicities_def, sigmaSumMultiset_ea_zero F A B C hk]
  have hcount : ∀ y : Fin m → ZMod 2,
      ((sigmaSumMultiset F k 0).map A.linear).count (A.linear y) =
        (sigmaSumMultiset F k 0).count y := fun y ↦ by
    rw [Multiset.count_map_eq_count' _ _ A.linear.injective]
  have huniv : (Finset.univ : Finset (Fin m → ZMod 2)).val.map (A.linear : _ → _) =
      (Finset.univ : Finset (Fin m → ZMod 2)).val := by
    have hm : (Finset.univ : Finset (Fin m → ZMod 2)).map A.linear.toEquiv.toEmbedding =
        Finset.univ := Finset.map_univ_equiv A.linear.toEquiv
    have hv := congrArg Finset.val hm
    rwa [Finset.map_val] at hv
  symm
  calc
    (Finset.univ : Finset (Fin m → ZMod 2)).val.map
        (fun y ↦ ((sigmaSumMultiset F k 0).map A.linear).count y)
      = ((Finset.univ : Finset (Fin m → ZMod 2)).val.map (A.linear : _ → _)).map
          (fun y ↦ ((sigmaSumMultiset F k 0).map A.linear).count y) := by rw [huniv]
    _ = (Finset.univ : Finset (Fin m → ZMod 2)).val.map
          (fun y ↦ ((sigmaSumMultiset F k 0).map A.linear).count (A.linear y)) := by
        rw [Multiset.map_map]
        rfl
    _ = (Finset.univ : Finset (Fin m → ZMod 2)).val.map
          (fun y ↦ (sigmaSumMultiset F k 0).count y) :=
        Multiset.map_congr rfl fun y _ ↦ hcount y

end SigmaMultiplicities

section BentComponentSubspaces

/-- Predicate asserting that $b \in \mathbb{F}_2^m \setminus \{0\}$ defines a bent component
$x \mapsto b \cdot F(x)$ of $F$, meaning $|W_F(a, b)|^2 = 2^n$ (equivalently
$W_F(a, b) = \pm 2^{n/2}$) for all $a \in \mathbb{F}_2^n$. -/
def IsBentComponent {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (b : Fin m → ZMod 2) : Prop :=
  b ≠ 0 ∧ ∀ a : Fin n → ZMod 2, (walshTransform F a b) ^ 2 = (2 ^ n : ℤ)

lemma isBentComponent_def {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (b : Fin m → ZMod 2) :
    IsBentComponent F b ↔ b ≠ 0 ∧ ∀ a : Fin n → ZMod 2, (walshTransform F a b) ^ 2 = (2 ^ n : ℤ) :=
  Iff.rfl

private lemma boolSign_beq_one_eq_zmod2Sign (z : ZMod 2) :
    CommunicationComplexity.boolSign (z == 1) = zmod2Sign z := by
  rcases zmod2_cases z with rfl | rfl
  · rw [show ((0 : ZMod 2) == 1) = false by decide,
      CommunicationComplexity.boolSign_false, zmod2Sign_zero]
  · rw [show ((1 : ZMod 2) == 1) = true by decide,
      CommunicationComplexity.boolSign_true, zmod2Sign_one]

/-- Bridge between `Papers.arxiv_2103_00078.IsBentComponent` and `BooleanFunction.IsBentFunction`
on the component Boolean function $x \mapsto b \cdot F(\iota_n(x))$. -/
theorem isBentComponent_iff_isBentFunction {n m : ℕ}
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) {b : Fin m → ZMod 2} (hb : b ≠ 0) :
    IsBentComponent F b ↔
      IsBentFunction (fun x : Fin n → Bool ↦ dotProduct b (F (boolVecEquivZMod2 n x)) == 1) := by
  have hW : ∀ ω : Fin n → Bool,
      walshHadamardTransform
          (fun x : Fin n → Bool ↦ dotProduct b (F (boolVecEquivZMod2 n x)) == 1) ω =
        (2 : ℝ) ^ (-(n : ℝ) / 2) *
          (walshTransform F (boolVecEquivZMod2 n ω) b : ℝ) := fun ω ↦ by
    rw [walshHadamardTransform_def, walshTransform_def, Int.cast_sum]
    congr 1
    rw [← (boolVecEquivZMod2 n).sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hwc : CommunicationComplexity.walshChar (boolSupport x) ω =
        zmod2Sign (dotProduct (boolVecEquivZMod2 n ω) (boolVecEquivZMod2 n x)) := by
      rw [walshChar_boolSupport_eq_prod, dotProduct]
      have hprod : ∀ (s : Finset (Fin n)) (g : Fin n → ZMod 2),
          (∏ i ∈ s, CommunicationComplexity.boolSign (g i == 1)) =
            zmod2Sign (∑ i ∈ s, g i) := fun s g ↦ by
        induction s using Finset.induction_on with
        | empty => simp [zmod2Sign_zero]
        | @insert j t hjt ih =>
          rw [Finset.prod_insert hjt, Finset.sum_insert hjt, ih, zmod2Sign_add,
            boolSign_beq_one_eq_zmod2Sign]
      rw [← hprod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [boolVecEquivZMod2_apply, boolVecEquivZMod2_apply]
      congr 1
      cases x i <;> cases ω i <;> decide
    have hfc := boolSign_beq_one_eq_zmod2Sign (dotProduct b (F (boolVecEquivZMod2 n x)))
    rw [hwc, hfc, ← zmod2Sign_add, add_comm (dotProduct b _), signZMod2_cast_eq_zmod2Sign]
  have hsq : ∀ ω : Fin n → Bool,
      |walshHadamardTransform
          (fun x : Fin n → Bool ↦ dotProduct b (F (boolVecEquivZMod2 n x)) == 1) ω| = 1 ↔
        (walshTransform F (boolVecEquivZMod2 n ω) b) ^ 2 = (2 ^ n : ℤ) := fun ω ↦ by
    rw [hW ω]
    have hpow : ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 = ((2 ^ n : ℝ))⁻¹ := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(n : ℝ) / 2)) 2,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
      have hexp : -(n : ℝ) / 2 * ((2 : ℕ) : ℝ) = -(n : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_neg (by positivity), Real.rpow_natCast]
    have hiff : |(2 : ℝ) ^ (-(n : ℝ) / 2) * (walshTransform F (boolVecEquivZMod2 n ω) b : ℝ)| = 1 ↔
        ((walshTransform F (boolVecEquivZMod2 n ω) b : ℝ)) ^ 2 = (2 : ℝ) ^ n := by
      have habs : ∀ r : ℝ, |r| = 1 ↔ r ^ 2 = 1 := fun r ↦ by
        rw [← sq_abs r]
        constructor
        · intro hr; rw [hr, one_pow]
        · intro hr
          rcases sq_eq_one_iff.mp hr with h1 | hneg
          · exact h1
          · linarith [abs_nonneg r]
      rw [habs, mul_pow, hpow]
      have hpos : (2 : ℝ) ^ n ≠ 0 := by positivity
      constructor <;> intro h
      · have hmul := congrArg ((2 : ℝ) ^ n * ·) h
        simpa [← mul_assoc, mul_inv_cancel₀ hpos] using hmul
      · rw [h, inv_mul_cancel₀ hpos]
    rw [hiff]
    exact_mod_cast Iff.rfl
  rw [isBentComponent_def, isBentFunction_iff, and_iff_right hb]
  constructor
  · intro h ω
    exact (hsq ω).mpr (h (boolVecEquivZMod2 n ω))
  · intro h a
    have ha := h ((boolVecEquivZMod2 n).symm a)
    rw [hsq, Equiv.apply_symm_apply] at ha
    exact ha

/-- Finite set of $d$-dimensional subspaces of $\mathbb{F}_2^m$ whose nonzero elements are all
bent components of $F$. -/
noncomputable def bentComponentSubspaces {n m : ℕ}
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (d : ℕ) :
    Finset (Submodule (ZMod 2) (Fin m → ZMod 2)) := by
  classical
  exact (@Finset.univ (Submodule (ZMod 2) (Fin m → ZMod 2)) (Fintype.ofFinite _)).filter fun V ↦
    Module.finrank (ZMod 2) V = d ∧ ∀ b ∈ V, b ≠ 0 → IsBentComponent F b

/-- Number of $d$-dimensional subspaces of $\mathbb{F}_2^m$ contained (away from $0$) in the set
of bent components of $F$. -/
noncomputable def bentComponentSubspaceCount {n m : ℕ}
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (d : ℕ) : ℕ :=
  #(bentComponentSubspaces F d)

/-- Finite set of $d$-dimensional subspaces of $\mathbb{F}_2^m$ whose nonzero elements are all
non-bent components of $F$. -/
noncomputable def nonBentComponentSubspaces {n m : ℕ}
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (d : ℕ) :
    Finset (Submodule (ZMod 2) (Fin m → ZMod 2)) := by
  classical
  exact (@Finset.univ (Submodule (ZMod 2) (Fin m → ZMod 2)) (Fintype.ofFinite _)).filter fun V ↦
    Module.finrank (ZMod 2) V = d ∧ ∀ b ∈ V, b ≠ 0 → ¬ IsBentComponent F b

/-- Number of $d$-dimensional subspaces of $\mathbb{F}_2^m$ contained (away from $0$) in the set
of non-bent components of $F$. -/
noncomputable def nonBentComponentSubspaceCount {n m : ℕ}
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (d : ℕ) : ℕ :=
  #(nonBentComponentSubspaces F d)

private lemma mem_bentComponentSubspaces_iff {n m : ℕ}
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (d : ℕ)
    (V : Submodule (ZMod 2) (Fin m → ZMod 2)) :
    V ∈ bentComponentSubspaces F d ↔
      Module.finrank (ZMod 2) V = d ∧ ∀ b ∈ V, b ≠ 0 → IsBentComponent F b := by
  rw [bentComponentSubspaces]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma mem_nonBentComponentSubspaces_iff {n m : ℕ}
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (d : ℕ)
    (V : Submodule (ZMod 2) (Fin m → ZMod 2)) :
    V ∈ nonBentComponentSubspaces F d ↔
      Module.finrank (ZMod 2) V = d ∧ ∀ b ∈ V, b ≠ 0 → ¬ IsBentComponent F b := by
  rw [nonBentComponentSubspaces]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma exists_linearEquiv_isBentComponent_iff {n m : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (h : IsExtendedAffineEquiv F G) :
    ∃ ψ : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2),
      ∀ b : Fin m → ZMod 2, IsBentComponent G b ↔ IsBentComponent F (ψ b) := by
  rcases (isExtendedAffineEquiv_def _ _).mp h with ⟨A, B, C, rfl⟩
  let Gfun : (Fin n → ZMod 2) → (Fin m → ZMod 2) := fun x ↦ A (F (B x)) + C x
  let 𝒜lin : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ₗ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2)) :=
    { toFun := fun p ↦ (B.symm.linear p.1, A.linear p.2 + C.linear (B.symm.linear p.1))
      map_add' := fun p q ↦ by ext <;> simp [map_add, add_assoc, add_left_comm]
      map_smul' := fun c p ↦ by ext <;> simp [map_smul, smul_add]
      invFun := fun q ↦ (B.linear q.1, A.symm.linear (q.2 - C.linear q.1))
      left_inv := fun ⟨x, y⟩ ↦ by ext <;> simp
      right_inv := fun ⟨x, y⟩ ↦ by ext <;> simp }
  let 𝒜 : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ᵃ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2)) :=
    { toFun := fun p ↦ (B.symm p.1, A p.2 + C (B.symm p.1))
      invFun := fun q ↦ (B q.1, A.symm (q.2 - C q.1))
      left_inv := fun ⟨x, y⟩ ↦ by ext <;> simp
      right_inv := fun ⟨x, y⟩ ↦ by ext <;> simp
      linear := 𝒜lin
      map_vadd' := fun ⟨x, y⟩ ⟨v, w⟩ ↦ by
        have hB : B.symm (v + x) = B.symm.linear v + B.symm x := by
          simpa [vadd_eq_add] using B.symm.map_vadd x v
        have hA : A (w + y) = A.linear w + A y := by
          simpa [vadd_eq_add] using A.map_vadd y w
        have hC : ∀ u z, C (u + z) = C.linear u + C z := fun u z ↦ by
          simpa [vadd_eq_add] using C.map_vadd z u
        change (B.symm (v + x), A (w + y) + C (B.symm (v + x))) =
          (B.symm.linear v, A.linear w + C.linear (B.symm.linear v)) +
            (B.symm x, A y + C (B.symm x))
        refine Prod.ext hB ?_
        change A (w + y) + C (B.symm (v + x)) =
          A.linear w + C.linear (B.symm.linear v) + (A y + C (B.symm x))
        rw [hA, hB, hC]
        abel }
  have h𝒜 : 𝒜 '' graphSet F = graphSet Gfun := by
    ext ⟨y, z⟩
    simp only [Set.mem_image, mem_graphSet_iff, Prod.exists]
    constructor
    · rintro ⟨x, y₀, hy₀, hxy⟩
      have h1 : B.symm x = y := congrArg Prod.fst hxy
      have h2 : A y₀ + C (B.symm x) = z := congrArg Prod.snd hxy
      have hx : x = B y := B.symm_apply_eq.mp h1
      rw [← h2, h1, ← hy₀, hx]
    · intro hyz
      refine ⟨B y, F (B y), rfl, Prod.ext (B.symm_apply_apply y) ?_⟩
      change A (F (B y)) + C (B.symm (B y)) = z
      dsimp only [Gfun] at hyz
      rw [B.symm_apply_apply, hyz]
  let E := prodTransposeEquiv 𝒜.linear
  have hE_snd : ∀ a : Fin n → ZMod 2, ∀ b : Fin m → ZMod 2, (E (a, b)).2 = (E (0, b)).2 := by
    intro a b
    ext k
    change prodDot (a, b) (𝒜.linear (0, Pi.single k 1)) =
      prodDot (0, b) (𝒜.linear (0, Pi.single k 1))
    have h0 : 𝒜.linear (0, Pi.single k 1) = (0, A.linear (Pi.single k 1)) := by
      ext i <;> simp [𝒜, 𝒜lin]
    rw [h0, prodDot_def, prodDot_def, dotProduct_zero, dotProduct_zero]
  let ψmap : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := fun b ↦ (E (0, b)).2
      map_add' := fun b₁ b₂ ↦ by
        have hp : (0, b₁ + b₂) = (0, b₁) + ((0 : Fin n → ZMod 2), b₂) := by simp
        rw [hp, map_add, Prod.snd_add]
      map_smul' := fun c b ↦ by
        have hp : (0, c • b) = c • ((0 : Fin n → ZMod 2), b) := by simp
        rw [hp, map_smul]
        rfl }
  have hψ_inj : Function.Injective ψmap := by
    intro b₁ b₂ hb
    have h0' : (E (0, b₁ - b₂)).2 = 0 := by
      change ψmap (b₁ - b₂) = 0
      rw [map_sub, hb, sub_self]
    have hkill : ∀ y : Fin m → ZMod 2, (b₁ - b₂) ⬝ᵥ (A.linear y) = 0 := fun y ↦ by
      have hdot := prodDot_left_prodTransposeEquiv 𝒜.linear (0, b₁ - b₂) (0, y)
      have h𝒜0 : 𝒜.linear (0, y) = (0, A.linear y) := by
        ext i <;> simp [𝒜, 𝒜lin]
      rw [h𝒜0, prodDot_def, prodDot_def, dotProduct_zero, dotProduct_zero, zero_add, zero_add]
        at hdot
      dsimp only at hdot
      rw [h0', zero_dotProduct] at hdot
      exact hdot
    have hzero : b₁ - b₂ = 0 := by
      ext j
      have hj := hkill (A.linear.symm (Pi.single j 1))
      rw [A.linear.apply_symm_apply] at hj
      simpa [dotProduct_single] using hj
    exact sub_eq_zero.mp hzero
  have hψ_bij : Function.Bijective ψmap :=
    (Finite.injective_iff_bijective).mp hψ_inj
  let ψ : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
    LinearEquiv.ofBijective ψmap hψ_bij
  refine ⟨ψ, fun b ↦ ?_⟩
  have hbij_first : Function.Bijective (fun a : Fin n → ZMod 2 ↦ (E (a, b)).1) := by
    refine (Finite.injective_iff_bijective).mp fun a₁ a₂ ha ↦ ?_
    have heq : E (a₁, b) = E (a₂, b) := Prod.ext ha ((hE_snd a₁ b).trans (hE_snd a₂ b).symm)
    exact congrArg Prod.fst (E.injective heq)
  rw [isBentComponent_def, isBentComponent_def]
  have hne : b ≠ 0 ↔ ψ b ≠ 0 := (map_ne_zero_iff ψ ψ.injective).symm
  rw [hne]
  refine and_congr Iff.rfl ?_
  have hsq : ∀ a : Fin n → ZMod 2,
      (walshTransform Gfun a b) ^ 2 = (walshTransform F (E (a, b)).1 (ψ b)) ^ 2 := fun a ↦ by
    rw [walshTransform_of_graphSet_image_eq h𝒜 a b, mul_pow]
    have hsign_sq : (signZMod2 (prodDot (a, b) (𝒜 0))) ^ 2 = 1 := by
      rcases zmod2_cases (prodDot (a, b) (𝒜 0)) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hsign_sq, one_mul]
    congr 2
    exact hE_snd a b
  constructor
  · intro hg a'
    obtain ⟨a, rfl⟩ := hbij_first.2 a'
    rw [← hsq a]
    exact hg a
  · intro hf a
    rw [hsq a]
    exact hf _

/-- Extended-affine equivalence preserves the number of $d$-dimensional subspaces of bent
components. -/
theorem IsExtendedAffineEquiv.bentComponentSubspaceCount_eq {n m : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (h : IsExtendedAffineEquiv F G) (d : ℕ) :
    bentComponentSubspaceCount F d = bentComponentSubspaceCount G d := by
  obtain ⟨ψ, hψ⟩ := exists_linearEquiv_isBentComponent_iff h
  rw [bentComponentSubspaceCount, bentComponentSubspaceCount]
  refine (Finset.card_bij (fun V _ ↦ V.map ψ.toLinearMap) (fun V hV ↦ ?_)
    (fun V₁ _ V₂ _ hEq ↦ ?_) (fun W hW ↦ ?_)).symm
  · rw [mem_bentComponentSubspaces_iff] at hV ⊢
    refine ⟨(LinearEquiv.finrank_map_eq ψ V).trans hV.1, fun b' hb' hb'ne ↦ ?_⟩
    rw [Submodule.mem_map_equiv] at hb'
    rw [← ψ.apply_symm_apply b']
    exact (hψ _).mp (hV.2 _ hb' (fun h0 ↦ hb'ne (by rw [← ψ.apply_symm_apply b', h0, map_zero])))
  · ext b
    have hmem : ψ b ∈ V₁.map ψ.toLinearMap ↔ ψ b ∈ V₂.map ψ.toLinearMap := by rw [hEq]
    simpa only [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply] using hmem
  · refine ⟨W.map ψ.symm.toLinearMap, ?_, ?_⟩
    · rw [mem_bentComponentSubspaces_iff] at hW ⊢
      refine ⟨(LinearEquiv.finrank_map_eq ψ.symm W).trans hW.1, fun b hb hbne ↦ ?_⟩
      rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm] at hb
      exact (hψ b).mpr (hW.2 _ hb ((map_ne_zero_iff ψ ψ.injective).mpr hbne))
    · ext b
      simp

/-- Extended-affine equivalence preserves the number of $d$-dimensional subspaces of non-bent
components. -/
theorem IsExtendedAffineEquiv.nonBentComponentSubspaceCount_eq {n m : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (h : IsExtendedAffineEquiv F G) (d : ℕ) :
    nonBentComponentSubspaceCount F d = nonBentComponentSubspaceCount G d := by
  obtain ⟨ψ, hψ⟩ := exists_linearEquiv_isBentComponent_iff h
  rw [nonBentComponentSubspaceCount, nonBentComponentSubspaceCount]
  refine (Finset.card_bij (fun V _ ↦ V.map ψ.toLinearMap) (fun V hV ↦ ?_)
    (fun V₁ _ V₂ _ hEq ↦ ?_) (fun W hW ↦ ?_)).symm
  · rw [mem_nonBentComponentSubspaces_iff] at hV ⊢
    refine ⟨(LinearEquiv.finrank_map_eq ψ V).trans hV.1, fun b' hb' hb'ne ↦ ?_⟩
    rw [Submodule.mem_map_equiv] at hb'
    have hnot : ¬ IsBentComponent G (ψ.symm b') :=
      hV.2 _ hb' (fun h0 ↦ hb'ne (by rw [← ψ.apply_symm_apply b', h0, map_zero]))
    intro hbent
    rw [← ψ.apply_symm_apply b', ← hψ (ψ.symm b')] at hbent
    exact hnot hbent
  · ext b
    have hmem : ψ b ∈ V₁.map ψ.toLinearMap ↔ ψ b ∈ V₂.map ψ.toLinearMap := by rw [hEq]
    simpa only [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply] using hmem
  · refine ⟨W.map ψ.symm.toLinearMap, ?_, ?_⟩
    · rw [mem_nonBentComponentSubspaces_iff] at hW ⊢
      refine ⟨(LinearEquiv.finrank_map_eq ψ.symm W).trans hW.1, fun b hb hbne ↦ ?_⟩
      rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm] at hb
      intro hbent
      exact hW.2 (ψ b) hb ((map_ne_zero_iff ψ ψ.injective).mpr hbne) ((hψ b).mp hbent)
    · ext b
      simp

end BentComponentSubspaces

section AdmissibleSubspacesAndPermutations

private lemma bijective_iff_forall_sum_signZMod2_dotProduct_eq_zero {n : ℕ}
    (f : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    Function.Bijective f ↔
      ∀ a : Fin n → ZMod 2, a ≠ 0 → ∑ x : Fin n → ZMod 2, signZMod2 (dotProduct a (f x)) = 0 := by
  classical
  let c : (Fin n → ZMod 2) → ℝ :=
    fun y ↦ (#(Finset.univ.filter fun x : Fin n → ZMod 2 ↦ f x = y) : ℝ)
  have hwf : ∀ a : Fin n → ZMod 2,
      walshFourier c (dotProductDualEquiv n a) =
        (2 ^ n : ℝ)⁻¹ * ∑ x : Fin n → ZMod 2, (signZMod2 (dotProduct a (f x)) : ℝ) := fun a ↦ by
    rw [walshFourier_apply]
    have hcard : (Fintype.card (Fin n → ZMod 2) : ℝ) = (2 ^ n : ℝ) := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      norm_cast
    rw [hcard]
    congr 1
    have hsum_y : ∑ y : Fin n → ZMod 2, c y * zmod2Sign (dotProductDualEquiv n a y) =
        ∑ y : Fin n → ZMod 2,
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ f x = y),
            (signZMod2 (dotProduct a (f x)) : ℝ) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hcon : ∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ f x = y),
            (signZMod2 (dotProduct a (f x)) : ℝ) =
          c y * zmod2Sign (dotProductDualEquiv n a y) := by
        rw [Finset.sum_congr rfl fun x hx ↦ ?_]
        · rw [Finset.sum_const, nsmul_eq_mul]
        · have hfx : f x = y := (Finset.mem_filter.mp hx).2
          rw [hfx, signZMod2_cast_eq_zmod2Sign, dotProductDualEquiv_apply]
      exact hcon.symm
    rw [hsum_y]
    have hpart : (∑ y : Fin n → ZMod 2,
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ f x = y),
            (signZMod2 (dotProduct a (f x)) : ℝ)) =
        ∑ x : Fin n → ZMod 2, (signZMod2 (dotProduct a (f x)) : ℝ) := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext x
        simp
      · intro y₁ _ y₂ _ hy
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rw [Finset.mem_filter] at hx₁ hx₂
        exact hy (hx₁.2.symm.trans hx₂.2)
    exact hpart
  have hwf0 : walshFourier c 0 = 1 := by
    have heq0 : (0 : Module.Dual (ZMod 2) (Fin n → ZMod 2)) = dotProductDualEquiv n 0 := by
      rw [map_zero]
    rw [heq0, hwf 0]
    have hsum1 : (∑ x : Fin n → ZMod 2, (signZMod2 (dotProduct 0 (f x)) : ℝ)) = 2 ^ n := by
      simp [Finset.sum_const, ZMod.card, Fintype.card_fin]
    rw [hsum1, inv_mul_cancel₀ (by positivity)]
  constructor
  · intro hf a ha
    have hc1 : c = fun _ ↦ 1 := by
      ext y
      have hcard1 : #(Finset.univ.filter fun x : Fin n → ZMod 2 ↦ f x = y) = 1 := by
        rw [Finset.card_eq_one]
        obtain ⟨x₀, rfl⟩ := hf.2 y
        refine ⟨x₀, ?_⟩
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hx ↦ hf.1 hx, fun hx ↦ hx ▸ rfl⟩
      simp [c, hcard1]
    have hγ : dotProductDualEquiv n a ≠ 0 :=
      (map_ne_zero_iff (dotProductDualEquiv n) (dotProductDualEquiv n).injective).mpr ha
    have h0 := walshFourier_const_of_ne (G := Fin n → ZMod 2) (1 : ℝ) hγ
    rw [← hc1, hwf a, mul_eq_zero] at h0
    rcases h0 with hinv | hsum
    · exact absurd hinv (inv_ne_zero (by positivity))
    · rw [← Int.cast_sum] at hsum
      exact Int.cast_eq_zero.mp hsum
  · intro hall
    let _ : Fintype (Module.Dual (ZMod 2) (Fin n → ZMod 2)) :=
      Fintype.ofEquiv _ (dotProductDualEquiv n).toEquiv
    have hcy : ∀ y : Fin n → ZMod 2, c y = 1 := fun y ↦ by
      rw [← sum_walshFourier_mul_zmod2Sign c y]
      rw [← (dotProductDualEquiv n).toEquiv.sum_comp
        fun γ ↦ walshFourier c γ * zmod2Sign (γ y)]
      simp only [LinearEquiv.coe_toEquiv]
      rw [Finset.sum_eq_single (0 : Fin n → ZMod 2)]
      · rw [map_zero, hwf0, LinearMap.zero_apply, zmod2Sign_zero, mul_one]
      · intro a _ ha
        rw [hwf a]
        have hz := hall a ha
        have hzr : (∑ x : Fin n → ZMod 2, (signZMod2 (dotProduct a (f x)) : ℝ)) = 0 := by
          exact_mod_cast hz
        rw [hzr, mul_zero, zero_mul]
      · intro h0
        exact absurd (Finset.mem_univ 0) h0
    refine Finite.surjective_iff_bijective.mp fun y ↦ ?_
    have hpos : 0 < #(Finset.univ.filter fun x : Fin n → ZMod 2 ↦ f x = y) := by
      have hy := hcy y
      dsimp only [c] at hy
      have hnat : #(Finset.univ.filter fun x : Fin n → ZMod 2 ↦ f x = y) = 1 := by
        exact_mod_cast hy
      omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    exact ⟨x, (Finset.mem_filter.mp hx).2⟩

/-- Admissibility characterization via Walsh zeroes: an affine permutation $\mathcal{A}$ of
$\mathbb{F}_2^n \times \mathbb{F}_2^m$ is admissible for $F : \mathbb{F}_2^n \to \mathbb{F}_2^m$
if and only if $\mathcal{A}_0^T(\mathcal{V}) \subseteq \mathcal{Z}_F$. -/
theorem isAdmissibleAffine_iff_map_inputSubspace_subset_walshZeroes {n m : ℕ}
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (𝒜 : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ᵃ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2))) :
    IsAdmissibleAffine F 𝒜 ↔
      (((inputSubspace n m).map
        (prodTransposeEquiv 𝒜.linear :
          ((Fin n → ZMod 2) × (Fin m → ZMod 2)) →ₗ[ZMod 2]
            ((Fin n → ZMod 2) × (Fin m → ZMod 2))) : _ ) :
        Set ((Fin n → ZMod 2) × (Fin m → ZMod 2))) ⊆ walshZeroes F := by
  let f0 : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun x ↦ (𝒜.linear (x, F x)).1
  let f : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun x ↦ (𝒜 (x, F x)).1
  have hf_eq : ∀ x, f x = f0 x + (𝒜 0).1 := fun x ↦ by
    change (𝒜 (x, F x)).1 = (𝒜.linear (x, F x)).1 + (𝒜 0).1
    exact congrArg Prod.fst (AffineEquiv.apply_eq_linear_add 𝒜 (x, F x))
  have hadm_bij : IsAdmissibleAffine F 𝒜 ↔ Function.Bijective f := by
    constructor
    · rintro ⟨G, hG⟩
      obtain ⟨e, he⟩ := graphSet_equiv_of_image_eq hG
      have hfe : f = e := funext fun x ↦ congrArg Prod.fst (he x)
      rw [hfe]
      exact e.bijective
    · intro hf
      let e := Equiv.ofBijective f hf
      refine ⟨fun y ↦ (𝒜 (e.symm y, F (e.symm y))).2, ?_⟩
      ext ⟨y, z⟩
      simp only [Set.mem_image, mem_graphSet_iff, Prod.exists]
      constructor
      · rintro ⟨x, w, hwx, hxy⟩
        have hy : y = f x := by
          have hx1 := congrArg Prod.fst hxy
          dsimp only [f]
          rw [hwx]
          exact hx1.symm
        have hz : z = (𝒜 (x, F x)).2 := by
          have hx2 := congrArg Prod.snd hxy
          rw [hwx]
          exact hx2.symm
        have heq : e.symm y = x := by
          rw [hy]
          exact e.symm_apply_apply x
        rw [hz, heq]
      · intro hyz
        refine ⟨e.symm y, F (e.symm y), rfl, Prod.ext ?_ hyz⟩
        change f (e.symm y) = y
        exact e.apply_symm_apply y
  have hbij0 : Function.Bijective f ↔ Function.Bijective f0 := by
    have hcomp : f = Equiv.addRight (𝒜 0).1 ∘ f0 := funext hf_eq
    rw [hcomp]
    exact (Equiv.addRight (𝒜 0).1).bijective.of_comp_iff' f0
  let E := prodTransposeEquiv 𝒜.linear
  have hw0 : ∀ a : Fin n → ZMod 2,
      walshTransform F (E (a, 0)).1 (E (a, 0)).2 =
        ∑ x : Fin n → ZMod 2, signZMod2 (dotProduct a (f0 x)) := fun a ↦ by
    rw [walshTransform_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    have hdot := prodDot_left_prodTransposeEquiv 𝒜.linear (a, 0) (x, F x)
    rw [prodDot_def, prodDot_def, zero_dotProduct, add_zero] at hdot
    exact hdot.symm
  rw [hadm_bij, hbij0, bijective_iff_forall_sum_signZMod2_dotProduct_eq_zero]
  constructor
  · intro hall p hp
    rcases hp with ⟨q, hq, rfl⟩
    rw [SetLike.mem_coe, mem_inputSubspace_iff] at hq
    have hq_eq : q = (q.1, 0) := Prod.ext rfl hq
    rw [hq_eq]
    by_cases hq1 : q.1 = 0
    · rw [hq1]
      change (prodTransposeEquiv 𝒜.linear) 0 ∈ walshZeroes F
      rw [map_zero]
      exact zero_mem_walshZeroes F
    · rw [mem_walshZeroes_iff]
      left
      change walshTransform F (E (q.1, 0)).1 (E (q.1, 0)).2 = 0
      rw [hw0]
      exact hall q.1 hq1
  · intro hsub a ha
    have hmem : E (a, 0) ∈ walshZeroes F :=
      hsub ⟨(a, 0), rfl, rfl⟩
    rw [mem_walshZeroes_iff] at hmem
    rcases hmem with h0 | h00
    · rwa [← hw0 a]
    · have ha0 : (a, (0 : Fin m → ZMod 2)) = (0, 0) := by
        change E (a, 0) = 0 at h00
        exact (map_eq_zero_iff E E.injective).mp h00
      exact absurd (congrArg Prod.fst ha0) ha

/-- Specialization of `isAdmissibleAffine_iff_map_inputSubspace_subset_walshZeroes` to linear
permutations $\mathcal{L}$ of $\mathbb{F}_2^n \times \mathbb{F}_2^m$. -/
theorem isAdmissibleAffine_linear_iff_map_inputSubspace_subset_walshZeroes {n m : ℕ}
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (ℒ : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ₗ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2))) :
    IsAdmissibleAffine F ℒ.toAffineEquiv ↔
      (((inputSubspace n m).map
        (prodTransposeEquiv ℒ :
          ((Fin n → ZMod 2) × (Fin m → ZMod 2)) →ₗ[ZMod 2]
            ((Fin n → ZMod 2) × (Fin m → ZMod 2)))) :
        Set ((Fin n → ZMod 2) × (Fin m → ZMod 2))) ⊆ walshZeroes F :=
  isAdmissibleAffine_iff_map_inputSubspace_subset_walshZeroes F ℒ.toAffineEquiv

/-- The input subspace $\mathcal{V} = \{(x, 0) \mid x \in \mathbb{F}_2^n\}$ is always contained
in $\mathcal{Z}_F$ for every $F : \mathbb{F}_2^n \to \mathbb{F}_2^m$. -/
theorem inputSubspace_subset_walshZeroes {n m : ℕ}
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    (inputSubspace n m : Set ((Fin n → ZMod 2) × (Fin m → ZMod 2))) ⊆ walshZeroes F := by
  have hid : IsAdmissibleAffine F (AffineEquiv.refl (ZMod 2) _) := ⟨F, by simp⟩
  have hsub := (isAdmissibleAffine_iff_map_inputSubspace_subset_walshZeroes F
    (AffineEquiv.refl (ZMod 2) _)).mp hid
  intro p hp
  have hmap : prodTransposeEquiv
      (AffineEquiv.refl (ZMod 2) ((Fin n → ZMod 2) × (Fin m → ZMod 2))).linear =
      LinearEquiv.refl (ZMod 2) _ := by
    change prodTransposeEquiv (LinearEquiv.refl (ZMod 2) _) = _
    rw [prodTransposeEquiv_refl]
  refine hsub ?_
  rw [hmap]
  exact ⟨p, hp, rfl⟩

/-- A function $F : \mathbb{F}_2^n \to \mathbb{F}_2^n$ is a permutation if and only if both
$\mathcal{V} \subseteq \mathcal{Z}_F$ and $\mathcal{V}^\perp \subseteq \mathcal{Z}_F$. -/
theorem bijective_iff_inputSubspace_and_outputSubspace_subset_walshZeroes {n : ℕ}
    (F : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    Function.Bijective F ↔
      (inputSubspace n n : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))) ⊆ walshZeroes F ∧
        (outputSubspace n n : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))) ⊆ walshZeroes F := by
  have h1 : (inputSubspace n n : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))) ⊆ walshZeroes F :=
    inputSubspace_subset_walshZeroes F
  have h2 : Function.Bijective F ↔
      (outputSubspace n n : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))) ⊆ walshZeroes F := by
    rw [bijective_iff_forall_sum_signZMod2_dotProduct_eq_zero]
    constructor
    · intro hall p hp
      rw [SetLike.mem_coe, mem_outputSubspace_iff] at hp
      by_cases hp2 : p.2 = 0
      · have hp0 : p = (0, 0) := Prod.ext hp hp2
        rw [hp0]
        exact zero_mem_walshZeroes F
      · rw [mem_walshZeroes_iff]
        left
        rw [hp, walshTransform_def]
        simpa [zero_dotProduct] using hall p.2 hp2
    · intro hsub b hb
      have hmem : ((0 : Fin n → ZMod 2), b) ∈ walshZeroes F := hsub rfl
      rw [mem_walshZeroes_iff] at hmem
      rcases hmem with h0 | h00
      · rw [walshTransform_def] at h0
        simpa [zero_dotProduct] using h0
      · exact absurd (congrArg Prod.snd h00) hb
  exact h2.trans ⟨fun hs ↦ ⟨h1, hs⟩, fun ⟨_, hs⟩ ↦ hs⟩

/-- Criterion for EA-equivalence via maximal families of linear shifts producing permutations:
given maximal injective families $\{L_i\}_{0 \le i < \ell}$ and $\{L'_i\}_{0 \le i < \ell'}$ of
linear maps making $F + L_i$ and $F' + L'_i$ bijective (with $\ell > 0$ or $\ell' > 0$), $F$ and
$F'$ are EA-equivalent if and only if $\ell = \ell'$ and some permutation $\sigma$ satisfies
`IsAffineEquiv (F + L i) (F' + L' (Fin.cast hle (σ i)))` for all $i$. -/
theorem isExtendedAffineEquiv_iff_perm_affineEquiv {n l l' : ℕ}
    (F F' : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (L : Fin l → ((Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)))
    (L' : Fin l' → ((Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)))
    (hl_nonempty : 0 < l ∨ 0 < l')
    (hL_inj : Function.Injective L) (hL'_inj : Function.Injective L')
    (hL_max : ∀ M : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2),
      Function.Bijective (fun x ↦ F x + M x) ↔ ∃ i, L i = M)
    (hL'_max : ∀ M' : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2),
      Function.Bijective (fun x ↦ F' x + M' x) ↔ ∃ j, L' j = M') :
    IsExtendedAffineEquiv F F' ↔
      ∃ (hle : l = l') (σ : Equiv.Perm (Fin l)),
        ∀ i : Fin l, IsAffineEquiv (fun x ↦ F x + L i x)
          (fun x ↦ F' x + L' (Fin.cast hle (σ i)) x) := by
  constructor
  · intro hEA
    rcases (isExtendedAffineEquiv_def _ _).mp hEA with ⟨A, B, C, hFF'⟩
    let Φ : ((Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) ≃
        ((Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) :=
      { toFun := fun M ↦
          A.linear.toLinearMap ∘ₗ M ∘ₗ B.linear.toLinearMap + C.linear
        invFun := fun M' ↦
          A.symm.linear.toLinearMap ∘ₗ (M' - C.linear) ∘ₗ B.symm.linear.toLinearMap
        left_inv := fun M ↦ by
          ext x
          simp
        right_inv := fun M' ↦ by
          ext x
          simp }
    have hconj : ∀ M : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2),
        IsAffineEquiv (fun x ↦ F x + M x) (fun x ↦ F' x + Φ M x) := fun M ↦ by
      let c₀ : Fin n → ZMod 2 := C 0 + A.linear (M (B 0))
      let A' : (Fin n → ZMod 2) ≃ᵃ[ZMod 2] (Fin n → ZMod 2) :=
        A.trans (AffineEquiv.constVAdd (ZMod 2) (Fin n → ZMod 2) c₀)
      refine ⟨A', B, ?_⟩
      funext x
      have hF'x : F' x = A (F (B x)) + C x := congrFun hFF' x
      have hA_lin : A (F (B x) + M (B x)) = A (F (B x)) + A.linear (M (B x)) := by
        have h1 := AffineEquiv.apply_eq_linear_add A (F (B x) + M (B x))
        have h2 := AffineEquiv.apply_eq_linear_add A (F (B x))
        rw [h1, h2, map_add]
        abel
      have hCx : C x = C.linear x + C 0 := congrFun C.decomp x
      have hBx : B x = B.linear x + B 0 := AffineEquiv.apply_eq_linear_add B x
      have hLHS : F' x + Φ M x =
          (A (F (B x)) + A.linear (M (B x))) + c₀ := by
        rw [hF'x, hCx]
        change A (F (B x)) + (C.linear x + C 0) +
            (A.linear (M (B.linear x)) + C.linear x) =
          A (F (B x)) + A.linear (M (B x)) + (C 0 + A.linear (M (B 0)))
        rw [hBx, map_add, map_add]
        abel_nf
        simp [two_smul, add_self_zmod2]
      have hRHS : A' (F (B x) + M (B x)) =
          (A (F (B x)) + A.linear (M (B x))) + c₀ := by
        change c₀ +ᵥ A (F (B x) + M (B x)) = _
        rw [vadd_eq_add, hA_lin, add_comm c₀]
      exact hLHS.trans hRHS.symm
    have hbij_iff : ∀ M : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2),
        Function.Bijective (fun x ↦ F x + M x) ↔
          Function.Bijective (fun x ↦ F' x + Φ M x) := fun M ↦ by
      rcases hconj M with ⟨A', B', hAB⟩
      constructor <;> intro hbij
      · rw [hAB]
        exact A'.bijective.comp (hbij.comp B'.bijective)
      · have hcomp : (fun x ↦ F x + M x) = A'.symm ∘ (fun x ↦ F' x + Φ M x) ∘ B'.symm := by
          ext x
          have hx := congrFun hAB (B'.symm x)
          rw [Function.comp_apply, Function.comp_apply, hx]
          simp
        rw [hcomp]
        exact A'.symm.bijective.comp (hbij.comp B'.symm.bijective)
    let f : Fin l → Fin l' := fun i ↦
      Classical.choose ((hL'_max (Φ (L i))).mp ((hbij_iff (L i)).mp ((hL_max (L i)).mpr ⟨i, rfl⟩)))
    let g : Fin l' → Fin l := fun j ↦
      Classical.choose ((hL_max (Φ.symm (L' j))).mp ((hbij_iff (Φ.symm (L' j))).mpr
        (by rw [Φ.apply_symm_apply]; exact (hL'_max (L' j)).mpr ⟨j, rfl⟩)))
    have hf_spec : ∀ i, L' (f i) = Φ (L i) := fun i ↦
      Classical.choose_spec ((hL'_max (Φ (L i))).mp
        ((hbij_iff (L i)).mp ((hL_max (L i)).mpr ⟨i, rfl⟩)))
    have hg_spec : ∀ j, L (g j) = Φ.symm (L' j) := fun j ↦
      Classical.choose_spec ((hL_max (Φ.symm (L' j))).mp ((hbij_iff (Φ.symm (L' j))).mpr
        (by rw [Φ.apply_symm_apply]; exact (hL'_max (L' j)).mpr ⟨j, rfl⟩)))
    have hfg : Function.LeftInverse g f := fun i ↦ by
      apply hL_inj
      rw [hg_spec, hf_spec, Φ.symm_apply_apply]
    have hgf : Function.RightInverse g f := fun j ↦ by
      apply hL'_inj
      rw [hf_spec, hg_spec, Φ.apply_symm_apply]
    let e : Fin l ≃ Fin l' := ⟨f, g, hfg, hgf⟩
    have hle : l = l' := by
      have hcard := Fintype.card_congr e
      simpa using hcard
    let σ : Equiv.Perm (Fin l) := e.trans (finCongr hle.symm)
    refine ⟨hle, σ, fun i ↦ ?_⟩
    have hcast : Fin.cast hle (σ i) = f i := by
      dsimp only [σ, Equiv.trans_apply]
      ext
      simp [e]
    rw [hcast, hf_spec]
    exact hconj (L i)
  · rintro ⟨hle, σ, haff⟩
    have hl_pos : 0 < l := by omega
    rcases haff ⟨0, hl_pos⟩ with ⟨A, B, hAB⟩
    let i₀ : Fin l := ⟨0, hl_pos⟩
    let j₀ : Fin l' := Fin.cast hle (σ i₀)
    have hFF' : F' = fun x ↦ A (F (B x)) + (A.linear (L i₀ (B x)) + (-L' j₀ x)) := by
      ext x k
      have hx : F' x + L' j₀ x = A (F (B x) + L i₀ (B x)) := congrFun hAB x
      have hA_lin : A (F (B x) + L i₀ (B x)) = A (F (B x)) + A.linear (L i₀ (B x)) := by
        have h1 := AffineEquiv.apply_eq_linear_add A (F (B x) + L i₀ (B x))
        have h2 := AffineEquiv.apply_eq_linear_add A (F (B x))
        rw [h1, h2, map_add]
        abel
      have hx' : F' x = (A (F (B x)) + A.linear (L i₀ (B x))) + (-L' j₀ x) := by
        rw [← hA_lin, ← hx]
        abel
      rw [hx']
      simp [add_assoc]
    let C : (Fin n → ZMod 2) →ᵃ[ZMod 2] (Fin n → ZMod 2) :=
      { toFun := fun x ↦ A.linear (L i₀ (B x)) + (-L' j₀ x)
        linear := A.linear.toLinearMap ∘ₗ L i₀ ∘ₗ B.linear.toLinearMap - L' j₀
        map_vadd' := fun x v ↦ by
          change A.linear (L i₀ (B (v + x))) + (-L' j₀ (v + x)) =
            (A.linear (L i₀ (B.linear v)) - L' j₀ v) +
              (A.linear (L i₀ (B x)) + (-L' j₀ x))
          have hB : B (v + x) = B.linear v + B x := by
            simpa [vadd_eq_add] using B.map_vadd x v
          rw [hB, map_add, map_add, map_add]
          abel }
    exact (isExtendedAffineEquiv_def _ _).mpr ⟨A, B, C, hFF'⟩

end AdmissibleSubspacesAndPermutations

end Papers.arxiv_2103_00078

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Schulze, Cameron Millar, Arek
   Mazurek, William Baker, "States of self-stress in symmetric frameworks and applications",
   arXiv:2108.06620 (v1), https://arxiv.org/abs/2108.06620. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06620.SymmetryMaxwell
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Character Block Decomposition, Symmetric Dimension Bounds, and Duality

This module formalizes the representation-theoretic character decomposition, block-diagonal
dimensions, $\rho_i$-symmetric self-stress and mechanism lower bounds, and symmetry-detectable
duality in Sections 2.2 and 2.3 (lines 263--275 and 425--443) of Schulze, Millar, Mazurek, and
Baker (`arXiv:2108.06620v1`):

* **Character inner product, multiplicity coefficients, and central projectors**: `charInner`,
  Equation (3) (`charCoeff`, ``), central character projector `charProjector`, and
  invariant block `isotypicSubmodule` ($X_i, Y_i$).
* **Block-diagonalization of the rigidity operator and dimension formulas**: `rigidityOp` maps each
  $\rho_i$-symmetric velocity subspace $Y_i$ into the $\rho_i$-symmetric bar subspace $X_i$
  (`map_isotypicSubmodule_rigidityOp_le`), block dimension formula `finrank_isotypicSubmodule`,
  block index difference `finrank_mechanism_sub_selfStress_isotypic`, and $\rho_i$-symmetric
  self-stress and mechanism lower bounds (`finrank_selfStress_inf_isotypic_ge`,
  `finrank_mechanism_isotypic_ge`).
* **Scalar extension and complete orthogonal character systems**: `repBaseChange` to
  $A \otimes_{\mathbb{R}} M$ (used with $A = \mathbb{C}$ for $\mathcal{C}_n$, $n \ge 3$),
  `IsCompleteCharSystem`, direct-sum dimension additivity, total symmetry-detected bounds, and
  duality between symmetry-detectable self-stresses and symmetry-detectable mechanisms
  (`symmetry_detectable_selfStress_eq_mechanism`).

## Main declarations

* `Papers.arxiv_2108_06620.charInner`, `Papers.arxiv_2108_06620.charCoeff`,
  `Papers.arxiv_2108_06620.charProjector`, `Papers.arxiv_2108_06620.isotypicSubmodule`.
* `Papers.arxiv_2108_06620.isIdempotentElem_charProjector_of_conv`,
  `Papers.arxiv_2108_06620.map_isotypicSubmodule_rigidityOp_le`,
  `Papers.arxiv_2108_06620.finrank_isotypicSubmodule`.
* `Papers.arxiv_2108_06620.finrank_mechanism_sub_selfStress_isotypic`,
  `Papers.arxiv_2108_06620.finrank_selfStress_inf_isotypic_ge`,
  `Papers.arxiv_2108_06620.finrank_mechanism_isotypic_ge`.
* `Papers.arxiv_2108_06620.repBaseChange`, `Papers.arxiv_2108_06620.IsCompleteCharSystem`,
  `Papers.arxiv_2108_06620.symmetry_detectable_selfStress_eq_mechanism`.

## Source correspondence

* `stresses_symmetry_gridshells_arxiv.tex` (`arXiv:2108.06620v1`), Sections 2.2--2.3:
  - Block subspaces $X_i, Y_i$ (lines 263--275): `isotypicSubmodule`,
    `le_comap_isotypicSubmodule`, `map_isotypicSubmodule_rigidityOp_le`,
    `IsCompleteCharSystem.iSup_isotypicSubmodule_eq_top`.
  - Equation (3) (``, line 426): `charInner`, `charCoeff`,
    `charCoeff_sum_smul_eq`.
  - Block index and $\rho_i$-symmetric self-stress/mechanism bounds (lines 435--438):
    `finrank_mechanism_sub_selfStress_isotypic`, `finrank_selfStress_inf_isotypic_ge`,
    `finrank_mechanism_isotypic_ge`, `IsCompleteCharSystem.sum_neg_part_le_selfStressDim`,
    `IsCompleteCharSystem.sum_pos_part_le_mechanismDim`.
  - Symmetry-detectable duality (lines 442--443): `symmetry_detectable_selfStress_eq_mechanism`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_06620

open EuclideanGeometry
open scoped TensorProduct

/-! ### Character inner product, central projectors, and isotypic blocks -/

section CharacterBlocks

/-- Character inner product $\langle \phi, \chi \rangle = \sum_{g \in \Gamma} \phi(g)\chi(g^{-1})$.
For real orthogonal characters ($\chi(g^{-1}) = \chi(g)$), this is the standard dot product. -/
def charInner {k Γ : Type*} [Semiring k] [Group Γ] [Fintype Γ] (φ χ : Γ → k) : k :=
  ∑ g : Γ, φ g * χ g⁻¹

theorem charInner_def {k Γ : Type*} [Semiring k] [Group Γ] [Fintype Γ] (φ χ : Γ → k) :
    charInner φ χ = ∑ g : Γ, φ g * χ g⁻¹ := by
  rfl

/-- Multiplicity coefficient $\alpha_\chi(\phi) = \frac{1}{\langle \chi, \chi \rangle}
\langle \phi, \chi \rangle$ (``, Equation (3)). -/
noncomputable def charCoeff {k Γ : Type*} [Field k] [Group Γ] [Fintype Γ] (φ χ : Γ → k) : k :=
  (charInner χ χ)⁻¹ * charInner φ χ

theorem charCoeff_def {k Γ : Type*} [Field k] [Group Γ] [Fintype Γ] (φ χ : Γ → k) :
    charCoeff φ χ = (charInner χ χ)⁻¹ * charInner φ χ := by
  rfl

/-- Extracting the coefficient of $\chi_j$ in a linear combination $\sum_i c_i \chi_i$ of
pairwise-orthogonal characters via Equation (3) (``). -/
theorem charCoeff_sum_smul_eq {k Γ ι : Type*} [Field k] [Group Γ] [Fintype Γ] [Fintype ι]
    {χ : ι → Γ → k} (c : ι → k) (j : ι) (hnorm : charInner (χ j) (χ j) ≠ 0)
    (horth : ∀ i : ι, i ≠ j → charInner (χ i) (χ j) = 0) :
    charCoeff (fun g ↦ ∑ i : ι, c i * χ i g) (χ j) = c j := by
  classical
  rw [charCoeff_def]
  nth_rw 2 [charInner_def]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ i : ι, (∑ g : Γ, c i * χ i g * χ j g⁻¹) = c i * charInner (χ i) (χ j) := by
    intro i
    rw [charInner_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ by ring
  simp_rw [hterm]
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [horth i hij, mul_zero])
    (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]
  field_simp [hnorm]

/-- Central character projector $e_{\chi, d} = \frac{d}{|\Gamma|} \sum_{g \in \Gamma}
\chi(g^{-1}) g \in k[\Gamma]$. -/
noncomputable def charProjector (k : Type*) [Field k] {Γ : Type*} [Group Γ] [Fintype Γ]
    (d : ℕ) (χ : Γ → k) : MonoidAlgebra k Γ :=
  ((d : k) / (Fintype.card Γ : k)) • ∑ g : Γ, MonoidAlgebra.single g (χ g⁻¹)

theorem charProjector_def (k : Type*) [Field k] {Γ : Type*} [Group Γ] [Fintype Γ]
    (d : ℕ) (χ : Γ → k) :
    charProjector k d χ =
      ((d : k) / (Fintype.card Γ : k)) • ∑ g : Γ, MonoidAlgebra.single g (χ g⁻¹) := by
  rfl

/-- Schur character convolution criterion guaranteeing that `charProjector k d χ` is idempotent. -/
theorem isIdempotentElem_charProjector_of_conv {k Γ : Type*} [Field k] [CharZero k]
    [Group Γ] [Fintype Γ] {d : ℕ} (hd : 0 < d) {χ : Γ → k}
    (hconv : ∀ h : Γ, ∑ g : Γ, χ g⁻¹ * χ (g⁻¹ * h)⁻¹ =
      ((Fintype.card Γ : k) / (d : k)) * χ h⁻¹) :
    IsIdempotentElem (charProjector k d χ) := by
  classical
  have hd0 : (d : k) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hcard0 : (Fintype.card Γ : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [IsIdempotentElem, charProjector_def, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    smul_smul]
  have hprod :
      (∑ g₁ : Γ, MonoidAlgebra.single g₁ (χ g₁⁻¹)) *
        (∑ g₂ : Γ, MonoidAlgebra.single g₂ (χ g₂⁻¹)) =
      ∑ h : Γ, MonoidAlgebra.single h (∑ g : Γ, χ g⁻¹ * χ (g⁻¹ * h)⁻¹) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single]
    have hswap : ∀ g₁ : Γ,
        (∑ g₂ : Γ, MonoidAlgebra.single (g₁ * g₂) (χ g₁⁻¹ * χ g₂⁻¹)) =
          ∑ h : Γ, MonoidAlgebra.single h (χ g₁⁻¹ * χ (g₁⁻¹ * h)⁻¹) := fun g₁ ↦
      Fintype.sum_bijective (g₁ * ·) (Group.mulLeft_bijective g₁) _ _ fun g₂ ↦ by simp
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    induction (Finset.univ : Finset Γ) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.single_add, ih]
  rw [hprod]
  simp_rw [hconv]
  have hfactor :
      ∑ h : Γ, MonoidAlgebra.single h (((Fintype.card Γ : k) / (d : k)) * χ h⁻¹) =
        ((Fintype.card Γ : k) / (d : k)) • ∑ h : Γ, MonoidAlgebra.single h (χ h⁻¹) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    simp [smul_eq_mul]
  rw [hfactor, smul_smul]
  congr 1
  field_simp [hd0, hcard0]

/-- Orthogonality criterion for two central character projectors. -/
theorem charProjector_mul_eq_zero_of_conv {k Γ : Type*} [Field k] [Group Γ] [Fintype Γ]
    (d₁ d₂ : ℕ) {χ₁ χ₂ : Γ → k}
    (hconv : ∀ h : Γ, ∑ g : Γ, χ₁ g⁻¹ * χ₂ (g⁻¹ * h)⁻¹ = 0) :
    charProjector k d₁ χ₁ * charProjector k d₂ χ₂ = 0 := by
  classical
  rw [charProjector_def, charProjector_def, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    smul_smul]
  suffices (∑ g₁ : Γ, MonoidAlgebra.single g₁ (χ₁ g₁⁻¹)) *
      (∑ g₂ : Γ, MonoidAlgebra.single g₂ (χ₂ g₂⁻¹)) = 0 by simp [this]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single]
  have hswap : ∀ g₁ : Γ,
      (∑ g₂ : Γ, MonoidAlgebra.single (g₁ * g₂) (χ₁ g₁⁻¹ * χ₂ g₂⁻¹)) =
        ∑ h : Γ, MonoidAlgebra.single h (χ₁ g₁⁻¹ * χ₂ (g₁⁻¹ * h)⁻¹) := fun g₁ ↦
    Fintype.sum_bijective (g₁ * ·) (Group.mulLeft_bijective g₁) _ _ fun g₂ ↦ by simp
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun h _ ↦ ?_
  have hsum : (∑ g : Γ, MonoidAlgebra.single h (χ₁ g⁻¹ * χ₂ (g⁻¹ * h)⁻¹)) =
      MonoidAlgebra.single h (∑ g : Γ, χ₁ g⁻¹ * χ₂ (g⁻¹ * h)⁻¹) := by
    induction (Finset.univ : Finset Γ) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.single_add, ih]
  rw [hsum, hconv h, MonoidAlgebra.single_zero]

/-- The $\chi$-symmetric (isotypic) subspace $\mathrm{im}(\Phi(e_{\chi, d})) \subseteq M$
associated to a character $\chi$ of degree $d$ (Section 2.2, lines 272--274). -/
noncomputable def isotypicSubmodule {k Γ M : Type*} [Field k] [Group Γ] [Fintype Γ]
    [AddCommGroup M] [Module k M] (Φ : Representation k Γ M) (d : ℕ) (χ : Γ → k) :
    Submodule k M :=
  LinearMap.range (Φ.asAlgebraHom (charProjector k d χ))

theorem isotypicSubmodule_def {k Γ M : Type*} [Field k] [Group Γ] [Fintype Γ]
    [AddCommGroup M] [Module k M] (Φ : Representation k Γ M) (d : ℕ) (χ : Γ → k) :
    isotypicSubmodule Φ d χ = LinearMap.range (Φ.asAlgebraHom (charProjector k d χ)) := by
  rfl

@[simp]
theorem mem_isotypicSubmodule_iff {k Γ M : Type*} [Field k] [Group Γ] [Fintype Γ]
    [AddCommGroup M] [Module k M] {Φ : Representation k Γ M} {d : ℕ} {χ : Γ → k} {m : M} :
    m ∈ isotypicSubmodule Φ d χ ↔ ∃ x : M, Φ.asAlgebraHom (charProjector k d χ) x = m := by
  rfl

theorem charProjector_comm_single_of_conj_invariant {k Γ : Type*} [Field k] [Group Γ] [Fintype Γ]
    (d : ℕ) {χ : Γ → k} (hconj : ∀ x g : Γ, χ (g * x * g⁻¹) = χ x) (g : Γ) :
    MonoidAlgebra.single g (1 : k) * charProjector k d χ =
      charProjector k d χ * MonoidAlgebra.single g (1 : k) := by
  simp only [charProjector_def, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [MonoidAlgebra.single_mul_single, one_mul, mul_one]
  refine Fintype.sum_bijective (fun x ↦ g * x * g⁻¹)
    ⟨fun x y h ↦ by simpa [mul_assoc] using congr_arg (fun z ↦ g⁻¹ * z * g) h,
     fun y ↦ ⟨g⁻¹ * y * g, by group⟩⟩ _ _ fun x ↦ ?_
  have h1 : g * x * g⁻¹ * g = g * x := by group
  have h2 : (g * x * g⁻¹)⁻¹ = g * x⁻¹ * g⁻¹ := by group
  rw [h1, h2, hconj x⁻¹ g]

/-- When $\chi$ is a class function, `isotypicSubmodule Φ d χ` is $\Phi$-invariant. -/
theorem le_comap_isotypicSubmodule {k Γ M : Type*} [Field k] [Group Γ] [Fintype Γ]
    [AddCommGroup M] [Module k M] (Φ : Representation k Γ M) (d : ℕ) {χ : Γ → k}
    (hconj : ∀ x g : Γ, χ (g * x * g⁻¹) = χ x) (g : Γ) :
    isotypicSubmodule Φ d χ ≤ (isotypicSubmodule Φ d χ).comap (Φ g) := by
  intro y hy
  obtain ⟨m, rfl⟩ := mem_isotypicSubmodule_iff.mp hy
  rw [Submodule.mem_comap, mem_isotypicSubmodule_iff]
  have hsingle : Φ.asAlgebraHom (MonoidAlgebra.single g 1) = Φ g := by simp
  rw [← hsingle, ← mul_apply_eq_comp, ← map_mul,
    charProjector_comm_single_of_conj_invariant d hconj g, map_mul, mul_apply_eq_comp]
  exact ⟨_, rfl⟩

/-- `rigidityOp G p` carries the $\chi$-symmetric velocity block $Y_\chi$ into the
$\chi$-symmetric bar block $X_\chi$ (block-diagonalization of $R(G, p)$, Section 2.2). -/
theorem map_isotypicSubmodule_rigidityOp_le {Γ V : Type*} [Group Γ] [Fintype Γ] [MulAction Γ V]
    {G : SimpleGraph V} (hG : IsGraphSymmetry Γ G) {τ : Representation ℝ Γ Plane}
    (hτ : IsOrthogonalRepresentation τ) {p : V → Plane} (hp : IsEquivariantConfig τ p)
    (d : ℕ) (χ : Γ → ℝ) :
    (isotypicSubmodule (velocityRep V τ) d χ).map (rigidityOp G p) ≤
      isotypicSubmodule (edgePermRep hG) d χ := by
  have halg : ∀ a : MonoidAlgebra ℝ Γ,
      rigidityOp G p ∘ₗ (velocityRep V τ).asAlgebraHom a =
        (edgePermRep hG).asAlgebraHom a ∘ₗ rigidityOp G p := by
    intro a
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [LinearMap.comp_add, LinearMap.add_comp, hx, hy]
    | single g r =>
      simp [LinearMap.comp_smul, LinearMap.smul_comp, rigidityOp_comp_velocityRep hG hτ hp g]
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨u, rfl⟩ := mem_isotypicSubmodule_iff.mp hw
  exact mem_isotypicSubmodule_iff.mpr
    ⟨rigidityOp G p u, (DFunLike.congr_fun (halg (charProjector ℝ d χ)) u).symm⟩

/-- **Dimension of a character block**: when `charProjector k d χ` is idempotent,
$\dim_k \mathrm{im}(\Phi(e_{\chi, d})) = \frac{d}{|\Gamma|} \langle \Gamma(\Phi), \chi \rangle$. -/
theorem finrank_isotypicSubmodule {k Γ M : Type*} [Field k] [Group Γ] [Fintype Γ]
    [AddCommGroup M] [Module k M] [FiniteDimensional k M] (Φ : Representation k Γ M)
    {d : ℕ} {χ : Γ → k} (he : IsIdempotentElem (charProjector k d χ)) :
    (Module.finrank k (isotypicSubmodule Φ d χ) : k) =
      ((d : k) / (Fintype.card Γ : k)) * charInner Φ.character χ := by
  have he_end : IsIdempotentElem (Φ.asAlgebraHom (charProjector k d χ)) :=
    he.map Φ.asAlgebraHom
  rw [isotypicSubmodule_def, ← LinearMap.trace_eq_finrank_range_of_isIdempotentElem he_end]
  simp only [charProjector_def, map_smul, map_sum, Representation.asAlgebraHom_single,
    smul_eq_mul, charInner_def]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [mul_comm]
  rfl

/-- Isotypic self-stresses inside `selfStressSubmodule G p` identify with the intersection
`selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) d χ` inside $\mathbb{R}^{E(G)}$. -/
theorem finrank_isotypicSubmodule_selfStressRep_eq {Γ V : Type*} [Group Γ] [Fintype Γ]
    [Fintype V] [MulAction Γ V] {G : SimpleGraph V} (hG : IsGraphSymmetry Γ G)
    {τ : Representation ℝ Γ Plane} (hτ : IsOrthogonalRepresentation τ)
    {p : V → Plane} (hp : IsEquivariantConfig τ p) {d : ℕ} {χ : Γ → ℝ}
    (he : IsIdempotentElem (charProjector ℝ d χ)) :
    Module.finrank ℝ (isotypicSubmodule (selfStressRep hG hτ hp) d χ) =
      Module.finrank ℝ
        ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) d χ) := by
  have halg : ∀ a : MonoidAlgebra ℝ Γ,
      (selfStressSubmodule G p).subtype ∘ₗ (selfStressRep hG hτ hp).asAlgebraHom a =
        (edgePermRep hG).asAlgebraHom a ∘ₗ (selfStressSubmodule G p).subtype := by
    intro a
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [LinearMap.comp_add, LinearMap.add_comp, hx, hy]
    | single g r => ext ω; simp
  have hmap : (isotypicSubmodule (selfStressRep hG hτ hp) d χ).map
      (selfStressSubmodule G p).subtype =
      selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) d χ := by
    apply le_antisymm
    · rintro _ ⟨⟨ω, hω⟩, hs_mem, rfl⟩
      obtain ⟨s, hs⟩ := mem_isotypicSubmodule_iff.mp hs_mem
      refine ⟨hω, mem_isotypicSubmodule_iff.mpr ⟨s.1, ?_⟩⟩
      have hc := DFunLike.congr_fun (halg (charProjector ℝ d χ)) s
      simpa [hs] using hc.symm
    · rintro ω ⟨hω, hv_mem⟩
      obtain ⟨v, hv⟩ := mem_isotypicSubmodule_iff.mp hv_mem
      have he_edge : IsIdempotentElem ((edgePermRep hG).asAlgebraHom (charProjector ℝ d χ)) :=
        he.map (edgePermRep hG).asAlgebraHom
      refine ⟨(selfStressRep hG hτ hp).asAlgebraHom (charProjector ℝ d χ) ⟨ω, hω⟩,
        mem_isotypicSubmodule_iff.mpr ⟨⟨ω, hω⟩, rfl⟩, ?_⟩
      have hc := DFunLike.congr_fun (halg (charProjector ℝ d χ)) ⟨ω, hω⟩
      simp only [LinearMap.comp_apply, Submodule.coe_subtype] at hc
      rw [Submodule.coe_subtype, hc, ← hv, ← mul_apply_eq_comp, he_edge.eq]
  rw [← hmap]
  exact (Submodule.equivMapOfInjective _ (Submodule.subtype_injective _) _).finrank_eq

/-- **Symmetry-extended block index equation** (Section 2.3, lines 435--437):
$\dim Y_\chi^{(m)} - \dim X_\chi^{(s)} = \frac{d}{|\Gamma|} \langle \Gamma(m) - \Gamma(s), \chi
\rangle$. -/
theorem finrank_mechanism_sub_selfStress_isotypic {Γ V : Type*} [Group Γ] [Fintype Γ]
    [Fintype V] [MulAction Γ V] {G : SimpleGraph V} (hG : IsGraphSymmetry Γ G)
    {τ : Representation ℝ Γ Plane} (hτ : IsOrthogonalRepresentation τ)
    {p : V → Plane} (hp : IsEquivariantConfig τ p) {d : ℕ} {χ : Γ → ℝ}
    (he : IsIdempotentElem (charProjector ℝ d χ)) :
    (Module.finrank ℝ (isotypicSubmodule (mechanismRep hG hτ hp) d χ) : ℝ) -
      (Module.finrank ℝ (isotypicSubmodule (selfStressRep hG hτ hp) d χ) : ℝ) =
      ((d : ℝ) / (Fintype.card Γ : ℝ)) *
        charInner (fun g ↦ (mechanismRep hG hτ hp).character g -
          (selfStressRep hG hτ hp).character g) χ := by
  classical
  rw [finrank_isotypicSubmodule (mechanismRep hG hτ hp) he,
    finrank_isotypicSubmodule (selfStressRep hG hτ hp) he, ← mul_sub]
  congr 1
  simp [charInner_def, sub_mul, Finset.sum_sub_distrib]

/-- **$\rho_i$-symmetric self-stress lower bound** (Section 2.3, line 437): if $k_i \gamma_i \le -c$
(for $c \in \mathbb{N}$), then $(G, p)$ has a subspace of $\rho_i$-symmetric self-stresses of
dimension at least $c$. -/
theorem finrank_selfStress_inf_isotypic_ge {Γ V : Type*} [Group Γ] [Fintype Γ] [Fintype V]
    [MulAction Γ V] {G : SimpleGraph V} (hG : IsGraphSymmetry Γ G)
    {τ : Representation ℝ Γ Plane} (hτ : IsOrthogonalRepresentation τ)
    {p : V → Plane} (hp : IsEquivariantConfig τ p) {d c : ℕ} {χ : Γ → ℝ}
    (he : IsIdempotentElem (charProjector ℝ d χ))
    (hγ : ((d : ℝ) / (Fintype.card Γ : ℝ)) *
      charInner (fun g ↦ (mechanismRep hG hτ hp).character g -
        (selfStressRep hG hτ hp).character g) χ ≤ -(c : ℝ)) :
    c ≤ Module.finrank ℝ ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) d χ) := by
  rw [← finrank_isotypicSubmodule_selfStressRep_eq hG hτ hp he]
  have hdiff := finrank_mechanism_sub_selfStress_isotypic hG hτ hp he
  have hnn : (0 : ℝ) ≤ Module.finrank ℝ (isotypicSubmodule (mechanismRep hG hτ hp) d χ) :=
    Nat.cast_nonneg _
  have hle : (c : ℝ) ≤ Module.finrank ℝ (isotypicSubmodule (selfStressRep hG hτ hp) d χ) := by
    linarith
  exact_mod_cast hle

/-- **$\rho_i$-symmetric mechanism lower bound** (Section 2.3, line 437): if $k_i \gamma_i \ge c$
(for $c \in \mathbb{N}$), then $(G, p)$ has a subspace of $\rho_i$-symmetric mechanisms of
dimension at least $c$. -/
theorem finrank_mechanism_isotypic_ge {Γ V : Type*} [Group Γ] [Fintype Γ] [Fintype V]
    [MulAction Γ V] {G : SimpleGraph V} (hG : IsGraphSymmetry Γ G)
    {τ : Representation ℝ Γ Plane} (hτ : IsOrthogonalRepresentation τ)
    {p : V → Plane} (hp : IsEquivariantConfig τ p) {d c : ℕ} {χ : Γ → ℝ}
    (he : IsIdempotentElem (charProjector ℝ d χ))
    (hγ : (c : ℝ) ≤ ((d : ℝ) / (Fintype.card Γ : ℝ)) *
      charInner (fun g ↦ (mechanismRep hG hτ hp).character g -
        (selfStressRep hG hτ hp).character g) χ) :
    c ≤ Module.finrank ℝ (isotypicSubmodule (mechanismRep hG hτ hp) d χ) := by
  have hdiff := finrank_mechanism_sub_selfStress_isotypic hG hτ hp he
  have hnn : (0 : ℝ) ≤ Module.finrank ℝ (isotypicSubmodule (selfStressRep hG hτ hp) d χ) :=
    Nat.cast_nonneg _
  have hle : (c : ℝ) ≤ Module.finrank ℝ (isotypicSubmodule (mechanismRep hG hτ hp) d χ) := by
    linarith
  exact_mod_cast hle

/-- Scalar extension of an $\mathbb{R}$-representation $\Phi$ to $A \otimes_{\mathbb{R}} M$ (used
with $A = \mathbb{C}$ for cyclic groups $\mathcal{C}_n$, $n \ge 3$). -/
noncomputable def repBaseChange (A : Type*) [CommRing A] [Algebra ℝ A] {Γ M : Type*} [Monoid Γ]
    [AddCommGroup M] [Module ℝ M] (Φ : Representation ℝ Γ M) :
    Representation A Γ (A ⊗[ℝ] M) where
  toFun g := (Φ g).baseChange A
  map_one' := by ext x; simp
  map_mul' _ _ := by ext x; simp

theorem repBaseChange_character (A : Type*) [Field A] [Algebra ℝ A] {Γ M : Type*} [Monoid Γ]
    [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M] (Φ : Representation ℝ Γ M) (g : Γ) :
    (repBaseChange A Φ).character g = algebraMap ℝ A (Φ.character g) :=
  LinearMap.trace_baseChange (Φ g) A

theorem finrank_baseChange (A : Type*) [Field A] [Algebra ℝ A] (M : Type*) [AddCommGroup M]
    [Module ℝ M] [FiniteDimensional ℝ M] :
    Module.finrank A (A ⊗[ℝ] M) = Module.finrank ℝ M := by
  let b := Module.finBasis ℝ M
  rw [Module.finrank_eq_card_basis (b.baseChange A), Fintype.card_fin]

/-- A finite family of characters $(d_i, \chi_i)_{i \in \iota}$ over a field $k$ forms a complete
orthogonal central character system for $\Gamma$ if its character projectors `charProjector k (d i)
(χ i)` are idempotent, pairwise orthogonal, and sum to $1 \in k[\Gamma]$. -/
structure IsCompleteCharSystem (k : Type*) [Field k] {Γ ι : Type*} [Group Γ] [Fintype Γ]
    [Fintype ι] (d : ι → ℕ) (χ : ι → Γ → k) : Prop where
  idempotent : ∀ i : ι, IsIdempotentElem (charProjector k (d i) (χ i))
  orthogonal : ∀ ⦃i j : ι⦄, i ≠ j →
    charProjector k (d i) (χ i) * charProjector k (d j) (χ j) = 0
  sum_eq_one : ∑ i : ι, charProjector k (d i) (χ i) = 1

/-- Under a complete orthogonal character system, every representation $M$ decomposes into
isotypic blocks whose dimensions sum to $\dim_k M$ (Section 2.2, lines 272--273). -/
theorem IsCompleteCharSystem.sum_finrank_isotypicSubmodule_eq {k Γ ι M : Type*} [Field k]
    [CharZero k] [Group Γ] [Fintype Γ] [Fintype ι] [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] {d : ι → ℕ} {χ : ι → Γ → k}
    (hsys : IsCompleteCharSystem k d χ) (Φ : Representation k Γ M) :
    ∑ i : ι, Module.finrank k (isotypicSubmodule Φ (d i) (χ i)) = Module.finrank k M := by
  apply Nat.cast_injective (R := k)
  rw [Nat.cast_sum]
  have hsum :
      ∑ i : ι, (Module.finrank k (isotypicSubmodule Φ (d i) (χ i)) : k) =
        ∑ i : ι, LinearMap.trace k M (Φ.asAlgebraHom (charProjector k (d i) (χ i))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [isotypicSubmodule_def]
    exact (LinearMap.trace_eq_finrank_range_of_isIdempotentElem
      ((hsys.idempotent i).map Φ.asAlgebraHom)).symm
  rw [hsum, ← map_sum, ← map_sum, hsys.sum_eq_one, map_one, LinearMap.trace_one]

/-- Under a complete orthogonal character system, $M$ is spanned by its isotypic blocks. -/
theorem IsCompleteCharSystem.iSup_isotypicSubmodule_eq_top {k Γ ι M : Type*} [Field k]
    [Group Γ] [Fintype Γ] [Fintype ι] [AddCommGroup M] [Module k M] {d : ι → ℕ} {χ : ι → Γ → k}
    (hsys : IsCompleteCharSystem k d χ) (Φ : Representation k Γ M) :
    (⨆ i : ι, isotypicSubmodule Φ (d i) (χ i)) = ⊤ := by
  rw [eq_top_iff]
  rintro m -
  have hm : ∑ i : ι, Φ.asAlgebraHom (charProjector k (d i) (χ i)) m = m := by
    rw [← LinearMap.sum_apply, ← map_sum, hsys.sum_eq_one, map_one, one_apply_eq_self]
  rw [← hm]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.mem_iSup_of_mem i (mem_isotypicSubmodule_iff.mpr ⟨m, rfl⟩)

/-- Total symmetry-detected self-stress dimension bound across all irreducible blocks:
$\sum_i \max(0, - k_i \gamma_i) \le s$. -/
theorem IsCompleteCharSystem.sum_neg_part_le_selfStressDim {Γ V ι : Type*} [Group Γ]
    [Fintype Γ] [Fintype V] [Fintype ι] [MulAction Γ V] {G : SimpleGraph V}
    (hG : IsGraphSymmetry Γ G) {τ : Representation ℝ Γ Plane} (hτ : IsOrthogonalRepresentation τ)
    {p : V → Plane} (hp : IsEquivariantConfig τ p) {d : ι → ℕ} {χ : ι → Γ → ℝ}
    (hsys : IsCompleteCharSystem ℝ d χ) (γ : ι → ℤ)
    (hγ : ∀ i : ι, (((d i * γ i : ℤ) : ℝ)) =
      ((d i : ℝ) / (Fintype.card Γ : ℝ)) *
        charInner (fun g ↦ (mechanismRep hG hτ hp).character g -
          (selfStressRep hG hτ hp).character g) (χ i)) :
    (∑ i : ι, max (0 : ℤ) (-(d i * γ i : ℤ))) ≤ (selfStressDim G p : ℤ) := by
  classical
  rw [selfStressDim_def, ← hsys.sum_finrank_isotypicSubmodule_eq (selfStressRep hG hτ hp),
    Nat.cast_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hneg : -(d i * γ i : ℤ) ≤ 0
  · rw [max_eq_left hneg]
    exact Nat.cast_nonneg _
  · push Not at hneg
    rw [max_eq_right hneg.le]
    lift -(d i * γ i : ℤ) to ℕ using hneg.le with c hc
    have hdiff := finrank_mechanism_sub_selfStress_isotypic hG hτ hp (hsys.idempotent i)
    rw [← hγ i] at hdiff
    have hnn :
        (0 : ℝ) ≤ Module.finrank ℝ (isotypicSubmodule (mechanismRep hG hτ hp) (d i) (χ i)) :=
      Nat.cast_nonneg _
    have hc' : ((d i * γ i : ℤ) : ℝ) = -(c : ℝ) := by
      have : (d i * γ i : ℤ) = -(c : ℤ) := by omega
      exact_mod_cast this
    have hle : (c : ℝ) ≤
        Module.finrank ℝ (isotypicSubmodule (selfStressRep hG hτ hp) (d i) (χ i)) := by
      linarith
    exact_mod_cast hle

/-- Total symmetry-detected mechanism dimension bound across all irreducible blocks:
$\sum_i \max(0, k_i \gamma_i) \le m$. -/
theorem IsCompleteCharSystem.sum_pos_part_le_mechanismDim {Γ V ι : Type*} [Group Γ]
    [Fintype Γ] [Fintype V] [Fintype ι] [MulAction Γ V] {G : SimpleGraph V}
    (hG : IsGraphSymmetry Γ G) {τ : Representation ℝ Γ Plane} (hτ : IsOrthogonalRepresentation τ)
    {p : V → Plane} (hp : IsEquivariantConfig τ p) {d : ι → ℕ} {χ : ι → Γ → ℝ}
    (hsys : IsCompleteCharSystem ℝ d χ) (γ : ι → ℤ)
    (hγ : ∀ i : ι, (((d i * γ i : ℤ) : ℝ)) =
      ((d i : ℝ) / (Fintype.card Γ : ℝ)) *
        charInner (fun g ↦ (mechanismRep hG hτ hp).character g -
          (selfStressRep hG hτ hp).character g) (χ i)) :
    (∑ i : ι, max (0 : ℤ) (d i * γ i : ℤ)) ≤ (mechanismDim G p : ℤ) := by
  classical
  rw [mechanismDim_def, ← hsys.sum_finrank_isotypicSubmodule_eq (mechanismRep hG hτ hp),
    Nat.cast_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hpos : (d i * γ i : ℤ) ≤ 0
  · rw [max_eq_left hpos]
    exact Nat.cast_nonneg _
  · push Not at hpos
    rw [max_eq_right hpos.le]
    lift (d i * γ i : ℤ) to ℕ using hpos.le with c hc
    have hdiff := finrank_mechanism_sub_selfStress_isotypic hG hτ hp (hsys.idempotent i)
    rw [← hγ i, ← hc] at hdiff
    have hnn :
        (0 : ℝ) ≤ Module.finrank ℝ (isotypicSubmodule (selfStressRep hG hτ hp) (d i) (χ i)) :=
      Nat.cast_nonneg _
    have hle : (c : ℝ) ≤
        Module.finrank ℝ (isotypicSubmodule (mechanismRep hG hτ hp) (d i) (χ i)) := by
      push_cast at hdiff
      linarith
    exact_mod_cast hle

/-- **Duality of symmetry-detectable self-stresses and mechanisms** (Section 2.3, lines 442--443):
whenever $\sum_i k_i \gamma_i = k$, the number of additional self-stresses revealed by the
symmetry-extended Maxwell rule beyond $\max(0, -k)$ equals the number of additional mechanisms
revealed beyond $\max(0, k)$; hence symmetry-detectable self-stresses exist if and only if
symmetry-detectable mechanisms exist. -/
theorem symmetry_detectable_selfStress_eq_mechanism {ι : Type*} [Fintype ι]
    (d : ι → ℕ) (γ : ι → ℤ) {k : ℤ} (hsum : ∑ i : ι, (d i : ℤ) * γ i = k) :
    (∑ i : ι, max (0 : ℤ) (-((d i : ℤ) * γ i))) - max 0 (-k) =
      (∑ i : ι, max (0 : ℤ) ((d i : ℤ) * γ i)) - max 0 k := by
  have hpoint : ∀ x : ℤ, max 0 x - max 0 (-x) = x := fun x ↦ by omega
  have h1 : (∑ i : ι, max (0 : ℤ) ((d i : ℤ) * γ i)) -
      (∑ i : ι, max (0 : ℤ) (-((d i : ℤ) * γ i))) = k := by
    rw [← Finset.sum_sub_distrib]
    simpa [hpoint] using hsum
  have h2 : max 0 k - max 0 (-k) = k := hpoint k
  omega

end CharacterBlocks

end Papers.arxiv_2108_06620

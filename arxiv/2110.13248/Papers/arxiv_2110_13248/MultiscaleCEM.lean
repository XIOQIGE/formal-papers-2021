module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyuan Li, Anatoly Alikhanov, Yalchin
   Efendiev, Wing Tat Leung, "Partially Explicit Time Discretization for Nonlinear Time
   Fractional Diffusion Equations", arXiv:2110.13248, https://arxiv.org/abs/2110.13248, DOI:
   https://doi.org/10.1016/j.cnsns.2022.106440. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Brezzi
public import Papers.arxiv_2110_13248.MultiscaleSpaces

/-!
# Constraint Energy Minimizing Multiscale Space `V_cem` (Section 4.1.1)

This module constructs the oversampling auxiliary subspace $V_{\mathrm{aux}}(K_i^+)$, the
constrained energy minimizing (CEM) multiscale basis functions $\phi_j^{(i)} \in V(K_i^+)$ and
Lagrange multipliers $\mu_j^{(i)} \in V_{\mathrm{aux}}(K_i^+) \subseteq V_{\mathrm{aux}}$ via
Brezzi's saddle-point theorem (`PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Brezzi`),
the CEM finite element space $V_{\mathrm{cem}} = \mathrm{span}\{\phi_j^{(i)}\}$, exact projection
$\Pi(\phi_j^{(i)}) = \psi_j^{(i)}$, linear independence, and the direct-sum splitting
$V = V_{\mathrm{cem}} \oplus \tilde{V}$ (`arXiv:2110.13248v1`).

## Main declarations

- `IsCoarseOversampling`: coarse oversampling compatibility asserting each `K m` either lies inside
  `K_plus i` or is disjoint from `K_plus i`.
- `oversamplingAuxSubspace`: local oversampling auxiliary space $V_{\mathrm{aux}}(K_i^+)$.
- `cemLocalBasisFunInOversampling`, `cemLocalBasisFun`, `cemLocalMultiplier`,
  `cemSubspaceVcem`: Brezzi saddle-point construction of $\phi_j^{(i)}$, $\mu_j^{(i)}$, and
  $V_{\mathrm{cem}}$.
- `auxProjectorLp_cemLocalBasisFun_eq`, `linearIndependent_cemLocalBasisFun`,
  `disjoint_cemSubspaceVcem_kernelSpaceVtilde`, `isCompl_cemSubspaceVcem_kernelSpaceVtilde`:
  exact projection $\Pi(\phi_j^{(i)}) = \psi_j^{(i)}$, linear independence, trivial intersection
  $V_{\mathrm{cem}} \cap \tilde{V} = \{0\}$, and direct-sum splitting
  $V = V_{\mathrm{cem}} \oplus \tilde{V}$.

## Source correspondence

- Section 4.1.1 (`paper1.tex`, lines 579–632): CEM multiscale
  basis saddle-point system, $V_{\mathrm{cem}}$, and orthogonality complement splitting relative to
  $\tilde{V} = \ker(\Pi)$.

## Formalization notes

See `README.md#formalization-notes` for `paper1.tex` line 616 (`\mu_j^{(i)} \in V_{aux}`
vs `V_{aux}(K_i^+)`, which embeds into `V_{aux}` and agrees on `K_i^+` under
`IsCoarseOversampling`) and line 626 (`\partial u_{cem} / \partial t` vs
`\partial^\alpha u_{cem} / \partial t^\alpha`).
-/

public section

noncomputable section

namespace Papers.arxiv_2110_13248

open Function MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

/-! ### 1. Subdomain disjointness and finite-dimensional LBB inf-sup helper -/

section SubdomainSupport

variable {d : ℕ}

/-- Zero-extension `embedLocalToGlobal` is functorial under nested subdomains `S₁ ≤ S₂ ≤ Ω`. -/
theorem embedLocalToGlobal_trans
    {S₁ S₂ Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hS₁₂ : (S₁ : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
      (S₂ : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hS₂Ω : (S₂ : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    [IsSlabBoundedDomain Ω] [IsUniformlyEllipticOn Ω κ]
    [IsSlabBoundedDomain S₂] [IsUniformlyEllipticOn S₂ κ]
    [IsSlabBoundedDomain S₁] [IsUniformlyEllipticOn S₁ κ]
    (u : WeightedH10 S₁ κ) :
    embedLocalToGlobal hS₂Ω κ (embedLocalToGlobal hS₁₂ κ u) =
      embedLocalToGlobal (hS₁₂.trans hS₂Ω) κ u :=
  WeightedH10.ext <|
    (toW1p0_embedLocalToGlobal hS₂Ω κ (embedLocalToGlobal hS₁₂ κ u)).trans <|
      (congrArg (subdomainEmbed hS₂Ω) (toW1p0_embedLocalToGlobal hS₁₂ κ u)).trans <|
        (subdomainEmbed_subdomainEmbed hS₁₂ hS₂Ω u.toW1p0).trans
          (toW1p0_embedLocalToGlobal (hS₁₂.trans hS₂Ω) κ u).symm

/-- Zero-extensions from disjoint subdomains `S₁, S₂ ≤ Ω` are `a`-orthogonal in
`WeightedH10 Ω κ`. -/
theorem embedLocalToGlobal_inner_eq_zero_of_disjoint
    {S₁ S₂ Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hS₁ : (S₁ : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hS₂ : (S₂ : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hdisj : Disjoint (S₁ : Set (EuclideanSpace ℝ (Fin (d + 1))))
      (S₂ : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    [IsSlabBoundedDomain Ω] [IsUniformlyEllipticOn Ω κ]
    [IsSlabBoundedDomain S₁] [IsUniformlyEllipticOn S₁ κ]
    [IsSlabBoundedDomain S₂] [IsUniformlyEllipticOn S₂ κ]
    (u : WeightedH10 S₁ κ) (v : WeightedH10 S₂ κ) :
    ⟪embedLocalToGlobal hS₁ κ u, embedLocalToGlobal hS₂ κ v⟫_ℝ = 0 :=
  (WeightedH10.inner_apply (embedLocalToGlobal hS₁ κ u) (embedLocalToGlobal hS₂ κ v)).trans <|
    (congrArg₂ (fun a b ↦ weightedDirichletForm Ω κ a b)
      (toW1p0_embedLocalToGlobal hS₁ κ u) (toW1p0_embedLocalToGlobal hS₂ κ v)).trans
      (weightedDirichletForm_subdomainEmbed_eq_zero_of_disjoint hS₁ hS₂ hdisj κ u.toW1p0 v.toW1p0)

/-- Zero-extensions in `L²(S₁)` and `L²(S₂)` over disjoint subdomains have zero `weightedL2Form`. -/
theorem weightedL2Form_l2SubdomainEmbed_eq_zero_of_disjoint
    {S₁ S₂ Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hS₁ : (S₁ : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hS₂ : (S₂ : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hdisj : Disjoint (S₁ : Set (EuclideanSpace ℝ (Fin (d + 1))))
      (S₂ : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) [IsUniformlyEllipticOn Ω κ]
    (f : Lp ℝ 2 (volume.restrict (S₁ : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (g : Lp ℝ 2 (volume.restrict (S₂ : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    weightedL2Form Ω κ (l2SubdomainEmbed hS₁ f) (l2SubdomainEmbed hS₂ g) = 0 := by
  rw [weightedL2Form_apply Ω κ]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [coeFn_l2SubdomainEmbed hS₁ f, coeFn_l2SubdomainEmbed hS₂ g] with x hf hg
  rw [hf, hg]
  by_cases hx₁ : x ∈ (S₁ : Set (EuclideanSpace ℝ (Fin (d + 1))))
  · simp [hx₁, Disjoint.notMem_of_mem_left hdisj hx₁]
  · simp [hx₁]

/-- Zero-extensions of `H¹₀` functions from disjoint subdomains have zero unweighted `L²(Ω)`
inner product. -/
theorem inner_l2SubdomainEmbed_eq_zero_of_disjoint
    {S₁ S₂ Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hS₁ : (S₁ : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hS₂ : (S₂ : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hdisj : Disjoint (S₁ : Set (EuclideanSpace ℝ (Fin (d + 1))))
      (S₂ : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (f : Lp ℝ 2 (volume.restrict (S₁ : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (g : Lp ℝ 2 (volume.restrict (S₂ : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    ⟪l2SubdomainEmbed hS₁ f, l2SubdomainEmbed hS₂ g⟫_ℝ = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [coeFn_l2SubdomainEmbed hS₁ f, coeFn_l2SubdomainEmbed hS₂ g] with x hf hg
  simp only [RCLike.inner_apply, conj_trivial, hf, hg]
  by_cases hx₁ : x ∈ (S₁ : Set (EuclideanSpace ℝ (Fin (d + 1))))
  · simp [hx₁, Disjoint.notMem_of_mem_left hdisj hx₁]
  · simp [hx₁]

/-- `l2SubdomainEmbed` preserves the unweighted `L²` inner product. -/
theorem inner_l2SubdomainEmbed
    {S Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hS : (S : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (f g : Lp ℝ 2 (volume.restrict (S : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    ⟪l2SubdomainEmbed hS f, l2SubdomainEmbed hS g⟫_ℝ = ⟪f, g⟫_ℝ :=
  ({ toLinearMap := (l2SubdomainEmbed hS).toLinearMap,
     norm_map' := norm_l2SubdomainEmbed hS } :
      Lp ℝ 2 (volume.restrict (S : Set (EuclideanSpace ℝ (Fin (d + 1))))) →ₗᵢ[ℝ]
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))).inner_map_map f g

/-- Zero-extensions of `H¹₀` functions from disjoint subdomains have zero `globalAuxForm`
pairing when `P` covers `Ω` a.e. -/
theorem globalAuxForm_value_embedLocalToGlobal_eq_zero_of_disjoint
    {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))} {ι_idx : Type*} [Fintype ι_idx]
    (P : CoarseMultiscalePartition Ω ι_idx) [IsAlmostEverywherePartition P]
    {S₁ S₂ : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hS₁ : (S₁ : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hS₂ : (S₂ : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hdisj : Disjoint (S₁ : Set (EuclideanSpace ℝ (Fin (d + 1))))
      (S₂ : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (κ κ_tilde : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    [IsSlabBoundedDomain Ω] [IsUniformlyEllipticOn Ω κ] [IsUniformlyEllipticOn Ω κ_tilde]
    [IsSlabBoundedDomain S₁] [IsUniformlyEllipticOn S₁ κ]
    [IsSlabBoundedDomain S₂] [IsUniformlyEllipticOn S₂ κ]
    (u : WeightedH10 S₁ κ) (v : WeightedH10 S₂ κ) :
    globalAuxForm P κ_tilde (weightedValueL Ω κ (embedLocalToGlobal hS₁ κ u))
        (weightedValueL Ω κ (embedLocalToGlobal hS₂ κ v)) = 0 :=
  (globalAuxForm_eq_weightedL2Form P κ_tilde
    IsAlmostEverywherePartition.ae_mem_iUnion_K _ _).trans <|
    (congrArg₂ (fun a b ↦ weightedL2Form Ω κ_tilde a b)
      (weightedValueL_embedLocalToGlobal hS₁ κ u)
      (weightedValueL_embedLocalToGlobal hS₂ κ v)).trans
      (weightedL2Form_l2SubdomainEmbed_eq_zero_of_disjoint hS₁ hS₂ hdisj κ_tilde _ _)

/-- Any injective continuous bilinear map `B : U →L[ℝ] V →L[ℝ] ℝ` on a finite-dimensional normed
space `U` satisfies the inf-sup condition for some `β > 0`. -/
theorem exists_satisfiesInfSupWith_of_finiteDimensional
    {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : U →L[ℝ] V →L[ℝ] ℝ) (hker : LinearMap.ker (B : U →ₗ[ℝ] V →L[ℝ] ℝ) = ⊥) :
    ∃ β : ℝ, B.SatisfiesInfSupWith β := by
  by_cases hU : Nontrivial U
  · obtain ⟨u_ne, hu_ne⟩ := exists_ne (0 : U)
    have hnorm_ne : ‖u_ne‖ ≠ 0 := norm_ne_zero_iff.mpr hu_ne
    have hS : (Metric.sphere (0 : U) 1).Nonempty := by
      refine ⟨‖u_ne‖⁻¹ • u_ne, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hu_ne)), inv_mul_cancel₀ hnorm_ne]
    obtain ⟨u₀, hu₀S, hu₀_min⟩ := (isCompact_sphere (0 : U) 1).exists_isMinOn hS
      (continuous_norm.comp B.continuous).continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere] using hu₀S
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu₀_norm
    have hBu₀_ne : B u₀ ≠ 0 := fun h0 ↦
      hu₀_ne ((LinearMap.ker_eq_bot'.mp hker) u₀ h0)
    have hβ_pos : 0 < ‖B u₀‖ := norm_pos_iff.mpr hBu₀_ne
    refine ⟨‖B u₀‖, ContinuousLinearMap.satisfiesInfSupWith_iff.mpr ⟨hβ_pos, fun u ↦ ?_⟩⟩
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hu_sph : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : U) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hu_pos), inv_mul_cancel₀ hu_pos.ne']
      have hmin : ‖B u₀‖ ≤ ‖B (‖u‖⁻¹ • u)‖ := hu₀_min hu_sph
      rw [map_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hu_pos)] at hmin
      have hmul := mul_le_mul_of_nonneg_right hmin hu_pos.le
      calc ‖B u₀‖ * ‖u‖ ≤ (‖u‖⁻¹ * ‖B u‖) * ‖u‖ := hmul
        _ = ‖B u‖ := by field_simp [hu_pos.ne']
  · rw [not_nontrivial_iff_subsingleton] at hU
    exact ⟨1, ContinuousLinearMap.satisfiesInfSupWith_iff.mpr
      ⟨zero_lt_one, fun u ↦ by simp [Subsingleton.elim u 0]⟩⟩

end SubdomainSupport

/-! ### 2. Oversampling compatibility and CEM local basis functions -/

section CEMMethod

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
  {ι_idx : Type*} [Fintype ι_idx]

/-- Coarse oversampling compatibility (`paper1.tex`, line 608): each oversampling domain `K_i^+`
is a union of coarse elements (up to null boundaries), so every coarse element `K_m` is either
contained in `K_i^+` or disjoint from `K_i^+`. -/
class IsCoarseOversampling (P : CoarseMultiscalePartition Ω ι_idx) : Prop where
  /-- Every coarse cell `K_m` is either `≤ K_i^+` or disjoint from `K_i^+`. -/
  le_or_disjoint : ∀ i m : ι_idx,
    P.K m ≤ P.K_plus i ∨
      Disjoint (P.K m : Set (EuclideanSpace ℝ (Fin (d + 1))))
        (P.K_plus i : Set (EuclideanSpace ℝ (Fin (d + 1))))

section CEMConstruction

variable (P : CoarseMultiscalePartition Ω ι_idx)
  (κ κ_tilde : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
  [IsSlabBoundedDomain Ω] [IsUniformlyEllipticOn Ω κ] [IsUniformlyEllipticOn Ω κ_tilde]
  (V_h : ∀ i : ι_idx, Submodule ℝ (WeightedH10 (P.K i) κ))
  [∀ i : ι_idx, FiniteDimensional ℝ (V_h i)]
  {n : ι_idx → ℕ} (hn : ∀ i : ι_idx, Module.finrank ℝ (V_h i) = n i)
  (L : ι_idx → ℕ)

private lemma finiteDimensional_iSup_of_finite_aux {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [Finite ι] (W : ι → Submodule ℝ E) (hW : ∀ i, FiniteDimensional ℝ (W i)) :
    FiniteDimensional ℝ (⨆ i : ι, W i : Submodule ℝ E) := by
  classical
  cases nonempty_fintype ι
  have hsup : ∀ s : Finset ι, FiniteDimensional ℝ (s.sup W : Submodule ℝ E) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty]
      infer_instance
    | @insert a s _ ih =>
      rw [Finset.sup_insert]
      have : FiniteDimensional ℝ (W a) := hW a
      have : FiniteDimensional ℝ (s.sup W : Submodule ℝ E) := ih
      exact Submodule.finiteDimensional_sup (W a) (s.sup W)
  have heq : (Finset.univ.sup W : Submodule ℝ E) = (⨆ i : ι, W i : Submodule ℝ E) :=
    le_antisymm (Finset.sup_le fun i _ ↦ le_iSup W i)
      (iSup_le fun i ↦ Finset.le_sup (Finset.mem_univ i))
  rw [← heq]
  exact hsup Finset.univ

/-- Local oversampling auxiliary space $V_{\mathrm{aux}}(K_i^+) \le H^1_0(K_i^+)$ spanned by the
zero-extensions of $V_{\mathrm{aux}}^{(m)}$ for all coarse elements $K_m \le K_i^+$. -/
def oversamplingAuxSubspace (i : ι_idx) :
    Submodule ℝ (WeightedH10 (P.K_plus i) κ) :=
  ⨆ (m : ι_idx) (hm : P.K m ≤ P.K_plus i),
    (localAuxSubspace (P.K m) κ κ_tilde (V_h m) (hn m) (L m)).map
      (embedLocalToGlobal (SetLike.coe_subset_coe.mpr hm) κ).toLinearMap

/-- `oversamplingAuxSubspace` is finite-dimensional. -/
instance instFiniteDimensionalOversamplingAuxSubspace (i : ι_idx) :
    FiniteDimensional ℝ (oversamplingAuxSubspace P κ κ_tilde V_h hn L i) := by
  unfold oversamplingAuxSubspace
  refine finiteDimensional_iSup_of_finite_aux _ fun m ↦ ?_
  by_cases hm : P.K m ≤ P.K_plus i
  · rw [iSup_pos hm]
    exact Module.Finite.map _ _
  · rw [iSup_neg hm]
    infer_instance

/-- Every `w ∈ localAuxSubspace (P.K m)` with `P.K m ≤ P.K_plus i` embeds into
`oversamplingAuxSubspace P κ κ_tilde V_h hn L i`. -/
theorem embedLocalToGlobal_mem_oversamplingAuxSubspace
    (i m : ι_idx) (hm : P.K m ≤ P.K_plus i)
    {w : WeightedH10 (P.K m) κ}
    (hw : w ∈ localAuxSubspace (P.K m) κ κ_tilde (V_h m) (hn m) (L m)) :
    embedLocalToGlobal (SetLike.coe_subset_coe.mpr hm) κ w ∈
      oversamplingAuxSubspace P κ κ_tilde V_h hn L i :=
  Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem hm (Submodule.mem_map_of_mem hw))

/-- Zero-extending any element of `oversamplingAuxSubspace ... i` to `Ω` lands in
`globalAuxSubspace`. -/
theorem embedLocalToGlobal_oversamplingAux_mem_globalAux
    (i : ι_idx) {ν : WeightedH10 (P.K_plus i) κ}
    (hν : ν ∈ oversamplingAuxSubspace P κ κ_tilde V_h hn L i) :
    embedLocalToGlobal (P.K_plus_subset i) κ ν ∈ globalAuxSubspace P κ κ_tilde V_h hn L := by
  have hle : oversamplingAuxSubspace P κ κ_tilde V_h hn L i ≤
      (globalAuxSubspace P κ κ_tilde V_h hn L).comap
        (embedLocalToGlobal (P.K_plus_subset i) κ).toLinearMap := by
    rw [oversamplingAuxSubspace]
    refine iSup₂_le fun m hm y hy ↦ ?_
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hy
    change embedLocalToGlobal (P.K_plus_subset i) κ
        (embedLocalToGlobal (SetLike.coe_subset_coe.mpr hm) κ w) ∈
      globalAuxSubspace P κ κ_tilde V_h hn L
    rw [embedLocalToGlobal_trans (SetLike.coe_subset_coe.mpr hm) (P.K_plus_subset i) κ w]
    exact embedLocalToGlobal_mem_globalAuxSubspace P κ κ_tilde V_h hn L m hw
  exact hle hν

private def cemPrimalForm (i : ι_idx) :
    WeightedH10 (P.K_plus i) κ →L[ℝ] WeightedH10 (P.K_plus i) κ →L[ℝ] ℝ :=
  innerSL ℝ

private def cemConstraintForm (i : ι_idx) :
    WeightedH10 (P.K_plus i) κ →L[ℝ]
      oversamplingAuxSubspace P κ κ_tilde V_h hn L i →L[ℝ] ℝ :=
  let Q := oversamplingAuxSubspace P κ κ_tilde V_h hn L i
  (((ContinuousLinearMap.compL ℝ Q
      (Lp ℝ 2 (volume.restrict (P.K_plus i : Set (EuclideanSpace ℝ (Fin (d + 1)))))) ℝ).flip
    ((weightedValueL (P.K_plus i) κ).comp Q.subtypeL)).comp
    ((weightedL2Form (P.K_plus i) κ_tilde).comp (weightedValueL (P.K_plus i) κ)))

private lemma cemConstraintForm_apply (i : ι_idx)
    (v : WeightedH10 (P.K_plus i) κ)
    (q : oversamplingAuxSubspace P κ κ_tilde V_h hn L i) :
    cemConstraintForm P κ κ_tilde V_h hn L i v q =
      weightedL2Form (P.K_plus i) κ_tilde (weightedValueL (P.K_plus i) κ v)
        (weightedValueL (P.K_plus i) κ q.1) :=
  rfl

private lemma cemPrimalForm_coercive (i : ι_idx) (w : WeightedH10 (P.K_plus i) κ)
    (_ : w ∈ (cemConstraintForm P κ κ_tilde V_h hn L i).ker) :
    1 * ‖w‖ ^ 2 ≤ cemPrimalForm P κ i w w := by
  rw [one_mul, cemPrimalForm, innerSL_apply_apply, real_inner_self_eq_norm_sq]

private lemma cemConstraintForm_flip_ker_eq_bot (i : ι_idx) :
    LinearMap.ker ((cemConstraintForm P κ κ_tilde V_h hn L i).flip :
      oversamplingAuxSubspace P κ κ_tilde V_h hn L i →ₗ[ℝ]
        StrongDual ℝ (WeightedH10 (P.K_plus i) κ)) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro q hq
  have h0 : weightedL2Form (P.K_plus i) κ_tilde (weightedValueL (P.K_plus i) κ q.1)
      (weightedValueL (P.K_plus i) κ q.1) = 0 := by
    have hq' := DFunLike.congr_fun hq q.1
    simpa [cemConstraintForm_apply] using hq'
  obtain ⟨C, hC, hcoerc⟩ := isCoercive_weightedL2Form (P.K_plus i) κ_tilde
  have hle : C * ‖weightedValueL (P.K_plus i) κ q.1‖ * ‖weightedValueL (P.K_plus i) κ q.1‖ ≤ 0 :=
    (hcoerc _).trans_eq h0
  have hnorm0 : ‖weightedValueL (P.K_plus i) κ q.1‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖weightedValueL (P.K_plus i) κ q.1‖ := (norm_nonneg _).lt_of_ne' hne
    linarith [mul_pos (mul_pos hC hpos) hpos]
  exact Subtype.ext (weightedValueL_injective (P.K_plus i) κ
    ((norm_eq_zero.mp hnorm0).trans (map_zero _).symm))

private lemma exists_cemConstraint_infSup (i : ι_idx) :
    ∃ β : ℝ, (cemConstraintForm P κ κ_tilde V_h hn L i).flip.SatisfiesInfSupWith β :=
  exists_satisfiesInfSupWith_of_finiteDimensional
    (cemConstraintForm P κ κ_tilde V_h hn L i).flip
    (cemConstraintForm_flip_ker_eq_bot P κ κ_tilde V_h hn L i)

private def cemAuxVec (i : ι_idx) (k : Fin (n i)) : WeightedH10 (P.K_plus i) κ :=
  embedLocalToGlobal (SetLike.coe_subset_coe.mpr (P.K_le_K_plus i)) κ
    (galerkinLocalEigenbasis (P.K i) κ κ_tilde (V_h i) (hn i) k : WeightedH10 (P.K i) κ)

private def cemLocalMultiplierInOversampling (i : ι_idx) (k : Fin (n i)) :
    oversamplingAuxSubspace P κ κ_tilde V_h hn L i :=
  let Q := oversamplingAuxSubspace P κ κ_tilde V_h hn L i
  have : CompleteSpace Q := FiniteDimensional.completeSpace ℝ Q
  let b_loc := cemConstraintForm P κ κ_tilde V_h hn L i
  ContinuousLinearMap.brezziMultiplier (cemPrimalForm P κ i) b_loc zero_lt_one
    (cemPrimalForm_coercive P κ κ_tilde V_h hn L i)
    (exists_cemConstraint_infSup P κ κ_tilde V_h hn L i).choose_spec
    0 (b_loc (cemAuxVec P κ κ_tilde V_h hn i k))

/-- Local CEM basis function $\phi_j^{(i)} \in V(K_i^+)$ solving the Brezzi saddle-point problem
on the oversampling domain `P.K_plus i`. -/
def cemLocalBasisFunInOversampling (i : ι_idx) (k : Fin (n i)) :
    WeightedH10 (P.K_plus i) κ :=
  let Q := oversamplingAuxSubspace P κ κ_tilde V_h hn L i
  have : CompleteSpace Q := FiniteDimensional.completeSpace ℝ Q
  let b_loc := cemConstraintForm P κ κ_tilde V_h hn L i
  ContinuousLinearMap.brezziPrimal (cemPrimalForm P κ i) b_loc zero_lt_one
    (cemPrimalForm_coercive P κ κ_tilde V_h hn L i)
    (exists_cemConstraint_infSup P κ κ_tilde V_h hn L i).choose_spec
    0 (b_loc (cemAuxVec P κ κ_tilde V_h hn i k))

/-- Global CEM multiscale basis function $\phi_j^{(i)} \in H^1_0(\Omega)$ obtained by zero
extension of `cemLocalBasisFunInOversampling P κ κ_tilde V_h hn L i k` from `P.K_plus i` to `Ω`. -/
def cemLocalBasisFun (i : ι_idx) (k : Fin (n i)) : WeightedH10 Ω κ :=
  embedLocalToGlobal (P.K_plus_subset i) κ
    (cemLocalBasisFunInOversampling P κ κ_tilde V_h hn L i k)

/-- Global CEM Lagrange multiplier $\mu_j^{(i)} \in V_{\mathrm{aux}}$ obtained by zero extension
of the Brezzi multiplier from `oversamplingAuxSubspace ... i`. -/
def cemLocalMultiplier (i : ι_idx) (k : Fin (n i)) : WeightedH10 Ω κ :=
  embedLocalToGlobal (P.K_plus_subset i) κ
    (cemLocalMultiplierInOversampling P κ κ_tilde V_h hn L i k).1

/-- `cemLocalMultiplier P κ κ_tilde V_h hn L i k` belongs to `globalAuxSubspace`. -/
theorem cemLocalMultiplier_mem_globalAuxSubspace (i : ι_idx) (k : Fin (n i)) :
    cemLocalMultiplier P κ κ_tilde V_h hn L i k ∈
      globalAuxSubspace P κ κ_tilde V_h hn L :=
  embedLocalToGlobal_oversamplingAux_mem_globalAux P κ κ_tilde V_h hn L i
    (cemLocalMultiplierInOversampling P κ κ_tilde V_h hn L i k).2

end CEMConstruction

section CEMProperties

variable (P : CoarseMultiscalePartition Ω ι_idx)
  (κ κ_tilde : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
  [IsSlabBoundedDomain Ω] [IsUniformlyEllipticOn Ω κ] [IsUniformlyEllipticOn Ω κ_tilde]
  [IsAlmostEverywherePartition P]
  (V_h : ∀ i : ι_idx, Submodule ℝ (WeightedH10 (P.K i) κ))
  [∀ i : ι_idx, FiniteDimensional ℝ (V_h i)]
  {n : ι_idx → ℕ} (hn : ∀ i : ι_idx, Module.finrank ℝ (V_h i) = n i)
  (L : ι_idx → ℕ)

/-- **First CEM saddle-point equation (`paper1.tex`, line 613)**:
`a(φ_j^{(i)}, v) + s(μ_j^{(i)}, v) = 0` for all `v ∈ V(K_i^+)`. -/
theorem cemLocalBasisFun_primal_eq (i : ι_idx) (k : Fin (n i))
    (v : WeightedH10 (P.K_plus i) κ) :
    weightedDirichletForm Ω κ (cemLocalBasisFun P κ κ_tilde V_h hn L i k).toW1p0
        (embedLocalToGlobal (P.K_plus_subset i) κ v).toW1p0 +
      globalAuxForm P κ_tilde
        (weightedValueL Ω κ (cemLocalMultiplier P κ κ_tilde V_h hn L i k))
        (weightedValueL Ω κ (embedLocalToGlobal (P.K_plus_subset i) κ v)) = 0 := by
  let Q := oversamplingAuxSubspace P κ κ_tilde V_h hn L i
  have : CompleteSpace Q := FiniteDimensional.completeSpace ℝ Q
  let b_loc := cemConstraintForm P κ κ_tilde V_h hn L i
  have hbrezzi : cemPrimalForm P κ i (cemLocalBasisFunInOversampling P κ κ_tilde V_h hn L i k) v +
      b_loc v (cemLocalMultiplierInOversampling P κ κ_tilde V_h hn L i k) = 0 :=
    ContinuousLinearMap.brezziPrimal_eq (cemPrimalForm P κ i) b_loc zero_lt_one
      (cemPrimalForm_coercive P κ κ_tilde V_h hn L i)
      (exists_cemConstraint_infSup P κ κ_tilde V_h hn L i).choose_spec
      0 (b_loc (cemAuxVec P κ κ_tilde V_h hn i k)) v
  have ha_eq : weightedDirichletForm Ω κ
      (cemLocalBasisFun P κ κ_tilde V_h hn L i k).toW1p0
      (embedLocalToGlobal (P.K_plus_subset i) κ v).toW1p0 =
      cemPrimalForm P κ i (cemLocalBasisFunInOversampling P κ κ_tilde V_h hn L i k) v :=
    (congrArg₂ (fun a b ↦ weightedDirichletForm Ω κ a b)
      (toW1p0_embedLocalToGlobal (P.K_plus_subset i) κ _)
      (toW1p0_embedLocalToGlobal (P.K_plus_subset i) κ v)).trans
      ((weightedDirichletForm_subdomainEmbed (P.K_plus_subset i) κ _ _).trans
        (WeightedH10.inner_apply _ _).symm)
  have hs_eq : globalAuxForm P κ_tilde
      (weightedValueL Ω κ (cemLocalMultiplier P κ κ_tilde V_h hn L i k))
      (weightedValueL Ω κ (embedLocalToGlobal (P.K_plus_subset i) κ v)) =
      b_loc v (cemLocalMultiplierInOversampling P κ κ_tilde V_h hn L i k) :=
    (globalAuxForm_eq_weightedL2Form P κ_tilde
      IsAlmostEverywherePartition.ae_mem_iUnion_K _ _).trans <|
      (weightedL2Form_value_embedLocalToGlobal (P.K_plus_subset i) κ κ_tilde _ _).trans
        (weightedL2Form_symm (P.K_plus i) κ_tilde _ _)
  exact (congrArg₂ (· + ·) ha_eq hs_eq).trans hbrezzi

/-- **Second CEM saddle-point equation (`paper1.tex`, line 614)**:
`s(φ_j^{(i)}, ν) = s(ψ_j^{(i)}, ν)` for all `ν ∈ V_aux(K_i^+)`. -/
theorem cemLocalBasisFun_constraint_eq (i : ι_idx) (k : Fin (n i))
    {ν : WeightedH10 (P.K_plus i) κ}
    (hν : ν ∈ oversamplingAuxSubspace P κ κ_tilde V_h hn L i) :
    globalAuxForm P κ_tilde
        (weightedValueL Ω κ (cemLocalBasisFun P κ κ_tilde V_h hn L i k))
        (weightedValueL Ω κ (embedLocalToGlobal (P.K_plus_subset i) κ ν)) =
      globalAuxForm P κ_tilde
        (weightedValueL Ω κ (embedLocalToGlobal (P.K_subset i) κ
          (galerkinLocalEigenbasis (P.K i) κ κ_tilde (V_h i) (hn i) k : WeightedH10 (P.K i) κ)))
        (weightedValueL Ω κ (embedLocalToGlobal (P.K_plus_subset i) κ ν)) := by
  let Q := oversamplingAuxSubspace P κ κ_tilde V_h hn L i
  have : CompleteSpace Q := FiniteDimensional.completeSpace ℝ Q
  let b_loc := cemConstraintForm P κ κ_tilde V_h hn L i
  have hbrezzi : b_loc (cemLocalBasisFunInOversampling P κ κ_tilde V_h hn L i k) ⟨ν, hν⟩ =
      b_loc (cemAuxVec P κ κ_tilde V_h hn i k) ⟨ν, hν⟩ :=
    ContinuousLinearMap.brezziConstraint_eq (cemPrimalForm P κ i) b_loc zero_lt_one
      (cemPrimalForm_coercive P κ κ_tilde V_h hn L i)
      (exists_cemConstraint_infSup P κ κ_tilde V_h hn L i).choose_spec
      0 (b_loc (cemAuxVec P κ κ_tilde V_h hn i k)) ⟨ν, hν⟩
  have hlhs : globalAuxForm P κ_tilde
      (weightedValueL Ω κ (cemLocalBasisFun P κ κ_tilde V_h hn L i k))
      (weightedValueL Ω κ (embedLocalToGlobal (P.K_plus_subset i) κ ν)) =
      b_loc (cemLocalBasisFunInOversampling P κ κ_tilde V_h hn L i k) ⟨ν, hν⟩ :=
    (globalAuxForm_eq_weightedL2Form P κ_tilde
      IsAlmostEverywherePartition.ae_mem_iUnion_K _ _).trans
      (weightedL2Form_value_embedLocalToGlobal (P.K_plus_subset i) κ κ_tilde _ _)
  have htrans : embedLocalToGlobal (P.K_subset i) κ
        (galerkinLocalEigenbasis (P.K i) κ κ_tilde (V_h i) (hn i) k : WeightedH10 (P.K i) κ) =
      embedLocalToGlobal (P.K_plus_subset i) κ (cemAuxVec P κ κ_tilde V_h hn i k) :=
    (embedLocalToGlobal_trans (SetLike.coe_subset_coe.mpr (P.K_le_K_plus i))
      (P.K_plus_subset i) κ _).symm
  have hrhs : globalAuxForm P κ_tilde
      (weightedValueL Ω κ (embedLocalToGlobal (P.K_subset i) κ
        (galerkinLocalEigenbasis (P.K i) κ κ_tilde (V_h i) (hn i) k : WeightedH10 (P.K i) κ)))
      (weightedValueL Ω κ (embedLocalToGlobal (P.K_plus_subset i) κ ν)) =
      b_loc (cemAuxVec P κ κ_tilde V_h hn i k) ⟨ν, hν⟩ :=
    (congrArg (fun x ↦ globalAuxForm P κ_tilde (weightedValueL Ω κ x) _) htrans).trans <|
      (globalAuxForm_eq_weightedL2Form P κ_tilde
        IsAlmostEverywherePartition.ae_mem_iUnion_K _ _).trans
        (weightedL2Form_value_embedLocalToGlobal (P.K_plus_subset i) κ κ_tilde _ _)
  exact hlhs.trans (hbrezzi.trans hrhs.symm)

/-- Under `IsCoarseOversampling P`, the CEM basis function `φ_j^{(i)}` satisfies
`s(φ_j^{(i)}, ν) = s(ψ_j^{(i)}, ν)` against **every** `ν ∈ globalAuxSubspace`. -/
theorem globalAuxForm_cemLocalBasisFun_eq_auxBasis [IsCoarseOversampling P]
    (i : ι_idx) (k : Fin (n i)) {ν : WeightedH10 Ω κ}
    (hν : ν ∈ globalAuxSubspace P κ κ_tilde V_h hn L) :
    globalAuxForm P κ_tilde
        (weightedValueL Ω κ (cemLocalBasisFun P κ κ_tilde V_h hn L i k))
        (weightedValueL Ω κ ν) =
      globalAuxForm P κ_tilde
        (weightedValueL Ω κ (embedLocalToGlobal (P.K_subset i) κ
          (galerkinLocalEigenbasis (P.K i) κ κ_tilde (V_h i) (hn i) k : WeightedH10 (P.K i) κ)))
        (weightedValueL Ω κ ν) := by
  classical
  rw [globalAuxSubspace_eq_span_auxBasis] at hν
  refine Submodule.span_induction (fun x hx ↦ ?_) (by simp only [map_zero])
    (fun x y _ _ hpx hpy ↦ by simp only [map_add, hpx, hpy])
    (fun r x _ hpx ↦ by simp only [map_smul, smul_eq_mul, hpx]) hν
  rcases hx with ⟨⟨m, j⟩, rfl⟩
  let w : WeightedH10 (P.K m) κ :=
    (galerkinLocalEigenbasis (P.K m) κ κ_tilde (V_h m) (hn m) j.1 : WeightedH10 (P.K m) κ)
  rcases IsCoarseOversampling.le_or_disjoint (P := P) i m with hm | hdisj
  · let ν_loc : WeightedH10 (P.K_plus i) κ :=
      embedLocalToGlobal (SetLike.coe_subset_coe.mpr hm) κ w
    have hν_loc : ν_loc ∈ oversamplingAuxSubspace P κ κ_tilde V_h hn L i :=
      embedLocalToGlobal_mem_oversamplingAuxSubspace P κ κ_tilde V_h hn L i m hm
        (galerkinLocalEigenbasis_mem_localAuxSubspace (P.K m) κ κ_tilde (V_h m) (hn m) j.1 j.2)
    have htrans : embedLocalToGlobal (P.K_plus_subset i) κ ν_loc =
        embedLocalToGlobal (P.K_subset m) κ w :=
      embedLocalToGlobal_trans (SetLike.coe_subset_coe.mpr hm) (P.K_plus_subset i) κ w
    exact (congrArg (fun z ↦ globalAuxForm P κ_tilde _ (weightedValueL Ω κ z))
      htrans.symm).trans <|
      (cemLocalBasisFun_constraint_eq P κ κ_tilde V_h hn L i k hν_loc).trans <|
        congrArg (fun z ↦ globalAuxForm P κ_tilde _ (weightedValueL Ω κ z)) htrans
  · have hlhs : globalAuxForm P κ_tilde
        (weightedValueL Ω κ (cemLocalBasisFun P κ κ_tilde V_h hn L i k))
        (weightedValueL Ω κ (embedLocalToGlobal (P.K_subset m) κ w)) = 0 :=
      globalAuxForm_value_embedLocalToGlobal_eq_zero_of_disjoint P (P.K_plus_subset i)
        (P.K_subset m) hdisj.symm κ κ_tilde _ w
    have hdisj_im : Disjoint (P.K i : Set (EuclideanSpace ℝ (Fin (d + 1))))
        (P.K m : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
      hdisj.symm.mono_left (SetLike.coe_subset_coe.mpr (P.K_le_K_plus i))
    have hrhs : globalAuxForm P κ_tilde
        (weightedValueL Ω κ (embedLocalToGlobal (P.K_subset i) κ
          (galerkinLocalEigenbasis (P.K i) κ κ_tilde (V_h i) (hn i) k : WeightedH10 (P.K i) κ)))
        (weightedValueL Ω κ (embedLocalToGlobal (P.K_subset m) κ w)) = 0 :=
      globalAuxForm_value_embedLocalToGlobal_eq_zero_of_disjoint P (P.K_subset i)
        (P.K_subset m) hdisj_im κ κ_tilde _ w
    exact hlhs.trans hrhs.symm

/-- **Exact `Π`-projection of CEM basis functions (`paper1.tex`, lines 614, 628)**: under
`IsCoarseOversampling P`, `Π(φ_j^{(i)}) = ψ_j^{(i)}` for every `i` and `j < L_i`. -/
theorem auxProjectorLp_cemLocalBasisFun_eq [IsCoarseOversampling P]
    (i : ι_idx) (k : Fin (n i)) (hk : (k : ℕ) < L i) :
    auxProjectorLp P κ κ_tilde V_h hn L
        (weightedValueL Ω κ (cemLocalBasisFun P κ κ_tilde V_h hn L i k)) =
      weightedValueL Ω κ (embedLocalToGlobal (P.K_subset i) κ
        (galerkinLocalEigenbasis (P.K i) κ κ_tilde (V_h i) (hn i) k : WeightedH10 (P.K i) κ)) :=
  eq_auxProjectorLp_of_globalAuxForm_eq P κ κ_tilde V_h hn L _
    (embedLocalToGlobal_mem_globalAuxSubspace P κ κ_tilde V_h hn L i
      (galerkinLocalEigenbasis_mem_localAuxSubspace (P.K i) κ κ_tilde (V_h i) (hn i) k hk))
    fun _ hw ↦ globalAuxForm_cemLocalBasisFun_eq_auxBasis P κ κ_tilde V_h hn L i k hw

/-- The CEM multiscale finite element space $V_{\mathrm{cem}} = \mathrm{span}\{\phi_j^{(i)} :
i \in \iota, j < L_i\}$. -/
def cemSubspaceVcem : Submodule ℝ (WeightedH10 Ω κ) :=
  Submodule.span ℝ (Set.range fun p : (i : ι_idx) × {k : Fin (n i) // (k : ℕ) < L i} ↦
    cemLocalBasisFun P κ κ_tilde V_h hn L p.1 p.2.1)

/-- `cemSubspaceVcem` is finite-dimensional. -/
instance instFiniteDimensionalCemSubspaceVcem :
    FiniteDimensional ℝ (cemSubspaceVcem P κ κ_tilde V_h hn L) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

omit [IsAlmostEverywherePartition P] in
/-- Defining equation for `cemSubspaceVcem`. -/
theorem cemSubspaceVcem_def :
    cemSubspaceVcem P κ κ_tilde V_h hn L =
      Submodule.span ℝ (Set.range fun p : (i : ι_idx) × {k : Fin (n i) // (k : ℕ) < L i} ↦
        cemLocalBasisFun P κ κ_tilde V_h hn L p.1 p.2.1) := by
  unfold cemSubspaceVcem; rfl

omit [IsAlmostEverywherePartition P] in
/-- Every CEM multiscale basis function `φ_k^{(i)}` with `(k : ℕ) < L i` belongs to
`cemSubspaceVcem`. -/
theorem cemLocalBasisFun_mem_cemSubspaceVcem (i : ι_idx) (k : Fin (n i)) (hk : (k : ℕ) < L i) :
    cemLocalBasisFun P κ κ_tilde V_h hn L i k ∈ cemSubspaceVcem P κ κ_tilde V_h hn L := by
  rw [cemSubspaceVcem_def]
  exact Submodule.subset_span ⟨⟨i, ⟨k, hk⟩⟩, rfl⟩

omit [IsAlmostEverywherePartition P] in
private lemma embedded_auxBasis_inner_self
    (p : (i : ι_idx) × {k : Fin (n i) // (k : ℕ) < L i}) :
    ⟪embedLocalToGlobal (P.K_subset p.1) κ
        (galerkinLocalEigenbasis (P.K p.1) κ κ_tilde (V_h p.1) (hn p.1) p.2.1 :
          WeightedH10 (P.K p.1) κ),
      embedLocalToGlobal (P.K_subset p.1) κ
        (galerkinLocalEigenbasis (P.K p.1) κ κ_tilde (V_h p.1) (hn p.1) p.2.1 :
          WeightedH10 (P.K p.1) κ)⟫_ℝ = 1 := by
  have hiso : ⟪embedLocalToGlobal (P.K_subset p.1) κ
        (galerkinLocalEigenbasis (P.K p.1) κ κ_tilde (V_h p.1) (hn p.1) p.2.1 :
          WeightedH10 (P.K p.1) κ),
      embedLocalToGlobal (P.K_subset p.1) κ
        (galerkinLocalEigenbasis (P.K p.1) κ κ_tilde (V_h p.1) (hn p.1) p.2.1 :
          WeightedH10 (P.K p.1) κ)⟫_ℝ =
      ‖(galerkinLocalEigenbasis (P.K p.1) κ κ_tilde (V_h p.1) (hn p.1) p.2.1 :
        WeightedH10 (P.K p.1) κ)‖ ^ 2 :=
    (embedLocalToGlobal_isometry (P.K_subset p.1) κ _ _).trans (real_inner_self_eq_norm_sq _)
  rw [hiso, Submodule.norm_coe,
    (galerkinLocalEigenbasis (P.K p.1) κ κ_tilde (V_h p.1) (hn p.1)).orthonormal.1 p.2.1,
    one_pow]

omit [IsAlmostEverywherePartition P] in
private lemma embedded_auxBasis_inner_eq_zero
    (p q : (i : ι_idx) × {k : Fin (n i) // (k : ℕ) < L i}) (hpq : p ≠ q) :
    ⟪embedLocalToGlobal (P.K_subset p.1) κ
        (galerkinLocalEigenbasis (P.K p.1) κ κ_tilde (V_h p.1) (hn p.1) p.2.1 :
          WeightedH10 (P.K p.1) κ),
      embedLocalToGlobal (P.K_subset q.1) κ
        (galerkinLocalEigenbasis (P.K q.1) κ κ_tilde (V_h q.1) (hn q.1) q.2.1 :
          WeightedH10 (P.K q.1) κ)⟫_ℝ = 0 := by
  rcases p with ⟨i₁, k₁⟩
  rcases q with ⟨i₂, k₂⟩
  rcases eq_or_ne i₁ i₂ with rfl | hne
  · have hk_ne : k₁.1 ≠ k₂.1 := fun hk ↦
      hpq (Sigma.ext rfl (heq_of_eq (Subtype.ext hk)))
    have hiso : ⟪embedLocalToGlobal (P.K_subset i₁) κ
          (galerkinLocalEigenbasis (P.K i₁) κ κ_tilde (V_h i₁) (hn i₁) k₁.1 :
            WeightedH10 (P.K i₁) κ),
        embedLocalToGlobal (P.K_subset i₁) κ
          (galerkinLocalEigenbasis (P.K i₁) κ κ_tilde (V_h i₁) (hn i₁) k₂.1 :
            WeightedH10 (P.K i₁) κ)⟫_ℝ =
        ⟪galerkinLocalEigenbasis (P.K i₁) κ κ_tilde (V_h i₁) (hn i₁) k₁.1,
          galerkinLocalEigenbasis (P.K i₁) κ κ_tilde (V_h i₁) (hn i₁) k₂.1⟫_ℝ :=
      (embedLocalToGlobal_isometry (P.K_subset i₁) κ _ _).trans
        (Submodule.coe_inner (V_h i₁) _ _)
    exact hiso.trans
      ((galerkinLocalEigenbasis (P.K i₁) κ κ_tilde (V_h i₁) (hn i₁)).orthonormal.2 hk_ne)
  · exact embedLocalToGlobal_inner_eq_zero_of_disjoint (P.K_subset i₁) (P.K_subset i₂)
      (P.pairwise_disjoint hne) κ _ _

private lemma coeff_eq_zero_of_proj_sum_eq_zero [IsCoarseOversampling P]
    (c : (i : ι_idx) × {k : Fin (n i) // (k : ℕ) < L i} → ℝ)
    (hproj : auxProjectorLp P κ κ_tilde V_h hn L
      (weightedValueL Ω κ (∑ q, c q • cemLocalBasisFun P κ κ_tilde V_h hn L q.1 q.2.1)) = 0)
    (p : (i : ι_idx) × {k : Fin (n i) // (k : ℕ) < L i}) :
    c p = 0 := by
  classical
  let ψ : (i : ι_idx) × {k : Fin (n i) // (k : ℕ) < L i} → WeightedH10 Ω κ := fun q ↦
    embedLocalToGlobal (P.K_subset q.1) κ
      (galerkinLocalEigenbasis (P.K q.1) κ κ_tilde (V_h q.1) (hn q.1) q.2.1 :
        WeightedH10 (P.K q.1) κ)
  have hsum_ψ : ∑ q, c q • ψ q = 0 := by
    apply weightedValueL_injective Ω κ
    rw [map_zero, ← hproj, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, map_smul, map_smul, auxProjectorLp_cemLocalBasisFun_eq P κ κ_tilde V_h hn L q.1
      q.2.1 q.2.2]
  have hinner := congrArg (⟪ψ p, ·⟫_ℝ) hsum_ψ
  rw [inner_zero_right, inner_sum] at hinner
  have hterm : ∀ q, ⟪ψ p, c q • ψ q⟫_ℝ = if p = q then c q else 0 := fun q ↦ by
    rw [real_inner_smul_right]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte]
      have hself : ⟪ψ p, ψ p⟫_ℝ = 1 := embedded_auxBasis_inner_self P κ κ_tilde V_h hn L p
      rw [hself, mul_one]
    · simp only [hpq, ↓reduceIte]
      have hzero : ⟪ψ p, ψ q⟫_ℝ = 0 :=
        embedded_auxBasis_inner_eq_zero P κ κ_tilde V_h hn L p q hpq
      rw [hzero, mul_zero]
  simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hinner
  exact hinner

/-- Under `IsCoarseOversampling P`, the CEM basis functions `{φ_j^{(i)}}` are linearly
independent. -/
theorem linearIndependent_cemLocalBasisFun [IsCoarseOversampling P] :
    LinearIndependent ℝ (fun p : (i : ι_idx) × {k : Fin (n i) // (k : ℕ) < L i} ↦
      cemLocalBasisFun P κ κ_tilde V_h hn L p.1 p.2.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hsum p
  have hproj : auxProjectorLp P κ κ_tilde V_h hn L
      (weightedValueL Ω κ (∑ q, c q • cemLocalBasisFun P κ κ_tilde V_h hn L q.1 q.2.1)) = 0 := by
    rw [hsum, map_zero, map_zero]
  exact coeff_eq_zero_of_proj_sum_eq_zero P κ κ_tilde V_h hn L c hproj p

/-- **Trivial intersection `V_cem ⊓ Ṽ = ⊥` (`paper1.tex`, lines 628–632)**: under
`IsCoarseOversampling P`, `cemSubspaceVcem` and `kernelSpaceVtilde` intersect trivially. -/
theorem disjoint_cemSubspaceVcem_kernelSpaceVtilde [IsCoarseOversampling P] :
    Disjoint (cemSubspaceVcem P κ κ_tilde V_h hn L) (kernelSpaceVtilde P κ κ_tilde V_h hn L) := by
  classical
  rw [Submodule.disjoint_def]
  intro v hv_cem hv_ker
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv_cem
  have hproj : auxProjectorLp P κ κ_tilde V_h hn L
      (weightedValueL Ω κ (∑ q, c q • cemLocalBasisFun P κ κ_tilde V_h hn L q.1 q.2.1)) = 0 := by
    rw [hc]
    exact (mem_kernelSpaceVtilde_iff P κ κ_tilde V_h hn L v).mp hv_ker
  have hc0 : ∀ p, c p = 0 := coeff_eq_zero_of_proj_sum_eq_zero P κ κ_tilde V_h hn L c hproj
  rw [← hc]
  exact Finset.sum_eq_zero fun q _ ↦ by simp [hc0 q]

/-- **Direct-sum splitting `V = V_cem ⊕ Ṽ` (`paper1.tex`, lines 628–632)**: under
`IsCoarseOversampling P`, `cemSubspaceVcem` and `kernelSpaceVtilde` are complementary subspaces
of `WeightedH10 Ω κ`. -/
theorem isCompl_cemSubspaceVcem_kernelSpaceVtilde [IsCoarseOversampling P] :
    IsCompl (cemSubspaceVcem P κ κ_tilde V_h hn L) (kernelSpaceVtilde P κ κ_tilde V_h hn L) := by
  classical
  refine ⟨disjoint_cemSubspaceVcem_kernelSpaceVtilde P κ κ_tilde V_h hn L, ?_⟩
  rw [codisjoint_iff_le_sup]
  intro v _
  obtain ⟨v_aux, hv_aux, hval_eq⟩ :=
    auxProjectorLp_mem_globalAuxSubspace P κ κ_tilde V_h hn L (weightedValueL Ω κ v)
  rw [globalAuxSubspace_eq_span_auxBasis] at hv_aux
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv_aux
  let v_cem : WeightedH10 Ω κ :=
    ∑ p : (i : ι_idx) × {k : Fin (n i) // (k : ℕ) < L i},
      c p • cemLocalBasisFun P κ κ_tilde V_h hn L p.1 p.2.1
  have hv_cem_mem : v_cem ∈ cemSubspaceVcem P κ κ_tilde V_h hn L :=
    Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  have hv_cem_proj : auxProjectorLp P κ κ_tilde V_h hn L (weightedValueL Ω κ v_cem) =
      weightedValueL Ω κ v_aux := by
    rw [← hc]
    simp only [v_cem, map_sum, map_smul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [auxProjectorLp_cemLocalBasisFun_eq P κ κ_tilde V_h hn L p.1 p.2.1 p.2.2]
  have hv_tilde_mem : v - v_cem ∈ kernelSpaceVtilde P κ κ_tilde V_h hn L := by
    rw [mem_kernelSpaceVtilde_iff, map_sub, map_sub, hv_cem_proj, hval_eq, sub_self]
  have hsum : v_cem + (v - v_cem) = v := add_sub_cancel v_cem v
  rw [← hsum]
  exact Submodule.add_mem_sup hv_cem_mem hv_tilde_mem

end CEMProperties

end CEMMethod

end Papers.arxiv_2110_13248

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Mattioli, Adam Sawicki, "On the
   universality and membership problems for quantum gates", arXiv:2110.04210,
   https://arxiv.org/abs/2110.04210, DOI: https://doi.org/10.1063/5.0106615. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Compact
public import PaperLib.Geometry.Lie.IntegralLeaf.Submonoid
public import PaperLib.Geometry.Lie.MostowCompact.SpecialUnitary
public import Mathlib.Analysis.InnerProductSpace.l2Space

import PaperLib.Geometry.Lie.IntegralLeaf.Correspondence
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-!
# Statement Discrepancies and Counterexamples for `arXiv:2110.04210`

Counterexamples under standard Lean axioms documenting statement discrepancies in
`Paper.tex` (`arXiv:2110.04210`).

## Main declarations

* `Papers.arxiv_2110_04210.adCommutant_le_adGroupCentralizer_image_lieExp`,
  `Papers.arxiv_2110_04210.erratum_membership_group2_hypotheses_inconsistent`,
  `Papers.arxiv_2110_04210.erratum_membership_group2_su_inconsistent`: unconditional inclusion
  `C(ad_{X₁}) ≤ C(Ad_{exp(X₁)})` and joint inconsistency of the second membership diagram
  hypotheses as printed.
* `Papers.arxiv_2110_04210.erratum_doubleperp_infinite_dim`,
  `Papers.arxiv_2110_04210.erratum_semidefinite_infinite_dim`: infinite-dimensional
  counterexamples on `lp (fun _ : ℕ ↦ ℝ) 2`.
* `Papers.arxiv_2110_04210.erratum_principal_log_interval_typo`,
  `Papers.arxiv_2110_04210.erratum_principal_log_interval_typo_fin_two`: emptiness of the
  printed principal-logarithm eigenvalue interval `π < Im(z) ≤ π` on any nonempty finite index
  type (and `Fin 2` specialization).

## Source correspondence

* `Paper.tex` (`arXiv:2110.04210`) `` (L919–923),
  `` (L1003–1020):
  `Papers.arxiv_2110_04210.adCommutant_le_adGroupCentralizer_image_lieExp`,
  `Papers.arxiv_2110_04210.erratum_membership_group2_hypotheses_inconsistent`,
  `Papers.arxiv_2110_04210.erratum_membership_group2_su_inconsistent`.
* `Paper.tex` (`arXiv:2110.04210`) `` (L1263–1276),
  `` (L1277–1289):
  `Papers.arxiv_2110_04210.erratum_doubleperp_infinite_dim`,
  `Papers.arxiv_2110_04210.erratum_semidefinite_infinite_dim`.
* `Paper.tex` (`arXiv:2110.04210`) Appendix 5.3 (L1576):
  `Papers.arxiv_2110_04210.erratum_principal_log_interval_typo`,
  `Papers.arxiv_2110_04210.erratum_principal_log_interval_typo_fin_two`.

## Formalization Notes

* ``, `` (`Paper.tex` L919–923, L1003–1020):
  `C(ad_{X₁}) ≤ C(Ad_{exp(X₁)})` makes `C(Ad_{S₁}) = C(Ad_{S₂}) = C(ad_{X₂}) < C(ad_{X₁})`
  jointly inconsistent on every finite-dimensional smooth real Lie group.
* ``, `` (`Paper.tex` L1263–1289): both lemmas fail on
  `lp (fun _ : ℕ ↦ ℝ) 2` with the finitely supported span; require finite dimension.
* Appendix 5.3 (`Paper.tex` L1576): `π < Im(z) ≤ π` is empty (intended `-π < Im(z) ≤ π`).
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace Papers.arxiv_2110_04210

/-! ### Discrepancy 1: Inconsistent centralizer diagram in second membership theorem -/

section Erratum2

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- On any finite-dimensional smooth real Lie group `K`, every endomorphism commuting with `ad X`
for all `X ∈ X₁` also commutes with `Ad (lieExp X)` for all `X ∈ X₁`:
`C_{gl(k)}(ad_{X₁}) ≤ C_{gl(k)}(Ad_{exp(X₁)})`. -/
theorem adCommutant_le_adGroupCentralizer_image_lieExp
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [Group K] [LieGroup I ∞ K] [T2Space K]
    (X₁ : Set (LeftInvariantDerivation I K)) :
    LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) X₁ ≤
      LieAlgebra.endCentralizer ℝ (LeftInvariantDerivation I K)
        ((fun g : K ↦ (TauCeti.Lie.Ad (I := I) g).toLinearEquiv.toLinearMap) ''
          (lieExp (I := I) '' X₁)) := by
  intro T hT
  let g₁ : LieSubalgebra ℝ (LeftInvariantDerivation I K) := LieSubalgebra.lieSpan ℝ _ X₁
  have hT_g₁ : T ∈ LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) (g₁ : Set _) := by
    rwa [LieAlgebra.adCommutant_lieSpan]
  rw [LieAlgebra.mem_adCommutant_iff_commute] at hT_g₁
  have hT_ad : ∀ x ∈ g₁,
      T ∘ₗ LieAlgebra.ad ℝ (LeftInvariantDerivation I K) x =
        LieAlgebra.ad ℝ (LeftInvariantDerivation I K) x ∘ₗ T := fun x hx ↦ by
    simpa only [Commute, SemiconjBy, Module.End.mul_eq_comp] using hT_g₁ x hx
  have hT_Ad := (g₁.forall_comp_ad_eq_iff_forall_comp_Ad_eq T).mp hT_ad
  rw [LieAlgebra.mem_endCentralizer_iff_commute]
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have hmem := LieSubalgebra.lieExp_mem_integralLeafSubgroup (LieSubalgebra.subset_lieSpan hx)
  simpa only [Commute, SemiconjBy, Module.End.mul_eq_comp] using hT_Ad _ hmem

/-- On any finite-dimensional smooth real Lie group `K` and for any subsets `X₁, Y ⊆ Lie(K)` with
`S₁ = lieExp '' X₁`, `S₂ = S₁ ∪ lieExp '' Y`, and `X₂ = X₁ ∪ Y`, the centralizer-diagram
assumptions `C(Ad_{S₁}) = C(Ad_{S₂})`, `C(Ad_{S₂}) = C(ad_{X₂})`, and `C(ad_{X₂}) < C(ad_{X₁})`
are jointly inconsistent. -/
theorem erratum_membership_group2_hypotheses_inconsistent
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [Group K] [LieGroup I ∞ K] [T2Space K]
    (X₁ Y : Set (LeftInvariantDerivation I K)) :
    let S₁ : Set K := lieExp (I := I) '' X₁
    let S₂ : Set K := S₁ ∪ lieExp (I := I) '' Y
    let X₂ : Set (LeftInvariantDerivation I K) := X₁ ∪ Y
    let adGroupCentralizer : Set K →
        LieSubalgebra ℝ (Module.End ℝ (LeftInvariantDerivation I K)) :=
      fun S ↦ LieAlgebra.endCentralizer ℝ (LeftInvariantDerivation I K)
        ((fun g : K ↦ (TauCeti.Lie.Ad (I := I) g).toLinearEquiv.toLinearMap) '' S)
    ¬ (adGroupCentralizer S₁ = adGroupCentralizer S₂ ∧
        adGroupCentralizer S₂ = LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) X₂ ∧
        LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) X₂ <
          LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) X₁) := by
  intro S₁ S₂ X₂ adGroupCentralizer ⟨h12, h22, hstrict⟩
  have hle : LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) X₁ ≤
      LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) X₂ :=
    (adCommutant_le_adGroupCentralizer_image_lieExp X₁).trans (h12.trans h22).le
  exact not_lt_of_ge hle hstrict

section Erratum2SU

open scoped Matrix.SpecialUnitaryGroup

/-- Specialization of `erratum_membership_group2_hypotheses_inconsistent` to `SU(N)`: the
centralizer-diagram assumptions for the second membership theorem are jointly unsatisfiable for
every finite index type `N`. -/
theorem erratum_membership_group2_su_inconsistent
    {N : Type*} [Fintype N] [DecidableEq N]
    (X₁ Y : Set (LeftInvariantDerivation
      𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
      (Matrix.specialUnitaryGroup N ℂ))) :
    let K := Matrix.specialUnitaryGroup N ℂ
    let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
    let S₁ : Set K := lieExp (I := I) '' X₁
    let S₂ : Set K := S₁ ∪ lieExp (I := I) '' Y
    let X₂ : Set (LeftInvariantDerivation I K) := X₁ ∪ Y
    let adGroupCentralizer : Set K →
        LieSubalgebra ℝ (Module.End ℝ (LeftInvariantDerivation I K)) :=
      fun S ↦ LieAlgebra.endCentralizer ℝ (LeftInvariantDerivation I K)
        ((fun g : K ↦ (TauCeti.Lie.Ad (I := I) g).toLinearEquiv.toLinearMap) '' S)
    ¬ (adGroupCentralizer S₁ = adGroupCentralizer S₂ ∧
        adGroupCentralizer S₂ = LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) X₂ ∧
        LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) X₂ <
          LieAlgebra.adCommutant ℝ (LeftInvariantDerivation I K) X₁) :=
  erratum_membership_group2_hypotheses_inconsistent X₁ Y

end Erratum2SU

end Erratum2

/-! ### Discrepancy 2: Infinite-dimensional counterexamples to orthogonal-complement lemmas -/

section Erratum3

private noncomputable def l2InnerBilin :
    LinearMap.BilinForm ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  LinearMap.mk₂ ℝ (fun x y : lp (fun _ : ℕ ↦ ℝ) 2 ↦ inner ℝ x y)
    (fun _ _ _ ↦ inner_add_left _ _ _) (fun _ _ _ ↦ real_inner_smul_left _ _ _)
    (fun _ _ _ ↦ inner_add_right _ _ _) (fun _ _ _ ↦ real_inner_smul_right _ _ _)

private lemma l2InnerBilin_apply (x y : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2InnerBilin x y = inner ℝ x y := rfl

private lemma l2InnerBilin_symm : l2InnerBilin.IsSymm :=
  LinearMap.BilinForm.isSymm_iff.mpr ⟨fun x y ↦ real_inner_comm y x⟩

private lemma l2InnerBilin_orthogonal_top : l2InnerBilin.orthogonal ⊤ = ⊥ := by
  rw [eq_bot_iff]; intro x hx
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hx
  rw [Submodule.mem_bot]; exact inner_self_eq_zero.mp (hx x Submodule.mem_top)

private noncomputable def finSuppSpanL2 : Subspace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  Submodule.span ℝ (Set.range fun n : ℕ ↦ lp.single 2 n (1 : ℝ))

private lemma l2InnerBilin_orthogonal_finSuppSpanL2 :
    l2InnerBilin.orthogonal finSuppSpanL2 = ⊥ := by
  rw [eq_bot_iff]; intro u hu
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hu
  rw [Submodule.mem_bot]; apply lp.ext; ext n
  have hinner : inner ℝ (lp.single 2 n (1 : ℝ)) u = 0 :=
    hu (lp.single 2 n (1 : ℝ)) (Submodule.subset_span ⟨n, rfl⟩)
  rw [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one] at hinner
  exact hinner

private lemma finSuppSpanL2_ne_top : finSuppSpanL2 ≠ ⊤ := by
  have hv_mem : Memℓp (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) 2 := by
    refine memℓp_gen ?_
    refine (summable_geometric_of_lt_one (by norm_num) (by norm_num) :
      Summable fun n : ℕ ↦ (1 / 4 : ℝ) ^ n).congr fun n ↦ ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    calc (1 / 4 : ℝ) ^ n = ((1 / 2 : ℝ) ^ 2) ^ n := by norm_num
      _ = ((1 / 2 : ℝ) ^ n) ^ 2 := pow_right_comm _ _ _
  let v : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n ↦ (1 / 2 : ℝ) ^ n, hv_mem⟩
  have hfin : ∀ w ∈ finSuppSpanL2, ∃ N : ℕ, ∀ n ≥ N, w n = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      refine ⟨k + 1, fun n hn ↦ ?_⟩
      simp only [lp.single_apply]; exact Pi.single_eq_of_ne (by omega) 1
    | zero => exact ⟨0, fun _ _ ↦ rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨Nx, hNx⟩ := hx; obtain ⟨Ny, hNy⟩ := hy
      refine ⟨max Nx Ny, fun n hn ↦ ?_⟩
      simp [hNx n (le_trans (le_max_left _ _) hn), hNy n (le_trans (le_max_right _ _) hn)]
    | smul a x _ hx =>
      obtain ⟨Nx, hNx⟩ := hx; refine ⟨Nx, fun n hn ↦ ?_⟩; simp [hNx n hn]
  intro htop
  obtain ⟨N, hN⟩ := hfin v (htop ▸ Submodule.mem_top)
  exact pow_ne_zero N (by norm_num) (hN N le_rfl)

/-- On the infinite-dimensional real inner product space `lp (fun _ : ℕ ↦ ℝ) 2`, there exist a
symmetric bilinear form `B`, a complement `Vbar` of `V^⊥`, and a subspace `W ≤ V` such that
`(Vbar ⊓ W^⊥)^⊥ ≠ V^⊥ ⊔ W`, showing finite-dimensionality is needed in the double-orthogonal
identity. -/
theorem erratum_doubleperp_infinite_dim :
    let V := lp (fun _ : ℕ ↦ ℝ) 2
    ∃ (B : LinearMap.BilinForm ℝ V) (Vbar W : Subspace ℝ V),
      B.IsSymm ∧
      IsCompl (B.orthogonal ⊤) Vbar ∧
      B.orthogonal (Vbar ⊓ B.orthogonal W) ≠ B.orthogonal ⊤ ⊔ W := by
  refine ⟨l2InnerBilin, ⊤, finSuppSpanL2, l2InnerBilin_symm, ?_, ?_⟩
  · rw [l2InnerBilin_orthogonal_top]; exact isCompl_bot_top
  · rw [l2InnerBilin_orthogonal_finSuppSpanL2, inf_bot_eq, l2InnerBilin_orthogonal_top, bot_sup_eq]
    have hbot : l2InnerBilin.orthogonal (⊥ : Subspace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) = ⊤ := by
      rw [eq_top_iff]; intro x _; rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro y hy; rw [(Submodule.mem_bot ℝ).mp hy, map_zero, LinearMap.zero_apply]
    rw [hbot]; exact finSuppSpanL2_ne_top.symm

/-- On the infinite-dimensional real inner product space `lp (fun _ : ℕ ↦ ℝ) 2`, there exist a
symmetric positive-semidefinite bilinear form `B` and a subspace `W ≤ V` such that
`Disjoint (V^⊥) W` holds, yet `¬ IsCompl W (W^⊥)`, showing finite-dimensionality is needed for the
semidefinite orthogonal splitting equivalence. -/
theorem erratum_semidefinite_infinite_dim :
    let V := lp (fun _ : ℕ ↦ ℝ) 2
    ∃ (B : LinearMap.BilinForm ℝ V) (W : Subspace ℝ V),
      B.IsSymm ∧
      ((∀ x : V, 0 ≤ B x x) ∨ (∀ x : V, B x x ≤ 0)) ∧
      Disjoint (B.orthogonal ⊤) W ∧
      ¬ IsCompl W (B.orthogonal W) := by
  refine ⟨l2InnerBilin, finSuppSpanL2, l2InnerBilin_symm, ?_, ?_, ?_⟩
  · exact Or.inl fun x ↦ by rw [l2InnerBilin_apply]; exact real_inner_self_nonneg
  · rw [l2InnerBilin_orthogonal_top]; exact disjoint_bot_left
  · intro hcompl; have hsup := hcompl.sup_eq_top
    rw [l2InnerBilin_orthogonal_finSuppSpanL2, sup_bot_eq] at hsup
    exact finSuppSpanL2_ne_top hsup

end Erratum3

/-! ### Discrepancy 3: Appendix 5.3 principal logarithm interval typo -/

section Erratum4

/-- Under the printed eigenvalue condition `π < Im(z) ≤ π`, for any nonempty finite index type
`N`, no complex `N × N` matrix `X` satisfies `NormedSpace.exp X = 1` with all eigenvalues in
`{z : ℂ | π < z.im ∧ z.im ≤ π}`. -/
theorem erratum_principal_log_interval_typo
    {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N] :
    ¬ ∃ X : Matrix N N ℂ,
      NormedSpace.exp X = 1 ∧
        ∀ z ∈ spectrum ℂ X, Real.pi < z.im ∧ z.im ≤ Real.pi := by
  rintro ⟨X, _, hspec⟩
  obtain ⟨z, hz⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ X
  have h := hspec z hz
  exact absurd h.1 (not_lt.mpr h.2)

/-- Specialization of `erratum_principal_log_interval_typo` to `2 × 2` complex matrices (`Fin 2`),
refuting the printed interval `π < Im(z) ≤ π` for `A = 1`. -/
theorem erratum_principal_log_interval_typo_fin_two :
    ¬ ∃ X : Matrix (Fin 2) (Fin 2) ℂ,
      NormedSpace.exp X = 1 ∧
        ∀ z ∈ spectrum ℂ X, Real.pi < z.im ∧ z.im ≤ Real.pi :=
  erratum_principal_log_interval_typo

end Erratum4

end Papers.arxiv_2110_04210

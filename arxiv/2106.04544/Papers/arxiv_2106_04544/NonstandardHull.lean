module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Barrett, Isaac Goldbring,
   "Everettian mechanics with hyperfinitely many worlds", arXiv:2106.04544 (v1),
   https://arxiv.org/abs/2106.04544. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04544.HyperfiniteHilbert
public import PaperLib.ModelTheory.Saturation.CountablyIncomplete
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded
import PaperLib.ModelTheory.Saturation.SIntegrability

/-!
# Nonstandard Hulls of Hyperfinite-Dimensional Hilbert Spaces and Hull Extensions

Formalizes the nonstandard hull `°H_hyp = fin(H_hyp) / mon(H_hyp)` of a hyperfinite-dimensional
subspace `H_hyp`, its Hilbert-space structure (including completeness under countable
incompleteness of the ultrafilter), the canonical isometric embedding `H →ₗᵢ[ℂ] °H_hyp`, the
nonstandard hull of internally self-adjoint operators via resolvents and graphs, and Raab's
theorem that the natural extension of a self-adjoint operator on a core is a hull extension.

## Main declarations

* `Papers.arxiv_2106_04544.finSubmodule`, `Papers.arxiv_2106_04544.monSubmodule`,
  `Papers.arxiv_2106_04544.NonstandardHull`: finite vectors, infinitesimal vectors, and the
  nonstandard hull quotient `°H_hyp`.
* `Papers.arxiv_2106_04544.isCountablyIncomplete_iff_exists_tendsto_atTop`,
  `Papers.arxiv_2106_04544.isCountablyIncomplete_directedUltrafilter`,
  `Papers.arxiv_2106_04544.completeSpace_nonstandardHull`: equivalence of
  `Filter.IsCountablyIncomplete` with an unbounded map `I → ℕ` and completeness of
  `NonstandardHull H_hyp`.
* `Papers.arxiv_2106_04544.hullEmbed`: canonical linear isometry `H →ₗᵢ[ℂ] NonstandardHull H_hyp`
  when `H_hyp` is adapted to a dense subspace `M ≤ H`.
* `Papers.arxiv_2106_04544.IsNearstandard`, `Papers.arxiv_2106_04544.stdPart`: nearstandard
  elements of `H_hyp` and their standard parts in `H` (via `Ultrafilter.st`).
* `Papers.arxiv_2106_04544.InternalSelfAdjointOp`,
  `Papers.arxiv_2106_04544.InternalSelfAdjointOp.hullResolventNegI`,
  `Papers.arxiv_2106_04544.InternalSelfAdjointOp.hullOpGraph`,
  `Papers.arxiv_2106_04544.InternalSelfAdjointOp.IsHullExtensionOf`,
  `Papers.arxiv_2106_04544.InternalSelfAdjointOp.IsHullExtensionOf.hullOpGraph_eq_of_mem_range`:
  internal self-adjoint operators on `H_hyp`, their nonstandard hull resolvents and graphs,
  hull extensions, and single-valuedness on the embedded domain.
* `Papers.arxiv_2106_04544.HyperfiniteSubspace.naturalExtension_isHullExtensionOf`:
  Theorem (`main.tex:424-426`) showing that if `M` is a core of `A` and `H_hyp` is adapted to `M`,
  then the natural extension `A_{H_hyp}` is a hull extension of `A`.

## Source correspondence

* Section 4.2, Nearstandardness (`main.tex:388`): `IsNearstandard`, `stdPart`.
* Section 4.2, Nonstandard hull & embedding (`main.tex:408`): `NonstandardHull`, `hullEmbed`.
* Section 4.2, Hull extension (`main.tex:410-412`): `InternalSelfAdjointOp.hullOpGraph`,
  `InternalSelfAdjointOp.IsHullExtensionOf`.
* Section 4.2, Theorem (`main.tex:424-426`):
  `HyperfiniteSubspace.naturalExtension_isHullExtensionOf`.
-/

@[expose] public section

open Filter Set Submodule TopologicalSpace
open scoped Topology ENNReal InnerProductSpace LinearPMap ComplexConjugate

namespace Papers.arxiv_2106_04544

universe u v

section HullSpace

variable {I : Type u} {U : Ultrafilter I}
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Internal finite norm bound `‖x‖ ∈ fin(*ℝ)` for `x : Germ U.toFilter H`. -/
def IsFiniteNorm (U : Ultrafilter I) (x : Germ U.toFilter H) : Prop :=
  ∃ M : ℝ, Germ.liftOn x (fun f ↦ ∀ᶠ i in U.toFilter, ‖f i‖ ≤ M)
    (fun _ _ h ↦ propext (eventually_congr (h.mono fun _ hi ↦ by rw [hi])))

omit [InnerProductSpace ℂ H] in
theorem isFiniteNorm_coe {f : I → H} :
    IsFiniteNorm U (f : Germ U.toFilter H) ↔ ∃ M : ℝ, ∀ᶠ i in U.toFilter, ‖f i‖ ≤ M :=
  Iff.rfl

/-- Internal infinitesimal norm `‖x‖ ≈ 0` for `x : Germ U.toFilter H`. -/
def IsInfinitesimalNorm (U : Ultrafilter I) (x : Germ U.toFilter H) : Prop :=
  Germ.liftOn x (fun f ↦ Tendsto (fun i ↦ ‖f i‖) U.toFilter (𝓝 0))
    (fun _ _ h ↦ propext (tendsto_congr' (h.mono fun _ hi ↦ by dsimp only; rw [hi])))

omit [InnerProductSpace ℂ H] in
theorem isInfinitesimalNorm_coe {f : I → H} :
    IsInfinitesimalNorm U (f : Germ U.toFilter H) ↔
      Tendsto (fun i ↦ ‖f i‖) U.toFilter (𝓝 0) :=
  Iff.rfl

omit [InnerProductSpace ℂ H] in
theorem IsInfinitesimalNorm.isFiniteNorm {x : Germ U.toFilter H} (hx : IsInfinitesimalNorm U x) :
    IsFiniteNorm U x := by
  revert hx
  refine Germ.inductionOn x fun f hf ↦ ?_
  rw [isInfinitesimalNorm_coe] at hf
  rw [isFiniteNorm_coe]
  refine ⟨1, (hf.eventually (Metric.ball_mem_nhds 0 zero_lt_one)).mono fun _ hi ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hi
  exact hi.le

/-- The `ℂ`-submodule `fin(H_hyp)` of finite-norm internal elements of `H_hyp`. -/
noncomputable def finSubmodule (H_hyp : HyperfiniteSubspace U H) :
    Submodule ℂ (Germ U.toFilter H) where
  carrier := {x | H_hyp.InternalMem x ∧ IsFiniteNorm U x}
  zero_mem' := ⟨Eventually.of_forall fun i ↦ (H_hyp.stage i).zero_mem,
    ⟨0, Eventually.of_forall fun _ ↦ by simp⟩⟩
  add_mem' {x y} hx hy := by
    rcases hx with ⟨hx_mem, hx_fin⟩
    rcases hy with ⟨hy_mem, hy_fin⟩
    revert hx_mem hx_fin hy_mem hy_fin
    refine Germ.inductionOn₂ x y fun f g hf_mem hf_fin hg_mem hg_fin ↦ ?_
    refine ⟨?_, ?_⟩
    · rw [HyperfiniteSubspace.internalMem_coe] at hf_mem hg_mem
      rw [← Germ.coe_add, HyperfiniteSubspace.internalMem_coe]
      filter_upwards [hf_mem, hg_mem] with i hfi hgi
      exact (H_hyp.stage i).add_mem hfi hgi
    · obtain ⟨Mf, hMf⟩ := hf_fin
      obtain ⟨Mg, hMg⟩ := hg_fin
      refine ⟨Mf + Mg, ?_⟩
      filter_upwards [hMf, hMg] with i hfi hgi
      exact (norm_add_le _ _).trans (add_le_add hfi hgi)
  smul_mem' c {x} hx := by
    rcases hx with ⟨hx_mem, hx_fin⟩
    revert hx_mem hx_fin
    refine Germ.inductionOn x fun f hf_mem hf_fin ↦ ?_
    refine ⟨?_, ?_⟩
    · rw [HyperfiniteSubspace.internalMem_coe] at hf_mem
      rw [← Germ.coe_smul, HyperfiniteSubspace.internalMem_coe]
      filter_upwards [hf_mem] with i hfi
      exact (H_hyp.stage i).smul_mem c hfi
    · obtain ⟨Mf, hMf⟩ := hf_fin
      refine ⟨‖c‖ * Mf, ?_⟩
      filter_upwards [hMf] with i hfi
      dsimp only [Function.comp_apply]
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left hfi (norm_nonneg c)

/-- Chosen representative sequence `I → H` of a finite-norm internal vector in `H_hyp`. -/
noncomputable def finRep {H_hyp : HyperfiniteSubspace U H}
    (x : finSubmodule H_hyp) : I → H :=
  Quot.out x.1

private lemma finRep_coe {H_hyp : HyperfiniteSubspace U H} (x : finSubmodule H_hyp) :
    (finRep x : Germ U.toFilter H) = x.1 :=
  Quot.out_eq x.1

private lemma finRep_mem {H_hyp : HyperfiniteSubspace U H} (x : finSubmodule H_hyp) :
    ∀ᶠ i in U.toFilter, finRep x i ∈ H_hyp.stage i := by
  have h := x.2.1
  rwa [← finRep_coe x, HyperfiniteSubspace.internalMem_coe] at h

private lemma finRep_fin {H_hyp : HyperfiniteSubspace U H} (x : finSubmodule H_hyp) :
    ∃ M : ℝ, ∀ᶠ i in U.toFilter, ‖finRep x i‖ ≤ M := by
  have h := x.2.2
  rwa [← finRep_coe x, isFiniteNorm_coe] at h

private lemma finRep_add {H_hyp : HyperfiniteSubspace U H} (x y : finSubmodule H_hyp) :
    ∀ᶠ i in U.toFilter, finRep (x + y) i = finRep x i + finRep y i := by
  refine Germ.coe_eq.mp ?_
  rw [finRep_coe (x + y)]
  change x.1 + y.1 = ((fun i ↦ finRep x i + finRep y i) : Germ U.toFilter H)
  rw [← finRep_coe x, ← finRep_coe y]
  rfl

private lemma finRep_smul {H_hyp : HyperfiniteSubspace U H} (c : ℂ) (x : finSubmodule H_hyp) :
    ∀ᶠ i in U.toFilter, finRep (c • x) i = c • finRep x i := by
  refine Germ.coe_eq.mp ?_
  rw [finRep_coe (c • x)]
  change c • x.1 = ((fun i ↦ c • finRep x i) : Germ U.toFilter H)
  rw [← finRep_coe x]
  rfl

/-- The `ℂ`-submodule `mon(H_hyp)` of infinitesimal-norm internal elements of `H_hyp`. -/
noncomputable def monSubmodule (H_hyp : HyperfiniteSubspace U H) :
    Submodule ℂ (finSubmodule H_hyp) where
  carrier := {x | IsInfinitesimalNorm U x.1}
  zero_mem' := by
    change Tendsto (fun _ : I ↦ ‖(0 : H)‖) U.toFilter (𝓝 0)
    simp
  add_mem' {x y} hx hy := by
    have hx' : Tendsto (fun i ↦ ‖finRep x i‖) U.toFilter (𝓝 0) := by
      rwa [Set.mem_ofPred_eq, ← finRep_coe x, isInfinitesimalNorm_coe] at hx
    have hy' : Tendsto (fun i ↦ ‖finRep y i‖) U.toFilter (𝓝 0) := by
      rwa [Set.mem_ofPred_eq, ← finRep_coe y, isInfinitesimalNorm_coe] at hy
    rw [Set.mem_ofPred_eq, ← finRep_coe (x + y), isInfinitesimalNorm_coe]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using hx'.add hy')
    filter_upwards [finRep_add x y] with i hi
    rw [hi]
    exact norm_add_le _ _
  smul_mem' c {x} hx := by
    have hx' : Tendsto (fun i ↦ ‖finRep x i‖) U.toFilter (𝓝 0) := by
      rwa [Set.mem_ofPred_eq, ← finRep_coe x, isInfinitesimalNorm_coe] at hx
    rw [Set.mem_ofPred_eq, ← finRep_coe (c • x), isInfinitesimalNorm_coe]
    have hmul : Tendsto (fun i ↦ ‖c‖ * ‖finRep x i‖) U.toFilter (𝓝 0) := by
      simpa using hx'.const_mul ‖c‖
    refine hmul.congr' ?_
    filter_upwards [finRep_smul c x] with i hi
    rw [hi, norm_smul]

@[simp] theorem mem_monSubmodule_iff {H_hyp : HyperfiniteSubspace U H} (x : finSubmodule H_hyp) :
    x ∈ monSubmodule H_hyp ↔ IsInfinitesimalNorm U x.1 :=
  Iff.rfl

/-- Standard part of the internal inner product `⟪x, y⟫_ℂ` on `finSubmodule H_hyp`. -/
noncomputable def finInnerLim {H_hyp : HyperfiniteSubspace U H} (x y : finSubmodule H_hyp) : ℂ :=
  limUnder U.toFilter (fun i ↦ ⟪finRep x i, finRep y i⟫_ℂ)

theorem tendsto_finInnerLim {H_hyp : HyperfiniteSubspace U H} (x y : finSubmodule H_hyp) :
    Tendsto (fun i ↦ ⟪finRep x i, finRep y i⟫_ℂ) U.toFilter (𝓝 (finInnerLim x y)) := by
  obtain ⟨Mx, hMx⟩ := finRep_fin x
  obtain ⟨My, hMy⟩ := finRep_fin y
  let R : ℝ := max Mx 0 * max My 0
  have hmem : ∀ᶠ i in U.toFilter, ⟪finRep x i, finRep y i⟫_ℂ ∈ Metric.closedBall (0 : ℂ) R := by
    filter_upwards [hMx, hMy] with i hxi hyi
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖⟪finRep x i, finRep y i⟫_ℂ‖ ≤ ‖finRep x i‖ * ‖finRep y i‖ := norm_inner_le_norm _ _
      _ ≤ max Mx 0 * max My 0 :=
          mul_le_mul (hxi.trans (le_max_left Mx 0)) (hyi.trans (le_max_left My 0))
            (norm_nonneg _) (le_max_right Mx 0)
  obtain ⟨z, _, hz⟩ := (ProperSpace.isCompact_closedBall (0 : ℂ) R).ultrafilter_le_nhds
    (U.map (fun i ↦ ⟪finRep x i, finRep y i⟫_ℂ)) (Filter.le_principal_iff.mpr hmem)
  exact tendsto_nhds_limUnder ⟨z, hz⟩

theorem finInnerLim_conj_symm {H_hyp : HyperfiniteSubspace U H} (x y : finSubmodule H_hyp) :
    starRingEnd ℂ (finInnerLim y x) = finInnerLim x y := by
  have h1 : Tendsto (fun i ↦ starRingEnd ℂ ⟪finRep y i, finRep x i⟫_ℂ) U.toFilter
      (𝓝 (starRingEnd ℂ (finInnerLim y x))) :=
    (Complex.continuous_conj.tendsto _).comp (tendsto_finInnerLim y x)
  have h2 : (fun i ↦ starRingEnd ℂ ⟪finRep y i, finRep x i⟫_ℂ) =
      fun i ↦ ⟪finRep x i, finRep y i⟫_ℂ := by
    ext i; exact inner_conj_symm _ _
  rw [h2] at h1
  exact tendsto_nhds_unique h1 (tendsto_finInnerLim x y)

theorem finInnerLim_add_left {H_hyp : HyperfiniteSubspace U H} (x y z : finSubmodule H_hyp) :
    finInnerLim (x + y) z = finInnerLim x z + finInnerLim y z := by
  have h1 : Tendsto (fun i ↦ ⟪finRep (x + y) i, finRep z i⟫_ℂ) U.toFilter
      (𝓝 (finInnerLim x z + finInnerLim y z)) := by
    refine ((tendsto_finInnerLim x z).add (tendsto_finInnerLim y z)).congr' ?_
    filter_upwards [finRep_add x y] with i hi
    rw [hi, inner_add_left]
  exact tendsto_nhds_unique (tendsto_finInnerLim (x + y) z) h1

theorem finInnerLim_smul_left {H_hyp : HyperfiniteSubspace U H} (x y : finSubmodule H_hyp) (c : ℂ) :
    finInnerLim (c • x) y = starRingEnd ℂ c * finInnerLim x y := by
  have h1 : Tendsto (fun i ↦ ⟪finRep (c • x) i, finRep y i⟫_ℂ) U.toFilter
      (𝓝 (starRingEnd ℂ c * finInnerLim x y)) := by
    refine ((tendsto_finInnerLim x y).const_mul _).congr' ?_
    filter_upwards [finRep_smul c x] with i hi
    rw [hi, inner_smul_left]
  exact tendsto_nhds_unique (tendsto_finInnerLim (c • x) y) h1

theorem finInnerLim_self_re {H_hyp : HyperfiniteSubspace U H} (x : finSubmodule H_hyp) :
    Tendsto (fun i ↦ ‖finRep x i‖ ^ 2) U.toFilter (𝓝 (RCLike.re (finInnerLim x x))) := by
  have h1 : Tendsto (fun i ↦ RCLike.re ⟪finRep x i, finRep x i⟫_ℂ) U.toFilter
      (𝓝 (RCLike.re (finInnerLim x x))) :=
    (Complex.continuous_re.tendsto _).comp (tendsto_finInnerLim x x)
  have heq : (fun i ↦ ‖finRep x i‖ ^ 2) = fun i ↦ RCLike.re ⟪finRep x i, finRep x i⟫_ℂ := by
    ext i; exact InnerProductSpace.norm_sq_eq_re_inner _
  rwa [heq]

theorem finInnerLim_eq_zero_of_left_mem {H_hyp : HyperfiniteSubspace U H}
    {x : finSubmodule H_hyp} (hx : x ∈ monSubmodule H_hyp) (y : finSubmodule H_hyp) :
    finInnerLim x y = 0 := by
  have hx' : Tendsto (fun i ↦ ‖finRep x i‖) U.toFilter (𝓝 0) := by
    change IsInfinitesimalNorm U x.1 at hx
    rwa [← finRep_coe x, isInfinitesimalNorm_coe] at hx
  obtain ⟨My, hMy⟩ := finRep_fin y
  have hnorm0 : Tendsto (fun i ↦ ‖⟪finRep x i, finRep y i⟫_ℂ‖) U.toFilter (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using hx'.mul_const (max My 0))
    filter_upwards [hMy] with i hyi
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hyi.trans (le_max_left My 0)) (norm_nonneg _))
  exact tendsto_nhds_unique (tendsto_finInnerLim x y)
    (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0)

theorem finInnerLim_eq_zero_of_right_mem {H_hyp : HyperfiniteSubspace U H}
    (x : finSubmodule H_hyp) {y : finSubmodule H_hyp} (hy : y ∈ monSubmodule H_hyp) :
    finInnerLim x y = 0 := by
  rw [← finInnerLim_conj_symm, finInnerLim_eq_zero_of_left_mem hy x, map_zero]

/-- The **nonstandard hull** `°H_hyp = fin(H_hyp) / mon(H_hyp)` of a hyperfinite-dimensional
subspace `H_hyp`. -/
def NonstandardHull (H_hyp : HyperfiniteSubspace U H) : Type max u v :=
  (finSubmodule H_hyp) ⧸ (monSubmodule H_hyp)

noncomputable instance instAddCommGroupNonstandardHull (H_hyp : HyperfiniteSubspace U H) :
    AddCommGroup (NonstandardHull H_hyp) :=
  Submodule.Quotient.addCommGroup (monSubmodule H_hyp)

noncomputable instance instModuleNonstandardHull (H_hyp : HyperfiniteSubspace U H) :
    Module ℂ (NonstandardHull H_hyp) :=
  Submodule.Quotient.module (monSubmodule H_hyp)

/-- Induced inner product function on `NonstandardHull H_hyp`. -/
noncomputable def hullInnerAux (H_hyp : HyperfiniteSubspace U H) :
    NonstandardHull H_hyp → NonstandardHull H_hyp → ℂ :=
  Quotient.lift₂ finInnerLim fun x₁ y₁ x₂ y₂ hx hy ↦ by
    change (Submodule.quotientRel (monSubmodule H_hyp)).r x₁ x₂ at hx
    change (Submodule.quotientRel (monSubmodule H_hyp)).r y₁ y₂ at hy
    rw [Submodule.quotientRel_def] at hx hy
    have h1 : finInnerLim x₁ y₁ - finInnerLim x₂ y₂ =
        finInnerLim (x₁ - x₂) y₁ + finInnerLim x₂ (y₁ - y₂) := by
      have ha : finInnerLim x₁ y₁ = finInnerLim (x₁ - x₂) y₁ + finInnerLim x₂ y₁ := by
        rw [← finInnerLim_add_left, sub_add_cancel]
      have hb : finInnerLim x₂ y₁ = finInnerLim x₂ (y₁ - y₂) + finInnerLim x₂ y₂ := by
        rw [← finInnerLim_conj_symm, ← finInnerLim_conj_symm x₂ (y₁ - y₂),
          ← finInnerLim_conj_symm x₂ y₂, ← map_add, ← finInnerLim_add_left, sub_add_cancel]
      linear_combination ha + hb
    rw [← sub_eq_zero, h1, finInnerLim_eq_zero_of_left_mem hx y₁,
      finInnerLim_eq_zero_of_right_mem x₂ hy, add_zero]

/-- Pre-Hilbert inner-product core structure on the nonstandard hull `°H_hyp`. -/
@[instance_reducible] noncomputable def hullInnerCore (H_hyp : HyperfiniteSubspace U H) :
    InnerProductSpace.Core ℂ (NonstandardHull H_hyp) where
  inner := hullInnerAux H_hyp
  conj_inner_symm u v := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (monSubmodule H_hyp) u
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (monSubmodule H_hyp) v
    exact finInnerLim_conj_symm x y
  re_inner_nonneg u := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (monSubmodule H_hyp) u
    exact ge_of_tendsto' (finInnerLim_self_re x) fun _ ↦ sq_nonneg _
  add_left u v w := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (monSubmodule H_hyp) u
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (monSubmodule H_hyp) v
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective (monSubmodule H_hyp) w
    exact finInnerLim_add_left x y z
  smul_left u v c := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (monSubmodule H_hyp) u
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (monSubmodule H_hyp) v
    exact finInnerLim_smul_left x y c
  definite u hu := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (monSubmodule H_hyp) u
    change Submodule.Quotient.mk x = 0
    rw [Submodule.Quotient.mk_eq_zero]
    change IsInfinitesimalNorm U x.1
    rw [← finRep_coe x, isInfinitesimalNorm_coe]
    have hre : RCLike.re (finInnerLim x x) = 0 := by
      rw [Submodule.mkQ_apply] at hu
      change RCLike.re (hullInnerAux H_hyp (Submodule.Quotient.mk x) (Submodule.Quotient.mk x)) = 0
      rw [hu, map_zero]
    have hsq := finInnerLim_self_re x
    rw [hre] at hsq
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    have heq : (fun i ↦ Real.sqrt (‖finRep x i‖ ^ 2)) = fun i ↦ ‖finRep x i‖ := by
      ext i; exact Real.sqrt_sq (norm_nonneg _)
    change Tendsto (fun i ↦ Real.sqrt (‖finRep x i‖ ^ 2)) U.toFilter (𝓝 0) at hsqrt
    rwa [heq] at hsqrt

noncomputable instance instNormedAddCommGroupNonstandardHull (H_hyp : HyperfiniteSubspace U H) :
    NormedAddCommGroup (NonstandardHull H_hyp) :=
  (hullInnerCore H_hyp).toNormedAddCommGroup

noncomputable instance instInnerProductSpaceNonstandardHull (H_hyp : HyperfiniteSubspace U H) :
    InnerProductSpace ℂ (NonstandardHull H_hyp) :=
  InnerProductSpace.ofCore (hullInnerCore H_hyp).toCore

/-- Quotient projection `fin(H_hyp) →ₗ[ℂ] °H_hyp`. -/
noncomputable def toHull (H_hyp : HyperfiniteSubspace U H) :
    finSubmodule H_hyp →ₗ[ℂ] NonstandardHull H_hyp where
  toFun := Submodule.Quotient.mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toHull_surjective (H_hyp : HyperfiniteSubspace U H) :
    Function.Surjective (toHull H_hyp) :=
  Submodule.mkQ_surjective (monSubmodule H_hyp)

theorem toHull_eq_zero_iff {H_hyp : HyperfiniteSubspace U H} (x : finSubmodule H_hyp) :
    toHull H_hyp x = 0 ↔ x ∈ monSubmodule H_hyp :=
  Submodule.Quotient.mk_eq_zero (monSubmodule H_hyp)

theorem inner_toHull_eq {H_hyp : HyperfiniteSubspace U H} (x y : finSubmodule H_hyp) :
    ⟪toHull H_hyp x, toHull H_hyp y⟫_ℂ = finInnerLim x y :=
  rfl

theorem norm_toHull_sq_eq {H_hyp : HyperfiniteSubspace U H} (x : finSubmodule H_hyp) :
    ‖toHull H_hyp x‖ ^ 2 = RCLike.re (finInnerLim x x) := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_toHull_eq]

theorem tendsto_norm_toHull {H_hyp : HyperfiniteSubspace U H} (x : finSubmodule H_hyp) :
    Tendsto (fun i ↦ ‖finRep x i‖) U.toFilter (𝓝 ‖toHull H_hyp x‖) := by
  have h1 := (Real.continuous_sqrt.tendsto _).comp (finInnerLim_self_re x)
  rw [← norm_toHull_sq_eq x, Real.sqrt_sq (norm_nonneg _)] at h1
  have heq : (fun i ↦ Real.sqrt (‖finRep x i‖ ^ 2)) = fun i ↦ ‖finRep x i‖ := by
    ext i; exact Real.sqrt_sq (norm_nonneg _)
  change Tendsto (fun i ↦ Real.sqrt (‖finRep x i‖ ^ 2)) U.toFilter (𝓝 ‖toHull H_hyp x‖) at h1
  rwa [heq] at h1

theorem norm_toHull_le_of_eventually_le {H_hyp : HyperfiniteSubspace U H}
    (x : finSubmodule H_hyp) {C : ℝ} (hC : ∀ᶠ i in U.toFilter, ‖finRep x i‖ ≤ C) :
    ‖toHull H_hyp x‖ ≤ C :=
  le_of_tendsto (tendsto_norm_toHull x) hC

end HullSpace

/-! ### Completeness of `NonstandardHull` under countable incompleteness -/

section Completeness

variable {I : Type u} {U : Ultrafilter I}

/-- An ultrafilter `U` is countably incomplete (`Filter.IsCountablyIncomplete`) if and only if
there is a sequence `κ : I → ℕ` tending to `∞` along `U`. -/
theorem isCountablyIncomplete_iff_exists_tendsto_atTop (U : Ultrafilter I) :
    U.toFilter.IsCountablyIncomplete ↔ ∃ κ : I → ℕ, Tendsto κ U.toFilter atTop := by
  classical
  constructor
  · intro hU
    obtain ⟨S, hS_anti, hS_mem, hS_inter⟩ :=
      Ultrafilter.isCountablyIncomplete_iff_exists_antitone_seq.mp hU
    have hex : ∀ i : I, ∃ n : ℕ, i ∉ S n := by
      intro i
      by_contra! hall
      have hi : i ∈ ⋂ n, S n := Set.mem_iInter.mpr hall
      rw [hS_inter] at hi
      exact hi
    let κ : I → ℕ := fun i ↦ Nat.find (hex i)
    refine ⟨κ, tendsto_atTop.mpr fun N ↦ ?_⟩
    filter_upwards [hS_mem N] with i hiN
    by_contra! hlt
    exact Nat.find_spec (hex i) (hS_anti hlt.le hiN)
  · rintro ⟨κ, hκ⟩
    refine Ultrafilter.isCountablyIncomplete_iff_exists_antitone_seq.mpr
      ⟨fun n ↦ {i | n ≤ κ i}, fun _ _ hmn _ hi ↦ hmn.trans hi,
        fun n ↦ tendsto_atTop.mp hκ n, ?_⟩
    ext i
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hi
    exact Nat.not_succ_le_self (κ i) (hi (κ i + 1))

theorem isCountablyIncomplete_directedUltrafilter (α : Type v) [Infinite α] :
    (Ultrafilter.directedUltrafilter α).toFilter.IsCountablyIncomplete := by
  rw [isCountablyIncomplete_iff_exists_tendsto_atTop]
  refine ⟨fun F : Finset α ↦ F.card, ?_⟩
  rw [tendsto_atTop]
  intro n
  obtain ⟨S, hScard⟩ := Infinite.exists_subset_card_eq α n
  have hev : ∀ᶠ F : Finset α in (Ultrafilter.directedUltrafilter α).toFilter, S ⊆ F := by
    have hmem : ∀ s ∈ S, ∀ᶠ F : Finset α in (Ultrafilter.directedUltrafilter α).toFilter, s ∈ F :=
      fun s _ ↦ Ultrafilter.eventually_mem_directedUltrafilter s
    have hall := (Filter.eventually_all_finset S).mpr hmem
    exact hall.mono fun F hF s hs ↦ hF s hs
  exact hev.mono fun F hSF ↦ hScard ▸ Finset.card_le_card hSF

theorem completeSpace_nonstandardHull (hU : U.toFilter.IsCountablyIncomplete)
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (H_hyp : HyperfiniteSubspace U H) :
    CompleteSpace (NonstandardHull H_hyp) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    classical
    obtain ⟨κ, hκ⟩ := (isCountablyIncomplete_iff_exists_tendsto_atTop U).mp hU
    have hex_mod : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, dist (u m) (u n) < (1 / 2 : ℝ) ^ (k + 1) :=
      fun k ↦ Metric.cauchySeq_iff.mp hu ((1 / 2 : ℝ) ^ (k + 1)) (by positivity)
    let N_mod : ℕ → ℕ := fun k ↦ (hex_mod k).choose
    let φ : ℕ → ℕ := Nat.rec (N_mod 0) (fun k prev ↦ max (prev + 1) (N_mod (k + 1)))
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hφ_ge : ∀ k : ℕ, N_mod k ≤ φ k := by
      intro k; cases k with
      | zero => exact le_rfl
      | succ k => exact le_max_right _ _
    have hφ_step : ∀ k : ℕ, ‖u (φ (k + 1)) - u (φ k)‖ < (1 / 2 : ℝ) ^ (k + 1) := by
      intro k
      rw [← dist_eq_norm]
      exact (hex_mod k).choose_spec (φ (k + 1))
        ((hφ_ge k).trans (hφ_mono (Nat.lt_succ_self k)).le) (φ k) (hφ_ge k)
    let x : ℕ → finSubmodule H_hyp := fun k ↦ (toHull_surjective H_hyp (u (φ k))).choose
    have hx_spec : ∀ k : ℕ, toHull H_hyp (x k) = u (φ k) :=
      fun k ↦ (toHull_surjective H_hyp (u (φ k))).choose_spec
    let f : ℕ → I → H := fun k ↦ finRep (x k)
    have hgood_step : ∀ k : ℕ, ∀ᶠ i in U.toFilter,
        f (k + 1) i ∈ H_hyp.stage i ∧ k + 1 ≤ κ i ∧
          ‖f (k + 1) i - f k i‖ < (1 / 2 : ℝ) ^ (k + 1) := by
      intro k
      have hlim := tendsto_norm_toHull (x (k + 1) - x k)
      have hnorm_lt : ‖toHull H_hyp (x (k + 1) - x k)‖ < (1 / 2 : ℝ) ^ (k + 1) := by
        rw [(toHull H_hyp).map_sub, hx_spec (k + 1), hx_spec k]; exact hφ_step k
      have hev_norm : ∀ᶠ i in U.toFilter, ‖finRep (x (k + 1) - x k) i‖ < (1 / 2 : ℝ) ^ (k + 1) :=
        hlim.eventually (gt_mem_nhds hnorm_lt)
      have hsub_rep : ∀ᶠ i in U.toFilter, finRep (x (k + 1) - x k) i = f (k + 1) i - f k i := by
        refine Germ.coe_eq.mp ?_
        rw [finRep_coe (x (k + 1) - x k)]
        change (x (k + 1)).1 - (x k).1 = ((fun i ↦ f (k + 1) i - f k i) : Germ U.toFilter H)
        rw [← finRep_coe (x (k + 1)), ← finRep_coe (x k)]
        rfl
      filter_upwards [finRep_mem (x (k + 1)), tendsto_atTop.mp hκ (k + 1), hev_norm, hsub_rep] with
        i hmem hκi hni hsub
      refine ⟨hmem, hκi, ?_⟩
      rwa [← hsub]
    have hgood0 : ∀ᶠ i in U.toFilter, f 0 i ∈ H_hyp.stage i ∧ 0 ≤ κ i :=
      (finRep_mem (x 0)).mono fun _ hmem ↦ ⟨hmem, Nat.zero_le _⟩
    let A : ℕ → Set I := Nat.rec {i | f 0 i ∈ H_hyp.stage i ∧ 0 ≤ κ i}
      (fun k prev ↦ prev ∩ {i | f (k + 1) i ∈ H_hyp.stage i ∧ k + 1 ≤ κ i ∧
        ‖f (k + 1) i - f k i‖ < (1 / 2 : ℝ) ^ (k + 1)})
    have hA_mem : ∀ k : ℕ, A k ∈ U.toFilter := by
      intro k; induction k with
      | zero => exact hgood0
      | succ k ih => exact Filter.inter_mem ih (hgood_step k)
    have hA_anti : Antitone A := antitone_nat_of_succ_le fun _ ↦ Set.inter_subset_left
    let S : I → Finset ℕ := fun i ↦
      @Finset.filter ℕ (fun k ↦ i ∈ A k) (Classical.decPred _) (Finset.range (κ i + 1))
    let N_idx : I → ℕ := fun i ↦ if h : (S i).Nonempty then (S i).max' h else 0
    let g : I → H := fun i ↦ @ite _ (i ∈ A 0) (Classical.propDecidable _) (f (N_idx i) i) 0
    have hN_mem : ∀ i ∈ A 0, N_idx i ∈ S i := by
      intro i hi0
      have h0S : 0 ∈ S i := by
        simp only [S, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.zero_lt_succ _, hi0⟩
      have hne : (S i).Nonempty := ⟨0, h0S⟩
      simp only [N_idx, dite_eq_left_of_eq_true (eq_true hne)]
      exact Finset.max'_mem (S i) hne
    have hg_stage : ∀ᶠ i in U.toFilter, g i ∈ H_hyp.stage i := by
      filter_upwards [hA_mem 0] with i hi0
      have hiN : i ∈ A (N_idx i) :=
        (@Finset.mem_filter ℕ (fun k ↦ i ∈ A k) (Classical.decPred _) _ _ |>.mp (hN_mem i hi0)).2
      have hstage : f (N_idx i) i ∈ H_hyp.stage i := by
        cases hN : N_idx i with
        | zero => rw [hN] at hiN; exact hiN.1
        | succ k => rw [hN] at hiN; exact hiN.2.1
      simpa [g, hi0] using hstage
    have hdiff_add : ∀ (m d : ℕ) (i : I), i ∈ A (m + d) →
        ‖f (m + d) i - f m i‖ ≤ 2 * (1 / 2 : ℝ) ^ m := by
      intro m d i hid
      induction d generalizing m with
      | zero => simp
      | succ d ih =>
        have hm1 : i ∈ A (m + 1) :=
          hA_anti (Nat.add_le_add_left (by omega : 1 ≤ d + 1) m) hid
        have hstep : ‖f (m + 1) i - f m i‖ ≤ (1 / 2 : ℝ) ^ (m + 1) := hm1.2.2.2.le
        have htail : ‖f ((m + 1) + d) i - f (m + 1) i‖ ≤ 2 * (1 / 2 : ℝ) ^ (m + 1) :=
          ih (m + 1) (by rwa [add_right_comm])
        calc ‖f (m + (d + 1)) i - f m i‖
            = ‖(f ((m + 1) + d) i - f (m + 1) i) + (f (m + 1) i - f m i)‖ := by
                congr 1; rw [add_right_comm]; abel
          _ ≤ ‖f ((m + 1) + d) i - f (m + 1) i‖ + ‖f (m + 1) i - f m i‖ := norm_add_le _ _
          _ ≤ 2 * (1 / 2 : ℝ) ^ (m + 1) + (1 / 2 : ℝ) ^ (m + 1) := add_le_add htail hstep
          _ ≤ 2 * (1 / 2 : ℝ) ^ m := by
                have hpow : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by ring
                linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]
    have hg_close : ∀ (m : ℕ) (i : I), i ∈ A m → ‖g i - f m i‖ ≤ 2 * (1 / 2 : ℝ) ^ m := by
      intro m i him
      have hi0 : i ∈ A 0 := hA_anti (Nat.zero_le m) him
      have hκm : m ≤ κ i := by
        cases m with
        | zero => exact Nat.zero_le _
        | succ k => exact him.2.2.1
      have hmS : m ∈ S i := by
        simp only [S, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le hκm, him⟩
      have hmN : m ≤ N_idx i := by
        have hne : (S i).Nonempty := ⟨m, hmS⟩
        simp only [N_idx, dite_eq_left_of_eq_true (eq_true hne)]
        exact Finset.le_max' (S i) m hmS
      have hiN : i ∈ A (N_idx i) :=
        (@Finset.mem_filter ℕ (fun k ↦ i ∈ A k) (Classical.decPred _) _ _ |>.mp (hN_mem i hi0)).2
      have hrew : N_idx i = m + (N_idx i - m) := (Nat.add_sub_of_le hmN).symm
      have hiN' : i ∈ A (m + (N_idx i - m)) := hrew ▸ hiN
      simp only [g, hi0, ↓reduceIte]
      rw [hrew]
      exact hdiff_add m (N_idx i - m) i hiN'
    have hg_fin : IsFiniteNorm U (g : Germ U.toFilter H) := by
      obtain ⟨M0, hM0⟩ := finRep_fin (x 0)
      refine ⟨M0 + 2, ?_⟩
      filter_upwards [hA_mem 0, hM0] with i hi0 h0
      have h1 : ‖g i - f 0 i‖ ≤ 2 := by simpa using hg_close 0 i hi0
      calc ‖g i‖ = ‖(g i - f 0 i) + f 0 i‖ := by rw [sub_add_cancel]
        _ ≤ ‖g i - f 0 i‖ + ‖f 0 i‖ := norm_add_le _ _
        _ ≤ 2 + M0 := add_le_add h1 h0
        _ = M0 + 2 := add_comm _ _
    let gx : finSubmodule H_hyp := ⟨(g : Germ U.toFilter H), hg_stage, hg_fin⟩
    refine ⟨toHull H_hyp gx, tendsto_nhds_of_cauchySeq_of_subseq hu hφ_mono.tendsto_atTop ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ :=
      exists_pow_lt_of_lt_one (by positivity : 0 < ε / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨M, fun m hm ↦ ?_⟩
    dsimp only [Function.comp_apply]
    rw [dist_eq_norm, ← hx_spec m, ← (toHull H_hyp).map_sub]
    have hle_m : ‖toHull H_hyp (x m - gx)‖ ≤ 2 * (1 / 2 : ℝ) ^ m := by
      refine norm_toHull_le_of_eventually_le (x m - gx) ?_
      have hsub_gx : ∀ᶠ i in U.toFilter, finRep (x m - gx) i = f m i - g i := by
        refine Germ.coe_eq.mp ?_
        rw [finRep_coe (x m - gx)]
        change (x m).1 - (g : Germ U.toFilter H) =
          ((fun i ↦ f m i - g i) : Germ U.toFilter H)
        rw [← finRep_coe (x m)]
        rfl
      filter_upwards [hA_mem m, hsub_gx] with i him hsub
      rw [hsub, norm_sub_rev]
      exact hg_close m i him
    have hpow_le : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ M :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    linarith

end Completeness

/-! ### Isometric embedding `H →ₗᵢ[ℂ] NonstandardHull H_hyp` and nearstandardness -/

section Embedding

variable {I : Type u} {U : Ultrafilter I}
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Finite-norm representative `E_{H_hyp} φ ∈ fin(H_hyp)` of a standard vector `φ : H`. -/
noncomputable def projFin (H_hyp : HyperfiniteSubspace U H) (φ : H) : finSubmodule H_hyp where
  val := H_hyp.proj (φ : Germ U.toFilter H)
  property := by
    refine ⟨?_, ⟨‖φ‖, ?_⟩⟩
    · filter_upwards [H_hyp.eventually_finiteDimensional] with i hfd
      have : FiniteDimensional ℂ (H_hyp.stage i) := hfd
      rw [stageProj_of_finiteDimensional hfd]
      exact (H_hyp.stage i).orthogonalProjectionOnto φ |>.2
    · filter_upwards [H_hyp.eventually_finiteDimensional] with i hfd
      have : FiniteDimensional ℂ (H_hyp.stage i) := hfd
      rw [stageProj_of_finiteDimensional hfd]
      exact (H_hyp.stage i).norm_orthogonalProjectionOnto_apply_le φ

/-- Canonical linear isometry `H →ₗᵢ[ℂ] NonstandardHull H_hyp` (`main.tex:408`) when `H_hyp` is
adapted to a dense subspace `M ≤ H`. -/
noncomputable def hullEmbed (H_hyp : HyperfiniteSubspace U H) {M : Submodule ℂ H}
    (hM_dense : Dense (M : Set H)) (hadapt : H_hyp.IsAdaptedTo M) :
    H →ₗᵢ[ℂ] NonstandardHull H_hyp where
  toFun φ := toHull H_hyp (projFin H_hyp φ)
  map_add' φ ψ := by
    rw [← (toHull H_hyp).map_add]
    congr 1
    apply Subtype.ext
    refine Germ.coe_eq.mpr (Eventually.of_forall fun i ↦ ?_)
    change stageProj (H_hyp.stage i) (φ + ψ) =
      stageProj (H_hyp.stage i) φ + stageProj (H_hyp.stage i) ψ
    exact map_add _ φ ψ
  map_smul' c φ := by
    rw [RingHom.id_apply, ← (toHull H_hyp).map_smul]
    congr 1
    apply Subtype.ext
    refine Germ.coe_eq.mpr (Eventually.of_forall fun i ↦ ?_)
    change stageProj (H_hyp.stage i) (c • φ) = c • stageProj (H_hyp.stage i) φ
    exact map_smul _ c φ
  norm_map' φ := by
    have hclose := H_hyp.proj_infinitesimallyClose hM_dense hadapt φ
    rw [Ultrafilter.infinitesimallyClose_iff] at hclose
    obtain ⟨ψ, h1, h2⟩ := hclose
    have hψ : ψ = φ := U.eq_of_mem_monadSet h2 (U.const_mem_monadSet φ)
    rw [hψ] at h1
    change H_hyp.proj ((fun _ : I ↦ φ) : Germ U.toFilter H) ∈ U.monadSet φ at h1
    rw [HyperfiniteSubspace.proj_coe H_hyp (fun _ ↦ φ),
      U.coe_mem_monadSet_iff_tendsto_nhds, tendsto_iff_norm_sub_tendsto_zero] at h1
    have hrep_proj : ∀ᶠ i in U.toFilter,
        finRep (projFin H_hyp φ) i = stageProj (H_hyp.stage i) φ :=
      Germ.coe_eq.mp (finRep_coe (projFin H_hyp φ))
    have htend : Tendsto (fun i ↦ ‖finRep (projFin H_hyp φ) i - φ‖) U.toFilter (𝓝 0) :=
      h1.congr' (hrep_proj.mono fun i hi ↦ by rw [← hi])
    have hnorm_tend : Tendsto (fun i ↦ ‖finRep (projFin H_hyp φ) i‖) U.toFilter (𝓝 ‖φ‖) := by
      have h0 : Tendsto (fun i ↦ ‖finRep (projFin H_hyp φ) i‖ - ‖φ‖) U.toFilter (𝓝 0) :=
        squeeze_zero_norm (fun i ↦ by
          rw [Real.norm_eq_abs]; exact abs_norm_sub_norm_le _ _) htend
      simpa using h0.add (tendsto_const_nhds (x := ‖φ‖))
    exact tendsto_nhds_unique (tendsto_norm_toHull (projFin H_hyp φ)) hnorm_tend

@[simp] theorem hullEmbed_apply (H_hyp : HyperfiniteSubspace U H) {M : Submodule ℂ H}
    (hM_dense : Dense (M : Set H)) (hadapt : H_hyp.IsAdaptedTo M) (φ : H) :
    hullEmbed H_hyp hM_dense hadapt φ = toHull H_hyp (projFin H_hyp φ) :=
  rfl

/-- Nearstandardness of an internal vector `x ∈ᵢ H_hyp` (`main.tex:388`): there exists a
standard `φ : H` such that `x ≈ φ`. -/
def IsNearstandard (H_hyp : HyperfiniteSubspace U H) (x : Germ U.toFilter H) : Prop :=
  H_hyp.InternalMem x ∧ ∃ φ : H, U.InfinitesimallyClose x (φ : Germ U.toFilter H)

/-- Standard part `st(x) : H` of a nearstandard element `x` (`main.tex:388`), defined via
`Ultrafilter.st`. -/
noncomputable def stdPart (H_hyp : HyperfiniteSubspace U H) {x : Germ U.toFilter H}
    (_hx : IsNearstandard H_hyp x) : H :=
  U.st x

theorem stdPart_eq_st (H_hyp : HyperfiniteSubspace U H) {x : Germ U.toFilter H}
    (hx : IsNearstandard H_hyp x) :
    stdPart H_hyp hx = U.st x :=
  rfl

theorem stdPart_infinitesimallyClose {H_hyp : HyperfiniteSubspace U H} {x : Germ U.toFilter H}
    (hx : IsNearstandard H_hyp x) :
    U.InfinitesimallyClose x ((stdPart H_hyp hx : H) : Germ U.toFilter H) :=
  U.infinitesimallyClose_const_iff_mem_monadSet.mpr <| U.st_mem_monadSet <|
    U.mem_nearstandard_iff.mpr
      ⟨hx.2.choose, U.infinitesimallyClose_const_iff_mem_monadSet.mp hx.2.choose_spec⟩

theorem IsNearstandard.isFiniteNorm {H_hyp : HyperfiniteSubspace U H} {x : Germ U.toFilter H}
    (hx : IsNearstandard H_hyp x) : IsFiniteNorm U x := by
  obtain ⟨_, φ, hclose⟩ := hx
  rw [Ultrafilter.infinitesimallyClose_iff] at hclose
  obtain ⟨ψ, h1, h2⟩ := hclose
  have hψ : ψ = φ := U.eq_of_mem_monadSet h2 (U.const_mem_monadSet φ)
  subst φ
  revert h1
  refine Germ.inductionOn x fun f h1 ↦ ?_
  rw [U.coe_mem_monadSet_iff_tendsto_nhds, tendsto_iff_norm_sub_tendsto_zero,
    Metric.tendsto_nhds] at h1
  rw [isFiniteNorm_coe]
  refine ⟨‖ψ‖ + 1, ?_⟩
  filter_upwards [h1 1 zero_lt_one] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hi
  calc ‖f i‖ = ‖(f i - ψ) + ψ‖ := by rw [sub_add_cancel]
    _ ≤ ‖f i - ψ‖ + ‖ψ‖ := norm_add_le _ _
    _ ≤ 1 + ‖ψ‖ := by linarith
    _ = ‖ψ‖ + 1 := add_comm _ _

theorem toHull_nearstandard_eq_hullEmbed {H_hyp : HyperfiniteSubspace U H}
    {M : Submodule ℂ H} (hM_dense : Dense (M : Set H)) (hadapt : H_hyp.IsAdaptedTo M)
    {x : Germ U.toFilter H} (hx : IsNearstandard H_hyp x) :
    toHull H_hyp ⟨x, hx.1, hx.isFiniteNorm⟩ =
      hullEmbed H_hyp hM_dense hadapt (stdPart H_hyp hx) := by
  rw [← sub_eq_zero, hullEmbed_apply, ← (toHull H_hyp).map_sub, toHull_eq_zero_iff]
  let φ := stdPart H_hyp hx
  rw [show stdPart H_hyp hx = φ from rfl]
  have h1 := stdPart_infinitesimallyClose hx
  have h2 := H_hyp.proj_infinitesimallyClose hM_dense hadapt φ
  rw [Ultrafilter.infinitesimallyClose_iff] at h1 h2
  obtain ⟨ψ₁, hm₁, hm₁'⟩ := h1
  obtain ⟨ψ₂, hm₂, hm₂'⟩ := h2
  have hψ₁ : ψ₁ = φ := U.eq_of_mem_monadSet hm₁' (U.const_mem_monadSet _)
  have hψ₂ : ψ₂ = φ := U.eq_of_mem_monadSet hm₂' (U.const_mem_monadSet _)
  rw [hψ₁] at hm₁
  rw [hψ₂] at hm₂
  let f : I → H := Quot.out x
  have hf : (f : Germ U.toFilter H) = x := Quot.out_eq x
  rw [← hf] at hm₁
  rw [U.coe_mem_monadSet_iff_tendsto_nhds, tendsto_iff_norm_sub_tendsto_zero] at hm₁
  change H_hyp.proj ((fun _ : I ↦ φ) : Germ U.toFilter H) ∈ U.monadSet φ at hm₂
  rw [HyperfiniteSubspace.proj_coe H_hyp (fun _ ↦ φ),
    U.coe_mem_monadSet_iff_tendsto_nhds, tendsto_iff_norm_sub_tendsto_zero] at hm₂
  change IsInfinitesimalNorm U (x - (projFin H_hyp φ).1)
  rw [← hf]
  dsimp only [projFin]
  change IsInfinitesimalNorm U
    ((f : Germ U.toFilter H) - H_hyp.proj ((fun _ : I ↦ φ) : Germ U.toFilter H))
  rw [HyperfiniteSubspace.proj_coe, ← Germ.coe_sub, isInfinitesimalNorm_coe]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) (by simpa using hm₁.add hm₂)
  calc ‖f i - stageProj (H_hyp.stage i) φ‖
      = ‖(f i - φ) + (φ - stageProj (H_hyp.stage i) φ)‖ := by congr 1; abel
    _ ≤ ‖f i - φ‖ + ‖φ - stageProj (H_hyp.stage i) φ‖ := norm_add_le _ _
    _ = ‖f i - φ‖ + ‖stageProj (H_hyp.stage i) φ - φ‖ := by rw [norm_sub_rev φ]

end Embedding

/-! ### Nonstandard hull of internally self-adjoint operators and Raab's theorem -/

section HullOperator

variable {I : Type u} {U : Ultrafilter I}
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- An internally self-adjoint operator on `H_hyp`, represented by a family of linear
endomorphisms `op i : H_hyp.stage i →ₗ[ℂ] H_hyp.stage i` that are symmetric `U`-almost
everywhere. -/
structure InternalSelfAdjointOp (H_hyp : HyperfiniteSubspace U H) where
  /-- Stagewise endomorphism on `H_hyp.stage i`. -/
  op : ∀ i : I, H_hyp.stage i →ₗ[ℂ] H_hyp.stage i
  /-- Almost everywhere along `U`, `op i` is symmetric. -/
  eventually_isSymmetric : ∀ᶠ i in U.toFilter, (op i).IsSymmetric

/-- Natural extension `A_{H_hyp}` packaged as an `InternalSelfAdjointOp H_hyp` when `A` is
symmetric on `M ≤ A.domain` and `H_hyp` is adapted to `M`. -/
noncomputable def HyperfiniteSubspace.naturalExtensionOp (H_hyp : HyperfiniteSubspace U H)
    {M : Submodule ℂ H} (hadapt : H_hyp.IsAdaptedTo M)
    {A : H →ₗ.[ℂ] H} (hsym : A.IsFormalAdjoint A) (hAM : M ≤ A.domain) :
    InternalSelfAdjointOp H_hyp where
  op := H_hyp.naturalExtension A
  eventually_isSymmetric := H_hyp.naturalExtension_isSymmetric hadapt hsym hAM

@[simp] theorem HyperfiniteSubspace.naturalExtensionOp_op (H_hyp : HyperfiniteSubspace U H)
    {M : Submodule ℂ H} (hadapt : H_hyp.IsAdaptedTo M)
    {A : H →ₗ.[ℂ] H} (hsym : A.IsFormalAdjoint A) (hAM : M ≤ A.domain) :
    (H_hyp.naturalExtensionOp hadapt hsym hAM).op = H_hyp.naturalExtension A :=
  rfl

/-- Stagewise resolvent `(T - (-i) • id)⁻¹` on a finite-dimensional inner product space `V`
for a symmetric endomorphism `T : V →ₗ[ℂ] V`. -/
noncomputable def stageResolventNegI {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (T : V →ₗ[ℂ] V) : V →ₗ[ℂ] V := by
  classical
  exact if h : FiniteDimensional ℂ V ∧ T.IsSymmetric then
    have : FiniteDimensional ℂ V := h.1
    let n := Module.finrank ℂ V
    let b : OrthonormalBasis (Fin n) ℂ V := h.2.eigenvectorBasis rfl
    let ev : Fin n → ℝ := h.2.eigenvalues rfl
    { toFun := fun v ↦ ∑ k : Fin n, ((-Complex.I - (ev k : ℂ))⁻¹ * b.repr v k) • b k
      map_add' := fun u v ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_add, PiLp.add_apply, mul_add, add_smul]
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, PiLp.smul_apply, smul_eq_mul, smul_smul]
        congr 1; ring }
  else 0

theorem stageResolventNegI_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (T : V →ₗ[ℂ] V) :
    stageResolventNegI T =
      by classical exact if h : FiniteDimensional ℂ V ∧ T.IsSymmetric then
        have : FiniteDimensional ℂ V := h.1
        let n := Module.finrank ℂ V
        let b : OrthonormalBasis (Fin n) ℂ V := h.2.eigenvectorBasis rfl
        let ev : Fin n → ℝ := h.2.eigenvalues rfl
        { toFun := fun v ↦ ∑ k : Fin n, ((-Complex.I - (ev k : ℂ))⁻¹ * b.repr v k) • b k
          map_add' := fun u v ↦ by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [map_add, PiLp.add_apply, mul_add, add_smul]
          map_smul' := fun c v ↦ by
            rw [RingHom.id_apply, Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [map_smul, PiLp.smul_apply, smul_eq_mul, smul_smul]
            congr 1; ring }
      else 0 :=
  rfl

private lemma orthonormalBasis_norm_sum_sq {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (b : OrthonormalBasis (Fin n) ℂ V) (c : Fin n → ℂ) :
    ‖∑ k : Fin n, c k • b k‖ ^ 2 = ∑ k : Fin n, ‖c k‖ ^ 2 := by
  have h1 : (b.repr (∑ k : Fin n, c k • b k)).ofLp = c := by
    ext k
    simp only [map_sum, map_smul, b.repr_self]
    simp [Pi.single_apply]
  rw [← b.repr.norm_map, PiLp.norm_sq_eq_of_L2, h1]

private lemma neg_I_sub_ofReal_norm_ge_one (r : ℝ) : 1 ≤ ‖-Complex.I - (r : ℂ)‖ := by
  have hsq : 1 ≤ ‖-Complex.I - (r : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp; nlinarith [sq_nonneg r]
  nlinarith [norm_nonneg (-Complex.I - (r : ℂ))]

private lemma neg_I_sub_ofReal_ne_zero (r : ℝ) : -Complex.I - (r : ℂ) ≠ 0 :=
  norm_ne_zero_iff.mp (by linarith [neg_I_sub_ofReal_norm_ge_one r])

theorem norm_stageResolventNegI_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {T : V →ₗ[ℂ] V} (hfd : FiniteDimensional ℂ V) (hsym : T.IsSymmetric) (v : V) :
    ‖stageResolventNegI T v‖ ≤ ‖v‖ := by
  classical
  have : FiniteDimensional ℂ V := hfd
  rw [stageResolventNegI, dite_eq_left_of_eq_true (eq_true ⟨hfd, hsym⟩)]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  let n := Module.finrank ℂ V
  let b : OrthonormalBasis (Fin n) ℂ V := hsym.eigenvectorBasis rfl
  let ev : Fin n → ℝ := hsym.eigenvalues rfl
  have h1 : ‖∑ k : Fin n, ((-Complex.I - (ev k : ℂ))⁻¹ * b.repr v k) • b k‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [orthonormalBasis_norm_sum_sq]
    have hv : ∑ k : Fin n, ‖b.repr v k‖ ^ 2 = ‖v‖ ^ 2 := by
      have hsum := orthonormalBasis_norm_sum_sq b (fun k ↦ b.repr v k)
      rw [b.sum_repr v] at hsum
      exact hsum.symm
    rw [← hv]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [norm_mul, mul_pow]
    have hinv : ‖(-Complex.I - (ev k : ℂ))⁻¹‖ ^ 2 ≤ 1 := by
      rw [norm_inv]
      have hge := neg_I_sub_ofReal_norm_ge_one (ev k)
      have hle : ‖-Complex.I - (ev k : ℂ)‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
      nlinarith [inv_nonneg.mpr (norm_nonneg (-Complex.I - (ev k : ℂ)))]
    nlinarith [sq_nonneg ‖b.repr v k‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1

theorem stageResolventNegI_apply_sub {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {T : V →ₗ[ℂ] V} (hfd : FiniteDimensional ℂ V) (hsym : T.IsSymmetric) (v : V) :
    stageResolventNegI T ((-Complex.I) • v - T v) = v := by
  classical
  have : FiniteDimensional ℂ V := hfd
  rw [stageResolventNegI, dite_eq_left_of_eq_true (eq_true ⟨hfd, hsym⟩)]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  let n := Module.finrank ℂ V
  let b : OrthonormalBasis (Fin n) ℂ V := hsym.eigenvectorBasis rfl
  let ev : Fin n → ℝ := hsym.eigenvalues rfl
  have hrepr : ∀ k : Fin n, b.repr ((-Complex.I) • v - T v) k =
      (-Complex.I - (ev k : ℂ)) * b.repr v k := by
    intro k
    dsimp only [b, ev]
    rw [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, b.repr_apply_apply, b.repr_apply_apply, ← hsym (b k) v]
    rw [hsym.apply_eigenvectorBasis rfl k, inner_smul_left]
    simp only [RCLike.conj_ofReal, sub_mul]
    rfl
  calc ∑ k : Fin n, ((-Complex.I - (ev k : ℂ))⁻¹ * b.repr ((-Complex.I) • v - T v) k) • b k
      = ∑ k : Fin n, b.repr v k • b k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hrepr k, ← mul_assoc, inv_mul_cancel₀ (neg_I_sub_ofReal_ne_zero (ev k)), one_mul]
    _ = v := b.sum_repr v

/-- Stagewise representative of the internal resolvent `(B - (-i)I)⁻¹`. -/
noncomputable def stageResolventFun {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (x : finSubmodule H_hyp) : I → H := by
  classical
  exact fun i ↦ if h : finRep x i ∈ H_hyp.stage i then
    (stageResolventNegI (B.op i) ⟨finRep x i, h⟩ : H) else 0

theorem stageResolventFun_def {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (x : finSubmodule H_hyp) :
    stageResolventFun B x =
      by classical exact fun i ↦ if h : finRep x i ∈ H_hyp.stage i then
        (stageResolventNegI (B.op i) ⟨finRep x i, h⟩ : H) else 0 :=
  rfl

private lemma stageResolventFun_mem {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (x : finSubmodule H_hyp) :
    ∀ᶠ i in U.toFilter, stageResolventFun B x i ∈ H_hyp.stage i := by
  classical
  filter_upwards [finRep_mem x] with i hxi
  simp only [stageResolventFun, hxi, ↓reduceDIte]
  exact (stageResolventNegI (B.op i) ⟨finRep x i, hxi⟩).2

private lemma stageResolventFun_norm_le {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (x : finSubmodule H_hyp) :
    ∀ᶠ i in U.toFilter, ‖stageResolventFun B x i‖ ≤ ‖finRep x i‖ := by
  classical
  filter_upwards [H_hyp.eventually_finiteDimensional, B.eventually_isSymmetric, finRep_mem x] with
    i hfd hsym hxi
  simp only [stageResolventFun, hxi, ↓reduceDIte]
  exact norm_stageResolventNegI_le hfd hsym ⟨finRep x i, hxi⟩

/-- Action of the internal resolvent `(B - (-i)I)⁻¹` on `finSubmodule H_hyp`. -/
noncomputable def stageResolventFin {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (x : finSubmodule H_hyp) : finSubmodule H_hyp where
  val := (stageResolventFun B x : Germ U.toFilter H)
  property := by
    refine ⟨stageResolventFun_mem B x, ?_⟩
    obtain ⟨Mx, hMx⟩ := finRep_fin x
    refine ⟨max Mx 0, ?_⟩
    filter_upwards [stageResolventFun_norm_le B x, hMx] with i hle hnorm
    exact hle.trans (hnorm.trans (le_max_left Mx 0))

/-- Nonstandard hull of the internal resolvent `(B - (-i)I)⁻¹` as a bounded linear operator
`°H_hyp →L[ℂ] °H_hyp` of norm `≤ 1`. -/
noncomputable def InternalSelfAdjointOp.hullResolventNegI {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) :
    NonstandardHull H_hyp →L[ℂ] NonstandardHull H_hyp :=
  LinearMap.mkContinuous
    { toFun := Quotient.lift (fun x ↦ toHull H_hyp (stageResolventFin B x))
        (fun x y hxy ↦ by
          classical
          change (Submodule.quotientRel (monSubmodule H_hyp)).r x y at hxy
          rw [Submodule.quotientRel_def, monSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
            AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] at hxy
          rw [← sub_eq_zero, ← (toHull H_hyp).map_sub, toHull_eq_zero_iff, monSubmodule,
            Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
          have hxy' : Tendsto (fun i ↦ ‖finRep (x - y) i‖) U.toFilter (𝓝 0) := by
            rwa [← finRep_coe (x - y), isInfinitesimalNorm_coe] at hxy
          have hrep : ∀ᶠ i in U.toFilter,
              finRep (stageResolventFin B x - stageResolventFin B y) i =
                stageResolventFun B (x - y) i := by
            refine Germ.coe_eq.mp ?_
            rw [finRep_coe]
            have hsub_ev : ∀ᶠ i in U.toFilter, finRep (x - y) i = finRep x i - finRep y i := by
              refine Germ.coe_eq.mp ?_
              rw [finRep_coe (x - y)]
              change x.1 - y.1 = ((fun j ↦ finRep x j - finRep y j) : Germ U.toFilter H)
              rw [← finRep_coe x, ← finRep_coe y]
              rfl
            refine Germ.coe_eq.mpr ?_
            filter_upwards [finRep_mem x, finRep_mem y, finRep_mem (x - y),
              hsub_ev] with i hxi hyi hxyi hsubi
            have hres_sub : (stageResolventNegI (B.op i) ⟨finRep x i, hxi⟩ : H) -
                (stageResolventNegI (B.op i) ⟨finRep y i, hyi⟩ : H) =
                (stageResolventNegI (B.op i) ⟨finRep (x - y) i, hxyi⟩ : H) := by
              rw [← Submodule.coe_sub, ← map_sub]
              congr 2
              exact Subtype.ext hsubi.symm
            simp only [stageResolventFun, hxi, hyi, hxyi, ↓reduceDIte, hres_sub]
          rw [← finRep_coe, isInfinitesimalNorm_coe]
          refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hxy'
          filter_upwards [hrep, stageResolventFun_norm_le B (x - y)] with i hi hle
          rw [hi]
          exact hle)
      map_add' := fun u v ↦ by
        classical
        obtain ⟨x, rfl⟩ := toHull_surjective H_hyp u
        obtain ⟨y, rfl⟩ := toHull_surjective H_hyp v
        rw [← (toHull H_hyp).map_add]
        change toHull H_hyp (stageResolventFin B (x + y)) =
          toHull H_hyp (stageResolventFin B x) + toHull H_hyp (stageResolventFin B y)
        rw [← (toHull H_hyp).map_add]
        congr 1
        apply Subtype.ext
        refine Germ.coe_eq.mpr ?_
        filter_upwards [finRep_mem x, finRep_mem y, finRep_mem (x + y),
          finRep_add x y] with i hxi hyi hxyi hadd
        have hres : (stageResolventNegI (B.op i) ⟨finRep (x + y) i, hxyi⟩ : H) =
            (stageResolventNegI (B.op i) ⟨finRep x i, hxi⟩ : H) +
              (stageResolventNegI (B.op i) ⟨finRep y i, hyi⟩ : H) := by
          rw [← Submodule.coe_add, ← map_add]
          congr 2
          exact Subtype.ext hadd
        simp only [stageResolventFun, hxi, hyi, hxyi, ↓reduceDIte, hres]
      map_smul' := fun c u ↦ by
        classical
        obtain ⟨x, rfl⟩ := toHull_surjective H_hyp u
        rw [RingHom.id_apply, ← (toHull H_hyp).map_smul]
        change toHull H_hyp (stageResolventFin B (c • x)) =
          c • toHull H_hyp (stageResolventFin B x)
        rw [← (toHull H_hyp).map_smul]
        congr 1
        apply Subtype.ext
        refine Germ.coe_eq.mpr ?_
        filter_upwards [finRep_mem x, finRep_mem (c • x), finRep_smul c x] with i hxi hcxi hsm
        have hres : (stageResolventNegI (B.op i) ⟨finRep (c • x) i, hcxi⟩ : H) =
            c • (stageResolventNegI (B.op i) ⟨finRep x i, hxi⟩ : H) := by
          rw [← Submodule.coe_smul, ← map_smul]
          congr 2
          exact Subtype.ext hsm
        change stageResolventFun B (c • x) i = c • stageResolventFun B x i
        simp only [stageResolventFun, hcxi, hxi, ↓reduceDIte, hres] }
    1
    (fun u ↦ by
      obtain ⟨x, rfl⟩ := toHull_surjective H_hyp u
      rw [one_mul]
      have hlim := tendsto_norm_toHull x
      have hres_lim := tendsto_norm_toHull (stageResolventFin B x)
      have hrep : ∀ᶠ i in U.toFilter,
          finRep (stageResolventFin B x) i = stageResolventFun B x i :=
        Germ.coe_eq.mp (finRep_coe (stageResolventFin B x))
      refine le_of_tendsto_of_tendsto hres_lim hlim ?_
      filter_upwards [hrep, stageResolventFun_norm_le B x] with i hi hle
      rw [hi]
      exact hle)

/-- Stagewise application of an `InternalSelfAdjointOp` to a vector in `finSubmodule H_hyp`. -/
noncomputable def InternalSelfAdjointOp.applyFun {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (x : finSubmodule H_hyp) : I → H := by
  classical
  exact fun i ↦ if h : finRep x i ∈ H_hyp.stage i then (B.op i ⟨finRep x i, h⟩ : H) else 0

theorem InternalSelfAdjointOp.applyFun_def {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (x : finSubmodule H_hyp) :
    B.applyFun x =
      by classical exact fun i ↦ if h : finRep x i ∈ H_hyp.stage i then
        (B.op i ⟨finRep x i, h⟩ : H) else 0 :=
  rfl

theorem InternalSelfAdjointOp.applyFun_of_mem {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (x : finSubmodule H_hyp) {i : I}
    (hi : finRep x i ∈ H_hyp.stage i) :
    B.applyFun x i = (B.op i ⟨finRep x i, hi⟩ : H) := by
  classical
  exact dite_eq_left_of_eq_true (eq_true hi)

/-- Stagewise application of an `InternalSelfAdjointOp` as a germ in `Germ U.toFilter H`. -/
noncomputable def InternalSelfAdjointOp.applyGerm {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (x : finSubmodule H_hyp) : Germ U.toFilter H :=
  (B.applyFun x : Germ U.toFilter H)

@[simp] theorem InternalSelfAdjointOp.applyGerm_def {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (x : finSubmodule H_hyp) :
    B.applyGerm x = (B.applyFun x : Germ U.toFilter H) :=
  rfl

theorem InternalSelfAdjointOp.applyGerm_internalMem {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (x : finSubmodule H_hyp) :
    H_hyp.InternalMem (B.applyGerm x) := by
  classical
  dsimp only [InternalSelfAdjointOp.applyGerm]
  rw [HyperfiniteSubspace.internalMem_coe]
  filter_upwards [finRep_mem x] with i hxi
  simp only [InternalSelfAdjointOp.applyFun, hxi, ↓reduceDIte]
  exact (B.op i ⟨finRep x i, hxi⟩).2

/-- Pre-closure graph `{(°x, °(Bx)) : x ∈ fin(H_hyp), Bx ∈ fin(H_hyp)}` in
`NonstandardHull H_hyp × NonstandardHull H_hyp`. -/
noncomputable def InternalSelfAdjointOp.hullRawGraph {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) :
    Submodule ℂ (NonstandardHull H_hyp × NonstandardHull H_hyp) :=
  { carrier := {p | ∃ (x : finSubmodule H_hyp) (hBx : IsFiniteNorm U (B.applyGerm x)),
      toHull H_hyp x = p.1 ∧
      toHull H_hyp ⟨B.applyGerm x, B.applyGerm_internalMem x, hBx⟩ = p.2}
    zero_mem' := by
      classical
      have hrep0 : ∀ᶠ i in U.toFilter, finRep (0 : finSubmodule H_hyp) i = 0 :=
        Germ.coe_eq.mp (finRep_coe (0 : finSubmodule H_hyp))
      have h0_eq : ∀ᶠ i in U.toFilter, B.applyFun 0 i = 0 := by
        filter_upwards [hrep0] with i hi
        simp only [InternalSelfAdjointOp.applyFun, hi, zero_mem, ↓reduceDIte]
        exact congrArg Subtype.val (map_zero (B.op i))
      refine ⟨0, ⟨0, h0_eq.mono fun i hi ↦ by simp [hi]⟩, (toHull H_hyp).map_zero, ?_⟩
      change toHull H_hyp _ = 0
      rw [toHull_eq_zero_iff, monSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
      change IsInfinitesimalNorm U (B.applyGerm 0)
      dsimp only [InternalSelfAdjointOp.applyGerm]
      rw [isInfinitesimalNorm_coe]
      exact tendsto_const_nhds.congr' (h0_eq.mono fun i hi ↦ by simp [hi])
    add_mem' := fun {p q} hp hq ↦ by
      classical
      obtain ⟨x, hBx, hx1, hx2⟩ := hp
      obtain ⟨y, hBy, hy1, hy2⟩ := hq
      have hadd_apply : ∀ᶠ i in U.toFilter,
          B.applyFun (x + y) i = B.applyFun x i + B.applyFun y i := by
        filter_upwards [finRep_mem x, finRep_mem y, finRep_mem (x + y),
          finRep_add x y] with i hxi hyi hxyi hadd
        have hB : (B.op i ⟨finRep (x + y) i, hxyi⟩ : H) =
            (B.op i ⟨finRep x i, hxi⟩ : H) + (B.op i ⟨finRep y i, hyi⟩ : H) := by
          rw [← Submodule.coe_add, ← map_add]
          congr 2
          exact Subtype.ext hadd
        simp only [InternalSelfAdjointOp.applyFun, hxi, hyi, hxyi, ↓reduceDIte, hB]
      have hBxy : IsFiniteNorm U (B.applyGerm (x + y)) := by
        obtain ⟨Mx, hMx⟩ := hBx
        obtain ⟨My, hMy⟩ := hBy
        refine ⟨Mx + My, ?_⟩
        filter_upwards [hadd_apply, hMx, hMy] with i hadd hxi_bd hyi_bd
        rw [hadd]
        exact (norm_add_le _ _).trans (add_le_add hxi_bd hyi_bd)
      refine ⟨x + y, hBxy, ((toHull H_hyp).map_add x y).trans (congrArg₂ (· + ·) hx1 hy1), ?_⟩
      have hsub_eq : (⟨B.applyGerm (x + y), B.applyGerm_internalMem (x + y), hBxy⟩ :
          finSubmodule H_hyp) =
          ⟨B.applyGerm x, B.applyGerm_internalMem x, hBx⟩ +
          ⟨B.applyGerm y, B.applyGerm_internalMem y, hBy⟩ :=
        Subtype.ext (Germ.coe_eq.mpr hadd_apply)
      rw [hsub_eq, (toHull H_hyp).map_add, hx2, hy2]
      rfl
    smul_mem' := fun c {p} hp ↦ by
      classical
      obtain ⟨x, hBx, hx1, hx2⟩ := hp
      have hsmul_apply : ∀ᶠ i in U.toFilter,
          B.applyFun (c • x) i = c • B.applyFun x i := by
        filter_upwards [finRep_mem x, finRep_mem (c • x), finRep_smul c x] with i hxi hcxi hsm
        have hB : (B.op i ⟨finRep (c • x) i, hcxi⟩ : H) =
            c • (B.op i ⟨finRep x i, hxi⟩ : H) := by
          rw [← Submodule.coe_smul, ← map_smul]
          congr 2
          exact Subtype.ext hsm
        simp only [InternalSelfAdjointOp.applyFun, hxi, hcxi, ↓reduceDIte, hB]
      have hBcx : IsFiniteNorm U (B.applyGerm (c • x)) := by
        obtain ⟨Mx, hMx⟩ := hBx
        refine ⟨‖c‖ * Mx, ?_⟩
        filter_upwards [hsmul_apply, hMx] with i hsm hxi_bd
        rw [hsm, norm_smul]
        exact mul_le_mul_of_nonneg_left hxi_bd (norm_nonneg c)
      refine ⟨c • x, hBcx, ((toHull H_hyp).map_smul c x).trans (congrArg (c • ·) hx1), ?_⟩
      have hsub_eq : (⟨B.applyGerm (c • x), B.applyGerm_internalMem (c • x), hBcx⟩ :
          finSubmodule H_hyp) =
          c • ⟨B.applyGerm x, B.applyGerm_internalMem x, hBx⟩ :=
        Subtype.ext (Germ.coe_eq.mpr hsmul_apply)
      rw [hsub_eq, (toHull H_hyp).map_smul, hx2]
      rfl }

theorem InternalSelfAdjointOp.mem_hullRawGraph_iff {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (p : NonstandardHull H_hyp × NonstandardHull H_hyp) :
    p ∈ B.hullRawGraph ↔ ∃ (x : finSubmodule H_hyp) (hBx : IsFiniteNorm U (B.applyGerm x)),
      toHull H_hyp x = p.1 ∧
      toHull H_hyp ⟨B.applyGerm x, B.applyGerm_internalMem x, hBx⟩ = p.2 :=
  Iff.rfl

/-- Graph of the nonstandard hull `°B` in `NonstandardHull H_hyp × NonstandardHull H_hyp`,
defined as the topological closure of `B.hullRawGraph`. In general `B.hullOpGraph` decomposes as
`graph(°B) ⊕ ({0} × ker B.hullResolventNegI)` (possibly a multi-valued closed linear relation
when `ker B.hullResolventNegI` is nontrivial), and is single-valued on `hullEmbed H` when `B`
is a hull extension of a self-adjoint operator `A`. -/
noncomputable def InternalSelfAdjointOp.hullOpGraph {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) :
    Submodule ℂ (NonstandardHull H_hyp × NonstandardHull H_hyp) :=
  B.hullRawGraph.topologicalClosure

theorem InternalSelfAdjointOp.hullResolventNegI_toHull {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (x : finSubmodule H_hyp) :
    B.hullResolventNegI (toHull H_hyp x) = toHull H_hyp (stageResolventFin B x) := by
  dsimp only [InternalSelfAdjointOp.hullResolventNegI, LinearMap.mkContinuous_apply]
  rfl

theorem InternalSelfAdjointOp.hullResolventNegI_apply_of_mem_hullOpGraph
    {H_hyp : HyperfiniteSubspace U H} (B : InternalSelfAdjointOp H_hyp)
    {p : NonstandardHull H_hyp × NonstandardHull H_hyp} (hp : p ∈ B.hullOpGraph) :
    B.hullResolventNegI ((-Complex.I) • p.1 - p.2) = p.1 := by
  classical
  let Φ₁ : NonstandardHull H_hyp × NonstandardHull H_hyp → NonstandardHull H_hyp :=
    fun q ↦ B.hullResolventNegI ((-Complex.I) • q.1 - q.2)
  have hΦ₁ : Continuous Φ₁ :=
    B.hullResolventNegI.continuous.comp
      (((continuous_const (y := (-Complex.I : ℂ))).smul continuous_fst).sub continuous_snd)
  have hcl : closure (B.hullRawGraph : Set (NonstandardHull H_hyp × NonstandardHull H_hyp)) ⊆
      {q | Φ₁ q = q.1} := by
    refine closure_minimal ?_ (isClosed_eq hΦ₁ continuous_fst)
    intro q hq
    rw [SetLike.mem_coe, B.mem_hullRawGraph_iff] at hq
    obtain ⟨x, hBx, hx1, hx2⟩ := hq
    change B.hullResolventNegI ((-Complex.I) • q.1 - q.2) = q.1
    rw [← hx1, ← hx2]
    let y : finSubmodule H_hyp := ⟨B.applyGerm x, B.applyGerm_internalMem x, hBx⟩
    change B.hullResolventNegI ((-Complex.I) • toHull H_hyp x - toHull H_hyp y) = toHull H_hyp x
    have hlin : (-Complex.I) • toHull H_hyp x - toHull H_hyp y =
        toHull H_hyp ((-Complex.I) • x - y) :=
      (congrArg (fun z : NonstandardHull H_hyp ↦ z - toHull H_hyp y)
        ((toHull H_hyp).map_smul (-Complex.I) x).symm).trans
        (((toHull H_hyp).map_sub ((-Complex.I) • x) y).symm)
    refine (congrArg B.hullResolventNegI hlin).trans ((B.hullResolventNegI_toHull _).trans ?_)
    rw [← sub_eq_zero, ← (toHull H_hyp).map_sub, toHull_eq_zero_iff, monSubmodule,
      Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    have hrep_diff : ∀ᶠ i in U.toFilter,
        finRep (stageResolventFin B ((-Complex.I) • x - y) - x) i =
          stageResolventFun B ((-Complex.I) • x - y) i - finRep x i := by
      refine Germ.coe_eq.mp ?_
      rw [finRep_coe]
      change (stageResolventFin B ((-Complex.I) • x - y)).1 - x.1 =
        ((fun i ↦ stageResolventFun B ((-Complex.I) • x - y) i - finRep x i) : Germ U.toFilter H)
      rw [← finRep_coe x]
      rfl
    have hrep_arg : ∀ᶠ i in U.toFilter,
        finRep ((-Complex.I) • x - y) i = (-Complex.I) • finRep x i - B.applyFun x i := by
      refine Germ.coe_eq.mp ?_
      rw [finRep_coe]
      change (-Complex.I) • x.1 - (B.applyFun x : Germ U.toFilter H) =
        ((fun i ↦ (-Complex.I) • finRep x i - B.applyFun x i) : Germ U.toFilter H)
      rw [← finRep_coe x]
      rfl
    have hev0 : ∀ᶠ i in U.toFilter,
        ‖finRep (stageResolventFin B ((-Complex.I) • x - y) - x) i‖ = 0 := by
      filter_upwards [H_hyp.eventually_finiteDimensional, B.eventually_isSymmetric,
        finRep_mem x, finRep_mem ((-Complex.I) • x - y), hrep_diff, hrep_arg] with
        i hfd hsym hxi hargi hdiff harg
      rw [hdiff]
      simp only [stageResolventFun, hargi, ↓reduceDIte]
      have hvec : (⟨finRep ((-Complex.I) • x - y) i, hargi⟩ : H_hyp.stage i) =
          (-Complex.I) • ⟨finRep x i, hxi⟩ - B.op i ⟨finRep x i, hxi⟩ := by
        apply Subtype.ext
        change finRep ((-Complex.I) • x - y) i = _
        rw [harg]
        simp only [Submodule.coe_sub, Submodule.coe_smul, InternalSelfAdjointOp.applyFun,
          hxi, ↓reduceDIte]
      rw [hvec, stageResolventNegI_apply_sub hfd hsym ⟨finRep x i, hxi⟩, sub_self, norm_zero]
    rw [← finRep_coe, isInfinitesimalNorm_coe]
    exact tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm)
  exact hcl (by rwa [← Submodule.topologicalClosure_coe])

/-- Definition (`main.tex:412`): an internally self-adjoint operator `B` on `H_hyp` is a
**hull extension** of `A : H →ₗ.[ℂ] H` if `A` is self-adjoint, `D(A) ⊆ D(°B)`, and
`°B ↾ D(A) = A`, i.e., every graph element `(x, A x)` embeds into `B.hullOpGraph`. -/
def InternalSelfAdjointOp.IsHullExtensionOf [CompleteSpace H] {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) {M : Submodule ℂ H}
    (hM_dense : Dense (M : Set H)) (hadapt : H_hyp.IsAdaptedTo M)
    (A : H →ₗ.[ℂ] H) : Prop :=
  IsSelfAdjoint A ∧
    ∀ x : A.domain,
      (hullEmbed H_hyp hM_dense hadapt (x : H), hullEmbed H_hyp hM_dense hadapt (A x)) ∈
        B.hullOpGraph

/-- If `B` is a hull extension of a self-adjoint operator `A`, then `°((B - (-i)I)⁻¹)` agrees
with `(A - (-i)I)⁻¹` on the embedded standard Hilbert space `H`. -/
theorem InternalSelfAdjointOp.hullResolventNegI_hullEmbed_eq [CompleteSpace H]
    {H_hyp : HyperfiniteSubspace U H} {B : InternalSelfAdjointOp H_hyp}
    {M : Submodule ℂ H} {hM_dense : Dense (M : Set H)} {hadapt : H_hyp.IsAdaptedTo M}
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hExt : B.IsHullExtensionOf hM_dense hadapt A) (u : H) :
    B.hullResolventNegI (hullEmbed H_hyp hM_dense hadapt u) =
      hullEmbed H_hyp hM_dense hadapt (A.resolvent (-Complex.I) u) := by
  let x : A.domain :=
    ⟨A.resolvent (-Complex.I) u, LinearPMap.resolvent_mem_domain hA.neg_I_mem_resolventSet u⟩
  have hux : (-Complex.I) • (x : H) - A x = u :=
    LinearPMap.smul_sub_apply_resolvent hA.neg_I_mem_resolventSet u
  have h1 := B.hullResolventNegI_apply_of_mem_hullOpGraph (hExt.2 x)
  rw [← (hullEmbed H_hyp hM_dense hadapt).map_smul,
    ← (hullEmbed H_hyp hM_dense hadapt).map_sub, hux] at h1
  exact h1

/-- Single-valuedness of `B.hullOpGraph` on `hullEmbed H`: if `B` is a hull extension of `A`
and `(hullEmbed x, hullEmbed v) ∈ B.hullOpGraph` for `x ∈ D(A)`, then `v = A x`. -/
theorem InternalSelfAdjointOp.IsHullExtensionOf.hullOpGraph_eq_of_mem_range [CompleteSpace H]
    {H_hyp : HyperfiniteSubspace U H} {B : InternalSelfAdjointOp H_hyp}
    {M : Submodule ℂ H} {hM_dense : Dense (M : Set H)} {hadapt : H_hyp.IsAdaptedTo M}
    {A : H →ₗ.[ℂ] H} (hExt : B.IsHullExtensionOf hM_dense hadapt A)
    {x : A.domain} {v : H}
    (hv : (hullEmbed H_hyp hM_dense hadapt (x : H),
      hullEmbed H_hyp hM_dense hadapt v) ∈ B.hullOpGraph) :
    v = A x := by
  have hsub : ((0 : NonstandardHull H_hyp), hullEmbed H_hyp hM_dense hadapt (A x - v)) ∈
      B.hullOpGraph := by
    have hdiff := B.hullOpGraph.sub_mem (hExt.2 x) hv
    change (hullEmbed H_hyp hM_dense hadapt (x : H) - hullEmbed H_hyp hM_dense hadapt (x : H),
      hullEmbed H_hyp hM_dense hadapt (A x) - hullEmbed H_hyp hM_dense hadapt v) ∈
      B.hullOpGraph at hdiff
    rwa [sub_self, ← (hullEmbed H_hyp hM_dense hadapt).map_sub] at hdiff
  have hres0 := B.hullResolventNegI_apply_of_mem_hullOpGraph hsub
  simp only [smul_zero, zero_sub, map_neg, neg_eq_zero] at hres0
  rw [B.hullResolventNegI_hullEmbed_eq hExt.1 hExt (A x - v)] at hres0
  have hzero : A.resolvent (-Complex.I) (A x - v) = 0 :=
    (hullEmbed H_hyp hM_dense hadapt).injective (hres0.trans (map_zero _).symm)
  have hsmul := LinearPMap.smul_sub_apply_resolvent hExt.1.neg_I_mem_resolventSet (A x - v)
  have hdom0 : (⟨A.resolvent (-Complex.I) (A x - v),
      LinearPMap.resolvent_mem_domain hExt.1.neg_I_mem_resolventSet (A x - v)⟩ : A.domain) = 0 :=
    Subtype.ext hzero
  rw [hdom0, A.map_zero, hzero, smul_zero, sub_zero] at hsmul
  exact (sub_eq_zero.mp hsmul.symm).symm

private lemma naturalExtension_mem_hullRawGraph_of_mem_core [CompleteSpace H]
    {H_hyp : HyperfiniteSubspace U H} {M : Submodule ℂ H}
    (hM_dense : Dense (M : Set H)) (hadapt : H_hyp.IsAdaptedTo M)
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hcore : A.HasCore M)
    (y : H) (hyM : y ∈ M) :
    (hullEmbed H_hyp hM_dense hadapt y,
      hullEmbed H_hyp hM_dense hadapt (A ⟨y, hcore.le_domain hyM⟩)) ∈
      (H_hyp.naturalExtensionOp hadapt hA.isFormalAdjoint hcore.le_domain).hullRawGraph := by
  classical
  rw [InternalSelfAdjointOp.mem_hullRawGraph_iff]
  have hBy_eq :
      (H_hyp.naturalExtensionOp hadapt hA.isFormalAdjoint hcore.le_domain).applyGerm
        (projFin H_hyp y) = (projFin H_hyp (A ⟨y, hcore.le_domain hyM⟩)).1 := by
    dsimp only [InternalSelfAdjointOp.applyGerm, projFin]
    refine Germ.coe_eq.mpr ?_
    have hrep_proj : ∀ᶠ i in U.toFilter,
        finRep (projFin H_hyp y) i = stageProj (H_hyp.stage i) y :=
      Germ.coe_eq.mp (finRep_coe (projFin H_hyp y))
    filter_upwards [H_hyp.eventually_finiteDimensional, hadapt.1 y hyM, hadapt.2,
      hrep_proj] with i hfd hyi hiM hrepi
    have : FiniteDimensional ℂ (H_hyp.stage i) := hfd
    have hproj_y : finRep (projFin H_hyp y) i = y := by
      rw [hrepi, stageProj_of_finiteDimensional hfd]
      exact congrArg Subtype.val
        ((H_hyp.stage i).orthogonalProjectionOnto_mem_subspace_eq_self (⟨y, hyi⟩ : H_hyp.stage i))
    have hmem_stage : finRep (projFin H_hyp y) i ∈ H_hyp.stage i := by
      rw [hproj_y]; exact hyi
    dsimp only [HyperfiniteSubspace.naturalExtensionOp, InternalSelfAdjointOp.applyFun]
    have hmem_stage' :
        finRep ⟨H_hyp.proj (y : Germ U.toFilter H), (projFin H_hyp y).2⟩ i ∈ H_hyp.stage i :=
      hmem_stage
    rw [dite_eq_left_of_eq_true (eq_true hmem_stage')]
    change (stageNaturalExt A (H_hyp.stage i) ⟨finRep (projFin H_hyp y) i, hmem_stage⟩ : H) =
      stageProj (H_hyp.stage i) (A ⟨y, hcore.le_domain hyM⟩)
    rw [coe_stageNaturalExt_apply hfd (hiM.trans hcore.le_domain)]
    congr 2
    exact Subtype.ext hproj_y
  have hBy_fin : IsFiniteNorm U
      ((H_hyp.naturalExtensionOp hadapt hA.isFormalAdjoint hcore.le_domain).applyGerm
        (projFin H_hyp y)) := by
    rw [hBy_eq]
    exact (projFin H_hyp (A ⟨y, hcore.le_domain hyM⟩)).2.2
  refine ⟨projFin H_hyp y, hBy_fin, (hullEmbed_apply _ _ _ _).symm, ?_⟩
  have hsub_eq : (⟨(H_hyp.naturalExtensionOp hadapt hA.isFormalAdjoint hcore.le_domain).applyGerm
        (projFin H_hyp y),
        (H_hyp.naturalExtensionOp hadapt hA.isFormalAdjoint hcore.le_domain).applyGerm_internalMem
          (projFin H_hyp y),
        hBy_fin⟩ : finSubmodule H_hyp) = projFin H_hyp (A ⟨y, hcore.le_domain hyM⟩) :=
    Subtype.ext hBy_eq
  rw [hsub_eq]
  exact (hullEmbed_apply _ _ _ _).symm

/-- Theorem (`main.tex:424-426`, Raab 2004): if `A` is a self-adjoint operator on `H` and `M` is
a core of `A`, then for any hyperfinite-dimensional subspace `H_hyp` adapted to `M`, the natural
extension `A_{H_hyp}` is a hull extension of `A`. -/
theorem HyperfiniteSubspace.naturalExtension_isHullExtensionOf [CompleteSpace H]
    {H_hyp : HyperfiniteSubspace U H} {M : Submodule ℂ H}
    (hM_dense : Dense (M : Set H)) (hadapt : H_hyp.IsAdaptedTo M)
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hcore : A.HasCore M) :
    (H_hyp.naturalExtensionOp hadapt hA.isFormalAdjoint hcore.le_domain).IsHullExtensionOf
      hM_dense hadapt A := by
  refine ⟨hA, fun x ↦ ?_⟩
  dsimp only [InternalSelfAdjointOp.hullOpGraph]
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨y, hyM, hxy, hAxy⟩ :=
    exists_core_graph_approx hA.isClosed hcore x (by positivity : 0 < ε / 2)
  refine ⟨(hullEmbed H_hyp hM_dense hadapt y,
    hullEmbed H_hyp hM_dense hadapt (A ⟨y, hcore.le_domain hyM⟩)),
    naturalExtension_mem_hullRawGraph_of_mem_core hM_dense hadapt hA hcore y hyM, ?_⟩
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm,
    ← (hullEmbed H_hyp hM_dense hadapt).map_sub, (hullEmbed H_hyp hM_dense hadapt).norm_map,
    ← (hullEmbed H_hyp hM_dense hadapt).map_sub, (hullEmbed H_hyp hM_dense hadapt).norm_map]
  exact max_lt (by linarith) (by linarith)

end HullOperator

end Papers.arxiv_2106_04544



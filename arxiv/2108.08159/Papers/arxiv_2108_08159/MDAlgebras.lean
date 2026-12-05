module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hieu Ha Van, Vu Le Anh, and Hoa Duong Quang,
"Classification of a Class of Solvable Real Lie Algebras by using Techniques in Matrix Theory",
arXiv:2108.08159 (staged source HieuVuHoa_Ver10.tex), https://arxiv.org/abs/2108.08159.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Papers.arxiv_2108_08159.CoadjointOrbit

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent

/-!
# MD-Algebras, MD-Groups, Second-Derived-Ideal Commutativity, and Step Solvability

This module formalizes MD-algebras, MD-groups, commutativity of the second derived ideal, and
step solvability for Hieu Ha Van, Vu Le Anh, and Hoa Duong Quang, *Classification of a Class of
Solvable Real Lie Algebras by using Techniques in Matrix Theory* (`arXiv:2108.08159`, staged
source `HieuVuHoa_Ver10.tex`), under standard Lean axioms.

## Main declarations

- **$\mathrm{MD}$-, $\mathrm{MD}_k$-, $\mathrm{MD}_k(n)$-, and $\mathrm{SMD}$-algebras**:
  `Papers.arxiv_2108_08159.IsMDAlgebra`, `Papers.arxiv_2108_08159.IsMDkAlgebra`,
  `Papers.arxiv_2108_08159.IsMDkNAlgebra`, `Papers.arxiv_2108_08159.IsSMDAlgebra`,
  `Papers.arxiv_2108_08159.isMDAlgebra_lieEquiv_iff`,
  `Papers.arxiv_2108_08159.isMDkAlgebra_lieEquiv_iff`,
  `Papers.arxiv_2108_08159.isMDkNAlgebra_lieEquiv_iff`,
  `Papers.arxiv_2108_08159.isSMDAlgebra_lieEquiv_iff`,
  `Papers.arxiv_2108_08159.isMDAlgebra_of_finrank_lt_four`,
  `Papers.arxiv_2108_08159.isMDkNAlgebra_two_three_of_finrank_eq_three`.
- **$\mathrm{MD}$-, $\mathrm{MD}_k$-, and $\mathrm{SMD}$-groups**:
  `Papers.arxiv_2108_08159.IsMDGroup`, `Papers.arxiv_2108_08159.IsMDkGroup`,
  `Papers.arxiv_2108_08159.IsSMDGroup`, `Papers.arxiv_2108_08159.isMDGroup_iff_isMDAlgebra`,
  `Papers.arxiv_2108_08159.isMDkGroup_iff_isMDkAlgebra`,
  `Papers.arxiv_2108_08159.isSMDGroup_iff_isSMDAlgebra`.
- **Commutativity of $L^2$ and helpers**:
  `Papers.arxiv_2108_08159.derivedSeries_succ_lt_of_isSolvable_of_ne_bot`,
  `Papers.arxiv_2108_08159.isLieAbelian_lieIdeal_iff_lie_self_eq_bot`,
  `Papers.arxiv_2108_08159.derivedSeries_one_ne_bot_of_not_isLieAbelian`,
  `Papers.arxiv_2108_08159.lieIdeal_le_lieAnnihilator_of_forall_eq_zero`,
  `Papers.arxiv_2108_08159.IsMDAlgebra.isLieAbelian_derivedSeries_two`,
  `Papers.arxiv_2108_08159.IsMDAlgebra.isLieAbelian_derivedSeries_two_real`,
  `Papers.arxiv_2108_08159.IsMDAlgebra.derivedSeries_three_eq_bot`,
  `Papers.arxiv_2108_08159.IsMDAlgebra.derivedSeries_three_eq_bot_real`.
- **Step solvability and $\mathrm{ad}^1$ commutativity**:
  `Papers.arxiv_2108_08159.IsStepSolvable`,
  `Papers.arxiv_2108_08159.isStepSolvable_iff_derivedSeries_eq_bot`,
  `Papers.arxiv_2108_08159.IsStepSolvable.derivedSeries_succ_eq_bot`,
  `Papers.arxiv_2108_08159.isStepSolvable_lieEquiv_iff`,
  `Papers.arxiv_2108_08159.IsMDAlgebra.isStepSolvable_one_or_two_of_not_isLieAbelian`,
  `Papers.arxiv_2108_08159.commute_adDerivedOne_of_isLieAbelian`,
  `Papers.arxiv_2108_08159.commute_adDerivedOne_of_isStepSolvable_one`.

## Source correspondence

In `HieuVuHoa_Ver10.tex` (`arXiv:2108.08159`):
- Definition 2.4 (`\label{definitionMD}`, lines 204–209) and Remark 3.7(1) (lines 612–613):
  `IsMDAlgebra`, `IsMDkAlgebra`, `IsMDkNAlgebra`, `IsSMDAlgebra`, `IsMDGroup`, `IsMDkGroup`,
  `IsSMDGroup`, `isMDGroup_iff_isMDAlgebra`, `isMDkGroup_iff_isMDkAlgebra`,
  `isSMDGroup_iff_isSMDAlgebra`, `isMDAlgebra_of_finrank_lt_four`,
  `isMDkNAlgebra_two_three_of_finrank_eq_three`.
- Proposition 2.5 (`\label{nescodiMD}`, lines 215–220):
  `IsMDAlgebra.isLieAbelian_derivedSeries_two`, `IsMDAlgebra.isLieAbelian_derivedSeries_two_real`,
  `IsMDAlgebra.derivedSeries_three_eq_bot`, `IsMDAlgebra.derivedSeries_three_eq_bot_real`,
  `IsStepSolvable`, `IsMDAlgebra.isStepSolvable_one_or_two_of_not_isLieAbelian`.
- Proposition 2.6 (`\label{commutative}`, lines 222–228):
  `commute_adDerivedOne_of_isLieAbelian`, `commute_adDerivedOne_of_isStepSolvable_one`.
-/

@[expose] public section

namespace Papers.arxiv_2108_08159

open Polynomial
open scoped Manifold ContDiff
open LieAlgebra Module.Dual TauCeti TauCeti.Lie

/-! ### 1. MD-Algebras, MD_k-Algebras, MD_k(n)-Algebras, and SMD-Algebras -/

section MDDefs
variable (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]

/-- A Lie algebra $L$ over $K$ is an *MD-algebra* if it is finite-dimensional, solvable, and all
nontrivial coadjoint orbits have the same positive dimension. -/
def IsMDAlgebra : Prop :=
  FiniteDimensional K L ∧ LieAlgebra.IsSolvable L ∧
    ∀ F₁ F₂ : Module.Dual K L, coadjointOrbitDim F₁ ≠ 0 → coadjointOrbitDim F₂ ≠ 0 →
      coadjointOrbitDim F₁ = coadjointOrbitDim F₂
theorem isMDAlgebra_def :
    IsMDAlgebra K L =
      (FiniteDimensional K L ∧ LieAlgebra.IsSolvable L ∧
        ∀ F₁ F₂ : Module.Dual K L, coadjointOrbitDim F₁ ≠ 0 → coadjointOrbitDim F₂ ≠ 0 →
          coadjointOrbitDim F₁ = coadjointOrbitDim F₂) := rfl
@[simp, grind =] theorem isMDAlgebra_iff :
    IsMDAlgebra K L ↔
      FiniteDimensional K L ∧ LieAlgebra.IsSolvable L ∧
        ∀ F₁ F₂ : Module.Dual K L, coadjointOrbitDim F₁ ≠ 0 → coadjointOrbitDim F₂ ≠ 0 →
          coadjointOrbitDim F₁ = coadjointOrbitDim F₂ := Iff.rfl

/-- A Lie algebra $L$ over $K$ is an *$\mathrm{MD}_k$-algebra* if it is finite-dimensional,
solvable, admits a coadjoint orbit of dimension $k > 0$, and every coadjoint orbit has dimension
$0$ or $k$. -/
def IsMDkAlgebra (k : ℕ) : Prop :=
  FiniteDimensional K L ∧ LieAlgebra.IsSolvable L ∧ 0 < k ∧
    (∃ F : Module.Dual K L, coadjointOrbitDim F = k) ∧
    ∀ F : Module.Dual K L, coadjointOrbitDim F = 0 ∨ coadjointOrbitDim F = k
theorem isMDkAlgebra_def (k : ℕ) :
    IsMDkAlgebra K L k =
      (FiniteDimensional K L ∧ LieAlgebra.IsSolvable L ∧ 0 < k ∧
        (∃ F : Module.Dual K L, coadjointOrbitDim F = k) ∧
        ∀ F : Module.Dual K L, coadjointOrbitDim F = 0 ∨ coadjointOrbitDim F = k) := rfl
@[simp, grind =] theorem isMDkAlgebra_iff {k : ℕ} :
    IsMDkAlgebra K L k ↔
      FiniteDimensional K L ∧ LieAlgebra.IsSolvable L ∧ 0 < k ∧
        (∃ F : Module.Dual K L, coadjointOrbitDim F = k) ∧
        ∀ F : Module.Dual K L, coadjointOrbitDim F = 0 ∨ coadjointOrbitDim F = k := Iff.rfl

/-- An *$\mathrm{MD}_k(n)$-algebra* is an $\mathrm{MD}_k$-algebra of dimension $\dim_K L = n$. -/
def IsMDkNAlgebra (k n : ℕ) : Prop :=
  IsMDkAlgebra K L k ∧ Module.finrank K L = n
theorem isMDkNAlgebra_def (k n : ℕ) :
    IsMDkNAlgebra K L k n = (IsMDkAlgebra K L k ∧ Module.finrank K L = n) := rfl
@[simp, grind =] theorem isMDkNAlgebra_iff {k n : ℕ} :
    IsMDkNAlgebra K L k n ↔ IsMDkAlgebra K L k ∧ Module.finrank K L = n := Iff.rfl

/-- A Lie algebra $L$ over $K$ is an *SMD-algebra* if it is finite-dimensional, solvable, and every
coadjoint orbit has dimension either $0$ or $\dim_K L$. -/
def IsSMDAlgebra : Prop :=
  FiniteDimensional K L ∧ LieAlgebra.IsSolvable L ∧
    ∀ F : Module.Dual K L, coadjointOrbitDim F = 0 ∨ coadjointOrbitDim F = Module.finrank K L
theorem isSMDAlgebra_def :
    IsSMDAlgebra K L =
      (FiniteDimensional K L ∧ LieAlgebra.IsSolvable L ∧
        ∀ F : Module.Dual K L,
          coadjointOrbitDim F = 0 ∨ coadjointOrbitDim F = Module.finrank K L) := rfl
@[simp, grind =] theorem isSMDAlgebra_iff :
    IsSMDAlgebra K L ↔
      FiniteDimensional K L ∧ LieAlgebra.IsSolvable L ∧
        ∀ F : Module.Dual K L,
          coadjointOrbitDim F = 0 ∨ coadjointOrbitDim F = Module.finrank K L := Iff.rfl

end MDDefs

section MDProperties
variable {K L L' : Type*} [Field K] [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']

/-- Every $\mathrm{MD}_k$-algebra is an MD-algebra. -/
theorem IsMDkAlgebra.isMDAlgebra {k : ℕ} (h : IsMDkAlgebra K L k) : IsMDAlgebra K L :=
  ⟨h.1, h.2.1, fun F₁ F₂ hF₁ hF₂ ↦ by
    rw [(h.2.2.2.2 F₁).resolve_left hF₁, (h.2.2.2.2 F₂).resolve_left hF₂]⟩

/-- Every finite-dimensional abelian Lie algebra is an SMD-algebra. -/
theorem isSMDAlgebra_of_isLieAbelian [FiniteDimensional K L] [IsLieAbelian L] :
    IsSMDAlgebra K L :=
  ⟨inferInstance, inferInstance, fun F ↦
    Or.inl (forall_coadjointOrbitDim_eq_zero_iff_isLieAbelian.mpr inferInstance F)⟩

/-- Every SMD-algebra is an MD-algebra. -/
theorem IsSMDAlgebra.isMDAlgebra (h : IsSMDAlgebra K L) : IsMDAlgebra K L :=
  ⟨h.1, h.2.1, fun F₁ F₂ hF₁ hF₂ ↦ by
    rw [(h.2.2 F₁).resolve_left hF₁, (h.2.2 F₂).resolve_left hF₂]⟩

/-- Every finite-dimensional abelian Lie algebra is an MD-algebra. -/
theorem isMDAlgebra_of_isLieAbelian [FiniteDimensional K L] [IsLieAbelian L] :
    IsMDAlgebra K L :=
  (isSMDAlgebra_of_isLieAbelian (K := K) (L := L)).isMDAlgebra

/-- A finite-dimensional Lie algebra is an MD-algebra iff it is abelian or an
$\mathrm{MD}_k$-algebra for some $k$. -/
theorem isMDAlgebra_iff_isLieAbelian_or_exists_isMDkAlgebra [FiniteDimensional K L] :
    IsMDAlgebra K L ↔ IsLieAbelian L ∨ ∃ k, IsMDkAlgebra K L k := by
  constructor
  · intro h
    by_cases hall : ∀ F : Module.Dual K L, coadjointOrbitDim F = 0
    · exact Or.inl (forall_coadjointOrbitDim_eq_zero_iff_isLieAbelian.mp hall)
    · push Not at hall; obtain ⟨F₀, hF₀⟩ := hall
      refine Or.inr ⟨coadjointOrbitDim F₀, h.1, h.2.1, Nat.pos_of_ne_zero hF₀, ⟨F₀, rfl⟩,
        fun F ↦ if hF : coadjointOrbitDim F = 0 then Or.inl hF else Or.inr (h.2.2 F F₀ hF hF₀)⟩
  · rintro (hab | ⟨k, hk⟩)
    · exact isMDAlgebra_of_isLieAbelian
    · exact hk.isMDAlgebra

/-- A finite-dimensional Lie algebra is an SMD-algebra iff it is abelian or an
$\mathrm{MD}_{\dim_K L}$-algebra. -/
theorem isSMDAlgebra_iff_isLieAbelian_or_isMDkAlgebra_finrank [FiniteDimensional K L] :
    IsSMDAlgebra K L ↔ IsLieAbelian L ∨ IsMDkAlgebra K L (Module.finrank K L) := by
  constructor
  · intro h
    by_cases hall : ∀ F : Module.Dual K L, coadjointOrbitDim F = 0
    · exact Or.inl (forall_coadjointOrbitDim_eq_zero_iff_isLieAbelian.mp hall)
    · push Not at hall; obtain ⟨F₀, hF₀⟩ := hall
      have hF₀eq : coadjointOrbitDim F₀ = Module.finrank K L := (h.2.2 F₀).resolve_left hF₀
      exact Or.inr ⟨h.1, h.2.1, hF₀eq ▸ Nat.pos_of_ne_zero hF₀, ⟨F₀, hF₀eq⟩, h.2.2⟩
  · rintro (hab | hk)
    · exact isSMDAlgebra_of_isLieAbelian
    · exact ⟨hk.1, hk.2.1, hk.2.2.2.2⟩

/-- The maximal coadjoint orbit dimension $k$ of an $\mathrm{MD}_k$-algebra is even. -/
theorem IsMDkAlgebra.even {k : ℕ} (h : IsMDkAlgebra K L k) : Even k := by
  have : FiniteDimensional K L := h.1
  obtain ⟨F, rfl⟩ := h.2.2.2.1; exact even_coadjointOrbitDim F

/-- The maximal coadjoint orbit dimension $k$ of an $\mathrm{MD}_k$-algebra is at most
$\dim_K L$. -/
theorem IsMDkAlgebra.le_finrank {k : ℕ} (h : IsMDkAlgebra K L k) : k ≤ Module.finrank K L := by
  have : FiniteDimensional K L := h.1
  obtain ⟨F, rfl⟩ := h.2.2.2.1; exact coadjointOrbitDim_le_finrank F

/-- No $\mathrm{MD}_k$-algebra is abelian. -/
theorem IsMDkAlgebra.not_isLieAbelian {k : ℕ} (h : IsMDkAlgebra K L k) : ¬ IsLieAbelian L := by
  have : FiniteDimensional K L := h.1
  intro hab; obtain ⟨F, hF⟩ := h.2.2.2.1
  exact h.2.2.1.ne ((forall_coadjointOrbitDim_eq_zero_iff_isLieAbelian.mpr hab F).symm.trans hF)

/-- In an $\mathrm{MD}_k$-algebra, every $F \in L^*$ with $F|_{L^1} \neq 0$ has coadjoint orbit
dimension $k$. -/
theorem IsMDkAlgebra.coadjointOrbitDim_eq_of_restrictDerivedOne_ne_zero {k : ℕ}
    (h : IsMDkAlgebra K L k) {F : Module.Dual K L} (hF : restrictDerivedOne F ≠ 0) :
    coadjointOrbitDim F = k := by
  have : FiniteDimensional K L := h.1
  exact (h.2.2.2.2 F).resolve_left ((coadjointOrbitDim_pos_iff F).mpr hF).ne'

/-- Transporting `IsMDAlgebra` along a Lie algebra isomorphism. -/
theorem IsMDAlgebra.of_lieEquiv (e : L ≃ₗ⁅K⁆ L') (h : IsMDAlgebra K L) : IsMDAlgebra K L' := by
  have : FiniteDimensional K L := h.1
  refine ⟨e.toLinearEquiv.finiteDimensional, (solvable_iff_equiv_solvable e).mp h.2.1,
    fun F₁ F₂ hF₁ hF₂ ↦ ?_⟩
  rw [← coadjointOrbitDim_comp_lieEquiv e F₁] at hF₁ ⊢
  rw [← coadjointOrbitDim_comp_lieEquiv e F₂] at hF₂ ⊢
  exact h.2.2 _ _ hF₁ hF₂

/-- Invariance of `IsMDAlgebra` under Lie algebra isomorphisms. -/
theorem isMDAlgebra_lieEquiv_iff (e : L ≃ₗ⁅K⁆ L') : IsMDAlgebra K L ↔ IsMDAlgebra K L' :=
  ⟨fun h ↦ h.of_lieEquiv e, fun h ↦ h.of_lieEquiv e.symm⟩

/-- Transporting `IsMDkAlgebra` along a Lie algebra isomorphism. -/
theorem IsMDkAlgebra.of_lieEquiv (e : L ≃ₗ⁅K⁆ L') {k : ℕ} (h : IsMDkAlgebra K L k) :
    IsMDkAlgebra K L' k := by
  have : FiniteDimensional K L := h.1; obtain ⟨F₀, hF₀⟩ := h.2.2.2.1
  refine ⟨e.toLinearEquiv.finiteDimensional, (solvable_iff_equiv_solvable e).mp h.2.1,
    h.2.2.1, ⟨F₀.comp (e.symm : L' →ₗ[K] L), ?_⟩, fun F ↦ ?_⟩
  · rw [coadjointOrbitDim_comp_lieEquiv e.symm F₀, hF₀]
  · rw [← coadjointOrbitDim_comp_lieEquiv e F]; exact h.2.2.2.2 _

/-- Invariance of `IsMDkAlgebra` under Lie algebra isomorphisms. -/
theorem isMDkAlgebra_lieEquiv_iff (e : L ≃ₗ⁅K⁆ L') {k : ℕ} :
    IsMDkAlgebra K L k ↔ IsMDkAlgebra K L' k :=
  ⟨fun h ↦ h.of_lieEquiv e, fun h ↦ h.of_lieEquiv e.symm⟩

/-- Invariance of `IsMDkNAlgebra` under Lie algebra isomorphisms. -/
theorem isMDkNAlgebra_lieEquiv_iff (e : L ≃ₗ⁅K⁆ L') {k n : ℕ} :
    IsMDkNAlgebra K L k n ↔ IsMDkNAlgebra K L' k n := by
  rw [isMDkNAlgebra_iff, isMDkNAlgebra_iff, isMDkAlgebra_lieEquiv_iff e,
    e.toLinearEquiv.finrank_eq]

/-- Transporting `IsSMDAlgebra` along a Lie algebra isomorphism. -/
theorem IsSMDAlgebra.of_lieEquiv (e : L ≃ₗ⁅K⁆ L') (h : IsSMDAlgebra K L) : IsSMDAlgebra K L' := by
  have : FiniteDimensional K L := h.1
  refine ⟨e.toLinearEquiv.finiteDimensional, (solvable_iff_equiv_solvable e).mp h.2.1, fun F ↦ ?_⟩
  rw [← coadjointOrbitDim_comp_lieEquiv e F, ← e.toLinearEquiv.finrank_eq]; exact h.2.2 _

/-- Invariance of `IsSMDAlgebra` under Lie algebra isomorphisms. -/
theorem isSMDAlgebra_lieEquiv_iff (e : L ≃ₗ⁅K⁆ L') : IsSMDAlgebra K L ↔ IsSMDAlgebra K L' :=
  ⟨fun h ↦ h.of_lieEquiv e, fun h ↦ h.of_lieEquiv e.symm⟩

/-- Every solvable Lie algebra of dimension strictly less than $4$ is an MD-algebra. -/
theorem isMDAlgebra_of_finrank_lt_four [FiniteDimensional K L] [IsSolvable L]
    (hn : Module.finrank K L < 4) : IsMDAlgebra K L := by
  refine ⟨inferInstance, inferInstance, fun F₁ F₂ hF₁ hF₂ ↦ ?_⟩
  obtain ⟨m₁, hm₁⟩ := even_coadjointOrbitDim F₁; obtain ⟨m₂, hm₂⟩ := even_coadjointOrbitDim F₂
  have hle₁ := coadjointOrbitDim_le_finrank F₁; have hle₂ := coadjointOrbitDim_le_finrank F₂
  omega

/-- Every solvable non-abelian $3$-dimensional Lie algebra is an $\mathrm{MD}_2(3)$-algebra. -/
theorem isMDkNAlgebra_two_three_of_finrank_eq_three [FiniteDimensional K L] [IsSolvable L]
    (hnab : ¬ IsLieAbelian L) (hn : Module.finrank K L = 3) : IsMDkNAlgebra K L 2 3 := by
  have hMD : IsMDAlgebra K L := isMDAlgebra_of_finrank_lt_four (by omega)
  obtain ⟨k, hk⟩ := (isMDAlgebra_iff_isLieAbelian_or_exists_isMDkAlgebra.mp hMD).resolve_left hnab
  obtain ⟨m, rfl⟩ := hk.even
  have hpos : 0 < m + m := hk.2.2.1; have hle : m + m ≤ 3 := hn ▸ hk.le_finrank
  have hm : m + m = 2 := by omega
  exact ⟨hm ▸ hk, hn⟩

end MDProperties

/-! ### 2. MD-Groups, MD_k-Groups, and SMD-Groups -/

section MDGroups
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]

variable (I G) in
/-- A finite-dimensional smooth Hausdorff real Lie group $G$ is an *MD-group* if it is simply
connected, has solvable Lie algebra, and all nontrivial coadjoint orbits share one dimension. -/
def IsMDGroup : Prop :=
  SimplyConnectedSpace G ∧ LieAlgebra.IsSolvable (GroupLieAlgebra I G) ∧
    ∀ F₁ F₂ : Module.Dual ℝ (GroupLieAlgebra I G),
      coadjointOrbitGroupDim I G F₁ ≠ 0 → coadjointOrbitGroupDim I G F₂ ≠ 0 →
        coadjointOrbitGroupDim I G F₁ = coadjointOrbitGroupDim I G F₂
theorem isMDGroup_def :
    IsMDGroup I G =
      (SimplyConnectedSpace G ∧ LieAlgebra.IsSolvable (GroupLieAlgebra I G) ∧
        ∀ F₁ F₂ : Module.Dual ℝ (GroupLieAlgebra I G),
          coadjointOrbitGroupDim I G F₁ ≠ 0 → coadjointOrbitGroupDim I G F₂ ≠ 0 →
            coadjointOrbitGroupDim I G F₁ = coadjointOrbitGroupDim I G F₂) := rfl
@[simp, grind =] theorem isMDGroup_iff :
    IsMDGroup I G ↔
      SimplyConnectedSpace G ∧ LieAlgebra.IsSolvable (GroupLieAlgebra I G) ∧
        ∀ F₁ F₂ : Module.Dual ℝ (GroupLieAlgebra I G),
          coadjointOrbitGroupDim I G F₁ ≠ 0 → coadjointOrbitGroupDim I G F₂ ≠ 0 →
            coadjointOrbitGroupDim I G F₁ = coadjointOrbitGroupDim I G F₂ := Iff.rfl

variable (I G) in
/-- A finite-dimensional smooth Hausdorff real Lie group $G$ is an *$\mathrm{MD}_k$-group* if it is
simply connected, has solvable Lie algebra, and has nontrivial coadjoint orbits of dimension
$k > 0$. -/
def IsMDkGroup (k : ℕ) : Prop :=
  SimplyConnectedSpace G ∧ LieAlgebra.IsSolvable (GroupLieAlgebra I G) ∧ 0 < k ∧
    (∃ F : Module.Dual ℝ (GroupLieAlgebra I G), coadjointOrbitGroupDim I G F = k) ∧
    ∀ F : Module.Dual ℝ (GroupLieAlgebra I G),
      coadjointOrbitGroupDim I G F = 0 ∨ coadjointOrbitGroupDim I G F = k
theorem isMDkGroup_def (k : ℕ) :
    IsMDkGroup I G k =
      (SimplyConnectedSpace G ∧ LieAlgebra.IsSolvable (GroupLieAlgebra I G) ∧ 0 < k ∧
        (∃ F : Module.Dual ℝ (GroupLieAlgebra I G), coadjointOrbitGroupDim I G F = k) ∧
        ∀ F : Module.Dual ℝ (GroupLieAlgebra I G),
          coadjointOrbitGroupDim I G F = 0 ∨ coadjointOrbitGroupDim I G F = k) := rfl
@[simp, grind =] theorem isMDkGroup_iff {k : ℕ} :
    IsMDkGroup I G k ↔
      SimplyConnectedSpace G ∧ LieAlgebra.IsSolvable (GroupLieAlgebra I G) ∧ 0 < k ∧
        (∃ F : Module.Dual ℝ (GroupLieAlgebra I G), coadjointOrbitGroupDim I G F = k) ∧
        ∀ F : Module.Dual ℝ (GroupLieAlgebra I G),
          coadjointOrbitGroupDim I G F = 0 ∨ coadjointOrbitGroupDim I G F = k := Iff.rfl

variable (I G) in
/-- A finite-dimensional smooth Hausdorff real Lie group $G$ is an *SMD-group* if it is simply
connected, has solvable Lie algebra, and every coadjoint orbit has dimension $0$ or $\dim G$. -/
def IsSMDGroup : Prop :=
  SimplyConnectedSpace G ∧ LieAlgebra.IsSolvable (GroupLieAlgebra I G) ∧
    ∀ F : Module.Dual ℝ (GroupLieAlgebra I G),
      coadjointOrbitGroupDim I G F = 0 ∨
        coadjointOrbitGroupDim I G F = Module.finrank ℝ (GroupLieAlgebra I G)
theorem isSMDGroup_def :
    IsSMDGroup I G =
      (SimplyConnectedSpace G ∧ LieAlgebra.IsSolvable (GroupLieAlgebra I G) ∧
        ∀ F : Module.Dual ℝ (GroupLieAlgebra I G),
          coadjointOrbitGroupDim I G F = 0 ∨
            coadjointOrbitGroupDim I G F = Module.finrank ℝ (GroupLieAlgebra I G)) := rfl
@[simp, grind =] theorem isSMDGroup_iff :
    IsSMDGroup I G ↔
      SimplyConnectedSpace G ∧ LieAlgebra.IsSolvable (GroupLieAlgebra I G) ∧
        ∀ F : Module.Dual ℝ (GroupLieAlgebra I G),
          coadjointOrbitGroupDim I G F = 0 ∨
            coadjointOrbitGroupDim I G F = Module.finrank ℝ (GroupLieAlgebra I G) := Iff.rfl

/-- $G$ is an MD-group iff $G$ is simply connected and its Lie algebra is an MD-algebra. -/
theorem isMDGroup_iff_simplyConnectedSpace_and_isMDAlgebra :
    IsMDGroup I G ↔ SimplyConnectedSpace G ∧ IsMDAlgebra ℝ (GroupLieAlgebra I G) := by
  simp only [isMDGroup_iff, isMDAlgebra_iff, coadjointOrbitGroupDim_eq_coadjointOrbitDim]
  exact ⟨fun ⟨hsc, hsolv, horb⟩ ↦ ⟨hsc, inferInstance, hsolv, horb⟩,
    fun ⟨hsc, _, hsolv, horb⟩ ↦ ⟨hsc, hsolv, horb⟩⟩

/-- The Lie algebra of an MD-group is an MD-algebra. -/
theorem IsMDGroup.isMDAlgebra (h : IsMDGroup I G) : IsMDAlgebra ℝ (GroupLieAlgebra I G) :=
  (isMDGroup_iff_simplyConnectedSpace_and_isMDAlgebra.mp h).2

/-- A simply connected Lie group $G$ is an MD-group iff its Lie algebra is an MD-algebra. -/
theorem isMDGroup_iff_isMDAlgebra [SimplyConnectedSpace G] :
    IsMDGroup I G ↔ IsMDAlgebra ℝ (GroupLieAlgebra I G) :=
  isMDGroup_iff_simplyConnectedSpace_and_isMDAlgebra.trans (and_iff_right ‹_›)

/-- $G$ is an $\mathrm{MD}_k$-group iff it is simply connected with $\mathrm{MD}_k$-Lie algebra. -/
theorem isMDkGroup_iff_simplyConnectedSpace_and_isMDkAlgebra {k : ℕ} :
    IsMDkGroup I G k ↔ SimplyConnectedSpace G ∧ IsMDkAlgebra ℝ (GroupLieAlgebra I G) k := by
  simp only [isMDkGroup_iff, isMDkAlgebra_iff, coadjointOrbitGroupDim_eq_coadjointOrbitDim]
  exact ⟨fun ⟨hsc, hsolv, hk, hex, horb⟩ ↦ ⟨hsc, inferInstance, hsolv, hk, hex, horb⟩,
    fun ⟨hsc, _, hsolv, hk, hex, horb⟩ ↦ ⟨hsc, hsolv, hk, hex, horb⟩⟩

/-- The Lie algebra of an $\mathrm{MD}_k$-group is an $\mathrm{MD}_k$-algebra. -/
theorem IsMDkGroup.isMDkAlgebra {k : ℕ} (h : IsMDkGroup I G k) :
    IsMDkAlgebra ℝ (GroupLieAlgebra I G) k :=
  (isMDkGroup_iff_simplyConnectedSpace_and_isMDkAlgebra.mp h).2

/-- A simply connected Lie group $G$ is an $\mathrm{MD}_k$-group iff its Lie algebra is
$\mathrm{MD}_k$. -/
theorem isMDkGroup_iff_isMDkAlgebra [SimplyConnectedSpace G] {k : ℕ} :
    IsMDkGroup I G k ↔ IsMDkAlgebra ℝ (GroupLieAlgebra I G) k :=
  isMDkGroup_iff_simplyConnectedSpace_and_isMDkAlgebra.trans (and_iff_right ‹_›)

/-- $G$ is an SMD-group iff $G$ is simply connected and its Lie algebra is an SMD-algebra. -/
theorem isSMDGroup_iff_simplyConnectedSpace_and_isSMDAlgebra :
    IsSMDGroup I G ↔ SimplyConnectedSpace G ∧ IsSMDAlgebra ℝ (GroupLieAlgebra I G) := by
  simp only [isSMDGroup_iff, isSMDAlgebra_iff, coadjointOrbitGroupDim_eq_coadjointOrbitDim]
  exact ⟨fun ⟨hsc, hsolv, horb⟩ ↦ ⟨hsc, inferInstance, hsolv, horb⟩,
    fun ⟨hsc, _, hsolv, horb⟩ ↦ ⟨hsc, hsolv, horb⟩⟩

/-- The Lie algebra of an SMD-group is an SMD-algebra. -/
theorem IsSMDGroup.isSMDAlgebra (h : IsSMDGroup I G) : IsSMDAlgebra ℝ (GroupLieAlgebra I G) :=
  (isSMDGroup_iff_simplyConnectedSpace_and_isSMDAlgebra.mp h).2

/-- A simply connected Lie group $G$ is an SMD-group iff its Lie algebra is an SMD-algebra. -/
theorem isSMDGroup_iff_isSMDAlgebra [SimplyConnectedSpace G] :
    IsSMDGroup I G ↔ IsSMDAlgebra ℝ (GroupLieAlgebra I G) :=
  isSMDGroup_iff_simplyConnectedSpace_and_isSMDAlgebra.trans (and_iff_right ‹_›)

end MDGroups

/-! ### 3. Commutativity of the Second Derived Ideal and Step-Solvable `ad^1` Commutativity -/

section DerivedSeriesHelpers
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- In a solvable Lie algebra, every nontrivial derived ideal strictly contains the next. -/
theorem derivedSeries_succ_lt_of_isSolvable_of_ne_bot [IsSolvable L] {m : ℕ}
    (hm : derivedSeries R L m ≠ ⊥) : derivedSeries R L (m + 1) < derivedSeries R L m := by
  refine lt_of_le_of_ne (derivedSeriesOfIdeal_succ_le (⊤ : LieIdeal R L) m) fun heq ↦ hm ?_
  have hstab : ∀ d : ℕ, derivedSeries R L (m + d) = derivedSeries R L m := fun d ↦ by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← add_assoc, derivedSeries_def, derivedSeriesOfIdeal_succ, ← derivedSeries_def, ih,
        ← derivedSeriesOfIdeal_succ, ← derivedSeries_def, heq]
  obtain ⟨k, hk⟩ := IsSolvable.solvable (R := R) (L := L)
  have hle := derivedSeriesOfIdeal_antitone (⊤ : LieIdeal R L) (Nat.le_add_left k m)
  rw [← derivedSeries_def, ← derivedSeries_def, hstab k, hk, le_bot_iff] at hle
  exact hle

/-- A Lie ideal $I \le L$ is abelian as a Lie algebra if and only if $[I, I] = \bot$. -/
theorem isLieAbelian_lieIdeal_iff_lie_self_eq_bot (I : LieIdeal R L) :
    IsLieAbelian ↥I ↔ ⁅I, I⁆ = ⊥ := by
  refine ⟨fun _ ↦ ?_, fun hbot ↦ ⟨fun x y ↦ Subtype.ext ((LieSubmodule.mem_bot _).mp
    (hbot ▸ LieSubmodule.lie_mem_lie x.2 y.2))⟩⟩
  rw [eq_bot_iff, LieSubmodule.lie_le_iff]; intro x hx y hy
  rw [LieIdeal.lie_eq_zero_of_mem hx hy]; exact LieSubmodule.zero_mem _

/-- A non-abelian Lie algebra has nontrivial first derived ideal $L^1 \neq \bot$. -/
theorem derivedSeries_one_ne_bot_of_not_isLieAbelian (hnab : ¬ IsLieAbelian L) :
    derivedSeries R L 1 ≠ ⊥ := fun h1 ↦
  hnab ((lie_abelian_iff_equiv_lie_abelian LieIdeal.topEquiv).mp
    ((isLieAbelian_lieIdeal_iff_lie_self_eq_bot (⊤ : LieIdeal R L)).mpr h1))

/-- Any Lie ideal $I \le L$ on which $F \in L^*$ vanishes lies in the coadjoint stabilizer $L_F$. -/
theorem lieIdeal_le_lieAnnihilator_of_forall_eq_zero (I : LieIdeal R L)
    (F : Module.Dual R L) (hF : ∀ z ∈ I, F z = 0) :
    I.toSubmodule ≤ (lieAnnihilator R L F).toSubmodule := by
  intro z hz; rw [LieSubalgebra.mem_toSubmodule, mem_lieAnnihilator]; ext y
  rw [Module.Dual.lie_apply, LinearMap.zero_apply, neg_eq_zero, ← lie_skew z y, map_neg,
    neg_eq_zero]
  exact hF ⁅y, z⁆ (I.lie_mem hz)

end DerivedSeriesHelpers

section SonVietTheorem

private def stdSkewTwo (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun a b ↦ if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0

private theorem det_stdSkewTwo (R : Type*) [CommRing R] : (stdSkewTwo R).det = 1 := by
  rw [Matrix.det_fin_two]; simp [stdSkewTwo]

private theorem exists_scalar_det_deformed_block_ne_zero {K : Type*} [Field K] [Infinite K]
    {k : ℕ} (A₀ A₁ : Matrix (Fin k) (Fin k) K) (C_mat : Matrix (Fin k) (Fin 2) K)
    (D_mat : Matrix (Fin 2) (Fin k) K) (c₀ : K) (hA₀ : A₀.det ≠ 0) :
    ∃ t : K, 1 + t * c₀ ≠ 0 ∧
      (Matrix.fromBlocks (A₀ + t • A₁) (t • C_mat) (t • D_mat) (t • stdSkewTwo K)).det ≠ 0 := by
  let cHom : K →+* K[X] := C
  let N_poly : Matrix (Fin k ⊕ Fin 2) (Fin k ⊕ Fin 2) K[X] :=
    Matrix.fromBlocks (A₀.map cHom + (X : K[X]) • A₁.map cHom) (C_mat.map cHom)
      ((X : K[X]) • D_mat.map cHom) ((stdSkewTwo K).map cHom)
  let S_poly : Matrix (Fin k ⊕ Fin 2) (Fin k ⊕ Fin 2) K[X] :=
    Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) K[X]) (0 : Matrix (Fin k) (Fin 2) K[X])
      (0 : Matrix (Fin 2) (Fin k) K[X]) ((X : K[X]) • (1 : Matrix (Fin 2) (Fin 2) K[X]))
  let M_poly : Matrix (Fin k ⊕ Fin 2) (Fin k ⊕ Fin 2) K[X] := N_poly * S_poly
  have hN_eval :
      N_poly.map (evalRingHom (0 : K)) = Matrix.fromBlocks A₀ C_mat 0 (stdSkewTwo K) := by
    ext (i | a) (j | b) <;> simp [N_poly, cHom, Matrix.fromBlocks]
  have hN_det_ne : N_poly.det ≠ 0 := fun h0 ↦ hA₀ <| by
    have hev : (evalRingHom (0 : K)) N_poly.det = 0 := by rw [h0, map_zero]
    rwa [RingHom.map_det, RingHom.mapMatrix_apply, hN_eval, Matrix.det_fromBlocks_zero₂₁,
      det_stdSkewTwo, mul_one] at hev
  have hS_det : S_poly.det = X ^ 2 := by
    dsimp [S_poly]; rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_smul,
      Fintype.card_fin, Matrix.det_one, mul_one]
  have hM_det_ne : M_poly.det ≠ 0 := by
    rw [Matrix.det_mul, hS_det]; exact mul_ne_zero hN_det_ne (pow_ne_zero 2 X_ne_zero)
  let L_poly : K[X] := 1 + C c₀ * X
  have hL_ne : L_poly ≠ 0 := fun h0 ↦ by
    have hev : Polynomial.eval 0 L_poly = 0 := by rw [h0, eval_zero]
    simp [L_poly] at hev
  have hnot_all_roots : ¬ ∀ t : K, IsRoot (L_poly * M_poly.det) t := fun hall ↦
    mul_ne_zero hL_ne hM_det_ne <| Polynomial.eq_zero_of_infinite_isRoot _ <| by
      rw [show {t : K | IsRoot (L_poly * M_poly.det) t} = Set.univ from Set.eq_univ_of_forall hall]
      exact Set.infinite_univ
  push Not at hnot_all_roots; obtain ⟨t, ht⟩ := hnot_all_roots
  rw [IsRoot.def, eval_mul, mul_eq_zero, not_or] at ht
  have hMt_map : M_poly.map (evalRingHom t) =
      Matrix.fromBlocks (A₀ + t • A₁) (t • C_mat) (t • D_mat) (t • stdSkewTwo K) := by
    have hmul : M_poly = Matrix.fromBlocks (A₀.map cHom + (X : K[X]) • A₁.map cHom)
        ((X : K[X]) • C_mat.map cHom) ((X : K[X]) • D_mat.map cHom)
        ((X : K[X]) • (stdSkewTwo K).map cHom) := by
      simp [M_poly, N_poly, S_poly, Matrix.fromBlocks_multiply, Matrix.mul_smul]
    rw [hmul]; ext (i | a) (j | b) <;> simp [Matrix.fromBlocks, smul_eq_mul, cHom, mul_comm t]
  refine ⟨t, ?_, ?_⟩
  · simp only [L_poly, eval_add, eval_one, eval_mul, eval_C, eval_X] at ht
    rw [mul_comm t c₀]; exact ht.1
  have hdet_eval : (evalRingHom t) M_poly.det ≠ 0 := ht.2
  rwa [RingHom.map_det, RingHom.mapMatrix_apply, hMt_map] at hdet_eval

private theorem det_kirillov_basis_compl_ne_zero {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] (F₀ : Module.Dual K L) {V : Submodule K L}
    (hV : IsCompl (lieAnnihilator K L F₀).toSubmodule V) {k : ℕ}
    (bV : Module.Basis (Fin k) K V) :
    (Matrix.of fun i j : Fin k ↦ F₀ ⁅(bV i : L), (bV j : L)⁆).det ≠ 0 := by
  let eQV : V ≃ₗ[K] L ⧸ (lieAnnihilator K L F₀).toSubmodule :=
    ((lieAnnihilator K L F₀).toSubmodule.quotientEquivOfIsCompl V hV).symm
  have heQV (x : V) : eQV x = Submodule.Quotient.mk (x : L) :=
    DFunLike.congr_fun (Submodule.toLinearMap_symm_quotientEquivOfIsCompl hV) x
  have hnd : (LinearMap.BilinForm.congr eQV.symm F₀.kksForm).Nondegenerate :=
    LinearMap.BilinForm.Nondegenerate.congr eQV.symm F₀.kksForm_nondegenerate
  have hmat : LinearMap.BilinForm.toMatrix bV (LinearMap.BilinForm.congr eQV.symm F₀.kksForm) =
      Matrix.of fun i j : Fin k ↦ F₀ ⁅(bV i : L), (bV j : L)⁆ := by
    ext i j; simp [LinearMap.BilinForm.congr_apply, heQV]
  rw [← hmat]; exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero bV).mp hnd

/-- For any MD-algebra $L$ over an infinite field $K$, its second derived ideal $L^2 = [L^1, L^1]$
is abelian. -/
theorem IsMDAlgebra.isLieAbelian_derivedSeries_two {K L : Type*} [Field K] [Infinite K]
    [LieRing L] [LieAlgebra K L] (hMD : IsMDAlgebra K L) :
    IsLieAbelian (derivedSeries K L 2) := by
  have : FiniteDimensional K L := hMD.1; have : IsSolvable L := hMD.2.1
  by_contra hnotAb
  have hex : ∃ u ∈ derivedSeries K L 2, ∃ v ∈ derivedSeries K L 2, ⁅u, v⁆ ≠ 0 := by
    by_contra! hall; exact hnotAb ⟨fun u v ↦ Subtype.ext (hall u.1 u.2 v.1 v.2)⟩
  obtain ⟨u, hu, v, hv, huv⟩ := hex
  have hd1_ne : derivedSeries K L 1 ≠ ⊥ := fun h1 ↦ huv <| by
    rw [derivedSeries_def] at h1
    have hu0 : u = 0 :=
      (LieSubmodule.mem_bot u).mp (h1 ▸ derivedSeriesOfIdeal_succ_le (⊤ : LieIdeal K L) 1 hu)
    rw [hu0, zero_lie]
  obtain ⟨w₀, hw₀1, hw₀2⟩ :=
    IsConcreteLE.exists_of_lt (derivedSeries_succ_lt_of_isSolvable_of_ne_bot hd1_ne)
  obtain ⟨F₀', hF₀'w₀, hF₀'map⟩ :=
    (derivedSeries K L 2).toSubmodule.exists_dual_map_eq_bot_of_notMem hw₀2 inferInstance
  let F₀ : Module.Dual K L := (F₀' w₀)⁻¹ • F₀'
  have hF₀w₀ : F₀ w₀ = 1 := by simp [F₀, inv_mul_cancel₀ hF₀'w₀]
  have hF₀_zero : ∀ z ∈ derivedSeries K L 2, F₀ z = 0 := fun z hz ↦ by
    have hz' : F₀' z = 0 := (Submodule.mem_bot K).mp (hF₀'map ▸ Submodule.mem_map_of_mem hz)
    simp [F₀, hz']
  have hF₀_res : restrictDerivedOne F₀ ≠ 0 := fun h0 ↦ by
    simpa [hF₀w₀] using LinearMap.congr_fun h0 ⟨w₀, hw₀1⟩
  let k := coadjointOrbitDim F₀
  have hk_pos : 0 < k := (coadjointOrbitDim_pos_iff F₀).mpr hF₀_res
  obtain ⟨V, hV⟩ := Submodule.exists_isCompl (lieAnnihilator K L F₀).toSubmodule
  have hdimV : Module.finrank K V = k :=
    ((lieAnnihilator K L F₀).toSubmodule.quotientEquivOfIsCompl V hV).finrank_eq.symm
  let bV : Module.Basis (Fin k) K V := Module.finBasisOfFinrankEq K V hdimV
  let A₀ : Matrix (Fin k) (Fin k) K := Matrix.of fun i j ↦ F₀ ⁅(bV i : L), (bV j : L)⁆
  obtain ⟨F₁', hF₁'uv, -⟩ :=
    (⊥ : Submodule K L).exists_dual_map_eq_bot_of_notMem (x := ⁅u, v⁆) (by simp [huv]) inferInstance
  let F₁ : Module.Dual K L := (F₁' ⁅u, v⁆)⁻¹ • F₁'
  have hF₁uv : F₁ ⁅u, v⁆ = 1 := by simp [F₁, inv_mul_cancel₀ hF₁'uv]
  let A₁ : Matrix (Fin k) (Fin k) K := Matrix.of fun i j ↦ F₁ ⁅(bV i : L), (bV j : L)⁆
  let C_mat : Matrix (Fin k) (Fin 2) K := Matrix.of fun i b ↦ F₁ ⁅(bV i : L), ![u, v] b⁆
  let D_mat : Matrix (Fin 2) (Fin k) K := Matrix.of fun a j ↦ F₁ ⁅![u, v] a, (bV j : L)⁆
  obtain ⟨t, ht_w₀, ht_det⟩ := exists_scalar_det_deformed_block_ne_zero A₀ A₁ C_mat D_mat (F₁ w₀)
    (det_kirillov_basis_compl_ne_zero F₀ hV bV)
  let F_t : Module.Dual K L := F₀ + t • F₁
  have hFt_res : restrictDerivedOne F_t ≠ 0 := fun h0 ↦ ht_w₀ <| by
    simpa [F_t, hF₀w₀] using LinearMap.congr_fun h0 ⟨w₀, hw₀1⟩
  have hFt_dim : coadjointOrbitDim F_t = k :=
    hMD.2.2 F_t F₀ ((coadjointOrbitDim_pos_iff F_t).mpr hFt_res).ne' hk_pos.ne'
  let w : Fin k ⊕ Fin 2 → L := Sum.elim (fun i ↦ (bV i : L)) ![u, v]
  have hw_inr_mem (a : Fin 2) : ![u, v] a ∈ derivedSeries K L 2 := by fin_cases a <;> assumption
  have huv_mem : ⁅u, v⁆ ∈ derivedSeries K L 2 := (derivedSeries K L 2).lie_mem hv
  have hGram_eq : (Matrix.of fun p q : Fin k ⊕ Fin 2 ↦ F_t ⁅w p, w q⁆) =
      Matrix.fromBlocks (A₀ + t • A₁) (t • C_mat) (t • D_mat) (t • stdSkewTwo K) := by
    ext (i | a) (j | b)
    · simp [w, F_t, A₀, A₁]
    · simp [w, F_t, C_mat, hF₀_zero _ ((derivedSeries K L 2).lie_mem (hw_inr_mem b))]
    · have hmem : ⁅![u, v] a, (bV j : L)⁆ ∈ derivedSeries K L 2 := by
        rw [← lie_skew (![u, v] a) (bV j : L)]
        exact neg_mem ((derivedSeries K L 2).lie_mem (hw_inr_mem a))
      simp [w, F_t, D_mat, hF₀_zero _ hmem]
    · fin_cases a <;> fin_cases b
      · simp [w, stdSkewTwo]
      · simp [w, F_t, stdSkewTwo, hF₀_zero _ huv_mem, hF₁uv]
      · have hvu : F_t ⁅v, u⁆ = -t := by
          rw [← lie_skew v u, map_neg]; simp [F_t, hF₀_zero _ huv_mem, hF₁uv]
        simpa [w, stdSkewTwo] using hvu
      · simp [w, stdSkewTwo]
  let c : Fin k ⊕ Fin 2 → L ⧸ (lieAnnihilator K L F_t).toSubmodule :=
    fun p ↦ Submodule.Quotient.mk (w p)
  have hli : LinearIndependent K c := F_t.kksForm.linearIndependent_of_det_ne_zero <| by
    have hGram_kks : (Matrix.of fun p q ↦ F_t.kksForm (c p) (c q)) =
        Matrix.of fun p q ↦ F_t ⁅w p, w q⁆ := by ext p q; simp [c]
    rwa [hGram_kks, hGram_eq]
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, ← coadjointOrbitDim_def, hFt_dim]
    at hcard
  omega

/-- Real specialization: for any real MD-algebra $L$, its second derived ideal $L^2$ is abelian. -/
theorem IsMDAlgebra.isLieAbelian_derivedSeries_two_real {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (hMD : IsMDAlgebra ℝ L) : IsLieAbelian (derivedSeries ℝ L 2) :=
  hMD.isLieAbelian_derivedSeries_two

/-- For any MD-algebra $L$ over an infinite field $K$, its third derived ideal $L^3$ is trivial. -/
theorem IsMDAlgebra.derivedSeries_three_eq_bot {K L : Type*} [Field K] [Infinite K]
    [LieRing L] [LieAlgebra K L] (hMD : IsMDAlgebra K L) : derivedSeries K L 3 = ⊥ := by
  have := hMD.isLieAbelian_derivedSeries_two
  rw [show (3 : ℕ) = 2 + 1 from rfl, derivedSeries_def, derivedSeriesOfIdeal_succ,
    ← derivedSeries_def]
  exact (isLieAbelian_lieIdeal_iff_lie_self_eq_bot (derivedSeries K L 2)).mp inferInstance

/-- Real specialization: for any real MD-algebra $L$, its third derived ideal $L^3$ is trivial. -/
theorem IsMDAlgebra.derivedSeries_three_eq_bot_real {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (hMD : IsMDAlgebra ℝ L) : derivedSeries ℝ L 3 = ⊥ :=
  hMD.derivedSeries_three_eq_bot

end SonVietTheorem

section StepSolvable
section
variable (K L : Type*) [CommRing K] [LieRing L] [LieAlgebra K L]

/-- A Lie algebra $L$ over $K$ is *$i$-step solvable* if $L$ is solvable and $L^i$ is nontrivial
and abelian. -/
def IsStepSolvable (i : ℕ) : Prop :=
  LieAlgebra.IsSolvable L ∧ derivedSeries K L i ≠ ⊥ ∧ IsLieAbelian (derivedSeries K L i)
theorem isStepSolvable_def (i : ℕ) :
    IsStepSolvable K L i =
      (LieAlgebra.IsSolvable L ∧ derivedSeries K L i ≠ ⊥ ∧ IsLieAbelian (derivedSeries K L i)) :=
  rfl
@[simp, grind =] theorem isStepSolvable_iff {i : ℕ} :
    IsStepSolvable K L i ↔
      LieAlgebra.IsSolvable L ∧ derivedSeries K L i ≠ ⊥ ∧ IsLieAbelian (derivedSeries K L i) :=
  Iff.rfl

variable {K L}

/-- $L$ is $i$-step solvable if and only if $L^i \neq \bot$ and $L^{i+1} = \bot$. -/
theorem isStepSolvable_iff_derivedSeries_eq_bot {i : ℕ} :
    IsStepSolvable K L i ↔ derivedSeries K L i ≠ ⊥ ∧ derivedSeries K L (i + 1) = ⊥ := by
  rw [isStepSolvable_iff, isLieAbelian_lieIdeal_iff_lie_self_eq_bot,
    ← derivedSeriesOfIdeal_succ, ← derivedSeries_def]
  exact ⟨fun ⟨_, hne, hbot⟩ ↦ ⟨hne, hbot⟩,
    fun ⟨hne, hbot⟩ ↦ ⟨IsSolvable.mk (R := K) (k := i + 1) hbot, hne, hbot⟩⟩

/-- If $L$ is $i$-step solvable, then $L^{i+1} = \bot$. -/
theorem IsStepSolvable.derivedSeries_succ_eq_bot {i : ℕ} (h : IsStepSolvable K L i) :
    derivedSeries K L (i + 1) = ⊥ :=
  (isStepSolvable_iff_derivedSeries_eq_bot.mp h).2

/-- Invariance of `IsStepSolvable` under Lie algebra isomorphisms. -/
theorem isStepSolvable_lieEquiv_iff {L' : Type*} [LieRing L'] [LieAlgebra K L']
    (e : L ≃ₗ⁅K⁆ L') {i : ℕ} : IsStepSolvable K L i ↔ IsStepSolvable K L' i := by
  have hmap (m : ℕ) : derivedSeries K L m = ⊥ ↔ derivedSeries K L' m = ⊥ := by
    rw [← LieIdeal.derivedSeries_map_eq m e.surjective, LieIdeal.map_eq_bot_iff,
      (LieHom.ker_eq_bot _).mpr e.injective, le_bot_iff]
  rw [isStepSolvable_iff_derivedSeries_eq_bot, isStepSolvable_iff_derivedSeries_eq_bot,
    ne_eq, hmap i, ← ne_eq, hmap (i + 1)]
end

/-- Every non-abelian MD-algebra over an infinite field is $1$-step or $2$-step solvable. -/
theorem IsMDAlgebra.isStepSolvable_one_or_two_of_not_isLieAbelian {K L : Type*} [Field K]
    [Infinite K] [LieRing L] [LieAlgebra K L] (hMD : IsMDAlgebra K L) (hnab : ¬ IsLieAbelian L) :
    IsStepSolvable K L 1 ∨ IsStepSolvable K L 2 := by
  have hd1_ne : derivedSeries K L 1 ≠ ⊥ := derivedSeries_one_ne_bot_of_not_isLieAbelian hnab
  by_cases hd2 : derivedSeries K L 2 = ⊥
  · exact Or.inl (isStepSolvable_iff_derivedSeries_eq_bot.mpr ⟨hd1_ne, hd2⟩)
  · exact Or.inr ⟨hMD.2.1, hd2, hMD.isLieAbelian_derivedSeries_two⟩

/-- When $L^1$ is abelian, the restricted adjoint operators $\{\mathrm{ad}^1_x : x \in L\}$
pairwise commute on $L^1$. -/
theorem commute_adDerivedOne_of_isLieAbelian {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [IsLieAbelian (derivedSeries R L 1)] (x y : L) :
    Commute (adDerivedOne R L x) (adDerivedOne R L y) := by
  rw [Commute, SemiconjBy]; ext z
  have hxy : ⁅x, y⁆ ∈ derivedSeries R L 1 := by
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)
  have hleib := leibniz_lie x y (z : L)
  rw [LieIdeal.lie_eq_zero_of_mem hxy z.2, zero_add] at hleib
  change (adDerivedOne R L x (adDerivedOne R L y z) : L) =
    (adDerivedOne R L y (adDerivedOne R L x z) : L)
  simp only [coe_adDerivedOne_apply]
  exact hleib

/-- If $L$ is $1$-step solvable, $\{\mathrm{ad}^1_x : x \in L\}$ is a commuting family on $L^1$. -/
theorem commute_adDerivedOne_of_isStepSolvable_one {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (h : IsStepSolvable R L 1) (x y : L) :
    Commute (adDerivedOne R L x) (adDerivedOne R L y) := by
  have := ((isStepSolvable_iff R L).mp h).2.2
  exact commute_adDerivedOne_of_isLieAbelian x y

end StepSolvable

end Papers.arxiv_2108_08159

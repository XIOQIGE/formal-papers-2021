module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruth Nascimento Ferreira, Bruno Leonardo
   Macedo Ferreira, Henrique Guzzo Junior, Bruno Tadeu Costa, "$*$-Lie-type maps on
   $C^*$-algebras", arXiv:2108.00025, https://arxiv.org/abs/2108.00025. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating
public import PaperLib.Analysis.VonNeumannAlgebra.ProjectionComparison
public import PaperLib.RingTheory.TwoSidedIdeal.Prime

import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-!
# Von Neumann Algebra Preliminaries for Multiplicative Star-Lie-Type Maps

This module develops the von Neumann algebra structure and projection-separation preliminaries
required for the operator-algebraic applications of multiplicative $*$-Lie-type maps in Section 3
of Ruth Nascimento Ferreira, Bruno Leonardo Macedo Ferreira, Henrique Guzzo Junior, and Bruno
Tadeu Costa, *$*$-Lie-type maps on $C^*$-algebras* (`arXiv:2108.00025`).

All results are proved under standard Lean axioms:

- `VonNeumannAlgebra.HasNoTypeI1CentralSummand` characterizes concrete von Neumann algebras without
  central summands of type $\mathrm{I}_1$ via vanishing of abelian central $*$-projections,
  together with concrete positive and negative witnesses on $\mathcal{B}(\mathbb{C}^2)$, the
  scalar algebra $\bot$, and the two-dimensional diagonal algebra.
- `VonNeumannAlgebra.HasNoTypeI1CentralSummand.exists_starProjection_mul_eq_zero_imp` proves
  Miers's projection-separation theorem (Miers 1971; Bai--Du 2014): every nontrivial von Neumann
  algebra without central summands of type $\mathrm{I}_1$ admits a nontrivial $*$-projection $P_1$
  such that both $P_1$ and $1 - P_1$ have trivial right sandwich annihilators
  ($P_j M x = \{0\} \implies x = 0$).
- `VonNeumannAlgebra.IsFactor.isPrimeRing` and
  `VonNeumannAlgebra.exists_nontrivial_isStarProjection_of_ne_bot` establish primality of
  nontrivial factor von Neumann algebras and existence of nontrivial $*$-projections in every
  non-scalar von Neumann algebra $M \ne \bot$.

## Main declarations

- `VonNeumannAlgebra.HasNoTypeI1CentralSummand`,
  `VonNeumannAlgebra.hasNoTypeI1CentralSummand_def`,
  `VonNeumannAlgebra.hasNoTypeI1CentralSummand_iff`,
  `VonNeumannAlgebra.hasNoTypeI1CentralSummand_iff_forall_center_corner`.
- `VonNeumannAlgebra.hasNoTypeI1CentralSummand_top_fin_two`,
  `VonNeumannAlgebra.not_hasNoTypeI1CentralSummand_bot`,
  `VonNeumannAlgebra.not_hasNoTypeI1CentralSummand_diagVonNeumannAlgebra`.
- `VonNeumannAlgebra.HasNoTypeI1CentralSummand.exists_starProjection_mul_eq_zero_imp`.
- `VonNeumannAlgebra.IsFactor.isPrimeRing`,
  `VonNeumannAlgebra.exists_nontrivial_isStarProjection_of_ne_bot`.

## Source correspondence

* `main.tex` (Section 3, lines 563--580):
  * Lines 565--574 (Corollary 3.3 and cited projection-separation property of Miers / Bai--Du):
    `VonNeumannAlgebra.HasNoTypeI1CentralSummand`,
    `VonNeumannAlgebra.hasNoTypeI1CentralSummand_iff_forall_center_corner`,
    `VonNeumannAlgebra.HasNoTypeI1CentralSummand.exists_starProjection_mul_eq_zero_imp`.
  * Lines 576--580 (Corollary 3.4, primality of factors and nontrivial projections when
    $\mathcal{M} \ne \mathbb{C} I$): `VonNeumannAlgebra.IsFactor.isPrimeRing`,
    `VonNeumannAlgebra.exists_nontrivial_isStarProjection_of_ne_bot`.

-/

@[expose] public section

namespace Papers.arxiv_2108_00025

open scoped InnerProductSpace
open TauCeti

namespace VonNeumannAlgebra

open _root_.VonNeumannAlgebra

/-! ### 1. Von Neumann Algebras Without Central Summands of Type $\mathrm{I}_1$ -/

section TypeI1Defs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A concrete von Neumann algebra $M$ has no central summands of type $\mathrm{I}_1$ if every
central $*$-projection $z \in M$ that is an abelian projection in $M$ vanishes. -/
def HasNoTypeI1CentralSummand (M : VonNeumannAlgebra H) : Prop :=
  ∀ z : M, StarProjection.IsCentralStarProjection z → StarProjection.IsAbelianProjection z → z = 0

/-- Definitional unfolding of `VonNeumannAlgebra.HasNoTypeI1CentralSummand`. -/
theorem hasNoTypeI1CentralSummand_def (M : VonNeumannAlgebra H) :
    HasNoTypeI1CentralSummand M =
      (∀ z : M, StarProjection.IsCentralStarProjection z →
        StarProjection.IsAbelianProjection z → z = 0) := rfl

/-- Defining equivalence for `VonNeumannAlgebra.HasNoTypeI1CentralSummand`. -/
@[simp, grind =]
theorem hasNoTypeI1CentralSummand_iff {M : VonNeumannAlgebra H} :
    HasNoTypeI1CentralSummand M ↔
      ∀ z : M, StarProjection.IsCentralStarProjection z →
        StarProjection.IsAbelianProjection z → z = 0 := Iff.rfl

/-- A concrete von Neumann algebra $M$ has no central summands of type $\mathrm{I}_1$ if and only
if every central $*$-projection $z \in M$ whose corner $z M z$ is commutative vanishes. -/
theorem hasNoTypeI1CentralSummand_iff_forall_center_corner {M : VonNeumannAlgebra H} :
    HasNoTypeI1CentralSummand M ↔
      ∀ z : M, StarProjection.IsCentralStarProjection z →
        (∀ a b : M, (z * a * z) * (z * b * z) = (z * b * z) * (z * a * z)) → z = 0 := by
  rw [hasNoTypeI1CentralSummand_iff]
  exact forall_congr' fun z ↦ imp_congr_right fun hz ↦ by
    rw [StarProjection.isAbelianProjection_iff, and_iff_right hz.isStarProjection]

private lemma isStarProjection_coe_iff {M : VonNeumannAlgebra H} {p : M} :
    IsStarProjection (p : H →L[ℂ] H) ↔ IsStarProjection p :=
  ⟨fun ⟨hid, hsa⟩ ↦ ⟨Subtype.ext hid.eq, Subtype.ext hsa.star_eq⟩,
    fun ⟨hid, hsa⟩ ↦ ⟨congrArg Subtype.val hid.eq, congrArg Subtype.val hsa.star_eq⟩⟩

private lemma mem_center_of_isCentralStarProjection {M : VonNeumannAlgebra H} {z : M}
    (hz : StarProjection.IsCentralStarProjection z) : (z : H →L[ℂ] H) ∈ M.center := by
  rw [mem_center_iff]
  refine ⟨z.2, mem_commutant_iff.mpr fun x hx ↦ ?_⟩
  exact congrArg Subtype.val (hz.mul_comm ⟨x, hx⟩)

private lemma eq_zero_or_eq_one_of_isFactor {M : VonNeumannAlgebra H} [Nontrivial M]
    (hM : M.IsFactor) {z : M} (hz : StarProjection.IsCentralStarProjection z) :
    z = 0 ∨ z = 1 := by
  have hz_bot : (z : H →L[ℂ] H) ∈ (⊥ : VonNeumannAlgebra H) := by
    rw [← isFactor_iff.mp hM]
    exact mem_center_of_isCentralStarProjection hz
  obtain ⟨c, hc⟩ := mem_bot.mp hz_bot
  have hzc : z = algebraMap ℂ M c := Subtype.ext hc.symm
  have hidem : c * (c - 1) = 0 := by
    apply (algebraMap ℂ M).injective
    rw [map_zero, map_mul, map_sub, map_one, mul_sub, mul_one, ← hzc,
      hz.isStarProjection.isIdempotentElem.eq, sub_self]
  rcases mul_eq_zero.mp hidem with rfl | h1
  · left; rw [hzc, map_zero]
  · right; rw [hzc, sub_eq_zero.mp h1, map_one]

/-- On any nontrivial complex Hilbert space $H$, the scalar von Neumann algebra $\bot = \mathbb{C}
1_H$ fails to have no central summands of type $\mathrm{I}_1$. -/
theorem not_hasNoTypeI1CentralSummand_bot [Nontrivial H] :
    ¬ HasNoTypeI1CentralSummand (⊥ : VonNeumannAlgebra H) := by
  rw [hasNoTypeI1CentralSummand_iff]
  intro h
  have hab : StarProjection.IsAbelianProjection (1 : (⊥ : VonNeumannAlgebra H)) := by
    rw [StarProjection.isAbelianProjection_iff]
    refine ⟨.one _, fun a b ↦ Subtype.ext ?_⟩
    obtain ⟨ca, hca⟩ := mem_bot.mp a.2
    obtain ⟨cb, hcb⟩ := mem_bot.mp b.2
    simp only [one_mul, mul_one, MulMemClass.coe_mul, ← hca, ← hcb, ← map_mul, mul_comm ca cb]
  have h10 : (1 : (⊥ : VonNeumannAlgebra H)) = 0 :=
    h 1 StarProjection.isCentralStarProjection_one hab
  exact one_ne_zero (congrArg Subtype.val h10 : (1 : H →L[ℂ] H) = 0)

end TypeI1Defs

section ConcreteTwoDim

/-- The full algebra $\mathcal{B}(\mathbb{C}^2)$ on `EuclideanSpace ℂ (Fin 2)` has no central
summands of type $\mathrm{I}_1$. -/
theorem hasNoTypeI1CentralSummand_top_fin_two :
    HasNoTypeI1CentralSummand (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) := by
  let M : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)) := ⊤
  have hnt : Nontrivial M := ⟨0, 1, fun h ↦ by
    have h0 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0)
      (DFunLike.congr_fun (congrArg Subtype.val h) (PiLp.single 2 (0 : Fin 2) (1 : ℂ)))
    simp at h0⟩
  rw [hasNoTypeI1CentralSummand_iff]
  intro z hz hab
  rcases eq_zero_or_eq_one_of_isFactor isFactor_top hz with rfl | rfl
  · rfl
  · exfalso
    let e₀ : EuclideanSpace ℂ (Fin 2) := PiLp.single 2 0 (1 : ℂ)
    let e₁ : EuclideanSpace ℂ (Fin 2) := PiLp.single 2 1 (1 : ℂ)
    let A : M := ⟨diagTwoStarAlgHom ![1, 0], mem_top⟩
    let B : M := ⟨(innerSL ℂ e₁).smulRight e₀, mem_top⟩
    have hcomm := congrArg Subtype.val (hab.corner_mul_comm A B)
    simp only [one_mul, mul_one, MulMemClass.coe_mul] at hcomm
    have eval1 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0)
      (DFunLike.congr_fun hcomm e₁)
    have hBe1 : B.1 e₁ = e₀ := by simp [B, e₁]
    have hAe1 : A.1 e₁ = 0 := by ext i; fin_cases i <;> simp [A, e₁]
    have hAB : (A.1 * B.1) e₁ 0 = 1 := by
      rw [mul_apply_eq_comp, hBe1]
      simp [A, e₀]
    have hBA : (B.1 * A.1) e₁ 0 = 0 := by
      rw [mul_apply_eq_comp, hAe1, map_zero, PiLp.zero_apply]
    rw [hAB, hBA] at eval1
    exact one_ne_zero eval1

/-- The diagonal von Neumann algebra `diagVonNeumannAlgebra` on `EuclideanSpace ℂ (Fin 2)` fails to
have no central summands of type $\mathrm{I}_1$. -/
theorem not_hasNoTypeI1CentralSummand_diagVonNeumannAlgebra :
    ¬ HasNoTypeI1CentralSummand diagVonNeumannAlgebra := by
  rw [hasNoTypeI1CentralSummand_iff]
  intro h
  have hab : StarProjection.IsAbelianProjection (1 : diagVonNeumannAlgebra) := by
    rw [StarProjection.isAbelianProjection_iff]
    refine ⟨.one _, fun a b ↦ Subtype.ext ?_⟩
    simp only [one_mul, mul_one, MulMemClass.coe_mul]
    exact mul_comm_of_mem_diagVonNeumannAlgebra a.2 b.2
  have h10 := h 1 StarProjection.isCentralStarProjection_one hab
  have h0 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0)
    (DFunLike.congr_fun (congrArg Subtype.val h10) (PiLp.single 2 (0 : Fin 2) (1 : ℂ)))
  simp at h0

end ConcreteTwoDim

/-! ### 2. Miers's Projection-Separation Theorem -/

section MiersSeparation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def cSuppSubspace (M : VonNeumannAlgebra H) (e : M) : Submodule ℂ H :=
  (Submodule.span ℂ {v : H | ∃ a : M, ∃ ξ : H, v = a.1 (e.1 ξ)}).topologicalClosure

private instance instHasOrthogonalProjectionCSuppSubspace (M : VonNeumannAlgebra H) (e : M) :
    (cSuppSubspace M e).HasOrthogonalProjection :=
  Submodule.hasOrthogonalProjection_iff_isClosed.mpr (Submodule.isClosed_topologicalClosure _)

private lemma cSuppSubspace_starProjection_mem (M : VonNeumannAlgebra H) (e : M) :
    (cSuppSubspace M e).starProjection ∈ M ∧
      (cSuppSubspace M e).starProjection ∈ M.commutant := by
  let S₀ : Set H := {v : H | ∃ a : M, ∃ ξ : H, v = a.1 (e.1 ξ)}
  let K : Submodule ℂ H := cSuppSubspace M e
  have hcl {T : H →L[ℂ] H} (hS : ∀ y ∈ S₀, T y ∈ Submodule.span ℂ S₀) :
      K ∈ Module.End.invtSubmodule (T : Module.End ℂ H) :=
    (Module.End.mem_invtSubmodule _).mpr <|
      Submodule.topologicalClosure_minimal _
        (Submodule.span_le.mpr fun y hy ↦ (Submodule.span ℂ S₀).le_topologicalClosure (hS y hy))
        ((Submodule.span ℂ S₀).isClosed_topologicalClosure.preimage T.continuous)
  have hinvM {T : H →L[ℂ] H} (hTM : T ∈ M) := hcl (T := T) fun _ ⟨a, ξ, hξ⟩ ↦
    hξ ▸ Submodule.subset_span ⟨⟨T, hTM⟩ * a, ξ, rfl⟩
  have hinvC {B : H →L[ℂ] H} (hB : B ∈ M.commutant) := hcl (T := B) fun _ ⟨a, ξ, hξ⟩ ↦
    hξ ▸ Submodule.subset_span ⟨a, B ξ,
      (show B (a.1 (e.1 ξ)) = a.1 (B (e.1 ξ)) from
        (DFunLike.congr_fun (mem_commutant_iff.mp hB a.1 a.2) (e.1 ξ)).symm).trans
        (congrArg a.1 (DFunLike.congr_fun (mem_commutant_iff.mp hB e.1 e.2) ξ).symm)⟩
  let Z : H →L[ℂ] H := K.starProjection
  have hred {T : H →L[ℂ] H} (h1 : K ∈ Module.End.invtSubmodule (T : Module.End ℂ H))
      (h2 : K ∈ Module.End.invtSubmodule ((star T : H →L[ℂ] H) : Module.End ℂ H)) :
      T * Z = Z * T :=
    (Submodule.isReducing_coe_iff_commute_starProjection.mp
      (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr
        ⟨h1, by simpa [← ContinuousLinearMap.star_eq_adjoint] using h2⟩)).eq.symm
  have hZc : Z ∈ M.commutant := mem_commutant_iff.mpr fun _ hT ↦
    hred (hinvM hT) (hinvM (star_mem hT))
  have hZm : Z ∈ M := M.commutant_commutant ▸ mem_commutant_iff.mpr fun _ hB ↦
    hred (hinvC hB) (hinvC (star_mem hB))
  exact ⟨hZm, hZc⟩

private noncomputable def cSupp (M : VonNeumannAlgebra H) (e : M) : M :=
  ⟨(cSuppSubspace M e).starProjection, (cSuppSubspace_starProjection_mem M e).1⟩

private lemma isCentralStarProjection_cSupp (M : VonNeumannAlgebra H) (e : M) :
    StarProjection.IsCentralStarProjection (cSupp M e) :=
  ⟨isStarProjection_coe_iff.mp (isStarProjection_starProjection (U := cSuppSubspace M e)),
    fun a ↦ Subtype.ext (mem_commutant_iff.mp (cSuppSubspace_starProjection_mem M e).2 a.1 a.2)⟩

private lemma isCentralStarProjection_one_sub {M : VonNeumannAlgebra H} {z : M}
    (hz : StarProjection.IsCentralStarProjection z) :
    StarProjection.IsCentralStarProjection (1 - z) :=
  ⟨hz.isStarProjection.one_sub, fun a ↦ by
    rw [sub_mul, mul_sub, one_mul, mul_one, hz.mul_comm a]⟩

private lemma isCentralStarProjection_mul {M : VonNeumannAlgebra H} {z₁ z₂ : M}
    (hz₁ : StarProjection.IsCentralStarProjection z₁)
    (hz₂ : StarProjection.IsCentralStarProjection z₂) :
    StarProjection.IsCentralStarProjection (z₁ * z₂) :=
  ⟨hz₁.isStarProjection_mul hz₂.isStarProjection, fun a ↦ by
    rw [← mul_assoc, hz₁.mul_comm a, mul_assoc, hz₂.mul_comm a, ← mul_assoc]⟩

private lemma cSupp_mul_self (M : VonNeumannAlgebra H) (e : M) :
    cSupp M e * e = e := by
  apply Subtype.ext
  ext ξ
  change (cSuppSubspace M e).starProjection (e.1 ξ) = e.1 ξ
  exact Submodule.starProjection_eq_self_iff.mpr
    (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, ξ, by simp⟩))

private lemma mul_cSupp_eq_zero_of_forall_mul_mul_eq_zero (M : VonNeumannAlgebra H)
    {e f : M} (hzero : ∀ a : M, f * a * e = 0) :
    f * cSupp M e = 0 := by
  have hle : cSuppSubspace M e ≤ LinearMap.ker (f.1 : H →ₗ[ℂ] H) := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) f.1.isClosed_ker
    rintro _ ⟨a, ξ, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    change (f * a * e).1 ξ = 0
    rw [hzero a]; rfl
  apply Subtype.ext
  ext u
  exact LinearMap.mem_ker.mp (hle (Submodule.starProjection_apply_mem (cSuppSubspace M e) u))

private lemma cSupp_eq_zero_iff (M : VonNeumannAlgebra H) (e : M) :
    cSupp M e = 0 ↔ e = 0 := by
  refine ⟨fun h0 ↦ by rw [← cSupp_mul_self M e, h0, zero_mul], ?_⟩
  rintro rfl
  simpa using mul_cSupp_eq_zero_of_forall_mul_mul_eq_zero M (e := 0) (f := 1) (by simp)

private lemma cSupp_projLe_of_mul_eq_self (M : VonNeumannAlgebra H) {e z : M}
    (hz : StarProjection.IsCentralStarProjection z) (hze : z * e = e) :
    StarProjection.ProjLe (cSupp M e) z := by
  rw [StarProjection.projLe_iff]
  have h0 : (1 - z) * cSupp M e = 0 := by
    refine mul_cSupp_eq_zero_of_forall_mul_mul_eq_zero M fun a ↦ ?_
    have h1z := isCentralStarProjection_one_sub hz
    calc (1 - z) * a * e = a * ((1 - z) * e) := by rw [← h1z.mul_comm a, mul_assoc]
      _ = 0 := by rw [sub_mul, one_mul, hze, sub_self, mul_zero]
  rw [hz.mul_comm (cSupp M e)]
  exact (sub_eq_zero.mp (by simpa [sub_mul] using h0)).symm

private lemma cSupp_mono_projLe (M : VonNeumannAlgebra H) {e f : M}
    (he : IsStarProjection e) (hf : IsStarProjection f) (hle : StarProjection.ProjLe e f) :
    StarProjection.ProjLe (cSupp M e) (cSupp M f) := by
  refine cSupp_projLe_of_mul_eq_self M (isCentralStarProjection_cSupp M f) ?_
  calc cSupp M f * e = cSupp M f * (f * e) := by rw [hle.mul_eq_right he hf]
    _ = (cSupp M f * f) * e := (mul_assoc _ _ _).symm
    _ = f * e := by rw [cSupp_mul_self M f]
    _ = e := hle.mul_eq_right he hf

private lemma cSupp_mul_central (M : VonNeumannAlgebra H) {z e : M}
    (hz : StarProjection.IsCentralStarProjection z) :
    cSupp M (z * e) = z * cSupp M e := by
  have hzc := isCentralStarProjection_mul hz (isCentralStarProjection_cSupp M e)
  have hle1 : StarProjection.ProjLe (cSupp M (z * e)) (z * cSupp M e) := by
    refine cSupp_projLe_of_mul_eq_self M hzc ?_
    rw [mul_assoc, ← mul_assoc (cSupp M e) z e, hz.mul_comm (cSupp M e),
      mul_assoc z (cSupp M e) e, ← mul_assoc z z, hz.isStarProjection.isIdempotentElem.eq,
      cSupp_mul_self M e]
  have hle2 : StarProjection.ProjLe (z * cSupp M e) (cSupp M (z * e)) := by
    let c := cSupp M (z * e)
    have hc := isCentralStarProjection_cSupp M (z * e)
    have h1c := isCentralStarProjection_one_sub hc
    have h0 : (z * (1 - c)) * cSupp M e = 0 := by
      refine mul_cSupp_eq_zero_of_forall_mul_mul_eq_zero M fun a ↦ ?_
      calc (z * (1 - c)) * a * e
          = a * ((1 - c) * (z * e)) := by
            rw [mul_assoc z (1 - c) a, ← h1c.mul_comm a, ← mul_assoc z a (1 - c),
              ← hz.mul_comm a, mul_assoc a z, mul_assoc a, h1c.mul_comm z, mul_assoc (1 - c)]
        _ = 0 := by rw [sub_mul, one_mul, cSupp_mul_self M (z * e), sub_self, mul_zero]
    rw [StarProjection.projLe_iff]
    have hsub : z * cSupp M e - z * c * cSupp M e = 0 := by
      simpa [mul_sub, sub_mul, mul_assoc] using h0
    have heq := sub_eq_zero.mp hsub
    rw [mul_assoc, ← hc.mul_comm (cSupp M e), ← mul_assoc] at heq
    exact heq.symm
  exact hle1.antisymm (isCentralStarProjection_cSupp M (z * e)).isStarProjection
    hzc.isStarProjection hle2

private lemma eq_zero_of_cSupp_eq_one_of_forall_mul_mul_eq_zero {M : VonNeumannAlgebra H}
    {p x : M} (hp : IsStarProjection p) (hc : cSupp M p = 1)
    (hx : ∀ r : M, p * r * x = 0) : x = 0 := by
  have hstar : star x * cSupp M p = 0 := by
    refine mul_cSupp_eq_zero_of_forall_mul_mul_eq_zero M fun a ↦ ?_
    have h0 := congrArg star (hx (star a))
    simpa [star_mul, hp.isSelfAdjoint.star_eq, mul_assoc] using h0
  rw [hc, mul_one] at hstar
  simpa using congrArg star hstar

private lemma spectralPVM_proj_mem {M : VonNeumannAlgebra H} {a : H →L[ℂ] H} [IsStarNormal a]
    (ha : a ∈ M) (B : Set (spectrum ℂ a)) (hB : MeasurableSet B) :
    a.spectralPVM.proj B hB ∈ M := by
  rw [← M.commutant_commutant, mem_commutant_iff]
  intro b hb
  have hba : Commute b a := (mem_commutant_iff.mp hb a ha).symm
  exact ((a.forall_commute_spectralPVM_proj_iff b).mpr hba B hB).eq

private lemma selfAdjoint_decomp {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    [StarModule ℂ R] (u : R) :
    IsSelfAdjoint (u + star u) ∧ IsSelfAdjoint (Complex.I • (u - star u)) ∧
      (2⁻¹ : ℂ) • ((u + star u) - Complex.I • (Complex.I • (u - star u))) = u := by
  refine ⟨?_, ?_, ?_⟩
  · rw [IsSelfAdjoint, star_add, star_star, add_comm]
  · rw [IsSelfAdjoint, star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I,
      neg_smul, smul_sub, neg_sub, smul_sub]
  · rw [smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_add_sub_cancel,
      ← two_smul ℂ u, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

private lemma exists_subproj_cSupp_mul_ne_zero {M : VonNeumannAlgebra H}
    (hM : HasNoTypeI1CentralSummand M) {w : M}
    (hw : StarProjection.IsCentralStarProjection w) (hw0 : w ≠ 0) :
    ∃ q : M, IsStarProjection q ∧ StarProjection.ProjLe q w ∧
      cSupp M q * cSupp M (w - q) ≠ 0 := by
  by_contra! hcontra
  have hq_central : ∀ q : M, IsStarProjection q → StarProjection.ProjLe q w →
      StarProjection.IsCentralStarProjection q := fun q hq hqw ↦ by
    have heq : cSupp M q * w = q := by
      have hw_split : w = q + (w - q) := (add_sub_cancel q w).symm
      calc cSupp M q * w = cSupp M q * q + cSupp M q * (w - q) := by
            conv_lhs => rw [hw_split, mul_add]
        _ = q + cSupp M q * (cSupp M (w - q) * (w - q)) := by
            rw [cSupp_mul_self M q, cSupp_mul_self M (w - q)]
        _ = q + (cSupp M q * cSupp M (w - q)) * (w - q) := by rw [mul_assoc]
        _ = q := by rw [hcontra q hq hqw, zero_mul, add_zero]
    rw [← heq]
    exact isCentralStarProjection_mul (isCentralStarProjection_cSupp M q) hw
  have hcomm_sa : ∀ x : M, IsSelfAdjoint x → ∀ y : M,
      (w * x * w) * (w * y * w) = (w * y * w) * (w * x * w) := fun x hx y ↦ by
    let a : H →L[ℂ] H := (w * x * w).1
    have ha_sa : IsSelfAdjoint a := by
      change star (w * x * w).1 = (w * x * w).1
      exact congrArg Subtype.val (show star (w * x * w) = w * x * w by
        simp [star_mul, hw.isStarProjection.isSelfAdjoint.star_eq, hx.star_eq, mul_assoc])
    have : IsStarNormal a := ⟨by rw [ha_sa.star_eq]⟩
    have hspec : ∀ (B : Set (spectrum ℂ a)) (hB : MeasurableSet B),
        Commute (w * y * w).1 (a.spectralPVM.proj B hB) := fun B hB ↦ by
      let e : M := ⟨a.spectralPVM.proj B hB, spectralPVM_proj_mem (w * x * w).2 B hB⟩
      have he : IsStarProjection e :=
        isStarProjection_coe_iff.mp (a.spectralPVM.isStarProjection_proj B hB)
      have hwe_proj : IsStarProjection (w * e) := hw.isStarProjection_mul he
      have hwe_le : StarProjection.ProjLe (w * e) w := by
        rw [StarProjection.projLe_iff, mul_assoc, hw.mul_comm e, ← mul_assoc,
          hw.isStarProjection.isIdempotentElem.eq]
      have hwe_c := hq_central (w * e) hwe_proj hwe_le
      have h1w := isCentralStarProjection_one_sub hw
      have hw_orth1 : w * (1 - w) = 0 := by
        rw [mul_sub, mul_one, hw.isStarProjection.isIdempotentElem.eq, sub_self]
      have hw_orth2 : (1 - w) * w = 0 := by
        rw [sub_mul, one_mul, hw.isStarProjection.isIdempotentElem.eq, sub_self]
      have hleft : (w * y * w) * ((1 - w) * e) = 0 := by
        calc (w * y * w) * ((1 - w) * e)
            = (w * y) * (w * (1 - w)) * e := by simp only [mul_assoc]
          _ = 0 := by rw [hw_orth1, mul_zero, zero_mul]
      have hright : ((1 - w) * e) * (w * y * w) = 0 := by
        calc ((1 - w) * e) * (w * y * w)
            = e * ((1 - w) * w) * (y * w) := by
              rw [← h1w.mul_comm e]; simp only [mul_assoc]
          _ = 0 := by rw [hw_orth2, mul_zero, zero_mul]
      have he_split : e = w * e + (1 - w) * e := by rw [← add_mul, add_sub_cancel, one_mul]
      have hcomm_e : (w * y * w) * e = e * (w * y * w) := by
        calc (w * y * w) * e
            = (w * y * w) * (w * e) + (w * y * w) * ((1 - w) * e) := by
              conv_lhs => rw [he_split, mul_add]
          _ = (w * e) * (w * y * w) + ((1 - w) * e) * (w * y * w) := by
              rw [hwe_c.mul_comm (w * y * w), hleft, hright]
          _ = e * (w * y * w) := by rw [← add_mul, ← he_split]
      exact congrArg Subtype.val hcomm_e
    have hcomm_a : Commute (w * y * w).1 a :=
      (a.forall_commute_spectralPVM_proj_iff (w * y * w).1).mp hspec
    exact Subtype.ext hcomm_a.symm.eq
  have hab : StarProjection.IsAbelianProjection w := by
    rw [StarProjection.isAbelianProjection_iff]
    refine ⟨hw.isStarProjection, fun u y ↦ ?_⟩
    obtain ⟨hu₁, hu₂, hu_eq⟩ := selfAdjoint_decomp u
    let u₁ : M := u + star u
    let u₂ : M := Complex.I • (u - star u)
    have hc₁ : (w * u₁ * w) * (w * y * w) = (w * y * w) * (w * u₁ * w) := hcomm_sa u₁ hu₁ y
    have hc₂ : (w * u₂ * w) * (w * y * w) = (w * y * w) * (w * u₂ * w) := hcomm_sa u₂ hu₂ y
    have hw_lin : w * ((2⁻¹ : ℂ) • (u₁ - Complex.I • u₂)) * w =
        (2⁻¹ : ℂ) • (w * u₁ * w - Complex.I • (w * u₂ * w)) := by
      simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_sub, sub_mul]
    have hu_eq' : (2⁻¹ : ℂ) • (u₁ - Complex.I • u₂) = u := hu_eq
    calc (w * u * w) * (w * y * w)
        = ((2⁻¹ : ℂ) • (w * u₁ * w - Complex.I • (w * u₂ * w))) * (w * y * w) := by
          rw [← hu_eq', hw_lin]
      _ = (2⁻¹ : ℂ) • ((w * u₁ * w) * (w * y * w) -
            Complex.I • ((w * u₂ * w) * (w * y * w))) := by
          simp [Algebra.smul_mul_assoc, sub_mul]
      _ = (2⁻¹ : ℂ) • ((w * y * w) * (w * u₁ * w) -
            Complex.I • ((w * y * w) * (w * u₂ * w))) := by rw [hc₁, hc₂]
      _ = (w * y * w) * ((2⁻¹ : ℂ) • (w * u₁ * w - Complex.I • (w * u₂ * w))) := by
          simp [Algebra.mul_smul_comm, mul_sub]
      _ = (w * y * w) * (w * u * w) := by rw [← hw_lin, hu_eq']
  exact hw0 (hM w hw hab)

private def projSupSubspace {ι : Type*} (M : VonNeumannAlgebra H) (f : ι → M) : Submodule ℂ H :=
  (⨆ i : ι, LinearMap.range ((f i : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure

private instance instHasOrthogonalProjectionProjSupSubspace {ι : Type*} (M : VonNeumannAlgebra H)
    (f : ι → M) : (projSupSubspace M f).HasOrthogonalProjection :=
  Submodule.hasOrthogonalProjection_iff_isClosed.mpr (Submodule.isClosed_topologicalClosure _)

private lemma projSupSubspace_starProjection_mem {ι : Type*} (M : VonNeumannAlgebra H)
    (f : ι → M) : (projSupSubspace M f).starProjection ∈ M := by
  let K := projSupSubspace M f
  let P : H →L[ℂ] H := K.starProjection
  have hinv {b : H →L[ℂ] H} (hb : b ∈ M.commutant) :
      K ∈ Module.End.invtSubmodule (b : Module.End ℂ H) := by
    rw [Module.End.mem_invtSubmodule]
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun i ↦ ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage b.continuous)
    rintro _ ⟨ξ, rfl⟩
    change b ((f i).1 ξ) ∈ K
    have hcomm : b ((f i).1 ξ) = (f i).1 (b ξ) :=
      (DFunLike.congr_fun (mem_commutant_iff.mp hb (f i).1 (f i).2) ξ).symm
    rw [hcomm]
    exact Submodule.le_topologicalClosure _
      (le_iSup (fun j ↦ LinearMap.range ((f j).1 : H →ₗ[ℂ] H)) i ⟨b ξ, rfl⟩)
  change P ∈ M
  rw [← M.commutant_commutant, mem_commutant_iff]
  intro b hb
  have h1 := hinv hb
  have h2 : K ∈ Module.End.invtSubmodule (b.adjoint : Module.End ℂ H) := by
    simpa [← ContinuousLinearMap.star_eq_adjoint] using hinv (star_mem hb)
  exact (Submodule.isReducing_coe_iff_commute_starProjection.mp
    (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr ⟨h1, h2⟩)).symm.eq

private noncomputable def projSup {ι : Type*} (M : VonNeumannAlgebra H) (f : ι → M) : M :=
  ⟨(projSupSubspace M f).starProjection, projSupSubspace_starProjection_mem M f⟩

private lemma isStarProjection_projSup {ι : Type*} (M : VonNeumannAlgebra H) (f : ι → M) :
    IsStarProjection (projSup M f) :=
  isStarProjection_coe_iff.mp (isStarProjection_starProjection (U := projSupSubspace M f))

private lemma isCentralStarProjection_projSup {ι : Type*} (M : VonNeumannAlgebra H) (f : ι → M)
    (hf : ∀ i, StarProjection.IsCentralStarProjection (f i)) :
    StarProjection.IsCentralStarProjection (projSup M f) := by
  refine ⟨isStarProjection_projSup M f, fun t ↦ Subtype.ext ?_⟩
  let K := projSupSubspace M f
  have hinv {a : H →L[ℂ] H} (ha : a ∈ M) :
      K ∈ Module.End.invtSubmodule (a : Module.End ℂ H) := by
    rw [Module.End.mem_invtSubmodule]
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun i ↦ ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage a.continuous)
    rintro _ ⟨ξ, rfl⟩
    change a ((f i).1 ξ) ∈ K
    have hcomm : a ((f i).1 ξ) = (f i).1 (a ξ) :=
      DFunLike.congr_fun (congrArg Subtype.val ((hf i).mul_comm ⟨a, ha⟩)) ξ
    rw [hcomm]
    exact Submodule.le_topologicalClosure _
      (le_iSup (fun j ↦ LinearMap.range ((f j).1 : H →ₗ[ℂ] H)) i ⟨a ξ, rfl⟩)
  have h1 := hinv t.2
  have h2 : K ∈ Module.End.invtSubmodule ((t.1).adjoint : Module.End ℂ H) := by
    simpa [← ContinuousLinearMap.star_eq_adjoint] using hinv (star_mem t.2)
  exact (Submodule.isReducing_coe_iff_commute_starProjection.mp
    (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr ⟨h1, h2⟩)).symm.eq

private lemma projLe_projSup {ι : Type*} (M : VonNeumannAlgebra H) (f : ι → M)
    (hf : ∀ i, IsStarProjection (f i)) (j : ι) :
    StarProjection.ProjLe (f j) (projSup M f) := by
  rw [StarProjection.projLe_iff_mul_eq_right (hf j) (isStarProjection_projSup M f)]
  apply Subtype.ext
  ext ξ
  change (projSupSubspace M f).starProjection ((f j).1 ξ) = (f j).1 ξ
  exact Submodule.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure _
    (le_iSup (fun i ↦ LinearMap.range ((f i).1 : H →ₗ[ℂ] H)) j ⟨ξ, rfl⟩))

private lemma mul_projSup_eq_zero_of_forall_mul_eq_zero {ι : Type*} (M : VonNeumannAlgebra H)
    {f : ι → M} {g : M} (h : ∀ i, g * f i = 0) :
    g * projSup M f = 0 := by
  have hle : projSupSubspace M f ≤ LinearMap.ker (g.1 : H →ₗ[ℂ] H) := by
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun i ↦ ?_) g.1.isClosed_ker
    rintro _ ⟨ξ, rfl⟩
    exact LinearMap.mem_ker.mpr (DFunLike.congr_fun (congrArg Subtype.val (h i)) ξ)
  apply Subtype.ext
  ext u
  exact LinearMap.mem_ker.mp (hle (Submodule.starProjection_apply_mem (projSupSubspace M f) u))

private lemma projSup_projLe_of_forall_projLe {ι : Type*} (M : VonNeumannAlgebra H) {f : ι → M}
    (hf : ∀ i, IsStarProjection (f i)) {q : M} (hq : IsStarProjection q)
    (hle : ∀ i, StarProjection.ProjLe (f i) q) :
    StarProjection.ProjLe (projSup M f) q := by
  rw [StarProjection.projLe_iff_mul_eq_right (isStarProjection_projSup M f) hq]
  have h0 : (1 - q) * projSup M f = 0 :=
    mul_projSup_eq_zero_of_forall_mul_eq_zero M fun i ↦ by
      rw [sub_mul, one_mul, (hle i).mul_eq_right (hf i) hq, sub_self]
  exact (sub_eq_zero.mp (by simpa [sub_mul] using h0)).symm

attribute [local irreducible] cSupp projSup

private lemma cSupp_projSup_eq {ι : Type*} (M : VonNeumannAlgebra H) {g : ι → M}
    (hg : ∀ i, IsStarProjection (g i)) :
    cSupp M (projSup M g) = projSup M (fun i ↦ cSupp M (g i)) := by
  let Z := projSup M (fun i ↦ cSupp M (g i))
  have hZ : StarProjection.IsCentralStarProjection Z :=
    isCentralStarProjection_projSup M _ fun i ↦ isCentralStarProjection_cSupp M (g i)
  have hle1 : StarProjection.ProjLe (cSupp M (projSup M g)) Z := by
    refine cSupp_projLe_of_mul_eq_self M hZ ?_
    have h0 : (1 - Z) * projSup M g = 0 := by
      refine mul_projSup_eq_zero_of_forall_mul_eq_zero M fun i ↦ ?_
      have hiZ := (projLe_projSup M (fun j ↦ cSupp M (g j))
        (fun j ↦ (isCentralStarProjection_cSupp M (g j)).isStarProjection) i).mul_eq_right
        (isCentralStarProjection_cSupp M (g i)).isStarProjection hZ.isStarProjection
      calc (1 - Z) * g i = (1 - Z) * (cSupp M (g i) * g i) := by rw [cSupp_mul_self]
        _ = ((1 - Z) * cSupp M (g i)) * g i := (mul_assoc _ _ _).symm
        _ = 0 := by rw [sub_mul, one_mul, hiZ, sub_self, zero_mul]
    exact (sub_eq_zero.mp (by simpa [sub_mul] using h0)).symm
  have hle2 : StarProjection.ProjLe Z (cSupp M (projSup M g)) := by
    refine projSup_projLe_of_forall_projLe M
      (fun i ↦ (isCentralStarProjection_cSupp M (g i)).isStarProjection)
      (isCentralStarProjection_cSupp M (projSup M g)).isStarProjection fun i ↦
      cSupp_mono_projLe M (hg i) (isStarProjection_projSup M g) (projLe_projSup M g hg i)
  exact hle1.antisymm (isCentralStarProjection_cSupp M (projSup M g)).isStarProjection
    hZ.isStarProjection hle2

/-- **Miers's projection-separation theorem.** Every nontrivial concrete von Neumann algebra $M$
without central summands of type $\mathrm{I}_1$ contains a nontrivial $*$-projection $P_1 \in M$
($P_1 \ne 0$ and $1 - P_1 \ne 0$) such that both $P_1 M x = \{0\} \implies x = 0$ and
$(1 - P_1) M x = \{0\} \implies x = 0$ hold for all $x \in M$. -/
theorem HasNoTypeI1CentralSummand.exists_starProjection_mul_eq_zero_imp
    {M : VonNeumannAlgebra H} [Nontrivial M] (hM : HasNoTypeI1CentralSummand M) :
    ∃ P₁ : M, IsStarProjection P₁ ∧ P₁ ≠ 0 ∧ 1 - P₁ ≠ 0 ∧
      (∀ x : M, (∀ r : M, P₁ * r * x = 0) → x = 0) ∧
      (∀ x : M, (∀ r : M, (1 - P₁) * r * x = 0) → x = 0) := by
  let goodPair (p : M × M) : Prop :=
    IsStarProjection p.1 ∧ p.1 ≠ 0 ∧ IsStarProjection p.2 ∧ p.2 ≠ 0 ∧
      p.1 * p.2 = 0 ∧ cSupp M p.1 = cSupp M p.2
  let ℱ : Set (Set (M × M)) :=
    {S | (∀ p ∈ S, goodPair p) ∧ S.Pairwise fun p q ↦ cSupp M p.1 * cSupp M q.1 = 0}
  obtain ⟨S, ⟨hS_good, hS_pw⟩, hS_max⟩ := zorn_subset ℱ fun c hc hch ↦
    ⟨⋃₀ c, ⟨fun p ⟨T, hTc, hpT⟩ ↦ (hc hTc).1 p hpT,
      fun p ⟨T₁, hT₁, hp⟩ q ⟨T₂, hT₂, hq⟩ hne ↦ (hch.total hT₁ hT₂).elim
        (fun h ↦ (hc hT₂).2 (h hp) hq hne) (fun h ↦ (hc hT₁).2 hp (h hq) hne)⟩,
      fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
  let P₁ : M := projSup M (fun p : S ↦ p.1.1)
  let Q : M := projSup M (fun p : S ↦ p.1.2)
  let Z : M := projSup M (fun p : S ↦ cSupp M p.1.1)
  have hP₁ : IsStarProjection P₁ := isStarProjection_projSup M _
  have hQ : IsStarProjection Q := isStarProjection_projSup M _
  have hZ : StarProjection.IsCentralStarProjection Z :=
    isCentralStarProjection_projSup M _ fun p ↦ isCentralStarProjection_cSupp M p.1.1
  have hp1_proj : ∀ p : S, IsStarProjection p.1.1 := fun p ↦ (hS_good p.1 p.2).1
  have hp2_proj : ∀ p : S, IsStarProjection p.1.2 := fun p ↦ (hS_good p.1 p.2).2.2.1
  have hcross : ∀ p q : S, p.1.1 * q.1.2 = 0 := fun p q ↦ by
    by_cases hpq : p.1 = q.1
    · rw [← hpq]; exact (hS_good p.1 p.2).2.2.2.2.1
    · have hcs : cSupp M p.1.1 * cSupp M q.1.2 = 0 := by
        rw [← (hS_good q.1 q.2).2.2.2.2.2]
        exact hS_pw p.2 q.2 hpq
      calc p.1.1 * q.1.2
          = (cSupp M p.1.1 * p.1.1) * (cSupp M q.1.2 * q.1.2) := by
            rw [cSupp_mul_self M p.1.1, cSupp_mul_self M q.1.2]
        _ = (cSupp M p.1.1 * cSupp M q.1.2) * (p.1.1 * q.1.2) := by
            rw [mul_assoc (cSupp M p.1.1) p.1.1,
              ← mul_assoc p.1.1 (cSupp M q.1.2) q.1.2,
              (isCentralStarProjection_cSupp M q.1.2).mul_comm p.1.1]
            simp only [mul_assoc]
        _ = 0 := by rw [hcs, zero_mul]
  have hQP₁ : Q * P₁ = 0 := by
    refine mul_projSup_eq_zero_of_forall_mul_eq_zero M fun p ↦ ?_
    have hpQ : p.1.1 * Q = 0 := mul_projSup_eq_zero_of_forall_mul_eq_zero M (hcross p)
    exact StarProjection.mul_eq_zero_symm_of_isStarProjection (hp1_proj p) hQ hpQ
  have hQ_le : StarProjection.ProjLe Q (1 - P₁) := by
    rw [StarProjection.projLe_iff, mul_sub, mul_one, hQP₁, sub_zero]
  have hcP₁ : cSupp M P₁ = Z := cSupp_projSup_eq M hp1_proj
  have hcQ : cSupp M Q = Z := by
    rw [cSupp_projSup_eq M hp2_proj]
    congr 1; funext p; exact (hS_good p.1 p.2).2.2.2.2.2.symm
  have hZ1 : Z = 1 := by
    by_contra hZne
    let w : M := 1 - Z
    have hw : StarProjection.IsCentralStarProjection w := isCentralStarProjection_one_sub hZ
    have hw0 : w ≠ 0 := sub_ne_zero.mpr (Ne.symm hZne)
    obtain ⟨q, hq, hqw, hz₀_ne⟩ := exists_subproj_cSupp_mul_ne_zero hM hw hw0
    let z₀ : M := cSupp M q * cSupp M (w - q)
    have hz₀0 : z₀ ≠ 0 := hz₀_ne
    have hz₀ : StarProjection.IsCentralStarProjection z₀ :=
      isCentralStarProjection_mul (isCentralStarProjection_cSupp M q)
        (isCentralStarProjection_cSupp M (w - q))
    have h_wq : IsStarProjection (w - q) := hqw.isStarProjection_sub hq hw.isStarProjection
    have hz₀w : z₀ * w = z₀ := by
      have hcq_le_w : StarProjection.ProjLe (cSupp M q) w :=
        (cSupp_mono_projLe M hq hw.isStarProjection hqw).trans
          (cSupp_projLe_of_mul_eq_self M hw hw.isStarProjection.isIdempotentElem.eq)
      calc z₀ * w = (cSupp M (w - q) * cSupp M q) * w := by
            dsimp only [z₀]
            rw [(isCentralStarProjection_cSupp M (w - q)).mul_comm (cSupp M q)]
        _ = cSupp M (w - q) * cSupp M q := by rw [mul_assoc, hcq_le_w.mul_eq]
        _ = z₀ := ((isCentralStarProjection_cSupp M (w - q)).mul_comm (cSupp M q)).symm
    have hz₀_orth : ∀ p ∈ S, z₀ * cSupp M p.1 = 0 := fun p hpS ↦ by
      have hpZ := (projLe_projSup M (fun r : S ↦ cSupp M r.1.1)
        (fun r ↦ (isCentralStarProjection_cSupp M r.1.1).isStarProjection) ⟨p, hpS⟩).mul_eq_right
        (isCentralStarProjection_cSupp M p.1).isStarProjection hZ.isStarProjection
      calc z₀ * cSupp M p.1 = (z₀ * w) * cSupp M p.1 := by rw [hz₀w]
        _ = z₀ * ((1 - Z) * cSupp M p.1) := mul_assoc _ _ _
        _ = 0 := by rw [sub_mul, one_mul, hpZ, sub_self, mul_zero]
    let e₀ : M := z₀ * q
    let f₀ : M := z₀ * (w - q)
    have hce₀ : cSupp M e₀ = z₀ := by
      rw [cSupp_mul_central M hz₀]
      calc (cSupp M q * cSupp M (w - q)) * cSupp M q
          = (cSupp M q * cSupp M q) * cSupp M (w - q) := by
            rw [mul_assoc, ← (isCentralStarProjection_cSupp M (w - q)).mul_comm (cSupp M q),
              ← mul_assoc]
        _ = z₀ := by
            rw [(isCentralStarProjection_cSupp M q).isStarProjection.isIdempotentElem.eq]
    have hcf₀ : cSupp M f₀ = z₀ := by
      rw [cSupp_mul_central M hz₀, mul_assoc,
        (isCentralStarProjection_cSupp M (w - q)).isStarProjection.isIdempotentElem.eq]
    have hgood₀ : goodPair (e₀, f₀) := by
      refine ⟨hz₀.isStarProjection_mul hq,
        fun h0 ↦ hz₀0 (hce₀.symm.trans ((cSupp_eq_zero_iff M e₀).mpr h0)),
        hz₀.isStarProjection_mul h_wq,
        fun h0 ↦ hz₀0 (hcf₀.symm.trans ((cSupp_eq_zero_iff M f₀).mpr h0)),
        ?_, hce₀.trans hcf₀.symm⟩
      calc (z₀ * q) * (z₀ * (w - q))
          = (z₀ * z₀) * (q * (w - q)) := by
            rw [mul_assoc z₀ q, ← mul_assoc q z₀, hz₀.mul_comm q]; simp only [mul_assoc]
        _ = 0 := by rw [hqw.mul_sub hq, mul_zero]
    have hnotMem : (e₀, f₀) ∉ S := fun hmem ↦ by
      have h0 := hz₀_orth (e₀, f₀) hmem
      rw [hce₀, hz₀.isStarProjection.isIdempotentElem.eq] at h0
      exact hz₀0 h0
    have hins_mem : insert (e₀, f₀) S ∈ ℱ := by
      refine ⟨fun p hp ↦ hp.elim (fun h ↦ h ▸ hgood₀) (hS_good p), ?_⟩
      intro p hp q' hq' hne
      rcases hp with rfl | hpS <;> rcases hq' with rfl | hqS
      · exact (hne rfl).elim
      · rw [hce₀]; exact hz₀_orth q' hqS
      · rw [hce₀, hz₀.mul_comm (cSupp M p.1)]; exact hz₀_orth p hpS
      · exact hS_pw hpS hqS hne
    exact hnotMem (hS_max hins_mem (Set.subset_insert _ _) (Set.mem_insert _ _))
  rw [hZ1] at hcP₁ hcQ
  have hc1P₁ : cSupp M (1 - P₁) = 1 := by
    have hle : StarProjection.ProjLe 1 (cSupp M (1 - P₁)) := by
      have h := cSupp_mono_projLe M hQ hP₁.one_sub hQ_le
      rwa [hcQ] at h
    exact (StarProjection.projLe_one_right (cSupp M (1 - P₁))).antisymm
      (isCentralStarProjection_cSupp M (1 - P₁)).isStarProjection (.one M) hle
  refine ⟨P₁, hP₁,
    fun h0 ↦ one_ne_zero (α := M) (by rw [← hcP₁, (cSupp_eq_zero_iff M P₁).mpr h0]),
    fun h0 ↦ one_ne_zero (α := M) (by rw [← hc1P₁, (cSupp_eq_zero_iff M (1 - P₁)).mpr h0]),
    fun x hx ↦ eq_zero_of_cSupp_eq_one_of_forall_mul_mul_eq_zero hP₁ hcP₁ hx,
    fun x hx ↦ eq_zero_of_cSupp_eq_one_of_forall_mul_mul_eq_zero hP₁.one_sub hc1P₁ hx⟩

/-! ### 3. Factorial Primality and Nontrivial Projections in Non-Scalar Algebras -/

/-- Every nontrivial factor von Neumann algebra $M$ is a prime ring. -/
theorem IsFactor.isPrimeRing {M : VonNeumannAlgebra H} [Nontrivial M]
    (hM : M.IsFactor) : IsPrimeRing M := by
  rw [isPrimeRing_iff_forall_mul_mul_eq_zero]
  refine ⟨inferInstance, fun a b hab ↦ ?_⟩
  rcases eq_zero_or_eq_one_of_isFactor hM (isCentralStarProjection_cSupp M b) with hb0 | hb1
  · right; exact (cSupp_eq_zero_iff M b).mp hb0
  · left
    have ha0 := mul_cSupp_eq_zero_of_forall_mul_mul_eq_zero M hab
    rwa [hb1, mul_one] at ha0

/-- Every concrete von Neumann algebra $M \ne \bot$ strictly larger than the scalar algebra
contains a nontrivial $*$-projection $P_1 \in M$ ($P_1 \ne 0$ and $1 - P_1 \ne 0$). -/
theorem exists_nontrivial_isStarProjection_of_ne_bot {M : VonNeumannAlgebra H} (hne : M ≠ ⊥) :
    ∃ P₁ : M, IsStarProjection P₁ ∧ P₁ ≠ 0 ∧ 1 - P₁ ≠ 0 := by
  by_contra! hno
  refine hne (eq_bot_iff.mpr fun u hu ↦ ?_)
  by_cases hsub : Subsingleton (H →L[ℂ] H)
  · rw [hsub.elim u 0]; exact zero_mem _
  · have : Nontrivial (H →L[ℂ] H) := not_subsingleton_iff_nontrivial.mp hsub
    have hsa_bot : ∀ a : H →L[ℂ] H, a ∈ M → IsSelfAdjoint a → a ∈ (⊥ : VonNeumannAlgebra H) :=
      fun a haM hasa ↦ by
        have : IsStarNormal a := ⟨by rw [hasa.star_eq]⟩
        obtain ⟨c₀, hc₀⟩ := spectrum.nonempty a
        have hspec_eq : ∀ z : spectrum ℂ a, (z : ℂ) = c₀ := fun z ↦ by
          by_contra hzne
          have hne_sub : z ≠ ⟨c₀, hc₀⟩ := fun h ↦ hzne (congrArg Subtype.val h)
          obtain ⟨U, V, hU, hV, hzU, hcV, hdisj⟩ := t2_separation hne_sub
          let EU := a.spectralPVM.proj U hU.measurableSet
          let EV := a.spectralPVM.proj V hV.measurableSet
          have hEU_ne : EU ≠ 0 := a.spectralPVM_proj_ne_zero hU ⟨z, hzU⟩
          have hEV_ne : EV ≠ 0 := a.spectralPVM_proj_ne_zero hV ⟨⟨c₀, hc₀⟩, hcV⟩
          let P₁ : M := ⟨EU, spectralPVM_proj_mem haM U hU.measurableSet⟩
          have hP₁ : IsStarProjection P₁ :=
            isStarProjection_coe_iff.mp (a.spectralPVM.isStarProjection_proj U hU.measurableSet)
          have hP₁0 : P₁ ≠ 0 := fun h0 ↦ hEU_ne (congrArg Subtype.val h0)
          have h1P₁0 : 1 - P₁ = 0 := hno P₁ hP₁ hP₁0
          have hEU1 : EU = 1 := congrArg Subtype.val (sub_eq_zero.mp h1P₁0).symm
          have hprod : EU * EV = 0 := by
            rw [a.spectralPVM.proj_inter U V hU.measurableSet hV.measurableSet,
              a.spectralPVM.proj_congr hdisj.inter_eq
                (hU.measurableSet.inter hV.measurableSet) MeasurableSet.empty,
              a.spectralPVM.proj_empty]
          rw [hEU1, one_mul] at hprod
          exact hEV_ne hprod
        have hid_eq : ((ContinuousMap.id ℂ).restrict (spectrum ℂ a)) =
            algebraMap ℂ C(spectrum ℂ a, ℂ) c₀ := by
          ext z; exact hspec_eq z
        have ha_eq : a = algebraMap ℂ (H →L[ℂ] H) c₀ := by
          calc a = cfcHom (R := ℂ) (a := a) ‹_›
                ((ContinuousMap.id ℂ).restrict (spectrum ℂ a)) :=
                (cfcHom_id (R := ℂ) (a := a) ‹_›).symm
            _ = cfcHom (R := ℂ) (a := a) ‹_› (algebraMap ℂ C(spectrum ℂ a, ℂ) c₀) := by
                rw [hid_eq]
            _ = algebraMap ℂ (H →L[ℂ] H) c₀ := AlgHomClass.commutes _ c₀
        exact mem_bot.mpr ⟨c₀, ha_eq.symm⟩
    obtain ⟨hu₁, hu₂, hu_eq⟩ := selfAdjoint_decomp u
    have h₁ : u + star u ∈ (⊥ : VonNeumannAlgebra H) :=
      hsa_bot _ (add_mem hu (star_mem hu)) hu₁
    have h₂ : Complex.I • (u - star u) ∈ (⊥ : VonNeumannAlgebra H) :=
      hsa_bot _ (SMulMemClass.smul_mem Complex.I (sub_mem hu (star_mem hu))) hu₂
    rw [← hu_eq]
    exact SMulMemClass.smul_mem (2⁻¹ : ℂ) (sub_mem h₁ (SMulMemClass.smul_mem Complex.I h₂))

end MiersSeparation

end VonNeumannAlgebra

end Papers.arxiv_2108_00025

module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anil Kumar Karn,
"Absolute compatibility and poincaré sphere", arXiv:2110.13108 (v1),
https://arxiv.org/abs/2110.13108. Original paper copyright (c) 2021 Anil Kumar Karn,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorAlgebraClassification.CartanSubalgebra
public import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating
public import Papers.arxiv_2110_13108.Basic

import TauCeti.Analysis.InnerProductSpace.InvariantSubspace

/-!
# Von Neumann Projection-Lattice Operations $s(a)$, $n(a)$, and $r(a)$

This module develops abelian generation criteria on the shared `VonNeumannAlgebra.IsAbelian`
carrier together with projection-lattice suprema and infima in $\mathcal{P}(\mathcal{M})$ and the
canonical projections $s(a)$ (`supportBelowProj`), $n(a)$ (`nullProj`), and $r(a)$ (`opRangeProj`)
of an operator $a$ in a concrete von Neumann algebra $\mathcal{M}$.

## Main declarations

- `isAbelian_adjoin_of_pairwise_commute`, `jordanProd_mem_vonNeumannAlgebra`.
- `projSup`, `projInf`.
- `supportBelowProj`, `nullProj`, `opRangeProj`,
  `opRangeProj_eq_projInf_norm_smul`,
  `opRangeProj_eq_starProjection_range`,
  `opRangeProj_eq_starProjection_ker_orthogonal`,
  `nullProj_eq_one_sub_opRangeProj`,
  `nullProj_eq_starProjection_ker`,
  `supportBelowProj_eq_nullProj_one_sub`,
  `le_one_of_supportBelowProj_eq_zero`.

## Source correspondence

* `main.tex` (`arXiv:2110.13108v1`, Section 1, lines 71–76, and
  Section 2, line 134):
  * Lines 71–76: `projSup`, `projInf`, `supportBelowProj`, `nullProj`, `opRangeProj`,
    `opRangeProj_eq_projInf_norm_smul`, `nullProj_eq_one_sub_opRangeProj`,
    `supportBelowProj_eq_nullProj_one_sub`, `le_one_of_supportBelowProj_eq_zero`.
  * Line 134: `isAbelian_adjoin_of_pairwise_commute`.

## Formalization notes

None.
-/

public section

open scoped InnerProductSpace ComplexOrder NNReal Pointwise

namespace Papers.arxiv_2110_13108

open CStarAlgebra VonNeumannAlgebra

section AbelianGeneration

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If a $*$-closed set $s \subseteq \mathcal{B}(H)$ consists of pairwise commuting operators, then
`VonNeumannAlgebra.adjoin s` is abelian (`VonNeumannAlgebra.IsAbelian`). -/
theorem isAbelian_adjoin_of_pairwise_commute {s : Set (H →L[ℂ] H)} (hstar : star s ⊆ s)
    (hcomm : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x) : (VonNeumannAlgebra.adjoin s).IsAbelian := by
  rw [VonNeumannAlgebra.isAbelian_iff, adjoin_le_iff]; intro x hx
  rw [coe_commutant_adjoin, Set.union_eq_left.mpr hstar]
  exact fun y hy ↦ (hcomm x hx y hy).symm

/-- A von Neumann subalgebra of an abelian von Neumann algebra is abelian. -/
theorem isAbelian_mono {M N : VonNeumannAlgebra H} (hN : N.IsAbelian) (hMN : M ≤ N) :
    M.IsAbelian := by
  rw [VonNeumannAlgebra.isAbelian_iff]
  intro x hx
  rw [mem_commutant_iff]
  intro y hy
  exact hN.comm (hMN hy) (hMN hx)

/-- Every von Neumann algebra is closed under the Jordan product `jordanProd`. -/
theorem jordanProd_mem_vonNeumannAlgebra {M : VonNeumannAlgebra H} {a b : H →L[ℂ] H}
    (ha : a ∈ M) (hb : b ∈ M) : jordanProd a b ∈ M := by
  rw [jordanProd_def, ← Complex.coe_smul]
  exact Subalgebra.smul_mem M.toSubalgebra (add_mem (mul_mem ha hb) (mul_mem hb ha)) _

end AbelianGeneration

section Projections

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma starProjection_mem_of_commutant_invt {M : VonNeumannAlgebra H}
    {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    (hinv : ∀ t ∈ M.commutant, ∀ v ∈ K, t v ∈ K) : K.starProjection ∈ M := by
  rw [← M.commutant_commutant, mem_commutant_iff]; intro t ht
  exact (Submodule.isReducing_coe_iff_commute_starProjection.mp
    (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr
      ⟨(Module.End.mem_invtSubmodule _).mpr (hinv t ht), by
        rw [← ContinuousLinearMap.star_eq_adjoint]
        exact (Module.End.mem_invtSubmodule _).mpr (hinv (star t) (star_mem ht))⟩)).symm.eq

/-- For a $*$-projection $p \in \mathcal{B}(H)$, $(\ker p)^\perp = \mathrm{ran}\,p$. -/
theorem ker_orthogonal_eq_range_of_isStarProjection {p : H →L[ℂ] H}
    (hp : IsStarProjection p) : p.kerᗮ = LinearMap.range (p : H →ₗ[ℂ] H) := by
  obtain ⟨_, hp_eq⟩ := isStarProjection_iff_eq_starProjection_range.mp hp
  have hker : p.ker = p.rangeᗮ :=
    (congrArg (fun q : H →L[ℂ] H ↦ LinearMap.ker (q : H →ₗ[ℂ] H)) hp_eq).trans
      (Submodule.ker_starProjection p.range)
  rw [hker, Submodule.orthogonal_orthogonal]

/-- Supremum $\sup \{p \in \mathcal{P}(\mathcal{M}) : p \in S\}$ in $\mathcal{P}(\mathcal{M})$. -/
noncomputable def projSup (M : VonNeumannAlgebra H) (S : Set (H →L[ℂ] H)) : H →L[ℂ] H :=
  (⨆ p ∈ S ∩ {q : H →L[ℂ] H | q ∈ M ∧ IsStarProjection q},
    LinearMap.range (p : H →ₗ[ℂ] H)).topologicalClosure.starProjection

/-- Definitional unfolding of `projSup`. -/
theorem projSup_def (M : VonNeumannAlgebra H) (S : Set (H →L[ℂ] H)) :
    projSup M S = (⨆ p ∈ S ∩ {q : H →L[ℂ] H | q ∈ M ∧ IsStarProjection q},
      LinearMap.range (p : H →ₗ[ℂ] H)).topologicalClosure.starProjection := by rfl

/-- Infimum $\inf \{p \in \mathcal{P}(\mathcal{M}) : p \in S\}$ in $\mathcal{P}(\mathcal{M})$. -/
noncomputable def projInf (M : VonNeumannAlgebra H) (S : Set (H →L[ℂ] H)) : H →L[ℂ] H :=
  1 - projSup M ((fun p : H →L[ℂ] H ↦ 1 - p) '' S)

/-- Definitional unfolding of `projInf`. -/
theorem projInf_def (M : VonNeumannAlgebra H) (S : Set (H →L[ℂ] H)) :
    projInf M S = 1 - projSup M ((fun p : H →L[ℂ] H ↦ 1 - p) '' S) := by rfl

/-- `projSup M S` is a $*$-projection. -/
@[simp] theorem isStarProjection_projSup (M : VonNeumannAlgebra H) (S : Set (H →L[ℂ] H)) :
    IsStarProjection (projSup M S) := isStarProjection_starProjection

/-- For every subset $S$, `projSup M S` belongs to $\mathcal{M}$. -/
theorem projSup_mem (M : VonNeumannAlgebra H) (S : Set (H →L[ℂ] H)) : projSup M S ∈ M := by
  let W : Submodule ℂ H :=
    ⨆ p ∈ S ∩ {q : H →L[ℂ] H | q ∈ M ∧ IsStarProjection q}, LinearMap.range (p : H →ₗ[ℂ] H)
  refine starProjection_mem_of_commutant_invt fun t ht ↦ ?_
  have hmap : W ≤ W.topologicalClosure.comap (t : H →ₗ[ℂ] H) := by
    refine iSup₂_le fun p hp ↦ ?_
    rintro _ ⟨v, rfl⟩
    have htv : t (p v) = p (t v) := by
      simpa only [mul_apply_eq_comp] using
        (DFunLike.congr_fun (mem_commutant_iff.mp ht p hp.2.1) v).symm
    change t (p v) ∈ W.topologicalClosure; rw [htv]
    exact W.le_topologicalClosure
      (Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem hp ⟨t v, rfl⟩))
  exact fun v hv ↦ W.topologicalClosure_minimal hmap
    (W.isClosed_topologicalClosure.preimage t.continuous) hv

/-- Every $*$-projection $p \in S \cap \mathcal{M}$ lies below `projSup M S`. -/
theorem le_projSup {M : VonNeumannAlgebra H} {S : Set (H →L[ℂ] H)} {p : H →L[ℂ] H}
    (hpS : p ∈ S) (hpM : p ∈ M) (hp : IsStarProjection p) : p ≤ projSup M S := by
  obtain ⟨_, hp_eq⟩ := isStarProjection_iff_eq_starProjection_range.mp hp
  rw [hp_eq, projSup_def, Submodule.starProjection_le_starProjection_iff]
  refine le_trans ?_ (Submodule.le_topologicalClosure _)
  exact le_iSup₂ (f := fun q (_ : q ∈ S ∩ {q | q ∈ M ∧ IsStarProjection q}) ↦
    LinearMap.range (q : H →ₗ[ℂ] H)) p ⟨hpS, hpM, hp⟩

/-- Least-upper-bound universal property of `projSup M S` among $*$-projections. -/
theorem projSup_le {M : VonNeumannAlgebra H} {S : Set (H →L[ℂ] H)} {q : H →L[ℂ] H}
    (hq : IsStarProjection q) (h : ∀ p ∈ S, p ∈ M → IsStarProjection p → p ≤ q) :
    projSup M S ≤ q := by
  obtain ⟨_, hq_eq⟩ := isStarProjection_iff_eq_starProjection_range.mp hq
  have hq_cl : IsClosed (q.range : Set H) := by
    rw [← ker_orthogonal_eq_range_of_isStarProjection hq]; exact Submodule.isClosed_orthogonal _
  rw [hq_eq, projSup_def, Submodule.starProjection_le_starProjection_iff]
  refine Submodule.topologicalClosure_minimal _ (iSup₂_le fun p hp ↦ ?_) hq_cl
  obtain ⟨_, hp_eq⟩ := isStarProjection_iff_eq_starProjection_range.mp hp.2.2
  have hpq : p ≤ q := h p hp.1 hp.2.1 hp.2.2
  rwa [hp_eq, hq_eq, Submodule.starProjection_le_starProjection_iff] at hpq

/-- `projSup M S = 0` iff every $*$-projection in $S \cap \mathcal{M}$ vanishes. -/
@[simp] theorem projSup_eq_zero_iff {M : VonNeumannAlgebra H} {S : Set (H →L[ℂ] H)} :
    projSup M S = 0 ↔ ∀ p ∈ S, p ∈ M → IsStarProjection p → p = 0 :=
  ⟨fun h0 _ hpS hpM hp ↦ le_antisymm (h0 ▸ le_projSup hpS hpM hp) hp.nonneg,
    fun h ↦ le_antisymm (projSup_le (.zero _) fun p hpS hpM hp ↦ (h p hpS hpM hp).le)
      (isStarProjection_projSup M S).nonneg⟩

/-- `projInf M S` is a $*$-projection. -/
@[simp] theorem isStarProjection_projInf (M : VonNeumannAlgebra H) (S : Set (H →L[ℂ] H)) :
    IsStarProjection (projInf M S) := (isStarProjection_projSup M _).one_sub

/-- For every subset $S$, `projInf M S` belongs to $\mathcal{M}$. -/
theorem projInf_mem (M : VonNeumannAlgebra H) (S : Set (H →L[ℂ] H)) : projInf M S ∈ M :=
  sub_mem (one_mem M) (projSup_mem M _)

/-- `projInf M S` lies below every $*$-projection $p \in S \cap \mathcal{M}$. -/
theorem projInf_le {M : VonNeumannAlgebra H} {S : Set (H →L[ℂ] H)} {p : H →L[ℂ] H}
    (hpS : p ∈ S) (hpM : p ∈ M) (hp : IsStarProjection p) : projInf M S ≤ p :=
  sub_le_comm.mp (le_projSup ⟨p, hpS, rfl⟩ (sub_mem (one_mem M) hpM) hp.one_sub)

/-- Greatest-lower-bound universal property of `projInf M S` among $*$-projections. -/
theorem le_projInf {M : VonNeumannAlgebra H} {S : Set (H →L[ℂ] H)} {q : H →L[ℂ] H}
    (hq : IsStarProjection q) (h : ∀ p ∈ S, p ∈ M → IsStarProjection p → q ≤ p) :
    q ≤ projInf M S := by
  rw [projInf_def, le_sub_comm]; refine projSup_le hq.one_sub ?_
  rintro _ ⟨p, hpS, rfl⟩ hp1M hp1
  exact sub_le_sub_left (h p hpS (by simpa only [sub_sub_cancel] using sub_mem (one_mem M) hp1M)
    (by simpa only [sub_sub_cancel] using hp1.one_sub)) 1

/-- `projInf M S = 1` iff every $*$-projection in $S \cap \mathcal{M}$ equals $1$. -/
@[simp] theorem projInf_eq_one_iff {M : VonNeumannAlgebra H} {S : Set (H →L[ℂ] H)} :
    projInf M S = 1 ↔ ∀ p ∈ S, p ∈ M → IsStarProjection p → p = 1 := by
  rw [projInf_def, sub_eq_self, projSup_eq_zero_iff]
  refine ⟨fun h p hpS hpM hp ↦ (sub_eq_zero.mp
    (h (1 - p) ⟨p, hpS, rfl⟩ (sub_mem (one_mem M) hpM) hp.one_sub)).symm, ?_⟩
  rintro h _ ⟨p, hpS, rfl⟩ hp1M hp1
  dsimp only
  rw [h p hpS (by simpa only [sub_sub_cancel] using sub_mem (one_mem M) hp1M)
    (by simpa only [sub_sub_cancel] using hp1.one_sub), sub_self]

/-- The **support-below projection** $s(a) = \sup \{p \in \mathcal{P}(\mathcal{M}) : p \le a\}$. -/
noncomputable def supportBelowProj (M : VonNeumannAlgebra H) (a : H →L[ℂ] H) : H →L[ℂ] H :=
  projSup M {p | p ≤ a}

/-- Definitional unfolding of `supportBelowProj`. -/
theorem supportBelowProj_def (M : VonNeumannAlgebra H) (a : H →L[ℂ] H) :
    supportBelowProj M a = projSup M {p | p ≤ a} := by rfl

/-- The **null projection** $n(a) = \sup \{p \in \mathcal{P}(\mathcal{M}) : p a = 0\}$. -/
noncomputable def nullProj (M : VonNeumannAlgebra H) (a : H →L[ℂ] H) : H →L[ℂ] H :=
  projSup M {p | p * a = 0}

/-- Definitional unfolding of `nullProj`. -/
theorem nullProj_def (M : VonNeumannAlgebra H) (a : H →L[ℂ] H) :
    nullProj M a = projSup M {p | p * a = 0} := by rfl

/-- The **range projection** $r(a) = \inf \{p \in \mathcal{P}(\mathcal{M}) : a p = a\}$. -/
noncomputable def opRangeProj (M : VonNeumannAlgebra H) (a : H →L[ℂ] H) : H →L[ℂ] H :=
  projInf M {p | a * p = a}

/-- Definitional unfolding of `opRangeProj`. -/
theorem opRangeProj_def (M : VonNeumannAlgebra H) (a : H →L[ℂ] H) :
    opRangeProj M a = projInf M {p | a * p = a} := by rfl

/-- `supportBelowProj M a` is a $*$-projection. -/
@[simp] theorem isStarProjection_supportBelowProj (M : VonNeumannAlgebra H) (a : H →L[ℂ] H) :
    IsStarProjection (supportBelowProj M a) := isStarProjection_projSup M _

/-- `supportBelowProj M a` belongs to $\mathcal{M}$. -/
theorem supportBelowProj_mem (M : VonNeumannAlgebra H) (a : H →L[ℂ] H) :
    supportBelowProj M a ∈ M := projSup_mem M _

/-- `nullProj M a` is a $*$-projection. -/
@[simp] theorem isStarProjection_nullProj (M : VonNeumannAlgebra H) (a : H →L[ℂ] H) :
    IsStarProjection (nullProj M a) := isStarProjection_projSup M _

/-- `nullProj M a` belongs to $\mathcal{M}$. -/
theorem nullProj_mem (M : VonNeumannAlgebra H) (a : H →L[ℂ] H) :
    nullProj M a ∈ M := projSup_mem M _

/-- `opRangeProj M a` is a $*$-projection. -/
@[simp] theorem isStarProjection_opRangeProj (M : VonNeumannAlgebra H) (a : H →L[ℂ] H) :
    IsStarProjection (opRangeProj M a) := isStarProjection_projInf M _

/-- `opRangeProj M a` belongs to $\mathcal{M}$. -/
theorem opRangeProj_mem (M : VonNeumannAlgebra H) (a : H →L[ℂ] H) :
    opRangeProj M a ∈ M := projInf_mem M _

/-- Vanishing characterization of `supportBelowProj M a`. -/
@[simp] theorem supportBelowProj_eq_zero_iff {M : VonNeumannAlgebra H} {a : H →L[ℂ] H} :
    supportBelowProj M a = 0 ↔ ∀ p ∈ M, IsStarProjection p → p ≤ a → p = 0 := by
  rw [supportBelowProj_def, projSup_eq_zero_iff]
  exact ⟨fun h p hpM hp hle ↦ h p hle hpM hp, fun h p hle hpM hp ↦ h p hpM hp hle⟩

/-- Vanishing characterization of `nullProj M a`. -/
@[simp] theorem nullProj_eq_zero_iff {M : VonNeumannAlgebra H} {a : H →L[ℂ] H} :
    nullProj M a = 0 ↔ ∀ p ∈ M, IsStarProjection p → p * a = 0 → p = 0 := by
  rw [nullProj_def, projSup_eq_zero_iff]
  exact ⟨fun h p hpM hp h0 ↦ h p h0 hpM hp, fun h p h0 hpM hp ↦ h p hpM hp h0⟩

/-- Order-theoretic formula $r(a) = \inf \{p \in \mathcal{P}(\mathcal{M}) : a \le \|a\| p\}$
for $0 \le a$. -/
theorem opRangeProj_eq_projInf_norm_smul {M : VonNeumannAlgebra H} {a : H →L[ℂ] H}
    (ha0 : 0 ≤ a) : opRangeProj M a = projInf M {p | a ≤ ‖a‖ • p} := by
  have hset : ∀ p : H →L[ℂ] H, IsStarProjection p → (a * p = a ↔ a ≤ ‖a‖ • p) := fun p hp ↦ by
    refine ⟨fun hap ↦ ?_, fun hle ↦ ?_⟩
    · have ha1p : a * (1 - p) = 0 := by rw [mul_sub, mul_one, hap, sub_self]
      have h1pa : (1 - p) * a = 0 := by
        simpa only [star_mul, ha0.isSelfAdjoint.star_eq, hp.one_sub.isSelfAdjoint.star_eq,
          star_zero] using congrArg star ha1p
      have hpa : p * a = a := (sub_eq_zero.mp (by rwa [sub_mul, one_mul] at h1pa)).symm
      have hconj : star p * a * p ≤ ‖a‖ • (star p * p) := by
        rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive,
          ContinuousLinearMap.isPositive_def']
        refine ⟨IsSelfAdjoint.sub (IsSelfAdjoint.smul (star_trivial ‖a‖)
          (.star_mul_self p)) (by rw [IsSelfAdjoint, star_mul, star_mul, star_star,
            ha0.isSelfAdjoint.star_eq, mul_assoc]), fun v ↦ ?_⟩
        have hre_smul : RCLike.re ⟪(‖a‖ • (star p * p)) v, v⟫_ℂ = ‖a‖ * ‖p v‖ ^ 2 := by
          rw [smul_apply, mul_apply_eq_comp, ← IsScalarTower.algebraMap_smul ℂ ‖a‖,
            inner_smul_left, Complex.coe_algebraMap,
            Complex.conj_ofReal, ← ContinuousLinearMap.adjoint_inner_right,
            ← ContinuousLinearMap.star_eq_adjoint, star_star, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
          simp only [Complex.coe_algebraMap, RCLike.mul_re, RCLike.re_to_complex, Complex.ofReal_re,
            RCLike.im_to_complex, Complex.ofReal_im, zero_mul, sub_zero, mul_eq_mul_left_iff,
            norm_eq_zero]
          left; norm_cast
        have hre_a : RCLike.re ⟪(star p * a * p) v, v⟫_ℂ = RCLike.re ⟪a (p v), p v⟫_ℂ := by
          rw [mul_apply_eq_comp, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right,
            ← ContinuousLinearMap.star_eq_adjoint, star_star]
        rw [ContinuousLinearMap.reApplyInnerSelf, sub_apply, inner_sub_left, map_sub,
          hre_smul, hre_a]
        have hinner : RCLike.re ⟪a (p v), p v⟫_ℂ ≤ ‖a‖ * ‖p v‖ ^ 2 := by
          calc RCLike.re ⟪a (p v), p v⟫_ℂ ≤ ‖⟪a (p v), p v⟫_ℂ‖ := Complex.re_le_norm _
            _ ≤ ‖a (p v)‖ * ‖p v‖ := norm_inner_le_norm _ _
            _ ≤ (‖a‖ * ‖p v‖) * ‖p v‖ :=
                mul_le_mul_of_nonneg_right (a.le_opNorm _) (norm_nonneg _)
            _ = ‖a‖ * ‖p v‖ ^ 2 := by ring
        linarith
      calc a = star p * a * p := by rw [hp.isSelfAdjoint.star_eq, hpa, hap]
        _ ≤ ‖a‖ • (star p * p) := hconj
        _ = ‖a‖ • p := by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
    · by_cases hnorm : ‖a‖ = 0
      · rw [norm_eq_zero.mp hnorm, zero_mul]
      · have hpos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg a) (Ne.symm hnorm)
        have hinv_le : ‖a‖⁻¹ • a ≤ p := by
          have h1 := smul_le_smul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
          rwa [smul_smul, inv_mul_cancel₀ hnorm, one_smul] at h1
        have hmul := (hp.mul_right_and_mul_left_of_nonneg_of_le
          (smul_nonneg (inv_nonneg.mpr hpos.le) ha0) hinv_le).1
        simpa [smul_mul_assoc, smul_smul, mul_inv_cancel₀ hnorm] using congrArg (‖a‖ • ·) hmul
  exact le_antisymm
    (le_projInf (isStarProjection_opRangeProj M a) fun p hpS hpM hp ↦
      projInf_le ((hset p hp).mpr hpS) hpM hp)
    (le_projInf (isStarProjection_projInf M _) fun p hpS hpM hp ↦
      projInf_le ((hset p hp).mp hpS) hpM hp)

/-- Spatial identification $r(a) = P_{\overline{\mathrm{ran}\,a}}$ for self-adjoint $a \in M$. -/
theorem opRangeProj_eq_starProjection_range {M : VonNeumannAlgebra H} {a : H →L[ℂ] H}
    (ha : a ∈ M) (ha_sa : IsSelfAdjoint a) :
    opRangeProj M a = a.range.topologicalClosure.starProjection := by
  let q := a.range.topologicalClosure.starProjection
  have hqM : q ∈ M := M.starProjection_topologicalClosure_range_mem ha
  have hq : IsStarProjection q := isStarProjection_starProjection
  have hqa : q * a = a := ContinuousLinearMap.ext fun v ↦ by
    rw [mul_apply_eq_comp]
    exact Submodule.starProjection_eq_self_iff.mpr
      (a.range.le_topologicalClosure (LinearMap.mem_range_self (a : H →ₗ[ℂ] H) v))
  have haq : a * q = a := by
    simpa only [star_mul, ha_sa.star_eq, hq.isSelfAdjoint.star_eq] using congrArg star hqa
  refine le_antisymm (projInf_le haq hqM hq) (le_projInf hq fun p hap hpM hp ↦ ?_)
  obtain ⟨_, hp_eq⟩ := isStarProjection_iff_eq_starProjection_range.mp hp
  have hp_cl : IsClosed (p.range : Set H) := by
    rw [← ker_orthogonal_eq_range_of_isStarProjection hp]; exact Submodule.isClosed_orthogonal _
  have hpa : p * a = a := by
    simpa only [star_mul, ha_sa.star_eq, hp.isSelfAdjoint.star_eq] using congrArg star hap
  have hran : a.range ≤ p.range := by
    rintro _ ⟨v, rfl⟩
    refine ⟨a v, ?_⟩
    have hv := DFunLike.congr_fun hpa v
    rw [mul_apply_eq_comp] at hv
    exact hv
  rw [hp_eq, Submodule.starProjection_le_starProjection_iff]
  exact a.range.topologicalClosure_minimal hran hp_cl

/-- Kernel-orthogonal identification $r(a) = P_{(\ker a)^\perp}$ for self-adjoint $a \in M$. -/
theorem opRangeProj_eq_starProjection_ker_orthogonal {M : VonNeumannAlgebra H} {a : H →L[ℂ] H}
    (ha : a ∈ M) (ha_sa : IsSelfAdjoint a) : opRangeProj M a = a.kerᗮ.starProjection := by
  rw [opRangeProj_eq_starProjection_range ha ha_sa]
  apply Submodule.starProjection_inj.mpr
  rw [a.orthogonal_ker, ← ContinuousLinearMap.star_eq_adjoint, ha_sa.star_eq]

/-- Duality $n(a) = 1 - r(a)$ for any self-adjoint operator $a$. -/
theorem nullProj_eq_one_sub_opRangeProj {M : VonNeumannAlgebra H} {a : H →L[ℂ] H}
    (ha_sa : IsSelfAdjoint a) : nullProj M a = 1 - opRangeProj M a := by
  rw [opRangeProj_def, projInf_def, sub_sub_cancel]
  have hset : ∀ q : H →L[ℂ] H, IsStarProjection q →
      (q ∈ {p | p * a = 0} ↔ q ∈ (fun p : H →L[ℂ] H ↦ 1 - p) '' {p | a * p = a}) := fun q hq ↦ by
    refine ⟨fun hqa ↦ ⟨1 - q, ?_, sub_sub_cancel 1 q⟩, ?_⟩
    · have haq : a * q = 0 := by
        simpa only [star_mul, ha_sa.star_eq, hq.isSelfAdjoint.star_eq, star_zero]
          using congrArg star hqa
      change a * (1 - q) = a; rw [mul_sub, mul_one, haq, sub_zero]
    · rintro ⟨p, hap, rfl⟩
      have hp : IsStarProjection p := by simpa only [sub_sub_cancel] using hq.one_sub
      have hpa : p * a = a := by
        simpa only [star_mul, ha_sa.star_eq, hp.isSelfAdjoint.star_eq] using congrArg star hap
      change (1 - p) * a = 0; rw [sub_mul, one_mul, hpa, sub_self]
  exact le_antisymm
    (projSup_le (isStarProjection_projSup M _) fun q hqS hqM hq ↦
      le_projSup ((hset q hq).mp hqS) hqM hq)
    (projSup_le (isStarProjection_nullProj M a) fun q hqS hqM hq ↦
      le_projSup ((hset q hq).mpr hqS) hqM hq)

/-- Spatial identification $n(a) = P_{\ker a}$ for self-adjoint $a \in M$. -/
theorem nullProj_eq_starProjection_ker {M : VonNeumannAlgebra H} {a : H →L[ℂ] H}
    (ha : a ∈ M) (ha_sa : IsSelfAdjoint a) : nullProj M a = a.ker.starProjection := by
  have : a.ker.HasOrthogonalProjection :=
    have : CompleteSpace a.ker := a.isClosed_ker.completeSpace_coe; inferInstance
  rw [nullProj_eq_one_sub_opRangeProj ha_sa, opRangeProj_eq_starProjection_ker_orthogonal ha ha_sa,
    ← Submodule.starProjection_orthogonal']
  exact Submodule.starProjection_inj.mpr (Submodule.orthogonal_orthogonal _)

/-- For $0 \le a \le 1$, $s(a) = n(1 - a)$. -/
theorem supportBelowProj_eq_nullProj_one_sub {M : VonNeumannAlgebra H} {a : H →L[ℂ] H}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : supportBelowProj M a = nullProj M (1 - a) := by
  have h1a_nn : 0 ≤ 1 - a := sub_nonneg.mpr ha1
  have hset : ∀ p : H →L[ℂ] H, IsStarProjection p → (p ≤ a ↔ p * (1 - a) = 0) := fun p hp ↦ by
    refine ⟨fun hpa ↦ ?_, fun hp0 ↦ ?_⟩
    · have hmul := (hp.one_sub.mul_right_and_mul_left_of_nonneg_of_le h1a_nn
        (sub_le_sub_left hpa 1)).2
      have hp1p : p * (1 - p) = 0 := by
        rw [mul_sub, mul_one, hp.isIdempotentElem.eq, sub_self]
      calc p * (1 - a) = p * ((1 - p) * (1 - a)) := by rw [hmul]
        _ = (p * (1 - p)) * (1 - a) := by rw [mul_assoc]
        _ = 0 := by rw [hp1p, zero_mul]
    · have h0p : (1 - a) * p = 0 := by
        simpa only [star_mul, h1a_nn.isSelfAdjoint.star_eq, hp.isSelfAdjoint.star_eq, star_zero]
          using congrArg star hp0
      have hap : a * p = p := (sub_eq_zero.mp (by rwa [sub_mul, one_mul] at h0p)).symm
      have hpa : p * a = p := (sub_eq_zero.mp (by rwa [mul_sub, mul_one] at hp0)).symm
      have h1p_nn : 0 ≤ (1 - p) * a * (1 - p) := by
        rw [ContinuousLinearMap.nonneg_iff_isPositive]
        have h' := (ContinuousLinearMap.nonneg_iff_isPositive.mp ha0).conj_adjoint (1 - p)
        rwa [← ContinuousLinearMap.star_eq_adjoint, hp.one_sub.isSelfAdjoint.star_eq,
          ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def] at h'
      have hdiff : a - p = (1 - p) * a * (1 - p) := by
        noncomm_ring [hp.isIdempotentElem.eq, hap, hpa]
      exact sub_nonneg.mp (hdiff ▸ h1p_nn)
  exact le_antisymm
    (projSup_le (isStarProjection_nullProj M _) fun p hpS hpM hp ↦
      le_projSup ((hset p hp).mp hpS) hpM hp)
    (projSup_le (isStarProjection_supportBelowProj M a) fun p hpS hpM hp ↦
      le_projSup ((hset p hp).mpr hpS) hpM hp)

/-- If $a \in \mathcal{M}$ is positive and $s(a) = 0$, then $a \le 1$. -/
theorem le_one_of_supportBelowProj_eq_zero {M : VonNeumannAlgebra H} {a : H →L[ℂ] H}
    (ha : a ∈ M) (ha0 : 0 ≤ a) (hs : supportBelowProj M a = 0) : a ≤ 1 := by
  have ha_sa : IsSelfAdjoint a := ha0.isSelfAdjoint
  let f : ℝ → ℝ := fun t ↦ max (t - 1) 0
  let x : H →L[ℂ] H := cfc f a
  have hx0 : 0 ≤ x := cfc_nonneg fun t _ ↦ le_max_right (t - 1) 0
  let q : H →L[ℂ] H := x.range.topologicalClosure.starProjection
  have hqM : q ∈ M := M.starProjection_topologicalClosure_range_mem (M.cfc_mem f ha)
  have hq : IsStarProjection q := isStarProjection_starProjection
  have h_ineq : 0 ≤ x * (a - 1) * x := by
    have hid : a - 1 = cfc (fun t : ℝ ↦ t - 1) a := by
      rw [cfc_sub (fun t : ℝ ↦ t) (fun _ ↦ (1 : ℝ)) a continuousOn_id continuousOn_const,
        cfc_id' ℝ a ha_sa, cfc_const 1 a ha_sa]; simp
    rw [hid, ← cfc_mul f (fun t : ℝ ↦ t - 1) a, ← cfc_mul _ f a]
    refine cfc_nonneg fun t _ ↦ ?_
    rcases le_total (t - 1) 0 with ht | ht <;> [simp [f, max_eq_right ht];
      exact by dsimp [f]; rw [max_eq_left ht]; positivity]
  have hq_le_a : q ≤ a := by
    have hcomm_ax : Commute a x := (Commute.cfc_real (.refl a) f).symm
    have hinv_a : ∀ v ∈ x.range.topologicalClosure, a v ∈ x.range.topologicalClosure := by
      have hmap : x.range ≤ x.range.topologicalClosure.comap (a : H →ₗ[ℂ] H) := by
        rintro _ ⟨v, rfl⟩
        change a (x v) ∈ x.range.topologicalClosure
        have hcomm_v := (DFunLike.congr_fun hcomm_ax.eq v).symm
        rw [mul_apply_eq_comp, mul_apply_eq_comp] at hcomm_v
        rw [← hcomm_v]
        exact x.range.le_topologicalClosure ⟨a v, rfl⟩
      exact fun v hv ↦ x.range.topologicalClosure_minimal hmap
        (x.range.isClosed_topologicalClosure.preimage a.continuous) hv
    have hcomm_aq : Commute a q :=
      (Submodule.isReducing_coe_iff_commute_starProjection.mp
        (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr
          ⟨(Module.End.mem_invtSubmodule _).mpr hinv_a, by
            rw [← ContinuousLinearMap.star_eq_adjoint, ha_sa.star_eq]
            exact (Module.End.mem_invtSubmodule _).mpr hinv_a⟩)).symm
    have hq_sub_nn : 0 ≤ q * (a - 1) * q := by
      rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
      refine ⟨by rw [IsSelfAdjoint, star_mul, star_mul, star_sub, star_one, ha_sa.star_eq,
        hq.isSelfAdjoint.star_eq, mul_assoc], fun v ↦ ?_⟩
      have hclosed : IsClosed {w : H | (0 : ℂ) ≤ ⟪(a - 1) w, w⟫_ℂ} := by
        have h0c : IsClosed {z : ℂ | (0 : ℂ) ≤ z} := by
          have heq : {z : ℂ | (0 : ℂ) ≤ z} =
              {z : ℂ | z.im = 0} ∩ {z : ℂ | 0 ≤ z.re} := by
            ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Complex.le_def,
              Complex.zero_re, Complex.zero_im]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1.symm⟩⟩
          rw [heq]
          exact (isClosed_eq Complex.continuous_im continuous_const).inter
            (isClosed_le continuous_const Complex.continuous_re)
        exact h0c.preimage ((a - 1).continuous.inner continuous_id)
      have h_on_ran : ∀ w ∈ (x.range : Set H), (0 : ℂ) ≤ ⟪(a - 1) w, w⟫_ℂ := by
        rintro _ ⟨u, rfl⟩
        have hin := (ContinuousLinearMap.nonneg_iff_isPositive.mp h_ineq).inner_nonneg_left u
        rw [mul_apply_eq_comp, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.star_eq_adjoint, hx0.isSelfAdjoint.star_eq] at hin
        exact hin
      have hmem : q v ∈ {w : H | (0 : ℂ) ≤ ⟪(a - 1) w, w⟫_ℂ} :=
        closure_minimal (fun w hw ↦ h_on_ran w hw) hclosed
          (Submodule.starProjection_apply_mem x.range.topologicalClosure v)
      rw [mul_apply_eq_comp, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, hq.isSelfAdjoint.star_eq]
      exact hmem
    have h1q_nn : 0 ≤ (1 - q) * a * (1 - q) := by
      rw [ContinuousLinearMap.nonneg_iff_isPositive]
      have h' := (ContinuousLinearMap.nonneg_iff_isPositive.mp ha0).conj_adjoint (1 - q)
      rwa [← ContinuousLinearMap.star_eq_adjoint, hq.one_sub.isSelfAdjoint.star_eq,
        ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def] at h'
    have hdiff : a - q = q * (a - 1) * q + (1 - q) * a * (1 - q) := by
      have hqa : q * a = a * q := hcomm_aq.symm.eq
      have h1 : q * (a - 1) * q + (1 - q) * a * (1 - q) =
          a - q * a - a * q + 2 • (q * a * q) - q * q := by noncomm_ring
      rw [h1, hq.isIdempotentElem.eq, hqa, mul_assoc a q q, hq.isIdempotentElem.eq, two_nsmul]
      abel
    exact sub_nonneg.mp (hdiff ▸ add_nonneg hq_sub_nn h1q_nn)
  have hq0 : q = 0 := (supportBelowProj_eq_zero_iff.mp hs) q hqM hq hq_le_a
  have hx_zero : x = 0 := ContinuousLinearMap.ext fun v ↦ by
    have hv : q (x v) = x v := Submodule.starProjection_eq_self_iff.mpr
      (x.range.le_topologicalClosure (LinearMap.mem_range_self _ v))
    rwa [hq0, zero_apply, eq_comm] at hv
  rw [CFC.le_one_iff (R := ℝ) a ha_sa]; intro t ht
  have hx_eq : cfc f a = cfc (fun _ : ℝ ↦ (0 : ℝ)) a := by
    rw [cfc_const_zero (R := ℝ) a]; exact hx_zero
  have hft : f t = 0 :=
    (cfc_eq_cfc_iff_eqOn (f := f) (g := fun _ : ℝ ↦ (0 : ℝ)) (a := a)).mp hx_eq ht
  linarith [le_max_left (t - 1) 0, show max (t - 1) 0 ≤ 0 from hft.le]

end Projections

end Papers.arxiv_2110_13108

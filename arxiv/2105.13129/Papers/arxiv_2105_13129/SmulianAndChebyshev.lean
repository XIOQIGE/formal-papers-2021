module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nihal TaŞ, Nihal Özgür, "A New
   Generalization of Rhoades' Condition", arXiv:2105.13129 (v1),
   https://arxiv.org/abs/2105.13129. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13129.Defs
public import TauCeti.Analysis.Normed.Module.DoubleDual
public import TauCeti.Analysis.LocallyConvex.Mazur
public import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian

import Mathlib.Analysis.Normed.Affine.MazurUlam
import TauCeti.Analysis.Normed.Module.Dual.Goldstine
import TauCeti.Analysis.Normed.Operator.Norming
import Mathlib.Tactic

/-!
# Šmulian's Theorem and Chebyshev Center Properties in $S$-Banach Spaces

This module formalizes the topological, dual, and geometric bridge results needed for the fixed
point theorem in Section 3 of Nihal Taş and Nihal Özgür, *A New Generalization of Rhoades'
Condition* (`arXiv:2105.13129v1`):

1. **Equivalence with the canonical Banach norm**: sequential convergence
   (`sConvergesTo_iff_tendsto`), Cauchy sequences (`isSCauchySeq_iff_cauchySeq`), completeness
   (`isSComplete_iff_completeSpace`), closure and closedness (`sClosure_eq_closure`,
   `isSClosed_iff_isClosed`), boundedness (`isSBounded_iff_isBounded`), continuity
   (`sContinuousOn_iff_continuousOn`), and reflexivity of norm-induced $S$-Banach spaces
   (`isReflexiveSBanach_of_normed`).
2. **Šmulian's characterization of reflexivity**: proved for real Banach spaces (`smulian_iff`,
   Lemma 3.1), transferred to $S$-Banach spaces (`sBanach_reflexive_iff`, Lemma 3.2), and extended
   to directed families of nonempty, $S$-closed, $S$-bounded, convex subsets
   (`sInter_directed_nonempty_of_isReflexiveSBanach`).
3. **Metric and Chebyshev geometry**: basic inequalities between $r^s(A)$, $r_u^s(A)$, and
   $\delta^s(A)$, diameter invariance under convex hulls (`sDiam_convexHull`) and $S$-closures
   (`sDiam_sClosure`), convexity and $S$-closedness of radius sublevel sets (`convex_sRadius`,
   `isSClosed_sRadius`), and the repaired Proposition 3.1
   (`sChebyshevCenter_nonempty_isSClosed_convex`).

## Main declarations

- `SNormedSpace.sConvergesTo_iff_tendsto`, `SNormedSpace.isSCauchySeq_iff_cauchySeq`,
  `SNormedSpace.isSComplete_iff_completeSpace`, `SNormedSpace.sClosure_eq_closure`,
  `SNormedSpace.isSClosed_iff_isClosed`, `SNormedSpace.isSBounded_iff_isBounded`,
  `SNormedSpace.sContinuousOn_iff_continuousOn`, `SNormedSpace.isReflexiveSBanach_of_normed`.
- `SNormedSpace.smulian_iff`, `SNormedSpace.sBanach_reflexive_iff`,
  `SNormedSpace.sInter_directed_nonempty_of_isReflexiveSBanach`.
- `SNormedSpace.sDiam_nonneg`, `SNormedSpace.snorm_le_sDiam`, `SNormedSpace.sDiam_le`,
  `SNormedSpace.sDiam_eq_zero_iff_subsingleton`, `SNormedSpace.sRadius_nonneg`,
  `SNormedSpace.snorm_le_sRadius`, `SNormedSpace.sRadius_le`, `SNormedSpace.sRadius_le_sDiam`,
  `SNormedSpace.sChebyshevRadius_nonneg`, `SNormedSpace.sChebyshevRadius_le_sRadius`,
  `SNormedSpace.sChebyshevRadius_le_sDiam`, `SNormedSpace.sDiam_convexHull`,
  `SNormedSpace.sDiam_sClosure`, `SNormedSpace.convex_sRadius`, `SNormedSpace.isSClosed_sRadius`,
  `SNormedSpace.sChebyshevCenter_nonempty_isSClosed_convex`.

## Source correspondence

- `snormedspaces_son.tex` (`arXiv:2105.13129v1`, Section 3):
  - Inequalities `r^s(A) ≤ r_u^s(A) ≤ δ^s(A)` (lines 1006–1008):
    `SNormedSpace.sChebyshevRadius_le_sRadius`, `SNormedSpace.sRadius_le_sDiam`.
  - Proposition 3.1: `SNormedSpace.sChebyshevCenter_nonempty_isSClosed_convex` (with explicit
    $S$-boundedness and subadditive symmetric gauge hypotheses).
  - Lemma 3.1: `SNormedSpace.smulian_iff`.
  - Lemma 3.2: `SNormedSpace.sBanach_reflexive_iff`.
  - Theorem 3.1 (directed net step):
    `SNormedSpace.sInter_directed_nonempty_of_isReflexiveSBanach`.
-/

public section

namespace Papers.arxiv_2105_13129

namespace SNormedSpace

open Filter Set Topology

/-! ### Equivalence Between $S$-Norm Notions and `canonicalNormedAddCommGroup` -/

section CanonicalBridge

variable {X : Type*} [AddCommGroup X] [Module ℝ X] (S : SNormedSpace X)

/-- Sequential convergence in an $S$-normed space coincides with convergence in the canonical
norm `S.canonicalNormedAddCommGroup`. -/
theorem sConvergesTo_iff_tendsto {xseq : ℕ → X} {x : X} :
    let : NormedAddCommGroup X := S.canonicalNormedAddCommGroup
    S.SConvergesTo xseq x ↔ Tendsto xseq atTop (𝓝 x) := by
  let : NormedAddCommGroup X := S.canonicalNormedAddCommGroup
  change S.SConvergesTo xseq x ↔ Tendsto xseq atTop (𝓝 x)
  rw [S.sConvergesTo_iff, Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨n₀, hn₀⟩ := h ε hε
    refine ⟨n₀, fun n hn ↦ ?_⟩
    rw [S.canonicalNormedAddCommGroup_dist_eq]
    have h1 : S.canonicalNormVal (xseq n - x) ≤ S.symmGauge (xseq n - x) :=
      S.canonicalNormVal_le_symmGauge _
    have h2 : S.symmGauge (xseq n - x) = S.snorm 0 (xseq n - x) (x - xseq n) := by
      rw [symmGauge_apply, neg_sub]
    linarith [hn₀ n hn]
  · intro h ε hε
    obtain ⟨n₀, hn₀⟩ := h (ε / 2) (half_pos hε)
    refine ⟨n₀, fun n hn ↦ ?_⟩
    have hdist : S.canonicalNormVal (xseq n - x) < ε / 2 := by
      simpa only [S.canonicalNormedAddCommGroup_dist_eq] using hn₀ n hn
    have h1 : (1 / 2 : ℝ) * S.symmGauge (xseq n - x) ≤ S.canonicalNormVal (xseq n - x) :=
      S.half_symmGauge_le_canonicalNormVal _
    have h2 : S.symmGauge (xseq n - x) = S.snorm 0 (xseq n - x) (x - xseq n) := by
      rw [symmGauge_apply, neg_sub]
    linarith

/-- Cauchy sequences in an $S$-normed space coincide with Cauchy sequences in the canonical
norm `S.canonicalNormedAddCommGroup`. -/
theorem isSCauchySeq_iff_cauchySeq {xseq : ℕ → X} :
    let : NormedAddCommGroup X := S.canonicalNormedAddCommGroup
    S.IsSCauchySeq xseq ↔ CauchySeq xseq := by
  let : NormedAddCommGroup X := S.canonicalNormedAddCommGroup
  change S.IsSCauchySeq xseq ↔ CauchySeq xseq
  rw [S.isSCauchySeq_def, Metric.cauchySeq_iff]
  constructor
  · intro h ε hε
    obtain ⟨n₀, hn₀⟩ := h ε hε
    refine ⟨n₀, fun m hm n hn ↦ ?_⟩
    rw [S.canonicalNormedAddCommGroup_dist_eq]
    have hdiag : S.snorm (xseq m - xseq m) (xseq m - xseq n) (xseq n - xseq m) < ε :=
      hn₀ m m n hm hm hn
    rw [sub_self] at hdiag
    have hsymm : S.symmGauge (xseq m - xseq n) =
        S.snorm 0 (xseq m - xseq n) (xseq n - xseq m) := by
      rw [symmGauge_apply, neg_sub]
    linarith [S.canonicalNormVal_le_symmGauge (xseq m - xseq n)]
  · intro h ε hε
    obtain ⟨n₀, hn₀⟩ := h (ε / 6) (by positivity)
    refine ⟨n₀, fun n m l hn hm hl ↦ ?_⟩
    have htri := S.isSMetric_generatedSMetric.triangle (xseq n) (xseq m) (xseq l) (xseq n)
    have hself : S.generatedSMetric (xseq n) (xseq n) (xseq n) = 0 :=
      S.isSMetric_generatedSMetric.self (xseq n)
    have hmn : S.generatedSMetric (xseq m) (xseq m) (xseq n) ≤
        2 * S.canonicalNormVal (xseq m - xseq n) := by
      rw [generatedSMetric_self_left]
      have h1 : S.symmGauge (xseq m - xseq n) = S.snorm 0 (xseq m - xseq n) (xseq n - xseq m) := by
        rw [symmGauge_apply, neg_sub]
      linarith [S.half_symmGauge_le_canonicalNormVal (xseq m - xseq n)]
    have hln : S.generatedSMetric (xseq l) (xseq l) (xseq n) ≤
        2 * S.canonicalNormVal (xseq l - xseq n) := by
      rw [generatedSMetric_self_left]
      have h1 : S.symmGauge (xseq l - xseq n) = S.snorm 0 (xseq l - xseq n) (xseq n - xseq l) := by
        rw [symmGauge_apply, neg_sub]
      linarith [S.half_symmGauge_le_canonicalNormVal (xseq l - xseq n)]
    have hd1 : S.canonicalNormVal (xseq m - xseq n) < ε / 6 := by
      simpa only [S.canonicalNormedAddCommGroup_dist_eq] using hn₀ m hm n hn
    have hd2 : S.canonicalNormVal (xseq l - xseq n) < ε / 6 := by
      simpa only [S.canonicalNormedAddCommGroup_dist_eq] using hn₀ l hl n hn
    rw [generatedSMetric_apply] at htri
    linarith

/-- Completeness of an $S$-normed space coincides with `CompleteSpace X` under
`S.canonicalNormedAddCommGroup`. -/
theorem isSComplete_iff_completeSpace :
    let : NormedAddCommGroup X := S.canonicalNormedAddCommGroup
    S.IsSComplete ↔ CompleteSpace X := by
  let : NormedAddCommGroup X := S.canonicalNormedAddCommGroup
  change S.IsSComplete ↔ CompleteSpace X
  rw [S.isSComplete_def]
  constructor
  · intro hcomp
    refine Metric.complete_of_cauchySeq_tendsto fun xseq hcauchy ↦ ?_
    obtain ⟨x, hx⟩ := hcomp xseq (S.isSCauchySeq_iff_cauchySeq.mpr hcauchy)
    exact ⟨x, S.sConvergesTo_iff_tendsto.mp hx⟩
  · intro hcomp xseq hcauchy
    have : CompleteSpace X := hcomp
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (S.isSCauchySeq_iff_cauchySeq.mp hcauchy)
    exact ⟨x, S.sConvergesTo_iff_tendsto.mpr hx⟩

/-- The $S$-closure `S.sClosure E` coincides with the topological closure `closure E` under
`S.canonicalNormedAddCommGroup`. -/
theorem sClosure_eq_closure (E : Set X) :
    let : NormedAddCommGroup X := S.canonicalNormedAddCommGroup
    S.sClosure E = closure E := by
  let : NormedAddCommGroup X := S.canonicalNormedAddCommGroup
  change S.sClosure E = closure E
  ext x
  rw [S.mem_sClosure_iff, mem_closure_iff_seq_limit]
  simp_rw [S.sConvergesTo_iff_tendsto]

/-- $S$-closedness `S.IsSClosed E` coincides with `IsClosed E` under
`S.canonicalNormedAddCommGroup`. -/
theorem isSClosed_iff_isClosed {E : Set X} :
    let : NormedAddCommGroup X := S.canonicalNormedAddCommGroup
    S.IsSClosed E ↔ IsClosed E := by
  let : NormedAddCommGroup X := S.canonicalNormedAddCommGroup
  change S.IsSClosed E ↔ IsClosed E
  rw [S.isSClosed_def, S.sClosure_eq_closure, ← closure_eq_iff_isClosed, eq_comm]

/-- $S$-boundedness `S.IsSBounded A` coincides with `Bornology.IsBounded A` under
`S.canonicalNormedAddCommGroup`. -/
theorem isSBounded_iff_isBounded {A : Set X} :
    let : NormedAddCommGroup X := S.canonicalNormedAddCommGroup
    S.IsSBounded A ↔ Bornology.IsBounded A := by
  let : NormedAddCommGroup X := S.canonicalNormedAddCommGroup
  change S.IsSBounded A ↔ Bornology.IsBounded A
  rw [S.isSBounded_def, Metric.isBounded_iff]
  constructor
  · rintro ⟨r, _, hr⟩
    refine ⟨r, fun x hx y hy ↦ ?_⟩
    rw [S.canonicalNormedAddCommGroup_dist_eq]
    have h1 : S.symmGauge (x - y) = S.snorm 0 (x - y) (y - x) := by
      rw [symmGauge_apply, neg_sub]
    linarith [S.canonicalNormVal_le_symmGauge (x - y), hr x hx y hy]
  · rintro ⟨C, hC⟩
    refine ⟨max C 0 * 2 + 1, by positivity, fun x hx y hy ↦ ?_⟩
    have hd : S.canonicalNormVal (x - y) ≤ C := by
      simpa only [S.canonicalNormedAddCommGroup_dist_eq] using hC hx hy
    have h1 : S.symmGauge (x - y) = S.snorm 0 (x - y) (y - x) := by
      rw [symmGauge_apply, neg_sub]
    have h2 : (1 / 2 : ℝ) * S.symmGauge (x - y) ≤ S.canonicalNormVal (x - y) :=
      S.half_symmGauge_le_canonicalNormVal (x - y)
    have hCmax : C ≤ max C 0 := le_max_left C 0
    linarith

/-- Sequential $S$-continuity `S.SContinuousOn A T` coincides with topological continuity of
`fun x : A ↦ T x` under `S.canonicalNormedAddCommGroup`. -/
theorem sContinuousOn_iff_continuousOn {A : Set X} {T : A → A} :
    let : NormedAddCommGroup X := S.canonicalNormedAddCommGroup
    S.SContinuousOn A T ↔ Continuous (fun x : A ↦ T x) := by
  let : NormedAddCommGroup X := S.canonicalNormedAddCommGroup
  change S.SContinuousOn A T ↔ Continuous (fun x : A ↦ T x)
  have hconv (u : ℕ → X) (y : X) : S.SConvergesTo u y ↔ Tendsto u atTop (𝓝 y) :=
    S.sConvergesTo_iff_tendsto
  rw [S.sContinuousOn_def, continuous_iff_seqContinuous]
  constructor
  · intro h xseq x hx
    rw [tendsto_subtype_rng] at hx ⊢
    exact (hconv _ _).mp (h xseq x ((hconv _ _).mpr hx))
  · intro h xseq x hx
    have hx' : Tendsto xseq atTop (𝓝 x) := tendsto_subtype_rng.mpr ((hconv _ _).mp hx)
    exact (hconv _ _).mpr (tendsto_subtype_rng.mp (h hx'))

private def CanonicalCarrier (X : Type*) : Type _ := X

private def toCanonical {X : Type*} (x : X) : CanonicalCarrier X := x

private def ofCanonical {X : Type*} (x : CanonicalCarrier X) : X := x

@[instance_reducible]
private noncomputable def instNormedAddCommGroupCanonicalCarrier :
    NormedAddCommGroup (CanonicalCarrier X) :=
  S.canonicalNormedAddCommGroup

@[instance_reducible]
private noncomputable def instNormedSpaceCanonicalCarrier :
    @NormedSpace ℝ (CanonicalCarrier X) _
      (S.instNormedAddCommGroupCanonicalCarrier).toSeminormedAddCommGroup :=
  S.canonicalNormedSpace

@[instance_reducible]
private noncomputable def transparentNormedAddCommGroup : NormedAddCommGroup X :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := S.canonicalNormVal
      map_zero' := S.canonicalNormVal_eq_zero_iff.mpr rfl
      add_le' := S.canonicalNormVal_add_le
      neg' := fun x ↦ by
        simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using S.canonicalNormVal_smul (-1) x
      eq_zero_of_map_eq_zero' := fun _ h ↦ S.canonicalNormVal_eq_zero_iff.mp h }

@[instance_reducible]
private noncomputable def transparentNormedSpace :
    @NormedSpace ℝ X _ S.transparentNormedAddCommGroup.toSeminormedAddCommGroup := by
  let : SeminormedAddCommGroup X := S.transparentNormedAddCommGroup.toSeminormedAddCommGroup
  exact
    { smul_zero := smul_zero
      smul_add := smul_add
      add_smul := add_smul
      zero_smul := zero_smul ℝ
      norm_smul_le := fun r x ↦ (S.canonicalNormVal_smul r x).le }

private noncomputable def transparentToCanonicalLinearIsometry :
    @LinearIsometryEquiv ℝ ℝ _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _
      X (CanonicalCarrier X)
      S.transparentNormedAddCommGroup.toSeminormedAddCommGroup
      S.instNormedAddCommGroupCanonicalCarrier.toSeminormedAddCommGroup
      S.transparentNormedSpace.toModule S.instNormedSpaceCanonicalCarrier.toModule := by
  let : NormedAddCommGroup X := S.transparentNormedAddCommGroup
  let : NormedSpace ℝ X := S.transparentNormedSpace
  let : NormedAddCommGroup (CanonicalCarrier X) := S.instNormedAddCommGroupCanonicalCarrier
  let : NormedSpace ℝ (CanonicalCarrier X) := S.instNormedSpaceCanonicalCarrier
  let iso : X ≃ᵢ CanonicalCarrier X :=
    { toFun := toCanonical
      invFun := ofCanonical
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
        dsimp only [CanonicalCarrier, toCanonical, instNormedAddCommGroupCanonicalCarrier]
        rw [S.canonicalNormedAddCommGroup_dist_eq, dist_eq_norm]
        rfl }
  exact iso.toRealLinearIsometryEquiv

private lemma transparentToCanonicalLinearIsometry_apply (x : X) :
    S.transparentToCanonicalLinearIsometry x = toCanonical x := by
  let : NormedAddCommGroup X := S.transparentNormedAddCommGroup
  let : NormedSpace ℝ X := S.transparentNormedSpace
  let : NormedAddCommGroup (CanonicalCarrier X) := S.instNormedAddCommGroupCanonicalCarrier
  let : NormedSpace ℝ (CanonicalCarrier X) := S.instNormedSpaceCanonicalCarrier
  have hzero : toCanonical (0 : X) = (0 : CanonicalCarrier X) := by
    rw [← norm_eq_zero]
    have h0 : ‖toCanonical (0 : X)‖ = S.canonicalNormVal (0 : X) :=
      S.canonicalNormedAddCommGroup_norm_eq (0 : X)
    rw [h0, S.canonicalNormVal_eq_zero_iff]
  unfold transparentToCanonicalLinearIsometry
  rw [IsometryEquiv.toRealLinearIsometryEquiv_apply]
  change toCanonical x - toCanonical (0 : X) = toCanonical x
  rw [hzero, sub_zero]

private lemma canonical_zero_eq :
    @Zero.zero X S.canonicalNormedAddCommGroup.toZero = (0 : X) := by
  let : NormedAddCommGroup X := S.transparentNormedAddCommGroup
  let : NormedSpace ℝ X := S.transparentNormedSpace
  let : NormedAddCommGroup (CanonicalCarrier X) := S.instNormedAddCommGroupCanonicalCarrier
  let : NormedSpace ℝ (CanonicalCarrier X) := S.instNormedSpaceCanonicalCarrier
  have h := map_zero S.transparentToCanonicalLinearIsometry
  rw [S.transparentToCanonicalLinearIsometry_apply] at h
  dsimp only [CanonicalCarrier, toCanonical, instNormedAddCommGroupCanonicalCarrier] at h
  exact h.symm

private lemma canonical_add_eq (x y : X) :
    @HAdd.hAdd X X X (@instHAdd X S.canonicalNormedAddCommGroup.toAdd) x y = x + y := by
  let : NormedAddCommGroup X := S.transparentNormedAddCommGroup
  let : NormedSpace ℝ X := S.transparentNormedSpace
  let : NormedAddCommGroup (CanonicalCarrier X) := S.instNormedAddCommGroupCanonicalCarrier
  let : NormedSpace ℝ (CanonicalCarrier X) := S.instNormedSpaceCanonicalCarrier
  have h := map_add S.transparentToCanonicalLinearIsometry x y
  rw [S.transparentToCanonicalLinearIsometry_apply, S.transparentToCanonicalLinearIsometry_apply,
    S.transparentToCanonicalLinearIsometry_apply] at h
  exact h.symm

private lemma canonical_smul_eq (r : ℝ) (x : X) :
    @HSMul.hSMul ℝ X X (@instHSMul ℝ X S.canonicalNormedSpace.toSMul) r x = r • x := by
  let : NormedAddCommGroup X := S.transparentNormedAddCommGroup
  let : NormedSpace ℝ X := S.transparentNormedSpace
  let : NormedAddCommGroup (CanonicalCarrier X) := S.instNormedAddCommGroupCanonicalCarrier
  let : NormedSpace ℝ (CanonicalCarrier X) := S.instNormedSpaceCanonicalCarrier
  have h := map_smul S.transparentToCanonicalLinearIsometry r x
  rw [S.transparentToCanonicalLinearIsometry_apply, S.transparentToCanonicalLinearIsometry_apply]
    at h
  exact h.symm

end CanonicalBridge

section ReflexiveFromNorm

private lemma surjective_inclusionInDoubleDual_iff_of_equiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) ↔
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ F) := by
  let e1 : StrongDual ℝ F →L[ℝ] StrongDual ℝ E :=
    ContinuousLinearMap.precomp ℝ e.toContinuousLinearMap
  let e2 : StrongDual ℝ (StrongDual ℝ E) →L[ℝ] StrongDual ℝ (StrongDual ℝ F) :=
    ContinuousLinearMap.precomp ℝ e1
  let f1 : StrongDual ℝ E →L[ℝ] StrongDual ℝ F :=
    ContinuousLinearMap.precomp ℝ e.symm.toContinuousLinearMap
  let f2 : StrongDual ℝ (StrongDual ℝ F) →L[ℝ] StrongDual ℝ (StrongDual ℝ E) :=
    ContinuousLinearMap.precomp ℝ f1
  have hcomm : ∀ x : E,
      e2 (NormedSpace.inclusionInDoubleDual ℝ E x) =
        NormedSpace.inclusionInDoubleDual ℝ F (e x) := by
    intro x
    ext φ
    rfl
  have hleft : ∀ Ψ : StrongDual ℝ (StrongDual ℝ F), e2 (f2 Ψ) = Ψ := by
    intro Ψ
    ext φ
    have hφ : f1 (e1 φ) = φ := by
      ext y
      simp [f1, e1]
    simp [e2, f2, hφ]
  constructor
  · intro hE Ψ
    obtain ⟨x, hx⟩ := hE (f2 Ψ)
    refine ⟨e x, ?_⟩
    rw [← hcomm x, hx, hleft Ψ]
  · intro hF Φ
    obtain ⟨y, hy⟩ := hF (e2 Φ)
    refine ⟨e.symm y, ?_⟩
    have heq : e2 (NormedSpace.inclusionInDoubleDual ℝ E (e.symm y)) = e2 Φ := by
      rw [hcomm (e.symm y), ContinuousLinearEquiv.apply_symm_apply, hy]
    ext g
    have hg : e1 (f1 g) = g := by
      ext x
      simp [e1, f1]
    have happ := congrArg (fun Ω ↦ Ω (f1 g)) heq
    simpa [e2, f2, hg] using happ

/-- For any real Banach space `X`, the $S$-normed space `snormOfNorm X` is a reflexive
$S$-Banach space if and only if `X` is reflexive (`Function.Surjective
(NormedSpace.inclusionInDoubleDual ℝ X)`). -/
theorem isReflexiveSBanach_of_normed (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    (snormOfNorm X).IsReflexiveSBanach ↔
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) := by
  let S := snormOfNorm X
  have hgauge : ∀ x : X, S.symmGauge x = 2 * ‖x‖ := by
    intro x
    simp [S, symmGauge_apply, two_mul]
  have hupper : ∀ x : X, S.canonicalNormVal x ≤ 2 * ‖x‖ := fun x ↦
    (S.canonicalNormVal_le_symmGauge x).trans (hgauge x).le
  have hlower : ∀ x : X, ‖x‖ ≤ S.canonicalNormVal x := by
    intro x
    have hhalf := S.half_symmGauge_le_canonicalNormVal x
    rw [hgauge x] at hhalf
    linarith [show (1 / 2 : ℝ) * (2 * ‖x‖) = ‖x‖ by ring]
  let : NormedAddCommGroup (CanonicalCarrier X) := S.instNormedAddCommGroupCanonicalCarrier
  let : NormedSpace ℝ (CanonicalCarrier X) := S.instNormedSpaceCanonicalCarrier
  let e : X ≃L[ℝ] CanonicalCarrier X :=
    { toFun := toCanonical
      invFun := ofCanonical
      map_add' := fun x y ↦ (S.canonical_add_eq x y).symm
      map_smul' := fun r x ↦ (S.canonical_smul_eq r x).symm
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        AddMonoidHomClass.continuous_of_bound
          ({ toFun := toCanonical
             map_zero' := S.canonical_zero_eq.symm
             map_add' := fun x y ↦ (S.canonical_add_eq x y).symm } :
            X →+ CanonicalCarrier X) 2 fun x ↦ by
          have hxn :
              @norm (CanonicalCarrier X) S.canonicalNormedAddCommGroup.toNorm (toCanonical x) =
                S.canonicalNormVal x := S.canonicalNormedAddCommGroup_norm_eq x
          change @norm (CanonicalCarrier X) S.canonicalNormedAddCommGroup.toNorm (toCanonical x) ≤
            2 * ‖x‖
          rw [hxn]
          exact hupper x
      continuous_invFun :=
        AddMonoidHomClass.continuous_of_bound
          ({ toFun := ofCanonical
             map_zero' := S.canonical_zero_eq
             map_add' := fun y₁ y₂ ↦ S.canonical_add_eq y₁ y₂ } :
            CanonicalCarrier X →+ X) 1 fun y ↦ by
          have hyn : @norm (CanonicalCarrier X) S.canonicalNormedAddCommGroup.toNorm y =
              S.canonicalNormVal (ofCanonical y) :=
            S.canonicalNormedAddCommGroup_norm_eq (ofCanonical y)
          change ‖ofCanonical y‖ ≤
            1 * @norm (CanonicalCarrier X) S.canonicalNormedAddCommGroup.toNorm y
          rw [hyn]
          linarith [hlower (ofCanonical y)] }
  have hcompN : CompleteSpace (CanonicalCarrier X) := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
      (e.symm.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu)
    refine ⟨e a, ?_⟩
    exact (e.continuous.tendsto a).comp ha
  have hsurj_iff :
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) ↔
        Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (CanonicalCarrier X)) :=
    surjective_inclusionInDoubleDual_iff_of_equiv e
  rw [S.isReflexiveSBanach_def]
  exact ⟨fun ⟨_, hs⟩ ↦ hsurj_iff.mpr hs, fun hs ↦ ⟨hcompN, hsurj_iff.mp hs⟩⟩

end ReflexiveFromNorm

/-! ### Šmulian's Theorem for Banach Spaces (Lemma 3.1) and $S$-Banach Spaces (Lemma 3.2) -/

section Smulian

/-- Lemma 3.1 (Šmulian's theorem): a real normed (in particular, Banach) space `E` is
reflexive (`Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)`) if and only if every
decreasing sequence of nonempty, bounded, closed, convex subsets of `E` has nonempty
intersection. -/
theorem smulian_iff (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) ↔
      ∀ K : ℕ → Set E, Antitone K →
        (∀ n, (K n).Nonempty ∧ Bornology.IsBounded (K n) ∧ IsClosed (K n) ∧ Convex ℝ (K n)) →
        (⋂ n, K n).Nonempty := by
  constructor
  · intro hE K hanti hK
    let C : ℕ → Set (WeakSpace ℝ E) := fun n ↦ toWeakSpace ℝ E '' K n
    have hC_closed : ∀ n, IsClosed (C n) := by
      intro n
      rw [← closure_eq_iff_isClosed, ← (hK n).2.2.2.toWeakSpace_closure ℝ,
        (hK n).2.2.1.closure_eq]
    have hC_compact : ∀ n, IsCompact (C n) := by
      intro n
      have hcl : closure (toWeakSpace ℝ E '' K n) = C n :=
        closure_eq_iff_isClosed.mpr (hC_closed n)
      simpa only [hcl] using TauCeti.isCompact_closure_toWeakSpace_of_isBounded hE (hK n).2.1
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      C (fun n ↦ image_mono (hanti (Nat.le_succ n))) (fun n ↦ (hK n).1.image _)
      (hC_compact 0) hC_closed
    refine ⟨(toWeakSpace ℝ E).symm y, mem_iInter.mpr fun n ↦ ?_⟩
    obtain ⟨x, hx, hxy⟩ := mem_iInter.mp hy n
    rwa [← hxy, LinearEquiv.symm_apply_apply]
  · intro hsmul Φ
    classical
    let J := NormedSpace.inclusionInDoubleDual ℝ E
    let B : Set E := Metric.closedBall (0 : E) ‖Φ‖
    have hgold : StrongDual.toWeakDual Φ ∈
        closure (NormedSpace.inclusionInDoubleDualWeak ℝ E '' (toWeakSpace ℝ E '' B)) := by
      rw [NormedSpace.closure_image_inclusionInDoubleDualWeak_closedBall ℝ E 0 ‖Φ‖,
        mem_preimage, map_zero, StrongDual.toStrongDual_toWeakDual,
        mem_closedBall_zero_iff (E := StrongDual ℝ (StrongDual ℝ E))]
    let C (F : Finset (StrongDual ℝ E)) (ε : ℝ) : Set E :=
      { x ∈ B | ∀ f ∈ F, |f x - Φ f| ≤ ε }
    have hC_nonempty : ∀ (F : Finset (StrongDual ℝ E)) (ε : ℝ), 0 < ε → (C F ε).Nonempty := by
      intro F ε hε
      let U : Set (WeakDual ℝ (StrongDual ℝ E)) :=
        ⋂ f ∈ F, { ψ | ‖ψ f - (StrongDual.toWeakDual Φ) f‖ < ε }
      have hU : IsOpen U := isOpen_biInter_finset fun f _ ↦
        isOpen_lt ((WeakDual.eval_continuous f).sub continuous_const).norm continuous_const
      have hΦU : StrongDual.toWeakDual Φ ∈ U := by
        simp only [U, mem_iInter, mem_ofPred_eq, sub_self, norm_zero]
        exact fun _ _ ↦ hε
      obtain ⟨_, hxU, ⟨_, ⟨x, hxB, rfl⟩, rfl⟩⟩ := mem_closure_iff.mp hgold U hU hΦU
      simp only [U, mem_iInter₂, mem_ofPred_eq] at hxU
      refine ⟨x, hxB, fun f hf ↦ ?_⟩
      have hlt := hxU f hf
      rw [NormedSpace.inclusionInDoubleDualWeak_apply, LinearEquiv.symm_apply_apply,
        StrongDual.toWeakDual_apply, NormedSpace.dual_def, StrongDual.toWeakDual_apply,
        Real.norm_eq_abs] at hlt
      exact hlt.le
    let M (s : Finset E) : Submodule ℝ (StrongDual ℝ (StrongDual ℝ E)) :=
      Submodule.span ℝ (insert Φ (J '' (s : Set E)))
    have hfinite (s : Finset E) : FiniteDimensional ℝ (M s) :=
      FiniteDimensional.span_of_finite ℝ ((s.finite_toSet.image J).insert Φ)
    have hnorming (s : Finset E) : ∃ t : Finset (StrongDual ℝ E),
        (∀ f ∈ t, ‖f‖ ≤ 1) ∧ ∀ ψ ∈ M s, ∃ f ∈ t, ‖ψ‖ ≤ 2 * ‖ψ f‖ := by
      let := hfinite s
      exact (M s).exists_finset_norming (by norm_num)
    choose t ht hnorm using hnorming
    choose a haB haeval using fun (n : ℕ) (F : Finset (StrongDual ℝ E)) ↦
      hC_nonempty F (1 / ((n : ℝ) + 1)) (by positivity)
    let step (n : ℕ) (q : Finset E × Finset (StrongDual ℝ E)) :
        Finset E × Finset (StrongDual ℝ E) :=
      (insert (a n q.2) q.1, q.2 ∪ t (insert (a n q.2) q.1))
    let p : ℕ → Finset E × Finset (StrongDual ℝ E) := Nat.rec (∅, ∅) step
    let u (n : ℕ) : E := a n (p n).2
    have hp_succ (n : ℕ) : p (n + 1) = (insert (u n) (p n).1, (p n).2 ∪ t (insert (u n) (p n).1)) :=
      rfl
    have hmonoF : Monotone (fun n ↦ (p n).2) := monotone_nat_of_le_succ fun n ↦ by
      rw [hp_succ]
      exact Finset.subset_union_left
    have hmonoS : Monotone (fun n ↦ (p n).1) := monotone_nat_of_le_succ fun n ↦ by
      rw [hp_succ]
      exact Finset.subset_insert _ _
    have hu_mem_S : ∀ {k n : ℕ}, k ≤ n → u k ∈ insert (u n) (p n).1 := by
      intro k n hkn
      rcases eq_or_lt_of_le hkn with rfl | hlt
      · exact Finset.mem_insert_self _ _
      · have hle : k + 1 ≤ n := hlt
        have hk : u k ∈ (p (k + 1)).1 := by
          rw [hp_succ]
          exact Finset.mem_insert_self _ _
        exact Finset.mem_insert_of_mem (hmonoS hle hk)
    let K (n : ℕ) : Set E := closure (convexHull ℝ (Set.range (fun k ↦ u (n + k))))
    have hK_anti : Antitone K := by
      intro m n hmn
      refine closure_mono (convexHull_mono ?_)
      rintro _ ⟨k, rfl⟩
      refine ⟨(n - m) + k, ?_⟩
      have heq : m + ((n - m) + k) = n + k := by omega
      dsimp only
      rw [heq]
    have hK_props : ∀ n, (K n).Nonempty ∧ Bornology.IsBounded (K n) ∧
        IsClosed (K n) ∧ Convex ℝ (K n) := by
      intro n
      have hsubB : Set.range (fun k ↦ u (n + k)) ⊆ B := by
        rintro _ ⟨k, rfl⟩
        exact haB (n + k) (p (n + k)).2
      have hK_sub_B : K n ⊆ B :=
        closure_minimal (convexHull_min hsubB (convex_closedBall (0 : E) ‖Φ‖))
          Metric.isClosed_closedBall
      exact ⟨⟨u n, subset_closure (subset_convexHull ℝ _ ⟨0, by simp⟩)⟩,
        Metric.isBounded_closedBall.subset hK_sub_B, isClosed_closure,
        (convex_convexHull ℝ _).closure⟩
    obtain ⟨x, hx⟩ := hsmul K hK_anti hK_props
    have heval : ∀ (n : ℕ) (f : StrongDual ℝ E), f ∈ t (insert (u n) (p n).1) → Φ f = f x := by
      intro n f hf
      have hbound : ∀ m : ℕ, n + 1 ≤ m → |f x - Φ f| ≤ 1 / ((m : ℝ) + 1) := by
        intro m hm
        have hfm : f ∈ (p m).2 :=
          hmonoF hm (by dsimp only; rw [hp_succ]; exact Finset.mem_union_right _ hf)
        let H : Set E := { y : E | |f y - Φ f| ≤ 1 / ((m : ℝ) + 1) }
        have hH_closed : IsClosed H :=
          isClosed_le ((f.continuous.sub continuous_const).abs) continuous_const
        have hH_conv : Convex ℝ H := by
          intro y₁ hy₁ y₂ hy₂ a b ha hb hab
          have hlin : f (a • y₁ + b • y₂) - Φ f = a * (f y₁ - Φ f) + b * (f y₂ - Φ f) := by
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
            calc
              a * f y₁ + b * f y₂ - Φ f = a * f y₁ + b * f y₂ - (a + b) * Φ f := by
                rw [hab, one_mul]
              _ = a * (f y₁ - Φ f) + b * (f y₂ - Φ f) := by ring
          have hy₁' : |f y₁ - Φ f| ≤ 1 / ((m : ℝ) + 1) := hy₁
          have hy₂' : |f y₂ - Φ f| ≤ 1 / ((m : ℝ) + 1) := hy₂
          calc
            |f (a • y₁ + b • y₂) - Φ f|
                = |a * (f y₁ - Φ f) + b * (f y₂ - Φ f)| := by rw [hlin]
            _ ≤ |a * (f y₁ - Φ f)| + |b * (f y₂ - Φ f)| := abs_add_le _ _
            _ = a * |f y₁ - Φ f| + b * |f y₂ - Φ f| := by
                rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
            _ ≤ a * (1 / ((m : ℝ) + 1)) + b * (1 / ((m : ℝ) + 1)) := by nlinarith
            _ = (a + b) * (1 / ((m : ℝ) + 1)) := by ring
            _ = 1 / ((m : ℝ) + 1) := by rw [hab, one_mul]
        have hsubH : Set.range (fun k ↦ u (m + k)) ⊆ H := by
          rintro _ ⟨k, rfl⟩
          have hfmk : f ∈ (p (m + k)).2 := hmonoF (Nat.le_add_right m k) hfm
          have h1 := haeval (m + k) (p (m + k)).2 f hfmk
          have h2 : (1 : ℝ) / (((m + k : ℕ) : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
            gcongr
            exact Nat.le_add_right m k
          exact h1.trans h2
        exact closure_minimal (convexHull_min hsubH hH_conv) hH_closed (mem_iInter.mp hx m)
      have habs_le : |f x - Φ f| ≤ 0 := by
        refine ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun m ↦ ?_
        have h1 := hbound (m + (n + 1)) (Nat.le_add_left (n + 1) m)
        have h2 : (1 : ℝ) / (((m + (n + 1) : ℕ) : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
          gcongr
          omega
        exact h1.trans h2
      have hzero : f x - Φ f = 0 := abs_nonpos_iff.mp habs_le
      exact (sub_eq_zero.mp hzero).symm
    let M' (n : ℕ) := M (insert (u n) (p n).1)
    have hM'mono : Monotone M' := fun i j hij ↦
      Submodule.span_mono (insert_subset_insert (image_mono fun y hy ↦ by
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hu_mem_S hij
        · exact Finset.mem_insert_of_mem (hmonoS hij hy)))
    let L : Submodule ℝ (StrongDual ℝ (StrongDual ℝ E)) := (⨆ n, M' n).topologicalClosure
    let ψ := Φ - J x
    have hL : ψ ∈ L := by
      have hΦ : Φ ∈ L := Submodule.le_topologicalClosure _
        ((le_iSup M' 0) (Submodule.subset_span (mem_insert _ _)))
      have hJu : ∀ k : ℕ, J (u k) ∈ L := fun k ↦ Submodule.le_topologicalClosure _
        ((le_iSup M' k) (Submodule.subset_span (mem_insert_of_mem _
          ⟨u k, Finset.mem_insert_self _ _, rfl⟩)))
      let N := L.comap J.toLinearMap
      have hNclosed : IsClosed (N : Set E) :=
        (⨆ n, M' n).isClosed_topologicalClosure.preimage J.continuous
      have hNconv : Convex ℝ (N : Set E) := N.convex
      have hxN : x ∈ (N : Set E) := by
        have hx0 : x ∈ closure (convexHull ℝ (Set.range u)) := by
          have hx0' : x ∈ K 0 := mem_iInter.mp hx 0
          simpa only [K, zero_add] using hx0'
        exact closure_minimal
          (convexHull_min (t := (N : Set E)) (range_subset_iff.mpr hJu) hNconv)
          hNclosed hx0
      exact L.sub_mem hΦ hxN
    have hzero : ∀ (n : ℕ) (f : StrongDual ℝ E), f ∈ t (insert (u n) (p n).1) → ψ f = 0 := by
      intro n f hf
      simp [ψ, J, heval n f hf]
    have hψ : ψ = 0 := ψ.eq_zero_of_mem_topologicalClosure_iSup_of_norming hM'mono
      (by norm_num) (fun n ↦ ht (insert (u n) (p n).1))
      (fun n ↦ hnorm (insert (u n) (p n).1)) hL hzero
    exact ⟨x, (sub_eq_zero.mp hψ).symm⟩

section SSmulian

variable {X : Type*} [AddCommGroup X] [Module ℝ X] (S : SNormedSpace X)

omit [AddCommGroup X] [Module ℝ X] in
private lemma image_toCanonical_eq (K : Set X) :
    (toCanonical '' K : Set (CanonicalCarrier X)) = (K : Set (CanonicalCarrier X)) :=
  Set.ext fun y ↦ ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hy ↦ ⟨ofCanonical y, hy, rfl⟩⟩

private lemma convex_canonicalCarrier_iff (K : Set X) :
    (let : NormedAddCommGroup (CanonicalCarrier X) := S.instNormedAddCommGroupCanonicalCarrier
     let : NormedSpace ℝ (CanonicalCarrier X) := S.instNormedSpaceCanonicalCarrier
     Convex ℝ (toCanonical '' K)) ↔ Convex ℝ K := by
  let : NormedAddCommGroup X := S.transparentNormedAddCommGroup
  let : NormedSpace ℝ X := S.transparentNormedSpace
  let : NormedAddCommGroup (CanonicalCarrier X) := S.instNormedAddCommGroupCanonicalCarrier
  let : NormedSpace ℝ (CanonicalCarrier X) := S.instNormedSpaceCanonicalCarrier
  constructor
  · intro hK x hx y hy a b ha hb hab
    have h := hK (mem_image_of_mem toCanonical hx) (mem_image_of_mem toCanonical hy) ha hb hab
    dsimp only [CanonicalCarrier, toCanonical, instNormedAddCommGroupCanonicalCarrier,
      instNormedSpaceCanonicalCarrier] at h
    change @HAdd.hAdd X X X (@instHAdd X S.canonicalNormedAddCommGroup.toAdd)
      (@HSMul.hSMul ℝ X X (@instHSMul ℝ X S.canonicalNormedSpace.toSMul) a x)
      (@HSMul.hSMul ℝ X X (@instHSMul ℝ X S.canonicalNormedSpace.toSMul) b y) ∈
      toCanonical '' K at h
    rw [S.canonical_add_eq, S.canonical_smul_eq, S.canonical_smul_eq] at h
    obtain ⟨z, hz, hzeq⟩ := h
    dsimp only [CanonicalCarrier, toCanonical] at hzeq
    rwa [← hzeq]
  · intro hK
    dsimp only [CanonicalCarrier, toCanonical, instNormedAddCommGroupCanonicalCarrier,
      instNormedSpaceCanonicalCarrier]
    intro x hx y hy a b ha hb hab
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    obtain ⟨y₀, hy₀, rfl⟩ := hy
    refine ⟨a • x₀ + b • y₀, hK hx₀ hy₀ ha hb hab, ?_⟩
    dsimp only [CanonicalCarrier, toCanonical, instNormedAddCommGroupCanonicalCarrier,
      instNormedSpaceCanonicalCarrier]
    have h1 : @HSMul.hSMul ℝ X X
        (@instHSMul ℝ X S.canonicalNormedSpace.toSMul) a x₀ = a • x₀ :=
      S.canonical_smul_eq a x₀
    have h2 : @HSMul.hSMul ℝ X X
        (@instHSMul ℝ X S.canonicalNormedSpace.toSMul) b y₀ = b • y₀ :=
      S.canonical_smul_eq b y₀
    have h3 : @HAdd.hAdd X X X (@instHAdd X S.canonicalNormedAddCommGroup.toAdd)
        (a • x₀) (b • y₀) = a • x₀ + b • y₀ :=
      S.canonical_add_eq (a • x₀) (b • y₀)
    rw [h1, h2, h3]

/-- Lemma 3.2: an $S$-Banach space is reflexive if and only if every decreasing sequence
of nonempty, $S$-bounded, $S$-closed, convex subsets has nonempty intersection. -/
theorem sBanach_reflexive_iff (hcomp : S.IsSComplete) :
    S.IsReflexiveSBanach ↔
      ∀ K : ℕ → Set X, Antitone K →
        (∀ n, (K n).Nonempty ∧ S.IsSBounded (K n) ∧ S.IsSClosed (K n) ∧ Convex ℝ (K n)) →
        (⋂ n, K n).Nonempty := by
  let : NormedAddCommGroup (CanonicalCarrier X) := S.instNormedAddCommGroupCanonicalCarrier
  let : NormedSpace ℝ (CanonicalCarrier X) := S.instNormedSpaceCanonicalCarrier
  have hcompN : CompleteSpace (CanonicalCarrier X) := S.isSComplete_iff_completeSpace.mp hcomp
  rw [S.isReflexiveSBanach_def]
  have hiff := smulian_iff (CanonicalCarrier X)
  constructor
  · rintro ⟨_, hsurj⟩ K hanti hK
    let K' : ℕ → Set (CanonicalCarrier X) := fun n ↦ toCanonical '' K n
    have hK'_props : ∀ n, (K' n).Nonempty ∧ Bornology.IsBounded (K' n) ∧
        IsClosed (K' n) ∧ Convex ℝ (K' n) := by
      intro n
      have hbdd' : Bornology.IsBounded (K' n) := by
        have h1 := (S.isSBounded_iff_isBounded (A := K n)).mp (hK n).2.1
        dsimp only [K']
        rw [image_toCanonical_eq]
        dsimp only [CanonicalCarrier, instNormedAddCommGroupCanonicalCarrier]
        exact h1
      have hcl' : IsClosed (K' n) := by
        have h1 := (S.isSClosed_iff_isClosed (E := K n)).mp (hK n).2.2.1
        dsimp only [K']
        rw [image_toCanonical_eq]
        dsimp only [CanonicalCarrier, instNormedAddCommGroupCanonicalCarrier]
        exact h1
      exact ⟨(hK n).1.image toCanonical, hbdd', hcl',
        (S.convex_canonicalCarrier_iff (K n)).mpr (hK n).2.2.2⟩
    obtain ⟨y, hy⟩ := (hiff.mp hsurj) K' (fun m n hmn ↦ image_mono (hanti hmn)) hK'_props
    refine ⟨ofCanonical y, mem_iInter.mpr fun n ↦ ?_⟩
    obtain ⟨x, hx, hxy⟩ := mem_iInter.mp hy n
    have hxeq : x = ofCanonical y := congrArg ofCanonical hxy
    rwa [← hxeq]
  · intro h
    refine ⟨hcompN, hiff.mpr fun K' hanti' hK' ↦ ?_⟩
    let K : ℕ → Set X := fun n ↦ ofCanonical '' K' n
    have hK_props : ∀ n, (K n).Nonempty ∧ S.IsSBounded (K n) ∧
        S.IsSClosed (K n) ∧ Convex ℝ (K n) := by
      intro n
      have himg : toCanonical '' K n = K' n := by
        refine Set.ext fun y ↦ ?_
        simp only [K, mem_image]
        exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact hz,
          fun hy ↦ ⟨ofCanonical y, ⟨y, hy, rfl⟩, rfl⟩⟩
      have hbdd : S.IsSBounded (K n) := by
        apply (S.isSBounded_iff_isBounded (A := K n)).mpr
        have h1 := (hK' n).2.1
        rw [← himg, image_toCanonical_eq] at h1
        dsimp only [CanonicalCarrier, instNormedAddCommGroupCanonicalCarrier] at h1
        exact h1
      have hcl : S.IsSClosed (K n) := by
        apply (S.isSClosed_iff_isClosed (E := K n)).mpr
        have h1 := (hK' n).2.2.1
        rw [← himg, image_toCanonical_eq] at h1
        dsimp only [CanonicalCarrier, instNormedAddCommGroupCanonicalCarrier] at h1
        exact h1
      have hcv : Convex ℝ (K n) := by
        apply (S.convex_canonicalCarrier_iff (K n)).mp
        rw [himg]
        exact (hK' n).2.2.2
      exact ⟨(hK' n).1.image ofCanonical, hbdd, hcl, hcv⟩
    obtain ⟨x, hx⟩ := h K (fun m n hmn ↦ image_mono (hanti' hmn)) hK_props
    refine ⟨toCanonical x, mem_iInter.mpr fun n ↦ ?_⟩
    obtain ⟨y, hy, hyx⟩ := mem_iInter.mp hx n
    have hyeq : y = toCanonical x := congrArg toCanonical hyx
    rwa [← hyeq]

/-- Every directed family of nonempty, $S$-closed, $S$-bounded, convex subsets of a reflexive
$S$-Banach space has nonempty intersection (used for Zorn's Lemma in Theorem 3.1). -/
theorem sInter_directed_nonempty_of_isReflexiveSBanach
    (hrefl : S.IsReflexiveSBanach) {ι : Type*} {F : ι → Set X}
    (hdir : Directed (· ⊇ ·) F)
    (hF : ∀ i, (F i).Nonempty ∧ S.IsSClosed (F i) ∧ S.IsSBounded (F i) ∧ Convex ℝ (F i)) :
    (⋂ i, F i).Nonempty := by
  classical
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    let : NormedAddCommGroup (CanonicalCarrier X) := S.instNormedAddCommGroupCanonicalCarrier
    let : NormedSpace ℝ (CanonicalCarrier X) := S.instNormedSpaceCanonicalCarrier
    rw [S.isReflexiveSBanach_def] at hrefl
    obtain ⟨_, hsurj⟩ := hrefl
    have hsurj' :
        Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (CanonicalCarrier X)) :=
      hsurj
    let F' : ι → Set (CanonicalCarrier X) := fun i ↦ toCanonical '' F i
    let C : ι → Set (WeakSpace ℝ (CanonicalCarrier X)) :=
      fun i ↦ toWeakSpace ℝ (CanonicalCarrier X) '' F' i
    have hC_closed : ∀ i, IsClosed (C i) := by
      intro i
      have hcl : IsClosed (F' i) := by
        have h1 := (S.isSClosed_iff_isClosed (E := F i)).mp (hF i).2.1
        dsimp only [F']
        rw [image_toCanonical_eq]
        dsimp only [CanonicalCarrier, instNormedAddCommGroupCanonicalCarrier]
        exact h1
      have hcv : Convex ℝ (F' i) := (S.convex_canonicalCarrier_iff (F i)).mpr (hF i).2.2.2
      rw [← closure_eq_iff_isClosed, ← hcv.toWeakSpace_closure ℝ, hcl.closure_eq]
    have hC_compact : ∀ i, IsCompact (C i) := by
      intro i
      have hbd : Bornology.IsBounded (F' i) := by
        have h1 := (S.isSBounded_iff_isBounded (A := F i)).mp (hF i).2.2.1
        dsimp only [F']
        rw [image_toCanonical_eq]
        dsimp only [CanonicalCarrier, instNormedAddCommGroupCanonicalCarrier]
        exact h1
      rw [← (hC_closed i).closure_eq]
      exact TauCeti.isCompact_closure_toWeakSpace_of_isBounded hsurj' hbd
    have hfinite : ∀ s : Finset ι, (C i₀ ∩ ⋂ i ∈ s, C i).Nonempty := by
      intro s
      have hex : ∃ j : ι, F j ⊆ F i₀ ∩ ⋂ i ∈ s, F i := by
        induction s using Finset.induction_on with
        | empty =>
            refine ⟨i₀, ?_⟩
            simp
        | @insert a s _ ih =>
            obtain ⟨j, hj⟩ := ih
            obtain ⟨k, hkj, hka⟩ := hdir j a
            refine ⟨k, fun x hx ↦ ?_⟩
            have hxj := hj (hkj hx)
            simp only [mem_inter_iff, mem_iInter] at hxj
            simp only [Finset.mem_insert, iInter_iInter_eq_or_left, mem_inter_iff, mem_iInter]
            exact ⟨hxj.1, hka hx, hxj.2⟩
      obtain ⟨j, hj⟩ := hex
      obtain ⟨x, hxj⟩ := (hF j).1
      refine ⟨toWeakSpace ℝ (CanonicalCarrier X) (toCanonical x), ?_⟩
      have hmem := hj hxj
      simp only [mem_inter_iff, mem_iInter] at hmem ⊢
      exact ⟨⟨toCanonical x, ⟨x, hmem.1, rfl⟩, rfl⟩,
        fun i hi ↦ ⟨toCanonical x, ⟨x, hmem.2 i hi, rfl⟩, rfl⟩⟩
    obtain ⟨y, _, hy⟩ := (hC_compact i₀).inter_iInter_nonempty C hC_closed hfinite
    refine ⟨ofCanonical ((toWeakSpace ℝ (CanonicalCarrier X)).symm y), mem_iInter.mpr fun i ↦ ?_⟩
    obtain ⟨z, ⟨x, hxi, rfl⟩, hzy⟩ := mem_iInter.mp hy i
    have hzeq : toCanonical x = (toWeakSpace ℝ (CanonicalCarrier X)).symm y := by
      rw [← hzy, LinearEquiv.symm_apply_apply]
    have hxeq : x = ofCanonical ((toWeakSpace ℝ (CanonicalCarrier X)).symm y) :=
      congrArg ofCanonical hzeq
    rwa [← hxeq]
  · rw [not_nonempty_iff] at hι
    exact ⟨0, mem_iInter.mpr fun i ↦ (hι.false i).elim⟩

end SSmulian

end Smulian

/-! ### Properties of $\delta^s$, $r_u^s$, $r^s$, and Repaired Proposition 3.1 -/

section ChebyshevGeometry

variable {X : Type*} [AddCommGroup X] [Module ℝ X] (S : SNormedSpace X)

private lemma sDiam_set_nonempty {A : Set X} (hA : A.Nonempty) :
    { d : ℝ | ∃ x ∈ A, ∃ y ∈ A, d = S.snorm 0 (x - y) (y - x) }.Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hA
  exact ⟨S.snorm 0 (x₀ - x₀) (x₀ - x₀), x₀, hx₀, x₀, hx₀, rfl⟩

private lemma sDiam_set_bddAbove {A : Set X} (hbdd : S.IsSBounded A) :
    BddAbove { d : ℝ | ∃ x ∈ A, ∃ y ∈ A, d = S.snorm 0 (x - y) (y - x) } := by
  rw [S.isSBounded_def] at hbdd
  obtain ⟨r, _, hr⟩ := hbdd
  refine ⟨r, ?_⟩
  rintro d ⟨x, hx, y, hy, rfl⟩
  exact (hr x hx y hy).le

/-- Nonnegativity of $S$-diameter $\delta^s(A) \ge 0$ for nonempty $S$-bounded sets. -/
lemma sDiam_nonneg {A : Set X} (hA : A.Nonempty) (hbdd : S.IsSBounded A) :
    0 ≤ S.sDiam A := by
  obtain ⟨x₀, hx₀⟩ := hA
  rw [S.sDiam_def]
  exact le_trans (S.nonneg _ _ _) (le_csSup (S.sDiam_set_bddAbove hbdd) ⟨x₀, hx₀, x₀, hx₀, rfl⟩)

/-- Every pairwise distance in an $S$-bounded set $A$ is bounded by $\delta^s(A)$. -/
lemma snorm_le_sDiam {A : Set X} (hbdd : S.IsSBounded A) {x y : X} (hx : x ∈ A) (hy : y ∈ A) :
    S.snorm 0 (x - y) (y - x) ≤ S.sDiam A := by
  rw [S.sDiam_def]
  exact le_csSup (S.sDiam_set_bddAbove hbdd) ⟨x, hx, y, hy, rfl⟩

/-- Upper bound criterion for $\delta^s(A)$ on a nonempty set $A$. -/
lemma sDiam_le {A : Set X} (hA : A.Nonempty) {M : ℝ}
    (hM : ∀ x ∈ A, ∀ y ∈ A, S.snorm 0 (x - y) (y - x) ≤ M) :
    S.sDiam A ≤ M := by
  rw [S.sDiam_def]
  refine csSup_le (S.sDiam_set_nonempty hA) ?_
  rintro d ⟨x, hx, y, hy, rfl⟩
  exact hM x hx y hy

/-- For a nonempty $S$-bounded set $A$, $\delta^s(A) = 0$ if and only if $A$ is a subsingleton. -/
theorem sDiam_eq_zero_iff_subsingleton {A : Set X} (hA : A.Nonempty) (hbdd : S.IsSBounded A) :
    S.sDiam A = 0 ↔ A.Subsingleton := by
  constructor
  · intro h0 x hx y hy
    have hle := (S.snorm_le_sDiam hbdd hx hy).trans h0.le
    have heq : S.snorm 0 (x - y) (y - x) = 0 := le_antisymm hle (S.nonneg _ _ _)
    exact sub_eq_zero.mp ((S.eq_zero_iff.mp heq).2.1)
  · intro hsub
    refine le_antisymm (S.sDiam_le hA fun x hx y hy ↦ ?_) (S.sDiam_nonneg hA hbdd)
    rw [hsub hx hy, sub_self, snorm_zero]

private lemma sRadius_set_nonempty {A : Set X} (hA : A.Nonempty) (u : X) :
    { d : ℝ | ∃ x ∈ A, d = S.snorm 0 (u - x) (x - u) }.Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hA
  exact ⟨S.snorm 0 (u - x₀) (x₀ - u), x₀, hx₀, rfl⟩

private lemma sRadius_set_bddAbove {A : Set X} (hA : A.Nonempty) (hbdd : S.IsSBounded A) (u : X) :
    BddAbove { d : ℝ | ∃ x ∈ A, d = S.snorm 0 (u - x) (x - u) } := by
  obtain ⟨x₀, hx₀⟩ := hA
  rw [S.isSBounded_def] at hbdd
  obtain ⟨r, _, hr⟩ := hbdd
  refine ⟨2 * S.symmGauge (u - x₀) + r, ?_⟩
  rintro d ⟨x, hx, rfl⟩
  have h1 : S.snorm 0 (u - x) (x - u) = S.symmGauge (u - x) := by
    rw [symmGauge_apply, neg_sub]
  have h2 : u - x = (u - x₀) + (x₀ - x) := by abel
  have h3 : S.symmGauge (x₀ - x) = S.snorm 0 (x₀ - x) (x - x₀) := by
    rw [symmGauge_apply, neg_sub]
  rw [h1, h2]
  linarith [S.symmGauge_add_le_two_mul (u - x₀) (x₀ - x), hr x₀ hx₀ x hx]

/-- Nonnegativity of $S$-radius $r_u^s(A) \ge 0$ for nonempty $S$-bounded sets. -/
lemma sRadius_nonneg {A : Set X} (hA : A.Nonempty) (hbdd : S.IsSBounded A) (u : X) :
    0 ≤ S.sRadius A u := by
  obtain ⟨x₀, hx₀⟩ := hA
  rw [S.sRadius_def]
  exact le_trans (S.nonneg _ _ _)
    (le_csSup (S.sRadius_set_bddAbove ⟨x₀, hx₀⟩ hbdd u) ⟨x₀, hx₀, rfl⟩)

/-- Every distance from $u$ to a point in $A$ is bounded by $r_u^s(A)$. -/
lemma snorm_le_sRadius {A : Set X} (hA : A.Nonempty) (hbdd : S.IsSBounded A)
    (u : X) {x : X} (hx : x ∈ A) :
    S.snorm 0 (u - x) (x - u) ≤ S.sRadius A u := by
  rw [S.sRadius_def]
  exact le_csSup (S.sRadius_set_bddAbove hA hbdd u) ⟨x, hx, rfl⟩

/-- Upper bound criterion for $r_u^s(A)$ on a nonempty set $A$. -/
lemma sRadius_le {A : Set X} (hA : A.Nonempty) (u : X) {M : ℝ}
    (hM : ∀ x ∈ A, S.snorm 0 (u - x) (x - u) ≤ M) :
    S.sRadius A u ≤ M := by
  rw [S.sRadius_def]
  refine csSup_le (S.sRadius_set_nonempty hA u) ?_
  rintro d ⟨x, hx, rfl⟩
  exact hM x hx

/-- Inequality $r_u^s(A) \le \delta^s(A)$ for $u \in A$ (line 1007 of the source). -/
theorem sRadius_le_sDiam {A : Set X} (hbdd : S.IsSBounded A) {u : X} (hu : u ∈ A) :
    S.sRadius A u ≤ S.sDiam A :=
  S.sRadius_le ⟨u, hu⟩ u fun _ hx ↦ S.snorm_le_sDiam hbdd hu hx

private lemma sChebyshevRadius_set_nonempty {A : Set X} (hA : A.Nonempty) :
    { r : ℝ | ∃ u ∈ A, r = S.sRadius A u }.Nonempty := by
  obtain ⟨u₀, hu₀⟩ := hA
  exact ⟨S.sRadius A u₀, u₀, hu₀, rfl⟩

private lemma sChebyshevRadius_set_bddBelow {A : Set X} (hA : A.Nonempty) (hbdd : S.IsSBounded A) :
    BddBelow { r : ℝ | ∃ u ∈ A, r = S.sRadius A u } := by
  refine ⟨0, ?_⟩
  rintro r ⟨u, _, rfl⟩
  exact S.sRadius_nonneg hA hbdd u

/-- Nonnegativity of $S$-Chebyshev radius $r^s(A) \ge 0$ for nonempty $S$-bounded sets. -/
lemma sChebyshevRadius_nonneg {A : Set X} (hA : A.Nonempty) (hbdd : S.IsSBounded A) :
    0 ≤ S.sChebyshevRadius A := by
  rw [S.sChebyshevRadius_def]
  refine le_csInf (S.sChebyshevRadius_set_nonempty hA) ?_
  rintro r ⟨u, _, rfl⟩
  exact S.sRadius_nonneg hA hbdd u

/-- Inequality $r^s(A) \le r_u^s(A)$ for $u \in A$ (line 1007 of the source). -/
theorem sChebyshevRadius_le_sRadius {A : Set X} (hA : A.Nonempty) (hbdd : S.IsSBounded A)
    {u : X} (hu : u ∈ A) :
    S.sChebyshevRadius A ≤ S.sRadius A u := by
  rw [S.sChebyshevRadius_def]
  exact csInf_le (S.sChebyshevRadius_set_bddBelow hA hbdd) ⟨u, hu, rfl⟩

/-- Inequality $r^s(A) \le \delta^s(A)$ for nonempty $S$-bounded sets. -/
theorem sChebyshevRadius_le_sDiam {A : Set X} (hA : A.Nonempty) (hbdd : S.IsSBounded A) :
    S.sChebyshevRadius A ≤ S.sDiam A := by
  obtain ⟨u, hu⟩ := hA
  exact (S.sChebyshevRadius_le_sRadius ⟨u, hu⟩ hbdd hu).trans (S.sRadius_le_sDiam hbdd hu)

private lemma symmGauge_convexHull_le
    (hsub : S.IsSubadditiveSymmetricGauge) {B : Set X} {M : ℝ}
    (hM : ∀ x ∈ B, ∀ y ∈ B, S.symmGauge (x - y) ≤ M) :
    ∀ u ∈ convexHull ℝ B, ∀ v ∈ convexHull ℝ B, S.symmGauge (u - v) ≤ M := by
  rw [S.isSubadditiveSymmetricGauge_def] at hsub
  have hhalf : ∀ u ∈ convexHull ℝ B, ∀ y ∈ B, S.symmGauge (u - y) ≤ M := by
    intro u hu y hy
    let C₁ : Set X := { w : X | S.symmGauge (w - y) ≤ M }
    have hC₁_conv : Convex ℝ C₁ := by
      intro u₁ hu₁ u₂ hu₂ a b ha hb hab
      have hlin : (a • u₁ + b • u₂) - y = a • (u₁ - y) + b • (u₂ - y) := by
        calc
          (a • u₁ + b • u₂) - y = (a • u₁ + b • u₂) - (a + b) • y := by rw [hab, one_smul]
          _ = a • (u₁ - y) + b • (u₂ - y) := by module
      have hu₁' : S.symmGauge (u₁ - y) ≤ M := hu₁
      have hu₂' : S.symmGauge (u₂ - y) ≤ M := hu₂
      calc
        S.symmGauge ((a • u₁ + b • u₂) - y)
            = S.symmGauge (a • (u₁ - y) + b • (u₂ - y)) := by rw [hlin]
        _ ≤ S.symmGauge (a • (u₁ - y)) + S.symmGauge (b • (u₂ - y)) := hsub _ _
        _ = a * S.symmGauge (u₁ - y) + b * S.symmGauge (u₂ - y) := by
            rw [S.symmGauge_smul, S.symmGauge_smul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * M + b * M := by nlinarith
        _ = (a + b) * M := by ring
        _ = M := by rw [hab, one_mul]
    have hBC₁ : B ⊆ C₁ := fun x hx ↦ hM x hx y hy
    exact convexHull_min hBC₁ hC₁_conv hu
  intro u hu v hv
  let C₂ : Set X := { w : X | S.symmGauge (u - w) ≤ M }
  have hC₂_conv : Convex ℝ C₂ := by
    intro v₁ hv₁ v₂ hv₂ a b ha hb hab
    have hlin : u - (a • v₁ + b • v₂) = a • (u - v₁) + b • (u - v₂) := by
      calc
        u - (a • v₁ + b • v₂) = (a + b) • u - (a • v₁ + b • v₂) := by rw [hab, one_smul]
        _ = a • (u - v₁) + b • (u - v₂) := by module
    have hv₁' : S.symmGauge (u - v₁) ≤ M := hv₁
    have hv₂' : S.symmGauge (u - v₂) ≤ M := hv₂
    calc
      S.symmGauge (u - (a • v₁ + b • v₂))
          = S.symmGauge (a • (u - v₁) + b • (u - v₂)) := by rw [hlin]
      _ ≤ S.symmGauge (a • (u - v₁)) + S.symmGauge (b • (u - v₂)) := hsub _ _
      _ = a * S.symmGauge (u - v₁) + b * S.symmGauge (u - v₂) := by
          rw [S.symmGauge_smul, S.symmGauge_smul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * M + b * M := by nlinarith
      _ = (a + b) * M := by ring
      _ = M := by rw [hab, one_mul]
  have hBC₂ : B ⊆ C₂ := fun y hy ↦ hhalf u hu y hy
  exact convexHull_min hBC₂ hC₂_conv hv

/-- Under subadditivity of the symmetric gauge, the convex hull of an $S$-bounded set is
$S$-bounded. -/
lemma isSBounded_convexHull
    (hsub : S.IsSubadditiveSymmetricGauge) {B : Set X} (hbdd : S.IsSBounded B) :
    S.IsSBounded (convexHull ℝ B) := by
  rw [S.isSBounded_def] at hbdd ⊢
  obtain ⟨r, hr0, hr⟩ := hbdd
  refine ⟨r + 1, by linarith, fun u hu v hv ↦ ?_⟩
  have h1 : S.snorm 0 (u - v) (v - u) = S.symmGauge (u - v) := by
    rw [symmGauge_apply, neg_sub]
  rw [h1]
  have h2 := S.symmGauge_convexHull_le hsub (fun x hx y hy ↦ by
    have hxy : S.symmGauge (x - y) = S.snorm 0 (x - y) (y - x) := by
      rw [symmGauge_apply, neg_sub]
    rw [hxy]
    exact (hr x hx y hy).le) u hu v hv
  linarith

/-- Under subadditivity of the symmetric gauge, taking the convex hull preserves $S$-diameter:
$\delta^s(\mathrm{conv}(B)) = \delta^s(B)$. -/
theorem sDiam_convexHull
    (hsub : S.IsSubadditiveSymmetricGauge) {B : Set X} (hB : B.Nonempty) (hbdd : S.IsSBounded B) :
    S.sDiam (convexHull ℝ B) = S.sDiam B := by
  have hconv_ne : (convexHull ℝ B).Nonempty := hB.mono (subset_convexHull ℝ B)
  have hconv_bdd : S.IsSBounded (convexHull ℝ B) := S.isSBounded_convexHull hsub hbdd
  refine le_antisymm ?_ ?_
  · refine S.sDiam_le hconv_ne fun u hu v hv ↦ ?_
    have h1 : S.snorm 0 (u - v) (v - u) = S.symmGauge (u - v) := by
      rw [symmGauge_apply, neg_sub]
    rw [h1]
    exact S.symmGauge_convexHull_le hsub (fun x hx y hy ↦ by
      have hxy : S.symmGauge (x - y) = S.snorm 0 (x - y) (y - x) := by
        rw [symmGauge_apply, neg_sub]
      rw [hxy]
      exact S.snorm_le_sDiam hbdd hx hy) u hu v hv
  · exact S.sDiam_le hB fun x hx y hy ↦
      S.snorm_le_sDiam hconv_bdd (subset_convexHull ℝ B hx) (subset_convexHull ℝ B hy)

/-- Under subadditivity of the symmetric gauge, taking the $S$-closure preserves $S$-diameter:
$\delta^s(\overline{B}) = \delta^s(B)$. -/
theorem sDiam_sClosure
    (hsub : S.IsSubadditiveSymmetricGauge) {B : Set X} (hB : B.Nonempty) (hbdd : S.IsSBounded B) :
    S.sDiam (S.sClosure B) = S.sDiam B := by
  have hsub_ax := S.isSubadditiveSymmetricGauge_def.mp hsub
  have hB_sub : B ⊆ S.sClosure B := by
    intro x hx
    rw [S.mem_sClosure_iff]
    refine ⟨fun _ ↦ x, fun _ ↦ hx, ?_⟩
    rw [S.sConvergesTo_def]
    simp only [sub_self, snorm_zero, tendsto_const_nhds_iff]
  have hcl_ne : (S.sClosure B).Nonempty := hB.mono hB_sub
  have hcl_le : ∀ u ∈ S.sClosure B, ∀ v ∈ S.sClosure B, S.snorm 0 (u - v) (v - u) ≤ S.sDiam B := by
    intro u hu v hv
    rw [S.mem_sClosure_iff] at hu hv
    obtain ⟨useq, huseqB, huseq⟩ := hu
    obtain ⟨vseq, hvseqB, hvseq⟩ := hv
    rw [S.sConvergesTo_def] at huseq hvseq
    have hlim : Tendsto
        (fun n ↦ S.snorm 0 (useq n - u) (u - useq n) + S.sDiam B +
          S.snorm 0 (vseq n - v) (v - vseq n))
        atTop (𝓝 (0 + S.sDiam B + 0)) :=
      (huseq.add tendsto_const_nhds).add hvseq
    rw [zero_add, add_zero] at hlim
    refine ge_of_tendsto' hlim fun n ↦ ?_
    have h1 : S.snorm 0 (u - v) (v - u) = S.symmGauge (u - v) := by
      rw [symmGauge_apply, neg_sub]
    have hsplit : u - v = (u - useq n) + ((useq n - vseq n) + (vseq n - v)) := by abel
    have hneg_u : u - useq n = -(useq n - u) := (neg_sub _ _).symm
    have hu_symm : S.symmGauge (u - useq n) = S.snorm 0 (useq n - u) (u - useq n) := by
      rw [hneg_u, S.symmGauge_neg, symmGauge_apply, neg_sub]
    have huv_symm : S.symmGauge (useq n - vseq n) =
        S.snorm 0 (useq n - vseq n) (vseq n - useq n) := by
      rw [symmGauge_apply, neg_sub]
    have hv_symm : S.symmGauge (vseq n - v) = S.snorm 0 (vseq n - v) (v - vseq n) := by
      rw [symmGauge_apply, neg_sub]
    have htri1 := hsub_ax (u - useq n) ((useq n - vseq n) + (vseq n - v))
    have htri2 := hsub_ax (useq n - vseq n) (vseq n - v)
    have hdiam_n := S.snorm_le_sDiam hbdd (huseqB n) (hvseqB n)
    rw [h1, hsplit]
    linarith
  have hcl_bdd : S.IsSBounded (S.sClosure B) := by
    rw [S.isSBounded_def]
    refine ⟨S.sDiam B + 1, by linarith [S.sDiam_nonneg hB hbdd], fun u hu v hv ↦ ?_⟩
    linarith [hcl_le u hu v hv]
  exact le_antisymm (S.sDiam_le hcl_ne hcl_le)
    (S.sDiam_le hB fun x hx y hy ↦ S.snorm_le_sDiam hcl_bdd (hB_sub hx) (hB_sub hy))

/-- Under subadditivity of the symmetric gauge, sublevel sets `{u : X | S.sRadius A u ≤ r}`
of the $S$-radius are convex. -/
theorem convex_sRadius
    (hsub : S.IsSubadditiveSymmetricGauge) {A : Set X} (hA : A.Nonempty) (hbdd : S.IsSBounded A)
    (r : ℝ) :
    Convex ℝ { u : X | S.sRadius A u ≤ r } := by
  rw [S.isSubadditiveSymmetricGauge_def] at hsub
  intro u hu v hv a b ha hb hab
  refine S.sRadius_le hA (a • u + b • v) fun x hx ↦ ?_
  have h1 : S.snorm 0 ((a • u + b • v) - x) (x - (a • u + b • v)) =
      S.symmGauge ((a • u + b • v) - x) := by
    rw [symmGauge_apply, neg_sub]
  have hlin : (a • u + b • v) - x = a • (u - x) + b • (v - x) := by
    calc
      (a • u + b • v) - x = (a • u + b • v) - (a + b) • x := by rw [hab, one_smul]
      _ = a • (u - x) + b • (v - x) := by module
  have hu_x : S.symmGauge (u - x) ≤ r := by
    have hux : S.symmGauge (u - x) = S.snorm 0 (u - x) (x - u) := by
      rw [symmGauge_apply, neg_sub]
    rw [hux]
    exact (S.snorm_le_sRadius hA hbdd u hx).trans hu
  have hv_x : S.symmGauge (v - x) ≤ r := by
    have hvx : S.symmGauge (v - x) = S.snorm 0 (v - x) (x - v) := by
      rw [symmGauge_apply, neg_sub]
    rw [hvx]
    exact (S.snorm_le_sRadius hA hbdd v hx).trans hv
  calc
    S.snorm 0 ((a • u + b • v) - x) (x - (a • u + b • v))
        = S.symmGauge (a • (u - x) + b • (v - x)) := by rw [h1, hlin]
    _ ≤ S.symmGauge (a • (u - x)) + S.symmGauge (b • (v - x)) := hsub _ _
    _ = a * S.symmGauge (u - x) + b * S.symmGauge (v - x) := by
        rw [S.symmGauge_smul, S.symmGauge_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * r + b * r := by nlinarith
    _ = (a + b) * r := by ring
    _ = r := by rw [hab, one_mul]

/-- Under subadditivity of the symmetric gauge, sublevel sets `{u : X | S.sRadius A u ≤ r}`
of the $S$-radius are $S$-closed. -/
theorem isSClosed_sRadius
    (hsub : S.IsSubadditiveSymmetricGauge) {A : Set X} (hA : A.Nonempty) (hbdd : S.IsSBounded A)
    (r : ℝ) :
    S.IsSClosed { u : X | S.sRadius A u ≤ r } := by
  rw [S.isSubadditiveSymmetricGauge_def] at hsub
  rw [S.isSClosed_def]
  ext u
  rw [S.mem_sClosure_iff]
  constructor
  · intro hu
    refine ⟨fun _ ↦ u, fun _ ↦ hu, ?_⟩
    rw [S.sConvergesTo_def]
    simp only [sub_self, snorm_zero, tendsto_const_nhds_iff]
  · rintro ⟨useq, huseq, hconv⟩
    rw [S.sConvergesTo_def] at hconv
    have hlim : Tendsto (fun n ↦ S.snorm 0 (useq n - u) (u - useq n) + r) atTop (𝓝 (0 + r)) :=
      hconv.add tendsto_const_nhds
    rw [zero_add] at hlim
    refine ge_of_tendsto' hlim fun n ↦ ?_
    refine S.sRadius_le hA u fun x hx ↦ ?_
    have h1 : S.snorm 0 (u - x) (x - u) = S.symmGauge (u - x) := by
      rw [symmGauge_apply, neg_sub]
    have hsplit : u - x = (u - useq n) + (useq n - x) := by abel
    have hneg_u : u - useq n = -(useq n - u) := (neg_sub _ _).symm
    have hu_symm : S.symmGauge (u - useq n) = S.snorm 0 (useq n - u) (u - useq n) := by
      rw [hneg_u, S.symmGauge_neg, symmGauge_apply, neg_sub]
    have hx_symm : S.symmGauge (useq n - x) = S.snorm 0 (useq n - x) (x - useq n) := by
      rw [symmGauge_apply, neg_sub]
    have htri := hsub (u - useq n) (useq n - x)
    have hrad_n : S.snorm 0 (useq n - x) (x - useq n) ≤ r :=
      (S.snorm_le_sRadius hA hbdd (useq n) hx).trans (huseq n)
    rw [h1, hsplit]
    linarith

/-- Proposition 3.1 (repaired with explicit $S$-boundedness and subadditive symmetric
gauge hypotheses): if $X$ is a reflexive $S$-Banach space with subadditive symmetric gauge and
$A \subseteq X$ is nonempty, $S$-closed, $S$-bounded, and convex, then the $S$-Chebyshev center
$C^s(A)$ is nonempty, $S$-closed, and convex. -/
theorem sChebyshevCenter_nonempty_isSClosed_convex
    (hrefl : S.IsReflexiveSBanach) (hsub : S.IsSubadditiveSymmetricGauge)
    {A : Set X} (hA : A.Nonempty) (hclosed : S.IsSClosed A) (hbdd : S.IsSBounded A)
    (hconv : Convex ℝ A) :
    (S.sChebyshevCenter A).Nonempty ∧ S.IsSClosed (S.sChebyshevCenter A) ∧
      Convex ℝ (S.sChebyshevCenter A) := by
  let r₀ := S.sChebyshevRadius A
  have hchar : S.sChebyshevCenter A = A ∩ { u : X | S.sRadius A u ≤ r₀ } := by
    ext u
    rw [S.mem_sChebyshevCenter_iff, mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun ⟨hu, hrad⟩ ↦ ⟨hu, hrad.le⟩, fun ⟨hu, hle⟩ ↦ ?_⟩
    exact ⟨hu, le_antisymm hle (S.sChebyshevRadius_le_sRadius hA hbdd hu)⟩
  let K (n : ℕ) : Set X := A ∩ { u : X | S.sRadius A u ≤ r₀ + 1 / ((n : ℝ) + 1) }
  have hK_anti : Antitone K := by
    intro m n hmn u hu
    have hu_le : S.sRadius A u ≤ r₀ + 1 / ((n : ℝ) + 1) := hu.2
    have hstep : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
      gcongr
    have hu_le' : S.sRadius A u ≤ r₀ + 1 / ((m : ℝ) + 1) := by linarith
    exact ⟨hu.1, hu_le'⟩
  have hK_props :
      ∀ n, (K n).Nonempty ∧ S.IsSBounded (K n) ∧ S.IsSClosed (K n) ∧ Convex ℝ (K n) := by
    intro n
    have hKn_ne : (K n).Nonempty := by
      have hlt : r₀ < r₀ + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right r₀ (by positivity)
      have hlt' : sInf { r : ℝ | ∃ u ∈ A, r = S.sRadius A u } < r₀ + 1 / ((n : ℝ) + 1) := by
        simpa only [r₀, S.sChebyshevRadius_def] using hlt
      obtain ⟨r, ⟨u, huA, rfl⟩, hur⟩ :=
        exists_lt_of_csInf_lt (S.sChebyshevRadius_set_nonempty hA) hlt'
      have hur_le : S.sRadius A u ≤ r₀ + 1 / ((n : ℝ) + 1) := hur.le
      exact ⟨u, huA, hur_le⟩
    have hKn_bdd : S.IsSBounded (K n) := by
      rw [S.isSBounded_def] at hbdd ⊢
      obtain ⟨R, hR0, hR⟩ := hbdd
      exact ⟨R, hR0, fun x hx y hy ↦ hR x hx.1 y hy.1⟩
    have hKn_closed : S.IsSClosed (K n) := by
      let : NormedAddCommGroup X := S.canonicalNormedAddCommGroup
      exact S.isSClosed_iff_isClosed.mpr
        ((S.isSClosed_iff_isClosed.mp hclosed).inter
          (S.isSClosed_iff_isClosed.mp (S.isSClosed_sRadius hsub hA hbdd _)))
    have hKn_conv : Convex ℝ (K n) :=
      hconv.inter (S.convex_sRadius hsub hA hbdd _)
    exact ⟨hKn_ne, hKn_bdd, hKn_closed, hKn_conv⟩
  have hcomp : S.IsSComplete := by
    let : NormedAddCommGroup X := S.canonicalNormedAddCommGroup
    exact S.isSComplete_iff_completeSpace.mpr (S.isReflexiveSBanach_def ▸ hrefl).1
  obtain ⟨u₀, hu₀⟩ := (S.sBanach_reflexive_iff hcomp).mp hrefl K hK_anti hK_props
  have hu₀A : u₀ ∈ A := (mem_iInter.mp hu₀ 0).1
  have hu₀_rad : S.sRadius A u₀ ≤ r₀ := by
    have hlim : Tendsto (fun n : ℕ ↦ r₀ + 1 / ((n : ℝ) + 1)) atTop (𝓝 (r₀ + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at hlim
    refine ge_of_tendsto' hlim fun n ↦ (mem_iInter.mp hu₀ n).2
  have hcenter_ne : (S.sChebyshevCenter A).Nonempty := by
    rw [hchar]
    exact ⟨u₀, hu₀A, hu₀_rad⟩
  have hcenter_closed : S.IsSClosed (S.sChebyshevCenter A) := by
    let : NormedAddCommGroup X := S.canonicalNormedAddCommGroup
    rw [hchar]
    exact S.isSClosed_iff_isClosed.mpr
      ((S.isSClosed_iff_isClosed.mp hclosed).inter
        (S.isSClosed_iff_isClosed.mp (S.isSClosed_sRadius hsub hA hbdd r₀)))
  have hcenter_conv : Convex ℝ (S.sChebyshevCenter A) := by
    rw [hchar]
    exact hconv.inter (S.convex_sRadius hsub hA hbdd r₀)
  exact ⟨hcenter_ne, hcenter_closed, hcenter_conv⟩

end ChebyshevGeometry

end SNormedSpace

end Papers.arxiv_2105_13129

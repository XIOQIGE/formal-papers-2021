module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David McCarthy, Kalle Mikkola, Teruji
   Thomas, "Expected utility theory on mixture spaces without the completeness axiom",
   arXiv:2102.06898 (v1), https://arxiv.org/abs/2102.06898. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.SetTheory.Cardinal.Continuum
public import Papers.arxiv_2102_06898.ArchimedeanFaces
public import Papers.arxiv_2102_06898.ConeCharacterization
public import Papers.arxiv_2102_06898.EfficientEmbedding
public import Papers.arxiv_2102_06898.MixturePreorder
public import Papers.arxiv_2102_06898.MixtureSpace
public import Papers.arxiv_2102_06898.PositiveCone

/-!
# Dimension Transfer and Probability-Measure Mixture Dimensions

This module formalizes the Section 3.1 dimension-transfer remark and Footnote `\label{n:SB DMO}`
(together with the dimension analysis of Borel probability measures `P(X)` from Section 2) in
McCarthy, Mikkola, and Thomas (`arXiv:2102.06898v1`, Sections 2 and 3.1):
1. `exists_mixturePreorder_of_mixDim_eq`: any mixture space `M'` of the same mixture dimension as
   `(M, ≤)` admits a mixture preorder with order-isomorphic Archimedean classes that preserves
   `MC` and `MR` (Section 3.1 Remark).
2. `mixDim_Ioo`, `mixDim_stdSimplex_finite`: `mixDim (0, 1) = 1` and
   `mixDim (Convexity.StdSimplex ℝ X) = |X| - 1` for finite nonempty `X` (`\label{n:SB DMO}`).
3. `instMixtureSpaceProbabilityMeasure`, `aleph0_lt_mixDim_probabilityMeasure`: the mixture space
   of probability measures `MeasureTheory.ProbabilityMeasure X` has uncountable mixture dimension
   whenever `X` is infinite with measurable singletons.

## Main declarations

* `exists_mixturePreorder_of_mixDim_eq`: Section 3.1 dimension-transfer remark.
* `mixDim_Ioo`, `mixDim_stdSimplex_finite`: finite-dimensional examples in `\label{n:SB DMO}`.
* `instMixtureSpaceProbabilityMeasure`: canonical mixture structure on
  `MeasureTheory.ProbabilityMeasure X`.
* `aleph0_lt_mixDim_probabilityMeasure`: `Cardinal.aleph0 < mixDim (ProbabilityMeasure X)` for
  infinite `X` with measurable singletons (`main.tex` line 1067).

## Source correspondence

* `main.tex`:
  * Section 2, Footnote `\label{n:SB DMO}` (lines 1062–1071): `mixDim_Ioo`,
    `mixDim_stdSimplex_finite`, `instMixtureSpaceProbabilityMeasure`,
    `aleph0_lt_mixDim_probabilityMeasure`.
  * Section 3.1 (lines 1251–1253): `exists_mixturePreorder_of_mixDim_eq`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06898

open Set unitInterval

universe u v

section DimensionTransfer

/-- Section 3.1 Remark (`main.tex` line 1251): if `(M, ≤)` is a preordered mixture space and `M'`
is any mixture space of the same mixture dimension, then `M'` admits a mixture preorder with the
same Archimedean structure as `M` that satisfies `MC` (resp. `MR`) if and only if `M` does. -/
theorem exists_mixturePreorder_of_mixDim_eq
    (M : Type u) (M' : Type v) [MixtureSpace M] [MixtureSpace M']
    [Preorder M] [IsMixturePreorder M]
    (hdim : Cardinal.lift.{v, u} (mixDim M) = Cardinal.lift.{u, v} (mixDim M')) :
    ∃ (P' : Preorder M') (_ : @IsMixturePreorder M' _ P'),
      Nonempty (ArchimedeanClass M ≃o @ArchimedeanClass M' _ P' _) ∧
      (IsMixtureContinuous M ↔ @IsMixtureContinuous M' _ P') ∧
      (HasMultiRep M ↔ @HasMultiRep M' _ P') := by
  let e := EfficientEmbedding.canonicalEfficientEmbedding M
  let V := EfficientEmbedding.EfficientVectorSpace M
  let e' := EfficientEmbedding.canonicalEfficientEmbedding M'
  let V' := EfficientEmbedding.EfficientVectorSpace M'
  let b := Module.Basis.ofVectorSpace ℝ V
  let b' := Module.Basis.ofVectorSpace ℝ V'
  have h1 : Cardinal.lift.{v, u} (mixDim M) = Cardinal.lift.{v, u} (Module.rank ℝ V) :=
    congrArg Cardinal.lift.{v, u} (mixDim_eq_rank e)
  have h2 : Cardinal.lift.{u, v} (mixDim M') = Cardinal.lift.{u, v} (Module.rank ℝ V') :=
    congrArg Cardinal.lift.{u, v} (mixDim_eq_rank e')
  have hrank :
      Cardinal.lift.{v, u} (Module.rank ℝ V) = Cardinal.lift.{u, v} (Module.rank ℝ V') :=
    h1.symm.trans (hdim.trans h2)
  have hb1 : Cardinal.lift.{v, u} (Cardinal.mk (Module.Basis.ofVectorSpaceIndex ℝ V)) =
      Cardinal.lift.{v, u} (Module.rank ℝ V) :=
    Cardinal.lift_inj.mpr b.mk_eq_rank''
  have hb2 : Cardinal.lift.{u, v} (Cardinal.mk (Module.Basis.ofVectorSpaceIndex ℝ V')) =
      Cardinal.lift.{u, v} (Module.rank ℝ V') :=
    Cardinal.lift_inj.mpr b'.mk_eq_rank''
  obtain ⟨e_idx⟩ := Cardinal.lift_mk_eq'.mp (hb1.trans (hrank.trans hb2.symm))
  let Φ : V ≃ₗ[ℝ] V' := b.equiv b' e_idx
  let C := positiveCone e
  let C' : PointedCone ℝ V' :=
    { carrier := Φ '' (C : Set V)
      zero_mem' := ⟨0, C.zero_mem, map_zero Φ⟩
      add_mem' := by
        rintro _ _ ⟨u, hu, rfl⟩ ⟨w, hw, rfl⟩
        exact ⟨u + w, C.add_mem hu hw, map_add Φ u w⟩
      smul_mem' := by
        rintro c _ ⟨u, hu, rfl⟩
        exact ⟨(c : ℝ) • u, C.smul_mem c.2 hu, map_smul Φ (c : ℝ) u⟩ }
  have hC'_iff : ∀ w : V', w ∈ C' ↔ Φ.symm w ∈ C := fun w ↦ by
    constructor
    · rintro ⟨u, hu, rfl⟩
      simpa using hu
    · intro hw
      exact ⟨Φ.symm w, hw, Φ.apply_symm_apply w⟩
  let P' := preorderInduced e' C'
  have hP' : @IsMixturePreorder M' _ P' := isMixturePreorder_preorderInduced e' C'
  refine ⟨P', hP', ?_, ?_, ?_⟩
  · let isoM := archimedeanClassOrderIsoRegularFaceDual e
    let isoM' := @archimedeanClassOrderIsoRegularFaceDual M' _ P' hP' V' _ _ e'
    let pos' := @positiveCone M' V' _ _ _ e' P' hP'
    have hpos'_eq : pos' = C' := (mixturePreorderEquivPositiveCone e').right_inv C'
    have hsf : ∀ (u : V) (hu : u ∈ C) (w : V'),
        w ∈ smallestFace pos' (show Φ u ∈ pos' from hpos'_eq ▸ ⟨u, hu, rfl⟩) ↔
          Φ.symm w ∈ smallestFace C hu := by
      intro u hu w
      rw [mem_smallestFace_iff, mem_smallestFace_iff, hpos'_eq, hC'_iff]
      refine and_congr Iff.rfl
        ⟨fun ⟨l, hl, hsub⟩ ↦ ⟨l, hl, ?_⟩, fun ⟨l, hl, hsub⟩ ↦ ⟨l, hl, ?_⟩⟩
      · have hsub' := (hC'_iff _).mp hsub
        simpa [map_sub, map_smul] using hsub'
      · rw [hC'_iff]
        simpa [map_sub, map_smul] using hsub
    let isoRF : RegularFace C ≃o RegularFace pos' :=
      { toFun := fun F ↦
          let u := Classical.choose F.2
          let hu : u ∈ C := Classical.choose (Classical.choose_spec F.2)
          have hmem : Φ u ∈ pos' := hpos'_eq ▸ ⟨u, hu, rfl⟩
          ⟨smallestFace pos' hmem, ⟨Φ u, hmem, rfl⟩⟩
        invFun := fun G ↦
          let w := Classical.choose G.2
          let hw : w ∈ pos' := Classical.choose (Classical.choose_spec G.2)
          have hsw : Φ.symm w ∈ C := (hC'_iff w).mp (hpos'_eq ▸ hw)
          ⟨smallestFace C hsw, ⟨Φ.symm w, hsw, rfl⟩⟩
        left_inv := fun F ↦ by
          apply RegularFace.ext
          dsimp only
          let u := Classical.choose F.2
          let hu : u ∈ C := Classical.choose (Classical.choose_spec F.2)
          have hFu : F.1 = smallestFace C hu := Classical.choose_spec (Classical.choose_spec F.2)
          have hmem : Φ u ∈ pos' := hpos'_eq ▸ ⟨u, hu, rfl⟩
          let F' : RegularFace pos' := ⟨smallestFace pos' hmem, ⟨Φ u, hmem, rfl⟩⟩
          let w := Classical.choose F'.2
          let hw : w ∈ pos' := Classical.choose (Classical.choose_spec F'.2)
          have hFw : F'.1 = smallestFace pos' hw :=
            Classical.choose_spec (Classical.choose_spec F'.2)
          have hsw : Φ.symm w ∈ C := (hC'_iff w).mp (hpos'_eq ▸ hw)
          change smallestFace C hsw = F.1
          rw [hFu]
          ext z
          have h1 : Φ z ∈ smallestFace pos' hw ↔ Φ z ∈ smallestFace pos' hmem := by
            change Φ z ∈ (smallestFace pos' hw : PointedCone ℝ V') ↔
              Φ z ∈ (F'.1 : PointedCone ℝ V')
            rw [hFw]
          have h2 : Φ z ∈ smallestFace pos' hw ↔ z ∈ smallestFace C hsw := by
            have h3 := hsf (Φ.symm w) hsw (Φ z)
            have h4 : smallestFace pos'
                (show Φ (Φ.symm w) ∈ pos' from hpos'_eq ▸ ⟨Φ.symm w, hsw, rfl⟩) =
                smallestFace pos' hw := by
              ext y
              rw [mem_smallestFace_iff, mem_smallestFace_iff]
              simp
            rw [h4] at h3
            simpa using h3
          exact h2.symm.trans (h1.trans (by simpa using hsf u hu (Φ z)))
        right_inv := fun G ↦ by
          apply RegularFace.ext
          dsimp only
          let w := Classical.choose G.2
          let hw : w ∈ pos' := Classical.choose (Classical.choose_spec G.2)
          have hGw : G.1 = smallestFace pos' hw :=
            Classical.choose_spec (Classical.choose_spec G.2)
          have hsw : Φ.symm w ∈ C := (hC'_iff w).mp (hpos'_eq ▸ hw)
          let G' : RegularFace C := ⟨smallestFace C hsw, ⟨Φ.symm w, hsw, rfl⟩⟩
          let u := Classical.choose G'.2
          let hu : u ∈ C := Classical.choose (Classical.choose_spec G'.2)
          have hGu : G'.1 = smallestFace C hu :=
            Classical.choose_spec (Classical.choose_spec G'.2)
          change smallestFace pos' (show Φ u ∈ pos' from hpos'_eq ▸ ⟨u, hu, rfl⟩) = G.1
          rw [hGw]
          ext z
          rw [hsf u hu z, ← hGu]
          change Φ.symm z ∈ smallestFace C hsw ↔ z ∈ smallestFace pos' hw
          rw [← hsf (Φ.symm w) hsw z, mem_smallestFace_iff, mem_smallestFace_iff]
          simp
        map_rel_iff' := fun {F₁ F₂} ↦ by
          dsimp only
          let u₁ := Classical.choose F₁.2
          let hu₁ : u₁ ∈ C := Classical.choose (Classical.choose_spec F₁.2)
          have hF₁ : F₁.1 = smallestFace C hu₁ :=
            Classical.choose_spec (Classical.choose_spec F₁.2)
          let u₂ := Classical.choose F₂.2
          let hu₂ : u₂ ∈ C := Classical.choose (Classical.choose_spec F₂.2)
          have hF₂ : F₂.1 = smallestFace C hu₂ :=
            Classical.choose_spec (Classical.choose_spec F₂.2)
          have hm₁ : Φ u₁ ∈ pos' := hpos'_eq ▸ ⟨u₁, hu₁, rfl⟩
          have hm₂ : Φ u₂ ∈ pos' := hpos'_eq ▸ ⟨u₂, hu₂, rfl⟩
          change (smallestFace pos' hm₁ : PointedCone ℝ V') ≤ smallestFace pos' hm₂ ↔ F₁ ≤ F₂
          change (∀ z, z ∈ smallestFace pos' hm₁ → z ∈ smallestFace pos' hm₂) ↔
            ∀ z, z ∈ F₁.1 → z ∈ F₂.1
          rw [hF₁, hF₂]
          constructor
          · intro h z hz
            have hz' := (hsf u₁ hu₁ (Φ z)).mpr (by simpa using hz)
            exact (by simpa using (hsf u₂ hu₂ (Φ z)).mp (h (Φ z) hz'))
          · intro h z hz
            exact (hsf u₂ hu₂ z).mpr (h (Φ.symm z) ((hsf u₁ hu₁ z).mp hz)) }
    exact ⟨(isoM.trans isoRF.dual).trans isoM'.symm⟩
  · rw [isMixtureContinuous_iff_isAlgebraicallyClosed e,
      @isMixtureContinuous_iff_isAlgebraicallyClosed M' V' _ _ _ e' P' hP']
    have hpos'_eq : (@positiveCone M' V' _ _ _ e' P' hP' : Set V') = (C' : Set V') :=
      congrArg SetLike.coe ((mixturePreorderEquivPositiveCone e').right_inv C')
    rw [hpos'_eq, isAlgebraicallyClosed_iff, isAlgebraicallyClosed_iff]
    constructor
    · intro halg v' w' hseg
      rw [SetLike.mem_coe, hC'_iff]
      apply halg (Φ.symm v') (Φ.symm w')
      intro α hα0 hα1
      have hmem := hseg α hα0 hα1
      rw [SetLike.mem_coe, hC'_iff] at hmem
      simpa [map_add, map_smul] using hmem
    · intro halg v w hseg
      have hv' : Φ v ∈ (C' : Set V') := by
        apply halg (Φ v) (Φ w)
        intro α hα0 hα1
        rw [SetLike.mem_coe, hC'_iff]
        simpa [map_add, map_smul] using hseg α hα0 hα1
      rw [SetLike.mem_coe, hC'_iff] at hv'
      simpa using hv'
  · rw [hasMultiRep_iff_isWeaklyClosed e,
      @hasMultiRep_iff_isWeaklyClosed M' V' _ _ _ e' P' hP']
    have hpos'_eq : (@positiveCone M' V' _ _ _ e' P' hP' : Set V') = (C' : Set V') :=
      congrArg SetLike.coe ((mixturePreorderEquivPositiveCone e').right_inv C')
    rw [hpos'_eq]
    have hcont₁ : @Continuous (WeakBilin (dualEvalPairing V))
        (WeakBilin (dualEvalPairing V')) _ _ (fun x ↦ Φ x) :=
      WeakBilin.continuous_of_continuous_eval (B := dualEvalPairing V') fun g ↦
        WeakBilin.eval_continuous (dualEvalPairing V) (g.comp Φ.toLinearMap)
    have hcont₂ : @Continuous (WeakBilin (dualEvalPairing V'))
        (WeakBilin (dualEvalPairing V)) _ _ (fun x ↦ Φ.symm x) :=
      WeakBilin.continuous_of_continuous_eval (B := dualEvalPairing V) fun f ↦
        WeakBilin.eval_continuous (dualEvalPairing V') (f.comp Φ.symm.toLinearMap)
    let CW : Set (WeakBilin (dualEvalPairing V)) := (C : Set V)
    let CW' : Set (WeakBilin (dualEvalPairing V')) := (C' : Set V')
    constructor
    · intro hcl
      have hpre : CW' = (fun x : WeakBilin (dualEvalPairing V') ↦ Φ.symm x) ⁻¹' CW := by
        ext w'
        exact hC'_iff w'
      change IsClosed CW'
      rw [hpre]
      exact IsClosed.preimage hcont₂ hcl
    · intro hcl
      have hpre : CW = (fun x : WeakBilin (dualEvalPairing V) ↦ Φ x) ⁻¹' CW' := by
        ext w
        let w' : V := w
        change w' ∈ C ↔ Φ w' ∈ C'
        rw [hC'_iff (Φ w'), Φ.symm_apply_apply]
      change IsClosed CW
      rw [hpre]
      exact IsClosed.preimage hcont₁ hcl

end DimensionTransfer

section FiniteDimExamples

/-- Footnote `\label{n:SB DMO}`: `(0, 1)` is a 1-dimensional mixture space. -/
theorem mixDim_Ioo : mixDim (Set.Ioo (0 : ℝ) 1) = 1 := by
  let e : EfficientEmbedding (Set.Ioo (0 : ℝ) 1) ℝ :=
    { toFun := Subtype.val
      map_mix' := fun x y α ↦ by
        simp only [MixtureSpace.Ioo_mix_val, smul_eq_mul]
      injective' := Subtype.val_injective
      span_sub_eq_top' := by
        rw [eq_top_iff]
        intro r _
        let a : Set.Ioo (0 : ℝ) 1 := ⟨3 / 4, by norm_num, by norm_num⟩
        let b : Set.Ioo (0 : ℝ) 1 := ⟨1 / 4, by norm_num, by norm_num⟩
        have hhalf : (1 / 2 : ℝ) = a.1 - b.1 := by norm_num [a, b]
        have hr : r = (2 * r) • (a.1 - b.1) := by
          rw [← hhalf, smul_eq_mul]
          ring
        rw [hr]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, b, rfl⟩) }
  rw [mixDim_eq_rank e, Module.rank_self]

/-- Footnote `\label{n:SB DMO}`: for any finite nonempty type `X`, the standard simplex
`Convexity.StdSimplex ℝ X` has mixture dimension `|X| - 1`. -/
theorem mixDim_stdSimplex_finite (X : Type u) [Fintype X] [Nonempty X] :
    mixDim (Convexity.StdSimplex ℝ X) = ((Fintype.card X - 1 : ℕ) : Cardinal.{u}) := by
  classical
  let L : (X → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∑ x : X, f x
      map_add' := fun f g ↦ Finset.sum_add_distrib
      map_smul' := fun c f ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum] }
  let V := LinearMap.ker L
  let x₀ : X := Classical.arbitrary X
  let e : EfficientEmbedding (Convexity.StdSimplex ℝ X) V :=
    { toFun := fun p ↦
        ⟨fun x ↦ p.weights x - if x = x₀ then (1 : ℝ) else 0, by
          change ∑ x : X, (p.weights x - if x = x₀ then (1 : ℝ) else 0) = 0
          rw [Finset.sum_sub_distrib, p.total_of_fintype, Finset.sum_ite_eq']
          simp⟩
      map_mix' := fun p q α ↦ by
        ext x
        change (MixtureSpace.mix p q α).weights x - (if x = x₀ then (1 : ℝ) else 0) =
          (α : ℝ) * (p.weights x - (if x = x₀ then (1 : ℝ) else 0)) +
          (1 - (α : ℝ)) * (q.weights x - (if x = x₀ then (1 : ℝ) else 0))
        rw [MixtureSpace.stdSimplex_mix_apply]
        ring
      injective' := fun p q hpq ↦ by
        ext x
        have hx := congrArg (fun v : V ↦ (v.1 : X → ℝ) x) hpq
        dsimp only at hx
        linarith
      span_sub_eq_top' := by
        rw [eq_top_iff]
        rintro ⟨f, hf⟩ _
        have hf0 : ∑ x : X, f x = 0 := hf
        let p₀ : Convexity.StdSimplex ℝ X := Convexity.StdSimplex.single x₀
        have hrep : (⟨f, hf⟩ : V) =
            ∑ x : X, f x • (
              ⟨fun y ↦ (Convexity.StdSimplex.single (R := ℝ) x).weights y -
                  if y = x₀ then (1 : ℝ) else 0, by
                change ∑ y : X, ((Convexity.StdSimplex.single (R := ℝ) x).weights y -
                    if y = x₀ then (1 : ℝ) else 0) = 0
                rw [Finset.sum_sub_distrib,
                  (Convexity.StdSimplex.single (R := ℝ) x).total_of_fintype,
                  Finset.sum_ite_eq']
                simp⟩ -
              ⟨fun y ↦ p₀.weights y - if y = x₀ then (1 : ℝ) else 0, by
                change ∑ y : X, (p₀.weights y - if y = x₀ then (1 : ℝ) else 0) = 0
                rw [Finset.sum_sub_distrib, p₀.total_of_fintype, Finset.sum_ite_eq']
                simp⟩) := by
          ext y
          simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_sub,
            Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
            Convexity.StdSimplex.weights_single, p₀]
          have hsub : ∀ x : X, (Finsupp.single x (1 : ℝ) y - if y = x₀ then 1 else 0) -
              (Finsupp.single x₀ (1 : ℝ) y - if y = x₀ then 1 else 0) =
              (if y = x then (1 : ℝ) else 0) - (if y = x₀ then 1 else 0) := fun x ↦ by
            simp only [Finsupp.single_apply, eq_comm]
            ring
          simp_rw [hsub, mul_sub]
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hf0, zero_mul, sub_zero]
          have hsing : ∀ x : X, f x * (if y = x then (1 : ℝ) else 0) =
              if x = y then f x else 0 := fun x ↦ by
            by_cases h : x = y
            · subst h; simp
            · simp [h, Ne.symm h]
          simp_rw [hsing, Finset.sum_ite_eq']
          simp
        rw [hrep]
        refine Submodule.sum_mem _ fun x _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨Convexity.StdSimplex.single x, p₀, rfl⟩) }
  have hL_range : LinearMap.range L = ⊤ := by
    rw [eq_top_iff]
    intro r _
    refine ⟨fun x ↦ if x = x₀ then r else 0, ?_⟩
    change ∑ x : X, (if x = x₀ then r else 0) = r
    simp [Finset.sum_ite_eq']
  have hfin_V : Module.Finite ℝ V := inferInstance
  have hrk : Module.finrank ℝ (LinearMap.range L) + Module.finrank ℝ V =
      Module.finrank ℝ (X → ℝ) :=
    LinearMap.finrank_range_add_finrank_ker L
  rw [hL_range, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at hrk
  have hfinV_eq : Module.finrank ℝ V = Fintype.card X - 1 := by omega
  rw [mixDim_eq_rank e, ← Module.finrank_eq_rank, hfinV_eq]

end FiniteDimExamples

section ProbabilityMeasureSpace

open MeasureTheory

/-- Canonical mixture structure on the space `MeasureTheory.ProbabilityMeasure X` of probability
measures on a measurable nonempty space `X`. -/
noncomputable instance instMixtureSpaceProbabilityMeasure (X : Type u)
    [MeasurableSpace X] [Nonempty X] :
    MixtureSpace (ProbabilityMeasure X) where
  nonempty := ⟨⟨Measure.dirac (Classical.arbitrary X), Measure.dirac.isProbabilityMeasure⟩⟩
  mix p q α :=
    ⟨ENNReal.ofReal (α : ℝ) • (p : Measure X) + ENNReal.ofReal (1 - (α : ℝ)) • (q : Measure X),
      { measure_univ := by
          rw [add_apply, smul_apply, smul_apply,
            measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
            ← ENNReal.ofReal_add α.2.1 (sub_nonneg.mpr α.2.2), add_sub_cancel,
            ENNReal.ofReal_one] }⟩
  mix_symm p q α := by
    apply ProbabilityMeasure.toMeasure_injective
    change ENNReal.ofReal (α : ℝ) • (p : Measure X) +
        ENNReal.ofReal (1 - (α : ℝ)) • (q : Measure X) =
      ENNReal.ofReal ((unitInterval.symm α : unitInterval) : ℝ) • (q : Measure X) +
        ENNReal.ofReal (1 - ((unitInterval.symm α : unitInterval) : ℝ)) • (p : Measure X)
    rw [coe_symm_eq, sub_sub_cancel, add_comm]
  mix_self p α := by
    apply ProbabilityMeasure.toMeasure_injective
    refine Measure.ext fun s _ ↦ ?_
    change (ENNReal.ofReal (α : ℝ) • (p : Measure X) +
        ENNReal.ofReal (1 - (α : ℝ)) • (p : Measure X)) s = (p : Measure X) s
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ← add_mul, ← ENNReal.ofReal_add α.2.1 (sub_nonneg.mpr α.2.2), add_sub_cancel,
      ENNReal.ofReal_one, one_mul]
  mix_left_cancel p q r α hα heq := by
    apply ProbabilityMeasure.toMeasure_injective
    refine Measure.ext fun s _ ↦ ?_
    have hmeas := congrArg (fun ν : ProbabilityMeasure X ↦ (ν : Measure X) s) heq
    change (ENNReal.ofReal (α : ℝ) • (p : Measure X) +
          ENNReal.ofReal (1 - (α : ℝ)) • (r : Measure X)) s =
        (ENNReal.ofReal (α : ℝ) • (q : Measure X) +
          ENNReal.ofReal (1 - (α : ℝ)) • (r : Measure X)) s at hmeas
    simp only [add_apply, smul_apply, smul_eq_mul] at hmeas
    have hr_ne_top : ENNReal.ofReal (1 - (α : ℝ)) * (r : Measure X) s ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (r : Measure X) s)
    have hmul : ENNReal.ofReal (α : ℝ) * (p : Measure X) s =
        ENNReal.ofReal (α : ℝ) * (q : Measure X) s :=
      WithTop.add_right_cancel hr_ne_top hmeas
    have hα_pos : (0 : ℝ) < (α : ℝ) :=
      lt_of_le_of_ne α.2.1 (fun hz ↦ hα (Subtype.ext hz.symm))
    have ha_ne0 : ENNReal.ofReal (α : ℝ) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hα_pos).ne'
    exact (ENNReal.mul_right_inj ha_ne0 ENNReal.ofReal_ne_top).mp hmul
  mix_assoc p q r α β h := by
    apply ProbabilityMeasure.toMeasure_injective
    refine Measure.ext fun s _ ↦ ?_
    change (ENNReal.ofReal (α : ℝ) • (p : Measure X) +
          ENNReal.ofReal (1 - (α : ℝ)) • (ENNReal.ofReal (β : ℝ) • (q : Measure X) +
            ENNReal.ofReal (1 - (β : ℝ)) • (r : Measure X))) s =
        (ENNReal.ofReal ((MixtureSpace.mixCombine α β : unitInterval) : ℝ) •
          (ENNReal.ofReal ((MixtureSpace.mixRatio α β : unitInterval) : ℝ) • (p : Measure X) +
            ENNReal.ofReal (1 - ((MixtureSpace.mixRatio α β : unitInterval) : ℝ)) •
              (q : Measure X)) +
          ENNReal.ofReal (1 - ((MixtureSpace.mixCombine α β : unitInterval) : ℝ)) •
            (r : Measure X)) s
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [MixtureSpace.coe_mixRatio h, MixtureSpace.coe_mixCombine]
    have hd_pos : 0 < (α : ℝ) + (β : ℝ) - (α : ℝ) * (β : ℝ) := by
      have hp := MixtureSpace.mixCombine_pos h
      rw [MixtureSpace.coe_mixCombine] at hp
      exact hp
    have hcomb_nonneg : 0 ≤ (α : ℝ) + (β : ℝ) - (α : ℝ) * (β : ℝ) := hd_pos.le
    have h1comb_nonneg : 0 ≤ 1 - ((α : ℝ) + (β : ℝ) - (α : ℝ) * (β : ℝ)) := by
      have h3 : 1 - ((α : ℝ) + (β : ℝ) - (α : ℝ) * (β : ℝ)) =
          (1 - (α : ℝ)) * (1 - (β : ℝ)) := by ring
      rw [h3]
      exact mul_nonneg (sub_nonneg.mpr α.2.2) (sub_nonneg.mpr β.2.2)
    have hrat_eq1 : ((α : ℝ) + (β : ℝ) - (α : ℝ) * (β : ℝ)) *
        ((α : ℝ) / ((α : ℝ) + (β : ℝ) - (α : ℝ) * (β : ℝ))) = (α : ℝ) := by
      field_simp [hd_pos.ne']
    have hrat_eq2 : ((α : ℝ) + (β : ℝ) - (α : ℝ) * (β : ℝ)) *
        (1 - (α : ℝ) / ((α : ℝ) + (β : ℝ) - (α : ℝ) * (β : ℝ))) =
        (1 - (α : ℝ)) * (β : ℝ) := by
      field_simp [hd_pos.ne']
      ring
    have h3 : 1 - ((α : ℝ) + (β : ℝ) - (α : ℝ) * (β : ℝ)) =
        (1 - (α : ℝ)) * (1 - (β : ℝ)) := by ring
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr α.2.2),
      ← ENNReal.ofReal_mul (sub_nonneg.mpr α.2.2),
      ← ENNReal.ofReal_mul hcomb_nonneg,
      ← ENNReal.ofReal_mul hcomb_nonneg,
      hrat_eq1, hrat_eq2, h3]
    ring

@[simp]
theorem probabilityMeasure_mix_apply (X : Type u) [MeasurableSpace X] [Nonempty X]
    (p q : ProbabilityMeasure X) (α : unitInterval) {s : Set X} :
    ((MixtureSpace.mix p q α : ProbabilityMeasure X) : Measure X) s =
      ENNReal.ofReal (α : ℝ) * (p : Measure X) s +
        ENNReal.ofReal (1 - (α : ℝ)) * (q : Measure X) s := by
  change (ENNReal.ofReal (α : ℝ) • (p : Measure X) +
      ENNReal.ofReal (1 - (α : ℝ)) • (q : Measure X)) s = _
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]

/-- Geometric probability distribution `∑' n, (1 - t) t^n δ_{ι (n + 1)}` on `X`. -/
private noncomputable def geomProbMeasure {X : Type u} [MeasurableSpace X]
    (ι : ℕ ↪ X) (t : Set.Ioo (0 : ℝ) 1) : ProbabilityMeasure X :=
  ⟨Measure.sum (fun n : ℕ ↦
      ENNReal.ofReal ((1 - t.1) * t.1 ^ n) • Measure.dirac (ι (n + 1))),
    { measure_univ := by
        rw [Measure.sum_apply _ MeasurableSet.univ]
        simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
        have hnn : ∀ n : ℕ, 0 ≤ (1 - t.1) * t.1 ^ n := fun n ↦
          mul_nonneg (sub_nonneg.mpr t.2.2.le) (pow_nonneg t.2.1.le n)
        have hsum : Summable (fun n : ℕ ↦ (1 - t.1) * t.1 ^ n) :=
          (summable_geometric_of_lt_one t.2.1.le t.2.2).mul_left (1 - t.1)
        rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum, tsum_mul_left,
          tsum_geometric_of_lt_one t.2.1.le t.2.2,
          mul_inv_cancel₀ (sub_pos.mpr t.2.2).ne', ENNReal.ofReal_one] }⟩

private theorem geomProbMeasure_singleton {X : Type u} [MeasurableSpace X]
    [MeasurableSingletonClass X] (ι : ℕ ↪ X) (t : Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    ((geomProbMeasure ι t : ProbabilityMeasure X) : Measure X) {ι (n + 1)} =
      ENNReal.ofReal ((1 - t.1) * t.1 ^ n) := by
  change (Measure.sum (fun m : ℕ ↦
      ENNReal.ofReal ((1 - t.1) * t.1 ^ m) • Measure.dirac (ι (m + 1)))) {ι (n + 1)} = _
  rw [Measure.sum_apply _ (MeasurableSet.singleton _)]
  have hterm : ∀ m : ℕ,
      (ENNReal.ofReal ((1 - t.1) * t.1 ^ m) • Measure.dirac (ι (m + 1))) {ι (n + 1)} =
        if m = n then ENNReal.ofReal ((1 - t.1) * t.1 ^ n) else 0 := fun m ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.singleton _)]
    by_cases hm : m = n
    · subst hm
      simp
    · have hne : ι (n + 1) ≠ ι (m + 1) := fun heq ↦
        hm (Nat.succ.inj (ι.injective heq).symm)
      simp [hm]
  simp_rw [hterm, tsum_ite_eq]

/-- Footnote `\label{n:SB DMO}` and Section 2 (`main.tex` lines 1067–1071): if `X` is an
infinite measurable space with measurable singletons, then `ProbabilityMeasure X` has
uncountable mixture dimension (`ℵ₀ < mixDim (ProbabilityMeasure X)`). -/
theorem aleph0_lt_mixDim_probabilityMeasure (X : Type u) [MeasurableSpace X]
    [Infinite X] [MeasurableSingletonClass X] :
    Cardinal.aleph0 < mixDim (ProbabilityMeasure X) := by
  classical
  let _ : Nonempty X := Infinite.nonempty X
  let M := ProbabilityMeasure X
  let e := EfficientEmbedding.canonicalEfficientEmbedding M
  let V := EfficientEmbedding.EfficientVectorSpace M
  let ι : ℕ ↪ X := Infinite.natEmbedding X
  let basePt : M :=
    ⟨Measure.dirac (ι 0), Measure.dirac.isProbabilityMeasure⟩
  let evalSing : ℕ → MixtureHom M ℝ := fun n ↦
    { toFun := fun p ↦ ((p : Measure X) {ι (n + 1)}).toReal
      map_mix' := fun p q α ↦ by
        rw [probabilityMeasure_mix_apply]
        have hp_fin : (p : Measure X) {ι (n + 1)} ≠ ⊤ := measure_ne_top _ _
        have hq_fin : (q : Measure X) {ι (n + 1)} ≠ ⊤ := measure_ne_top _ _
        rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp_fin)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hq_fin),
          ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal α.2.1, ENNReal.toReal_ofReal (sub_nonneg.mpr α.2.2)]
        rfl }
  let L : ℕ → (V →ₗ[ℝ] ℝ) := fun n ↦ e.linearExtend (evalSing n)
  let fam : ULift.{u, 0} (Set.Ioo (0 : ℝ) 1) → V := fun t ↦
    e (geomProbMeasure ι t.down) - e basePt
  have hli : LinearIndependent ℝ fam := by
    rw [linearIndependent_iff']
    intro s c hsum
    by_contra! hne
    rcases hne with ⟨i₀, _, _⟩
    let k : ℕ := s.card
    let idx : Fin k ≃ s := s.equivFin.symm
    let ts : Fin k → ℝ := fun j ↦ (idx j).1.down.1
    have hts_inj : Function.Injective ts := by
      intro j₁ j₂ hj
      apply idx.injective
      apply Subtype.ext
      apply ULift.ext
      exact Subtype.ext hj
    let w : Fin k → ℝ := fun j ↦ c (idx j).1 * (1 - ts j)
    have hmulVec : Matrix.mulVec (Matrix.vandermonde ts).transpose w = 0 := by
      ext m
      change ∑ j : Fin k, (Matrix.vandermonde ts).transpose m j * w j = 0
      have hLn := congrArg (L m.1) hsum
      rw [map_zero, map_sum] at hLn
      have hterm : ∀ t : ULift.{u, 0} (Set.Ioo (0 : ℝ) 1),
          L m.1 (fam t) = (1 - t.down.1) * t.down.1 ^ m.1 := fun t ↦ by
        dsimp [L, fam]
        rw [e.linearExtend_sub]
        have heval_geom : evalSing m.1 (geomProbMeasure ι t.down) =
            (1 - t.down.1) * t.down.1 ^ m.1 := by
          change ((geomProbMeasure ι t.down : Measure X) {ι (m.1 + 1)}).toReal = _
          rw [geomProbMeasure_singleton, ENNReal.toReal_ofReal]
          exact mul_nonneg (sub_nonneg.mpr t.down.2.2.le) (pow_nonneg t.down.2.1.le m.1)
        have heval_base : evalSing m.1 basePt = 0 := by
          change (Measure.dirac (ι 0) {ι (m.1 + 1)}).toReal = 0
          rw [Measure.dirac_apply' _ (MeasurableSet.singleton _),
            Set.indicator_of_notMem (by simp), ENNReal.toReal_zero]
        rw [heval_geom, heval_base, sub_zero]
      simp_rw [map_smul, smul_eq_mul, hterm] at hLn
      have hsum_fin :
          ∑ j : Fin k, (Matrix.vandermonde ts).transpose m j * w j =
            ∑ t ∈ s, c t * ((1 - t.down.1) * t.down.1 ^ m.1) := by
        have hrew : ∑ j : Fin k, (Matrix.vandermonde ts).transpose m j * w j =
            ∑ j : Fin k, c (idx j).1 * ((1 - (idx j).1.down.1) * (idx j).1.down.1 ^ m.1) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, w, ts]
          ring
        rw [hrew]
        exact (Fintype.sum_equiv idx _ (fun x : s ↦ c x.1 * ((1 - x.1.down.1) * x.1.down.1 ^ m.1))
          (fun _ ↦ rfl)).trans
          (Finset.sum_coe_sort s (fun t ↦ c t * ((1 - t.down.1) * t.down.1 ^ m.1)))
      rw [hsum_fin, hLn]
    have hdet : (Matrix.vandermonde ts).transpose.det ≠ 0 := by
      rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
      exact hts_inj
    have hw0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmulVec
    have hi₀_in : i₀ ∈ s := by assumption
    let j₀ : Fin k := idx.symm ⟨i₀, hi₀_in⟩
    have hj₀ : w j₀ = 0 := congrFun hw0 j₀
    have h1_sub_pos : 0 < 1 - ts j₀ := by
      have hidx : idx j₀ = ⟨i₀, hi₀_in⟩ := idx.apply_symm_apply _
      change 0 < 1 - (idx j₀).1.down.1
      rw [hidx]
      exact sub_pos.mpr i₀.down.2.2
    have hidx : idx j₀ = ⟨i₀, hi₀_in⟩ := idx.apply_symm_apply _
    have hc_mul : c i₀ * (1 - i₀.down.1) = 0 := by
      dsimp [w, ts] at hj₀
      rw [hidx] at hj₀
      exact hj₀
    rcases mul_eq_zero.mp hc_mul with hc0 | h10
    · exact ‹c i₀ ≠ 0› hc0
    · have hidx_pos : 0 < 1 - i₀.down.1 := sub_pos.mpr i₀.down.2.2
      linarith
  have hle_rank : Cardinal.mk.{u} (ULift.{u, 0} (Set.Ioo (0 : ℝ) 1)) ≤ Module.rank ℝ V :=
    hli.cardinal_le_rank
  have hmk_Ioo : Cardinal.mk.{0} (Set.Ioo (0 : ℝ) 1) = Cardinal.continuum.{0} :=
    Cardinal.mk_Ioo_real (by norm_num)
  have hlt_cont : Cardinal.aleph0.{u} < Cardinal.lift.{u, 0} Cardinal.continuum.{0} := by
    have h0 : Cardinal.aleph0.{0} < Cardinal.continuum.{0} := Cardinal.aleph0_lt_continuum.{0}
    simpa [Cardinal.lift_aleph0] using Cardinal.lift_lt.{0, u}.mpr h0
  have hmk_lift :
      Cardinal.mk.{u} (ULift.{u, 0} (Set.Ioo (0 : ℝ) 1)) =
        Cardinal.lift.{u, 0} Cardinal.continuum.{0} := by
    rw [Cardinal.mk_uLift, hmk_Ioo]
  rw [hmk_lift, ← mixDim_eq_rank e] at hle_rank
  exact hlt_cont.trans_le hle_rank

end ProbabilityMeasureSpace

end Papers.arxiv_2102_06898

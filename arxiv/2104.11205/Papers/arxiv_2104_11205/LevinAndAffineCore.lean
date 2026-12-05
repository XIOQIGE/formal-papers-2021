module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Efe A. Ok, Nik Weaver, "Lipschitz Bernoulli
   utility functions", arXiv:2104.11205, https://arxiv.org/abs/2104.11205, DOI:
   https://doi.org/10.1287/moor.2022.1270. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11205.LipschitzUtilities
public import Papers.arxiv_2104_11205.LevinDifferentiation
public import Papers.arxiv_2104_11205.AffineCore

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Sections 4.7 (Part 2) & 6.2: Levin's Characterization and Representation of the Affine Core

Formalizes Theorem 4.14 (`\label{levinthm}`, `main.tex:1372-1406`) and Section 6.2 / Theorem 6.3
(`main.tex:1580-1608`) of Ok & Weaver, *Lipschitz Bernoulli utility functions*
(`arXiv:2104.11205`) under standard Lean axioms:

1. **Finite convex mixtures on $\Delta_1(X)$**: `finsetConvexMix` and its `deltaOneMeasure`,
   `pDiffKR`, and integration identities.
2. **Theorem 4.14 (`isLipschitzPreorder_iff_isLevinLipschitz`, `\label{levinthm}`)**: an affine
   preorder `r` on `TauCeti.WassersteinSpace 1 X` is a Lipschitz preorder if and only if it is
   Lipschitz in the sense of Levin (`IsLevinLipschitz`) for `w1MetricSpace X`.
3. **Theorem 6.3 (`affineCore_isLevinLipschitz`, `affineCore_expected_lipschitz_multi_utility`,
   `affineCore_expected_lipschitz_multi_utility_lipZero`, `main.tex:1584-1608`)**: for any
   Levin-Lipschitz preorder `r` on `TauCeti.WassersteinSpace 1 X`, `r` is $W_1$-continuous, its
   affine core `affineCore r` exists and is Levin-Lipschitz (hence a Lipschitz affine preorder),
   and `affineCore r` admits both unpointed (`Set (X → ℝ)`) and basepointed
   (`Set (OptimalTransport.LipZero X e)`) Lipschitz Bernoulli multi-utility representations.
   (Note: `main.tex:1586` slips in writing "Lipschitz functions on $\Delta_1(X)$" where the
   displayed integral $\int_X u\,{\rm d}p \geq \int_X u\,{\rm d}q$ makes clear that `u` is a
   Lipschitz function on `X`.)

- **Axioms**: standard Lean axioms only.
- **Source correspondence**: Section 4.7 (`main.tex:1372-1406`, `\label{levinthm}`) and Section
  6.2 (`main.tex:1580-1608`).
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open OptimalTransport (LipZero ArensEellsSpace)
open TauCeti (WassersteinSpace)
open scoped ENNReal NNReal Topology BigOperators Pointwise

namespace Papers.arxiv_2104_11205

/-! ### 1. Finite convex mixtures on $\Delta_1(X)$ -/

section FinsetConvexMix

private theorem hasFiniteMoment_of_integrable_dist {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X} (e : X) (h : Integrable (fun x ↦ dist x e) μ) :
    TauCeti.HasFiniteMoment 1 μ := by
  refine TauCeti.hasFiniteMoment_def.2 ⟨e, ?_⟩
  rw [← memLp_dist_iff_memLp_edist]
  exact memLp_one_iff_integrable.2 h

private theorem toSignedMeasure_finset_sum {X ι : Type*} [MetricSpace X] [MeasurableSpace X]
    (s : Finset ι) (f : ι → KRSpace X) :
    (∑ i ∈ s, f i).toSignedMeasure = ∑ i ∈ s, (f i).toSignedMeasure := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private theorem finsetConvexMix_nonempty {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw1 : ∑ i ∈ s, w i = 1) : s.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty] at hw1
  exact zero_ne_one hw1

private def finsetConvexMixProb {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (z : ι → TauCeti.WassersteinSpace 1 X)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) :
    ProbabilityMeasure X :=
  ⟨∑ i ∈ s, ENNReal.ofReal (w i) • deltaOneMeasure (z i), by
    refine ⟨?_⟩
    rw [sum_apply]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg hw0, hw1, ENNReal.ofReal_one]⟩

private theorem hasFiniteMoment_finsetConvexMix {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (z : ι → TauCeti.WassersteinSpace 1 X)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) :
    TauCeti.HasFiniteMoment 1 ((finsetConvexMixProb s w z hw0 hw1 : ProbabilityMeasure X) :
      Measure X) := by
  obtain ⟨i₀, _⟩ := finsetConvexMix_nonempty s hw1
  obtain ⟨e⟩ := nonempty_of_isProbabilityMeasure (deltaOneMeasure (z i₀))
  refine hasFiniteMoment_of_integrable_dist e ?_
  change Integrable (fun x ↦ dist x e) (∑ i ∈ s, ENNReal.ofReal (w i) • deltaOneMeasure (z i))
  exact integrable_finsetSum_measure.2 fun i _ ↦
    (integrable_dist (z i) e).smul_measure ENNReal.ofReal_ne_top

/-- Finite convex mixture $\sum_{i \in s} w_i z_i$ in `TauCeti.WassersteinSpace 1 X` for
nonnegative weights summing to `1`. -/
def finsetConvexMix {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (z : ι → TauCeti.WassersteinSpace 1 X)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) :
    TauCeti.WassersteinSpace 1 X :=
  TauCeti.WassersteinSpace.mk (finsetConvexMixProb s w z hw0 hw1)
    (hasFiniteMoment_finsetConvexMix s w z hw0 hw1)

theorem finsetConvexMix_def {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (z : ι → TauCeti.WassersteinSpace 1 X)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) :
    deltaOneMeasure (finsetConvexMix s w z hw0 hw1) =
      ∑ i ∈ s, ENNReal.ofReal (w i) • deltaOneMeasure (z i) := by
  change (((finsetConvexMix s w z hw0 hw1 : TauCeti.WassersteinSpace 1 X) :
    ProbabilityMeasure X) : Measure X) = _
  rw [finsetConvexMix, TauCeti.WassersteinSpace.coe_mk]
  rfl

@[simp]
theorem deltaOneMeasure_finsetConvexMix {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (z : ι → TauCeti.WassersteinSpace 1 X)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) :
    deltaOneMeasure (finsetConvexMix s w z hw0 hw1) =
      ∑ i ∈ s, ENNReal.ofReal (w i) • deltaOneMeasure (z i) :=
  finsetConvexMix_def s w z hw0 hw1

/-- Affine linearity of `pDiffKR` under `finsetConvexMix`:
`pDiffKR (∑ w_i z_i) r = ∑ w_i • pDiffKR (z_i) r` in `KRSpace X`. -/
theorem pDiffKR_finsetConvexMix {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (z : ι → TauCeti.WassersteinSpace 1 X) (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (r : TauCeti.WassersteinSpace 1 X) :
    pDiffKR (finsetConvexMix s w z hw0 hw1) r = ∑ i ∈ s, w i • pDiffKR (z i) r := by
  apply KRSpace.toSignedMeasure_injective
  ext E hE
  rw [toSignedMeasure_pDiffKR, toSignedMeasure_finset_sum]
  simp only [FunLike.coe_sum, Finset.sum_apply, toSignedMeasure_smul, toSignedMeasure_pDiffKR,
    smul_apply, sub_apply, smul_eq_mul, Measure.toSignedMeasure_apply_measurable hE]
  have hreal_mix :
      (deltaOneMeasure (finsetConvexMix s w z hw0 hw1)).real E =
        ∑ i ∈ s, w i * (deltaOneMeasure (z i)).real E := by
    rw [measureReal_def, deltaOneMeasure_finsetConvexMix, sum_apply]
    simp only [smul_apply, smul_eq_mul]
    have hne : ∀ i ∈ s, ENNReal.ofReal (w i) * deltaOneMeasure (z i) E ≠ ⊤ := fun i _ ↦
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    rw [ENNReal.toReal_sum hne]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw0 i hi), measureReal_def]
  rw [hreal_mix]
  have hsum_split :
      ∑ i ∈ s, w i * ((deltaOneMeasure (z i)).real E - (deltaOneMeasure r).real E) =
        (∑ i ∈ s, w i * (deltaOneMeasure (z i)).real E) -
          (∑ i ∈ s, w i) * (deltaOneMeasure r).real E := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [hsum_split, hw1, one_mul]

/-- Expectation of any `K`-Lipschitz function under `finsetConvexMix`. -/
theorem integral_finsetConvexMix {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (z : ι → TauCeti.WassersteinSpace 1 X) (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    {K : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith K f) :
    ∫ x, f x ∂(deltaOneMeasure (finsetConvexMix s w z hw0 hw1)) =
      ∑ i ∈ s, w i * ∫ x, f x ∂(deltaOneMeasure (z i)) := by
  rw [deltaOneMeasure_finsetConvexMix]
  have hint : ∀ i ∈ s, Integrable f (ENNReal.ofReal (w i) • deltaOneMeasure (z i)) := fun i _ ↦
    (integrable_of_lipschitzWith (z i) hf).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finsetSum_measure hint]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hw0 i hi), smul_eq_mul]

end FinsetConvexMix

/-! ### 2. Theorem 4.14: Levin's Characterization (`\label{levinthm}`, `main.tex:1372-1406`) -/

section Theorem4_14

private theorem exists_lipschitzWith_one_separator_of_isLevinLipschitz
    {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (hpre : IsPreorder (TauCeti.WassersteinSpace 1 X) r) (haff : IsAffinePreorder r)
    (hr : @IsLevinLipschitz _ (w1MetricSpace X).toPseudoMetricSpace r)
    (p q : TauCeti.WassersteinSpace 1 X) (hnqp : ¬ r q p) :
    ∃ u : X → ℝ, LipschitzWith 1 u ∧
      (∀ a b : TauCeti.WassersteinSpace 1 X, r a b →
        ∫ x, u x ∂(deltaOneMeasure a) ≥ ∫ x, u x ∂(deltaOneMeasure b)) ∧
      ∫ x, u x ∂(deltaOneMeasure p) > ∫ x, u x ∂(deltaOneMeasure q) := by
  classical
  let _instM : MetricSpace (TauCeti.WassersteinSpace 1 X) := w1MetricSpace X
  obtain ⟨f, hf_lip, hf_mono, hf_gt⟩ :=
    (isLevinLipschitz_iff_exists_lipschitzWith_one r).1 hr p q hnqp
  obtain ⟨e⟩ := nonempty_of_isProbabilityMeasure (deltaOneMeasure p)
  have _instNeW : Nonempty (TauCeti.WassersteinSpace 1 X) := ⟨p⟩
  let ι : TauCeti.WassersteinSpace 1 X → KRSpace X := fun w ↦ pDiffKR w (diracDeltaOne e)
  have hι_iso : Isometry ι := isometry_pDiffKR (diracDeltaOne e)
  have hι_inj : Function.Injective ι := hι_iso.injective
  have hι_mix : ∀ (a b : TauCeti.WassersteinSpace 1 X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      ι (mix a b ht0 ht1) = (1 - t) • ι a + t • ι b :=
    fun a b _ ht0 ht1 ↦ pDiffKR_mix a b (diracDeltaOne e) ht0 ht1
  have hι_zero : ι (diracDeltaOne e) = 0 := pDiffKR_self (diracDeltaOne e)
  let I := {F : Finset (TauCeti.WassersteinSpace 1 X) // p ∈ F ∧ q ∈ F ∧ diracDeltaOne e ∈ F}
  let _instDir : IsDirectedOrder I :=
    { directed := fun A B ↦
        ⟨⟨A.1 ∪ B.1, Finset.mem_union_left _ A.2.1, Finset.mem_union_left _ A.2.2.1,
            Finset.mem_union_left _ A.2.2.2⟩,
          Finset.subset_union_left, Finset.subset_union_right⟩ }
  let _instNe : Nonempty I :=
    ⟨⟨{p, q, diracDeltaOne e}, by simp, by simp, by simp⟩⟩
  have hF_prop (F : I) : ∃ u : LipZero X e,
      ‖u‖ ≤ 1 ∧
      (∀ a ∈ F.1, ∀ b ∈ F.1, r a b →
        ∫ x, u x ∂(deltaOneMeasure a) ≥ ∫ x, u x ∂(deltaOneMeasure b)) ∧
      ∫ x, u x ∂(deltaOneMeasure p) - ∫ x, u x ∂(deltaOneMeasure q) = f p - f q := by
    let V : Submodule ℝ (KRSpace X) := Submodule.span ℝ (ι '' (F.1 : Set _))
    have hV_fin : FiniteDimensional ℝ V :=
      Module.Finite.span_of_finite ℝ (F.1.finite_toSet.image ι)
    let pt (w : F.1) : V := ⟨ι w.1, Submodule.subset_span ⟨w.1, w.2, rfl⟩⟩
    let sV : Set V := Set.range pt
    let S : Set V := convexHull ℝ sV
    have hS_conv : Convex ℝ S := convex_convexHull ℝ sV
    have h0_sV : (0 : V) ∈ sV :=
      ⟨⟨diracDeltaOne e, F.2.2.2⟩, Subtype.ext hι_zero⟩
    have hspan_sV : Submodule.span ℝ sV = ⊤ := by
      have him : V.subtype '' sV = ι '' (F.1 : Set _) := by
        ext μ
        simp only [Set.mem_image, sV, Set.mem_range]
        constructor
        · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
          exact ⟨w.1, w.2, rfl⟩
        · rintro ⟨w, hw, rfl⟩
          exact ⟨pt ⟨w, hw⟩, ⟨⟨w, hw⟩, rfl⟩, rfl⟩
      apply Submodule.map_injective_of_injective V.injective_subtype
      rw [Submodule.map_span, him, Submodule.map_top, Submodule.range_subtype]
    have hvec_top : vectorSpan ℝ sV = ⊤ := by
      rw [eq_top_iff, ← hspan_sV, Submodule.span_le]
      intro v hv
      have hsub : v -ᵥ (0 : V) ∈ sV -ᵥ sV := Set.vsub_mem_vsub hv h0_sV
      rw [vectorSpan_def]
      simpa [vsub_eq_sub, sub_zero] using Submodule.subset_span hsub
    have haff_top : affineSpan ℝ sV = ⊤ :=
      (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ V V
        ⟨0, h0_sV⟩).2 hvec_top
    have hS_int : (interior S).Nonempty :=
      interior_convexHull_nonempty_iff_affineSpan_eq_top.2 haff_top
    have hS_preimage : ∀ v ∈ S, ∃ w : TauCeti.WassersteinSpace 1 X, ι w = v.1 := by
      intro v hv
      have hv' : v ∈ convexHull ℝ (Set.range pt) := hv
      rw [convexHull_range_eq_exists_affineCombination] at hv'
      obtain ⟨t, wt, hwt0, hwt1, rfl⟩ := hv'
      let m := finsetConvexMix t wt (fun i : F.1 ↦ i.1) hwt0 hwt1
      refine ⟨m, ?_⟩
      change pDiffKR m (diracDeltaOne e) =
        ((t.affineCombination ℝ pt wt : V) : KRSpace X)
      rw [pDiffKR_finsetConvexMix, affineCombination_eq_centerMass hwt1,
        Finset.centerMass_eq_of_sum_1 _ _ hwt1]
      simp only [ι, pt, Submodule.coe_sum, Submodule.coe_smul_of_tower]
    let rV : V → V → Prop := fun u v ↦
      ∃ a b : TauCeti.WassersteinSpace 1 X, ι a = u.1 ∧ ι b = v.1 ∧ r a b
    have hrV_iff {u v : V} {a b : TauCeti.WassersteinSpace 1 X}
        (ha : ι a = u.1) (hb : ι b = v.1) : rV u v ↔ r a b := by
      refine ⟨fun ⟨a', b', ha', hb', hrab⟩ ↦ ?_, fun hrab ↦ ⟨a, b, ha, hb, hrab⟩⟩
      rw [← hι_inj (ha'.trans ha.symm), ← hι_inj (hb'.trans hb.symm)]
      exact hrab
    have hpre_V : IsPreorderOn S rV := by
      rw [isPreorderOn_iff]
      refine ⟨?_, ?_⟩
      · intro u hu
        obtain ⟨a, ha⟩ := hS_preimage u hu
        exact ⟨a, a, ha, ha, hpre.refl a⟩
      · intro u hu v hv w hw huv hvw
        obtain ⟨a, ha⟩ := hS_preimage u hu
        obtain ⟨b, hb⟩ := hS_preimage v hv
        obtain ⟨c, hc⟩ := hS_preimage w hw
        rw [hrV_iff ha hc]
        exact hpre.trans a b c ((hrV_iff ha hb).1 huv) ((hrV_iff hb hc).1 hvw)
    have hwa_V : IsTVSWeaklyAffineOn S rV := by
      rw [isTVSWeaklyAffineOn_iff]
      intro u v z hu hv hz t ht0 ht1 huv
      obtain ⟨a, ha⟩ := hS_preimage u hu
      obtain ⟨b, hb⟩ := hS_preimage v hv
      obtain ⟨c, hc⟩ := hS_preimage z hz
      have hrab : r a b := (hrV_iff ha hb).1 huv
      have hmix_r : r (mix a c ht0 ht1.le) (mix b c ht0 ht1.le) :=
        (isWeaklyAffine_iff r).1 haff.isWeaklyAffine a b c ht0 ht1 hrab
      refine ⟨mix a c ht0 ht1.le, mix b c ht0 ht1.le, ?_, ?_, hmix_r⟩
      · rw [hι_mix a c ht0 ht1.le, ha, hc]; rfl
      · rw [hι_mix b c ht0 ht1.le, hb, hc]; rfl
    let fV : V → ℝ := fun v ↦ f (Function.invFun ι v.1)
    have hfV_eq {v : V} {a : TauCeti.WassersteinSpace 1 X} (ha : ι a = v.1) :
        fV v = f a := by
      change f (Function.invFun ι v.1) = f a
      rw [← ha, Function.leftInverse_invFun hι_inj a]
    have hfV_lip : LipschitzOnWith 1 fV S := by
      refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
      obtain ⟨a, ha⟩ := hS_preimage u hu
      obtain ⟨b, hb⟩ := hS_preimage v hv
      rw [hfV_eq ha, hfV_eq hb, NNReal.coe_one, one_mul]
      have hlip := hf_lip.dist_le_mul a b
      rw [NNReal.coe_one, one_mul] at hlip
      refine hlip.trans_eq ?_
      rw [← hι_iso.dist_eq, ha, hb]
      rfl
    have hfV_mono : ∀ u ∈ S, ∀ v ∈ S, rV u v → fV u ≥ fV v := by
      intro u hu v hv huv
      obtain ⟨a, ha⟩ := hS_preimage u hu
      obtain ⟨b, hb⟩ := hS_preimage v hv
      rw [hfV_eq ha, hfV_eq hb]
      exact hf_mono a b ((hrV_iff ha hb).1 huv)
    let xV : V := pt ⟨p, F.2.1⟩
    let yV : V := pt ⟨q, F.2.2.1⟩
    have hxV : xV ∈ S := subset_convexHull ℝ sV ⟨⟨p, F.2.1⟩, rfl⟩
    have hyV : yV ∈ S := subset_convexHull ℝ sV ⟨⟨q, F.2.2.1⟩, rfl⟩
    obtain ⟨g, c, hg_norm, hg_mono, hgx, hgy⟩ :=
      levin2_of_convex_interior hS_conv hS_int hpre_V hwa_V hfV_lip hfV_mono hxV hyV
    obtain ⟨G, hG_ext, hG_norm_eq⟩ := exists_extension_norm_eq V g
    have hG_norm : ‖G‖ ≤ 1 := hG_norm_eq.symm ▸ hg_norm
    let u : LipZero X e := krDualEquiv e G
    have hu_norm : ‖u‖ ≤ 1 := by
      simpa [u, (krDualEquiv e).norm_map G] using hG_norm
    have hu_int_diff (a b : TauCeti.WassersteinSpace 1 X) :
        ∫ x, u x ∂(deltaOneMeasure a) - ∫ x, u x ∂(deltaOneMeasure b) =
          G (ι a) - G (ι b) := by
      rw [← krIntegral_pDiffKR_lipZero a b u, ← krDualEquiv_symm_apply e u (pDiffKR a b)]
      simp only [u, LinearIsometryEquiv.symm_apply_apply]
      have hsub : pDiffKR a b = ι a - ι b := by
        dsimp [ι]
        rw [sub_eq_add_neg, pDiffKR_neg, pDiffKR_add_pDiffKR]
      rw [hsub, map_sub]
    refine ⟨u, hu_norm, fun a ha b hb hrab ↦ ?_, ?_⟩
    · have haS : pt ⟨a, ha⟩ ∈ S := subset_convexHull ℝ sV ⟨⟨a, ha⟩, rfl⟩
      have hbS : pt ⟨b, hb⟩ ∈ S := subset_convexHull ℝ sV ⟨⟨b, hb⟩, rfl⟩
      have hrV : rV (pt ⟨a, ha⟩) (pt ⟨b, hb⟩) := ⟨a, b, rfl, rfl, hrab⟩
      have hge := hg_mono (pt ⟨a, ha⟩) haS (pt ⟨b, hb⟩) hbS hrV
      have hga : G (ι a) = g (pt ⟨a, ha⟩) := hG_ext (pt ⟨a, ha⟩)
      have hgb : G (ι b) = g (pt ⟨b, hb⟩) := hG_ext (pt ⟨b, hb⟩)
      have hdiff : ∫ x, u x ∂(deltaOneMeasure a) - ∫ x, u x ∂(deltaOneMeasure b) ≥ 0 := by
        rw [hu_int_diff a b, hga, hgb]
        linarith
      linarith
    · have hgp : G (ι p) = g xV := hG_ext xV
      have hgq : G (ι q) = g yV := hG_ext yV
      have hfx : fV xV = f p := hfV_eq (a := p) rfl
      have hfy : fV yV = f q := hfV_eq (a := q) rfl
      rw [hu_int_diff p q, hgp, hgq]
      linarith
  choose uF huF_norm huF_mono huF_eq using hF_prop
  let K : Set (WeakDual ℝ (ArensEellsSpace X)) :=
    lipZeroToWeakDual e '' Metric.closedBall (0 : LipZero X e) 1
  have hK_cpt : IsCompact K := isCompact_closedBall_lipZero e 0 1
  let net : I → WeakDual ℝ (ArensEellsSpace X) := fun F ↦ lipZeroToWeakDual e (uF F)
  let L : Filter (WeakDual ℝ (ArensEellsSpace X)) := Filter.map net Filter.atTop
  have hL_ne : L.NeBot := Filter.NeBot.map Filter.atTop_neBot net
  have hL_le : L ≤ 𝓟 K := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    filter_upwards with F
    refine ⟨uF F, ?_, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using huF_norm F
  obtain ⟨Ψ, hΨ_mem, hΨ_cl⟩ := hK_cpt.exists_clusterPt hL_le
  rcases hΨ_mem with ⟨u, hu_ball, rfl⟩
  have heval_eq (w : LipZero X e) (a b : TauCeti.WassersteinSpace 1 X) :
      lipZeroToWeakDual e w (krToArensEells X (pDiffKR a b)) =
        ∫ x, w x ∂(deltaOneMeasure a) - ∫ x, w x ∂(deltaOneMeasure b) := by
    rw [lipZeroToWeakDual_apply, arensEellsDualEquiv_symm_krToArensEells,
      krIntegral_pDiffKR_lipZero]
  refine ⟨u, (LipZero.norm_le_one_iff_lipschitzWith u).1
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hu_ball), ?_, ?_⟩
  · intro a b hab
    let z := krToArensEells X (pDiffKR a b)
    let eval : WeakDual ℝ (ArensEellsSpace X) → ℝ := fun ψ ↦ ψ z
    have hcont : Continuous eval := WeakDual.eval_continuous z
    let F₀ : I := ⟨{p, q, diracDeltaOne e, a, b},
      by simp, by simp, by simp⟩
    have hev : ∀ᶠ ψ in L, eval ψ ∈ Set.Ici (0 : ℝ) := by
      rw [Filter.eventually_map]
      refine Filter.eventually_atTop.2 ⟨F₀, fun F hF ↦ ?_⟩
      have haF : a ∈ F.1 := hF (by simp [F₀])
      have hbF : b ∈ F.1 := hF (by simp [F₀])
      change 0 ≤ lipZeroToWeakDual e (uF F) z
      rw [heval_eq (uF F) a b]
      linarith [huF_mono F a haF b hbF hab]
    have hcl_ev : ClusterPt (eval (lipZeroToWeakDual e u)) (𝓟 (Set.Ici (0 : ℝ))) :=
      hΨ_cl.map hcont.continuousAt (tendsto_principal.2 hev)
    have hcl_set : IsClosed (Set.Ici (0 : ℝ)) := isClosed_Ici
    have hmem : eval (lipZeroToWeakDual e u) ∈ Set.Ici (0 : ℝ) :=
      hcl_set.closure_eq ▸ mem_closure_iff_clusterPt.2 hcl_ev
    change 0 ≤ lipZeroToWeakDual e u z at hmem
    rw [heval_eq u a b] at hmem
    linarith
  · let z := krToArensEells X (pDiffKR p q)
    let eval : WeakDual ℝ (ArensEellsSpace X) → ℝ := fun ψ ↦ ψ z
    have hcont : Continuous eval := WeakDual.eval_continuous z
    have hev : ∀ᶠ ψ in L, eval ψ ∈ ({f p - f q} : Set ℝ) := by
      rw [Filter.eventually_map]
      refine Filter.Eventually.of_forall fun F ↦ ?_
      change lipZeroToWeakDual e (uF F) z = f p - f q
      rw [heval_eq (uF F) p q, huF_eq F]
    have hcl_ev : ClusterPt (eval (lipZeroToWeakDual e u)) (𝓟 {f p - f q}) :=
      hΨ_cl.map hcont.continuousAt (tendsto_principal.2 hev)
    have hcl_pt : IsClosed ({f p - f q} : Set ℝ) := isClosed_singleton
    have hmem : eval (lipZeroToWeakDual e u) ∈ ({f p - f q} : Set ℝ) :=
      hcl_pt.closure_eq ▸ mem_closure_iff_clusterPt.2 hcl_ev
    change lipZeroToWeakDual e u z = f p - f q at hmem
    rw [heval_eq u p q] at hmem
    linarith

/-- An affine preorder `r` on `TauCeti.WassersteinSpace 1 X` is a Lipschitz preorder if and only
if it is Lipschitz in the sense of Levin under `w1MetricSpace X`. -/
theorem isLipschitzPreorder_iff_isLevinLipschitz
    {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (hpre : IsPreorder (TauCeti.WassersteinSpace 1 X) r) (haff : IsAffinePreorder r) :
    IsLipschitzPreorder r ↔ @IsLevinLipschitz _ (w1MetricSpace X).toPseudoMetricSpace r := by
  constructor
  · intro hlip
    obtain ⟨𝒰, h𝒰⟩ := (expected_lipschitz_multi_utility_iff hpre).1 ⟨hlip, haff⟩
    exact isLevinLipschitz_of_isLipschitzMultiUtility h𝒰
  · intro hlev
    let 𝒰 : Set (X → ℝ) :=
      {u : X → ℝ | LipschitzWith 1 u ∧
        ∀ a b : TauCeti.WassersteinSpace 1 X, r a b →
          ∫ x, u x ∂(deltaOneMeasure a) ≥ ∫ x, u x ∂(deltaOneMeasure b)}
    have h𝒰 : IsLipschitzMultiUtility r 𝒰 := by
      rw [isLipschitzMultiUtility_iff]
      refine ⟨fun u hu ↦ ⟨1, hu.1⟩, fun a b ↦ ⟨fun hab u hu ↦ hu.2 a b hab, fun hall ↦ ?_⟩⟩
      by_contra hnab
      obtain ⟨u, hu_lip, hu_mono, hu_gt⟩ :=
        exists_lipschitzWith_one_separator_of_isLevinLipschitz hpre haff hlev b a hnab
      have hu_mem : u ∈ 𝒰 := ⟨hu_lip, hu_mono⟩
      exact hu_gt.not_ge (hall u hu_mem)
    exact (liputilities h𝒰).2.2

end Theorem4_14

/-! ### 3. Section 6.2 / Theorem 6.3: Representation of the Affine Core (`main.tex:1580-1608`) -/

section Theorem6_3

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- Any relation on `TauCeti.WassersteinSpace 1 X` that is Lipschitz in the sense of Levin under
`w1MetricSpace X` is $W_1$-continuous. -/
theorem isW1ContinuousPreorder_of_isLevinLipschitz
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (hr : @IsLevinLipschitz _ (w1MetricSpace X).toPseudoMetricSpace r) :
    IsW1ContinuousPreorder r := by
  rw [isW1ContinuousPreorder_iff]
  exact @isClosed_of_isLevinLipschitz _ (w1MetricSpace X).toPseudoMetricSpace r hr

/-- For any Levin-Lipschitz preorder `r` on `TauCeti.WassersteinSpace 1 X`, `affineCore r` is the
affine core of `r`. -/
theorem affineCore_isAffineCore_of_isLevinLipschitz
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (hpre : IsPreorder (TauCeti.WassersteinSpace 1 X) r)
    (hr : @IsLevinLipschitz _ (w1MetricSpace X).toPseudoMetricSpace r) :
    IsAffineCore r (affineCore r) :=
  affineCore_isAffineCore hpre (isW1ContinuousPreorder_of_isLevinLipschitz hr)

/-- If `r` is Lipschitz in the sense of Levin under `w1MetricSpace X`, then `affineCore r` is also
Lipschitz in the sense of Levin. -/
theorem affineCore_isLevinLipschitz
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (hr : @IsLevinLipschitz _ (w1MetricSpace X).toPseudoMetricSpace r) :
    @IsLevinLipschitz _ (w1MetricSpace X).toPseudoMetricSpace (affineCore r) := by
  let _instM : MetricSpace (TauCeti.WassersteinSpace 1 X) := w1MetricSpace X
  rw [isLevinLipschitz_iff_exists_lipschitzWith_one] at hr ⊢
  intro p q hnqp
  rw [affineCore_iff] at hnqp
  push Not at hnqp
  obtain ⟨s, t, ht0, ht1, hns⟩ := hnqp
  obtain ⟨U, hU_lip, hU_mono, hU_gt⟩ := hr (mix p s ht0 ht1) (mix q s ht0 ht1) hns
  let V : TauCeti.WassersteinSpace 1 X → ℝ := fun w ↦ U (mix w s ht0 ht1)
  have hV_lip : LipschitzWith 1 V := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [NNReal.coe_one, one_mul]
    have h1 := hU_lip.dist_le_mul (mix a s ht0 ht1) (mix b s ht0 ht1)
    rw [NNReal.coe_one, one_mul, dist_w1MetricSpace_eq, w1Dist_mix_left a b s ht0 ht1] at h1
    have h1t : 1 - t ≤ 1 := by linarith
    calc dist (V a) (V b) ≤ (1 - t) * w1Dist a b := h1
      _ ≤ 1 * w1Dist a b := mul_le_mul_of_nonneg_right h1t (w1Dist_nonneg a b)
      _ = dist a b := by rw [one_mul, dist_w1MetricSpace_eq]
  refine ⟨V, hV_lip, fun a b hab ↦ ?_, hU_gt⟩
  exact hU_mono _ _ ((affineCore_iff r a b).1 hab s ht0 ht1)

/-- For any Levin-Lipschitz preorder `r` on `TauCeti.WassersteinSpace 1 X`, `affineCore r` is a
Lipschitz affine preorder. -/
theorem affineCore_isLipschitzPreorder
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (hpre : IsPreorder (TauCeti.WassersteinSpace 1 X) r)
    (hr : @IsLevinLipschitz _ (w1MetricSpace X).toPseudoMetricSpace r) :
    IsLipschitzPreorder (affineCore r) := by
  have haff : IsAffinePreorder (affineCore r) :=
    affineCore_isAffinePreorder hpre (isW1ContinuousPreorder_of_isLevinLipschitz hr)
  exact (isLipschitzPreorder_iff_isLevinLipschitz
    (affineCore_isPreorder hpre) haff).2 (affineCore_isLevinLipschitz hr)

/-- Every Levin-Lipschitz preorder `r` on `TauCeti.WassersteinSpace 1 X` has an affine core
`affineCore r` admitting a Lipschitz Bernoulli multi-utility `𝒰 : Set (X → ℝ)`. -/
theorem affineCore_expected_lipschitz_multi_utility
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (hpre : IsPreorder (TauCeti.WassersteinSpace 1 X) r)
    (hr : @IsLevinLipschitz _ (w1MetricSpace X).toPseudoMetricSpace r) :
    ∃ 𝒰 : Set (X → ℝ), IsLipschitzMultiUtility (affineCore r) 𝒰 := by
  have haff : IsAffinePreorder (affineCore r) :=
    affineCore_isAffinePreorder hpre (isW1ContinuousPreorder_of_isLevinLipschitz hr)
  have hlip : IsLipschitzPreorder (affineCore r) := affineCore_isLipschitzPreorder hpre hr
  exact (expected_lipschitz_multi_utility_iff (affineCore_isPreorder hpre)).1 ⟨hlip, haff⟩

/-- Basepointed `OptimalTransport.LipZero X e` multi-utility representation of the affine core
`affineCore r` of any Levin-Lipschitz preorder `r`. -/
theorem affineCore_expected_lipschitz_multi_utility_lipZero (e : X)
    {r : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 X → Prop}
    (hpre : IsPreorder (TauCeti.WassersteinSpace 1 X) r)
    (hr : @IsLevinLipschitz _ (w1MetricSpace X).toPseudoMetricSpace r) :
    ∃ 𝒰 : Set (OptimalTransport.LipZero X e), IsLipZeroMultiUtility (affineCore r) 𝒰 := by
  have haff : IsAffinePreorder (affineCore r) :=
    affineCore_isAffinePreorder hpre (isW1ContinuousPreorder_of_isLevinLipschitz hr)
  have hlip : IsLipschitzPreorder (affineCore r) := affineCore_isLipschitzPreorder hpre hr
  exact (expected_lipschitz_multi_utility_lipZero_iff e (affineCore_isPreorder hpre)).1
    ⟨hlip, haff⟩

end Theorem6_3

end Papers.arxiv_2104_11205

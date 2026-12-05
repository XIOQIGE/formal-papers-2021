module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir N. Potapov, "On weight spectrum of
   linear codes", arXiv:2107.14576 (v1), https://arxiv.org/abs/2107.14576, DOI:
   https://doi.org/10.1109/REDUNDANCY52534.2021.9606478. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.WeightShell
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Papers.arxiv_2107_14576.WeightSpectrumIdentity
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.Data.Nat.Choose.Central
import Mathlib.FieldTheory.Finiteness
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic
import TauCeti.InformationTheory.Hamming

/-!
# Uniform Weight Spectrum of Linear and Affine Codes

This module formalizes Section 1 and the first part and sharpness constructions of Section 3 of
Vladimir N. Potapov, *On weight spectrum of linear codes* (`arXiv:2107.14576v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2107_14576.uniformSpectrumRatio`,
  `Papers.arxiv_2107_14576.HasUniformWeightSpectrum`: maximum coset weight-shell ratio
  $\alpha(V) = \max_{i, x} |\mathcal{A}_i(x + V)| / |V|$ and asymptotic uniform weight spectrum.
* `Papers.arxiv_2107_14576.tendsto_finrank_direction_atTop_of_hasUniformWeightSpectrum`,
  `Papers.arxiv_2107_14576.tendsto_finrank_atTop_of_hasUniformWeightSpectrum`: affine and linear
  codes over a fixed finite field with uniform weight spectrum satisfy $\dim V_n \to \infty$.
* `Papers.arxiv_2107_14576.uniformSpectrumRatio_le_of_le`,
  `Papers.arxiv_2107_14576.hasUniformWeightSpectrum_of_le` (`unispec2`): bipartite
  double-counting bound $\alpha(V) \le \alpha(U) / (1 - \alpha(U))$ for linear codes $U \le V$
  over arbitrary finite fields.
* `Papers.arxiv_2107_14576.uniformSpectrumRatio_top_le`,
  `Papers.arxiv_2107_14576.hasUniformWeightSpectrum_top`,
  `Papers.arxiv_2107_14576.uniformSpectrumRatio_top_field_le`,
  `Papers.arxiv_2107_14576.hasUniformWeightSpectrum_top_field`,
  `Papers.arxiv_2107_14576.hasUniformWeightSpectrum_of_tendsto_weightDistribution_one`
  (`unispec3`): central-binomial bound $\alpha(\mathbb{F}_2^n) \le 1 / \sqrt{n + 1}$, $q$-ary
  full-space bound $\alpha(F^n) \le \sqrt{|F| / (2(n + 1))}$, and the weight-$1$ criterion
  $|\mathcal{A}_1(V_n)| \to \infty$.
* `Papers.arxiv_2107_14576.extremalAffineCode`,
  `Papers.arxiv_2107_14576.halfDimCounterexampleCode`: extremal constant-weight affine codes
  $M_{2m+i, i}$ and half-rate linear counterexample codes $C_{2m}$ with exact middle-weight and
  weight-$2$ shell counts.

## Source correspondence

Corresponds to Section 1 and Section 3 of `main.tex`
(`arXiv:2107.14576v1`):
* Section 1 (`main.tex:106-113`): `uniformSpectrumRatio`, `HasUniformWeightSpectrum`,
  `tendsto_finrank_direction_atTop_of_hasUniformWeightSpectrum`,
  `tendsto_finrank_atTop_of_hasUniformWeightSpectrum`,
  `uniformSpectrumRatio_top_field_le`, `hasUniformWeightSpectrum_top_field`.
* ``: `uniformSpectrumRatio_le_of_le`, `hasUniformWeightSpectrum_of_le`.
* ``: `uniformSpectrumRatio_top_le`, `hasUniformWeightSpectrum_top`,
  `hasUniformWeightSpectrum_of_tendsto_weightDistribution_one`.
* Section 3 sharpness examples (`main.tex:362-372`): `extremalAffineCode`,
  `halfDimCounterexampleCode`, `finrank_halfDimCounterexampleCode`,
  `weightDistribution_middle_halfDimCounterexampleCode_of_odd`,
  `weightDistribution_middle_halfDimCounterexampleCode_of_even`,
  `weightDistribution_middle_halfDimCounterexampleCode`,
  `not_hasUniformWeightSpectrum_halfDimCounterexampleCode`,
  `weightDistribution_two_halfDimCounterexampleCode_of_ne_two`,
  `weightDistribution_two_halfDimCounterexampleCode_two`,
  `weightDistribution_two_halfDimCounterexampleCode`,
  `tendsto_weightDistribution_two_halfDimCounterexampleCode`.

## Formalization Notes

In `main.tex:369-372` (`arXiv:2107.14576v1`), for $C_n = M_{n,0} \cup (v + M_{n,0})$ ($n = 2m$,
$m \ge 1$): $|\mathcal{A}_m(C_{2m})|$ equals $2^m$ for odd $m$ and $2^m + \binom{m}{m/2}$ for even
$m$, and $|\mathcal{A}_2(C_{2m})|$ equals $m$ for $m \ne 2$ and $6$ at $m = 2$; hence
$|\mathcal{A}_m(C_{2m})| \ge 2^m$ and $|\mathcal{A}_2(C_{2m})| \ge m \to \infty$ hold for all $m$.
-/

public section

namespace Papers.arxiv_2107_14576

open Finset Filter Topology
open scoped Pointwise

/-! ### Section 1: Uniform Weight Spectrum Ratio and Asymptotic Predicate -/

section UniformSpectrumRatio

variable {ι F : Type*} [Fintype ι] [Field F] [Finite F]

/-- Maximum coset weight-shell ratio
$\alpha(V) = \sup_{i \in \mathbb{N},\, x \in \iota \to F} |\mathcal{A}_i(x + V)| / |V|$ of an
affine code $V \subseteq (\iota \to F)$, equal to $0$ when $V = \bot$. -/
@[expose] noncomputable def uniformSpectrumRatio (V : AffineSubspace F (ι → F)) : ℝ :=
  let _ : DecidableEq F := Classical.decEq F
  ⨆ (i : ℕ) (x : ι → F),
    ((x +ᵥ (V : Set (ι → F))).weightDistribution i : ℝ) / (Nat.card V : ℝ)

omit [Finite F] in
/-- Definitional unfolding of `uniformSpectrumRatio`. -/
theorem uniformSpectrumRatio_def (V : AffineSubspace F (ι → F)) :
    uniformSpectrumRatio V =
      let _ : DecidableEq F := Classical.decEq F
      ⨆ (i : ℕ) (x : ι → F),
        ((x +ᵥ (V : Set (ι → F))).weightDistribution i : ℝ) / (Nat.card V : ℝ) :=
  rfl

omit [Finite F] in
/-- `uniformSpectrumRatio` agrees with any `[DecidableEq F]` instance on `F`. -/
theorem uniformSpectrumRatio_eq_iSup [DecidableEq F] (V : AffineSubspace F (ι → F)) :
    uniformSpectrumRatio V =
      ⨆ (i : ℕ) (x : ι → F),
        ((x +ᵥ (V : Set (ι → F))).weightDistribution i : ℝ) / (Nat.card V : ℝ) := by
  rw [uniformSpectrumRatio_def]; congr!

omit [Fintype ι] [Finite F] in
private lemma natCard_vadd_set (S : Set (ι → F)) (x : ι → F) :
    Nat.card ↑(x +ᵥ S) = Nat.card S := by
  refine Nat.card_congr
    { toFun := fun y ↦ ⟨-x + y.1, ?_⟩
      invFun := fun z ↦ ⟨x + z.1, z.1, z.2, rfl⟩
      left_inv := fun y ↦ Subtype.ext (add_neg_cancel_left x y.1)
      right_inv := fun z ↦ Subtype.ext (neg_add_cancel_left x z.1) }
  rcases y.2 with ⟨z, hz, hy⟩
  change x + z = y.1 at hy
  simpa [← hy, neg_add_cancel_left] using hz

private lemma div_weightDistribution_vadd_le_one [DecidableEq F]
    (V : AffineSubspace F (ι → F)) (i : ℕ) (x : ι → F) :
    ((x +ᵥ (V : Set (ι → F))).weightDistribution i : ℝ) / (Nat.card V : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos (Nat.card V) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    have hle : (x +ᵥ (V : Set (ι → F))).weightDistribution i ≤
        Nat.card ↑(x +ᵥ (V : Set (ι → F))) := by
      rw [← Set.sum_weightDistribution (Set.toFinite _)]
      by_cases hi : i ≤ Fintype.card ι
      · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range_succ_iff.mpr hi)
      · simp [Set.weightDistribution_eq_zero_of_card_lt (by omega : Fintype.card ι < i)]
    exact_mod_cast hle.trans_eq (natCard_vadd_set (V : Set (ι → F)) x)

/-- Every normalized coset weight count is bounded by `uniformSpectrumRatio V`. -/
theorem div_le_uniformSpectrumRatio [DecidableEq F] (V : AffineSubspace F (ι → F))
    (i : ℕ) (x : ι → F) :
    ((x +ᵥ (V : Set (ι → F))).weightDistribution i : ℝ) / (Nat.card V : ℝ) ≤
      uniformSpectrumRatio V := by
  rw [uniformSpectrumRatio_eq_iSup]
  have hbx : ∀ j, BddAbove (Set.range fun y : ι → F ↦
      ((y +ᵥ (V : Set (ι → F))).weightDistribution j : ℝ) / (Nat.card V : ℝ)) :=
    fun j ↦ ⟨1, by rintro _ ⟨y, rfl⟩; exact div_weightDistribution_vadd_le_one V j y⟩
  have hbi : BddAbove (Set.range fun j : ℕ ↦ ⨆ y : ι → F,
      ((y +ᵥ (V : Set (ι → F))).weightDistribution j : ℝ) / (Nat.card V : ℝ)) :=
    ⟨1, by rintro _ ⟨j, rfl⟩; exact ciSup_le (div_weightDistribution_vadd_le_one V j)⟩
  exact (le_ciSup (hbx i) x).trans (le_ciSup hbi i)

/-- `uniformSpectrumRatio` is always nonnegative. -/
theorem uniformSpectrumRatio_nonneg (V : AffineSubspace F (ι → F)) :
    0 ≤ uniformSpectrumRatio V := by
  classical
  exact (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
    (div_le_uniformSpectrumRatio V 0 0)

/-- `uniformSpectrumRatio` is at most $1$. -/
theorem uniformSpectrumRatio_le_one (V : AffineSubspace F (ι → F)) :
    uniformSpectrumRatio V ≤ 1 := by
  classical
  rw [uniformSpectrumRatio_eq_iSup]
  exact ciSup_le fun i ↦ ciSup_le fun x ↦ div_weightDistribution_vadd_le_one V i x

/-- Upper bound $|\mathcal{A}_i(x + V)| \le \alpha(V)\,|V|$ for every weight $i$ and shift $x$. -/
theorem weightDistribution_vadd_le_uniformSpectrumRatio_mul [DecidableEq F]
    (V : AffineSubspace F (ι → F)) (i : ℕ) (x : ι → F) :
    ((x +ᵥ (V : Set (ι → F))).weightDistribution i : ℝ) ≤
      uniformSpectrumRatio V * (Nat.card V : ℝ) := by
  by_cases hne : Nonempty V
  · exact (div_le_iff₀ (Nat.cast_pos.mpr Nat.card_pos)).mp (div_le_uniformSpectrumRatio V i x)
  · have hemp : x +ᵥ (V : Set (ι → F)) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, hy, _⟩ ↦ hne ⟨_, hy⟩
    rw [hemp, Set.weightDistribution_def]
    simp only [Set.mem_empty_iff_false, false_and, Nat.card_of_isEmpty, Nat.cast_zero]
    exact mul_nonneg (uniformSpectrumRatio_nonneg V) (Nat.cast_nonneg _)

/-- For any nonempty affine code $V$, $1 \le |V|\,\alpha(V)$. -/
theorem one_le_card_mul_uniformSpectrumRatio (V : AffineSubspace F (ι → F)) [Nonempty V] :
    1 ≤ (Nat.card V : ℝ) * uniformSpectrumRatio V := by
  classical
  obtain ⟨y, hy⟩ := ‹Nonempty V›
  have hmem : y ∈ (0 : ι → F) +ᵥ (V : Set (ι → F)) := ⟨y, hy, zero_add y⟩
  have hne : ((0 : ι → F) +ᵥ (V : Set (ι → F))).weightDistribution (hammingNorm y) ≠ 0 :=
    (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mpr ⟨y, hmem, rfl⟩
  have h1 : (1 : ℝ) ≤ ((0 : ι → F) +ᵥ (V : Set (ι → F))).weightDistribution (hammingNorm y) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
  linarith [weightDistribution_vadd_le_uniformSpectrumRatio_mul V (hammingNorm y) 0]

end UniformSpectrumRatio

section UniformWeightSpectrumSeq

private lemma nonempty_toAffineSubspace {ι F : Type*} [Field F] (U : Submodule F (ι → F)) :
    Nonempty U.toAffineSubspace :=
  ⟨⟨0, U.zero_mem⟩⟩

/-- A sequence of nonempty affine codes $V_n \subseteq (\iota_n \to F_n)$ has a *uniform weight
spectrum* when $\alpha(V_n) \to 0$ as $n \to \infty$. -/
@[expose] def HasUniformWeightSpectrum {ι : ℕ → Type*} {F : ℕ → Type*}
    [∀ n, Fintype (ι n)] [∀ n, Field (F n)]
    (V : ∀ n, AffineSubspace (F n) (ι n → F n)) : Prop :=
  (∀ n, Nonempty (V n)) ∧
    Tendsto (fun n ↦ uniformSpectrumRatio (V n)) atTop (𝓝 0)

/-- Definitional unfolding of `HasUniformWeightSpectrum`. -/
theorem hasUniformWeightSpectrum_def {ι : ℕ → Type*} {F : ℕ → Type*}
    [∀ n, Fintype (ι n)] [∀ n, Field (F n)]
    (V : ∀ n, AffineSubspace (F n) (ι n → F n)) :
    HasUniformWeightSpectrum V ↔
      (∀ n, Nonempty (V n)) ∧
        Tendsto (fun n ↦ uniformSpectrumRatio (V n)) atTop (𝓝 0) :=
  Iff.rfl

private lemma natCard_affineSubspace_eq_natCard_direction {ι F : Type*} [Field F]
    (V : AffineSubspace F (ι → F)) [Nonempty V] :
    Nat.card V = Nat.card V.direction := by
  obtain ⟨p, hp⟩ := ‹Nonempty V›
  refine Nat.card_congr
    { toFun := fun y ↦ ⟨y.1 - p, vsub_eq_sub y.1 p ▸ AffineSubspace.vsub_mem_direction y.2 hp⟩
      invFun := fun d ↦ ⟨d.1 + p, AffineSubspace.vadd_mem_of_mem_direction d.2 hp⟩
      left_inv := fun y ↦ Subtype.ext (sub_add_cancel y.1 p)
      right_inv := fun d ↦ Subtype.ext (add_sub_cancel_right d.1 p) }

/-- If a sequence of affine codes $V_n \subseteq (\iota_n \to F)$ over a fixed finite field $F$
has a uniform weight spectrum, then $\dim_F V_n \to \infty$. -/
theorem tendsto_finrank_direction_atTop_of_hasUniformWeightSpectrum {F : Type*} [Field F]
    [Finite F] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {V : ∀ n, AffineSubspace F (ι n → F)} (hV : HasUniformWeightSpectrum V) :
    Tendsto (fun n ↦ Module.finrank F (V n).direction) atTop atTop := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [tendsto_atTop_atTop]
  intro B
  have hq_pos : (0 : ℝ) < (Nat.card F : ℝ) ^ B := pow_pos (Nat.cast_pos.mpr Nat.card_pos) B
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hV.2.eventually (gt_mem_nhds (inv_pos.mpr hq_pos)))
  refine ⟨N, fun n hn ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have _ : Nonempty (V n) := hV.1 n
  have hcard : Nat.card (V n) = Nat.card F ^ Module.finrank F (V n).direction :=
    (natCard_affineSubspace_eq_natCard_direction (V n)).trans
      (Module.natCard_eq_pow_finrank (K := F) (V := (V n).direction))
  have hle_pow : ((Nat.card F : ℝ) ^ Module.finrank F (V n).direction) ≤ (Nat.card F : ℝ) ^ B :=
    pow_le_pow_right₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne') hlt.le
  have h1 := one_le_card_mul_uniformSpectrumRatio (V n)
  rw [hcard, Nat.cast_pow] at h1
  have hvn_pos : (0 : ℝ) < (Nat.card F : ℝ) ^ Module.finrank F (V n).direction :=
    pow_pos (Nat.cast_pos.mpr Nat.card_pos) _
  have hmul : ((Nat.card F : ℝ) ^ Module.finrank F (V n).direction) *
      uniformSpectrumRatio (V n) < 1 :=
    calc ((Nat.card F : ℝ) ^ Module.finrank F (V n).direction) * uniformSpectrumRatio (V n)
        < ((Nat.card F : ℝ) ^ Module.finrank F (V n).direction) * ((Nat.card F : ℝ) ^ B)⁻¹ :=
          mul_lt_mul_of_pos_left (hN n hn) hvn_pos
      _ ≤ ((Nat.card F : ℝ) ^ B) * ((Nat.card F : ℝ) ^ B)⁻¹ :=
          mul_le_mul_of_nonneg_right hle_pow (inv_nonneg.mpr hq_pos.le)
      _ = 1 := mul_inv_cancel₀ hq_pos.ne'
  linarith

/-- If a sequence of linear codes $V_n$ over a fixed finite field $F$ has a uniform weight
spectrum, then $\dim_F V_n \to \infty$. -/
theorem tendsto_finrank_atTop_of_hasUniformWeightSpectrum {F : Type*} [Field F] [Finite F]
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {V : ∀ n, TauCeti.LinearCode F (ι n)}
    (hV : HasUniformWeightSpectrum (fun n ↦ (V n).toAffineSubspace)) :
    Tendsto (fun n ↦ Module.finrank F (V n)) atTop atTop := by
  have heq : (fun n ↦ Module.finrank F (V n)) =
      fun n ↦ Module.finrank F (V n).toAffineSubspace.direction :=
    funext fun n ↦ by rw [Submodule.toAffineSubspace_direction]
  rw [heq]
  exact tendsto_finrank_direction_atTop_of_hasUniformWeightSpectrum hV

end UniformWeightSpectrumSeq

/-! ### Section 3 (Part 1): Subcode Monotonicity and Weight-1 Criterion -/

section SubcodeMonotonicity

private lemma mem_vadd_submodule_iff {ι R : Type*} [Ring R] (U : Submodule R (ι → R))
    (w x : ι → R) :
    x ∈ w +ᵥ (U : Set (ι → R)) ↔ x - w ∈ U :=
  ⟨by rintro ⟨u, hu, h⟩; change w + u = x at h; simpa [← h] using hu,
   fun h ↦ ⟨x - w, h, add_sub_cancel w x⟩⟩

private lemma card_filter_sub_mem {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F] [Fintype F]
    (U : TauCeti.LinearCode F ι) [DecidablePred (· ∈ U)] (v : ι → F) :
    (Finset.univ.filter fun x : ι → F ↦ x - v ∈ U).card = Nat.card U := by
  have hfin := Set.toFinite (v +ᵥ (U : Set (ι → F)))
  have heq : (Finset.univ.filter fun x : ι → F ↦ x - v ∈ U) = hfin.toFinset := by
    ext x; simp [mem_vadd_submodule_iff]
  rw [heq, ← Nat.card_eq_card_finite_toFinset hfin, natCard_vadd_set (U : Set (ι → F)) v]
  rfl

private lemma card_filter_sub_mem_weight {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    [Fintype F] [DecidableEq F] (U : TauCeti.LinearCode F ι) [DecidablePred (· ∈ U)]
    (v : ι → F) (i : ℕ) :
    (Finset.univ.filter fun x : ι → F ↦ x - v ∈ U ∧ hammingNorm x = i).card =
      (v +ᵥ (U : Set (ι → F))).weightDistribution i := by
  have hfin := Set.toFinite (v +ᵥ (U : Set (ι → F)))
  rw [Set.weightDistribution_eq_card_filter hfin]
  congr 1; ext x; simp [mem_vadd_submodule_iff]

/-- Quantitative bipartite double-counting bound: for linear codes $U \le V$ over a finite field
$F$ with $\alpha(U) < 1$, $\alpha(V) \le \alpha(U) / (1 - \alpha(U))$. -/
theorem uniformSpectrumRatio_le_of_le {ι F : Type*} [Fintype ι] [Field F] [Finite F]
    {U V : TauCeti.LinearCode F ι} (hUV : U ≤ V)
    (hU : uniformSpectrumRatio U.toAffineSubspace < 1) :
    uniformSpectrumRatio V.toAffineSubspace ≤
      uniformSpectrumRatio U.toAffineSubspace /
        (1 - uniformSpectrumRatio U.toAffineSubspace) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  set αU := uniformSpectrumRatio U.toAffineSubspace
  have hαU_nonneg : 0 ≤ αU := uniformSpectrumRatio_nonneg U.toAffineSubspace
  have h1m_pos : 0 < 1 - αU := sub_pos.mpr hU
  rw [uniformSpectrumRatio_eq_iSup]
  refine ciSup_le fun i ↦ ciSup_le fun w ↦ ?_
  let S : Finset (ι → F) := Finset.univ.filter fun x ↦ x - w ∈ V
  let D₁ : Finset (ι → F) := S.filter fun x ↦ hammingNorm x = i
  let D₂ : Finset (ι → F) := S.filter fun x ↦ ¬ hammingNorm x = i
  let E : Finset ((ι → F) × (ι → F)) :=
    (D₁ ×ˢ D₂).filter fun p ↦ p.2 - p.1 ∈ U
  have hsubS : ∀ v ∈ S, ∀ x : ι → F, x - v ∈ U → x ∈ S := fun v hv x hx ↦ by
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨Finset.mem_univ _, by simpa using V.add_mem (hUV hx) hv.2⟩
  have hdeg₁ : ∀ v₁ ∈ D₁,
      (Nat.card U : ℝ) * (1 - αU) ≤ ((D₂.filter fun v₂ ↦ v₂ - v₁ ∈ U).card : ℝ) := by
    intro v₁ hv₁
    have hv₁S : v₁ ∈ S := (Finset.mem_filter.mp hv₁).1
    have hpart := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun x : ι → F ↦ x - v₁ ∈ U) (fun x ↦ hammingNorm x = i)
    have h1 : ((Finset.univ.filter fun x : ι → F ↦ x - v₁ ∈ U).filter
        fun x ↦ hammingNorm x = i) =
        Finset.univ.filter fun x ↦ x - v₁ ∈ U ∧ hammingNorm x = i := by ext x; simp
    have h2 : ((Finset.univ.filter fun x : ι → F ↦ x - v₁ ∈ U).filter
        fun x ↦ ¬ hammingNorm x = i) = D₂.filter fun v₂ ↦ v₂ - v₁ ∈ U := by
      ext v₂; simp only [D₂, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h, hn⟩ ↦ ⟨⟨hsubS v₁ hv₁S v₂ h, hn⟩, h⟩, fun ⟨⟨_, hn⟩, h⟩ ↦ ⟨h, hn⟩⟩
    rw [h1, h2, card_filter_sub_mem_weight U v₁ i, card_filter_sub_mem U v₁] at hpart
    have hpartR : (((v₁ +ᵥ (U : Set (ι → F))).weightDistribution i : ℝ) +
        ((D₂.filter fun v₂ ↦ v₂ - v₁ ∈ U).card : ℝ)) = (Nat.card U : ℝ) := by exact_mod_cast hpart
    have hwd_bound := weightDistribution_vadd_le_uniformSpectrumRatio_mul U.toAffineSubspace i v₁
    rw [Submodule.coe_toAffineSubspace] at hwd_bound
    have hcardU : Nat.card U.toAffineSubspace = Nat.card U := rfl
    rw [hcardU] at hwd_bound
    linarith
  have hdeg₂ : ∀ v₂ ∈ D₂,
      ((D₁.filter fun v₁ ↦ v₂ - v₁ ∈ U).card : ℝ) ≤ αU * (Nat.card U : ℝ) := by
    intro v₂ hv₂
    have hv₂S : v₂ ∈ S := (Finset.mem_filter.mp hv₂).1
    have heq : D₁.filter (fun v₁ ↦ v₂ - v₁ ∈ U) =
        Finset.univ.filter fun v₁ ↦ v₁ - v₂ ∈ U ∧ hammingNorm v₁ = i := by
      ext v₁; simp only [D₁, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨_, hw⟩, hu⟩ ↦ ⟨by simpa using U.neg_mem hu, hw⟩,
        fun ⟨hu, hw⟩ ↦ ⟨⟨hsubS v₂ hv₂S v₁ hu, hw⟩, by simpa using U.neg_mem hu⟩⟩
    rw [heq, card_filter_sub_mem_weight U v₂ i]
    have hwd_bound := weightDistribution_vadd_le_uniformSpectrumRatio_mul U.toAffineSubspace i v₂
    rw [Submodule.coe_toAffineSubspace] at hwd_bound
    have hcardU : Nat.card U.toAffineSubspace = Nat.card U := rfl
    rwa [hcardU] at hwd_bound
  have hlow : (D₁.card : ℝ) * ((Nat.card U : ℝ) * (1 - αU)) ≤ (E.card : ℝ) := by
    have hE₁ : E.card = ∑ v₁ ∈ D₁, (D₂.filter fun v₂ ↦ v₂ - v₁ ∈ U).card := by
      simp only [E, Finset.card_filter, Finset.sum_product]
    rw [hE₁, Nat.cast_sum]; simpa [nsmul_eq_mul] using Finset.sum_le_sum hdeg₁
  have hhigh : (E.card : ℝ) ≤ (D₂.card : ℝ) * (αU * (Nat.card U : ℝ)) := by
    have hE₂ : E.card = ∑ v₂ ∈ D₂, (D₁.filter fun v₁ ↦ v₂ - v₁ ∈ U).card := by
      simp only [E, Finset.card_filter, Finset.sum_product_right]
    rw [hE₂, Nat.cast_sum]; simpa [nsmul_eq_mul] using Finset.sum_le_sum hdeg₂
  have hUpos : (0 : ℝ) < Nat.card U := Nat.cast_pos.mpr Nat.card_pos
  have hineq : (D₁.card : ℝ) * (1 - αU) ≤ (D₂.card : ℝ) * αU := by nlinarith
  have hD₁ : D₁.card = (w +ᵥ (V.toAffineSubspace : Set (ι → F))).weightDistribution i := by
    rw [Submodule.coe_toAffineSubspace, ← card_filter_sub_mem_weight V w i]
    congr 1; ext x; simp [D₁, S]
  have hD₂ : (D₂.card : ℝ) ≤ (Nat.card V.toAffineSubspace : ℝ) := by
    have hcardV : Nat.card V.toAffineSubspace = Nat.card V := rfl
    rw [hcardV]
    exact_mod_cast (Finset.card_filter_le S _).trans_eq (card_filter_sub_mem V w)
  have _ : Nonempty V.toAffineSubspace := nonempty_toAffineSubspace V
  have hVpos : (0 : ℝ) < Nat.card V.toAffineSubspace := Nat.cast_pos.mpr Nat.card_pos
  rw [← hD₁, div_le_div_iff₀ hVpos h1m_pos]
  nlinarith

/-- If $U_n \le V_n$ are linear codes over finite fields and $U_n$ has a uniform weight spectrum,
then $V_n$ has a uniform weight spectrum. -/
theorem hasUniformWeightSpectrum_of_le {ι : ℕ → Type*} {F : ℕ → Type*}
    [∀ n, Fintype (ι n)] [∀ n, Field (F n)] [∀ n, Finite (F n)]
    {U V : ∀ n, TauCeti.LinearCode (F n) (ι n)} (hUV : ∀ n, U n ≤ V n)
    (hU : HasUniformWeightSpectrum (fun n ↦ (U n).toAffineSubspace)) :
    HasUniformWeightSpectrum (fun n ↦ (V n).toAffineSubspace) := by
  refine ⟨fun n ↦ nonempty_toAffineSubspace (V n), ?_⟩
  have hlim : Tendsto
      (fun n ↦ uniformSpectrumRatio (U n).toAffineSubspace /
        (1 - uniformSpectrumRatio (U n).toAffineSubspace))
      atTop (𝓝 0) := by
    have h := Filter.Tendsto.div hU.2 (tendsto_const_nhds.sub hU.2) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    rw [sub_zero, zero_div] at h
    exact h
  have hev : ∀ᶠ n in atTop,
      uniformSpectrumRatio (V n).toAffineSubspace ≤
        uniformSpectrumRatio (U n).toAffineSubspace /
          (1 - uniformSpectrumRatio (U n).toAffineSubspace) := by
    filter_upwards [hU.2.eventually (gt_mem_nhds zero_lt_one)] with n hn
    exact uniformSpectrumRatio_le_of_le (hUV n) hn
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun n ↦ uniformSpectrumRatio_nonneg _) hev

end SubcodeMonotonicity

/-! ### Full Binary Space and Corollary `unispec3` -/

section FullSpaceAndWeightOne

private lemma mul_centralBinom_sq_le_four_pow (k : ℕ) :
    (2 * k + 1) * (Nat.centralBinom k) ^ 2 ≤ 4 ^ (2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (k + 1) ^ 2 * ((2 * (k + 1) + 1) * (Nat.centralBinom (k + 1)) ^ 2) ≤
        (k + 1) ^ 2 * 4 ^ (2 * (k + 1)) :=
      calc (k + 1) ^ 2 * ((2 * (k + 1) + 1) * (Nat.centralBinom (k + 1)) ^ 2)
          = (2 * k + 3) * ((k + 1) * Nat.centralBinom (k + 1)) ^ 2 := by ring
        _ = (2 * k + 3) * (2 * (2 * k + 1) * Nat.centralBinom k) ^ 2 := by
            rw [Nat.succ_mul_centralBinom_succ]
        _ = 4 * (2 * k + 3) * (2 * k + 1) * ((2 * k + 1) * (Nat.centralBinom k) ^ 2) := by ring
        _ ≤ 4 * (2 * k + 3) * (2 * k + 1) * 4 ^ (2 * k) := Nat.mul_le_mul_left _ ih
        _ ≤ 4 * 4 * (k + 1) ^ 2 * 4 ^ (2 * k) := Nat.mul_le_mul_right _ (by nlinarith)
        _ = (k + 1) ^ 2 * 4 ^ (2 * (k + 1)) := by
            rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
    exact Nat.le_of_mul_le_mul_left hstep (by positivity)

private lemma add_one_mul_choose_middle_sq_le (n : ℕ) :
    (n + 1) * (n.choose (n / 2)) ^ 2 ≤ (2 ^ n) ^ 2 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, ← Nat.centralBinom_eq_two_mul_choose]
    refine (mul_centralBinom_sq_le_four_pow k).trans_eq ?_
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, ← pow_mul]; congr 1; ring
  · rw [show (2 * k + 1) / 2 = k by omega]
    have hcb : Nat.centralBinom (k + 1) = 2 * (2 * k + 1).choose k := by
      have hs : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k :=
        Nat.choose_symm_of_eq_add (by omega)
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
        Nat.choose_succ_succ' (2 * k + 1) k, hs, ← two_mul]
    have hmul := mul_centralBinom_sq_le_four_pow (k + 1)
    rw [hcb] at hmul
    have h4 : 4 * ((2 * k + 2) * ((2 * k + 1).choose k) ^ 2) ≤ 4 * (2 ^ (2 * k + 1)) ^ 2 :=
      calc 4 * ((2 * k + 2) * ((2 * k + 1).choose k) ^ 2)
          ≤ 4 * ((2 * (k + 1) + 1) * ((2 * k + 1).choose k) ^ 2) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (by omega))
        _ = (2 * (k + 1) + 1) * (2 * (2 * k + 1).choose k) ^ 2 := by ring
        _ ≤ 4 ^ (2 * (k + 1)) := hmul
        _ = 4 * (2 ^ (2 * k + 1)) ^ 2 := by
            rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, ← pow_mul, ← pow_add]
            congr 1; omega
    exact Nat.le_of_mul_le_mul_left h4 (by positivity)

private lemma choose_mul_pred_pow_le_sum_choose_middle {n i q : ℕ} (hq : 2 ≤ q) :
    n.choose i * (q - 1) ^ i ≤
      ∑ r ∈ Finset.range (n + 1), n.choose r * (q - 2) ^ r * (n - r).choose ((n - r) / 2) := by
  by_cases hi : i ≤ n
  · rw [show q - 1 = (q - 2) + 1 by omega, add_pow, Finset.mul_sum]
    refine (Finset.sum_le_sum fun r hr ↦ ?_).trans
      (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hi)))
    have hcm := Nat.choose_mul (n := n) (Finset.mem_range_succ_iff.mp hr)
    calc n.choose i * ((q - 2) ^ r * 1 ^ (i - r) * i.choose r)
        = (n.choose i * i.choose r) * (q - 2) ^ r := by rw [one_pow, mul_one]; ring
      _ = n.choose r * (q - 2) ^ r * (n - r).choose (i - r) := by rw [hcm]; ring
      _ ≤ n.choose r * (q - 2) ^ r * (n - r).choose ((n - r) / 2) :=
          Nat.mul_le_mul_left _ (Nat.choose_le_middle (i - r) (n - r))
  · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]; exact Nat.zero_le _

private lemma two_mul_add_one_mul_sum_choose_middle_sq_le {n q : ℕ} (hq : 2 ≤ q) :
    2 * ((n : ℝ) + 1) *
        (∑ r ∈ Finset.range (n + 1),
          (n.choose r : ℝ) * ((q - 2 : ℕ) : ℝ) ^ r *
            ((n - r).choose ((n - r) / 2) : ℝ)) ^ 2 ≤
      (q : ℝ) ^ n * (q : ℝ) ^ (n + 1) := by
  let u : ℕ → ℝ := fun r ↦ ((q - 2 : ℕ) : ℝ) ^ r * (2 : ℝ) ^ (n - r) * (n.choose r : ℝ)
  let f : ℕ → ℝ := fun r ↦ Real.sqrt (u r)
  let g : ℕ → ℝ := fun r ↦
    Real.sqrt (u r) * (((n - r).choose ((n - r) / 2) : ℝ) / (2 : ℝ) ^ (n - r))
  have hu_nonneg : ∀ r, 0 ≤ u r := fun r ↦ by positivity
  have hfg : ∀ r, f r * g r =
      (n.choose r : ℝ) * ((q - 2 : ℕ) : ℝ) ^ r * ((n - r).choose ((n - r) / 2) : ℝ) := fun r ↦ by
    have hsq : Real.sqrt (u r) * Real.sqrt (u r) = u r := Real.mul_self_sqrt (hu_nonneg r)
    have h2ne : (2 : ℝ) ^ (n - r) ≠ 0 := by positivity
    calc f r * g r
        = (Real.sqrt (u r) * Real.sqrt (u r)) *
            (((n - r).choose ((n - r) / 2) : ℝ) / (2 : ℝ) ^ (n - r)) := by ring
      _ = ((q - 2 : ℕ) : ℝ) ^ r * (2 : ℝ) ^ (n - r) * (n.choose r : ℝ) *
            (((n - r).choose ((n - r) / 2) : ℝ) / (2 : ℝ) ^ (n - r)) := by rw [hsq]
      _ = (n.choose r : ℝ) * ((q - 2 : ℕ) : ℝ) ^ r *
            ((n - r).choose ((n - r) / 2) : ℝ) := by field_simp [h2ne]
  have hq_add : ((q - 2 : ℕ) : ℝ) + 2 = (q : ℝ) := by exact_mod_cast (by omega : q - 2 + 2 = q)
  have hf_sum : ∑ r ∈ Finset.range (n + 1), f r ^ 2 = (q : ℝ) ^ n := by
    have hf2 : ∀ r, f r ^ 2 = ((q - 2 : ℕ) : ℝ) ^ r * (2 : ℝ) ^ (n - r) * (n.choose r : ℝ) :=
      fun r ↦ Real.sq_sqrt (hu_nonneg r)
    simp_rw [hf2, ← add_pow, hq_add]
  have hg_sum : 2 * ((n : ℝ) + 1) * ∑ r ∈ Finset.range (n + 1), g r ^ 2 ≤ (q : ℝ) ^ (n + 1) := by
    rw [Finset.mul_sum]
    have hterm : ∀ r ∈ Finset.range (n + 1), 2 * ((n : ℝ) + 1) * g r ^ 2 ≤
        ((q - 2 : ℕ) : ℝ) ^ r * (2 : ℝ) ^ (n + 1 - r) * ((n + 1).choose r : ℝ) := by
      intro r hr_mem
      have hr : r ≤ n := Finset.mem_range_succ_iff.mp hr_mem
      have hmid_real : ((n - r + 1 : ℕ) : ℝ) * (((n - r).choose ((n - r) / 2) : ℝ)) ^ 2 ≤
          ((2 : ℝ) ^ (n - r)) ^ 2 := by
        exact_mod_cast add_one_mul_choose_middle_sq_le (n - r)
      have hdiv_le : ((n - r + 1 : ℕ) : ℝ) *
          ((((n - r).choose ((n - r) / 2) : ℝ) / (2 : ℝ) ^ (n - r)) ^ 2) ≤ 1 := by
        rw [div_pow, ← mul_div_assoc, div_le_one (by positivity)]; exact hmid_real
      have hg_le : ((n - r + 1 : ℕ) : ℝ) * g r ^ 2 ≤ u r := by
        have hg2 : g r ^ 2 =
            u r * ((((n - r).choose ((n - r) / 2) : ℝ) / (2 : ℝ) ^ (n - r)) ^ 2) := by
          simp only [g, mul_pow, Real.sq_sqrt (hu_nonneg r)]
        calc ((n - r + 1 : ℕ) : ℝ) * g r ^ 2
            = u r * (((n - r + 1 : ℕ) : ℝ) *
                ((((n - r).choose ((n - r) / 2) : ℝ) / (2 : ℝ) ^ (n - r)) ^ 2)) := by
              rw [hg2]; ring
          _ ≤ u r * 1 := mul_le_mul_of_nonneg_left hdiv_le (hu_nonneg r)
          _ = u r := mul_one _
      have hsymm : (n + 1).choose (n - r + 1) = (n + 1).choose r :=
        Nat.choose_symm_of_eq_add (by omega)
      have hch : (n + 1) * n.choose r = (n + 1).choose r * (n - r + 1) := by
        rw [← Nat.choose_symm hr, Nat.add_one_mul_choose_eq, hsymm]
      have hnat_id : 2 * (n + 1) * ((q - 2) ^ r * 2 ^ (n - r) * n.choose r) =
          (n - r + 1) * ((q - 2) ^ r * 2 ^ (n + 1 - r) * (n + 1).choose r) := by
        have hpow : 2 ^ (n + 1 - r) = 2 ^ (n - r) * 2 := by
          rw [show n + 1 - r = (n - r) + 1 by omega, pow_succ]
        calc 2 * (n + 1) * ((q - 2) ^ r * 2 ^ (n - r) * n.choose r)
            = 2 * ((q - 2) ^ r * 2 ^ (n - r)) * ((n + 1) * n.choose r) := by ring
          _ = 2 * ((q - 2) ^ r * 2 ^ (n - r)) * ((n + 1).choose r * (n - r + 1)) := by rw [hch]
          _ = (n - r + 1) * ((q - 2) ^ r * (2 ^ (n - r) * 2) * (n + 1).choose r) := by ring
          _ = (n - r + 1) * ((q - 2) ^ r * 2 ^ (n + 1 - r) * (n + 1).choose r) := by rw [hpow]
      have hreal_id : 2 * ((n : ℝ) + 1) * u r =
          ((n - r + 1 : ℕ) : ℝ) *
            (((q - 2 : ℕ) : ℝ) ^ r * (2 : ℝ) ^ (n + 1 - r) * ((n + 1).choose r : ℝ)) := by
        simpa [u] using (congrArg (Nat.cast (R := ℝ)) hnat_id)
      refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < ((n - r + 1 : ℕ) : ℝ))
      calc ((n - r + 1 : ℕ) : ℝ) * (2 * ((n : ℝ) + 1) * g r ^ 2)
          = 2 * ((n : ℝ) + 1) * (((n - r + 1 : ℕ) : ℝ) * g r ^ 2) := by ring
        _ ≤ 2 * ((n : ℝ) + 1) * u r := mul_le_mul_of_nonneg_left hg_le (by positivity)
        _ = _ := hreal_id
    refine (Finset.sum_le_sum hterm).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_succ (n + 1))) (fun _ _ _ ↦ by positivity)).trans_eq ?_)
    rw [← add_pow, hq_add]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 1)) f g
  simp_rw [hfg] at hcs; rw [hf_sum] at hcs
  calc 2 * ((n : ℝ) + 1) *
          (∑ r ∈ Finset.range (n + 1),
            (n.choose r : ℝ) * ((q - 2 : ℕ) : ℝ) ^ r *
              ((n - r).choose ((n - r) / 2) : ℝ)) ^ 2
      ≤ 2 * ((n : ℝ) + 1) * ((q : ℝ) ^ n * ∑ r ∈ Finset.range (n + 1), g r ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (q : ℝ) ^ n * (2 * ((n : ℝ) + 1) * ∑ r ∈ Finset.range (n + 1), g r ^ 2) := by ring
    _ ≤ (q : ℝ) ^ n * (q : ℝ) ^ (n + 1) := mul_le_mul_of_nonneg_left hg_sum (by positivity)

/-- Quantitative $q$-ary upper bound $\alpha(F^\iota) \le \sqrt{|F| / (2\,(|\iota| + 1))}$ for
the full ambient code `⊤` over any finite field $F$. -/
theorem uniformSpectrumRatio_top_field_le {F : Type*} [Field F] [Finite F]
    {ι : Type*} [Fintype ι] :
    uniformSpectrumRatio (⊤ : TauCeti.LinearCode F ι).toAffineSubspace ≤
      Real.sqrt ((Nat.card F : ℝ) / (2 * ((Fintype.card ι : ℝ) + 1))) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  set n := Fintype.card ι
  set q := Fintype.card F
  have hq_card : Nat.card F = q := Nat.card_eq_fintype_card
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  rw [hq_card, uniformSpectrumRatio_eq_iSup]
  refine ciSup_le fun i ↦ ciSup_le fun x ↦ ?_
  have hvadd : x +ᵥ ((⊤ : TauCeti.LinearCode F ι).toAffineSubspace : Set (ι → F)) =
      Set.univ := Set.eq_univ_of_forall fun y ↦ ⟨y - x, trivial, add_sub_cancel x y⟩
  have hwd : (Set.univ : Set (ι → F)).weightDistribution i = n.choose i * (q - 1) ^ i := by
    rw [Set.weightDistribution_eq_card_filter (Set.toFinite _)]
    have heq : (Set.toFinite (Set.univ : Set (ι → F))).toFinset.filter
        (fun y ↦ hammingNorm y = i) = TauCeti.weightShell ι F i := by
      ext y; simp [TauCeti.mem_weightShell]
    rw [heq, TauCeti.card_weightShell]
  have hcard : Nat.card (⊤ : TauCeti.LinearCode F ι).toAffineSubspace = q ^ n := by
    change Nat.card (⊤ : Submodule F (ι → F)) = q ^ n
    rw [Module.natCard_eq_pow_finrank (K := F), hq_card, finrank_top,
      Module.finrank_fintype_fun_eq_card]
  rw [hvadd, hwd, hcard]
  refine Real.le_sqrt_of_sq_le ?_
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  rw [div_pow, Nat.cast_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hle_sum : ((n.choose i * (q - 1) ^ i : ℕ) : ℝ) ≤
      ∑ r ∈ Finset.range (n + 1),
        (n.choose r : ℝ) * ((q - 2 : ℕ) : ℝ) ^ r * ((n - r).choose ((n - r) / 2) : ℝ) := by
    exact_mod_cast choose_mul_pred_pow_le_sum_choose_middle hq2
  have hsq_le := pow_le_pow_left₀ (Nat.cast_nonneg _) hle_sum 2
  calc ((n.choose i * (q - 1) ^ i : ℕ) : ℝ) ^ 2 * (2 * ((n : ℝ) + 1))
      = 2 * ((n : ℝ) + 1) * ((n.choose i * (q - 1) ^ i : ℕ) : ℝ) ^ 2 := by ring
    _ ≤ 2 * ((n : ℝ) + 1) *
          (∑ r ∈ Finset.range (n + 1),
            (n.choose r : ℝ) * ((q - 2 : ℕ) : ℝ) ^ r *
              ((n - r).choose ((n - r) / 2) : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le (by positivity)
    _ ≤ (q : ℝ) ^ n * (q : ℝ) ^ (n + 1) := two_mul_add_one_mul_sum_choose_middle_sq_le hq2
    _ = (q : ℝ) * ((q : ℝ) ^ n) ^ 2 := by rw [pow_succ]; ring

/-- Any sequence of full ambient $q$-ary spaces $F^{\iota_n}$ over a fixed finite field $F$ with
$|\iota_n| \to \infty$ has a uniform weight spectrum. -/
theorem hasUniformWeightSpectrum_top_field {F : Type*} [Field F] [Finite F]
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (hcard : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop) :
    HasUniformWeightSpectrum
      (fun n ↦ (⊤ : TauCeti.LinearCode F (ι n)).toAffineSubspace) := by
  refine ⟨fun _ ↦ nonempty_toAffineSubspace ⊤, ?_⟩
  have hcast : Tendsto (fun n ↦ 2 * ((Fintype.card (ι n) : ℝ) + 1)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop zero_lt_two
      ((tendsto_natCast_atTop_atTop.comp hcard).atTop_add tendsto_const_nhds)
  have hdiv : Tendsto
      (fun n ↦ (Nat.card F : ℝ) / (2 * ((Fintype.card (ι n) : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hcast)
  have hlim : Tendsto
      (fun n ↦ Real.sqrt ((Nat.card F : ℝ) / (2 * ((Fintype.card (ι n) : ℝ) + 1))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hdiv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ uniformSpectrumRatio_nonneg _) (fun _ ↦ uniformSpectrumRatio_top_field_le)

/-- Central-binomial upper bound $\alpha(\mathbb{F}_2^\iota) \le 1 / \sqrt{|\iota| + 1}$ for the
full binary ambient code `⊤`. -/
theorem uniformSpectrumRatio_top_le {ι : Type*} [Fintype ι] :
    uniformSpectrumRatio (⊤ : TauCeti.LinearCode (ZMod 2) ι).toAffineSubspace ≤
      1 / Real.sqrt (Fintype.card ι + 1) := by
  refine uniformSpectrumRatio_top_field_le.trans_eq ?_
  rw [Nat.card_eq_fintype_card, ZMod.card, Nat.cast_ofNat]
  have hdiv : (2 : ℝ) / (2 * ((Fintype.card ι : ℝ) + 1)) = ((Fintype.card ι : ℝ) + 1)⁻¹ := by
    field_simp
  rw [hdiv, Real.sqrt_inv, one_div]

/-- Any sequence of full binary spaces $\mathbb{F}_2^{\iota_n}$ with $|\iota_n| \to \infty$ has a
uniform weight spectrum. -/
theorem hasUniformWeightSpectrum_top {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (hcard : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop) :
    HasUniformWeightSpectrum
      (fun n ↦ (⊤ : TauCeti.LinearCode (ZMod 2) (ι n)).toAffineSubspace) :=
  hasUniformWeightSpectrum_top_field hcard

private lemma zmod_two_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
private lemma zmod_two_add_one_ne_self : ∀ a : ZMod 2, a ≠ a + 1 := by decide
private lemma zmod_two_add_one_ne_zero_iff : ∀ a : ZMod 2, a + 1 ≠ 0 ↔ ¬ a ≠ 0 := by decide
private lemma one_add_one_zmod_two : (1 : ZMod 2) + 1 = 0 := by decide

private lemma binary_hammingNorm_eq_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ZMod 2) :
    hammingNorm x = 1 ↔ ∃ j : ι, x = Pi.single j 1 := by
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hx
    refine ⟨j, funext fun i ↦ ?_⟩
    by_cases hij : i = j
    · subst hij
      have hmem : i ∈ Finset.univ.filter (fun k ↦ x k ≠ 0) := by
        rw [hj]; exact Finset.mem_singleton_self i
      rcases zmod_two_eq_zero_or_one (x i) with h0 | h1
      · exact False.elim ((Finset.mem_filter.mp hmem).2 h0)
      · simp [h1]
    · have hzero : x i = 0 := by
        by_contra hne
        have hmem : i ∈ Finset.univ.filter (fun k ↦ x k ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        rw [hj, Finset.mem_singleton] at hmem
        exact hij hmem
      simp [hzero, Pi.single_eq_of_ne hij]
  · rintro ⟨j, rfl⟩
    have heq : (Finset.univ.filter fun i : ι ↦ (Pi.single j (1 : ZMod 2) : ι → ZMod 2) i ≠ 0) =
        {j} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    exact (congrArg Finset.card heq).trans (Finset.card_singleton j)

private lemma exists_subcode_uniformSpectrumRatio_le_of_weightOne {ι : Type*} [Fintype ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) :
    ∃ U : TauCeti.LinearCode (ZMod 2) ι, U ≤ C ∧
      uniformSpectrumRatio U.toAffineSubspace ≤
        1 / Real.sqrt (((C : Set (ι → ZMod 2)).weightDistribution 1 : ℝ) + 1) := by
  classical
  let s : Set ι := {j : ι | Pi.single j (1 : ZMod 2) ∈ C}
  let φ : (s → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) :=
    { toFun := fun y i ↦ if hi : i ∈ s then y ⟨i, hi⟩ else 0
      map_add' := fun y₁ y₂ ↦ by ext i; by_cases hi : i ∈ s <;> simp [hi]
      map_smul' := fun c y ↦ by ext i; by_cases hi : i ∈ s <;> simp [hi] }
  have hφ_inj : Function.Injective φ := fun y₁ y₂ h ↦
    funext fun ⟨i, hi⟩ ↦ by simpa [φ, hi] using congrFun h i
  let U : TauCeti.LinearCode (ZMod 2) ι := LinearMap.range φ
  have hUC : U ≤ C := by
    rintro _ ⟨y, rfl⟩
    have hsum : φ y = ∑ j : s, y j • Pi.single (j : ι) (1 : ZMod 2) := by
      ext i; rw [Finset.sum_apply]
      by_cases hi : i ∈ s
      · rw [Finset.sum_eq_single ⟨i, hi⟩]
        · simp [φ, hi]
        · intro b _ hb; simp [Pi.single_eq_of_ne fun h : i = b ↦ hb (Subtype.ext h.symm)]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · rw [Finset.sum_eq_zero fun b _ ↦ by
          simp [Pi.single_eq_of_ne fun h : i = b ↦ hi (h ▸ b.2)]]
        simp [φ, hi]
    rw [hsum]; exact Submodule.sum_mem C fun j _ ↦ C.smul_mem (y j) j.2
  have hs_card : Fintype.card s = (C : Set (ι → ZMod 2)).weightDistribution 1 := by
    rw [Set.weightDistribution_def, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.ofBijective
      (fun j : s ↦ ⟨Pi.single j.1 1, j.2, (binary_hammingNorm_eq_one_iff _).mpr ⟨j.1, rfl⟩⟩)
      ⟨fun j₁ j₂ h ↦ Subtype.ext (by
        by_contra hne
        have h1 := congrFun (congrArg Subtype.val h) j₁.1
        simp [Pi.single_eq_of_ne hne] at h1),
       fun x ↦ by
        obtain ⟨j, hj⟩ := (binary_hammingNorm_eq_one_iff x.1).mp x.2.2
        have hjs : j ∈ s := by simpa [s, ← hj] using x.2.1
        exact ⟨⟨j, hjs⟩, Subtype.ext hj.symm⟩⟩)
  refine ⟨U, hUC, (?_ : uniformSpectrumRatio U.toAffineSubspace ≤
      uniformSpectrumRatio (⊤ : TauCeti.LinearCode (ZMod 2) s).toAffineSubspace).trans
      (hs_card ▸ uniformSpectrumRatio_top_le)⟩
  rw [uniformSpectrumRatio_eq_iSup]
  refine ciSup_le fun i ↦ ciSup_le fun w ↦ ?_
  let c := hammingNorm (sᶜ.domRestrict w)
  have hcardU : Nat.card U.toAffineSubspace =
      Nat.card (⊤ : TauCeti.LinearCode (ZMod 2) s).toAffineSubspace :=
    (Nat.card_congr (LinearEquiv.ofInjective φ hφ_inj).toEquiv.symm).trans
      (Nat.card_congr (Submodule.topEquiv (R := ZMod 2) (M := s → ZMod 2)).toEquiv.symm)
  have hwd_le : (w +ᵥ (U : Set (ι → ZMod 2))).weightDistribution i ≤
      (s.domRestrict w +ᵥ
        ((⊤ : TauCeti.LinearCode (ZMod 2) s) : Set (s → ZMod 2))).weightDistribution (i - c) := by
    rw [Set.weightDistribution_def, Set.weightDistribution_def]
    refine Nat.card_le_card_of_injective (fun z ↦ ⟨s.domRestrict z.1, ?_⟩) (fun z₁ z₂ h ↦ ?_)
    · rcases z.2.1 with ⟨_, ⟨y, rfl⟩, hyz⟩
      change w + φ y = z.1 at hyz
      refine ⟨⟨y, trivial, by ext ⟨k, hk⟩; simp [← hyz, Set.domRestrict, φ, hk]⟩, ?_⟩
      have hsplit := TauCeti.hammingNorm_eq_domRestrict_add_domRestrict_compl s (w + φ y)
      have hcompl : sᶜ.domRestrict (w + φ y) = sᶜ.domRestrict w := by
        ext ⟨k, hk⟩; have hnk : k ∉ s := hk; simp [Set.domRestrict, φ, hnk]
      rw [hcompl, hyz, z.2.2] at hsplit
      change hammingNorm (s.domRestrict z.1) = i - c; omega
    · rcases z₁.2.1 with ⟨_, ⟨y₁, rfl⟩, hy₁⟩
      rcases z₂.2.1 with ⟨_, ⟨y₂, rfl⟩, hy₂⟩
      change w + φ y₁ = z₁.1 at hy₁; change w + φ y₂ = z₂.1 at hy₂
      apply Subtype.ext; ext k
      by_cases hk : k ∈ s
      · simpa [Set.domRestrict] using congrFun (congrArg Subtype.val h) ⟨k, hk⟩
      · simp [← hy₁, ← hy₂, φ, hk]
  have hwd_real : (((w +ᵥ (U.toAffineSubspace : Set (ι → ZMod 2))).weightDistribution i : ℝ)) ≤
      ((s.domRestrict w +ᵥ ((⊤ : TauCeti.LinearCode (ZMod 2) s).toAffineSubspace :
        Set (s → ZMod 2))).weightDistribution (i - c) : ℝ) := by
    rw [Submodule.coe_toAffineSubspace, Submodule.coe_toAffineSubspace]
    exact_mod_cast hwd_le
  rw [hcardU]
  exact (div_le_div_of_nonneg_right hwd_real (Nat.cast_nonneg _)).trans
    (div_le_uniformSpectrumRatio (⊤ : TauCeti.LinearCode (ZMod 2) s).toAffineSubspace
      (i - c) (s.domRestrict w))

/-- If the count $|\mathcal{A}_1(V_n)|$ of weight-$1$ codewords tends to infinity, then the
sequence of binary linear codes $V_n$ has a uniform weight spectrum. -/
theorem hasUniformWeightSpectrum_of_tendsto_weightDistribution_one
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {V : ∀ n, TauCeti.LinearCode (ZMod 2) (ι n)}
    (h1 : Tendsto (fun n ↦ (V n : Set (ι n → ZMod 2)).weightDistribution 1) atTop atTop) :
    HasUniformWeightSpectrum (fun n ↦ (V n).toAffineSubspace) := by
  choose U hUV hU_bound using fun n ↦ exists_subcode_uniformSpectrumRatio_le_of_weightOne (V n)
  apply hasUniformWeightSpectrum_of_le (F := fun _ ↦ ZMod 2) hUV
  refine ⟨fun n ↦ nonempty_toAffineSubspace (U n), ?_⟩
  have hcast : Tendsto
      (fun n ↦ (((V n : Set (ι n → ZMod 2)).weightDistribution 1 : ℝ) + 1)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp h1).atTop_add tendsto_const_nhds
  have hlim : Tendsto
      (fun n ↦ 1 / Real.sqrt (((V n : Set (ι n → ZMod 2)).weightDistribution 1 : ℝ) + 1))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hcast)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ uniformSpectrumRatio_nonneg _) hU_bound

end FullSpaceAndWeightOne

/-! ### Sharpness Codes $M_{n,i}$ and Half-Rate Counterexample $C_{2m}$ -/

section SharpnessAndCounterexample

/-- Basepoint shift $(0, \mathbf{1}, 0)$ for the extremal constant-weight affine code
$M_{2m+i, i}$. -/
@[expose] def extremalShift (m i : ℕ) : (Fin m ⊕ Fin m ⊕ Fin i) → ZMod 2 :=
  Sum.elim 0 (Sum.elim (fun _ ↦ 1) 0)

/-- Direction submodule $\{(x, x, 0) : x \in \mathbb{F}_2^m\}$ of $M_{2m+i, i}$. -/
@[expose] def extremalDirection (m i : ℕ) :
    TauCeti.LinearCode (ZMod 2) (Fin m ⊕ Fin m ⊕ Fin i) :=
  LinearMap.range
    ({ toFun := fun x : Fin m → ZMod 2 ↦ Sum.elim x (Sum.elim x 0)
       map_add' := fun x y ↦ by ext (_ | _ | _) <;> simp
       map_smul' := fun c x ↦ by ext (_ | _ | _) <;> simp } :
      (Fin m → ZMod 2) →ₗ[ZMod 2] ((Fin m ⊕ Fin m ⊕ Fin i) → ZMod 2))

/-- Extremal binary constant-weight affine code
$M_{2m+i, i} = \{(x, x + \mathbf{1}, 0) : x \in \mathbb{F}_2^m\}$ in
`(Fin m ⊕ Fin m ⊕ Fin i) → ZMod 2`. -/
@[expose] def extremalAffineCode (m i : ℕ) :
    AffineSubspace (ZMod 2) ((Fin m ⊕ Fin m ⊕ Fin i) → ZMod 2) :=
  AffineSubspace.mk' (extremalShift m i) (extremalDirection m i)

/-- Definitional unfolding of `extremalAffineCode`. -/
theorem extremalAffineCode_def (m i : ℕ) :
    extremalAffineCode m i = AffineSubspace.mk' (extremalShift m i) (extremalDirection m i) :=
  rfl

/-- Explicit parameterization of codewords in `extremalAffineCode m i`. -/
@[simp]
theorem mem_extremalAffineCode {m i : ℕ} {y : (Fin m ⊕ Fin m ⊕ Fin i) → ZMod 2} :
    y ∈ extremalAffineCode m i ↔
      ∃ x : Fin m → ZMod 2, y = Sum.elim x (Sum.elim (x + fun _ ↦ 1) 0) := by
  rw [extremalAffineCode_def, AffineSubspace.mem_mk', vsub_eq_sub, extremalDirection,
    LinearMap.mem_range]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rw [eq_add_of_sub_eq hx.symm, extremalShift]; ext (_ | _ | _) <;> simp
  · rintro ⟨x, rfl⟩
    refine ⟨x, ?_⟩; ext (_ | _ | _) <;> simp [extremalShift]

/-- Exact cardinality $|M_{2m+i, i}| = 2^m$. -/
theorem natCard_extremalAffineCode (m i : ℕ) :
    Nat.card (extremalAffineCode m i) = 2 ^ m := by
  have hequiv : (Fin m → ZMod 2) ≃ extremalAffineCode m i :=
    Equiv.ofBijective
      (fun x ↦ ⟨Sum.elim x (Sum.elim (x + fun _ ↦ 1) 0), mem_extremalAffineCode.mpr ⟨x, rfl⟩⟩)
      ⟨fun x₁ x₂ h ↦ funext fun j ↦ congrFun (congrArg Subtype.val h) (.inl j),
       fun y ↦ by obtain ⟨x, hx⟩ := mem_extremalAffineCode.mp y.2; exact ⟨x, Subtype.ext hx.symm⟩⟩
  rw [← Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]

private lemma hammingNorm_add_ones_zmod_two {m : ℕ} (x : Fin m → ZMod 2) :
    hammingNorm x + hammingNorm (x + fun _ : Fin m ↦ (1 : ZMod 2)) = m := by
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun j ↦ x j ≠ 0)
  have hcompl : (Finset.univ.filter fun j : Fin m ↦
      (x + fun _ : Fin m ↦ (1 : ZMod 2)) j ≠ 0) =
      Finset.univ.filter (fun j : Fin m ↦ ¬ x j ≠ 0) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
      zmod_two_add_one_ne_zero_iff]
  rw [hammingNorm, hammingNorm, hcompl]; simpa using hpart

/-- Every codeword of $M_{2m+i, i}$ has exact Hamming weight $m$. -/
theorem mem_extremalAffineCode_hammingNorm {m i : ℕ} {y : (Fin m ⊕ Fin m ⊕ Fin i) → ZMod 2}
    (hy : y ∈ extremalAffineCode m i) :
    hammingNorm y = m := by
  obtain ⟨x, rfl⟩ := mem_extremalAffineCode.mp hy
  simp [TauCeti.hammingNorm_sumElim, hammingNorm_add_ones_zmod_two]

/-- Half-rate binary linear code $C_{2m} = \mathrm{span}(M_{2m, 0})$ in
`(Fin m ⊕ Fin m) → ZMod 2` providing a counterexample to uniform weight spectrum under
$|\mathcal{A}_2(C_{2m})| \to \infty$. -/
@[expose] def halfDimCounterexampleCode (m : ℕ) :
    TauCeti.LinearCode (ZMod 2) (Fin m ⊕ Fin m) :=
  Submodule.span (ZMod 2)
    {y : (Fin m ⊕ Fin m) → ZMod 2 | ∃ x : Fin m → ZMod 2, y = Sum.elim x (x + fun _ ↦ 1)}

/-- Definitional unfolding of `halfDimCounterexampleCode`. -/
theorem halfDimCounterexampleCode_def (m : ℕ) :
    halfDimCounterexampleCode m =
      Submodule.span (ZMod 2)
        {y : (Fin m ⊕ Fin m) → ZMod 2 | ∃ x : Fin m → ZMod 2, y = Sum.elim x (x + fun _ ↦ 1)} :=
  rfl

/-- Explicit decomposition $C_{2m} = \{(x, x) : x \in \mathbb{F}_2^m\} \cup
\{(x, x + \mathbf{1}) : x \in \mathbb{F}_2^m\}$. -/
@[simp]
theorem mem_halfDimCounterexampleCode {m : ℕ} {y : (Fin m ⊕ Fin m) → ZMod 2} :
    y ∈ halfDimCounterexampleCode m ↔
      (∃ x : Fin m → ZMod 2, y = Sum.elim x x) ∨
        (∃ x : Fin m → ZMod 2, y = Sum.elim x (x + fun _ ↦ 1)) := by
  let W : TauCeti.LinearCode (ZMod 2) (Fin m ⊕ Fin m) :=
    { carrier := {z | (∃ x, z = Sum.elim x x) ∨ (∃ x, z = Sum.elim x (x + fun _ ↦ 1))}
      zero_mem' := Or.inl ⟨0, by ext (_ | _) <;> simp⟩
      add_mem' := by
        rintro a b (⟨x₁, rfl⟩ | ⟨x₁, rfl⟩) (⟨x₂, rfl⟩ | ⟨x₂, rfl⟩)
        · exact Or.inl ⟨x₁ + x₂, by ext (_ | _) <;> simp⟩
        · exact Or.inr ⟨x₁ + x₂, by ext (_ | _) <;> simp [add_assoc]⟩
        · exact Or.inr ⟨x₁ + x₂, by
            ext (_ | j); · simp
            simp only [Pi.add_apply, Sum.elim_inr]; ring⟩
        · exact Or.inl ⟨x₁ + x₂, by
            ext (_ | j); · simp
            simp only [Pi.add_apply, Sum.elim_inr]
            calc (x₁ j + 1) + (x₂ j + 1) = x₁ j + x₂ j + (1 + 1) := by ring
              _ = x₁ j + x₂ j := by rw [one_add_one_zmod_two, add_zero]⟩
      smul_mem' := fun c z hz ↦ by
        rcases zmod_two_eq_zero_or_one c with rfl | rfl
        · rw [zero_smul]; exact Or.inl ⟨0, by ext (_ | _) <;> simp⟩
        · rwa [one_smul] }
  have hle : halfDimCounterexampleCode m = W := by
    apply le_antisymm (Submodule.span_le.mpr fun _ hz ↦ Or.inr hz)
    rintro z (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · have h1 : Sum.elim x (x + fun _ ↦ 1) ∈ halfDimCounterexampleCode m :=
        Submodule.subset_span ⟨x, rfl⟩
      have h2 : Sum.elim (0 : Fin m → ZMod 2) ((0 : Fin m → ZMod 2) + fun _ ↦ 1) ∈
          halfDimCounterexampleCode m := Submodule.subset_span ⟨0, rfl⟩
      have hsum : Sum.elim x (x + fun _ ↦ 1) +
          Sum.elim (0 : Fin m → ZMod 2) ((0 : Fin m → ZMod 2) + fun _ ↦ 1) = Sum.elim x x := by
        ext (_ | j); · simp
        simp only [Pi.add_apply, zero_add, Sum.elim_inr]
        rw [add_assoc, one_add_one_zmod_two, add_zero]
      exact hsum ▸ (halfDimCounterexampleCode m).add_mem h1 h2
    · exact Submodule.subset_span ⟨x, rfl⟩
  exact SetLike.ext_iff.mp hle y

private noncomputable def halfDimCounterexampleEquiv {m : ℕ} (hm : 1 ≤ m) :
    ((Fin m → ZMod 2) ⊕ (Fin m → ZMod 2)) ≃ halfDimCounterexampleCode m :=
  let i₀ : Fin m := ⟨0, hm⟩
  Equiv.ofBijective
    (fun s ↦ match s with
      | .inl x => ⟨Sum.elim x x, mem_halfDimCounterexampleCode.mpr (Or.inl ⟨x, rfl⟩)⟩
      | .inr x => ⟨Sum.elim x (x + fun _ ↦ 1),
          mem_halfDimCounterexampleCode.mpr (Or.inr ⟨x, rfl⟩)⟩)
    ⟨fun s₁ s₂ h ↦ by
      rcases s₁ with x₁ | x₁ <;> rcases s₂ with x₂ | x₂
      · exact congrArg Sum.inl (funext fun j ↦ congrFun (congrArg Subtype.val h) (.inl j))
      · have hl := congrFun (congrArg Subtype.val h) (.inl i₀)
        have hr := congrFun (congrArg Subtype.val h) (.inr i₀)
        simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply] at hl hr
        exact False.elim (zmod_two_add_one_ne_self (x₂ i₀) (hl.symm.trans hr))
      · have hl := congrFun (congrArg Subtype.val h) (.inl i₀)
        have hr := congrFun (congrArg Subtype.val h) (.inr i₀)
        simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply] at hl hr
        exact False.elim (zmod_two_add_one_ne_self (x₁ i₀) (hl.trans hr.symm))
      · exact congrArg Sum.inr (funext fun j ↦ congrFun (congrArg Subtype.val h) (.inl j)),
     fun y ↦ by
      rcases mem_halfDimCounterexampleCode.mp y.2 with ⟨x, hx⟩ | ⟨x, hx⟩
      · exact ⟨.inl x, Subtype.ext hx.symm⟩
      · exact ⟨.inr x, Subtype.ext hx.symm⟩⟩

private lemma natCard_halfDimCounterexampleCode {m : ℕ} (hm : 1 ≤ m) :
    Nat.card (halfDimCounterexampleCode m) = 2 ^ (m + 1) := by
  rw [← Nat.card_congr (halfDimCounterexampleEquiv hm), Nat.card_eq_fintype_card,
    Fintype.card_sum, Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_succ, mul_two]

private lemma weightDistribution_halfDimCounterexampleCode_eq {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (halfDimCounterexampleCode m : Set ((Fin m ⊕ Fin m) → ZMod 2)).weightDistribution k =
      (if Even k then m.choose (k / 2) else 0) + (if k = m then 2 ^ m else 0) := by
  rw [Set.weightDistribution_def]
  let e := halfDimCounterexampleEquiv hm
  have hw_inl : ∀ x : Fin m → ZMod 2, hammingNorm (e (.inl x)).1 = 2 * hammingNorm x := fun x ↦ by
    change hammingNorm (Sum.elim x x) = 2 * hammingNorm x
    rw [TauCeti.hammingNorm_sumElim, two_mul]
  have hw_inr : ∀ x : Fin m → ZMod 2, hammingNorm (e (.inr x)).1 = m := fun x ↦ by
    change hammingNorm (Sum.elim x (x + fun _ ↦ 1)) = m
    rw [TauCeti.hammingNorm_sumElim, hammingNorm_add_ones_zmod_two]
  have hcard : Nat.card {y : (Fin m ⊕ Fin m) → ZMod 2 //
      y ∈ (halfDimCounterexampleCode m : Set _) ∧ hammingNorm y = k} =
      Nat.card {x : Fin m → ZMod 2 // 2 * hammingNorm x = k} +
        Nat.card {x : Fin m → ZMod 2 // m = k} := by
    let e₁ : {y : (Fin m ⊕ Fin m) → ZMod 2 //
        y ∈ (halfDimCounterexampleCode m : Set _) ∧ hammingNorm y = k} ≃
        {s : (Fin m → ZMod 2) ⊕ (Fin m → ZMod 2) // hammingNorm (e s).1 = k} :=
      { toFun := fun y ↦ ⟨e.symm ⟨y.1, y.2.1⟩, by simp [y.2.2]⟩
        invFun := fun s ↦ ⟨(e s.1).1, (e s.1).2, s.2⟩
        left_inv := fun _ ↦ Subtype.ext (by simp)
        right_inv := fun s ↦ Subtype.ext (e.symm_apply_apply s.1) }
    let e₂ : {s : (Fin m → ZMod 2) ⊕ (Fin m → ZMod 2) // hammingNorm (e s).1 = k} ≃
        {x : Fin m → ZMod 2 // 2 * hammingNorm x = k} ⊕ {x : Fin m → ZMod 2 // m = k} :=
      { toFun := fun ⟨s, hs⟩ ↦ match s with
          | .inl x => .inl ⟨x, (hw_inl x).symm.trans hs⟩
          | .inr x => .inr ⟨x, (hw_inr x).symm.trans hs⟩
        invFun := fun t ↦ match t with
          | .inl ⟨x, hx⟩ => ⟨.inl x, (hw_inl x).trans hx⟩
          | .inr ⟨x, hx⟩ => ⟨.inr x, (hw_inr x).trans hx⟩
        left_inv := fun ⟨s, _⟩ ↦ by cases s <;> rfl
        right_inv := fun t ↦ by rcases t with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }
    rw [Nat.card_congr (e₁.trans e₂), Nat.card_sum]
  rw [hcard]; congr 1
  · split_ifs with hk
    · rcases hk with ⟨r, rfl⟩
      rw [show (r + r) / 2 = r by omega, Nat.card_congr
        { toFun := fun x : {x : Fin m → ZMod 2 // 2 * hammingNorm x = r + r} ↦
            (⟨x.1, (TauCeti.mem_weightShell (Fin m) (ZMod 2)).mpr (by have := x.2; omega)⟩ :
              TauCeti.weightShell (Fin m) (ZMod 2) r)
          invFun := fun x ↦
            ⟨x.1, by have := (TauCeti.mem_weightShell (Fin m) (ZMod 2)).mp x.2; omega⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl },
        Nat.card_eq_finsetCard, TauCeti.card_weightShell, ZMod.card, Fintype.card_fin]
      simp
    · have _ : IsEmpty {x : Fin m → ZMod 2 // 2 * hammingNorm x = k} :=
        ⟨fun x ↦ hk ⟨hammingNorm x.1, by have := x.2; omega⟩⟩
      exact Nat.card_of_isEmpty
  · split_ifs with hkm
    · subst k
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ : Fin m → ZMod 2 ↦ rfl),
        Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    · have _ : IsEmpty {x : Fin m → ZMod 2 // m = k} := ⟨fun x ↦ hkm x.2.symm⟩
      exact Nat.card_of_isEmpty

/-- For $m \ge 1$, $\dim_{\mathbb{F}_2} C_{2m} = m + 1$. -/
theorem finrank_halfDimCounterexampleCode {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank (ZMod 2) (halfDimCounterexampleCode m) = m + 1 := by
  have h1 := natCard_halfDimCounterexampleCode hm
  have h2 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := halfDimCounterexampleCode m)
  rw [Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card, h1] at h2
  exact Nat.pow_right_injective (le_refl 2) h2.symm

/-- For odd $m$, $|\mathcal{A}_m(C_{2m})| = 2^m$. -/
theorem weightDistribution_middle_halfDimCounterexampleCode_of_odd {m : ℕ} (hm : Odd m) :
    (halfDimCounterexampleCode m : Set ((Fin m ⊕ Fin m) → ZMod 2)).weightDistribution m =
      2 ^ m := by
  have hm1 : 1 ≤ m := by rcases hm with ⟨k, rfl⟩; omega
  rw [weightDistribution_halfDimCounterexampleCode_eq hm1 m]; simp [Nat.not_even_iff_odd.mpr hm]

/-- For even $m \ge 1$, $|\mathcal{A}_m(C_{2m})| = 2^m + \binom{m}{m / 2}$. -/
theorem weightDistribution_middle_halfDimCounterexampleCode_of_even {m : ℕ} (hm : Even m)
    (hm1 : 1 ≤ m) :
    (halfDimCounterexampleCode m : Set ((Fin m ⊕ Fin m) → ZMod 2)).weightDistribution m =
      2 ^ m + m.choose (m / 2) := by
  rw [weightDistribution_halfDimCounterexampleCode_eq hm1 m]; simp [hm, add_comm]

/-- Middle-weight lower bound $|\mathcal{A}_m(C_{2m})| \ge 2^m$. -/
theorem weightDistribution_middle_halfDimCounterexampleCode (m : ℕ) :
    2 ^ m ≤
      (halfDimCounterexampleCode m : Set ((Fin m ⊕ Fin m) → ZMod 2)).weightDistribution m := by
  rw [Set.weightDistribution_def, show 2 ^ m = Nat.card (Fin m → ZMod 2) by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]]
  refine Nat.card_le_card_of_injective
    (fun x : Fin m → ZMod 2 ↦ ⟨Sum.elim x (x + fun _ ↦ 1),
      mem_halfDimCounterexampleCode.mpr (Or.inr ⟨x, rfl⟩),
      by simp [TauCeti.hammingNorm_sumElim, hammingNorm_add_ones_zmod_two]⟩)
    (fun x₁ x₂ h ↦ funext fun j ↦ congrFun (congrArg Subtype.val h) (.inl j))

/-- The sequence $C_{2m}$ does not have a uniform weight spectrum ($\alpha(C_{2m}) \ge 1/2$). -/
theorem not_hasUniformWeightSpectrum_halfDimCounterexampleCode :
    ¬ HasUniformWeightSpectrum (fun m ↦ (halfDimCounterexampleCode m).toAffineSubspace) := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (h.2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let m := max N 1
  have hlt : uniformSpectrumRatio (halfDimCounterexampleCode m).toAffineSubspace < 1 / 2 :=
    hN m (le_max_left N 1)
  have hub := weightDistribution_vadd_le_uniformSpectrumRatio_mul
    (halfDimCounterexampleCode m).toAffineSubspace m 0
  have hvadd : (0 : (Fin m ⊕ Fin m) → ZMod 2) +ᵥ
      ((halfDimCounterexampleCode m).toAffineSubspace : Set ((Fin m ⊕ Fin m) → ZMod 2)) =
      (halfDimCounterexampleCode m : Set ((Fin m ⊕ Fin m) → ZMod 2)) := zero_vadd _ _
  have hcard : Nat.card (halfDimCounterexampleCode m).toAffineSubspace = 2 ^ (m + 1) :=
    natCard_halfDimCounterexampleCode (le_max_right N 1)
  have hmid : (2 : ℝ) ^ m ≤
      ((halfDimCounterexampleCode m :
        Set ((Fin m ⊕ Fin m) → ZMod 2)).weightDistribution m : ℝ) := by
    exact_mod_cast weightDistribution_middle_halfDimCounterexampleCode m
  rw [hvadd, hcard, Nat.cast_pow, Nat.cast_ofNat, pow_succ] at hub
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  nlinarith

/-- For every $m \ne 2$, $|\mathcal{A}_2(C_{2m})| = m$. -/
theorem weightDistribution_two_halfDimCounterexampleCode_of_ne_two {m : ℕ} (hm : m ≠ 2) :
    (halfDimCounterexampleCode m : Set ((Fin m ⊕ Fin m) → ZMod 2)).weightDistribution 2 = m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · exact Set.weightDistribution_eq_zero_of_card_lt (by simp)
  · rw [weightDistribution_halfDimCounterexampleCode_eq hm1 2]
    simp [show Even 2 from ⟨1, rfl⟩, hm.symm]

/-- At $m = 2$ ($n = 4$), $|\mathcal{A}_2(C_4)| = 6$. -/
theorem weightDistribution_two_halfDimCounterexampleCode_two :
    (halfDimCounterexampleCode 2 : Set ((Fin 2 ⊕ Fin 2) → ZMod 2)).weightDistribution 2 = 6 := by
  rw [weightDistribution_halfDimCounterexampleCode_eq (by omega) 2]; decide

/-- Lower bound $|\mathcal{A}_2(C_{2m})| \ge m$ for all $m$. -/
theorem weightDistribution_two_halfDimCounterexampleCode (m : ℕ) :
    m ≤ (halfDimCounterexampleCode m : Set ((Fin m ⊕ Fin m) → ZMod 2)).weightDistribution 2 := by
  by_cases hm : m = 2
  · subst hm; rw [weightDistribution_two_halfDimCounterexampleCode_two]; omega
  · rw [weightDistribution_two_halfDimCounterexampleCode_of_ne_two hm]

/-- $|\mathcal{A}_2(C_{2m})| \to \infty$ as $m \to \infty$, showing that divergence of the
weight-$2$ count does not imply a uniform weight spectrum. -/
theorem tendsto_weightDistribution_two_halfDimCounterexampleCode :
    Tendsto (fun m ↦ (halfDimCounterexampleCode m :
      Set ((Fin m ⊕ Fin m) → ZMod 2)).weightDistribution 2) atTop atTop :=
  tendsto_atTop_mono weightDistribution_two_halfDimCounterexampleCode tendsto_id

end SharpnessAndCounterexample

end Papers.arxiv_2107_14576

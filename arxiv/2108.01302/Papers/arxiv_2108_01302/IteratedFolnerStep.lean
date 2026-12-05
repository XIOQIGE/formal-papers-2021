module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, "Bohr Neighborhoods in
   Generalized Difference Sets", arXiv:2108.01302, https://arxiv.org/abs/2108.01302, DOI:
   https://doi.org/10.37236/10622. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01302.Correspondence
public import Papers.arxiv_2108_01302.HaarConvolution
public import Papers.arxiv_2108_01302.KroneckerFactor
public import Papers.arxiv_2108_01302.WeakMixing

import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2108_01302.GroupRotation
import Papers.arxiv_2108_01302.GroupRotationAvg

/-!
# Dynamical Correlations, Iterated Følner Limits, and Single-Step Kronecker Replacement

Formalization of the dynamical correlation functional `dynamicalCorr`, iterated Følner limits
`IteratedFolnerLimit`, and the single-step Kronecker-projection replacement and group-rotation
evaluation lemma (`tendsto_folnerAverage_ap_factor_mul_real`) from Sections 2 and 3.6 of
John T. Griesmer, *Bohr neighborhoods in generalized difference sets*
(`BohrNhoodsGeneralDiffs.tex`, lines 211–220 and 506–546).

## Main declarations

* **Dynamical correlations and iterated Følner limits**:
  `dynamicalCorr`, `dynamicalCorr_def`, `dynamicalCorr_nonneg`, `dynamicalCorr_le_one`,
  `dynamicalCorr_mem_Icc`, `IteratedFolnerLimit`, `iteratedFolnerLimit_zero_iff`,
  `iteratedFolnerLimit_succ_iff`, `IteratedFolnerLimit.unique`,
  `IteratedFolnerLimit.of_tendsto_snoc`.
* **Kronecker single-step replacement machinery**:
  `finiteIndex_zsmul_neg`, `memLp_top_ofReal_of_Icc`, `integrable_of_abs_le`,
  `abs_mul_Icc_sub_Icc_le`, `abs_mul_Icc_Icc_le`,
  `sub_comp_factor_mem_weakMixingSubspace`, `comp_factor_mem_almostPeriodicSubspace`,
  `tendsto_folnerAverage_inner_re_zero`, `tendsto_folnerAverage_ap_factor_mul_real`.

## Source correspondence

In `BohrNhoodsGeneralDiffs.tex`:

* `\label{eqn:Ldef}` and `\label{eqn:defIg}` (lines 214–219):
  `dynamicalCorr`, `IteratedFolnerLimit`.
* `\label{sec:ProofOfErgodicVersion}` (lines 534–546):
  `sub_comp_factor_mem_weakMixingSubspace`, `comp_factor_mem_almostPeriodicSubspace`,
  `tendsto_folnerAverage_inner_re_zero`, `tendsto_folnerAverage_ap_factor_mul_real`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Pointwise symmDiff

namespace Papers.arxiv_2108_01302

/-! ### 1. Dynamical Correlations and Iterated Følner Limits -/

section Definitions

/-- The dynamical correlation functional
`L(g₁, ..., g_m; t) = ∫ f_{m+1}((t - ∑ j, c_j • g_j) +ᵥ x) * ∏ j, f_j((c_{m+1} • g_j) +ᵥ x) dμ`
from Equation `\label{eqn:Ldef}` (`BohrNhoodsGeneralDiffs.tex`, line 214). -/
def dynamicalCorr {G X : Type*} [AddCommGroup G] [MeasurableSpace X] (μ : Measure X)
    [AddAction G X] {m : ℕ} (c : Fin (m + 1) → ℤ) (f : Fin (m + 1) → X → ℝ)
    (g : Fin m → G) (t : G) : ℝ :=
  ∫ x, f (Fin.last m) ((t - ∑ j : Fin m, c j.castSucc • g j) +ᵥ x) *
    ∏ j : Fin m, f j.castSucc ((c (Fin.last m) • g j) +ᵥ x) ∂μ

/-- Definitional unfolding of `dynamicalCorr`. -/
theorem dynamicalCorr_def {G X : Type*} [AddCommGroup G] [MeasurableSpace X] (μ : Measure X)
    [AddAction G X] {m : ℕ} (c : Fin (m + 1) → ℤ) (f : Fin (m + 1) → X → ℝ)
    (g : Fin m → G) (t : G) :
    dynamicalCorr μ c f g t =
      ∫ x, f (Fin.last m) ((t - ∑ j : Fin m, c j.castSucc • g j) +ᵥ x) *
        ∏ j : Fin m, f j.castSucc ((c (Fin.last m) • g j) +ᵥ x) ∂μ := by rfl

/-- When each `f i` is nonnegative, `dynamicalCorr μ c f g t` is nonnegative. -/
theorem dynamicalCorr_nonneg {G X : Type*} [AddCommGroup G] [MeasurableSpace X] (μ : Measure X)
    [AddAction G X] {m : ℕ} (c : Fin (m + 1) → ℤ) {f : Fin (m + 1) → X → ℝ}
    (hf : ∀ i x, 0 ≤ f i x) (g : Fin m → G) (t : G) :
    0 ≤ dynamicalCorr μ c f g t := by
  rw [dynamicalCorr_def]
  exact integral_nonneg fun _ ↦ mul_nonneg (hf _ _) (Finset.prod_nonneg fun _ _ ↦ hf _ _)

/-- On a probability space, if each `f i` takes values in `[0, 1]`, then
`dynamicalCorr μ c f g t ≤ 1`. -/
theorem dynamicalCorr_le_one {G X : Type*} [AddCommGroup G] [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] [AddAction G X] {m : ℕ} (c : Fin (m + 1) → ℤ)
    {f : Fin (m + 1) → X → ℝ} (hIcc : ∀ i x, f i x ∈ Set.Icc (0 : ℝ) 1)
    (g : Fin m → G) (t : G) :
    dynamicalCorr μ c f g t ≤ 1 := by
  rw [dynamicalCorr_def]
  calc ∫ x, f (Fin.last m) ((t - ∑ j : Fin m, c j.castSucc • g j) +ᵥ x) *
          ∏ j : Fin m, f j.castSucc ((c (Fin.last m) • g j) +ᵥ x) ∂μ
      ≤ ∫ _x : X, (1 : ℝ) ∂μ := by
        refine integral_mono_of_nonneg
          (Eventually.of_forall fun _ ↦
            mul_nonneg (hIcc _ _).1 (Finset.prod_nonneg fun _ _ ↦ (hIcc _ _).1))
          (integrable_const _) (Eventually.of_forall fun x ↦ ?_)
        exact (mul_le_mul (hIcc _ _).2
          (Finset.prod_le_one₀ (fun _ _ ↦ (hIcc _ _).1) (fun _ _ ↦ (hIcc _ _).2))
          (Finset.prod_nonneg fun _ _ ↦ (hIcc _ _).1) zero_le_one).trans_eq (mul_one 1)
    _ = 1 := by simp

/-- On a probability space, if each `f i` takes values in `[0, 1]`, then
`dynamicalCorr μ c f g t ∈ [0, 1]`. -/
theorem dynamicalCorr_mem_Icc {G X : Type*} [AddCommGroup G] [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] [AddAction G X] {m : ℕ} (c : Fin (m + 1) → ℤ)
    {f : Fin (m + 1) → X → ℝ} (hIcc : ∀ i x, f i x ∈ Set.Icc (0 : ℝ) 1)
    (g : Fin m → G) (t : G) :
    dynamicalCorr μ c f g t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨dynamicalCorr_nonneg μ c (fun i x ↦ (hIcc i x).1) g t,
    dynamicalCorr_le_one μ c hIcc g t⟩

/-- Iterated Følner limit predicate matching Equation `\label{eqn:defIg}`
(`BohrNhoodsGeneralDiffs.tex`, line 218), with `g 0` averaged outermost and
`g (Fin.last (m - 1))` averaged innermost. -/
def IteratedFolnerLimit {G : Type*} [AddCommGroup G] (F : ℕ → Finset G) :
    {m : ℕ} → ((Fin m → G) → ℝ) → ℝ → Prop
  | 0, L, val => L Fin.elim0 = val
  | _ + 1, L, val =>
    ∃ L_tail : G → ℝ,
      (∀ g₀ : G, IteratedFolnerLimit F (fun g' ↦ L (Fin.cons g₀ g')) (L_tail g₀)) ∧
      Tendsto (fun n ↦ (((F n).card : ℝ)⁻¹) * ∑ g₀ ∈ F n, L_tail g₀) atTop (𝓝 val)

/-- Definitional unfolding of `IteratedFolnerLimit` in arity `0`. -/
@[simp, grind =]
theorem iteratedFolnerLimit_zero_iff {G : Type*} [AddCommGroup G] {F : ℕ → Finset G}
    {L : (Fin 0 → G) → ℝ} {val : ℝ} :
    IteratedFolnerLimit F L val ↔ L Fin.elim0 = val := by rfl

/-- Definitional unfolding of `IteratedFolnerLimit` in successor arity `m + 1`. -/
@[simp, grind =]
theorem iteratedFolnerLimit_succ_iff {G : Type*} [AddCommGroup G] {F : ℕ → Finset G} {m : ℕ}
    {L : (Fin (m + 1) → G) → ℝ} {val : ℝ} :
    IteratedFolnerLimit F L val ↔
      ∃ L_tail : G → ℝ,
        (∀ g₀ : G, IteratedFolnerLimit F (fun g' ↦ L (Fin.cons g₀ g')) (L_tail g₀)) ∧
        Tendsto (fun n ↦ (((F n).card : ℝ)⁻¹) * ∑ g₀ ∈ F n, L_tail g₀) atTop (𝓝 val) := by rfl

/-- Iterated Følner limits are unique. -/
theorem IteratedFolnerLimit.unique {G : Type*} [AddCommGroup G] {F : ℕ → Finset G} {m : ℕ}
    {L : (Fin m → G) → ℝ} {v₁ v₂ : ℝ}
    (h₁ : IteratedFolnerLimit F L v₁) (h₂ : IteratedFolnerLimit F L v₂) :
    v₁ = v₂ := by
  induction m generalizing v₁ v₂ with
  | zero => rw [iteratedFolnerLimit_zero_iff] at h₁ h₂; exact h₁.symm.trans h₂
  | succ k ih =>
    rw [iteratedFolnerLimit_succ_iff] at h₁ h₂
    rcases h₁ with ⟨L₁, hL₁, ht₁⟩; rcases h₂ with ⟨L₂, hL₂, ht₂⟩
    have hEq : L₁ = L₂ := funext fun g₀ ↦ ih (hL₁ g₀) (hL₂ g₀)
    subst hEq; exact tendsto_nhds_unique ht₁ ht₂

/-- Peeling off the innermost (`Fin.snoc`) Følner average reduces an `(k + 1)`-fold iterated
Følner limit to a `k`-fold iterated Følner limit. -/
theorem IteratedFolnerLimit.of_tendsto_snoc {G : Type*} [AddCommGroup G] {F : ℕ → Finset G}
    {k : ℕ} {L : (Fin (k + 1) → G) → ℝ} {L' : (Fin k → G) → ℝ} {val : ℝ}
    (hstep : ∀ g : Fin k → G,
      Tendsto (fun n ↦ (((F n).card : ℝ)⁻¹) * ∑ g_last ∈ F n, L (Fin.snoc g g_last))
        atTop (𝓝 (L' g)))
    (hlim : IteratedFolnerLimit F L' val) :
    IteratedFolnerLimit F L val := by
  induction k generalizing val with
  | zero =>
    rw [iteratedFolnerLimit_zero_iff] at hlim
    rw [iteratedFolnerLimit_succ_iff]
    refine ⟨fun g₀ ↦ L (Fin.cons g₀ Fin.elim0), fun _ ↦ rfl, ?_⟩
    rw [← hlim]
    refine (hstep Fin.elim0).congr fun n ↦ congrArg _ (Finset.sum_congr rfl fun g₀ _ ↦
      congrArg L (funext fun i ↦ ?_))
    fin_cases i
    change Fin.snoc (α := fun _ ↦ G) Fin.elim0 g₀ (Fin.last 0) =
      Fin.cons (α := fun _ ↦ G) g₀ Fin.elim0 0
    rw [Fin.snoc_last, Fin.cons_zero]
  | succ k ih =>
    rw [iteratedFolnerLimit_succ_iff] at hlim ⊢
    rcases hlim with ⟨L'_tail, hL'_tail, hlim_outer⟩
    refine ⟨L'_tail, fun g₀ ↦ ?_, hlim_outer⟩
    refine ih (L := fun g' : Fin (k + 1) → G ↦ L (Fin.cons g₀ g'))
      (L' := fun g' : Fin k → G ↦ L' (Fin.cons g₀ g')) (fun g' ↦ ?_) (hL'_tail g₀)
    refine (hstep (Fin.cons g₀ g')).congr fun n ↦ congrArg _ (Finset.sum_congr rfl fun g_last _ ↦
      congrArg L (Fin.cons_snoc_eq_snoc_cons g₀ g' g_last).symm)

end Definitions

/-! ### 2. Kronecker Single-Step Replacement Machinery -/

section KroneckerReplacementStep

/-- Negating an integer multiplier preserves finite index of its range on an abelian group. -/
theorem finiteIndex_zsmul_neg {G : Type*} [AddCommGroup G] {k : ℤ}
    (hk : (zsmulAddGroupHom k : G →+ G).range.FiniteIndex) :
    (zsmulAddGroupHom (-k) : G →+ G).range.FiniteIndex := by
  have hEq : (zsmulAddGroupHom (-k) : G →+ G).range = (zsmulAddGroupHom k : G →+ G).range := by
    ext x; constructor <;> rintro ⟨g, rfl⟩
    · exact ⟨-g, by change k • (-g) = (-k) • g; rw [smul_neg, neg_smul]⟩
    · exact ⟨-g, by change (-k) • (-g) = k • g; rw [smul_neg, neg_smul, neg_neg]⟩
  rwa [hEq]

/-- Coercing a measurable `[0, 1]`-valued function to `ℂ` yields an `L^∞` function. -/
theorem memLp_top_ofReal_of_Icc {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : α → ℝ} (hf : Measurable f) (hIcc : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    MemLp (fun x ↦ (f x : ℂ)) ⊤ μ :=
  memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp hf).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hIcc x).1]; exact (hIcc x).2)

/-- A measurable real-valued function bounded in absolute value on a finite measure space is
integrable. -/
theorem integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {φ : α → ℝ} (hmeas : Measurable φ) {C : ℝ} (hbd : ∀ x, |φ x| ≤ C) :
    Integrable φ μ :=
  Integrable.of_bound hmeas.aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hbd x)

/-- Elementary `[0, 1]` bound `|a * (b * (c - d))| ≤ 1`. -/
theorem abs_mul_Icc_sub_Icc_le {a b c d : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hc : c ∈ Set.Icc 0 1) (hd : d ∈ Set.Icc 0 1) :
    |a * (b * (c - d))| ≤ 1 := by
  rw [abs_mul, abs_mul, abs_of_nonneg ha.1, abs_of_nonneg hb.1]
  have hcd : |c - d| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [hc.2, hd.1], by linarith [hc.1, hd.2]⟩
  exact (mul_le_mul ha.2 (mul_le_mul hb.2 hcd (abs_nonneg _) zero_le_one)
    (mul_nonneg hb.1 (abs_nonneg _)) zero_le_one).trans_eq (by ring)

/-- Elementary `[0, 1]` bound `|a * (b * c)| ≤ 1`. -/
theorem abs_mul_Icc_Icc_le {a b c : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hc : c ∈ Set.Icc 0 1) :
    |a * (b * c)| ≤ 1 := by
  rw [abs_of_nonneg (mul_nonneg ha.1 (mul_nonneg hb.1 hc.1))]
  exact (mul_le_mul ha.2 (mul_le_mul hb.2 hc.2 hc.1 zero_le_one)
    (mul_nonneg hb.1 hc.1) zero_le_one).trans_eq (by ring)

private lemma coeFn_finsetSum_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → Lp ℂ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℂ 2 μ) : α → ℂ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : α → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
    simpa only [Finset.sum_empty, Pi.zero_apply] using hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

/-- Subtracting a Kronecker factor representative `f' ∘ π` matching `almostPeriodicProjection`
produces an element of `weakMixingSubspace` in `L^∞ ∩ L²`. -/
theorem sub_comp_factor_mem_weakMixingSubspace {G X K : Type*}
    [AddCommGroup G] [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]
    [MeasurableSpace K] {π : X → K} (hπ : Measurable π)
    {f : X → ℝ} (hf : Measurable f) (hf_Icc : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    {f' : K → ℝ} (hf' : Measurable f') (hf'_Icc : ∀ z, f' z ∈ Set.Icc (0 : ℝ) 1)
    (hf'_ae : (fun x ↦ (f' (π x) : ℂ)) =ᵐ[μ]
      (almostPeriodicProjection G X μ (ofRealIccLp μ hf hf_Icc) : X → ℂ)) :
    ∃ hw : MemLp (fun x ↦ (f x : ℂ) - (f' (π x) : ℂ)) ⊤ μ,
      (hw.mono_exponent le_top).toLp (fun x ↦ (f x : ℂ) - (f' (π x) : ℂ)) ∈
        weakMixingSubspace G X μ := by
  have hw : MemLp (fun x ↦ (f x : ℂ) - (f' (π x) : ℂ)) ⊤ μ :=
    (memLp_top_ofReal_of_Icc μ hf hf_Icc).sub
      (memLp_top_ofReal_of_Icc μ (hf'.comp hπ) (fun x ↦ hf'_Icc (π x)))
  refine ⟨hw, ?_⟩
  have hEq : (hw.mono_exponent le_top).toLp (fun x ↦ (f x : ℂ) - (f' (π x) : ℂ)) =
      ofRealIccLp μ hf hf_Icc - almostPeriodicProjection G X μ (ofRealIccLp μ hf hf_Icc) :=
    Lp.ext <| by
      filter_upwards [(hw.mono_exponent le_top).coeFn_toLp,
        Lp.coeFn_sub (ofRealIccLp μ hf hf_Icc)
          (almostPeriodicProjection G X μ (ofRealIccLp μ hf hf_Icc)),
        ofRealIccLp_coeFn μ hf hf_Icc, hf'_ae] with x h1 h2 h3 h4
      rw [h1, h2, Pi.sub_apply, h3, ← h4]
  rw [hEq]; exact sub_almostPeriodicProjection_mem_weakMixingSubspace μ _

/-- Pullbacks `u ∘ π` of `L^∞(mK)` functions along a Kronecker factor map `π` lie in
`almostPeriodicSubspace G X μ`. -/
theorem comp_factor_mem_almostPeriodicSubspace {G X K : Type*}
    [AddCommGroup G] [MeasurableSpace X] (μ : Measure X)
    [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    (mK : Measure K) [mK.IsAddHaarMeasure] [IsProbabilityMeasure mK]
    {ρ : G →+ K} {π : X → K} (hmp : MeasurePreserving π μ mK)
    (hπ_equiv : ∀ g : G, (fun x ↦ π (g +ᵥ x)) =ᵐ[μ] fun x ↦ π x + ρ g)
    {u : K → ℂ} (hu : MemLp u ⊤ mK) :
    ((hu.mono_exponent le_top).comp_measurePreserving hmp).toLp (u ∘ π) ∈
      almostPeriodicSubspace G X μ := by
  let u_lp : Lp ℂ 2 μ := ((hu.mono_exponent le_top).comp_measurePreserving hmp).toLp (u ∘ π)
  have hchar_mem : ∀ (χ : Multiplicative K →ₜ* Circle)
      (hfχ : MemLp (fun x : X ↦ (χ (Multiplicative.ofAdd (π x)) : ℂ)) 2 μ),
      hfχ.toLp (fun x ↦ (χ (Multiplicative.ofAdd (π x)) : ℂ)) ∈ almostPeriodicSubspace G X μ := by
    intro χ hfχ
    let ψ : Multiplicative G →* Circle :=
      { toFun := fun a ↦ χ (Multiplicative.ofAdd (ρ (Multiplicative.toAdd a)))
        map_one' := by simp
        map_mul' := fun a b ↦ by
          change χ (Multiplicative.ofAdd (ρ (Multiplicative.toAdd a + Multiplicative.toAdd b))) = _
          rw [map_add, ofAdd_add, map_mul] }
    refine mem_almostPeriodicSubspace_of_isActionEigenfunction (χ := ψ)
      (isActionEigenfunction_iff.mpr fun g ↦ Lp.ext ?_)
    filter_upwards [koopmanUnitary_apply_coeFn μ g (hfχ.toLp _),
      (measurePreserving_vadd g μ).quasiMeasurePreserving.ae_eq_comp hfχ.coeFn_toLp,
      Lp.coeFn_smul (ψ (Multiplicative.ofAdd g) : ℂ) (hfχ.toLp _),
      hfχ.coeFn_toLp, hπ_equiv g] with x h1 h2 h3 h4 h5
    dsimp only [Function.comp_apply, ψ] at h2 h5 ⊢
    rw [h1, h2, h5, h3, Pi.smul_apply, smul_eq_mul, h4]
    change (χ (Multiplicative.ofAdd (π x + ρ g)) : ℂ) =
      (χ (Multiplicative.ofAdd (ρ g)) : ℂ) * (χ (Multiplicative.ofAdd (π x)) : ℂ)
    rw [ofAdd_add, map_mul, Circle.coe_mul, mul_comm]
  have hcl : u_lp ∈ closure (almostPeriodicSubspace G X μ : Set (Lp ℂ 2 μ)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let M₀ : ℝ := max 1 (eLpNorm u ⊤ mK).toReal
    have huM₀ : ∀ᵐ k ∂mK, ‖u k‖ ≤ M₀ := by
      filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := mK)] with k hk
      have hne : eLpNormEssSup u mK ≠ ⊤ := by
        rw [← eLpNorm_exponent_top hu.aestronglyMeasurable]; exact hu.eLpNorm_ne_top
      have h1 : ‖u k‖ ≤ (eLpNormEssSup u mK).toReal :=
        (ENNReal.ofReal_le_iff_le_toReal hne).mp (by rwa [ofReal_norm])
      rw [← eLpNorm_exponent_top hu.aestronglyMeasurable] at h1
      exact h1.trans (le_max_right _ _)
    obtain ⟨N, a, χ, hp_cont, -, hp_top, hL2, -⟩ :=
      exists_trigPoly_approx_finFamily mK (d := 1) (f := fun _ ↦ u) (fun _ ↦ hu)
        (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (fun _ ↦ huM₀) (half_pos hε)
    let p : K → ℂ := fun k ↦ ∑ j : Fin (N 0), a 0 j * (χ 0 j (Multiplicative.ofAdd k) : ℂ)
    have hp_mem : MemLp (p ∘ π) 2 μ := ((hp_top 0).mono_exponent le_top).comp_measurePreserving hmp
    have hterm_mem : ∀ j : Fin (N 0),
        MemLp (fun x : X ↦ (χ 0 j (Multiplicative.ofAdd (π x)) : ℂ)) 2 μ := fun j ↦ by
      have hcont : Continuous (fun k : K ↦ (χ 0 j (Multiplicative.ofAdd k) : ℂ)) :=
        continuous_subtype_val.comp ((map_continuous (χ 0 j)).comp continuous_ofAdd)
      exact ((memLp_top_of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall fun _ ↦ by
        rw [Circle.norm_coe])).mono_exponent le_top).comp_measurePreserving hmp
    have hp_eq_sum : hp_mem.toLp (p ∘ π) = ∑ j : Fin (N 0), a 0 j • (hterm_mem j).toLp _ :=
      Lp.ext <| hp_mem.coeFn_toLp.trans <| by
        filter_upwards [coeFn_finsetSum_lp Finset.univ
            (fun j : Fin (N 0) ↦ a 0 j • (hterm_mem j).toLp _),
          ae_all_iff.mpr fun j : Fin (N 0) ↦ Lp.coeFn_smul (a 0 j) ((hterm_mem j).toLp _),
          ae_all_iff.mpr fun j : Fin (N 0) ↦ (hterm_mem j).coeFn_toLp] with x h1 h2 h3
        rw [h1]; exact Finset.sum_congr rfl fun j _ ↦ by rw [h2 j, Pi.smul_apply, smul_eq_mul, h3 j]
    refine ⟨hp_mem.toLp (p ∘ π), by
      rw [hp_eq_sum]; exact sum_mem fun j _ ↦
        (almostPeriodicSubspace G X μ).smul_mem (a 0 j) (hchar_mem (χ 0 j) (hterm_mem j)), ?_⟩
    rw [dist_eq_norm, Lp.norm_def]
    have hae : ((u_lp - hp_mem.toLp (p ∘ π) : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] (fun k ↦ u k - p k) ∘ π := by
      filter_upwards [Lp.coeFn_sub u_lp (hp_mem.toLp (p ∘ π)),
        ((hu.mono_exponent le_top).comp_measurePreserving hmp).coeFn_toLp,
        hp_mem.coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]; rfl
    have hsub_asm : AEStronglyMeasurable (fun k ↦ u k - p k) mK :=
      hu.aestronglyMeasurable.sub (hp_cont 0).aestronglyMeasurable
    rw [eLpNorm_congr_ae hae, eLpNorm_comp_measurePreserving hsub_asm hmp]
    have hlt : eLpNorm (fun k ↦ u k - p k) 2 mK < ENNReal.ofReal ε := by
      simpa only [show 2 * (ε / 2) = ε by ring, p] using hL2 0
    exact (ENNReal.toReal_lt_toReal (ne_top_of_lt hlt) ENNReal.ofReal_ne_top).mpr hlt |>.trans_eq
      (ENNReal.toReal_ofReal hε.le)
  rwa [(isClosed_almostPeriodicSubspace (G := G) μ).closure_eq] at hcl

/-- Testing an `L²(μ)`-zero Følner average against a bounded real function `H : X → [0, 1]`
gives real-part integral averages converging to `0`. -/
theorem tendsto_folnerAverage_inner_re_zero {G X : Type*}
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {F : ℕ → Finset G} {φ : G → X → ℂ} (hφ : ∀ g, MemLp (φ g) 2 μ)
    (hlim : Tendsto (fun n ↦ (((F n).card : ℂ)⁻¹) • ∑ g ∈ F n, (hφ g).toLp (φ g)) atTop (𝓝 0))
    {H : X → ℝ} (hH_meas : Measurable H) (hH_Icc : ∀ x, H x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n ↦ (((F n).card : ℝ)⁻¹) * ∑ g ∈ F n, (∫ x, (H x : ℂ) * φ g x ∂μ).re)
      atTop (𝓝 0) := by
  let H_lp : Lp ℂ 2 μ := ofRealIccLp μ hH_meas hH_Icc
  have hinner := ((Complex.continuous_re.comp (innerSL ℂ H_lp).continuous).tendsto 0).comp hlim
  simp only [Function.comp_def, map_zero, Complex.zero_re] at hinner
  refine hinner.congr fun n ↦ ?_
  simp only [innerSL_apply_apply, inner_smul_right, inner_sum]
  have hterm : ∀ g : G, ⟪H_lp, (hφ g).toLp (φ g)⟫_ℂ = ∫ x, (H x : ℂ) * φ g x ∂μ := fun g ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ofRealIccLp_coeFn μ hH_meas hH_Icc, (hφ g).coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
  simp_rw [hterm]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]

private lemma tendsto_folnerAverage_prod_pullback_real {G X K : Type*}
    [AddCommGroup G] [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K] [MeasurableAdd₂ K]
    (mK : Measure K) [mK.IsAddHaarMeasure] [IsProbabilityMeasure mK]
    {ρ : G →+ K} (hρ : DenseRange ρ) {π : X → K} (hmp : MeasurePreserving π μ mK)
    {F : ℕ → Finset G} (hF : IsFolnerSeq F) (a b : ℤ) (z₀ : K)
    {f₁ f₂ : K → ℝ} (hf₁_meas : Measurable f₁) (hf₁_Icc : ∀ k, f₁ k ∈ Set.Icc (0 : ℝ) 1)
    (hf₂_meas : Measurable f₂) (hf₂_Icc : ∀ k, f₂ k ∈ Set.Icc (0 : ℝ) 1)
    {H : X → ℝ} (hH_meas : Measurable H) (hH_Icc : ∀ x, H x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n ↦ (((F n).card : ℝ)⁻¹) * ∑ g ∈ F n,
        ∫ x : X, H x * (f₁ (π x + z₀ + a • ρ g) * f₂ (π x + b • ρ g)) ∂μ)
      atTop
      (𝓝 (∫ s : K, ∫ x : X, H x * (f₁ (π x + z₀ + a • s) * f₂ (π x + b • s)) ∂μ ∂mK)) := by
  let φ : Fin 2 → K → ℂ := ![fun k ↦ (f₁ (k + z₀) : ℂ), fun k ↦ (f₂ k : ℂ)]
  have hφ_top : ∀ i : Fin 2, MemLp (φ i) ⊤ mK := fun i ↦ by
    fin_cases i
    · exact memLp_top_ofReal_of_Icc mK (hf₁_meas.comp (measurable_id.add measurable_const))
        (fun k ↦ hf₁_Icc (k + z₀))
    · exact memLp_top_ofReal_of_Icc mK hf₂_meas hf₂_Icc
  let H_lp : Lp ℂ 2 μ := ofRealIccLp μ hH_meas hH_Icc
  let U : Lp ℂ 2 mK →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ π hmp
  have hlim := ((Complex.continuous_re.comp
      ((innerSL ℂ H_lp).continuous.comp U.continuous)).tendsto _).comp
    (tendsto_folnerAverage_prod_groupRotation mK hρ hF ![a, b] hφ_top)
  have hLHS : ∀ n,
      (((innerSL ℂ H_lp) (U ((((F n).card : ℂ)⁻¹) • ∑ g ∈ F n,
        (memLp_prod_groupRotation mK ρ ![a, b] hφ_top g).toLp _)))).re =
      (((F n).card : ℝ)⁻¹) * ∑ g ∈ F n,
        ∫ x : X, H x * (f₁ (π x + z₀ + a • ρ g) * f₂ (π x + b • ρ g)) ∂μ := fun n ↦ by
    simp only [map_smul, map_sum, innerSL_apply_apply]
    have hterm : ∀ g : G,
        ⟪H_lp, U ((memLp_prod_groupRotation mK ρ ![a, b] hφ_top g).toLp _)⟫_ℂ =
          ((∫ x : X, H x * (f₁ (π x + z₀ + a • ρ g) * f₂ (π x + b • ρ g)) ∂μ : ℝ) : ℂ) := by
      intro g
      have hofR : ∫ x : X,
          ((H x * (f₁ (π x + z₀ + a • ρ g) * f₂ (π x + b • ρ g)) : ℝ) : ℂ) ∂μ =
          ((∫ x : X, H x * (f₁ (π x + z₀ + a • ρ g) * f₂ (π x + b • ρ g)) ∂μ : ℝ) : ℂ) :=
        integral_ofReal
      rw [L2.inner_def, ← hofR]
      refine integral_congr_ae ?_
      filter_upwards [ofRealIccLp_coeFn μ hH_meas hH_Icc,
        Lp.coeFn_compMeasurePreserving ((memLp_prod_groupRotation mK ρ ![a, b] hφ_top g).toLp _)
          hmp, hmp.quasiMeasurePreserving.ae_eq_comp
          (memLp_prod_groupRotation mK ρ ![a, b] hφ_top g).coeFn_toLp] with x h1 h2 h3
      change ⟪(H_lp : X → ℂ) x, (Lp.compMeasurePreserving π hmp
        ((memLp_prod_groupRotation mK ρ ![a, b] hφ_top g).toLp _) : X → ℂ) x⟫_ℂ = _
      dsimp only [Function.comp_apply] at h2 h3
      rw [h1, h2, h3, Fin.prod_univ_two, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
      simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Complex.ofReal_mul, add_right_comm]
    simp_rw [hterm]
    rw [smul_eq_mul, ← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hRHS :
      (((innerSL ℂ H_lp) (U ((memLp_integral_prod_groupRotation mK ![a, b] hφ_top).toLp _)))).re =
      ∫ s : K, ∫ x : X, H x * (f₁ (π x + z₀ + a • s) * f₂ (π x + b • s)) ∂μ ∂mK := by
    let ψ_int := (memLp_integral_prod_groupRotation mK ![a, b] hφ_top).toLp _
    have hofR : ∫ x : X,
        ((H x * ∫ s : K, f₁ (π x + z₀ + a • s) * f₂ (π x + b • s) ∂mK : ℝ) : ℂ) ∂μ =
        ((∫ x : X, H x * ∫ s : K, f₁ (π x + z₀ + a • s) * f₂ (π x + b • s) ∂mK ∂μ : ℝ) : ℂ) :=
      integral_ofReal
    have h1 : ⟪H_lp, U ψ_int⟫_ℂ =
        ((∫ x : X, H x * ∫ s : K, f₁ (π x + z₀ + a • s) * f₂ (π x + b • s) ∂mK ∂μ : ℝ) : ℂ) := by
      rw [L2.inner_def, ← hofR]
      refine integral_congr_ae ?_
      filter_upwards [ofRealIccLp_coeFn μ hH_meas hH_Icc,
        Lp.coeFn_compMeasurePreserving ψ_int hmp, hmp.quasiMeasurePreserving.ae_eq_comp
          (memLp_integral_prod_groupRotation mK ![a, b] hφ_top).coeFn_toLp] with x h1 h2 h3
      change ⟪(H_lp : X → ℂ) x, (Lp.compMeasurePreserving π hmp ψ_int : X → ℂ) x⟫_ℂ = _
      dsimp only [Function.comp_apply] at h2 h3
      rw [h1, h2, h3, RCLike.inner_apply, Complex.conj_ofReal, mul_comm, Complex.ofReal_mul]
      congr 1
      have hfun : (fun s : K ↦ ∏ i : Fin 2, φ i (π x + (![a, b] : Fin 2 → ℤ) i • s)) =
          fun s : K ↦ ((f₁ (π x + z₀ + a • s) * f₂ (π x + b • s) : ℝ) : ℂ) := by
        ext s; rw [Fin.prod_univ_two]
        simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Complex.ofReal_mul, add_right_comm]
      have hofR_s : ∫ s : K, ((f₁ (π x + z₀ + a • s) * f₂ (π x + b • s) : ℝ) : ℂ) ∂mK =
          ((∫ s : K, f₁ (π x + z₀ + a • s) * f₂ (π x + b • s) ∂mK : ℝ) : ℂ) := integral_ofReal
      rw [hfun, hofR_s]
    rw [innerSL_apply_apply, h1, Complex.ofReal_re]
    simp_rw [← integral_const_mul]
    exact integral_integral_swap (integrable_of_abs_le (C := 1)
      ((hH_meas.comp measurable_fst).mul
        ((hf₁_meas.comp (((hmp.measurable.comp measurable_fst).add measurable_const).add
          ((continuous_zsmul a).measurable.comp measurable_snd))).mul
          (hf₂_meas.comp ((hmp.measurable.comp measurable_fst).add
            ((continuous_zsmul b).measurable.comp measurable_snd)))))
      fun p ↦ abs_mul_Icc_Icc_le (hH_Icc p.1) (hf₁_Icc _) (hf₂_Icc _))
  simpa only [Function.comp_def, hLHS, hRHS] using hlim

/-- Shared Kronecker-projection replacement + group-rotation evaluation step: replaces `f₂` by
its Kronecker lift `f₂'` against an already-Kronecker-lifted factor `f₁` and evaluates the
resulting Følner average along `F`. -/
theorem tendsto_folnerAverage_ap_factor_mul_real {G X K : Type*}
    [AddCommGroup G] [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K] [MeasurableAdd₂ K]
    (mK : Measure K) [mK.IsAddHaarMeasure] [IsProbabilityMeasure mK]
    {ρ : G →+ K} (hρ : DenseRange ρ) {π : X → K} (hmp : MeasurePreserving π μ mK)
    (hπ_equiv : ∀ g : G, (fun x ↦ π (g +ᵥ x)) =ᵐ[μ] fun x ↦ π x + ρ g)
    {F : ℕ → Finset G} (hF : IsFolnerSeq F) (a b : ℤ)
    (hb : (zsmulAddGroupHom b : G →+ G).range.FiniteIndex) (z₀ : K)
    {f₁ : K → ℝ} (hf₁ : Measurable f₁) (hf₁_Icc : ∀ z, f₁ z ∈ Set.Icc (0 : ℝ) 1)
    {f₂ : X → ℝ} (hf₂ : Measurable f₂) (hf₂_Icc : ∀ x, f₂ x ∈ Set.Icc (0 : ℝ) 1)
    {f₂' : K → ℝ} (hf₂' : Measurable f₂') (hf₂'_Icc : ∀ z, f₂' z ∈ Set.Icc (0 : ℝ) 1)
    (hf₂'_ae : (fun x ↦ (f₂' (π x) : ℂ)) =ᵐ[μ]
      (almostPeriodicProjection G X μ (ofRealIccLp μ hf₂ hf₂_Icc) : X → ℂ))
    {H : X → ℝ} (hH_meas : Measurable H) (hH_Icc : ∀ x, H x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n ↦ (((F n).card : ℝ)⁻¹) * ∑ g ∈ F n,
        ∫ x : X, H x * (f₁ (π x + z₀ + a • ρ g) * f₂ ((b • g) +ᵥ x)) ∂μ)
      atTop
      (𝓝 (∫ s : K, ∫ x : X, H x * (f₁ (π x + z₀ + a • s) * f₂' (π x + b • s)) ∂μ ∂mK)) := by
  let u : K → ℂ := fun z ↦ (f₁ (z + z₀) : ℂ)
  have hu_top : MemLp u ⊤ mK :=
    memLp_top_ofReal_of_Icc mK (hf₁.comp (measurable_id.add measurable_const))
      (fun z ↦ hf₁_Icc (z + z₀))
  have hp_top : MemLp (u ∘ π) ⊤ μ := hu_top.comp_measurePreserving hmp
  obtain ⟨hq_top, hq_wm⟩ :=
    sub_comp_factor_mem_weakMixingSubspace μ hmp.measurable hf₂ hf₂_Icc hf₂' hf₂'_Icc hf₂'_ae
  have hwm := tendsto_folnerAverage_inner_re_zero μ
    (φ := fun g x ↦ (u ∘ π) ((a • g) +ᵥ x) *
      ((f₂ ((b • g) +ᵥ x) : ℂ) - (f₂' (π ((b • g) +ᵥ x)) : ℂ)))
    (fun g ↦ ((hp_top.comp_measurePreserving (measurePreserving_vadd (a • g) μ)).mul
      (hq_top.comp_measurePreserving (measurePreserving_vadd (b • g) μ))).mono_exponent le_top)
    (tendsto_folnerAverage_ap_mul_wm_zero_of_memLp_top μ hF a b hb hp_top
      (comp_factor_mem_almostPeriodicSubspace μ mK hmp hπ_equiv hu_top) hq_top hq_wm)
    hH_meas hH_Icc
  have hrot := tendsto_folnerAverage_prod_pullback_real μ mK hρ hmp hF a b z₀
    hf₁ hf₁_Icc hf₂' hf₂'_Icc hH_meas hH_Icc
  have hcomb := hwm.add hrot
  rw [zero_add] at hcomb
  refine hcomb.congr fun n ↦ ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun g _ ↦ ?_
  let ψ₁ : X → ℝ := fun x ↦ H x * (f₁ (π x + z₀ + a • ρ g) *
    (f₂ ((b • g) +ᵥ x) - f₂' (π x + b • ρ g)))
  let ψ₂ : X → ℝ := fun x ↦ H x * (f₁ (π x + z₀ + a • ρ g) * f₂' (π x + b • ρ g))
  have h1 : (∫ x, (H x : ℂ) * ((u ∘ π) ((a • g) +ᵥ x) *
        ((f₂ ((b • g) +ᵥ x) : ℂ) - (f₂' (π ((b • g) +ᵥ x)) : ℂ))) ∂μ).re = ∫ x, ψ₁ x ∂μ := by
    let ψ₁' : X → ℝ := fun x ↦ H x * (f₁ (π ((a • g) +ᵥ x) + z₀) *
      (f₂ ((b • g) +ᵥ x) - f₂' (π ((b • g) +ᵥ x))))
    have hfun : (fun x ↦ (H x : ℂ) * ((u ∘ π) ((a • g) +ᵥ x) *
          ((f₂ ((b • g) +ᵥ x) : ℂ) - (f₂' (π ((b • g) +ᵥ x)) : ℂ)))) = fun x ↦ (ψ₁' x : ℂ) := by
      ext x; simp only [u, ψ₁', Function.comp_apply, Complex.ofReal_mul, Complex.ofReal_sub]
    have hofR : ∫ x, (ψ₁' x : ℂ) ∂μ = ((∫ x, ψ₁' x ∂μ : ℝ) : ℂ) := integral_ofReal
    rw [hfun, hofR, Complex.ofReal_re]
    refine integral_congr_ae ?_
    filter_upwards [hπ_equiv (a • g), hπ_equiv (b • g)] with x hx1 hx2
    dsimp only [ψ₁', ψ₁]; rw [hx1, hx2, map_zsmul, map_zsmul, add_right_comm]
  have hint₁ : Integrable ψ₁ μ := integrable_of_abs_le (C := 1)
    (hH_meas.mul ((hf₁.comp ((hmp.measurable.add measurable_const).add measurable_const)).mul
      ((hf₂.comp (measurable_const_vadd _)).sub
        (hf₂'.comp (hmp.measurable.add measurable_const)))))
    fun x ↦ abs_mul_Icc_sub_Icc_le (hH_Icc x) (hf₁_Icc _) (hf₂_Icc _) (hf₂'_Icc _)
  have hint₂ : Integrable ψ₂ μ := integrable_of_abs_le (C := 1)
    (hH_meas.mul ((hf₁.comp ((hmp.measurable.add measurable_const).add measurable_const)).mul
      (hf₂'.comp (hmp.measurable.add measurable_const))))
    fun x ↦ abs_mul_Icc_Icc_le (hH_Icc x) (hf₁_Icc _) (hf₂'_Icc _)
  rw [h1, ← integral_add hint₁ hint₂]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [ψ₁, ψ₂]; ring)

end KroneckerReplacementStep

end Papers.arxiv_2108_01302

end

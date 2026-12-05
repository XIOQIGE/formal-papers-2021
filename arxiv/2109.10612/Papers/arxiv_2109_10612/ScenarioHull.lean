module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Freddy Delbaen, "Law of Large Numbers for
   Risk Measures", arXiv:2109.10612, https://arxiv.org/abs/2109.10612. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_10612.RiskMeasure

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# $L^1$-Closed Convex Hulls of Densities and Canonical Scenario Set Witnesses

This module provides the $L^1(\mu)$-closed convex hull constructor `ScenarioSet.ofConvexHullClosure`
used to construct transported scenario sets $\mathcal{S}_{[0,1]}$ in Section 2 and core/Ryff
scenario sets $\mathcal{S}_f$ in Section 4 of Freddy Delbaen's
*Law of Large Numbers for Risk Measures* (`arXiv:2109.10612`), together with convex expectation
inheritance (`ScenarioSet.integral_le_of_mem_ofConvexHullClosure`) and the trivial expectation
scenario set `trivialScenarioSet`.

## Main declarations

* `Papers.arxiv_2109_10612.ScenarioSet.ofConvexHullClosure`
* `Papers.arxiv_2109_10612.ScenarioSet.integral_le_of_mem_ofConvexHullClosure`
* `Papers.arxiv_2109_10612.trivialScenarioSet`

## Source correspondence

* `main.tex`, Section 1 (`lines 216–220`), Section 2 (`line 252`),
  and Section 4 (`lines 313–316`).

## Formalization notes

None.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2109_10612

private lemma integrable_fin_sum {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    {n : ℕ} {f : Fin n → Ω' → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i, f i x) μ := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hsplit : (fun x ↦ ∑ i : Fin (k + 1), f i x) =
        fun x ↦ (∑ i : Fin k, f i.castSucc x) + f (Fin.last k) x := by
      ext x; exact Fin.sum_univ_castSucc _
    rw [hsplit]
    exact (ih fun i ↦ hf i.castSucc).add (hf (Fin.last k))

private lemma integral_fin_sum {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    {n : ℕ} {f : Fin n → Ω' → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    ∫ x, (∑ i, f i x) ∂μ = ∑ i, ∫ x, f i x ∂μ := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hsplit : (fun x ↦ ∑ i : Fin (k + 1), f i x) =
        fun x ↦ (∑ i : Fin k, f i.castSucc x) + f (Fin.last k) x := by
      ext x; exact Fin.sum_univ_castSucc _
    rw [hsplit, integral_add (integrable_fin_sum fun i ↦ hf i.castSucc) (hf (Fin.last k)),
      ih fun i ↦ hf i.castSucc, Fin.sum_univ_castSucc]

private lemma convexOn_map_fin_sum_le {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ univ ψ)
    {n : ℕ} (w : Fin n → ℝ) (x : Fin n → ℝ)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) :
    ψ (∑ i, w i * x i) ≤ ∑ i, w i * ψ (x i) := by
  simpa [smul_eq_mul] using
    hψ.map_sum_le (t := Finset.univ) (fun i _ ↦ hw_nn i) hw_sum (fun i _ ↦ mem_univ (x i))

namespace ScenarioSet

/-- Construct the $L^1(\mu)$-closed convex hull of a nonempty family `F` of probability densities
on `(Ω', μ)` as a `ScenarioSet`. -/
def ofConvexHullClosure {Ω' : Type*} [MeasurableSpace Ω'] (μ : Measure Ω')
    (F : Set (Ω' → ℝ)) (hne : F.Nonempty)
    (hF_int : ∀ f ∈ F, Integrable f μ)
    (hF_nn : ∀ f ∈ F, 0 ≤ᵐ[μ] f)
    (hF_one : ∀ f ∈ F, ∫ x, f x ∂μ = 1) :
    ScenarioSet Ω' μ where
  densities :=
    {g : Ω' → ℝ | Integrable g μ ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (w : Fin n → ℝ) (f : Fin n → Ω' → ℝ),
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, f i ∈ F) ∧
        ∫ x, |g x - ∑ i, w i * f i x| ∂μ < ε}
  nonempty := by
    obtain ⟨f₀, hf₀⟩ := hne
    refine ⟨f₀, hF_int f₀ hf₀, fun ε hε ↦ ⟨1, fun _ ↦ 1, fun _ ↦ f₀, fun _ ↦ zero_le_one,
      by simp, fun _ ↦ hf₀, ?_⟩⟩
    simpa using hε
  convex := by
    rintro g₁ ⟨hg₁_int, hg₁_ap⟩ g₂ ⟨hg₂_int, hg₂_ap⟩ a b ha hb hab
    refine ⟨(hg₁_int.const_mul a).add (hg₂_int.const_mul b), fun ε hε ↦ ?_⟩
    obtain ⟨n₁, w₁, f₁, hw₁_nn, hw₁_sum, hf₁, hint₁⟩ := hg₁_ap (ε / 2) (half_pos hε)
    obtain ⟨n₂, w₂, f₂, hw₂_nn, hw₂_sum, hf₂, hint₂⟩ := hg₂_ap (ε / 2) (half_pos hε)
    let w : Fin (n₁ + n₂) → ℝ := Fin.addCases (fun i ↦ a * w₁ i) (fun j ↦ b * w₂ j)
    let f : Fin (n₁ + n₂) → Ω' → ℝ := Fin.addCases f₁ f₂
    refine ⟨n₁ + n₂, w, f, ?_, ?_, ?_, ?_⟩
    · intro k; refine Fin.addCases ?_ ?_ k
      · intro i; simp only [w, Fin.addCases_left]; exact mul_nonneg ha (hw₁_nn i)
      · intro j; simp only [w, Fin.addCases_right]; exact mul_nonneg hb (hw₂_nn j)
    · simp only [w, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
        ← Finset.mul_sum, hw₁_sum, hw₂_sum, mul_one, hab]
    · intro k; refine Fin.addCases ?_ ?_ k
      · intro i; simp only [f, Fin.addCases_left]; exact hf₁ i
      · intro j; simp only [f, Fin.addCases_right]; exact hf₂ j
    · have hsum_eq : ∀ x, ∑ k, w k * f k x =
          a * (∑ i, w₁ i * f₁ i x) + b * (∑ j, w₂ j * f₂ j x) := by
        intro x
        simp only [w, f, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
          mul_assoc, ← Finset.mul_sum]
      simp_rw [hsum_eq]
      have hs1_int : Integrable (fun x ↦ ∑ i, w₁ i * f₁ i x) μ :=
        integrable_fin_sum fun i ↦ (hF_int _ (hf₁ i)).const_mul _
      have hs2_int : Integrable (fun x ↦ ∑ j, w₂ j * f₂ j x) μ :=
        integrable_fin_sum fun j ↦ (hF_int _ (hf₂ j)).const_mul _
      have hdiff1 : Integrable (fun x ↦ a * |g₁ x - ∑ i, w₁ i * f₁ i x|) μ :=
        (hg₁_int.sub hs1_int).abs.const_mul a
      have hdiff2 : Integrable (fun x ↦ b * |g₂ x - ∑ j, w₂ j * f₂ j x|) μ :=
        (hg₂_int.sub hs2_int).abs.const_mul b
      have hpt : ∀ x, |(a • g₁ + b • g₂) x -
          (a * (∑ i, w₁ i * f₁ i x) + b * (∑ j, w₂ j * f₂ j x))| ≤
          a * |g₁ x - ∑ i, w₁ i * f₁ i x| + b * |g₂ x - ∑ j, w₂ j * f₂ j x| := by
        intro x
        have h1 : (a • g₁ + b • g₂) x -
            (a * (∑ i, w₁ i * f₁ i x) + b * (∑ j, w₂ j * f₂ j x)) =
            a * (g₁ x - ∑ i, w₁ i * f₁ i x) + b * (g₂ x - ∑ j, w₂ j * f₂ j x) := by
          simp; ring
        rw [h1]
        calc |a * (g₁ x - ∑ i, w₁ i * f₁ i x) + b * (g₂ x - ∑ j, w₂ j * f₂ j x)|
            ≤ |a * (g₁ x - ∑ i, w₁ i * f₁ i x)| + |b * (g₂ x - ∑ j, w₂ j * f₂ j x)| :=
              abs_add_le _ _
          _ = a * |g₁ x - ∑ i, w₁ i * f₁ i x| + b * |g₂ x - ∑ j, w₂ j * f₂ j x| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      calc ∫ x, |(a • g₁ + b • g₂) x -
              (a * (∑ i, w₁ i * f₁ i x) + b * (∑ j, w₂ j * f₂ j x))| ∂μ
          ≤ ∫ x, (a * |g₁ x - ∑ i, w₁ i * f₁ i x| + b * |g₂ x - ∑ j, w₂ j * f₂ j x|) ∂μ :=
            integral_mono (((hg₁_int.const_mul a).add (hg₂_int.const_mul b)).sub
              ((hs1_int.const_mul a).add (hs2_int.const_mul b))).abs
              (hdiff1.add hdiff2) hpt
        _ = a * ∫ x, |g₁ x - ∑ i, w₁ i * f₁ i x| ∂μ +
              b * ∫ x, |g₂ x - ∑ j, w₂ j * f₂ j x| ∂μ := by
            rw [integral_add hdiff1 hdiff2, integral_const_mul, integral_const_mul]
        _ ≤ a * (ε / 2) + b * (ε / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hint₁.le ha)
              (mul_le_mul_of_nonneg_left hint₂.le hb)
        _ = (a + b) * (ε / 2) := by ring
        _ = ε / 2 := by rw [hab, one_mul]
        _ < ε := half_lt_self hε
  mem_L1 := fun _ hg ↦ hg.1
  nonneg := by
    rintro g ⟨hg_int, hg_ap⟩
    let g' := hg_int.1.mk g
    have hg'_m : Measurable g' := hg_int.1.stronglyMeasurable_mk.measurable
    have hg'_ae : g =ᵐ[μ] g' := hg_int.1.ae_eq_mk
    have hg'_int : Integrable g' μ := hg_int.congr hg'_ae
    suffices hnn' : ∀ᵐ x ∂μ, 0 ≤ g' x by
      filter_upwards [hnn', hg'_ae] with x h0 hxx
      rwa [hxx]
    rw [ae_iff]
    by_contra hpos
    have hlt : 0 < ∫ x in {x | ¬ 0 ≤ g' x}, |g' x| ∂μ := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
        hg'_int.abs.integrableOn]
      have hsub : {x | ¬ 0 ≤ g' x} ⊆ (Function.support (fun x ↦ |g' x|)) ∩ {x | ¬ 0 ≤ g' x} := by
        intro x hx
        refine ⟨?_, hx⟩
        simp only [mem_ofPred_eq, not_le] at hx
        simp [abs_ne_zero.mpr hx.ne]
      exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hpos) (measure_mono hsub)
    set δ := ∫ x in {x | ¬ 0 ≤ g' x}, |g' x| ∂μ
    obtain ⟨n, w, f, hw_nn, _, hf, hint⟩ := hg_ap (δ / 2) (half_pos hlt)
    have hall_nn : ∀ᵐ x ∂μ, ∀ i, 0 ≤ f i x :=
      ae_all_iff.mpr fun i ↦ hF_nn (f i) (hf i)
    have hs_int : Integrable (fun x ↦ ∑ i, w i * f i x) μ :=
      integrable_fin_sum fun i ↦ (hF_int _ (hf i)).const_mul _
    have hpt_neg : ∀ᵐ x ∂μ, max (-g' x) 0 ≤ |g x - ∑ i, w i * f i x| := by
      filter_upwards [hall_nn, hg'_ae] with x hx hxx
      rw [hxx]
      have hs_nn : 0 ≤ ∑ i, w i * f i x :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nn i) (hx i)
      rcases le_or_gt 0 (g' x) with hg0 | hg0
      · simp [max_eq_right (neg_nonpos.mpr hg0)]
      · rw [max_eq_left (neg_nonneg.mpr hg0.le)]
        calc -g' x ≤ -g' x + ∑ i, w i * f i x := le_add_of_nonneg_right hs_nn
          _ = |g' x - ∑ i, w i * f i x| := by
              rw [abs_of_neg (by linarith)]; ring
    have hmax_int : Integrable (fun x ↦ max (-g' x) 0) μ :=
      hg'_int.neg.sup (integrable_zero Ω' ℝ μ)
    have hmax_ge : δ ≤ ∫ x, max (-g' x) 0 ∂μ := by
      have h1 : ∫ x in {x | ¬ 0 ≤ g' x}, |g' x| ∂μ ≤ ∫ x in {x | ¬ 0 ≤ g' x}, max (-g' x) 0 ∂μ := by
        refine setIntegral_mono_on hg'_int.abs.integrableOn hmax_int.integrableOn
          (measurableSet_le measurable_const hg'_m).compl fun x hx ↦ ?_
        simp only [mem_ofPred_eq, not_le] at hx
        rw [abs_of_neg hx, max_eq_left (neg_nonneg.mpr hx.le)]
      exact h1.trans (setIntegral_le_integral hmax_int (ae_of_all _ fun _ ↦ le_max_right _ _))
    have hmono := integral_mono_ae hmax_int (hg_int.sub hs_int).abs hpt_neg
    simp only [Pi.sub_apply] at hmono
    linarith
  integral_one := by
    rintro g ⟨hg_int, hg_ap⟩
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨n, w, f, _, hw_sum, hf, hint⟩ := hg_ap ε hε
    have hs_int : Integrable (fun x ↦ ∑ i, w i * f i x) μ :=
      integrable_fin_sum fun i ↦ (hF_int _ (hf i)).const_mul _
    have hs_one : ∫ x, ∑ i, w i * f i x ∂μ = 1 := by
      rw [integral_fin_sum fun i ↦ (hF_int _ (hf i)).const_mul _]
      simp_rw [integral_const_mul]
      have h1 : ∀ i, ∫ x, f i x ∂μ = 1 := fun i ↦ hF_one (f i) (hf i)
      simp [h1, hw_sum]
    rw [Real.dist_eq, ← hs_one, ← integral_sub hg_int hs_int, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm (μ := μ) _).trans ?_
    simpa [Real.norm_eq_abs] using hint.le
  closed_L1 := by
    intro g hg_int hap
    refine ⟨hg_int, fun ε hε ↦ ?_⟩
    obtain ⟨g₁, ⟨hg₁_int, hg₁_ap⟩, hlt_g⟩ := hap (ε / 2) (half_pos hε)
    obtain ⟨n, w, f, hw_nn, hw_sum, hf, hlt_s⟩ := hg₁_ap (ε / 2) (half_pos hε)
    have hs_int : Integrable (fun x ↦ ∑ i, w i * f i x) μ :=
      integrable_fin_sum fun i ↦ (hF_int _ (hf i)).const_mul _
    refine ⟨n, w, f, hw_nn, hw_sum, hf, ?_⟩
    have htri : ∀ x, |g x - ∑ i, w i * f i x| ≤
        |g x - g₁ x| + |g₁ x - ∑ i, w i * f i x| := fun x ↦ by
      simpa using abs_add_le (g x - g₁ x) (g₁ x - ∑ i, w i * f i x)
    calc ∫ x, |g x - ∑ i, w i * f i x| ∂μ
        ≤ ∫ x, (|g x - g₁ x| + |g₁ x - ∑ i, w i * f i x|) ∂μ :=
          integral_mono (hg_int.sub hs_int).abs
            ((hg_int.sub hg₁_int).abs.add (hg₁_int.sub hs_int).abs) htri
      _ = ∫ x, |g x - g₁ x| ∂μ + ∫ x, |g₁ x - ∑ i, w i * f i x| ∂μ :=
          integral_add (hg_int.sub hg₁_int).abs (hg₁_int.sub hs_int).abs
      _ < ε / 2 + ε / 2 := add_lt_add hlt_g hlt_s
      _ = ε := add_halves ε

@[simp]
theorem mem_ofConvexHullClosure_iff {Ω' : Type*} [MeasurableSpace Ω'] (μ : Measure Ω')
    (F : Set (Ω' → ℝ)) (hne : F.Nonempty)
    (hF_int : ∀ f ∈ F, Integrable f μ)
    (hF_nn : ∀ f ∈ F, 0 ≤ᵐ[μ] f)
    (hF_one : ∀ f ∈ F, ∫ x, f x ∂μ = 1) {g : Ω' → ℝ} :
    g ∈ (ofConvexHullClosure μ F hne hF_int hF_nn hF_one).densities ↔
      Integrable g μ ∧ ∀ ε : ℝ, 0 < ε →
        ∃ (n : ℕ) (w : Fin n → ℝ) (f : Fin n → Ω' → ℝ),
          (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, f i ∈ F) ∧
          ∫ x, |g x - ∑ i, w i * f i x| ∂μ < ε :=
  Iff.rfl

/-- Convex expectation bounds pass from generators `F` to every element of
`ScenarioSet.ofConvexHullClosure`. -/
theorem integral_le_of_mem_ofConvexHullClosure {Ω' : Type*} [MeasurableSpace Ω']
    (μ : Measure Ω') (F : Set (Ω' → ℝ)) (hne : F.Nonempty)
    (hF_int : ∀ f ∈ F, Integrable f μ)
    (hF_nn : ∀ f ∈ F, 0 ≤ᵐ[μ] f)
    (hF_one : ∀ f ∈ F, ∫ x, f x ∂μ = 1)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_conv : ConvexOn ℝ univ ψ)
    (hψ_nn : ∀ x, 0 ≤ ψ x) {C : ℝ}
    (hF_bound : ∀ f ∈ F, Integrable (fun x ↦ ψ (f x)) μ ∧ ∫ x, ψ (f x) ∂μ ≤ C)
    {g : Ω' → ℝ} (hg : g ∈ (ofConvexHullClosure μ F hne hF_int hF_nn hF_one).densities) :
    Integrable (fun x ↦ ψ (g x)) μ ∧ ∫ x, ψ (g x) ∂μ ≤ C := by
  have hex_seq : ∀ m : ℕ, ∃ s : Ω' → ℝ,
      Integrable s μ ∧ Integrable (fun x ↦ ψ (s x)) μ ∧ ∫ x, ψ (s x) ∂μ ≤ C ∧
      ∫ x, |g x - s x| ∂μ < (1 / 2 : ℝ) ^ m := by
    intro m
    obtain ⟨n, w, f, hw_nn, hw_sum, hf, hint⟩ := hg.2 ((1 / 2 : ℝ) ^ m) (by positivity)
    let s : Ω' → ℝ := fun x ↦ ∑ i, w i * f i x
    have hs_int : Integrable s μ :=
      integrable_fin_sum fun i ↦ (hF_int _ (hf i)).const_mul _
    have hpt : ∀ x, ψ (s x) ≤ ∑ i, w i * ψ (f i x) := fun x ↦
      convexOn_map_fin_sum_le hψ_conv w (fun i ↦ f i x) hw_nn hw_sum
    have hrhs_int : Integrable (fun x ↦ ∑ i, w i * ψ (f i x)) μ :=
      integrable_fin_sum fun i ↦ (hF_bound _ (hf i)).1.const_mul _
    have hψs_meas : AEStronglyMeasurable (fun x ↦ ψ (s x)) μ :=
      hψ_cont.comp_aestronglyMeasurable hs_int.1
    have hψs_int : Integrable (fun x ↦ ψ (s x)) μ := by
      refine hrhs_int.mono' hψs_meas (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (hψ_nn _)]
      exact hpt x
    have hψs_le : ∫ x, ψ (s x) ∂μ ≤ C := by
      calc ∫ x, ψ (s x) ∂μ
          ≤ ∫ x, ∑ i, w i * ψ (f i x) ∂μ := integral_mono hψs_int hrhs_int hpt
        _ = ∑ i, w i * ∫ x, ψ (f i x) ∂μ := by
            rw [integral_fin_sum fun i ↦ (hF_bound _ (hf i)).1.const_mul _]
            simp_rw [integral_const_mul]
        _ ≤ ∑ i, w i * C :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hF_bound _ (hf i)).2 (hw_nn i)
        _ = (∑ i, w i) * C := (Finset.sum_mul _ _ _).symm
        _ = C := by rw [hw_sum, one_mul]
    exact ⟨s, hs_int, hψs_int, hψs_le, hint⟩
  choose s hs_int hψs_int hψs_le hs_dist using hex_seq
  have htend_L1 : Tendsto (fun m ↦ eLpNorm (s m - g) 1 μ) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ m)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ ↦ bot_le) (fun m ↦ ?_)
    rw [eLpNorm_one_eq_lintegral_eNorm ((hs_int m).sub hg.1).1]
    have heq : (fun x ↦ ‖(s m - g) x‖ₑ) = fun x ↦ ENNReal.ofReal ‖(s m - g) x‖ := by
      ext x; rw [Real.norm_eq_abs, Real.eNorm_eq_ofReal_abs]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal ((hs_int m).sub hg.1).norm
      (ae_of_all _ fun _ ↦ norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have habs_comm : ∫ x, ‖(s m - g) x‖ ∂μ = ∫ x, |g x - s m x| ∂μ := by
      congr 1 with x; simp [Real.norm_eq_abs, abs_sub_comm]
    rw [habs_comm]
    exact (hs_dist m).le
  obtain ⟨φ, _, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero htend_L1).exists_seq_tendsto_ae
  have hae_ψ : ∀ᵐ x ∂μ, Tendsto (fun k ↦ ψ (s (φ k) x)) atTop (𝓝 (ψ (g x))) :=
    hae.mono fun x hx ↦ (hψ_cont.tendsto (g x)).comp hx
  have hlint_le : ∫⁻ x, ENNReal.ofReal (ψ (g x)) ∂μ ≤ ENNReal.ofReal C := by
    have h1 : (fun x ↦ ENNReal.ofReal (ψ (g x))) =ᵐ[μ]
        fun x ↦ liminf (fun k ↦ ENNReal.ofReal (ψ (s (φ k) x))) atTop :=
      hae_ψ.mono fun x hx ↦
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx).liminf_eq.symm
    rw [lintegral_congr_ae h1]
    calc ∫⁻ x, liminf (fun k ↦ ENNReal.ofReal (ψ (s (φ k) x))) atTop ∂μ
        ≤ liminf (fun k ↦ ∫⁻ x, ENNReal.ofReal (ψ (s (φ k) x)) ∂μ) atTop :=
          lintegral_liminf_le' fun k ↦
            (ENNReal.measurable_ofReal.comp_aemeasurable (hψs_int (φ k)).1.aemeasurable)
      _ ≤ ENNReal.ofReal C := by
          refine liminf_le_of_frequently_le' (Eventually.of_forall fun k ↦ ?_).frequently
          rw [← ofReal_integral_eq_lintegral_ofReal (hψs_int (φ k))
            (ae_of_all _ fun _ ↦ hψ_nn _)]
          exact ENNReal.ofReal_le_ofReal (hψs_le (φ k))
  have hC_nn : 0 ≤ C := (integral_nonneg fun _ ↦ hψ_nn _).trans (hψs_le 0)
  have hψg_meas : AEStronglyMeasurable (fun x ↦ ψ (g x)) μ :=
    hψ_cont.comp_aestronglyMeasurable hg.1.1
  have hψg_int : Integrable (fun x ↦ ψ (g x)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable hψg_meas (ae_of_all _ fun _ ↦ hψ_nn _)).mp
      (lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top).ne
  refine ⟨hψg_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hC_nn,
    ofReal_integral_eq_lintegral_ofReal hψg_int (ae_of_all _ fun _ ↦ hψ_nn _)]
  exact hlint_le

end ScenarioSet

/-- The trivial scenario set `{h | AEStronglyMeasurable h P ∧ h =ᵐ[P] 1}` corresponding to the
expectation risk measure $\rho(\xi) = \mathbb{E}[\xi]$. -/
def trivialScenarioSet {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    ScenarioSet Ω P where
  densities := {h : Ω → ℝ | AEStronglyMeasurable h P ∧ h =ᵐ[P] fun _ : Ω ↦ (1 : ℝ)}
  nonempty := ⟨fun _ ↦ 1, aestronglyMeasurable_const, ae_of_all _ fun _ ↦ rfl⟩
  convex := by
    rintro h₁ ⟨hm₁, hae₁⟩ h₂ ⟨hm₂, hae₂⟩ a b _ _ hab
    refine ⟨(hm₁.const_mul a).add (hm₂.const_mul b), ?_⟩
    filter_upwards [hae₁, hae₂] with ω h1 h2
    simp [h1, h2, hab]
  mem_L1 := by
    rintro h ⟨_, hae⟩
    exact (integrable_const (1 : ℝ)).congr hae.symm
  nonneg := by
    rintro h ⟨_, hae⟩
    exact hae.mono fun _ hω ↦ hω ▸ zero_le_one
  integral_one := by
    rintro h ⟨_, hae⟩
    rw [integral_congr_ae hae]
    simp
  closed_L1 := by
    rintro h hh_int hap
    refine ⟨hh_int.1, ?_⟩
    have hzero : ∫ ω, |h ω - 1| ∂P = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
        (integral_nonneg fun _ ↦ abs_nonneg _)
      obtain ⟨h₀, ⟨_, hae₀⟩, hlt⟩ := hap ε hε
      have heq : (fun ω ↦ |h ω - 1|) =ᵐ[P] fun ω ↦ |h ω - h₀ ω| :=
        hae₀.mono fun ω hω ↦ by simp [hω]
      rw [integral_congr_ae heq]
      linarith
    exact ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
      (hh_int.sub (integrable_const (1 : ℝ))).abs).mp hzero).mono fun ω hω ↦
      sub_eq_zero.mp (abs_eq_zero.mp hω)

end Papers.arxiv_2109_10612

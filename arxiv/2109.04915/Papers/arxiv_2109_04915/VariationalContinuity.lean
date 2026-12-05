module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiel van den Berg, Andrea Malchiodi, "On
   some variational problems involving capacity, torsional rigidity, perimeter and measure",
   arXiv:2109.04915 (v2), https://arxiv.org/abs/2109.04915, DOI:
   https://doi.org/10.1515/acv-2021-0076. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.HausdorffVolume
public import Papers.arxiv_2109_04915.BasicProperties

import PaperLib.Geometry.Convex.Blaschke
import PaperLib.Geometry.Convex.Epigraph.Inradius
import PaperLib.Geometry.Convex.HausdorffSymmDiff
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Topology
import TauCeti.Analysis.BoundedVariation.Convex

/-!
# Blaschke Compactness and Hausdorff Continuity (`arXiv:2109.04915v2`)

Establishes Blaschke subsequence extraction (after translation) and continuity of Lebesgue
measure, torsional rigidity `T_paper`, Newtonian capacity `newtonCap`, logarithmic capacity
`logCap`, convex perimeter `perim`, diameter, and inradius under Hausdorff convergence of convex
bodies, together with sequential closedness of `IsOpenEllipsoid` bounds
(`IsInApproxEllipsoidClass`).
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Pointwise Topology

namespace Papers.arxiv_2109_04915

public section

noncomputable section

private lemma volume_real_closure_eq_of_isOpen_convex {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    volume.real (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  have hsub : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) \
      (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) := fun _ hx ↦
    ⟨hx.1, fun hi ↦ hx.2 (Ω.isOpen.interior_eq ▸ hi)⟩
  have hae : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume]
      (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    ae_eq_set.2 ⟨measure_mono_null hsub (hconv.addHaar_frontier volume),
      by rw [Set.sdiff_eq_empty.2 subset_closure, measure_empty]⟩
  simp only [measureReal_def, measure_congr hae]

private lemma mem_interior_of_convex_ball_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : Convex ℝ K) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : Metric.closedBall (0 : E) r₀ ⊆ K) {y : E} (hy : y ∈ K) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) : ((1 - t) • y) ∈ interior K := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨t * r₀, mul_pos ht0 hr₀, fun z hz ↦ ?_⟩
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  let w : E := t⁻¹ • (z - (1 - t) • y)
  have hw_ball : w ∈ Metric.closedBall (0 : E) r₀ := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 ht0.le)]
    rw [Metric.mem_ball, dist_eq_norm] at hz
    calc t⁻¹ * ‖z - (1 - t) • y‖ ≤ t⁻¹ * (t * r₀) :=
          mul_le_mul_of_nonneg_left hz.le (inv_nonneg.2 ht0.le)
      _ = r₀ := by field_simp [ht0.ne']
  have hz_eq : z = (1 - t) • y + t • w := by
    simp only [w, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]; abel
  rw [hz_eq]
  exact hK hy (hball hw_ball) h1t.le ht0.le (by ring)

private lemma closure_interior_of_convex_isClosed_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK_cl : IsClosed K) (hK_conv : Convex ℝ K) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hball : Metric.closedBall (0 : E) r₀ ⊆ K) :
    closure (interior K) = K := by
  refine le_antisymm (hK_cl.closure_subset_iff.2 interior_subset) fun y hy ↦ ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨t, ht0, ht1, ht_norm⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t * ‖y‖ < ε := by
    by_cases hy0 : ‖y‖ = 0
    · exact ⟨1 / 2, by norm_num, by norm_num, by simpa [hy0]⟩
    · have hyn : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0)
      refine ⟨min (1 / 2) (ε / (2 * ‖y‖)), lt_min (by norm_num) (by positivity),
        (min_le_left _ _).trans_lt (by norm_num), ?_⟩
      calc min (1 / 2) (ε / (2 * ‖y‖)) * ‖y‖ ≤ (ε / (2 * ‖y‖)) * ‖y‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hyn.le
        _ = ε / 2 := by field_simp [hyn.ne']
        _ < ε := half_lt_self hε
  refine ⟨(1 - t) • y, mem_interior_of_convex_ball_subset hK_conv hr₀ hball hy ht0 ht1, ?_⟩
  rw [dist_eq_norm, show y - (1 - t) • y = t • y by rw [sub_smul, one_smul]; abel,
    norm_smul, Real.norm_of_nonneg ht0.le]
  exact ht_norm

private lemma scaleOpens_subset_of_closure_subset {d : ℕ} {t : ℝ} (ht : 0 < t)
    {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin d))}
    (h₁ : Convex ℝ (Ω₁ : Set (EuclideanSpace ℝ (Fin d))))
    (h₂ : Convex ℝ (Ω₂ : Set (EuclideanSpace ℝ (Fin d))))
    (hsub : t • closure (Ω₁ : Set (EuclideanSpace ℝ (Fin d))) ⊆
      closure (Ω₂ : Set (EuclideanSpace ℝ (Fin d)))) :
    scaleOpens t Ω₁ ≤ Ω₂ := by
  intro x hx
  have hx1 : x ∈ t • (Ω₁ : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [← Set.image_smul, ← coe_scaleOpens ht]; exact hx
  have hint1 : interior (t • closure (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))) =
      t • (Ω₁ : Set (EuclideanSpace ℝ (Fin d))) := by
    have hsm := (Homeomorph.smulOfNeZero t ht.ne').image_interior
      (closure (Ω₁ : Set (EuclideanSpace ℝ (Fin d))))
    have himg : ∀ s : Set (EuclideanSpace ℝ (Fin d)),
        (Homeomorph.smulOfNeZero t ht.ne') '' s = t • s := fun s ↦ by
      change (fun x : EuclideanSpace ℝ (Fin d) ↦ t • x) '' s = t • s
      exact Set.image_smul
    rw [himg, himg] at hsm
    rw [← hsm, Convex.interior_closure_eq_of_isOpen_convex Ω₁.isOpen h₁]
  have hx_int : x ∈ interior (t • closure (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))) := by
    rwa [hint1]
  have hx_int2 : x ∈ interior (closure (Ω₂ : Set (EuclideanSpace ℝ (Fin d)))) :=
    interior_mono hsub hx_int
  rwa [Convex.interior_closure_eq_of_isOpen_convex Ω₂.isOpen h₂] at hx_int2

private lemma inradius_mono_of_isBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {A B : Set E} (hB : Bornology.IsBounded B) (hAB : A ⊆ B) :
    Convex.inradius A ≤ Convex.inradius B := by
  rw [Convex.inradius_def, Convex.inradius_def]
  rcases Set.eq_empty_or_nonempty {r : ℝ | 0 < r ∧ ∃ x ∈ A, Metric.ball x r ⊆ A} with hE | hne
  · rw [hE, Real.sSup_empty]
    by_cases hBne : {r : ℝ | 0 < r ∧ ∃ x ∈ B, Metric.ball x r ⊆ B}.Nonempty
    · obtain ⟨r, hr, hrB⟩ := hBne
      exact hr.le.trans (le_csSup ⟨Metric.diam B / 2, fun _ ⟨_, _, _, hs⟩ ↦ by
        linarith [Convex.two_mul_le_diam_of_ball_subset hB hs]⟩ ⟨hr, hrB⟩)
    · rw [Set.not_nonempty_iff_eq_empty.1 hBne, Real.sSup_empty]
  · refine csSup_le hne fun r ⟨hr, x, hx, hxball⟩ ↦ le_csSup
      ⟨Metric.diam B / 2, fun _ ⟨_, _, _, hs⟩ ↦ by
        linarith [Convex.two_mul_le_diam_of_ball_subset hB hs]⟩
      ⟨hr, x, hAB hx, hxball.trans hAB⟩

private lemma tendsto_of_eventually_sandwich_rpow {f : ℕ → ℝ} {L α : ℝ} (_hL : 0 ≤ L)
    (hf : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ∃ N : ℕ, ∀ n ≥ N, (1 - ε) ^ α * L ≤ f n ∧ f n ≤ (1 + ε) ^ α * L) :
    Tendsto f atTop (𝓝 L) := by
  have ht1 : Tendsto (fun t : ℝ ↦ (1 - t) ^ α * L) (𝓝 0) (𝓝 ((1 - 0) ^ α * L)) :=
    ((tendsto_const_nhds.sub tendsto_id).rpow_const
      (Or.inl (by norm_num : (1 : ℝ) - 0 ≠ 0))).mul_const L
  have ht2 : Tendsto (fun t : ℝ ↦ (1 + t) ^ α * L) (𝓝 0) (𝓝 ((1 + 0) ^ α * L)) :=
    ((tendsto_const_nhds.add tendsto_id).rpow_const
      (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0))).mul_const L
  simp only [sub_zero, add_zero, Real.one_rpow, one_mul] at ht1 ht2
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have h1 := (Metric.tendsto_nhds.1 ht1) δ hδ
  have h2 := (Metric.tendsto_nhds.1 ht2) δ hδ
  obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.1 (h1.and h2)
  let ε : ℝ := min (1 / 2) (r / 2)
  have hε : ε ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (half_pos hr), (min_le_left _ _).trans_lt (by norm_num)⟩
  have hε_ball : ε ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hε.1.le]
    exact (min_le_right _ _).trans_lt (half_lt_self hr)
  obtain ⟨hlo_r, hhi_r⟩ := hr_ball hε_ball
  rw [Real.dist_eq, abs_lt] at hlo_r hhi_r
  obtain ⟨N, hN⟩ := hf ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hN n hn
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma tendsto_of_eventually_sandwich_pow {f : ℕ → ℝ} {L : ℝ} {k : ℕ} (hL : 0 ≤ L)
    (hf : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ∃ N : ℕ, ∀ n ≥ N, (1 - ε) ^ k * L ≤ f n ∧ f n ≤ (1 + ε) ^ k * L) :
    Tendsto f atTop (𝓝 L) := by
  refine tendsto_of_eventually_sandwich_rpow hL (α := (k : ℝ)) fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := hf ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  simpa only [Real.rpow_natCast] using hN n hn

/-- **Continuity under Hausdorff convergence of convex bodies**: given a compact convex body
`K` containing `closedBall 0 r₀` (`r₀ > 0`) and bounded open convex sets `Ωₙ` whose closures
converge to `K` in Hausdorff distance, the open interior `Ω = interior K` is admissible convex
with `closure Ω = K`, and Lebesgue measure, torsional rigidity, capacities (`newtonCap`, `logCap`),
convex perimeter, diameter, and inradius all converge along `Ωₙ` to their values on `Ω`. -/
theorem tendsto_functionals_of_tendsto_hausdorffDist_convex {d : ℕ} [NeZero d]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r₀ ⊆ K)
    {Ωₙ : ℕ → Opens (EuclideanSpace ℝ (Fin d))}
    (hΩₙ : ∀ n, IsAdmissibleConvex (Ωₙ n))
    (htend : Tendsto (fun n ↦ Metric.hausdorffDist (closure (Ωₙ n : Set _)) K) atTop (𝓝 0)) :
    let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨interior K, isOpen_interior⟩
    IsAdmissibleConvex Ω ∧
      closure (Ω : Set (EuclideanSpace ℝ (Fin d))) = K ∧
      Tendsto (fun n ↦ volume.real (Ωₙ n : Set (EuclideanSpace ℝ (Fin d)))) atTop
        (𝓝 (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))))) ∧
      Tendsto (fun n ↦ T_paper (Ωₙ n)) atTop (𝓝 (T_paper Ω)) ∧
      (3 ≤ d → Tendsto (fun n ↦ newtonCap (closure (Ωₙ n : Set (EuclideanSpace ℝ (Fin d)))))
        atTop (𝓝 (newtonCap (closure (Ω : Set (EuclideanSpace ℝ (Fin d))))))) ∧
      (∀ hd2 : d = 2, Tendsto (fun n ↦ logCap (closure (hd2 ▸ Ωₙ n : Set _))) atTop
        (𝓝 (logCap (closure (hd2 ▸ Ω : Set _))))) ∧
      Tendsto (fun n ↦ perim (Ωₙ n : Set (EuclideanSpace ℝ (Fin d)))) atTop
        (𝓝 (perim (Ω : Set (EuclideanSpace ℝ (Fin d))))) ∧
      Tendsto (fun n ↦ Metric.diam (Ωₙ n : Set (EuclideanSpace ℝ (Fin d)))) atTop
        (𝓝 (Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin d))))) ∧
      Tendsto (fun n ↦ Convex.inradius (Ωₙ n : Set (EuclideanSpace ℝ (Fin d)))) atTop
        (𝓝 (Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d))))) := by
  let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨interior K, isOpen_interior⟩
  have hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr₀)
      (Metric.ball_subset_closedBall.trans hball))⟩
  have hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    hK_comp.isBounded.subset interior_subset
  have hΩ_conv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))) := hK_conv.interior
  have hΩ_adm : IsAdmissibleConvex Ω := (isAdmissibleConvex_iff Ω).2 ⟨hΩ_ne, hΩ_bdd, hΩ_conv⟩
  have hΩₙ' : ∀ n, (Ωₙ n : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧
      Bornology.IsBounded (Ωₙ n : Set (EuclideanSpace ℝ (Fin d))) ∧
      Convex ℝ (Ωₙ n : Set (EuclideanSpace ℝ (Fin d))) := fun n ↦
    (isAdmissibleConvex_iff _).1 (hΩₙ n)
  have hcl : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) = K :=
    closure_interior_of_convex_isClosed_ball hK_comp.isClosed hK_conv hr₀ hball
  have hsand : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ∀ᶠ n in atTop,
        (1 - ε) • K ⊆ closure (Ωₙ n : Set (EuclideanSpace ℝ (Fin d))) ∧
          closure (Ωₙ n : Set (EuclideanSpace ℝ (Fin d))) ⊆ (1 + ε) • K :=
    Convex.exists_homothetic_sandwich_of_tendsto_hausdorffDist hK_comp hK_conv hr₀ hball
      (fun n ↦ (hΩₙ' n).2.1.isCompact_closure) (fun n ↦ (hΩₙ' n).2.2.closure)
      (fun n ↦ (hΩₙ' n).1.closure) htend
  have hsand_open : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ∀ᶠ n in atTop, scaleOpens (1 - ε) Ω ≤ Ωₙ n ∧ Ωₙ n ≤ scaleOpens (1 + ε) Ω := by
    intro ε hε
    filter_upwards [hsand ε hε] with n ⟨hlo, hhi⟩
    have h1m : 0 < 1 - ε := sub_pos.2 hε.2
    have h1p : 0 < 1 + ε := by linarith [hε.1]
    refine ⟨?_, ?_⟩
    · refine scaleOpens_subset_of_closure_subset h1m hΩ_conv (hΩₙ' n).2.2 ?_
      rwa [hcl]
    · have hinv : (1 + ε)⁻¹ • closure (Ωₙ n : Set (EuclideanSpace ℝ (Fin d))) ⊆ K := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨y, hy, hyx⟩ := hhi hx
        dsimp only at hyx ⊢
        rwa [← hyx, inv_smul_smul₀ h1p.ne']
      have hsub := scaleOpens_subset_of_closure_subset (inv_pos.2 h1p) (hΩₙ' n).2.2 hΩ_conv
        (by rwa [hcl])
      intro x hx
      have hx' : (1 + ε)⁻¹ • x ∈ scaleOpens (1 + ε)⁻¹ (Ωₙ n) := by
        rw [mem_scaleOpens, inv_inv, smul_inv_smul₀ h1p.ne']; exact hx
      rw [mem_scaleOpens]
      exact hsub hx'
  refine ⟨hΩ_adm, hcl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · let hKB_seq : ℕ → ConvexBody (EuclideanSpace ℝ (Fin d)) := fun n ↦
      ⟨closure (Ωₙ n : Set (EuclideanSpace ℝ (Fin d))), (hΩₙ' n).2.2.closure,
        (hΩₙ' n).2.1.isCompact_closure, (hΩₙ' n).1.closure⟩
    let KB : ConvexBody (EuclideanSpace ℝ (Fin d)) :=
      ⟨K, hK_conv, hK_comp, ⟨0, hball (Metric.mem_closedBall_self hr₀.le)⟩⟩
    have htend_KB : Tendsto hKB_seq atTop (𝓝 KB) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend δ hδ
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [← ConvexBody.hausdorffDist_coe]
      calc Metric.hausdorffDist (hKB_seq n : Set (EuclideanSpace ℝ (Fin d)))
              (KB : Set (EuclideanSpace ℝ (Fin d)))
          ≤ |Metric.hausdorffDist (closure (Ωₙ n : Set (EuclideanSpace ℝ (Fin d)))) K| :=
            le_abs_self _
        _ < δ := by simpa only [Real.dist_eq, sub_zero] using hN n hn
    have hvol_cont : Tendsto (fun n ↦ volume.real (hKB_seq n : Set (EuclideanSpace ℝ (Fin d))))
        atTop (𝓝 (volume.real (KB : Set (EuclideanSpace ℝ (Fin d))))) :=
      (ConvexBody.volumeReal_continuous_euclideanSpace.tendsto KB).comp htend_KB
    have hvol_end : volume.real (KB : Set (EuclideanSpace ℝ (Fin d))) =
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
      change volume.real K = volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))
      rw [← hcl, volume_real_closure_eq_of_isOpen_convex hΩ_conv]
    rw [← hvol_end]
    refine hvol_cont.congr' (Eventually.of_forall fun n ↦ ?_)
    exact volume_real_closure_eq_of_isOpen_convex (hΩₙ' n).2.2
  · refine tendsto_of_eventually_sandwich_pow (T_paper_nonneg Ω) (k := d + 2) fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := (hsand_open ε hε).exists_forall_of_atTop
    have h1m : 0 < 1 - ε := sub_pos.2 hε.2
    have h1p : 0 < 1 + ε := by linarith [hε.1]
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hN n hn
    have hlo' := T_paper_mono hlo (hΩₙ' n).2.1
    have hhi' := T_paper_mono hhi (isBounded_scaleOpens h1p hΩ_bdd)
    rw [T_paper_scaleOpens h1m hΩ_bdd] at hlo'
    rw [T_paper_scaleOpens h1p hΩ_bdd] at hhi'
    exact ⟨hlo', hhi'⟩
  · intro hd3
    refine tendsto_of_eventually_sandwich_pow (newtonCap_nonneg _) (k := d - 2) fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := (hsand ε hε).exists_forall_of_atTop
    have h1m : 0 < 1 - ε := sub_pos.2 hε.2
    have h1p : 0 < 1 + ε := by linarith [hε.1]
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hN n hn
    have hlo_img : ((1 - ε) • ·) '' closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
        closure (Ωₙ n : Set (EuclideanSpace ℝ (Fin d))) := by
      simpa only [Set.image_smul, hcl] using hlo
    have hhi_img : closure (Ωₙ n : Set (EuclideanSpace ℝ (Fin d))) ⊆
        ((1 + ε) • ·) '' closure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
      simpa only [Set.image_smul, hcl] using hhi
    have hlo' := newtonCap_mono hlo_img (hΩₙ' n).2.1.closure
    have hhi' := newtonCap_mono hhi_img
      (by simpa only [← closure_scaleOpens h1p] using (isBounded_scaleOpens h1p hΩ_bdd).closure)
    rw [newtonCap_smul (by omega) h1m] at hlo'
    rw [newtonCap_smul (by omega) h1p] at hhi'
    exact ⟨hlo', hhi'⟩
  · rintro rfl
    refine tendsto_of_eventually_sandwich_pow (logCap_nonneg _) (k := 1) fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := (hsand ε hε).exists_forall_of_atTop
    have h1m : 0 < 1 - ε := sub_pos.2 hε.2
    have h1p : 0 < 1 + ε := by linarith [hε.1]
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hN n hn
    have hlo_img : ((1 - ε) • ·) '' closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        closure (Ωₙ n : Set (EuclideanSpace ℝ (Fin 2))) := by
      simpa only [Set.image_smul, hcl] using hlo
    have hhi_img : closure (Ωₙ n : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        ((1 + ε) • ·) '' closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
      simpa only [Set.image_smul, hcl] using hhi
    have hlo' := logCap_mono hlo_img (hΩₙ' n).2.1.closure
    have hhi' := logCap_mono hhi_img
      (by simpa only [← closure_scaleOpens h1p] using (isBounded_scaleOpens h1p hΩ_bdd).closure)
    rw [logCap_smul h1m hΩ_bdd.closure] at hlo'
    rw [logCap_smul h1p hΩ_bdd.closure] at hhi'
    simpa only [pow_one] using ⟨hlo', hhi'⟩
  · refine tendsto_of_eventually_sandwich_pow (perim_nonneg _) (k := d - 1) fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := (hsand_open ε hε).exists_forall_of_atTop
    have h1m : 0 < 1 - ε := sub_pos.2 hε.2
    have h1p : 0 < 1 + ε := by linarith [hε.1]
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hN n hn
    have hlo' := perim_convex_mono (convex_scaleOpens h1m hΩ_conv) hlo
      (Ωₙ n).isOpen.measurableSet.nullMeasurableSet (hΩₙ' n).2.1.measure_lt_top.ne
      (Convex.perimeter_lt_top (hΩₙ' n).2.2 (hΩₙ' n).2.1).ne
    have hhi' := perim_convex_mono (hΩₙ' n).2.2 hhi
      (scaleOpens (1 + ε) Ω).isOpen.measurableSet.nullMeasurableSet
      (isBounded_scaleOpens h1p hΩ_bdd).measure_lt_top.ne
      (Convex.perimeter_lt_top (convex_scaleOpens h1p hΩ_conv)
        (isBounded_scaleOpens h1p hΩ_bdd)).ne
    rw [perim_scaleOpens h1m Ω] at hlo'
    rw [perim_scaleOpens h1p Ω] at hhi'
    exact ⟨hlo', hhi'⟩
  · refine tendsto_of_eventually_sandwich_pow Metric.diam_nonneg (k := 1) fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := (hsand_open ε hε).exists_forall_of_atTop
    have h1m : 0 < 1 - ε := sub_pos.2 hε.2
    have h1p : 0 < 1 + ε := by linarith [hε.1]
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hN n hn
    have hlo' := Metric.diam_mono hlo (hΩₙ' n).2.1
    have hhi' := Metric.diam_mono hhi (isBounded_scaleOpens h1p hΩ_bdd)
    rw [diam_scaleOpens h1m Ω] at hlo'
    rw [diam_scaleOpens h1p Ω] at hhi'
    simpa only [pow_one] using ⟨hlo', hhi'⟩
  · refine tendsto_of_eventually_sandwich_pow
        (Convex.inradius_nonneg (Ω := (Ω : Set (EuclideanSpace ℝ (Fin d))))) (k := 1) fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := (hsand_open ε hε).exists_forall_of_atTop
    have h1m : 0 < 1 - ε := sub_pos.2 hε.2
    have h1p : 0 < 1 + ε := by linarith [hε.1]
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hN n hn
    have hlo' := inradius_mono_of_isBounded (hΩₙ' n).2.1 hlo
    have hhi' := inradius_mono_of_isBounded (isBounded_scaleOpens h1p hΩ_bdd) hhi
    rw [coe_scaleOpens h1m, Set.image_smul, Convex.inradius_smul h1m] at hlo'
    rw [coe_scaleOpens h1p, Set.image_smul, Convex.inradius_smul h1p] at hhi'
    simpa only [pow_one] using ⟨hlo', hhi'⟩

/-- **Translated Blaschke subsequence extraction**: any sequence `Ωₙ` of bounded nonempty open
convex sets with uniform lower inradius bound `0 < r₀ ≤ r(Ωₙ)` and uniform upper diameter bound
`diam(Ωₙ) ≤ M` admits translations `Ω' n = Ωₙ n - xₙ` and a subsequence converging in Hausdorff
distance on closures to `closure Ω` for an admissible convex open set `Ω` satisfying
`closedBall 0 (r₀ / 2) ⊆ Ω` and `Ω ⊆ closedBall 0 M`. -/
theorem exists_blaschke_limit_of_bounds {d : ℕ} [NeZero d]
    {Ωₙ : ℕ → Opens (EuclideanSpace ℝ (Fin d))}
    (hΩₙ : ∀ n, IsAdmissibleConvex (Ωₙ n))
    {r₀ M : ℝ} (hr₀ : 0 < r₀)
    (hr₀_le : ∀ n, r₀ ≤ Convex.inradius (Ωₙ n : Set (EuclideanSpace ℝ (Fin d))))
    (hM_le : ∀ n, Metric.diam (Ωₙ n : Set (EuclideanSpace ℝ (Fin d))) ≤ M) :
    ∃ (xseq : ℕ → EuclideanSpace ℝ (Fin d)) (φ : ℕ → ℕ)
      (Ω : Opens (EuclideanSpace ℝ (Fin d))),
      StrictMono φ ∧
      IsAdmissibleConvex Ω ∧
      (∀ n, Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r₀ / 2) ⊆
        (TorsionalRigidity.mapOpens (AffineIsometryEquiv.vaddConst ℝ (-xseq n)) (Ωₙ n) :
          Set (EuclideanSpace ℝ (Fin d)))) ∧
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r₀ / 2) ⊆
        (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.closedBall 0 M ∧
      Tendsto (fun k ↦ Metric.hausdorffDist
        (closure (TorsionalRigidity.mapOpens (AffineIsometryEquiv.vaddConst ℝ (-xseq (φ k)))
          (Ωₙ (φ k)) : Set _))
        (closure (Ω : Set (EuclideanSpace ℝ (Fin d))))) atTop (𝓝 0) := by
  have hΩₙ' : ∀ n, (Ωₙ n : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧
      Bornology.IsBounded (Ωₙ n : Set (EuclideanSpace ℝ (Fin d))) ∧
      Convex ℝ (Ωₙ n : Set (EuclideanSpace ℝ (Fin d))) := fun n ↦
    (isAdmissibleConvex_iff _).1 (hΩₙ n)
  have hballs : ∀ n, ∃ x : EuclideanSpace ℝ (Fin d),
      x ∈ (Ωₙ n : Set (EuclideanSpace ℝ (Fin d))) ∧
      Metric.ball x (Convex.inradius (Ωₙ n : Set (EuclideanSpace ℝ (Fin d)))) ⊆
        (Ωₙ n : Set (EuclideanSpace ℝ (Fin d))) :=
    fun n ↦ Convex.exists_ball_subset_inradius (Ωₙ n).isOpen (hΩₙ' n).1 (hΩₙ' n).2.1
  choose xseq hx_mem hx_ball using hballs
  let Ω' : ℕ → Opens (EuclideanSpace ℝ (Fin d)) := fun n ↦
    TorsionalRigidity.mapOpens (AffineIsometryEquiv.vaddConst ℝ (-xseq n)) (Ωₙ n)
  have hΩ'_adm : ∀ n, (Ω' n : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧
      Bornology.IsBounded (Ω' n : Set (EuclideanSpace ℝ (Fin d))) ∧
      Convex ℝ (Ω' n : Set (EuclideanSpace ℝ (Fin d))) := fun n ↦
    ⟨TorsionalRigidity.nonempty_mapOpens _ (hΩₙ' n).1,
     TorsionalRigidity.isBounded_mapOpens _ (hΩₙ' n).2.1,
     TorsionalRigidity.convex_mapOpens _ (hΩₙ' n).2.2⟩
  let r₁ : ℝ := 3 * r₀ / 4
  have hr₁ : 0 < r₁ := by dsimp only [r₁]; linarith
  have hr₁_lt : r₁ < r₀ := by dsimp only [r₁]; linarith
  have hΩ'_ball : ∀ n, Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r₁ ⊆
      (Ω' n : Set (EuclideanSpace ℝ (Fin d))) := by
    intro n y hy
    dsimp only [Ω']
    change y ∈ TorsionalRigidity.mapOpens (AffineIsometryEquiv.vaddConst ℝ (-xseq n)) (Ωₙ n)
    rw [TorsionalRigidity.mem_mapOpens]
    have hsymm : (AffineIsometryEquiv.vaddConst ℝ (-xseq n)).symm y = y + xseq n := by
      simp [sub_eq_add_neg]
    rw [hsymm]
    refine hx_ball n ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    exact hy.trans_lt (lt_of_lt_of_le hr₁_lt (hr₀_le n))
  have hΩ'_ball_half : ∀ n, Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r₀ / 2) ⊆
      (Ω' n : Set (EuclideanSpace ℝ (Fin d))) := fun n y hy ↦
    hΩ'_ball n (Metric.closedBall_subset_closedBall (by dsimp only [r₁]; linarith) hy)
  have hM_nonneg : 0 ≤ M := le_trans Metric.diam_nonneg (hM_le 0)
  have hΩ'_sub : ∀ n x, x ∈ closure (Ω' n : Set (EuclideanSpace ℝ (Fin d))) → ‖x‖ ≤ M := by
    intro n x hx
    have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈
        closure (Ω' n : Set (EuclideanSpace ℝ (Fin d))) :=
      subset_closure (hΩ'_ball n (Metric.mem_closedBall_self hr₁.le))
    have hdiam : Metric.diam (closure (Ω' n : Set (EuclideanSpace ℝ (Fin d)))) ≤ M := by
      rw [Metric.diam_closure, TorsionalRigidity.coe_mapOpens,
        (AffineIsometryEquiv.vaddConst ℝ (-xseq n)).isometry.diam_image]
      exact hM_le n
    rw [← dist_zero_right x]
    exact (Metric.dist_le_diam_of_mem (hΩ'_adm n).2.1.closure hx h0).trans hdiam
  let KB : ℕ → ConvexBody (EuclideanSpace ℝ (Fin d)) := fun n ↦
    ⟨closure (Ω' n : Set (EuclideanSpace ℝ (Fin d))), (hΩ'_adm n).2.2.closure,
      (hΩ'_adm n).2.1.isCompact_closure, (hΩ'_adm n).1.closure⟩
  have hKB_sub : ∀ n x, x ∈ (KB n : Set (EuclideanSpace ℝ (Fin d))) → ‖x‖ ≤ M :=
    fun n x hx ↦ hΩ'_sub n x hx
  obtain ⟨L, φ, hφ, htend_KB⟩ := ConvexBody.blaschke_selection hM_nonneg hKB_sub
  have htend_dist : Tendsto (fun k ↦ Metric.hausdorffDist
      (KB (φ k) : Set (EuclideanSpace ℝ (Fin d))) (L : Set (EuclideanSpace ℝ (Fin d))))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend_KB δ hδ
    refine ⟨N, fun k hk ↦ ?_⟩
    have h1 := hN k hk
    rw [← ConvexBody.hausdorffDist_coe] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]
    exact h1
  have hL_ball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r₁ ⊆
      (L : Set (EuclideanSpace ℝ (Fin d))) := by
    intro y hy
    have hle : ∀ k, Metric.infDist y (L : Set (EuclideanSpace ℝ (Fin d))) ≤
        Metric.hausdorffDist (KB (φ k) : Set (EuclideanSpace ℝ (Fin d)))
          (L : Set (EuclideanSpace ℝ (Fin d))) := fun k ↦ by
      rw [show (KB (φ k) : Set (EuclideanSpace ℝ (Fin d))) =
        closure (Ω' (φ k) : Set (EuclideanSpace ℝ (Fin d))) from rfl]
      exact Metric.infDist_le_hausdorffDist_of_mem (subset_closure (hΩ'_ball (φ k) hy))
        (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hΩ'_adm (φ k)).1.closure L.nonempty
          (hΩ'_adm (φ k)).2.1.closure L.isCompact.isBounded)
    have hinf0 : Metric.infDist y (L : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
      tendsto_nhds_unique tendsto_const_nhds
        (tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0 : ℝ)))
          htend_dist (fun _ ↦ Metric.infDist_nonneg) hle)
    exact (L.isCompact.isClosed.mem_iff_infDist_zero L.nonempty).2 hinf0
  have hL_sub : (L : Set (EuclideanSpace ℝ (Fin d))) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) M := by
    intro y hy
    have hle : ∀ k, Metric.infDist y (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) M) ≤
        Metric.hausdorffDist (L : Set (EuclideanSpace ℝ (Fin d)))
          (KB (φ k) : Set (EuclideanSpace ℝ (Fin d))) := fun k ↦ by
      rw [show (KB (φ k) : Set (EuclideanSpace ℝ (Fin d))) =
        closure (Ω' (φ k) : Set (EuclideanSpace ℝ (Fin d))) from rfl]
      refine le_trans ?_ (Metric.infDist_le_hausdorffDist_of_mem hy
        (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded L.nonempty (hΩ'_adm (φ k)).1.closure
          L.isCompact.isBounded (hΩ'_adm (φ k)).2.1.closure))
      exact Metric.infDist_le_infDist_of_subset
        (fun z hz ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hΩ'_sub (φ k) z hz)
        (hΩ'_adm (φ k)).1.closure
    have htend_comm : Tendsto (fun k ↦ Metric.hausdorffDist
        (L : Set (EuclideanSpace ℝ (Fin d))) (KB (φ k) : Set (EuclideanSpace ℝ (Fin d))))
        atTop (𝓝 0) := by
      simpa only [Metric.hausdorffDist_comm] using htend_dist
    have hinf0 : Metric.infDist y (Metric.closedBall 0 M) = 0 :=
      tendsto_nhds_unique tendsto_const_nhds
        (tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0 : ℝ)))
          htend_comm (fun _ ↦ Metric.infDist_nonneg) hle)
    exact (Metric.isClosed_closedBall.mem_iff_infDist_zero
      ⟨0, Metric.mem_closedBall_self hM_nonneg⟩).2 hinf0
  let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨interior (L : Set _), isOpen_interior⟩
  have hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr₁)
      (Metric.ball_subset_closedBall.trans hL_ball))⟩
  have hΩ_adm : IsAdmissibleConvex Ω :=
    (isAdmissibleConvex_iff Ω).2
      ⟨hΩ_ne, L.isCompact.isBounded.subset interior_subset, L.convex.interior⟩
  have hcl : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) = L :=
    closure_interior_of_convex_isClosed_ball L.isCompact.isClosed L.convex hr₁ hL_ball
  have hΩ_ball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r₀ / 2) ⊆ (Ω : Set _) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    refine interior_mono hL_ball ?_
    rw [interior_closedBall 0 hr₁.ne', Metric.mem_ball, dist_zero_right]
    dsimp only [r₁]; linarith
  refine ⟨xseq, φ, Ω, hφ, hΩ_adm, hΩ'_ball_half, hΩ_ball, interior_subset.trans hL_sub, ?_⟩
  dsimp only [KB, Ω'] at htend_dist
  rw [hcl]
  exact htend_dist

private lemma exists_linearIsometryEquiv_limit {d : ℕ}
    {L : ℕ → EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)}
    {T_lim : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hT_tend : Tendsto (fun k ↦ (L k).toContinuousLinearMap) atTop (𝓝 T_lim)) :
    ∃ L_lim : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      ∀ x, L_lim x = T_lim x := by
  have hT_norm : ∀ x : EuclideanSpace ℝ (Fin d), ‖T_lim x‖ = ‖x‖ := fun x ↦ by
    have hcont : Continuous (fun T : EuclideanSpace ℝ (Fin d) →L[ℝ]
        EuclideanSpace ℝ (Fin d) ↦ ‖T x‖) :=
      (continuous_id.clm_apply continuous_const).norm
    have h_ev : Tendsto (fun k ↦ ‖(L k).toContinuousLinearMap x‖) atTop (𝓝 ‖T_lim x‖) :=
      (hcont.tendsto T_lim).comp hT_tend
    have h_const : (fun k ↦ ‖(L k).toContinuousLinearMap x‖) = fun _ ↦ ‖x‖ :=
      funext fun k ↦ (L k).norm_map x
    rw [h_const] at h_ev
    exact tendsto_nhds_unique h_ev tendsto_const_nhds
  let L_iso : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toLinearMap := T_lim.toLinearMap, norm_map' := hT_norm }
  refine ⟨L_iso.toLinearIsometryEquiv rfl, fun x ↦ ?_⟩
  exact LinearIsometry.toLinearIsometryEquiv_apply L_iso rfl x

/-- **Translated Blaschke subsequence extraction with ellipsoid container**: extends
`exists_blaschke_limit_of_bounds` when each `Ωₙ` is contained in an ellipsoid `Eₙ` with uniform
inradius lower bound `δ₀`, diameter upper bound `M_E`, and volume upper bound `V_E`, producing a
limit admissible convex domain `Ω` and a limit open ellipsoid `E_lim` with `Ω ≤ E_lim` and
`volume.real E_lim ≤ V_E`. -/
theorem exists_blaschke_ellipsoid_limit {d : ℕ} [NeZero d]
    {Ωₙ Eₙ : ℕ → Opens (EuclideanSpace ℝ (Fin d))}
    (hΩₙ : ∀ n, IsAdmissibleConvex (Ωₙ n))
    (hEₙ : ∀ n, IsOpenEllipsoid (Eₙ n))
    (hΩE : ∀ n, Ωₙ n ≤ Eₙ n)
    {r₀ M δ₀ M_E V_E : ℝ} (hr₀ : 0 < r₀)
    (hr₀_le : ∀ n, r₀ ≤ Convex.inradius (Ωₙ n : Set (EuclideanSpace ℝ (Fin d))))
    (hM_le : ∀ n, Metric.diam (Ωₙ n : Set (EuclideanSpace ℝ (Fin d))) ≤ M)
    (hδ₀ : 0 < δ₀)
    (hδ₀_le : ∀ n, δ₀ ≤ Convex.inradius (Eₙ n : Set (EuclideanSpace ℝ (Fin d))))
    (hME_le : ∀ n, Metric.diam (Eₙ n : Set (EuclideanSpace ℝ (Fin d))) ≤ M_E)
    (hvol_E : ∀ n, volume.real (Eₙ n : Set (EuclideanSpace ℝ (Fin d))) ≤ V_E) :
    ∃ (xseq : ℕ → EuclideanSpace ℝ (Fin d)) (ψ : ℕ → ℕ)
      (Ω E_lim : Opens (EuclideanSpace ℝ (Fin d))),
      StrictMono ψ ∧
      IsAdmissibleConvex Ω ∧
      IsOpenEllipsoid E_lim ∧
      Ω ≤ E_lim ∧
      volume.real (E_lim : Set (EuclideanSpace ℝ (Fin d))) ≤ V_E ∧
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r₀ / 2) ⊆
        (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      Tendsto (fun k ↦ Metric.hausdorffDist
        (closure (TorsionalRigidity.mapOpens (AffineIsometryEquiv.vaddConst ℝ (-xseq (ψ k)))
          (Ωₙ (ψ k)) : Set _))
        (closure (Ω : Set (EuclideanSpace ℝ (Fin d))))) atTop (𝓝 0) := by
  have hΩₙ' : ∀ n, (Ωₙ n : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧
      Bornology.IsBounded (Ωₙ n : Set (EuclideanSpace ℝ (Fin d))) ∧
      Convex ℝ (Ωₙ n : Set (EuclideanSpace ℝ (Fin d))) := fun n ↦
    (isAdmissibleConvex_iff _).1 (hΩₙ n)
  obtain ⟨xseq, φ, Ω, hφ, hΩ_adm, hΩ'_ball, hΩ_ball, -, htend_Ω⟩ :=
    exists_blaschke_limit_of_bounds hΩₙ hr₀ hr₀_le hM_le
  obtain ⟨hΩ_ne, hΩ_bdd, hΩ_conv⟩ := (isAdmissibleConvex_iff Ω).1 hΩ_adm
  have hE_data : ∀ k, ∃ (g₀ : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
      (a₀ : Fin d → ℝ), (∀ i, 0 < a₀ i) ∧
      Eₙ (φ k) = TorsionalRigidity.mapOpens g₀ (TorsionalRigidity.openEllipsoidOpen a₀) :=
    fun k ↦ (isOpenEllipsoid_iff _).1 (hEₙ (φ k))
  choose g₀ a₀ ha₀ hE_eq using hE_data
  let g₁ : ℕ → EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun k ↦ (g₀ k).trans (AffineIsometryEquiv.vaddConst ℝ (-xseq (φ k)))
  let v : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ g₁ k 0
  let L : ℕ → EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun k ↦ (g₁ k).linearIsometryEquiv
  have hg₁_apply : ∀ k y, g₁ k y = L k y + v k := fun k y ↦ by
    have hmap := (g₁ k).toAffineIsometry.map_vadd 0 y
    simp only [vadd_eq_add, add_zero] at hmap
    change g₁ k y = L k y + v k at hmap
    exact hmap
  have ha₀_lo : ∀ k i, δ₀ ≤ a₀ k i := fun k i ↦ by
    have hinr : Convex.inradius (Eₙ (φ k) : Set (EuclideanSpace ℝ (Fin d))) =
        Finset.univ.inf' Finset.univ_nonempty (a₀ k) := by
      rw [hE_eq k, TorsionalRigidity.coe_mapOpens,
        Convex.inradius_image_of_isometry (g₀ k).isometry (g₀ k).bijective,
        TorsionalRigidity.coe_openEllipsoidOpen, Convex.inradius_openEllipsoid (ha₀ k)]
    have h1 := hδ₀_le (φ k)
    rw [hinr] at h1
    exact h1.trans (Finset.inf'_le (a₀ k) (Finset.mem_univ i))
  have ha₀_hi : ∀ k i, a₀ k i ≤ M_E / 2 := fun k i ↦ by
    have hdiam : Metric.diam (Eₙ (φ k) : Set (EuclideanSpace ℝ (Fin d))) =
        2 * Finset.univ.sup' Finset.univ_nonempty (a₀ k) := by
      rw [hE_eq k, TorsionalRigidity.coe_mapOpens, (g₀ k).isometry.diam_image,
        TorsionalRigidity.coe_openEllipsoidOpen, Convex.diam_openEllipsoid (ha₀ k)]
    have h1 := hME_le (φ k)
    rw [hdiam] at h1
    have hsup := Finset.le_sup' (a₀ k) (Finset.mem_univ i)
    linarith
  have hME_nn : 0 ≤ M_E := le_trans Metric.diam_nonneg (hME_le 0)
  let E' : ℕ → Opens (EuclideanSpace ℝ (Fin d)) := fun k ↦
    TorsionalRigidity.mapOpens (g₁ k) (TorsionalRigidity.openEllipsoidOpen (a₀ k))
  have hE'_eq : ∀ k, E' k = TorsionalRigidity.mapOpens
      (AffineIsometryEquiv.vaddConst ℝ (-xseq (φ k))) (Eₙ (φ k)) := by
    intro k
    ext y
    simp only [E', hE_eq k, SetLike.mem_coe, TorsionalRigidity.mem_mapOpens, g₁]
    rfl
  have hv_norm : ∀ k, ‖v k‖ ≤ M_E := fun k ↦ by
    have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ (E' k : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [hE'_eq k]
      change (0 : EuclideanSpace ℝ (Fin d)) ∈
        TorsionalRigidity.mapOpens (AffineIsometryEquiv.vaddConst ℝ (-xseq (φ k))) (Eₙ (φ k))
      rw [TorsionalRigidity.mem_mapOpens]
      exact hΩE (φ k) (by
        have h0' := hΩ'_ball (φ k) (Metric.mem_closedBall_self (half_pos hr₀).le)
        change (0 : EuclideanSpace ℝ (Fin d)) ∈
          TorsionalRigidity.mapOpens (AffineIsometryEquiv.vaddConst ℝ (-xseq (φ k)))
            (Ωₙ (φ k)) at h0'
        rwa [TorsionalRigidity.mem_mapOpens] at h0')
    have hvk_mem : v k ∈ (E' k : Set (EuclideanSpace ℝ (Fin d))) := by
      dsimp only [E']
      change v k ∈ TorsionalRigidity.mapOpens (g₁ k) (TorsionalRigidity.openEllipsoidOpen (a₀ k))
      rw [TorsionalRigidity.mem_mapOpens]
      have h0e : (0 : EuclideanSpace ℝ (Fin d)) ∈ TorsionalRigidity.openEllipsoidOpen (a₀ k) := by
        simp [TorsionalRigidity.mem_openEllipsoidOpen]
      simpa only [v, AffineIsometryEquiv.symm_apply_apply] using h0e
    have hbdd_Ek : Bornology.IsBounded (E' k : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [hE'_eq k]
      exact TorsionalRigidity.isBounded_mapOpens _
        ((isAdmissibleConvex_iff _).1 (hEₙ (φ k)).isAdmissibleConvex).2.1
    have hdiam_Ek : Metric.diam (E' k : Set (EuclideanSpace ℝ (Fin d))) ≤ M_E := by
      rw [hE'_eq k, TorsionalRigidity.coe_mapOpens,
        (AffineIsometryEquiv.vaddConst ℝ (-xseq (φ k))).isometry.diam_image]
      exact hME_le (φ k)
    rw [← dist_zero_right (v k)]
    exact (Metric.dist_le_diam_of_mem hbdd_Ek hvk_mem h0_mem).trans hdiam_Ek
  let S₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 M_E
  let S₂ : Set (Fin d → ℝ) := Set.univ.pi fun _ ↦ Set.Icc δ₀ (M_E / 2)
  let S₃ : Set (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
  have hS_comp : IsCompact (S₁ ×ˢ (S₂ ×ˢ S₃)) :=
    (isCompact_closedBall 0 M_E).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_closedBall 0 1))
  let p : ℕ → EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ×
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun k ↦ (v k, a₀ k, (L k).toContinuousLinearMap)
  have hp_mem : ∀ k, p k ∈ S₁ ×ˢ (S₂ ×ˢ S₃) := fun k ↦ by
    refine ⟨?_, ?_, ?_⟩
    · simpa [S₁, Metric.mem_closedBall, dist_zero_right] using hv_norm k
    · exact fun i _ ↦ ⟨ha₀_lo k i, ha₀_hi k i⟩
    · dsimp only [p, S₃]
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  obtain ⟨⟨v_lim, a_lim, T_lim⟩, hmem_lim, η, hη, htend_p⟩ := hS_comp.tendsto_subseq hp_mem
  have hv_tend : Tendsto (fun k ↦ v (η k)) atTop (𝓝 v_lim) :=
    (continuous_fst.tendsto _).comp htend_p
  have ha_tend : Tendsto (fun k ↦ a₀ (η k)) atTop (𝓝 a_lim) :=
    (continuous_fst.comp continuous_snd |>.tendsto _).comp htend_p
  have hT_tend : Tendsto (fun k ↦ (L (η k)).toContinuousLinearMap) atTop (𝓝 T_lim) :=
    (continuous_snd.comp continuous_snd |>.tendsto _).comp htend_p
  have ha_pos : ∀ i, 0 < a_lim i := fun i ↦ lt_of_lt_of_le hδ₀ (hmem_lim.2.1 i trivial).1
  obtain ⟨L_lim, hL_lim⟩ := exists_linearIsometryEquiv_limit (L := fun k ↦ L (η k)) hT_tend
  let g_lim : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d) :=
    L_lim.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ v_lim)
  let E_lim : Opens (EuclideanSpace ℝ (Fin d)) :=
    TorsionalRigidity.mapOpens g_lim (TorsionalRigidity.openEllipsoidOpen a_lim)
  let ψ : ℕ → ℕ := φ ∘ η
  have hψ : StrictMono ψ := hφ.comp hη
  have hElim_ell : IsOpenEllipsoid E_lim := (isOpenEllipsoid_iff _).2 ⟨g_lim, a_lim, ha_pos, rfl⟩
  have hvol_Elim : volume.real (E_lim : Set (EuclideanSpace ℝ (Fin d))) ≤ V_E := by
    have heq_lim : volume.real (E_lim : Set (EuclideanSpace ℝ (Fin d))) =
        (∏ i, a_lim i) * omega d := by
      rw [TorsionalRigidity.volume_real_mapOpens,
        TorsionalRigidity.volume_real_openEllipsoidOpen ha_pos, omega_def]
    have heq_seq : ∀ k, volume.real (Eₙ (ψ k) : Set (EuclideanSpace ℝ (Fin d))) =
        (∏ i, a₀ (η k) i) * omega d := fun k ↦ by
      dsimp only [ψ, Function.comp_apply]
      rw [hE_eq (η k), TorsionalRigidity.volume_real_mapOpens,
        TorsionalRigidity.volume_real_openEllipsoidOpen (ha₀ (η k)), omega_def]
    have htend_prod_s : ∀ s : Finset (Fin d),
        Tendsto (fun k ↦ ∏ i ∈ s, a₀ (η k) i) atTop (𝓝 (∏ i ∈ s, a_lim i)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact tendsto_const_nhds
      | @insert a s has ih =>
        have hai : Tendsto (fun k ↦ a₀ (η k) a) atTop (𝓝 (a_lim a)) :=
          (continuous_apply a |>.tendsto a_lim).comp ha_tend
        simpa only [Finset.prod_insert has] using hai.mul ih
    have htend_vol : Tendsto (fun k ↦ volume.real (Eₙ (ψ k) : Set (EuclideanSpace ℝ (Fin d)))) atTop
        (𝓝 (volume.real (E_lim : Set (EuclideanSpace ℝ (Fin d))))) := by
      simp_rw [heq_seq, heq_lim]
      exact (htend_prod_s Finset.univ).mul_const _
    exact le_of_tendsto htend_vol (Eventually.of_forall fun k ↦ hvol_E (ψ k))
  have hΩ_sub_Elim : Ω ≤ E_lim := by
    have hcl_sub : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
        g_lim '' Convex.closedEllipsoid a_lim := by
      intro y hy
      let Ω'k : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦
        closure (TorsionalRigidity.mapOpens (AffineIsometryEquiv.vaddConst ℝ (-xseq (ψ k)))
          (Ωₙ (ψ k)) : Set _)
      have hK_comp : ∀ k, IsCompact (Ω'k k) := fun k ↦
        (TorsionalRigidity.isBounded_mapOpens _ (hΩₙ' (ψ k)).2.1).isCompact_closure
      have hK_ne : ∀ k, (Ω'k k).Nonempty := fun k ↦
        (TorsionalRigidity.nonempty_mapOpens _ (hΩₙ' (ψ k)).1).closure
      have hy_ex : ∀ k, ∃ z ∈ Ω'k k, ∀ w ∈ Ω'k k, dist y z ≤ dist y w := fun k ↦
        (hK_comp k).exists_isMinOn (hK_ne k) (continuous_const.dist continuous_id).continuousOn
      choose yseq hyseq_mem hyseq_min using hy_ex
      have hyseq_tend : Tendsto yseq atTop (𝓝 y) := by
        have hdist_le : ∀ k, dist y (yseq k) ≤ Metric.hausdorffDist (closure (Ω : Set _)) (Ω'k k) :=
          fun k ↦ by
          have hinf_eq : dist y (yseq k) = Metric.infDist y (Ω'k k) := by
            refine le_antisymm ?_ (Metric.infDist_le_dist_of_mem (hyseq_mem k))
            exact (Metric.le_infDist (hK_ne k)).2 fun w hw ↦ hyseq_min k w hw
          rw [hinf_eq]
          exact Metric.infDist_le_hausdorffDist_of_mem hy
            (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hΩ_ne.closure (hK_ne k)
              hΩ_bdd.closure (hK_comp k).isBounded)
        have htend_hd : Tendsto (fun k ↦ Metric.hausdorffDist (closure (Ω : Set _)) (Ω'k k))
            atTop (𝓝 0) := by
          have hc := htend_Ω.comp hη.tendsto_atTop
          simpa only [Metric.hausdorffDist_comm, Ω'k, ψ, Function.comp_def] using hc
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend_hd ε hε
        refine ⟨N, fun k hk ↦ ?_⟩
        rw [dist_comm]
        have h1 := hN k hk
        rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg] at h1
        exact (hdist_le k).trans_lt h1
      let zseq : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ (L (η k)).symm (yseq k - v (η k))
      have hzseq_mem : ∀ k, zseq k ∈ Convex.closedEllipsoid (a₀ (η k)) := fun k ↦ by
        have hy_E : yseq k ∈ closure (E' (η k) : Set _) := by
          refine closure_mono ?_ (hyseq_mem k)
          rw [hE'_eq (η k)]
          intro w hw
          change w ∈ TorsionalRigidity.mapOpens _ _ at hw ⊢
          rw [TorsionalRigidity.mem_mapOpens] at hw ⊢
          exact hΩE (ψ k) hw
        have hcl_E : closure (E' (η k) : Set _) =
            g₁ (η k) '' Convex.closedEllipsoid (a₀ (η k)) := by
          dsimp only [E']
          rw [TorsionalRigidity.coe_mapOpens]
          change closure ((g₁ (η k)).toHomeomorph '' _) = (g₁ (η k)).toHomeomorph '' _
          rw [← (g₁ (η k)).toHomeomorph.image_closure, TorsionalRigidity.coe_openEllipsoidOpen,
            Convex.closure_openEllipsoid (ha₀ (η k))]
        rw [hcl_E] at hy_E
        obtain ⟨z, hz, hgz⟩ := hy_E
        rw [hg₁_apply] at hgz
        have hz_eq : z = zseq k := by
          simp only [zseq, ← hgz, add_sub_cancel_right, LinearIsometryEquiv.symm_apply_apply]
        rwa [← hz_eq]
      have hzseq_tend : Tendsto zseq atTop (𝓝 (L_lim.symm (y - v_lim))) := by
        let w : EuclideanSpace ℝ (Fin d) := L_lim.symm (y - v_lim)
        have hw_eq : L_lim w = y - v_lim := L_lim.apply_symm_apply _
        have ht1 : Tendsto (fun k ↦ ‖(yseq k - v (η k)) - (y - v_lim)‖) atTop (𝓝 0) := by
          have hsub : Tendsto (fun k ↦ (yseq k - v (η k)) - (y - v_lim)) atTop (𝓝 0) := by
            simpa only [sub_self] using (hyseq_tend.sub hv_tend).sub_const (y - v_lim)
          simpa only [norm_zero] using hsub.norm
        have ht2 : Tendsto (fun k ↦ ‖L_lim w - L (η k) w‖) atTop (𝓝 0) := by
          have hLw : Tendsto (fun k ↦ L (η k) w) atTop (𝓝 (L_lim w)) := by
            have hT_w : Tendsto (fun k ↦ (L (η k)).toContinuousLinearMap w) atTop (𝓝 (T_lim w)) :=
              ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) w).continuous.tendsto
                T_lim).comp hT_tend
            rw [hL_lim w]
            exact hT_w
          simpa only [sub_self, norm_zero] using ((tendsto_const_nhds (x := L_lim w)).sub hLw).norm
        have ht_sum : Tendsto (fun k ↦ ‖(yseq k - v (η k)) - (y - v_lim)‖ + ‖L_lim w - L (η k) w‖)
            atTop (𝓝 0) := by simpa only [add_zero] using ht1.add ht2
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_sum
          (fun _ ↦ norm_nonneg _) fun k ↦ ?_
        have hdiff : zseq k - w =
            (L (η k)).symm ((yseq k - v (η k)) - L (η k) w) := by
          simp only [zseq, map_sub, LinearIsometryEquiv.symm_apply_apply]
        rw [hdiff, (L (η k)).symm.norm_map]
        calc ‖(yseq k - v (η k)) - L (η k) w‖
            = ‖((yseq k - v (η k)) - L_lim w) + (L_lim w - L (η k) w)‖ := by
                congr 1; abel
          _ ≤ ‖(yseq k - v (η k)) - L_lim w‖ + ‖L_lim w - L (η k) w‖ := norm_add_le _ _
          _ = ‖(yseq k - v (η k)) - (y - v_lim)‖ + ‖L_lim w - L (η k) w‖ := by rw [hw_eq]
      have hterm_tend : ∀ i : Fin d,
          Tendsto (fun k ↦ (zseq k i / a₀ (η k) i) ^ 2) atTop
            (𝓝 (((L_lim.symm (y - v_lim)) i / a_lim i) ^ 2)) := fun i ↦ by
        have hzi : Tendsto (fun k ↦ zseq k i) atTop (𝓝 ((L_lim.symm (y - v_lim)) i)) :=
          ((EuclideanSpace.proj i).continuous.tendsto _).comp hzseq_tend
        have hai : Tendsto (fun k ↦ a₀ (η k) i) atTop (𝓝 (a_lim i)) :=
          (continuous_apply i |>.tendsto _).comp ha_tend
        exact (hzi.div hai (ha_pos i).ne').pow 2
      have hsum_tend_s : ∀ s : Finset (Fin d),
          Tendsto (fun k ↦ ∑ i ∈ s, (zseq k i / a₀ (η k) i) ^ 2) atTop
            (𝓝 (∑ i ∈ s, ((L_lim.symm (y - v_lim)) i / a_lim i) ^ 2)) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
        | @insert a s has ih =>
          simpa only [Finset.sum_insert has] using (hterm_tend a).add ih
      have hsum_tend := hsum_tend_s Finset.univ
      have hsum_le : ∑ i : Fin d, ((L_lim.symm (y - v_lim)) i / a_lim i) ^ 2 ≤ 1 :=
        le_of_tendsto hsum_tend (Eventually.of_forall fun k ↦
          (Convex.mem_closedEllipsoid.1 (hzseq_mem k)))
      refine ⟨L_lim.symm (y - v_lim), Convex.mem_closedEllipsoid.2 hsum_le, ?_⟩
      dsimp only [g_lim]
      rw [AffineIsometryEquiv.coe_trans, Function.comp_apply,
        LinearIsometryEquiv.coe_toAffineIsometryEquiv, L_lim.apply_symm_apply,
        AffineIsometryEquiv.coe_vaddConst]
      dsimp only
      rw [vadd_eq_add, sub_add_cancel]
    have hinter : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
        g_lim '' Convex.openEllipsoid a_lim := by
      have h1 := interior_mono hcl_sub
      rw [Convex.interior_closure_eq_of_isOpen_convex Ω.isOpen hΩ_conv] at h1
      change (Ω : Set _) ⊆ interior (g_lim.toHomeomorph '' Convex.closedEllipsoid a_lim) at h1
      rw [← g_lim.toHomeomorph.image_interior, Convex.interior_closedEllipsoid ha_pos] at h1
      exact h1
    intro x hx
    change x ∈ TorsionalRigidity.mapOpens g_lim (TorsionalRigidity.openEllipsoidOpen a_lim)
    rw [TorsionalRigidity.mem_mapOpens, TorsionalRigidity.mem_openEllipsoidOpen]
    obtain ⟨z, hz, hgz⟩ := hinter hx
    rw [← Convex.mem_openEllipsoid, ← hgz, g_lim.symm_apply_apply]
    exact hz
  refine ⟨xseq, ψ, Ω, E_lim, hψ, hΩ_adm, hElim_ell, hΩ_sub_Elim, hvol_Elim, hΩ_ball, ?_⟩
  exact htend_Ω.comp hη.tendsto_atTop

end

end

end Papers.arxiv_2109_04915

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

public import Papers.arxiv_2109_04915.Section4.Theorem8Aspect

import PaperLib.Analysis.BoundedVariation.PlanarHullPerimeter
import Mathlib.Topology.Order.IsLUB
import TauCeti.Analysis.BoundedVariation.Convex

/-!
# Section 4, Part 5: Existence, Convexification, and Repairs for Theorem 7 (`arXiv:2109.04915v2`)

Formalizes Theorem 7(iii) (``, `the8_iii_aspect_ratio_of_isMax`, `the8_iii`, `(e95)`),
Theorem 7(iv) (`the8_iv_sSup_eq`, `the8_iv_existence`, `(e96)`), the sharp repairs for
Theorem 7(iv) (`the8_iv_convex_maximizer_repair`, `the8_iv_hull_maximizer_repair`), the
counterexample to the second sentence of Theorem 7(iv) (`the8_iv_second_sentence_disproof`,
`main.tex:788-793`), and the counterexample to the intermediate ratio claim at
`main.tex:833-835` (`main_tex_line_833_disproof`).
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace Pointwise RealInnerProductSpace
  Topology

namespace Papers.arxiv_2109_04915

public section

noncomputable section

private lemma volume_real_pos_of_admissible {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsAdmissibleConvex Ω) :
    0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨hne, hbdd, _⟩ := (isAdmissibleConvex_iff Ω).1 hΩ
  rw [measureReal_def]
  exact ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hbdd.measure_lt_top.ne

private lemma perim_convex_pos {d : ℕ} (hd : 2 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsAdmissibleConvex Ω) :
    0 < perim (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨hne, hbdd, hconv⟩ := (isAdmissibleConvex_iff Ω).1 hΩ
  have hfin : TauCeti.perimeter volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ∞ :=
    (Convex.perimeter_lt_top hconv hbdd).ne
  have hiso := perim_isoperimetric hbdd hne hfin
  have hvol_pos := volume_real_pos_of_admissible hΩ
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  exact lt_of_lt_of_le (mul_pos (mul_pos hd_pos (Real.rpow_pos_of_pos (omega_pos d) _))
    (Real.rpow_pos_of_pos hvol_pos _)) hiso

/-! ### 1. Theorem 7(iii) (``): Convex Maximizer for `H_α` (`0 ≤ α < 3 / 2`) -/

/-- **Theorem 7(iii) (``), aspect-ratio bound for any maximizer (`(e95)`)**: if
`0 ≤ α < 3 / 2` and `Ωα` maximizes `H_α` among admissible convex planar sets, then
`diam(Ωα) / r(Ωα)` satisfies `(e95)`. -/
theorem the8_iii_aspect_ratio_of_isMax {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 3 / 2)
    {Ωα : Opens (EuclideanSpace ℝ (Fin 2))} (hΩα : IsAdmissibleConvex Ωα)
    (hmax : ∀ Ω : Opens (EuclideanSpace ℝ (Fin 2)),
      IsAdmissibleConvex Ω → H_alpha α Ω ≤ H_alpha α Ωα) :
    Metric.diam (Ωα : Set (EuclideanSpace ℝ (Fin 2))) /
        Convex.inradius (Ωα : Set (EuclideanSpace ℝ (Fin 2))) ≤
      (2 : ℝ) ^ ((3 + 2 * α) / (3 - 2 * α)) * Real.pi ^ 2 :=
  the8_iii_aspect_bound hα0 hα hΩα
    (hmax (TauCeti.PDE.ballOpen 0 1) ((isBall_iff _).2 ⟨0, 1, zero_lt_one, rfl⟩).isAdmissibleConvex)

/-- **Theorem 7(iii) (``, `(e95)` and existence)**: if `0 ≤ α < 3 / 2`, then `H_α`
attains its supremum over nonempty open bounded convex planar sets at an admissible convex
maximizer `Ωα` satisfying `(e95)`. -/
theorem the8_iii {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 3 / 2) :
    ∃ Ωα : Opens (EuclideanSpace ℝ (Fin 2)),
      IsAdmissibleConvex Ωα ∧
      H_alpha α Ωα =
        sSup {x : ℝ | ∃ Ω : Opens (EuclideanSpace ℝ (Fin 2)),
          IsAdmissibleConvex Ω ∧ H_alpha α Ω = x} ∧
      (∀ Ω : Opens (EuclideanSpace ℝ (Fin 2)),
        IsAdmissibleConvex Ω → H_alpha α Ω ≤ H_alpha α Ωα) ∧
      Metric.diam (Ωα : Set (EuclideanSpace ℝ (Fin 2))) /
        Convex.inradius (Ωα : Set (EuclideanSpace ℝ (Fin 2))) ≤
          (2 : ℝ) ^ ((3 + 2 * α) / (3 - 2 * α)) * Real.pi ^ 2 := by
  let B₁ : Opens (EuclideanSpace ℝ (Fin 2)) := TauCeti.PDE.ballOpen 0 1
  have hB₁_adm : IsAdmissibleConvex B₁ :=
    ((isBall_iff _).2 ⟨0, 1, zero_lt_one, rfl⟩).isAdmissibleConvex
  let S : Set ℝ :=
    {x : ℝ | ∃ Ω : Opens (EuclideanSpace ℝ (Fin 2)), IsAdmissibleConvex Ω ∧ H_alpha α Ω = x}
  have hS_ne : S.Nonempty := ⟨H_alpha α B₁, B₁, hB₁_adm, rfl⟩
  have hS_bdd : BddAbove S := ⟨(2 : ℝ) ^ (2 * α) * Real.pi ^ (3 - 2 * α) * H_alpha α B₁,
    fun _ ⟨Ω, hΩ, heq⟩ ↦ heq ▸ the8_ii_convex_le hα0 hα.le hΩ⟩
  have hsup_ge : H_alpha α B₁ ≤ sSup S := le_csSup hS_bdd ⟨B₁, hB₁_adm, rfl⟩
  let M : ℝ := (2 : ℝ) ^ ((3 + 2 * α) / (3 - 2 * α)) * Real.pi ^ 2
  rcases eq_or_lt_of_le hsup_ge with h_eq | h_lt
  · refine ⟨B₁, hB₁_adm, h_eq, fun Ω hΩ ↦ ?_, ?_⟩
    · rw [h_eq]; exact le_csSup hS_bdd ⟨Ω, hΩ, rfl⟩
    · exact the8_iii_aspect_ratio_of_isMax hα0 hα hB₁_adm fun Ω hΩ ↦
        by rw [h_eq]; exact le_csSup hS_bdd ⟨Ω, hΩ, rfl⟩
  · obtain ⟨u, -, hu_tend, hu_mem⟩ := exists_seq_tendsto_sSup hS_ne hS_bdd
    have h_ev : ∃ N : ℕ, ∀ n ≥ N, H_alpha α B₁ < u n := by
      have hnhd := Metric.tendsto_atTop.1 hu_tend ((sSup S - H_alpha α B₁) / 2) (by linarith)
      obtain ⟨N, hN⟩ := hnhd
      refine ⟨N, fun n hn ↦ ?_⟩
      have h1 := hN n hn
      rw [Real.dist_eq, abs_lt] at h1
      linarith
    obtain ⟨N, hN⟩ := h_ev
    have hu_mem' : ∀ n, ∃ Ω : Opens (EuclideanSpace ℝ (Fin 2)),
        IsAdmissibleConvex Ω ∧ H_alpha α Ω = u (n + N) := fun n ↦ hu_mem (n + N)
    choose Ωₙ hΩₙ_adm hΩₙ_eq using hu_mem'
    have hΩₙ_ge : ∀ n, H_alpha α B₁ ≤ H_alpha α (Ωₙ n) := fun n ↦ by
      rw [hΩₙ_eq n]; exact (hN (n + N) (Nat.le_add_left N n)).le
    let t : ℕ → ℝ := fun n ↦ (Convex.inradius (Ωₙ n : Set (EuclideanSpace ℝ (Fin 2))))⁻¹
    have ht_pos : ∀ n, 0 < t n := fun n ↦ by
      obtain ⟨hne, hbdd, _⟩ := (isAdmissibleConvex_iff _).1 (hΩₙ_adm n)
      exact inv_pos.2 (Convex.inradius_pos_of_isOpen (Ωₙ n).isOpen hne hbdd)
    let Ωs : ℕ → Opens (EuclideanSpace ℝ (Fin 2)) := fun n ↦ scaleOpens (t n) (Ωₙ n)
    have hΩs_adm : ∀ n, IsAdmissibleConvex (Ωs n) := fun n ↦ by
      obtain ⟨hne, hbdd, hconv⟩ := (isAdmissibleConvex_iff _).1 (hΩₙ_adm n)
      exact (isAdmissibleConvex_iff _).2 ⟨nonempty_scaleOpens (ht_pos n) hne,
        isBounded_scaleOpens (ht_pos n) hbdd, convex_scaleOpens (ht_pos n) hconv⟩
    have hΩs_inr : ∀ n, 1 ≤ Convex.inradius (Ωs n : Set (EuclideanSpace ℝ (Fin 2))) := fun n ↦ by
      obtain ⟨hne, hbdd, _⟩ := (isAdmissibleConvex_iff _).1 (hΩₙ_adm n)
      have hr := Convex.inradius_pos_of_isOpen (Ωₙ n).isOpen hne hbdd
      dsimp only [Ωs, t]
      rw [coe_scaleOpens (ht_pos n), Set.image_smul, Convex.inradius_smul (ht_pos n),
        inv_mul_cancel₀ hr.ne']
    have hΩs_diam : ∀ n, Metric.diam (Ωs n : Set (EuclideanSpace ℝ (Fin 2))) ≤ M := fun n ↦ by
      obtain ⟨hne, hbdd, _⟩ := (isAdmissibleConvex_iff _).1 (hΩₙ_adm n)
      have hr := Convex.inradius_pos_of_isOpen (Ωₙ n).isOpen hne hbdd
      dsimp only [Ωs, t]
      rw [diam_scaleOpens (ht_pos n), inv_mul_eq_div]
      exact the8_iii_aspect_bound hα0 hα (hΩₙ_adm n) (hΩₙ_ge n)
    obtain ⟨xseq, φ, Ω, hφ, hΩ_adm, _, hΩ_ball, _, htend_Ω⟩ :=
      exists_blaschke_limit_of_bounds hΩs_adm (r₀ := 1) (M := M) zero_lt_one hΩs_inr hΩs_diam
    obtain ⟨hΩ_ne, hΩ_bdd, hΩ_conv⟩ := (isAdmissibleConvex_iff Ω).1 hΩ_adm
    let Ω' : ℕ → Opens (EuclideanSpace ℝ (Fin 2)) := fun k ↦
      TorsionalRigidity.mapOpens (AffineIsometryEquiv.vaddConst ℝ (-xseq (φ k))) (Ωs (φ k))
    have hΩ'_adm : ∀ k, IsAdmissibleConvex (Ω' k) := fun k ↦ by
      obtain ⟨hk_ne, hk_bdd, hk_conv⟩ := (isAdmissibleConvex_iff _).1 (hΩs_adm (φ k))
      exact (isAdmissibleConvex_iff _).2
        ⟨TorsionalRigidity.nonempty_mapOpens _ hk_ne,
         TorsionalRigidity.isBounded_mapOpens _ hk_bdd,
         TorsionalRigidity.convex_mapOpens _ hk_conv⟩
    have hcl_ball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ((1 : ℝ) / 2) ⊆
        closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) := hΩ_ball.trans subset_closure
    have hcont := tendsto_functionals_of_tendsto_hausdorffDist_convex
      hΩ_bdd.isCompact_closure hΩ_conv.closure (by norm_num) hcl_ball hΩ'_adm htend_Ω
    have hΩ_eq : Ω =
        ⟨interior (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))), isOpen_interior⟩ := by
      ext y
      simp only [Convex.interior_closure_eq_of_isOpen_convex Ω.isOpen hΩ_conv]
      rfl
    rcases hcont with ⟨_, _, hvol_t, hT_t, _, hcap_t, hper_t, _, _⟩
    have hvol_pos := volume_real_pos_of_admissible hΩ_adm
    have hper_pos := perim_convex_pos (by omega) hΩ_adm
    have hH_tend : Tendsto (fun k ↦ H_alpha α (Ω' k)) atTop (𝓝 (H_alpha α Ω)) := by
      rw [← hΩ_eq] at hvol_t hT_t hper_t
      have hcap2 := hcap_t rfl
      rw [← hΩ_eq] at hcap2
      simp_rw [H_alpha_def]
      refine (hT_t.sqrt.mul hcap2).div ((hvol_t.rpow_const (Or.inl hvol_pos.ne')).mul
        (hper_t.rpow_const (Or.inl hper_pos.ne'))) ?_
      exact mul_ne_zero (Real.rpow_pos_of_pos hvol_pos _).ne'
        (Real.rpow_pos_of_pos hper_pos _).ne'
    have hH_const : (fun k ↦ H_alpha α (Ω' k)) = fun k ↦ u (φ k + N) := by
      ext k
      have hbdd_k : Bornology.IsBounded (Ωs (φ k) : Set (EuclideanSpace ℝ (Fin 2))) :=
        ((isAdmissibleConvex_iff _).1 (hΩs_adm (φ k))).2.1
      have hconv_k : Convex ℝ (Ωs (φ k) : Set (EuclideanSpace ℝ (Fin 2))) :=
        ((isAdmissibleConvex_iff _).1 (hΩs_adm (φ k))).2.2
      have hbdd_orig : Bornology.IsBounded (Ωₙ (φ k) : Set (EuclideanSpace ℝ (Fin 2))) :=
        ((isAdmissibleConvex_iff _).1 (hΩₙ_adm (φ k))).2.1
      rw [H_alpha_convex_mapOpens α _ hbdd_k hconv_k,
        H_alpha_scaleOpens α (ht_pos (φ k)) hbdd_orig, hΩₙ_eq (φ k)]
    have hH_tend' : Tendsto (fun k ↦ u (φ k + N)) atTop (𝓝 (H_alpha α Ω)) := by
      rwa [← hH_const]
    have hu_sub : Tendsto (fun k ↦ u (φ k + N)) atTop (𝓝 (sSup S)) :=
      hu_tend.comp (Filter.tendsto_atTop.2 fun m ↦
        (Filter.tendsto_atTop.1 hφ.tendsto_atTop m).mono fun k hk ↦
          Nat.le_trans hk (Nat.le_add_right _ _))
    have hH_eq : H_alpha α Ω = sSup S := tendsto_nhds_unique hH_tend' hu_sub
    have hmax : ∀ Ω₀ : Opens (EuclideanSpace ℝ (Fin 2)),
        IsAdmissibleConvex Ω₀ → H_alpha α Ω₀ ≤ H_alpha α Ω := fun Ω₀ hΩ₀ ↦ by
      rw [hH_eq]; exact le_csSup hS_bdd ⟨Ω₀, hΩ₀, rfl⟩
    exact ⟨Ω, hΩ_adm, hH_eq, hmax, the8_iii_aspect_ratio_of_isMax hα0 hα hΩ_adm hmax⟩

/-! ### 2. Theorem 7(iv) (``): Planar Supremum, Repairs, and Counterexamples -/

private lemma hull_admissible_and_H0_le
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hvol_pos : 0 < volume (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hvol_lt : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) < ∞)
    (hper_lt : TauCeti.perimeter volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin 2))) < ∞) :
    let Ωstar : Opens (EuclideanSpace ℝ (Fin 2)) :=
      ⟨interior (convexHull ℝ (Ω : Set (EuclideanSpace ℝ (Fin 2)))), isOpen_interior⟩
    IsAdmissibleConvex Ωstar ∧ H_alpha 0 Ω ≤ H_alpha 0 Ωstar := by
  let Ωstar : Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨interior (convexHull ℝ (Ω : Set (EuclideanSpace ℝ (Fin 2)))), isOpen_interior⟩
  have hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.1 hemp, measure_empty] at hvol_pos
    exact (lt_irrefl 0 hvol_pos)
  have hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    MeasureTheory.isBounded_of_isOpen_isPreconnected_volume_lt_top_perimeter_lt_top
      Ω.isOpen hconn.isPreconnected hvol_lt hper_lt
  have hsub : Ω ≤ Ωstar := fun x hx ↦
    interior_mono (subset_convexHull ℝ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
      (Ω.isOpen.interior_eq.symm ▸ hx)
  have hstar_ne : (Ωstar : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    let ⟨x, hx⟩ := hne; ⟨x, hsub hx⟩
  have hstar_bdd : Bornology.IsBounded (Ωstar : Set (EuclideanSpace ℝ (Fin 2))) := by
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
    exact (isBounded_closedBall.subset
      (convexHull_min hR (convex_closedBall 0 R))).subset interior_subset
  have hstar_conv : Convex ℝ (Ωstar : Set (EuclideanSpace ℝ (Fin 2))) := by
    dsimp only [Ωstar]
    exact (convex_convexHull ℝ (Ω : Set (EuclideanSpace ℝ (Fin 2)))).interior
  have hstar_adm : IsAdmissibleConvex Ωstar :=
    (isAdmissibleConvex_iff Ωstar).2 ⟨hstar_ne, hstar_bdd, hstar_conv⟩
  refine ⟨hstar_adm, ?_⟩
  have hT : T_paper Ω ≤ T_paper Ωstar := T_paper_mono hsub hstar_bdd
  have hcap : logCap (closure (Ω : Set _)) ≤ logCap (closure (Ωstar : Set _)) :=
    logCap_mono (closure_mono hsub) hstar_bdd.closure
  have hper : perim (Ωstar : Set (EuclideanSpace ℝ (Fin 2))) ≤
      perim (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [perim_def, perim_def]
    exact ENNReal.toReal_mono hper_lt.ne
      (MeasureTheory.perimeter_interior_convexHull_le Ω.isOpen hconn.isPreconnected hvol_lt)
  have hper_star_pos : 0 < perim (Ωstar : Set (EuclideanSpace ℝ (Fin 2))) :=
    perim_convex_pos (by omega) hstar_adm
  have hnum : Real.sqrt (T_paper Ω) * logCap (closure (Ω : Set _)) ≤
      Real.sqrt (T_paper Ωstar) * logCap (closure (Ωstar : Set _)) :=
    mul_le_mul (Real.sqrt_le_sqrt hT) hcap (logCap_nonneg _) (Real.sqrt_nonneg _)
  have hden : perim (Ωstar : Set (EuclideanSpace ℝ (Fin 2))) ^ (3 : ℝ) ≤
      perim (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ (3 : ℝ) :=
    Real.rpow_le_rpow hper_star_pos.le hper (by norm_num)
  rw [H_alpha_def, H_alpha_def]
  simp only [Real.rpow_zero, one_mul, mul_zero, sub_zero]
  exact div_le_div₀ (mul_nonneg (Real.sqrt_nonneg _) (logCap_nonneg _)) hnum
    (Real.rpow_pos_of_pos hper_star_pos _) hden

/-- **Theorem 7(iv) (``), equality of suprema (`(e96)` = `(e93)` at `α = 0`)**: the
supremum of `H_0` over open connected planar sets with `0 < |Ω| < ∞` equals the supremum over
nonempty open bounded convex planar sets. -/
theorem the8_iv_sSup_eq :
    sSup {x : ℝ | ∃ Ω : Opens (EuclideanSpace ℝ (Fin 2)),
      IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      0 < volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) < ∞ ∧
      H_alpha 0 Ω = x} =
      sSup {x : ℝ | ∃ Ω : Opens (EuclideanSpace ℝ (Fin 2)),
        IsAdmissibleConvex Ω ∧ H_alpha 0 Ω = x} := by
  obtain ⟨Ω₀, hΩ₀_adm, hΩ₀_eq, hΩ₀_max, -⟩ := the8_iii (α := 0) le_rfl (by norm_num)
  obtain ⟨hΩ₀_ne, hΩ₀_bdd, hΩ₀_conv⟩ := (isAdmissibleConvex_iff Ω₀).1 hΩ₀_adm
  let S_conn : Set ℝ :=
    {x : ℝ | ∃ Ω : Opens (EuclideanSpace ℝ (Fin 2)),
      IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      0 < volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) < ∞ ∧ H_alpha 0 Ω = x}
  let S_conv : Set ℝ :=
    {x : ℝ | ∃ Ω : Opens (EuclideanSpace ℝ (Fin 2)), IsAdmissibleConvex Ω ∧ H_alpha 0 Ω = x}
  have hS_conv_ne : S_conv.Nonempty := ⟨H_alpha 0 Ω₀, Ω₀, hΩ₀_adm, rfl⟩
  have hS_conv_bdd : BddAbove S_conv := ⟨H_alpha 0 Ω₀, fun _ ⟨Ω, hΩ, heq⟩ ↦ heq ▸ hΩ₀_max Ω hΩ⟩
  have h_ub : ∀ x ∈ S_conn, x ≤ sSup S_conv := by
    rintro _ ⟨Ω, hconn, hvol_pos, hvol_lt, rfl⟩
    by_cases hper_lt : TauCeti.perimeter volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin 2))) < ∞
    · obtain ⟨hstar_adm, hH_le⟩ := hull_admissible_and_H0_le hconn hvol_pos hvol_lt hper_lt
      exact hH_le.trans (le_csSup hS_conv_bdd ⟨_, hstar_adm, rfl⟩)
    · have hper_top : TauCeti.perimeter volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin 2))) = ∞ :=
        top_le_iff.1 (not_lt.1 hper_lt)
      have hH0 : H_alpha 0 Ω = 0 := by
        rw [H_alpha_def, perim_def, hper_top, ENNReal.toReal_top]
        norm_num
      rw [hH0]
      exact (H_alpha_nonneg 0 Ω₀).trans (hΩ₀_eq ▸ le_rfl)
  change sSup S_conn = sSup S_conv
  refine le_antisymm ?_ ?_
  · refine csSup_le ?_ h_ub
    exact ⟨H_alpha 0 Ω₀, Ω₀, hΩ₀_conv.isConnected hΩ₀_ne, Ω₀.isOpen.measure_pos volume hΩ₀_ne,
      hΩ₀_bdd.measure_lt_top, rfl⟩
  · refine csSup_le_csSup ⟨H_alpha 0 Ω₀, fun x hx ↦ (h_ub x hx).trans_eq hΩ₀_eq.symm⟩
        hS_conv_ne ?_
    rintro x ⟨Ω, hΩ_adm, rfl⟩
    obtain ⟨hne, hbdd, hconv⟩ := (isAdmissibleConvex_iff Ω).1 hΩ_adm
    exact ⟨Ω, hconv.isConnected hne, Ω.isOpen.measure_pos volume hne, hbdd.measure_lt_top, rfl⟩

/-- **Theorem 7(iv) (``), existence (`(e96)`)**: `H_0` attains its supremum over open
connected planar sets with `0 < |Ω| < ∞` (in fact at a convex maximizer `Ω₀`). -/
theorem the8_iv_existence :
    ∃ Ω₀ : Opens (EuclideanSpace ℝ (Fin 2)),
      IsAdmissibleConvex Ω₀ ∧
      IsConnected (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      0 < volume (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      volume (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) < ∞ ∧
      H_alpha 0 Ω₀ =
        sSup {x : ℝ | ∃ Ω : Opens (EuclideanSpace ℝ (Fin 2)),
          IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
          0 < volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
          volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) < ∞ ∧ H_alpha 0 Ω = x} ∧
      (∀ Ω : Opens (EuclideanSpace ℝ (Fin 2)),
        IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
        0 < volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
        volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) < ∞ →
        H_alpha 0 Ω ≤ H_alpha 0 Ω₀) := by
  obtain ⟨Ω₀, hΩ₀_adm, hΩ₀_eq, hΩ₀_max, -⟩ := the8_iii (α := 0) le_rfl (by norm_num)
  obtain ⟨hΩ₀_ne, hΩ₀_bdd, hΩ₀_conv⟩ := (isAdmissibleConvex_iff Ω₀).1 hΩ₀_adm
  have hS_eq := the8_iv_sSup_eq
  have hmax : ∀ Ω : Opens (EuclideanSpace ℝ (Fin 2)),
      IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
      0 < volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
      volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) < ∞ →
      H_alpha 0 Ω ≤ H_alpha 0 Ω₀ := fun Ω hconn hvol_pos hvol_lt ↦ by
    by_cases hper_lt : TauCeti.perimeter volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin 2))) < ∞
    · obtain ⟨hstar_adm, hH_le⟩ := hull_admissible_and_H0_le hconn hvol_pos hvol_lt hper_lt
      exact hH_le.trans (hΩ₀_max _ hstar_adm)
    · have hper_top : TauCeti.perimeter volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin 2))) = ∞ :=
        top_le_iff.1 (not_lt.1 hper_lt)
      have hH0 : H_alpha 0 Ω = 0 := by
        rw [H_alpha_def, perim_def, hper_top, ENNReal.toReal_top]
        norm_num
      rw [hH0]; exact H_alpha_nonneg 0 Ω₀
  exact ⟨Ω₀, hΩ₀_adm, hΩ₀_conv.isConnected hΩ₀_ne, Ω₀.isOpen.measure_pos volume hΩ₀_ne,
    hΩ₀_bdd.measure_lt_top, hΩ₀_eq.trans hS_eq.symm, hmax⟩

/-- **Sharp convex-maximizer repair for Theorem 7(iv) (``, `main.tex:788-793`)**:
any *convex* maximizer `Ω₀` of `(e96)` is bounded, maximizes `(e93)` at `α = 0`, and satisfies
`(e95)` at `α = 0` (`diam(Ω₀) / r(Ω₀) ≤ 2 π²`). -/
theorem the8_iv_convex_maximizer_repair
    {Ω₀ : Opens (EuclideanSpace ℝ (Fin 2))}
    (hconn : IsConnected (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))))
    (hvol_pos : 0 < volume (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))))
    (hvol_lt : volume (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) < ∞)
    (hconv : Convex ℝ (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))))
    (hmax : ∀ Ω : Opens (EuclideanSpace ℝ (Fin 2)),
      IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
      0 < volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
      volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) < ∞ →
      H_alpha 0 Ω ≤ H_alpha 0 Ω₀) :
    IsAdmissibleConvex Ω₀ ∧
      (∀ Ω : Opens (EuclideanSpace ℝ (Fin 2)),
        IsAdmissibleConvex Ω → H_alpha 0 Ω ≤ H_alpha 0 Ω₀) ∧
      Metric.diam (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) /
          Convex.inradius (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) ≤
        (2 : ℝ) * Real.pi ^ 2 := by
  let B₁ : Opens (EuclideanSpace ℝ (Fin 2)) := TauCeti.PDE.ballOpen 0 1
  have hB₁_coe : (B₁ : Set (EuclideanSpace ℝ (Fin 2))) = Metric.ball 0 1 :=
    TauCeti.PDE.coe_ballOpen 0 1
  have hB1 : 0 < H_alpha 0 B₁ := by
    rw [H_alpha_ballOpen 0 0 zero_lt_one]
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos Real.pi_pos _)
  have hge_B1 : H_alpha 0 B₁ ≤ H_alpha 0 Ω₀ :=
    hmax B₁ (by rw [hB₁_coe]; exact (convex_ball 0 1).isConnected ⟨0, mem_ball_self zero_lt_one⟩)
      (by rw [hB₁_coe]; exact isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩)
      (by rw [hB₁_coe]; exact measure_ball_lt_top)
  have hper_lt : TauCeti.perimeter volume ⊤ (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) < ∞ := by
    by_contra hnot
    have hper_top : TauCeti.perimeter volume ⊤ (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) = ∞ :=
      top_le_iff.1 (not_lt.1 hnot)
    have hH0 : H_alpha 0 Ω₀ = 0 := by
      rw [H_alpha_def, perim_def, hper_top, ENNReal.toReal_top]
      norm_num
    linarith
  have hne : (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.1 hemp, measure_empty] at hvol_pos
    exact (lt_irrefl 0 hvol_pos)
  have hbdd : Bornology.IsBounded (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) :=
    MeasureTheory.isBounded_of_isOpen_isPreconnected_volume_lt_top_perimeter_lt_top
      Ω₀.isOpen hconn.isPreconnected hvol_lt hper_lt
  have hadm : IsAdmissibleConvex Ω₀ := (isAdmissibleConvex_iff Ω₀).2 ⟨hne, hbdd, hconv⟩
  have hmax_conv : ∀ Ω : Opens (EuclideanSpace ℝ (Fin 2)),
      IsAdmissibleConvex Ω → H_alpha 0 Ω ≤ H_alpha 0 Ω₀ := fun Ω hΩ ↦ by
    obtain ⟨hne', hbdd', hconv'⟩ := (isAdmissibleConvex_iff Ω).1 hΩ
    exact hmax Ω (hconv'.isConnected hne') (Ω.isOpen.measure_pos volume hne') hbdd'.measure_lt_top
  have haspect := the8_iii_aspect_ratio_of_isMax (α := 0) le_rfl (by norm_num) hadm hmax_conv
  norm_num at haspect
  exact ⟨hadm, hmax_conv, haspect⟩

/-- **Sharp convexification repair for Theorem 7(iv) (``, `main.tex:788-793`)**:
for *any* maximizer `Ω₀` of `(e96)`, the interior `Ω* = interior (convexHull ℝ Ω₀)` is admissible
convex, is a maximizer of both `(e96)` and `(e93)` at `α = 0`, and satisfies `(e95)` at `α = 0`. -/
theorem the8_iv_hull_maximizer_repair
    {Ω₀ : Opens (EuclideanSpace ℝ (Fin 2))}
    (hconn : IsConnected (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))))
    (hvol_pos : 0 < volume (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))))
    (hvol_lt : volume (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) < ∞)
    (hmax : ∀ Ω : Opens (EuclideanSpace ℝ (Fin 2)),
      IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
      0 < volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
      volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) < ∞ →
      H_alpha 0 Ω ≤ H_alpha 0 Ω₀) :
    let Ωstar : Opens (EuclideanSpace ℝ (Fin 2)) :=
      ⟨interior (convexHull ℝ (Ω₀ : Set (EuclideanSpace ℝ (Fin 2)))), isOpen_interior⟩
    IsAdmissibleConvex Ωstar ∧
      H_alpha 0 Ωstar = H_alpha 0 Ω₀ ∧
      (∀ Ω : Opens (EuclideanSpace ℝ (Fin 2)),
        IsAdmissibleConvex Ω → H_alpha 0 Ω ≤ H_alpha 0 Ωstar) ∧
      Metric.diam (Ωstar : Set (EuclideanSpace ℝ (Fin 2))) /
          Convex.inradius (Ωstar : Set (EuclideanSpace ℝ (Fin 2))) ≤
        (2 : ℝ) * Real.pi ^ 2 := by
  let Ωstar : Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨interior (convexHull ℝ (Ω₀ : Set (EuclideanSpace ℝ (Fin 2)))), isOpen_interior⟩
  let B₁ : Opens (EuclideanSpace ℝ (Fin 2)) := TauCeti.PDE.ballOpen 0 1
  have hB₁_coe : (B₁ : Set (EuclideanSpace ℝ (Fin 2))) = Metric.ball 0 1 :=
    TauCeti.PDE.coe_ballOpen 0 1
  have hB1 : 0 < H_alpha 0 B₁ := by
    rw [H_alpha_ballOpen 0 0 zero_lt_one]
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos Real.pi_pos _)
  have hge_B1 : H_alpha 0 B₁ ≤ H_alpha 0 Ω₀ :=
    hmax B₁ (by rw [hB₁_coe]; exact (convex_ball 0 1).isConnected ⟨0, mem_ball_self zero_lt_one⟩)
      (by rw [hB₁_coe]; exact isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩)
      (by rw [hB₁_coe]; exact measure_ball_lt_top)
  have hper_lt : TauCeti.perimeter volume ⊤ (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) < ∞ := by
    by_contra hnot
    have hper_top : TauCeti.perimeter volume ⊤ (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) = ∞ :=
      top_le_iff.1 (not_lt.1 hnot)
    have hH0 : H_alpha 0 Ω₀ = 0 := by
      rw [H_alpha_def, perim_def, hper_top, ENNReal.toReal_top]
      norm_num
    linarith
  obtain ⟨hstar_adm, hH_le⟩ := hull_admissible_and_H0_le hconn hvol_pos hvol_lt hper_lt
  obtain ⟨hstar_ne, hstar_bdd, hstar_conv⟩ := (isAdmissibleConvex_iff Ωstar).1 hstar_adm
  have hH_ge : H_alpha 0 Ωstar ≤ H_alpha 0 Ω₀ :=
    hmax Ωstar (hstar_conv.isConnected hstar_ne) (Ωstar.isOpen.measure_pos volume hstar_ne)
      hstar_bdd.measure_lt_top
  have hH_eq : H_alpha 0 Ωstar = H_alpha 0 Ω₀ := le_antisymm hH_ge hH_le
  have hmax_conv : ∀ Ω : Opens (EuclideanSpace ℝ (Fin 2)),
      IsAdmissibleConvex Ω → H_alpha 0 Ω ≤ H_alpha 0 Ωstar := fun Ω hΩ ↦ by
    obtain ⟨hne', hbdd', hconv'⟩ := (isAdmissibleConvex_iff Ω).1 hΩ
    rw [hH_eq]
    exact hmax Ω (hconv'.isConnected hne') (Ω.isOpen.measure_pos volume hne') hbdd'.measure_lt_top
  have haspect := the8_iii_aspect_ratio_of_isMax (α := 0) le_rfl (by norm_num) hstar_adm hmax_conv
  norm_num at haspect
  exact ⟨hstar_adm, hH_eq, hmax_conv, haspect⟩

private lemma closure_sdiff_finset_finTwo
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (F : Finset (EuclideanSpace ℝ (Fin 2))) :
    closure ((Ω : Set (EuclideanSpace ℝ (Fin 2))) \ (F : Set (EuclideanSpace ℝ (Fin 2)))) =
      closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine le_antisymm (closure_mono Set.sdiff_subset) (closure_minimal ?_ isClosed_closure)
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (Ω.isOpen.mem_nhds hx) (Metric.ball_mem_nhds x hε))
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ x + t • e₀
  have hg_inj : Function.Injective g := fun t₁ t₂ h ↦ by
    have hdiff : (t₁ - t₂) • e₀ = 0 := by
      have : g t₁ - g t₂ = 0 := sub_eq_zero.2 h
      dsimp only [g] at this
      rw [show x + t₁ • e₀ - (x + t₂ • e₀) = (t₁ - t₂) • e₀ by rw [sub_smul]; abel] at this
      exact this
    rcases smul_eq_zero.1 hdiff with ht | he0
    · exact sub_eq_zero.1 ht
    · exfalso; have h1 : ‖e₀‖ = 0 := by rw [he0, norm_zero]
      linarith
  have hg_sub : g '' Set.Ioo 0 r ⊆ (Ω : Set _) ∩ Metric.ball x ε := by
    rintro _ ⟨t, ht, rfl⟩
    refine hr_sub ?_
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp only [g]
    rw [add_sub_cancel_left, norm_smul, he₀, mul_one, Real.norm_of_nonneg ht.1.le]
    exact ht.2
  have hinf : (g '' Set.Ioo 0 r).Infinite :=
    (Set.Ioo_infinite hr_pos).image hg_inj.injOn
  obtain ⟨y, hy_img, hy_nF⟩ := (hinf.sdiff F.finite_toSet).nonempty
  obtain ⟨hy_O, hy_ball⟩ := hg_sub hy_img
  exact ⟨y, ⟨hy_O, hy_nF⟩, by simpa [Metric.mem_ball, dist_comm] using hy_ball⟩

private lemma isConnected_sdiff_finset_finTwo
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (F : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConnected ((Ω : Set (EuclideanSpace ℝ (Fin 2))) \ (F : Set (EuclideanSpace ℝ (Fin 2)))) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) \ (F : Set (EuclideanSpace ℝ (Fin 2)))
  have hS_ne : S.Nonempty := by
    by_contra hemp
    have hcl : closure S = ∅ := by rw [Set.not_nonempty_iff_eq_empty.1 hemp, closure_empty]
    rw [closure_sdiff_finset_finTwo] at hcl
    obtain ⟨x, hx⟩ := hne
    have : x ∈ (∅ : Set (EuclideanSpace ℝ (Fin 2))) := hcl ▸ subset_closure hx
    exact this
  refine IsPathConnected.isConnected ?_
  obtain ⟨x₀, hx₀⟩ := hS_ne
  refine ⟨x₀, hx₀, fun y hy ↦ ?_⟩
  by_cases hyx : y = x₀
  · subst hyx; exact JoinedIn.refl hx₀
  · let v : EuclideanSpace ℝ (Fin 2) := y - x₀
    have hv_ne : v ≠ 0 := sub_ne_zero.2 hyx
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-v 1, v 0]
    have hw_norm_sq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      ring
    have hw_ne : w ≠ 0 := fun hw0 ↦ by
      rw [hw0, norm_zero, zero_pow two_ne_zero] at hw_norm_sq
      nlinarith
    have hw_v : ⟪w, v⟫_ℝ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      change v.ofLp 0 * (-v.ofLp 1) + v.ofLp 1 * v.ofLp 0 = 0
      ring
    let u : EuclideanSpace ℝ (Fin 2) := ‖w‖⁻¹ • w
    have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnw.le), inv_mul_cancel₀ hnw.ne']
    have hu_v : ⟪u, v⟫_ℝ = 0 := by
      rw [real_inner_smul_left, hw_v, mul_zero]
    have hv_u : ⟪v, u⟫_ℝ = 0 := by
      rw [real_inner_comm, hu_v]
    have huu : ⟪u, u⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    let m : EuclideanSpace ℝ (Fin 2) := (2 : ℝ)⁻¹ • (x₀ + y)
    have hm_mem : m ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
      have hm_eq : m = (2 : ℝ)⁻¹ • x₀ + (2 : ℝ)⁻¹ • y := by simp only [m, smul_add]
      rw [hm_eq]
      exact hconv hx₀.1 hy.1 (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 Ω.isOpen m hm_mem
    let z : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ m + t • u
    have hz_mem : ∀ t ∈ Set.Ioo 0 r, z t ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := fun t ht ↦ by
      refine hr_sub ?_
      rw [Metric.mem_ball, dist_eq_norm]
      dsimp only [z]
      rw [add_sub_cancel_left, norm_smul, hu_norm, mul_one, Real.norm_of_nonneg ht.1.le]
      exact ht.2
    let bad₁ : EuclideanSpace ℝ (Fin 2) → Set ℝ :=
      fun p ↦ {t : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • x₀ + s • z t = p}
    let bad₂ : EuclideanSpace ℝ (Fin 2) → Set ℝ :=
      fun p ↦ {t : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • y + s • z t = p}
    have hbad₁_sub : ∀ p ∈ F, (bad₁ p).Subsingleton :=
      fun p hpF t₁ ⟨s₁, hs₁, h1⟩ t₂ ⟨s₂, hs₂, h2⟩ ↦ by
      have hs_eq : ∀ {t s : ℝ}, (1 - s) • x₀ + s • z t = p →
          s ≠ 0 ∧ (s / 2) * ‖v‖ ^ 2 = ⟪p - x₀, v⟫_ℝ ∧ s * t = ⟪p - x₀, u⟫_ℝ := fun {t s} h ↦ by
        have hdiff : p - x₀ = (s / 2) • v + (s * t) • u := by
          rw [← h]
          ext i
          have hmi : m i = 2⁻¹ * (x₀ i + y i) := rfl
          have hvi : v i = y i - x₀ i := rfl
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, z, hmi, hvi]
          ring
        have hs0 : s ≠ 0 := fun h0 ↦ by
          rw [h0, sub_zero, one_smul, zero_smul, add_zero] at h
          exact hx₀.2 (h ▸ hpF)
        have hin_v : ⟪p - x₀, v⟫_ℝ = (s / 2) * ‖v‖ ^ 2 := by
          rw [hdiff, inner_add_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq, hu_v, mul_zero, add_zero]
        have hin_u : ⟪p - x₀, u⟫_ℝ = s * t := by
          rw [hdiff, inner_add_left, real_inner_smul_left, real_inner_smul_left,
            hv_u, mul_zero, zero_add, huu, mul_one]
        exact ⟨hs0, hin_v.symm, hin_u.symm⟩
      obtain ⟨hs₁0, hv1, hu1⟩ := hs_eq h1
      obtain ⟨hs₂0, hv2, hu2⟩ := hs_eq h2
      have h_s12 : s₁ = s₂ := by
        have hmul : s₁ * (‖v‖ ^ 2 / 2) = s₂ * (‖v‖ ^ 2 / 2) := by
          calc s₁ * (‖v‖ ^ 2 / 2) = (s₁ / 2) * ‖v‖ ^ 2 := by ring
            _ = ⟪p - x₀, v⟫_ℝ := hv1
            _ = (s₂ / 2) * ‖v‖ ^ 2 := hv2.symm
            _ = s₂ * (‖v‖ ^ 2 / 2) := by ring
        exact mul_right_cancel₀ (div_pos (sq_pos_of_pos hv_pos) two_pos).ne' hmul
      rw [← h_s12] at hu2
      exact mul_left_cancel₀ hs₁0 (hu1.trans hu2.symm)
    have hbad₂_sub : ∀ p ∈ F, (bad₂ p).Subsingleton :=
      fun p hpF t₁ ⟨s₁, hs₁, h1⟩ t₂ ⟨s₂, hs₂, h2⟩ ↦ by
      have hs_eq : ∀ {t s : ℝ}, (1 - s) • y + s • z t = p →
          s ≠ 0 ∧ -(s / 2) * ‖v‖ ^ 2 = ⟪p - y, v⟫_ℝ ∧ s * t = ⟪p - y, u⟫_ℝ := fun {t s} h ↦ by
        have hdiff : p - y = (-(s / 2)) • v + (s * t) • u := by
          rw [← h]
          ext i
          have hmi : m i = 2⁻¹ * (x₀ i + y i) := rfl
          have hvi : v i = y i - x₀ i := rfl
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, z, hmi, hvi]
          ring
        have hs0 : s ≠ 0 := fun h0 ↦ by
          rw [h0, sub_zero, one_smul, zero_smul, add_zero] at h
          exact hy.2 (h ▸ hpF)
        have hin_v : ⟪p - y, v⟫_ℝ = -(s / 2) * ‖v‖ ^ 2 := by
          rw [hdiff, inner_add_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq, hu_v, mul_zero, add_zero]
        have hin_u : ⟪p - y, u⟫_ℝ = s * t := by
          rw [hdiff, inner_add_left, real_inner_smul_left, real_inner_smul_left,
            hv_u, mul_zero, zero_add, huu, mul_one]
        exact ⟨hs0, hin_v.symm, hin_u.symm⟩
      obtain ⟨hs₁0, hv1, hu1⟩ := hs_eq h1
      obtain ⟨hs₂0, hv2, hu2⟩ := hs_eq h2
      have h_s12 : s₁ = s₂ := by
        have hmul : s₁ * (‖v‖ ^ 2 / 2) = s₂ * (‖v‖ ^ 2 / 2) := by
          have hneg1 : -(s₁ / 2) * ‖v‖ ^ 2 = -(s₁ * (‖v‖ ^ 2 / 2)) := by ring
          have hneg2 : -(s₂ / 2) * ‖v‖ ^ 2 = -(s₂ * (‖v‖ ^ 2 / 2)) := by ring
          linarith
        exact mul_right_cancel₀ (div_pos (sq_pos_of_pos hv_pos) two_pos).ne' hmul
      rw [← h_s12] at hu2
      exact mul_left_cancel₀ hs₁0 (hu1.trans hu2.symm)
    let bad : Set ℝ := (⋃ p ∈ F, bad₁ p) ∪ (⋃ p ∈ F, bad₂ p)
    have hbad_fin : bad.Finite :=
      (F.finite_toSet.biUnion fun p hp ↦ (hbad₁_sub p hp).finite).union
        (F.finite_toSet.biUnion fun p hp ↦ (hbad₂_sub p hp).finite)
    obtain ⟨t₀, ht₀_ioo, ht₀_nbad⟩ := ((Set.Ioo_infinite hr_pos).sdiff hbad_fin).nonempty
    have hz₀_O : z t₀ ∈ (Ω : Set _) := hz_mem t₀ ht₀_ioo
    have hseg_join : ∀ a b : EuclideanSpace ℝ (Fin 2),
        a ∈ (Ω : Set _) → b ∈ (Ω : Set _) →
        (∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • a + s • b ∉ (F : Set _)) →
        JoinedIn S a b := fun a b haO hbO hnoF ↦ by
      let seg : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ (1 - s) • a + s • b
      have hseg_cont : Continuous seg :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      refine JoinedIn.ofLine hseg_cont.continuousOn (by simp [seg]) (by simp [seg]) ?_
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨hconv haO hbO (sub_nonneg.2 hs.2) hs.1 (by ring), hnoF s hs⟩
    have hnoF₁ : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • x₀ + s • z t₀ ∉ (F : Set _) :=
      fun s hs hmemF ↦ ht₀_nbad (Or.inl (Set.mem_biUnion hmemF ⟨s, hs, rfl⟩))
    have hnoF₂ : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • y + s • z t₀ ∉ (F : Set _) :=
      fun s hs hmemF ↦ ht₀_nbad (Or.inr (Set.mem_biUnion hmemF ⟨s, hs, rfl⟩))
    have h1 : JoinedIn S x₀ (z t₀) := hseg_join x₀ (z t₀) hx₀.1 hz₀_O hnoF₁
    have h2 : JoinedIn S y (z t₀) := hseg_join y (z t₀) hy.1 hz₀_O hnoF₂
    exact h1.trans h2.symm

/-- **Counterexample to the second sentence of Theorem 7(iv) (``, `main.tex:788-793`)**:
removing a finite `δ`-net `F` from any convex maximizer `Ω₀` produces a punctured domain
`Ω₁ = Ω₀ \ F` that is open, planar, connected, and satisfies `0 < |Ω₁| < ∞` and maximizes `(e96)`,
yet `Ω₁` is not convex and violates `(e95)` at `α = 0` (`2 π² < diam(Ω₁) / r(Ω₁)`). -/
theorem the8_iv_second_sentence_disproof :
    ∃ Ω₁ : Opens (EuclideanSpace ℝ (Fin 2)),
      IsConnected (Ω₁ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      0 < volume (Ω₁ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      volume (Ω₁ : Set (EuclideanSpace ℝ (Fin 2))) < ∞ ∧
      (∀ Ω : Opens (EuclideanSpace ℝ (Fin 2)),
        IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
        0 < volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
        volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) < ∞ →
        H_alpha 0 Ω ≤ H_alpha 0 Ω₁) ∧
      ¬ Convex ℝ (Ω₁ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (2 : ℝ) * Real.pi ^ 2 <
        Metric.diam (Ω₁ : Set (EuclideanSpace ℝ (Fin 2))) /
          Convex.inradius (Ω₁ : Set (EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨Ω₀, hΩ₀_adm, -, hΩ₀_vol_pos, hΩ₀_vol_lt, -, hΩ₀_max⟩ := the8_iv_existence
  obtain ⟨hΩ₀_ne, hΩ₀_bdd, hΩ₀_conv⟩ := (isAdmissibleConvex_iff Ω₀).1 hΩ₀_adm
  let D : ℝ := Metric.diam (Ω₀ : Set (EuclideanSpace ℝ (Fin 2)))
  have hD_pos : 0 < D := lt_of_lt_of_le
    (mul_pos two_pos (Convex.inradius_pos_of_isOpen Ω₀.isOpen hΩ₀_ne hΩ₀_bdd))
    (Convex.two_mul_inradius_le_diam hΩ₀_bdd)
  let δ : ℝ := D / (4 * Real.pi ^ 2)
  have hδ_pos : 0 < δ := div_pos hD_pos (by positivity)
  obtain ⟨F, hF_cov⟩ := hΩ₀_bdd.isCompact_closure.elim_finite_subcover
    (fun c : EuclideanSpace ℝ (Fin 2) ↦ Metric.ball c δ) (fun _ ↦ isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.2 ⟨x, Metric.mem_ball_self hδ_pos⟩)
  let Ω₁ : Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨(Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) \ (F : Set (EuclideanSpace ℝ (Fin 2))),
      Ω₀.isOpen.sdiff F.finite_toSet.isClosed⟩
  have hconn₁ : IsConnected (Ω₁ : Set (EuclideanSpace ℝ (Fin 2))) :=
    isConnected_sdiff_finset_finTwo hΩ₀_ne hΩ₀_conv F
  have hae₁ : (Ω₁ : Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[volume]
      (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨?_, ?_⟩
    · change volume (((Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) \ (F : Set _)) \ (Ω₀ : Set _)) = 0
      rw [Set.sdiff_eq_empty.2 Set.sdiff_subset, measure_empty]
    · have hsub : (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) \ (Ω₁ : Set _) ⊆ (F : Set _) :=
        fun _ ⟨h1, h2⟩ ↦ by_contra fun hF ↦ h2 ⟨h1, hF⟩
      exact measure_mono_null hsub (F.finite_toSet.measure_zero volume)
  have hvol_eq : volume (Ω₁ : Set (EuclideanSpace ℝ (Fin 2))) =
      volume (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) := measure_congr hae₁
  have hvol₁_pos : 0 < volume (Ω₁ : Set (EuclideanSpace ℝ (Fin 2))) := hvol_eq ▸ hΩ₀_vol_pos
  have hvol₁_lt : volume (Ω₁ : Set (EuclideanSpace ℝ (Fin 2))) < ∞ := hvol_eq ▸ hΩ₀_vol_lt
  have hT_eq : T_paper Ω₁ = T_paper Ω₀ := by
    rw [T_paper_def, T_paper_def,
      TorsionalRigidity.torsionalRigidity_sdiff_finset_finTwo hΩ₀_bdd F]
  have hcl_eq : closure (Ω₁ : Set (EuclideanSpace ℝ (Fin 2))) =
      closure (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) := closure_sdiff_finset_finTwo F
  have hper_eq : perim (Ω₁ : Set (EuclideanSpace ℝ (Fin 2))) =
      perim (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [perim_def, perim_def]
    have hae_res : (Ω₁ : Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[
        volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)))]
        (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hae₁
    rw [TauCeti.perimeter_congr_ae hae_res]
  have hH_eq : H_alpha 0 Ω₁ = H_alpha 0 Ω₀ := by
    rw [H_alpha_def, H_alpha_def, hT_eq, hcl_eq, hper_eq]
    simp only [Real.rpow_zero, one_mul, mul_zero, sub_zero]
  have hmax₁ : ∀ Ω : Opens (EuclideanSpace ℝ (Fin 2)),
      IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
      0 < volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
      volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) < ∞ →
      H_alpha 0 Ω ≤ H_alpha 0 Ω₁ := fun Ω hc hp hl ↦ hH_eq ▸ hΩ₀_max Ω hc hp hl
  have hdiam₁ : Metric.diam (Ω₁ : Set (EuclideanSpace ℝ (Fin 2))) = D := by
    rw [← Metric.diam_closure, hcl_eq, Metric.diam_closure]
  have hinr₁_pos : 0 < Convex.inradius (Ω₁ : Set (EuclideanSpace ℝ (Fin 2))) :=
    Convex.inradius_pos_of_isOpen Ω₁.isOpen hconn₁.nonempty (hΩ₀_bdd.subset Set.sdiff_subset)
  have hinr₁_le : Convex.inradius (Ω₁ : Set (EuclideanSpace ℝ (Fin 2))) ≤ δ := by
    rw [Convex.inradius_def]
    refine csSup_le ?_ ?_
    · obtain ⟨x, hx⟩ := hconn₁.nonempty
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ω₁.isOpen x hx
      exact ⟨r, hr, x, hx, hball⟩
    · rintro r ⟨-, x, hx, hxball⟩
      by_contra hlt
      have hδr : δ < r := not_le.1 hlt
      have hx_cl : x ∈ closure (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) := subset_closure hx.1
      have hcov := hF_cov hx_cl
      simp only [Set.mem_iUnion, exists_prop] at hcov
      obtain ⟨c, hcF, hxc⟩ := hcov
      have hc_ball : c ∈ Metric.ball x r := by
        rw [Metric.mem_ball, dist_comm]
        exact (Metric.mem_ball.1 hxc).trans hδr
      exact (hxball hc_ball).2 hcF
  have haspect_gt : (2 : ℝ) * Real.pi ^ 2 <
      Metric.diam (Ω₁ : Set (EuclideanSpace ℝ (Fin 2))) /
        Convex.inradius (Ω₁ : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hdiam₁]
    have h1 : D / δ ≤ D / Convex.inradius (Ω₁ : Set (EuclideanSpace ℝ (Fin 2))) :=
      div_le_div_of_nonneg_left hD_pos.le hinr₁_pos hinr₁_le
    have h2 : D / δ = 4 * Real.pi ^ 2 := by
      dsimp only [δ]; field_simp [Real.pi_ne_zero]
    have h3 : (2 : ℝ) * Real.pi ^ 2 < 4 * Real.pi ^ 2 := by nlinarith [sq_pos_of_pos Real.pi_pos]
    linarith
  have hnconv : ¬ Convex ℝ (Ω₁ : Set (EuclideanSpace ℝ (Fin 2))) := fun hconv₁ ↦ by
    have ⟨_, _, hasp_le⟩ :=
      the8_iv_convex_maximizer_repair hconn₁ hvol₁_pos hvol₁_lt hconv₁ hmax₁
    linarith
  exact ⟨Ω₁, hconn₁, hvol₁_pos, hvol₁_lt, hmax₁, hnconv, haspect_gt⟩

/-- **Counterexample for `main.tex:833-835`**: in the proof of Theorem 7(iii) (``),
the intermediate bound `diam(E(a)) / r(E(2⁻¹ a)) ≤ 2 b₁ / b₂` drops a factor of `2` because
`diam(E(a)) / r(E(2⁻¹ a)) = (2 b₁) / (b₂ / 2) = 4 b₁ / b₂ > 2 b₁ / b₂` for every planar ellipse
with `0 < b₂ ≤ b₁`. (Theorem 7(iii) `(e95)` itself holds unconditionally; see
`the8_iii_aspect_bound`.) -/
theorem main_tex_line_833_disproof {b₁ b₂ : ℝ} (hb₂ : 0 < b₂) (hb₁₂ : b₂ ≤ b₁) :
    2 * b₁ / b₂ <
      Metric.diam (TorsionalRigidity.openEllipsoidOpen ![b₁, b₂] :
          Set (EuclideanSpace ℝ (Fin 2))) /
        Convex.inradius (TorsionalRigidity.openEllipsoidOpen
          ((2 : ℝ)⁻¹ • ![b₁, b₂]) : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hb₁ : 0 < b₁ := lt_of_lt_of_le hb₂ hb₁₂
  have ha : ∀ i : Fin 2, 0 < (![b₁, b₂] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> assumption
  have ha2 : ∀ i : Fin 2, 0 < ((2 : ℝ)⁻¹ • ![b₁, b₂] : Fin 2 → ℝ) i := fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]; exact mul_pos (by norm_num) (ha i)
  have hdiam : Metric.diam (TorsionalRigidity.openEllipsoidOpen ![b₁, b₂] :
      Set (EuclideanSpace ℝ (Fin 2))) = 2 * b₁ := by
    rw [TorsionalRigidity.coe_openEllipsoidOpen, Convex.diam_openEllipsoid ha]
    congr 1
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
      (Finset.le_sup' (![b₁, b₂] : Fin 2 → ℝ) (Finset.mem_univ 0))
    fin_cases i
    · exact le_rfl
    · exact hb₁₂
  have hinr : Convex.inradius (TorsionalRigidity.openEllipsoidOpen
      ((2 : ℝ)⁻¹ • ![b₁, b₂]) : Set (EuclideanSpace ℝ (Fin 2))) = b₂ / 2 := by
    rw [TorsionalRigidity.coe_openEllipsoidOpen, Convex.inradius_openEllipsoid ha2]
    refine le_antisymm (Finset.inf'_le ((2 : ℝ)⁻¹ • ![b₁, b₂]) (Finset.mem_univ 1) |>.trans_eq
        (by simp [inv_mul_eq_div])) (Finset.le_inf' _ _ fun i _ ↦ ?_)
    rcases i with ⟨_ | _ | k, hk⟩
    · change b₂ / 2 ≤ (2 : ℝ)⁻¹ * b₁; linarith
    · change b₂ / 2 ≤ (2 : ℝ)⁻¹ * b₂; linarith
    · omega
  rw [hdiam, hinr]
  have h4 : (2 * b₁) / (b₂ / 2) = 4 * b₁ / b₂ := by ring
  rw [h4]
  have hpos : 0 < 2 * b₁ / b₂ := div_pos (mul_pos two_pos hb₁) hb₂
  have hdiff : 4 * b₁ / b₂ - 2 * b₁ / b₂ = 2 * b₁ / b₂ := by ring
  linarith

end

end

end Papers.arxiv_2109_04915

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

public import Papers.arxiv_2109_04915.Section2.Theorem2

import Mathlib.Topology.Order.IsLUB
import TauCeti.Analysis.BoundedVariation.Convex

/-!
# Section 4, Part 1: Perimeter-Measure Functionals in High Dimensions (`arXiv:2109.04915v2`)

Formalizes Theorem 6 (`the6`, `(e79)`--`(e89)`) of van den Berg and Malchiodi (2022) for
`G_alpha` in dimension `d ≥ 3`:
- `the6_i_ellipsoid_le`, `the6_i_ellipsoid_eq_iff`, `the6_i_sSup_ellipsoids` (`(e89)`)
- `the6_ii_convex_le`, `the6_ii_sSup_le` (`(e81)`)
- `the6_iii` (`(e82)` and existence of a convex maximizer for `0 ≤ α < 2`)
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ENNReal Pointwise Topology

namespace Papers.arxiv_2109_04915

public section

noncomputable section

/-! ### 1. Isoperimetric Reduction and Ellipsoid/Convex Bounds: Theorem 6(i)--(ii) -/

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

private lemma G_alpha_le_mul_G_of_admissible {d : ℕ} (hd : 3 ≤ d) {α : ℝ}
    (hα2 : α ≤ 2) {Ω : Opens (EuclideanSpace ℝ (Fin d))} (hΩ : IsAdmissibleConvex Ω) :
    G_alpha α Ω ≤
      G Ω * (omega d ^ (2 - α) * ((d : ℝ) * omega d) ^ ((d : ℝ) * (α - 2) / ((d : ℝ) - 1))) := by
  obtain ⟨hne, hbdd, hconv⟩ := (isAdmissibleConvex_iff Ω).1 hΩ
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hvol_pos := volume_real_pos_of_admissible hΩ
  have hfin : TauCeti.perimeter volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ∞ :=
    (Convex.perimeter_lt_top hconv hbdd).ne
  have hiso := perim_isoperimetric hbdd hne hfin
  let p : ℝ := (d : ℝ) * (2 - α) / ((d : ℝ) - 1)
  have hp : 0 ≤ p := div_nonneg (mul_nonneg hd_pos.le (sub_nonneg.2 hα2)) (by linarith)
  let L : ℝ := (d : ℝ) * omega d ^ ((d : ℝ)⁻¹) *
    volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ (1 - (d : ℝ)⁻¹)
  have hL_pos : 0 < L :=
    mul_pos (mul_pos hd_pos (Real.rpow_pos_of_pos (omega_pos d) _))
      (Real.rpow_pos_of_pos hvol_pos _)
  have hper_pow : L ^ p ≤ perim (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ p :=
    Real.rpow_le_rpow hL_pos.le hiso hp
  have hL_rpow : L ^ p = ((d : ℝ) * omega d ^ ((d : ℝ)⁻¹)) ^ p *
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ (2 - α) := by
    dsimp only [L]
    rw [Real.mul_rpow (mul_nonneg hd_pos.le (Real.rpow_nonneg (omega_pos d).le _))
        (Real.rpow_nonneg hvol_pos.le _),
      ← Real.rpow_mul hvol_pos.le]
    congr 2; dsimp only [p]; field_simp [hd_pos.ne', hd1]
  have hden_lb : ((d : ℝ) * omega d ^ ((d : ℝ)⁻¹)) ^ p *
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ 2 ≤
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ α *
        perim (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ p := by
    have hm := mul_le_mul_of_nonneg_left hper_pow (Real.rpow_nonneg hvol_pos.le α)
    rw [hL_rpow] at hm
    have hvol2 : volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ α *
        (((d : ℝ) * omega d ^ ((d : ℝ)⁻¹)) ^ p *
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ (2 - α)) =
        ((d : ℝ) * omega d ^ ((d : ℝ)⁻¹)) ^ p *
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ 2 := by
      have ha2 : volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ α *
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ (2 - α) =
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ 2 := by
        rw [← Real.rpow_add hvol_pos, show α + (2 - α) = (2 : ℝ) by ring, Real.rpow_two]
      calc volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ α *
            (((d : ℝ) * omega d ^ ((d : ℝ)⁻¹)) ^ p *
              volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ (2 - α))
          = ((d : ℝ) * omega d ^ ((d : ℝ)⁻¹)) ^ p *
              (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ α *
                volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ (2 - α)) := by ring
        _ = _ := by rw [ha2]
    linarith
  have hden_pos : 0 < ((d : ℝ) * omega d ^ ((d : ℝ)⁻¹)) ^ p *
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ 2 :=
    mul_pos (Real.rpow_pos_of_pos (mul_pos hd_pos (Real.rpow_pos_of_pos (omega_pos d) _)) _)
      (sq_pos_of_pos hvol_pos)
  have hconst_eq : (((d : ℝ) * omega d ^ ((d : ℝ)⁻¹)) ^ p)⁻¹ =
      omega d ^ (2 - α) * ((d : ℝ) * omega d) ^ ((d : ℝ) * (α - 2) / ((d : ℝ) - 1)) := by
    rw [Real.mul_rpow hd_pos.le (Real.rpow_nonneg (omega_pos d).le _),
      Real.mul_rpow hd_pos.le (omega_pos d).le, ← Real.rpow_mul (omega_pos d).le,
      mul_inv, ← Real.rpow_neg hd_pos.le, ← Real.rpow_neg (omega_pos d).le]
    have hneg_p : -p = (d : ℝ) * (α - 2) / ((d : ℝ) - 1) := by dsimp only [p]; ring
    rw [hneg_p, mul_left_comm, ← Real.rpow_add (omega_pos d)]
    congr 2; dsimp only [p]; field_simp [hd_pos.ne', hd1]; ring
  rw [G_alpha_def, G_def]
  change T_paper Ω * newtonCap (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) /
      (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ α *
        perim (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ p) ≤ _
  calc T_paper Ω * newtonCap (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) /
        (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ α *
          perim (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ p)
      ≤ T_paper Ω * newtonCap (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) /
          (((d : ℝ) * omega d ^ ((d : ℝ)⁻¹)) ^ p *
            volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ 2) :=
        div_le_div_of_nonneg_left (mul_nonneg (T_paper_nonneg Ω) (newtonCap_nonneg _))
          hden_pos hden_lb
    _ = (T_paper Ω * newtonCap (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) /
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ 2) *
          (((d : ℝ) * omega d ^ ((d : ℝ)⁻¹)) ^ p)⁻¹ := by ring
    _ = _ := by rw [hconst_eq]

/-- **Theorem 6(i), upper bound (`(e89)`)**: for `d ≥ 3`, `0 ≤ α ≤ 2`, and any open ellipsoid
`Ω ∈ 𝔈_d`, `G_α(Ω) ≤ G_α(B_1)`. -/
theorem the6_i_ellipsoid_le {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (_hα0 : 0 ≤ α) (hα2 : α ≤ 2)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpenEllipsoid Ω) :
    G_alpha α Ω ≤ G_alpha α (TauCeti.PDE.ballOpen (d := d) 0 1) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 := G_alpha_le_mul_G_of_admissible hd hα2 hΩ.isAdmissibleConvex
  have h2 := the2_i_ellipsoid_le hd hΩ
  have hc : 0 ≤ omega d ^ (2 - α) * ((d : ℝ) * omega d) ^ ((d : ℝ) * (α - 2) / ((d : ℝ) - 1)) :=
    mul_nonneg (Real.rpow_nonneg (omega_pos d).le _)
      (Real.rpow_nonneg (mul_nonneg (by linarith) (omega_pos d).le) _)
  calc G_alpha α Ω
      ≤ G Ω * (omega d ^ (2 - α) *
          ((d : ℝ) * omega d) ^ ((d : ℝ) * (α - 2) / ((d : ℝ) - 1))) := h1
    _ ≤ G (TauCeti.PDE.ballOpen (d := d) 0 1) * (omega d ^ (2 - α) *
          ((d : ℝ) * omega d) ^ ((d : ℝ) * (α - 2) / ((d : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_right h2 hc
    _ = G_alpha α (TauCeti.PDE.ballOpen (d := d) 0 1) := by
        rw [G_alpha_ballOpen hd α 0 zero_lt_one]; ring

/-- **Theorem 6(i), equality characterization (`(e89)`)**: for `d ≥ 3`, `0 ≤ α ≤ 2`, and
`Ω ∈ 𝔈_d`, `G_α(Ω) = G_α(B_1)` if and only if `Ω` is a ball. -/
theorem the6_i_ellipsoid_eq_iff {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (_hα0 : 0 ≤ α) (hα2 : α ≤ 2)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpenEllipsoid Ω) :
    G_alpha α Ω = G_alpha α (TauCeti.PDE.ballOpen (d := d) 0 1) ↔ IsBall Ω := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  constructor
  · intro heq
    have hc_pos : 0 < omega d ^ (2 - α) *
        ((d : ℝ) * omega d) ^ ((d : ℝ) * (α - 2) / ((d : ℝ) - 1)) :=
      mul_pos (Real.rpow_pos_of_pos (omega_pos d) _)
        (Real.rpow_pos_of_pos (mul_pos (by linarith) (omega_pos d)) _)
    have h1 := G_alpha_le_mul_G_of_admissible hd hα2 hΩ.isAdmissibleConvex
    have h2 := the2_i_ellipsoid_le hd hΩ
    have hG_eq : G Ω = G (TauCeti.PDE.ballOpen (d := d) 0 1) := by
      have hmul : G (TauCeti.PDE.ballOpen (d := d) 0 1) * (omega d ^ (2 - α) *
            ((d : ℝ) * omega d) ^ ((d : ℝ) * (α - 2) / ((d : ℝ) - 1))) =
          G Ω * (omega d ^ (2 - α) *
            ((d : ℝ) * omega d) ^ ((d : ℝ) * (α - 2) / ((d : ℝ) - 1))) := by
        have hball : G (TauCeti.PDE.ballOpen (d := d) 0 1) * (omega d ^ (2 - α) *
              ((d : ℝ) * omega d) ^ ((d : ℝ) * (α - 2) / ((d : ℝ) - 1))) =
            G_alpha α (TauCeti.PDE.ballOpen (d := d) 0 1) := by
          rw [G_alpha_ballOpen hd α 0 zero_lt_one]; ring
        have hm := mul_le_mul_of_nonneg_right h2 hc_pos.le
        linarith
      exact ((mul_right_cancel₀ hc_pos.ne') hmul).symm
    exact (the2_i_ellipsoid_eq_iff hd hΩ).1 hG_eq
  · intro hb; exact G_alpha_eq_of_isBall hd α hb

/-- **Theorem 6(i), supremum form (`(e89)`)**: for `d ≥ 3` and `0 ≤ α ≤ 2`,
`sup_{Ω ∈ 𝔈_d} G_α(Ω) = G_α(B_1)`. -/
theorem the6_i_sSup_ellipsoids {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2) :
    sSup {x : ℝ | ∃ Ω : Opens (EuclideanSpace ℝ (Fin d)), IsOpenEllipsoid Ω ∧ G_alpha α Ω = x} =
      G_alpha α (TauCeti.PDE.ballOpen (d := d) 0 1) := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨G_alpha α (TauCeti.PDE.ballOpen (d := d) 0 1),
        TauCeti.PDE.ballOpen (d := d) 0 1,
        ((isBall_iff _).2 ⟨0, 1, zero_lt_one, rfl⟩).isOpenEllipsoid, rfl⟩ ?_
    rintro _ ⟨Ω, hΩ, rfl⟩; exact the6_i_ellipsoid_le hd hα0 hα2 hΩ
  · refine le_csSup ?_ ⟨TauCeti.PDE.ballOpen (d := d) 0 1,
        ((isBall_iff _).2 ⟨0, 1, zero_lt_one, rfl⟩).isOpenEllipsoid, rfl⟩
    exact ⟨G_alpha α (TauCeti.PDE.ballOpen (d := d) 0 1), fun _ ⟨_, hΩ, heq⟩ ↦
      heq ▸ the6_i_ellipsoid_le hd hα0 hα2 hΩ⟩

/-- **Theorem 6(ii) (`(e81)`)**: for `d ≥ 3`, `0 ≤ α ≤ 2`, and any admissible convex set `Ω`,
`G_α(Ω) ≤ d^{2d} G_α(B_1)`. -/
theorem the6_ii_convex_le {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (_hα0 : 0 ≤ α) (hα2 : α ≤ 2)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (hΩ : IsAdmissibleConvex Ω) :
    G_alpha α Ω ≤ (d : ℝ) ^ (2 * d) * G_alpha α (TauCeti.PDE.ballOpen (d := d) 0 1) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 := G_alpha_le_mul_G_of_admissible hd hα2 hΩ
  have h2 := the2_ii_convex_le hd hΩ
  have hc : 0 ≤ omega d ^ (2 - α) * ((d : ℝ) * omega d) ^ ((d : ℝ) * (α - 2) / ((d : ℝ) - 1)) :=
    mul_nonneg (Real.rpow_nonneg (omega_pos d).le _)
      (Real.rpow_nonneg (mul_nonneg (by linarith) (omega_pos d).le) _)
  calc G_alpha α Ω
      ≤ G Ω * (omega d ^ (2 - α) *
          ((d : ℝ) * omega d) ^ ((d : ℝ) * (α - 2) / ((d : ℝ) - 1))) := h1
    _ ≤ ((d : ℝ) ^ (2 * d) * G (TauCeti.PDE.ballOpen (d := d) 0 1)) * (omega d ^ (2 - α) *
          ((d : ℝ) * omega d) ^ ((d : ℝ) * (α - 2) / ((d : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_right h2 hc
    _ = (d : ℝ) ^ (2 * d) * G_alpha α (TauCeti.PDE.ballOpen (d := d) 0 1) := by
        rw [G_alpha_ballOpen hd α 0 zero_lt_one]; ring

/-- **Theorem 6(ii), supremum form (`(e81)`)**: for `d ≥ 3` and `0 ≤ α ≤ 2`,
`sup {G_α(Ω) | Ω nonempty, open, bounded, convex} ≤ d^{2d} G_α(B_1)`. -/
theorem the6_ii_sSup_le {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2) :
    sSup {x : ℝ | ∃ Ω : Opens (EuclideanSpace ℝ (Fin d)), IsAdmissibleConvex Ω ∧ G_alpha α Ω = x} ≤
      (d : ℝ) ^ (2 * d) * G_alpha α (TauCeti.PDE.ballOpen (d := d) 0 1) := by
  refine csSup_le ⟨G_alpha α (TauCeti.PDE.ballOpen (d := d) 0 1),
      TauCeti.PDE.ballOpen (d := d) 0 1,
      ((isBall_iff _).2 ⟨0, 1, zero_lt_one, rfl⟩).isAdmissibleConvex, rfl⟩ ?_
  rintro _ ⟨Ω, hΩ, rfl⟩; exact the6_ii_convex_le hd hα0 hα2 hΩ

/-! ### 2. Aspect-Ratio Bound and Maximizer Existence: Theorem 6(iii) -/

private lemma convex_G_alpha_aspect_bound {d : ℕ} (hd : 3 ≤ d) {α : ℝ}
    (_hα0 : 0 ≤ α) (hα2 : α < 2) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsAdmissibleConvex Ω)
    (hG_ge : G_alpha α (TauCeti.PDE.ballOpen (d := d) 0 1) ≤ G_alpha α Ω) :
    Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin d))) /
        Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d))) ≤
      2 * (d : ℝ) ^ ((2 * (d : ℝ) ^ 2 + 2 * d - 2 * d * α + 2 - α) / (2 - α)) := by
  have : NeZero d := ⟨by omega⟩
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h2a : 0 < 2 - α := by linarith
  obtain ⟨hΩ_ne, hΩ_bdd, hΩ_conv⟩ := (isAdmissibleConvex_iff Ω).1 hΩ
  have hvol_pos := volume_real_pos_of_admissible hΩ
  have hper_pos := perim_convex_pos (by omega) hΩ
  have hr_pos : 0 < Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    Convex.inradius_pos_of_isOpen Ω.isOpen hΩ_ne hΩ_bdd
  have hper_inr := Convex.volume_real_le_inradius_mul_perimeter Ω.isOpen hΩ_bdd hΩ_conv hΩ_ne
  rw [← perim_def] at hper_inr
  let q : ℝ := (2 - α) / ((d : ℝ) - 1)
  have hq : 0 < q := div_pos h2a hd1
  have h_e84 : G_alpha α Ω ≤ (d : ℝ) ^ (2 * d) * G (TauCeti.PDE.ballOpen (d := d) 0 1) *
      (Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ d /
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) ^ q := by
    have hP_lb : volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) /
        Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d))) ≤
        perim (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      (div_le_iff₀ hr_pos).2 (hper_inr.trans_eq (mul_comm _ _))
    have hP_rpow : perim (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ (-((d : ℝ) * q)) ≤
        (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) /
          Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d)))) ^ (-((d : ℝ) * q)) :=
      Real.rpow_le_rpow_of_nonpos (div_pos hvol_pos hr_pos) hP_lb
        (neg_nonpos.2 (mul_nonneg hd_pos.le hq.le))
    have h_per_eq : (perim (Ω : Set (EuclideanSpace ℝ (Fin d))) ^
          ((d : ℝ) * (2 - α) / ((d : ℝ) - 1)))⁻¹ =
        perim (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ (-((d : ℝ) * q)) := by
      rw [Real.rpow_neg (perim_nonneg _)]; congr 2; dsimp only [q]; ring
    have h_ratio_eq : volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ (2 - α) *
        (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) /
          Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d)))) ^ (-((d : ℝ) * q)) =
        (Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ d /
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) ^ q := by
      rw [Real.div_rpow hvol_pos.le hr_pos.le, Real.rpow_neg hvol_pos.le,
        Real.rpow_neg hr_pos.le,
        Real.div_rpow (pow_nonneg hr_pos.le d) hvol_pos.le, ← Real.rpow_natCast _ d,
        ← Real.rpow_mul hr_pos.le]
      have hV_exp : volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ (2 - α) *
          (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ ((d : ℝ) * q))⁻¹ =
          (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ q)⁻¹ := by
        rw [← Real.rpow_neg hvol_pos.le, ← Real.rpow_add hvol_pos,
          show (2 - α) + -((d : ℝ) * q) = -q by dsimp only [q]; field_simp [hd1.ne']; ring,
          Real.rpow_neg hvol_pos.le]
      rw [div_eq_mul_inv _ (Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ ((d : ℝ) * q))⁻¹,
        inv_inv, ← mul_assoc, hV_exp, mul_comm, ← div_eq_mul_inv]
    have hG_bound := the2_ii_convex_le hd hΩ
    have hG_alpha_eq : G_alpha α Ω = G Ω *
        (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ (2 - α) *
          (perim (Ω : Set (EuclideanSpace ℝ (Fin d))) ^
            ((d : ℝ) * (2 - α) / ((d : ℝ) - 1)))⁻¹) := by
      rw [G_alpha_def, G_def]
      have hv_split : volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ 2 =
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ α *
            volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ (2 - α) := by
        rw [← Real.rpow_add hvol_pos, show α + (2 - α) = (2 : ℝ) by ring, Real.rpow_two]
      have hne_v : volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ (2 - α) ≠ 0 :=
        (Real.rpow_pos_of_pos hvol_pos _).ne'
      have hne_va : volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ α ≠ 0 :=
        (Real.rpow_pos_of_pos hvol_pos _).ne'
      have hne_p : perim (Ω : Set (EuclideanSpace ℝ (Fin d))) ^
          ((d : ℝ) * (2 - α) / ((d : ℝ) - 1)) ≠ 0 :=
        (Real.rpow_pos_of_pos hper_pos _).ne'
      field_simp [hne_v, hne_va, hne_p]
      rw [hv_split]; ring
    calc G_alpha α Ω
        = G Ω * (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ (2 - α) *
            perim (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ (-((d : ℝ) * q))) := by
            rw [hG_alpha_eq, h_per_eq]
      _ ≤ ((d : ℝ) ^ (2 * d) * G (TauCeti.PDE.ballOpen (d := d) 0 1)) *
            (Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ d /
              volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) ^ q := by
          rw [← h_ratio_eq]
          exact mul_le_mul hG_bound
            (mul_le_mul_of_nonneg_left hP_rpow (Real.rpow_nonneg hvol_pos.le _))
            (mul_nonneg (Real.rpow_nonneg hvol_pos.le _)
              (Real.rpow_nonneg (perim_nonneg _) _))
            (mul_nonneg (pow_nonneg hd_pos.le _) (G_nonneg _))
      _ = _ := by ring
  have hGB1_pos : 0 < G (TauCeti.PDE.ballOpen (d := d) 0 1) := by
    rw [G_ballOpen hd 0 zero_lt_one]
    exact div_pos (mul_pos (kappa_pos hd) (tau_pos (by omega))) (sq_pos_of_pos (omega_pos d))
  have h_e85 : (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) /
        Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ d) ^ q ≤
      (d : ℝ) ^ (2 * d) * ((d : ℝ) ^ d * omega d) ^ q := by
    have hball_eq : G_alpha α (TauCeti.PDE.ballOpen (d := d) 0 1) =
        G (TauCeti.PDE.ballOpen (d := d) 0 1) * ((d : ℝ) ^ d * omega d) ^ (-q) := by
      rw [G_alpha_ballOpen hd α 0 zero_lt_one,
        Real.mul_rpow (pow_nonneg hd_pos.le d) (omega_pos d).le,
        Real.mul_rpow hd_pos.le (omega_pos d).le,
        Real.rpow_neg (pow_nonneg hd_pos.le d),
        Real.rpow_neg (omega_pos d).le]
      have hdq : ((d : ℝ) ^ d) ^ q = (d : ℝ) ^ ((d : ℝ) * (2 - α) / ((d : ℝ) - 1)) := by
        rw [← Real.rpow_natCast _ d, ← Real.rpow_mul hd_pos.le]; congr 1; dsimp only [q]; ring
      have hneg_dq : (d : ℝ) ^ ((d : ℝ) * (α - 2) / ((d : ℝ) - 1)) =
          ((d : ℝ) ^ ((d : ℝ) * (2 - α) / ((d : ℝ) - 1)))⁻¹ := by
        rw [← Real.rpow_neg hd_pos.le]; congr 1; ring
      have hneg_omq : omega d ^ ((d : ℝ) * (α - 2) / ((d : ℝ) - 1)) =
          (omega d ^ ((d : ℝ) * (2 - α) / ((d : ℝ) - 1)))⁻¹ := by
        rw [← Real.rpow_neg (omega_pos d).le]; congr 1; ring
      have hom_exp : omega d ^ (2 - α) * (omega d ^ ((d : ℝ) * (2 - α) / ((d : ℝ) - 1)))⁻¹ =
          (omega d ^ q)⁻¹ := by
        rw [← Real.rpow_neg (omega_pos d).le, ← Real.rpow_neg (omega_pos d).le,
          ← Real.rpow_add (omega_pos d)]
        congr 1; dsimp only [q]; field_simp [hd1.ne']; ring
      rw [hneg_dq, hneg_omq, mul_assoc, mul_left_comm (omega d ^ (2 - α)), hom_exp, ← hdq]
    have h_ratio_pos : 0 < Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ d /
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      div_pos (pow_pos hr_pos d) hvol_pos
    have h_inv_ratio : (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) /
          Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ d) ^ q =
        ((Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ d /
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) ^ q)⁻¹ := by
      rw [← inv_div (Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ d)
          (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))),
        Real.inv_rpow h_ratio_pos.le]
    have hineq : G (TauCeti.PDE.ballOpen (d := d) 0 1) * ((d : ℝ) ^ d * omega d) ^ (-q) ≤
        (d : ℝ) ^ (2 * d) * G (TauCeti.PDE.ballOpen (d := d) 0 1) *
          (Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ d /
            volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) ^ q :=
      hball_eq ▸ (hG_ge.trans h_e84)
    have hineq2 : ((d : ℝ) ^ d * omega d) ^ (-q) ≤
        (d : ℝ) ^ (2 * d) * (Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ d /
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) ^ q := by
      nlinarith [hGB1_pos]
    rw [Real.rpow_neg (mul_nonneg (pow_nonneg hd_pos.le d) (omega_pos d).le)] at hineq2
    rw [h_inv_ratio]
    have hp1 : 0 < ((d : ℝ) ^ d * omega d) ^ q :=
      Real.rpow_pos_of_pos (mul_pos (pow_pos hd_pos d) (omega_pos d)) _
    have hp2 : 0 < (Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ d /
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) ^ q :=
      Real.rpow_pos_of_pos h_ratio_pos _
    refine (inv_le_iff_one_le_mul₀ hp2).2 ?_
    have hmul := mul_le_mul_of_nonneg_left hineq2 hp1.le
    rw [mul_inv_cancel₀ hp1.ne'] at hmul
    calc 1 ≤ ((d : ℝ) ^ d * omega d) ^ q * ((d : ℝ) ^ (2 * d) *
          (Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ d /
            volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) ^ q) := hmul
      _ = (d : ℝ) ^ (2 * d) * ((d : ℝ) ^ d * omega d) ^ q *
          (Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ d /
            volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) ^ q := by ring
  obtain ⟨g, a, ha, ha_anti, h_in, h_out⟩ :=
    Convex.exists_affineIsometryEquiv_john_ellipsoid Ω.isOpen hΩ_bdd hΩ_conv hΩ_ne
  let E₁ : Opens (EuclideanSpace ℝ (Fin d)) :=
    TorsionalRigidity.mapOpens g (TorsionalRigidity.openEllipsoidOpen ((d : ℝ)⁻¹ • a))
  let E₂ : Opens (EuclideanSpace ℝ (Fin d)) :=
    TorsionalRigidity.mapOpens g (TorsionalRigidity.openEllipsoidOpen a)
  have hE₂_bdd : Bornology.IsBounded (E₂ : Set (EuclideanSpace ℝ (Fin d))) :=
    TorsionalRigidity.isBounded_mapOpens g (TorsionalRigidity.isBounded_openEllipsoidOpen ha)
  have hsub₁ : E₁ ≤ Ω := fun x hx ↦ by
    rw [TorsionalRigidity.mem_mapOpens, TorsionalRigidity.mem_openEllipsoidOpen] at hx
    exact h_in ⟨g.symm x, by simpa [Convex.mem_openEllipsoid] using hx, g.apply_symm_apply x⟩
  have hsub₂ : Ω ≤ E₂ := fun x hx ↦ by
    rw [TorsionalRigidity.mem_mapOpens, TorsionalRigidity.mem_openEllipsoidOpen]
    obtain ⟨y, hy, hyx⟩ := h_out hx
    rw [Convex.mem_openEllipsoid] at hy
    simpa [← hyx] using hy
  let i0 : Fin d := 0
  let id_last : Fin d := ⟨d - 1, by omega⟩
  have ha0_sup : Finset.univ.sup' Finset.univ_nonempty a = a i0 :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ha_anti (Fin.zero_le i))
      (Finset.le_sup' a (Finset.mem_univ i0))
  have had_inf : Finset.univ.inf' Finset.univ_nonempty a = a id_last :=
    le_antisymm (Finset.inf'_le a (Finset.mem_univ id_last))
      (Finset.le_inf' _ _ fun i _ ↦
        ha_anti (Fin.le_iff_val_le_val.2 (Nat.le_sub_one_of_lt i.isLt)))
  have h_e87 : (d : ℝ)⁻¹ ^ d * omega d * (a id_last ^ (d - 1) * a i0) ≤
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    have hvol1 : (d : ℝ)⁻¹ ^ d * omega d * ∏ i : Fin d, a i ≤
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
      have hm : volume.real (E₁ : Set (EuclideanSpace ℝ (Fin d))) ≤
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
        measureReal_mono hsub₁ hΩ_bdd.measure_lt_top.ne
      have hsm : (d : ℝ)⁻¹ • a = fun i ↦ (d : ℝ)⁻¹ * a i := rfl
      rw [TorsionalRigidity.volume_real_mapOpens, hsm,
        TorsionalRigidity.volume_real_openEllipsoidOpen (fun i ↦ mul_pos (inv_pos.2 hd_pos) (ha i)),
        ← omega_def] at hm
      have hpr : ∏ i : Fin d, (d : ℝ)⁻¹ * a i = (d : ℝ)⁻¹ ^ d * ∏ i : Fin d, a i := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hpr] at hm; linarith only [hm]
    have hprod_lb : a id_last ^ (d - 1) * a i0 ≤ ∏ i : Fin d, a i := by
      have hi0_ne : i0 ≠ id_last := by simp [i0, id_last, Fin.ext_iff]; omega
      have h_er := Finset.prod_le_prod₀ (fun _ _ ↦ (ha _).le) fun i (_ : i ∈ Finset.univ.erase i0) ↦
        ha_anti (Fin.le_iff_val_le_val.2 (Nat.le_sub_one_of_lt i.isLt) : i ≤ id_last)
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_fin] at h_er
      calc a id_last ^ (d - 1) * a i0
          ≤ (∏ i ∈ Finset.univ.erase i0, a i) * a i0 := mul_le_mul_of_nonneg_right h_er (ha i0).le
        _ = a i0 * ∏ i ∈ Finset.univ.erase i0, a i := by ring
        _ = ∏ i : Fin d, a i := Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i0)
    exact (mul_le_mul_of_nonneg_left hprod_lb
      (mul_nonneg (pow_nonneg (inv_nonneg.2 hd_pos.le) d) (omega_pos d).le)).trans hvol1
  have h_e88 : Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d))) ≤ a id_last := by
    calc Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d)))
        ≤ Convex.inradius (E₂ : Set (EuclideanSpace ℝ (Fin d))) :=
          inradius_mono_of_isBounded hE₂_bdd hsub₂
      _ = Convex.inradius (TorsionalRigidity.openEllipsoidOpen a :
            Set (EuclideanSpace ℝ (Fin d))) := by
          dsimp only [E₂]
          rw [TorsionalRigidity.coe_mapOpens,
            Convex.inradius_image_of_isometry g.isometry g.bijective]
      _ = a id_last := by
          rw [TorsionalRigidity.coe_openEllipsoidOpen, Convex.inradius_openEllipsoid ha,
            had_inf]
  have ha0_pos : 0 < a i0 := ha i0
  have had_pos : 0 < a id_last := ha id_last
  have h_ratio_lb : ((d : ℝ) ^ d)⁻¹ * omega d * (a i0 / a id_last) ≤
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) /
        Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ d := by
    have hid_pow : a id_last ^ d = a id_last ^ (d - 1) * a id_last := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
    have hnum_eq : ((d : ℝ) ^ d)⁻¹ * omega d * (a i0 / a id_last) =
        ((d : ℝ)⁻¹ ^ d * omega d * (a id_last ^ (d - 1) * a i0)) / a id_last ^ d := by
      rw [hid_pow, inv_pow]
      have h1 : a id_last ≠ 0 := had_pos.ne'
      have h2 : a id_last ^ (d - 1) ≠ 0 := pow_ne_zero _ h1
      field_simp [h1, h2]
    rw [hnum_eq]
    exact div_le_div₀ hvol_pos.le h_e87 (pow_pos hr_pos d) (pow_le_pow_left₀ hr_pos.le h_e88 d)
  have h_pow_q : (((d : ℝ) ^ d)⁻¹ * omega d * (a i0 / a id_last)) ^ q ≤
      (d : ℝ) ^ (2 * d) * ((d : ℝ) ^ d * omega d) ^ q :=
    (Real.rpow_le_rpow
      (mul_nonneg (mul_nonneg (inv_nonneg.2 (pow_pos hd_pos d).le) (omega_pos d).le)
        (div_pos ha0_pos had_pos).le)
      h_ratio_lb hq.le).trans h_e85
  have h_bd_q : (a i0 / a id_last) ^ q ≤ (d : ℝ) ^ (2 * (d : ℝ) * (1 + q)) := by
    have hlhs : (((d : ℝ) ^ d)⁻¹ * omega d * (a i0 / a id_last)) ^ q =
        ((d : ℝ) ^ d) ^ (-q) * omega d ^ q * (a i0 / a id_last) ^ q := by
      rw [Real.mul_rpow (mul_nonneg (inv_nonneg.2 (pow_pos hd_pos d).le) (omega_pos d).le)
          (div_pos ha0_pos had_pos).le,
        Real.mul_rpow (inv_nonneg.2 (pow_pos hd_pos d).le) (omega_pos d).le,
        Real.inv_rpow (pow_pos hd_pos d).le,
        ← Real.rpow_neg (pow_pos hd_pos d).le]
    have hrhs : (d : ℝ) ^ (2 * d) * ((d : ℝ) ^ d * omega d) ^ q =
        ((d : ℝ) ^ (2 * d) * ((d : ℝ) ^ d) ^ q) * omega d ^ q := by
      rw [Real.mul_rpow (pow_pos hd_pos d).le (omega_pos d).le]; ring
    rw [hlhs, hrhs] at h_pow_q
    have homq_pos : 0 < omega d ^ q := Real.rpow_pos_of_pos (omega_pos d) q
    have h1 : ((d : ℝ) ^ d) ^ (-q) * (a i0 / a id_last) ^ q ≤
        (d : ℝ) ^ (2 * d) * ((d : ℝ) ^ d) ^ q :=
      le_of_mul_le_mul_right (by linarith) homq_pos
    have hddq_pos : 0 < ((d : ℝ) ^ d) ^ q := Real.rpow_pos_of_pos (pow_pos hd_pos d) q
    have h2 := mul_le_mul_of_nonneg_left h1 hddq_pos.le
    have hcancel : ((d : ℝ) ^ d) ^ q * (((d : ℝ) ^ d) ^ (-q) * (a i0 / a id_last) ^ q) =
        (a i0 / a id_last) ^ q := by
      rw [← mul_assoc, ← Real.rpow_add (pow_pos hd_pos d), add_neg_cancel, Real.rpow_zero,
        one_mul]
    rw [hcancel] at h2
    refine h2.trans_eq ?_
    have hpow_eq : ((d : ℝ) ^ d) ^ q = (d : ℝ) ^ ((d : ℝ) * q) := by
      rw [← Real.rpow_natCast (d : ℝ) d, ← Real.rpow_mul hd_pos.le]
    have h2d_eq : (d : ℝ) ^ (2 * d) = (d : ℝ) ^ (2 * (d : ℝ)) := by
      rw [← Real.rpow_natCast (d : ℝ) (2 * d)]; congr 1; push_cast; ring
    rw [hpow_eq, h2d_eq, ← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos]
    congr 1; ring
  have h_bd_ratio : a i0 / a id_last ≤ (d : ℝ) ^ (2 * (d : ℝ) * ((d : ℝ) + 1 - α) / (2 - α)) := by
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg (div_pos ha0_pos had_pos).le q) h_bd_q
      (inv_pos.2 hq).le
    rw [← Real.rpow_mul (div_pos ha0_pos had_pos).le, mul_inv_cancel₀ hq.ne', Real.rpow_one,
      ← Real.rpow_mul hd_pos.le] at hp
    refine hp.trans_eq ?_
    congr 1; dsimp only [q]; field_simp [hd1.ne', h2a.ne']; ring
  have hdiam_Ω : Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin d))) ≤ 2 * a i0 := by
    calc Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin d)))
        ≤ Metric.diam (E₂ : Set (EuclideanSpace ℝ (Fin d))) := Metric.diam_mono hsub₂ hE₂_bdd
      _ = Metric.diam (TorsionalRigidity.openEllipsoidOpen a : Set (EuclideanSpace ℝ (Fin d))) := by
          dsimp only [E₂]
          rw [TorsionalRigidity.coe_mapOpens, g.isometry.diam_image]
      _ = 2 * a i0 := by
          rw [TorsionalRigidity.coe_openEllipsoidOpen, Convex.diam_openEllipsoid ha, ha0_sup]
  have hinr_Ω : (d : ℝ)⁻¹ * a id_last ≤ Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    calc (d : ℝ)⁻¹ * a id_last
        ≤ Finset.univ.inf' Finset.univ_nonempty ((d : ℝ)⁻¹ • a) :=
          Finset.le_inf' _ _ fun i _ ↦ by
            simp only [Pi.smul_apply, smul_eq_mul]
            exact mul_le_mul_of_nonneg_left
              (ha_anti (Fin.le_iff_val_le_val.2 (Nat.le_sub_one_of_lt i.isLt)))
              (inv_pos.2 hd_pos).le
      _ = Convex.inradius (E₁ : Set (EuclideanSpace ℝ (Fin d))) := by
          dsimp only [E₁]
          have hsm : (d : ℝ)⁻¹ • a = fun i ↦ (d : ℝ)⁻¹ * a i := rfl
          rw [TorsionalRigidity.coe_mapOpens,
            Convex.inradius_image_of_isometry g.isometry g.bijective,
            TorsionalRigidity.coe_openEllipsoidOpen, hsm,
            Convex.inradius_openEllipsoid (fun i ↦ mul_pos (inv_pos.2 hd_pos) (ha i))]
      _ ≤ Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
          inradius_mono_of_isBounded hΩ_bdd hsub₁
  calc Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin d))) /
        Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d)))
      ≤ (2 * a i0) / ((d : ℝ)⁻¹ * a id_last) :=
        div_le_div₀ (mul_pos two_pos ha0_pos).le hdiam_Ω (mul_pos (inv_pos.2 hd_pos) had_pos)
          hinr_Ω
    _ = 2 * (d : ℝ) * (a i0 / a id_last) := by field_simp [hd_pos.ne', had_pos.ne']
    _ ≤ 2 * (d : ℝ) * (d : ℝ) ^ (2 * (d : ℝ) * ((d : ℝ) + 1 - α) / (2 - α)) :=
        mul_le_mul_of_nonneg_left h_bd_ratio (mul_nonneg two_pos.le hd_pos.le)
    _ = 2 * (d : ℝ) ^ ((2 * (d : ℝ) ^ 2 + 2 * d - 2 * d * α + 2 - α) / (2 - α)) := by
        rw [mul_assoc]; congr 1
        conv_lhs => lhs; rw [← Real.rpow_one (d : ℝ)]
        rw [← Real.rpow_add hd_pos]; congr 1; field_simp [h2a.ne']; ring

/-- **Theorem 6(iii), aspect-ratio bound for any maximizer (`(e82)`)**: if `d ≥ 3`, `0 ≤ α < 2`,
and `Ωα` maximizes `G_α` among admissible convex sets, then `diam(Ωα) / r(Ωα)` satisfies
`(e82)`. -/
theorem the6_iii_aspect_ratio_of_isMax {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α < 2)
    {Ωα : Opens (EuclideanSpace ℝ (Fin d))} (hΩα : IsAdmissibleConvex Ωα)
    (hmax : ∀ Ω : Opens (EuclideanSpace ℝ (Fin d)),
      IsAdmissibleConvex Ω → G_alpha α Ω ≤ G_alpha α Ωα) :
    Metric.diam (Ωα : Set (EuclideanSpace ℝ (Fin d))) /
        Convex.inradius (Ωα : Set (EuclideanSpace ℝ (Fin d))) ≤
      2 * (d : ℝ) ^ ((2 * (d : ℝ) ^ 2 + 2 * d - 2 * d * α + 2 - α) / (2 - α)) :=
  convex_G_alpha_aspect_bound hd hα0 hα2 hΩα
    (hmax (TauCeti.PDE.ballOpen 0 1) ((isBall_iff _).2 ⟨0, 1, zero_lt_one, rfl⟩).isAdmissibleConvex)

/-- **Theorem 6(iii) (`(e82)` and existence)**: if `d ≥ 3` and `0 ≤ α < 2`, then `G_α` attains
its supremum over nonempty open bounded convex sets at an admissible convex maximizer `Ωα`
satisfying the aspect-ratio bound `(e82)`. -/
theorem the6_iii {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α < 2) :
    ∃ Ωα : Opens (EuclideanSpace ℝ (Fin d)),
      IsAdmissibleConvex Ωα ∧
      G_alpha α Ωα =
        sSup {x : ℝ | ∃ Ω : Opens (EuclideanSpace ℝ (Fin d)),
          IsAdmissibleConvex Ω ∧ G_alpha α Ω = x} ∧
      (∀ Ω : Opens (EuclideanSpace ℝ (Fin d)),
        IsAdmissibleConvex Ω → G_alpha α Ω ≤ G_alpha α Ωα) ∧
      Metric.diam (Ωα : Set (EuclideanSpace ℝ (Fin d))) /
        Convex.inradius (Ωα : Set (EuclideanSpace ℝ (Fin d))) ≤
          2 * (d : ℝ) ^ ((2 * (d : ℝ) ^ 2 + 2 * d - 2 * d * α + 2 - α) / (2 - α)) := by
  have : NeZero d := ⟨by omega⟩
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h2a : 0 < 2 - α := by linarith
  let B₁ : Opens (EuclideanSpace ℝ (Fin d)) := TauCeti.PDE.ballOpen 0 1
  have hB₁_adm : IsAdmissibleConvex B₁ :=
    ((isBall_iff _).2 ⟨0, 1, zero_lt_one, rfl⟩).isAdmissibleConvex
  let S : Set ℝ :=
    {x : ℝ | ∃ Ω : Opens (EuclideanSpace ℝ (Fin d)), IsAdmissibleConvex Ω ∧ G_alpha α Ω = x}
  have hS_ne : S.Nonempty := ⟨G_alpha α B₁, B₁, hB₁_adm, rfl⟩
  have hS_bdd : BddAbove S := ⟨(d : ℝ) ^ (2 * d) * G_alpha α B₁, fun _ ⟨Ω, hΩ, heq⟩ ↦
    heq ▸ the6_ii_convex_le hd hα0 hα2.le hΩ⟩
  have hsup_ge : G_alpha α B₁ ≤ sSup S := le_csSup hS_bdd ⟨B₁, hB₁_adm, rfl⟩
  let M : ℝ := 2 * (d : ℝ) ^ ((2 * (d : ℝ) ^ 2 + 2 * d - 2 * d * α + 2 - α) / (2 - α))
  rcases eq_or_lt_of_le hsup_ge with h_eq | h_lt
  · refine ⟨B₁, hB₁_adm, h_eq, fun Ω hΩ ↦ ?_, ?_⟩
    · rw [h_eq]; exact le_csSup hS_bdd ⟨Ω, hΩ, rfl⟩
    · exact the6_iii_aspect_ratio_of_isMax hd hα0 hα2 hB₁_adm fun Ω hΩ ↦
        by rw [h_eq]; exact le_csSup hS_bdd ⟨Ω, hΩ, rfl⟩
  · obtain ⟨u, -, hu_tend, hu_mem⟩ := exists_seq_tendsto_sSup hS_ne hS_bdd
    have h_ev : ∃ N : ℕ, ∀ n ≥ N, G_alpha α B₁ < u n := by
      have hnhd := Metric.tendsto_atTop.1 hu_tend ((sSup S - G_alpha α B₁) / 2) (by linarith)
      obtain ⟨N, hN⟩ := hnhd
      refine ⟨N, fun n hn ↦ ?_⟩
      have h1 := hN n hn
      rw [Real.dist_eq, abs_lt] at h1
      linarith
    obtain ⟨N, hN⟩ := h_ev
    have hu_mem' : ∀ n, ∃ Ω : Opens (EuclideanSpace ℝ (Fin d)),
        IsAdmissibleConvex Ω ∧ G_alpha α Ω = u (n + N) := fun n ↦ hu_mem (n + N)
    choose Ωₙ hΩₙ_adm hΩₙ_eq using hu_mem'
    have hΩₙ_ge : ∀ n, G_alpha α B₁ ≤ G_alpha α (Ωₙ n) := fun n ↦ by
      rw [hΩₙ_eq n]; exact (hN (n + N) (Nat.le_add_left N n)).le
    let t : ℕ → ℝ := fun n ↦ (Convex.inradius (Ωₙ n : Set (EuclideanSpace ℝ (Fin d))))⁻¹
    have ht_pos : ∀ n, 0 < t n := fun n ↦ by
      obtain ⟨hne, hbdd, _⟩ := (isAdmissibleConvex_iff _).1 (hΩₙ_adm n)
      exact inv_pos.2 (Convex.inradius_pos_of_isOpen (Ωₙ n).isOpen hne hbdd)
    let Ωs : ℕ → Opens (EuclideanSpace ℝ (Fin d)) := fun n ↦ scaleOpens (t n) (Ωₙ n)
    have hΩs_adm : ∀ n, IsAdmissibleConvex (Ωs n) := fun n ↦ by
      obtain ⟨hne, hbdd, hconv⟩ := (isAdmissibleConvex_iff _).1 (hΩₙ_adm n)
      exact (isAdmissibleConvex_iff _).2 ⟨nonempty_scaleOpens (ht_pos n) hne,
        isBounded_scaleOpens (ht_pos n) hbdd, convex_scaleOpens (ht_pos n) hconv⟩
    have hΩs_inr : ∀ n, 1 ≤ Convex.inradius (Ωs n : Set (EuclideanSpace ℝ (Fin d))) := fun n ↦ by
      obtain ⟨hne, hbdd, _⟩ := (isAdmissibleConvex_iff _).1 (hΩₙ_adm n)
      have hr := Convex.inradius_pos_of_isOpen (Ωₙ n).isOpen hne hbdd
      dsimp only [Ωs, t]
      rw [coe_scaleOpens (ht_pos n), Set.image_smul, Convex.inradius_smul (ht_pos n),
        inv_mul_cancel₀ hr.ne']
    have hΩs_diam : ∀ n, Metric.diam (Ωs n : Set (EuclideanSpace ℝ (Fin d))) ≤ M := fun n ↦ by
      obtain ⟨hne, hbdd, _⟩ := (isAdmissibleConvex_iff _).1 (hΩₙ_adm n)
      have hr := Convex.inradius_pos_of_isOpen (Ωₙ n).isOpen hne hbdd
      dsimp only [Ωs, t]
      rw [diam_scaleOpens (ht_pos n), inv_mul_eq_div]
      exact convex_G_alpha_aspect_bound hd hα0 hα2 (hΩₙ_adm n) (hΩₙ_ge n)
    obtain ⟨xseq, φ, Ω, hφ, hΩ_adm, _, hΩ_ball, _, htend_Ω⟩ :=
      exists_blaschke_limit_of_bounds hΩs_adm (r₀ := 1) (M := M) zero_lt_one hΩs_inr hΩs_diam
    obtain ⟨hΩ_ne, hΩ_bdd, hΩ_conv⟩ := (isAdmissibleConvex_iff Ω).1 hΩ_adm
    let Ω' : ℕ → Opens (EuclideanSpace ℝ (Fin d)) := fun k ↦
      TorsionalRigidity.mapOpens (AffineIsometryEquiv.vaddConst ℝ (-xseq (φ k))) (Ωs (φ k))
    have hΩ'_adm : ∀ k, IsAdmissibleConvex (Ω' k) := fun k ↦ by
      obtain ⟨hk_ne, hk_bdd, hk_conv⟩ := (isAdmissibleConvex_iff _).1 (hΩs_adm (φ k))
      exact (isAdmissibleConvex_iff _).2
        ⟨TorsionalRigidity.nonempty_mapOpens _ hk_ne,
         TorsionalRigidity.isBounded_mapOpens _ hk_bdd,
         TorsionalRigidity.convex_mapOpens _ hk_conv⟩
    have hcl_ball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((1 : ℝ) / 2) ⊆
        closure (Ω : Set (EuclideanSpace ℝ (Fin d))) := hΩ_ball.trans subset_closure
    have hcont := tendsto_functionals_of_tendsto_hausdorffDist_convex
      hΩ_bdd.isCompact_closure hΩ_conv.closure (by norm_num) hcl_ball hΩ'_adm htend_Ω
    have hΩ_eq : Ω =
        ⟨interior (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))), isOpen_interior⟩ := by
      ext y
      simp only [Convex.interior_closure_eq_of_isOpen_convex Ω.isOpen hΩ_conv]
      rfl
    rcases hcont with ⟨_, _, hvol_t, hT_t, hcap_t, _, hper_t, _, _⟩
    have hvol_pos := volume_real_pos_of_admissible hΩ_adm
    have hper_pos := perim_convex_pos (by omega) hΩ_adm
    have hG_tend : Tendsto (fun k ↦ G_alpha α (Ω' k)) atTop (𝓝 (G_alpha α Ω)) := by
      rw [← hΩ_eq] at hvol_t hT_t hper_t
      have hcap3 := hcap_t (by omega)
      rw [← hΩ_eq] at hcap3
      simp_rw [G_alpha_def]
      refine (hT_t.mul hcap3).div ((hvol_t.rpow_const (Or.inl hvol_pos.ne')).mul
        (hper_t.rpow_const (Or.inl hper_pos.ne'))) ?_
      exact mul_ne_zero (Real.rpow_pos_of_pos hvol_pos _).ne'
        (Real.rpow_pos_of_pos hper_pos _).ne'
    have hG_const : (fun k ↦ G_alpha α (Ω' k)) = fun k ↦ u (φ k + N) := by
      ext k
      have hconv_k : Convex ℝ (Ωs (φ k) : Set (EuclideanSpace ℝ (Fin d))) :=
        ((isAdmissibleConvex_iff _).1 (hΩs_adm (φ k))).2.2
      have hbdd_k : Bornology.IsBounded (Ωₙ (φ k) : Set (EuclideanSpace ℝ (Fin d))) :=
        ((isAdmissibleConvex_iff _).1 (hΩₙ_adm (φ k))).2.1
      rw [G_alpha_convex_mapOpens α _ hconv_k, G_alpha_scaleOpens hd α (ht_pos (φ k)) hbdd_k,
        hΩₙ_eq (φ k)]
    have hG_tend' : Tendsto (fun k ↦ u (φ k + N)) atTop (𝓝 (G_alpha α Ω)) := by
      rwa [← hG_const]
    have hu_sub : Tendsto (fun k ↦ u (φ k + N)) atTop (𝓝 (sSup S)) :=
      hu_tend.comp (Filter.tendsto_atTop.2 fun m ↦
        (Filter.tendsto_atTop.1 hφ.tendsto_atTop m).mono fun k hk ↦
          Nat.le_trans hk (Nat.le_add_right _ _))
    have hG_eq : G_alpha α Ω = sSup S := tendsto_nhds_unique hG_tend' hu_sub
    have hmax : ∀ Ω₀ : Opens (EuclideanSpace ℝ (Fin d)),
        IsAdmissibleConvex Ω₀ → G_alpha α Ω₀ ≤ G_alpha α Ω := fun Ω₀ hΩ₀ ↦ by
      rw [hG_eq]; exact le_csSup hS_bdd ⟨Ω₀, hΩ₀, rfl⟩
    exact ⟨Ω, hΩ_adm, hG_eq, hmax, the6_iii_aspect_ratio_of_isMax hd hα0 hα2 hΩ_adm hmax⟩

end

end

end Papers.arxiv_2109_04915

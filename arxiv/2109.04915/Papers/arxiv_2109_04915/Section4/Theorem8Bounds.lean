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

public import Papers.arxiv_2109_04915.Section1
public import Papers.arxiv_2109_04915.Section3

import PaperLib.Analysis.BoundedVariation.PlanarHullPerimeter
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Section 4, Part 2: Planar Perimeter-Measure Bounds (`arXiv:2109.04915v2`)

Formalizes Theorem 7(i)--(ii) (``, `(e92)`--`(e93)`, `(a1)`) of van den Berg and
Malchiodi (2022) for `H_alpha` in dimension `d = 2`:
- Theorem 7(i) on open ellipses for `0 ≤ α ≤ 3 / 2` (`the8_i_ellipsoid_le`,
  `the8_i_ellipsoid_eq_iff`, `the8_i_sSup_ellipsoids`), together with the counterexample on
  `3 / 2 < α` (`the8_i_disproof_openEllipsoid`, `the8_i_not_le_ball_of_three_div_two_lt`).
- Rhombus perimeter bound `(a1)` (`two_sqrt_sq_add_sq_le_perim_openEllipsoid`) and
  Theorem 7(ii) (`the8_ii_convex_le`, `the8_ii_sSup_le`, `(e93)`).
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ENNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2109_04915

public section

noncomputable section

lemma inradius_mono_of_isBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

/-! ### 1. Theorem 7(i) (``) on Planar Ellipses and Counterexample for `3 / 2 < α` -/

private lemma ballOpen_one_finTwo_vol :
    volume.real (TauCeti.PDE.ballOpen (d := 2) 0 1 : Set (EuclideanSpace ℝ (Fin 2))) =
      Real.pi := by
  rw [TauCeti.PDE.coe_ballOpen, ← omega_def, omega_two]

private lemma ballOpen_one_finTwo_perim :
    perim (TauCeti.PDE.ballOpen (d := 2) 0 1 : Set (EuclideanSpace ℝ (Fin 2))) =
      2 * Real.pi := by
  rw [TauCeti.PDE.coe_ballOpen, perim_ball 0 zero_lt_one, omega_two]; norm_num

private lemma H_alpha_le_mul_H_of_admissible {α : ℝ} (hα : α ≤ 3 / 2)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ : IsAdmissibleConvex Ω) :
    H_alpha α Ω ≤
      ((volume.real (TauCeti.PDE.ballOpen (d := 2) 0 1 : Set (EuclideanSpace ℝ (Fin 2))) ^
          ((1 : ℝ) / 2) /
        perim (TauCeti.PDE.ballOpen (d := 2) 0 1 : Set (EuclideanSpace ℝ (Fin 2)))) ^
        (3 - 2 * α)) * H Ω := by
  obtain ⟨hne, hbdd, hconv⟩ := (isAdmissibleConvex_iff Ω).1 hΩ
  have hvol_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hbdd.measure_lt_top.ne
  have hfin : TauCeti.perimeter volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ∞ :=
    (Convex.perimeter_lt_top hconv hbdd).ne
  have hiso := perim_isoperimetric hbdd hne hfin
  rw [omega_two] at hiso
  have hc_pos : 0 < Real.pi ^ ((1 : ℝ) / 2) / (2 * Real.pi) := by positivity
  have hc_eq : Real.pi ^ ((1 : ℝ) / 2) / (2 * Real.pi) = (2 * Real.sqrt Real.pi)⁻¹ := by
    rw [← Real.sqrt_eq_rpow]
    field_simp [Real.sqrt_ne_zero'.2 Real.pi_pos]
    rw [Real.sq_sqrt Real.pi_pos.le]
  have hiso' : 2 * Real.sqrt Real.pi *
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ ((1 : ℝ) / 2) ≤
      perim (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine le_trans ?_ hiso
    rw [Nat.cast_ofNat, Real.sqrt_eq_rpow, one_div,
      show (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ by norm_num]
  have hper_pos : 0 < perim (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    lt_of_lt_of_le (mul_pos (by positivity) (Real.rpow_pos_of_pos hvol_pos _)) hiso'
  have hexp : 0 ≤ 3 - 2 * α := by linarith
  have hper_pow : (2 * Real.sqrt Real.pi *
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ ((1 : ℝ) / 2)) ^ (3 - 2 * α) ≤
      perim (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ (3 - 2 * α) :=
    Real.rpow_le_rpow (by positivity) hiso' hexp
  have hden_lb : (2 * Real.sqrt Real.pi) ^ (3 - 2 * α) *
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ ((3 : ℝ) / 2) ≤
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ α *
        perim (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ (3 - 2 * α) := by
    have hm := mul_le_mul_of_nonneg_left hper_pow (Real.rpow_nonneg hvol_pos.le α)
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hvol_pos.le _),
      ← Real.rpow_mul hvol_pos.le] at hm
    have hv : volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ α *
        ((2 * Real.sqrt Real.pi) ^ (3 - 2 * α) *
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ ((1 / 2 : ℝ) * (3 - 2 * α))) =
        (2 * Real.sqrt Real.pi) ^ (3 - 2 * α) *
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ ((3 : ℝ) / 2) := by
      have ha : volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ α *
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ ((1 / 2 : ℝ) * (3 - 2 * α)) =
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ ((3 : ℝ) / 2) := by
        rw [← Real.rpow_add hvol_pos]; congr 1; ring
      calc volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ α *
            ((2 * Real.sqrt Real.pi) ^ (3 - 2 * α) *
              volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ ((1 / 2 : ℝ) * (3 - 2 * α)))
          = (2 * Real.sqrt Real.pi) ^ (3 - 2 * α) *
              (volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ α *
                volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^
                  ((1 / 2 : ℝ) * (3 - 2 * α))) := by ring
        _ = _ := by rw [ha]
    linarith
  have hden_pos : 0 < (2 * Real.sqrt Real.pi) ^ (3 - 2 * α) *
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ ((3 : ℝ) / 2) :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hvol_pos _)
  rw [H_alpha_def, H_def, ballOpen_one_finTwo_vol, ballOpen_one_finTwo_perim, hc_eq,
    Real.inv_rpow (by positivity)]
  calc Real.sqrt (T_paper Ω) * logCap (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) /
        (volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ α *
          perim (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ (3 - 2 * α))
      ≤ Real.sqrt (T_paper Ω) * logCap (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) /
          ((2 * Real.sqrt Real.pi) ^ (3 - 2 * α) *
            volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ ((3 : ℝ) / 2)) :=
        div_le_div_of_nonneg_left
          (mul_nonneg (Real.sqrt_nonneg (T_paper Ω))
            (logCap_nonneg (closure (Ω : Set (EuclideanSpace ℝ (Fin 2))))))
          hden_pos hden_lb
    _ = ((2 * Real.sqrt Real.pi) ^ (3 - 2 * α))⁻¹ *
          (Real.sqrt (T_paper Ω) * logCap (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) /
            volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ ((3 : ℝ) / 2)) := by ring

private lemma H_alpha_ballOpen_eq_mul_H (α : ℝ) :
    ((volume.real (TauCeti.PDE.ballOpen (d := 2) 0 1 : Set (EuclideanSpace ℝ (Fin 2))) ^
          ((1 : ℝ) / 2) /
        perim (TauCeti.PDE.ballOpen (d := 2) 0 1 : Set (EuclideanSpace ℝ (Fin 2)))) ^
        (3 - 2 * α)) *
      H (TauCeti.PDE.ballOpen 0 1) =
      H_alpha α (TauCeti.PDE.ballOpen 0 1) := by
  rw [ballOpen_one_finTwo_vol, ballOpen_one_finTwo_perim, H_ballOpen 0 zero_lt_one,
    H_alpha_ballOpen α 0 zero_lt_one]
  have hbase : Real.pi ^ ((1 : ℝ) / 2) / (2 * Real.pi) =
      2 ^ (-1 : ℝ) * Real.pi ^ (-(1 / 2 : ℝ)) := by
    have hpi : Real.pi ^ ((1 : ℝ) / 2) / Real.pi = Real.pi ^ (-(1 / 2 : ℝ)) := by
      conv_lhs => rhs; rw [← Real.rpow_one Real.pi]
      rw [← Real.rpow_sub Real.pi_pos]; norm_num
    calc Real.pi ^ ((1 : ℝ) / 2) / (2 * Real.pi)
        = (2 : ℝ)⁻¹ * (Real.pi ^ ((1 : ℝ) / 2) / Real.pi) := by ring
      _ = 2 ^ (-1 : ℝ) * Real.pi ^ (-(1 / 2 : ℝ)) := by rw [hpi, Real.rpow_neg_one]
  rw [hbase, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul Real.pi_pos.le]
  calc ((2 : ℝ) ^ ((-1 : ℝ) * (3 - 2 * α)) * Real.pi ^ (-(1 / 2 : ℝ) * (3 - 2 * α))) *
        ((2 : ℝ) ^ (-(3 / 2 : ℝ)) * Real.pi⁻¹)
      = ((2 : ℝ) ^ ((-1 : ℝ) * (3 - 2 * α)) * (2 : ℝ) ^ (-(3 / 2 : ℝ))) *
          (Real.pi ^ (-(1 / 2 : ℝ) * (3 - 2 * α)) * Real.pi ^ (-1 : ℝ)) := by
          rw [Real.rpow_neg_one]; ring
    _ = (2 : ℝ) ^ ((4 * α - 9) / 2) * Real.pi ^ ((2 * α - 5) / 2) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add Real.pi_pos]
          congr 2 <;> ring

/-- **Theorem 7(i) (``), sharp upper bound (`(e92e)`)**: for `0 ≤ α ≤ 3 / 2` and
any open ellipse `Ω ∈ 𝔈_2`, `H_α(Ω) ≤ H_α(B_1)`. (The literal range `0 ≤ α ≤ 2` in
`main.tex:774` fails for `3 / 2 < α`; see `the8_i_disproof_openEllipsoid`.) -/
theorem the8_i_ellipsoid_le {α : ℝ} (_hα0 : 0 ≤ α) (hα : α ≤ 3 / 2)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpenEllipsoid Ω) :
    H_alpha α Ω ≤ H_alpha α (TauCeti.PDE.ballOpen 0 1) := by
  have hc_nn : 0 ≤ (volume.real (TauCeti.PDE.ballOpen (d := 2) 0 1 :
      Set (EuclideanSpace ℝ (Fin 2))) ^ ((1 : ℝ) / 2) /
      perim (TauCeti.PDE.ballOpen (d := 2) 0 1 :
        Set (EuclideanSpace ℝ (Fin 2)))) ^ (3 - 2 * α) := by
    rw [ballOpen_one_finTwo_vol, ballOpen_one_finTwo_perim]
    exact Real.rpow_nonneg (by positivity) _
  calc H_alpha α Ω
      ≤ _ * H Ω := H_alpha_le_mul_H_of_admissible hα hΩ.isAdmissibleConvex
    _ ≤ _ * H (TauCeti.PDE.ballOpen 0 1) := mul_le_mul_of_nonneg_left (the4_i_ellipsoid_le hΩ) hc_nn
    _ = H_alpha α (TauCeti.PDE.ballOpen 0 1) := H_alpha_ballOpen_eq_mul_H α

/-- **Theorem 7(i) (``), equality characterization (`(e92e)`)**: for `0 ≤ α ≤ 3 / 2`
and `Ω ∈ 𝔈_2`, `H_α(Ω) = H_α(B_1)` if and only if `Ω` is a ball. -/
theorem the8_i_ellipsoid_eq_iff {α : ℝ} (_hα0 : 0 ≤ α) (hα : α ≤ 3 / 2)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpenEllipsoid Ω) :
    H_alpha α Ω = H_alpha α (TauCeti.PDE.ballOpen 0 1) ↔ IsBall Ω := by
  constructor
  · intro heq
    set c : ℝ := (volume.real (TauCeti.PDE.ballOpen (d := 2) 0 1 :
        Set (EuclideanSpace ℝ (Fin 2))) ^ ((1 : ℝ) / 2) /
        perim (TauCeti.PDE.ballOpen (d := 2) 0 1 : Set (EuclideanSpace ℝ (Fin 2)))) ^ (3 - 2 * α)
    have hc_pos : 0 < c := by
      dsimp only [c]; rw [ballOpen_one_finTwo_vol, ballOpen_one_finTwo_perim]
      exact Real.rpow_pos_of_pos (by positivity) _
    have h1 := H_alpha_le_mul_H_of_admissible hα hΩ.isAdmissibleConvex
    have h2 := the4_i_ellipsoid_le hΩ
    have h3 : c * H (TauCeti.PDE.ballOpen 0 1) = H_alpha α (TauCeti.PDE.ballOpen 0 1) :=
      H_alpha_ballOpen_eq_mul_H α
    have h_eq : H Ω = H (TauCeti.PDE.ballOpen 0 1) :=
      (mul_left_cancel₀ hc_pos.ne' (le_antisymm (mul_le_mul_of_nonneg_left h2 hc_pos.le)
        (by linarith))).symm.symm
    exact (the4_i_ellipsoid_eq_iff hΩ).1 h_eq
  · intro hb; exact H_alpha_eq_of_isBall α hb

/-- **Theorem 7(i) (``), supremum form (`(e92e)`)**: for `0 ≤ α ≤ 3 / 2`,
`sup_{Ω ∈ 𝔈_2} H_α(Ω) = H_α(B_1)`. -/
theorem the8_i_sSup_ellipsoids {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 3 / 2) :
    sSup {x : ℝ | ∃ Ω : Opens (EuclideanSpace ℝ (Fin 2)), IsOpenEllipsoid Ω ∧ H_alpha α Ω = x} =
      H_alpha α (TauCeti.PDE.ballOpen 0 1) := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨H_alpha α (TauCeti.PDE.ballOpen 0 1), TauCeti.PDE.ballOpen 0 1,
        ((isBall_iff _).2 ⟨0, 1, zero_lt_one, rfl⟩).isOpenEllipsoid, rfl⟩ ?_
    rintro _ ⟨Ω, hΩ, rfl⟩; exact the8_i_ellipsoid_le hα0 hα hΩ
  · refine le_csSup ?_ ⟨TauCeti.PDE.ballOpen 0 1,
        ((isBall_iff _).2 ⟨0, 1, zero_lt_one, rfl⟩).isOpenEllipsoid, rfl⟩
    exact ⟨H_alpha α (TauCeti.PDE.ballOpen 0 1), fun _ ⟨_, hΩ, heq⟩ ↦
      heq ▸ the8_i_ellipsoid_le hα0 hα hΩ⟩

/-- **Counterexample for Theorem 7(i) (``, `main.tex:774-778`)**: for every `α > 3 / 2`
(in particular for `3 / 2 < α ≤ 2`), `H_α` is unbounded above on planar open ellipses `𝔈_2` along
`E(R, 1)` as `R → ∞`. -/
theorem the8_i_disproof_openEllipsoid {α : ℝ} (hα : 3 / 2 < α) (M : ℝ) :
    ∃ Ω : Opens (EuclideanSpace ℝ (Fin 2)), IsOpenEllipsoid Ω ∧ M < H_alpha α Ω := by
  let c₀ : ℝ := Real.sqrt (Real.pi / 8) / 2 * (4 : ℝ) ^ (2 * α - 3) / Real.pi ^ α
  have hc₀ : 0 < c₀ := by
    dsimp only [c₀]
    exact div_pos (mul_pos (div_pos (Real.sqrt_pos.2 (by positivity)) (by norm_num))
      (Real.rpow_pos_of_pos (by norm_num) _)) (Real.rpow_pos_of_pos Real.pi_pos _)
  have hexp_pos : 0 < α - 3 / 2 := by linarith
  have htend : Tendsto (fun R : ℝ ↦ c₀ * R ^ (α - 3 / 2)) atTop atTop :=
    Tendsto.const_mul_atTop hc₀ (tendsto_rpow_atTop hexp_pos)
  obtain ⟨R, hRM, hR1⟩ := ((tendsto_atTop.1 htend (max M 1 + 1)).and
    (eventually_ge_atTop (1 : ℝ))).exists
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := TorsionalRigidity.openEllipsoidOpen ![R, 1]
  refine ⟨Ω, (isOpenEllipsoid_iff Ω).2
    ⟨AffineIsometryEquiv.refl ℝ _, ![R, 1],
      (fun i ↦ by
        fin_cases i
        · change 0 < R; linarith
        · change 0 < (1 : ℝ); norm_num),
      by ext x; simp [Ω]⟩,
    ?_⟩
  have ha : ∀ i : Fin 2, 0 < (![R, 1] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i
    · change 0 < R; linarith
    · change 0 < (1 : ℝ); norm_num
  have hT : (Real.pi / 8) * R ≤ T_paper Ω := by
    rw [show Ω = TorsionalRigidity.openEllipsoidOpen ![R, 1] from rfl,
      T_paper_openEllipsoidOpen ha, omega_two, Fin.prod_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat, inv_one, one_pow, mul_one]
    have hR0 : R ≠ 0 := by linarith
    have hinv : (R⁻¹ ^ 2 + 1)⁻¹ = R ^ 2 / (R ^ 2 + 1) := by
      field_simp [hR0]; ring
    rw [hinv, show (2 : ℝ) + 2 = 4 by norm_num]
    have hden : R ^ 2 + 1 ≤ 2 * R ^ 2 := by nlinarith
    have hfrac : R / 2 ≤ R * (R ^ 2 / (R ^ 2 + 1)) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    have hpi : (Real.pi / 4) * (R / 2) = (Real.pi / 8) * R := by ring
    linarith [mul_le_mul_of_nonneg_left hfrac (by positivity : 0 ≤ Real.pi / 4)]
  have hcap : R / 2 ≤ logCap (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [show Ω = TorsionalRigidity.openEllipsoidOpen ![R, 1] from rfl,
      TorsionalRigidity.coe_openEllipsoidOpen, logCap_closure,
      logCap_openEllipsoid_finTwo (by linarith) zero_lt_one]
    linarith
  have hvol : volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) = Real.pi * R := by
    rw [show Ω = TorsionalRigidity.openEllipsoidOpen ![R, 1] from rfl,
      TorsionalRigidity.volume_real_openEllipsoidOpen ha, ← omega_def, omega_two,
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]; ring
  have hper : 4 * R ≤ perim (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hadm := ((isOpenEllipsoid_iff Ω).2 ⟨AffineIsometryEquiv.refl ℝ _, ![R, 1], ha,
      by ext x; simp [Ω]⟩).isAdmissibleConvex
    obtain ⟨hne, hbdd, hconv⟩ := (isAdmissibleConvex_iff Ω).1 hadm
    have hfin : TauCeti.perimeter volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin 2))) < ∞ :=
      Convex.perimeter_lt_top hconv hbdd
    have hpre : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) := hconv.isPreconnected
    have hdiam2 : 2 * R ≤ Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [show Ω = TorsionalRigidity.openEllipsoidOpen ![R, 1] from rfl,
        TorsionalRigidity.coe_openEllipsoidOpen, Convex.diam_openEllipsoid ha]
      have hsup : R ≤ Finset.univ.sup' Finset.univ_nonempty (![R, 1] : Fin 2 → ℝ) :=
        Finset.le_sup' (![R, 1] : Fin 2 → ℝ) (Finset.mem_univ (0 : Fin 2))
      linarith
    have h2d := MeasureTheory.two_mul_diam_le_perimeter_of_isPreconnected_finTwo
      Ω.isOpen hpre hbdd.measure_lt_top hfin
    rw [← perim_def] at h2d
    linarith
  have hper_pos : 0 < perim (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by linarith
  have hper_pow : (4 * R) ^ (2 * α - 3) ≤
      (perim (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ (3 - 2 * α))⁻¹ := by
    rw [← Real.rpow_neg hper_pos.le, show -(3 - 2 * α) = 2 * α - 3 by ring]
    exact Real.rpow_le_rpow (by linarith) hper (by linarith)
  have hT_sqrt : Real.sqrt (Real.pi / 8) * R ^ ((1 : ℝ) / 2) ≤ Real.sqrt (T_paper Ω) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hT
  have hcap_rpow : (1 / 2 : ℝ) * R ^ (1 : ℝ) ≤
      logCap (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
    simpa only [Real.rpow_one] using (by linarith : (1 / 2 : ℝ) * R ≤ _)
  have h_lb : c₀ * R ^ (α - 3 / 2) ≤ H_alpha α Ω := by
    rw [H_alpha_def, hvol]
    have hR_inv : (R ^ α)⁻¹ = R ^ (-α) := (Real.rpow_neg (by linarith) α).symm
    have hvol_inv : ((Real.pi * R) ^ α)⁻¹ = (Real.pi ^ α)⁻¹ * R ^ (-α) := by
      rw [Real.mul_rpow Real.pi_pos.le (by linarith), mul_inv, hR_inv]
    conv_rhs => rw [div_eq_mul_inv, mul_inv, hvol_inv]
    have hnum_le : Real.sqrt (Real.pi / 8) / 2 * R ^ ((3 : ℝ) / 2) ≤
        Real.sqrt (T_paper Ω) * logCap (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
      have hm := mul_le_mul hT_sqrt hcap_rpow (by positivity) (Real.sqrt_nonneg _)
      refine le_trans ?_ hm
      rw [show Real.sqrt (Real.pi / 8) * R ^ ((1 : ℝ) / 2) * ((1 / 2 : ℝ) * R ^ (1 : ℝ)) =
        (Real.sqrt (Real.pi / 8) / 2) * (R ^ ((1 : ℝ) / 2) * R ^ (1 : ℝ)) by ring,
        ← Real.rpow_add (by linarith), show (1 : ℝ) / 2 + 1 = (3 : ℝ) / 2 by norm_num]
    have hprod_le : (Real.sqrt (Real.pi / 8) / 2 * R ^ ((3 : ℝ) / 2)) *
          ((Real.pi ^ α)⁻¹ * R ^ (-α) * (4 * R) ^ (2 * α - 3)) ≤
        (Real.sqrt (T_paper Ω) * logCap (closure (Ω : Set (EuclideanSpace ℝ (Fin 2))))) *
          ((Real.pi ^ α)⁻¹ * R ^ (-α) *
            (perim (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ (3 - 2 * α))⁻¹) := by
      refine mul_le_mul hnum_le
        (mul_le_mul_of_nonneg_left hper_pow (mul_nonneg (inv_nonneg.2 (Real.rpow_nonneg
          Real.pi_pos.le _)) (Real.rpow_nonneg (by linarith) _)))
        (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (logCap_nonneg _))
    refine le_trans (le_of_eq ?_) hprod_le
    rw [Real.mul_rpow (by norm_num) (by linarith)]
    calc c₀ * R ^ (α - 3 / 2)
        = (Real.sqrt (Real.pi / 8) / 2 * (4 : ℝ) ^ (2 * α - 3) * (Real.pi ^ α)⁻¹) *
            (R ^ ((3 : ℝ) / 2) * R ^ (-α) * R ^ (2 * α - 3)) := by
          have hc₀_eq : c₀ = Real.sqrt (Real.pi / 8) / 2 * (4 : ℝ) ^ (2 * α - 3) *
              (Real.pi ^ α)⁻¹ := div_eq_mul_inv _ _
          rw [hc₀_eq, ← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith),
            show (3 : ℝ) / 2 + -α + (2 * α - 3) = α - 3 / 2 by ring]
      _ = (Real.sqrt (Real.pi / 8) / 2 * R ^ ((3 : ℝ) / 2)) *
            ((Real.pi ^ α)⁻¹ * R ^ (-α) * ((4 : ℝ) ^ (2 * α - 3) * R ^ (2 * α - 3))) := by ring
  exact lt_of_lt_of_le (by linarith [le_max_left M 1]) (hRM.trans h_lb)

/-- For `α > 3 / 2`, the supremum bound `H_α(Ω) ≤ H_α(B_1)` over open ellipses fails. -/
theorem the8_i_not_le_ball_of_three_div_two_lt {α : ℝ} (hα : 3 / 2 < α) :
    ¬ ∀ Ω : Opens (EuclideanSpace ℝ (Fin 2)),
      IsOpenEllipsoid Ω → H_alpha α Ω ≤ H_alpha α (TauCeti.PDE.ballOpen 0 1) := by
  intro h
  obtain ⟨Ω, hΩ, hgt⟩ := the8_i_disproof_openEllipsoid hα (H_alpha α (TauCeti.PDE.ballOpen 0 1))
  exact not_lt_of_ge (h Ω hΩ) hgt

/-! ### 2. Inscribed Rhombus Bound `(a1)` and Theorem 7(ii) (``, `(e93)`) -/

/-- **Rhombus perimeter lower bound `(a1)`**: an axis-aligned planar ellipse `E(b₁/2, b₂/2)`
contains the open rhombus with diagonals `b₁, b₂`, hence `2 √(b₁² + b₂²) ≤ P(E(b₁/2, b₂/2))`. -/
theorem two_sqrt_sq_add_sq_le_perim_openEllipsoid {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    2 * Real.sqrt (b₁ ^ 2 + b₂ ^ 2) ≤
      perim (TorsionalRigidity.openEllipsoidOpen ![b₁ / 2, b₂ / 2] :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  let a₁ : ℝ := b₁ / 2
  let a₂ : ℝ := b₂ / 2
  have ha₁ : 0 < a₁ := half_pos hb₁
  have ha₂ : 0 < a₂ := half_pos hb₂
  let R : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| / a₁ + |x 1| / a₂ < 1}
  have hR_open : IsOpen R :=
    isOpen_lt (Continuous.add
      ((continuous_abs.comp (EuclideanSpace.proj 0).continuous).div_const a₁)
      ((continuous_abs.comp (EuclideanSpace.proj 1).continuous).div_const a₂)) continuous_const
  have hR_conv : Convex ℝ R := by
    intro x hx y hy c d hc hd hcd
    change |((c • x + d • y) 0)| / a₁ + |((c • x + d • y) 1)| / a₂ < 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hx' : |x 0| / a₁ + |x 1| / a₂ < 1 := hx
    have hy' : |y 0| / a₁ + |y 1| / a₂ < 1 := hy
    have h0 : |c * x 0 + d * y 0| ≤ c * |x 0| + d * |y 0| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hd])
    have h1 : |c * x 1 + d * y 1| ≤ c * |x 1| + d * |y 1| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hd])
    calc |c * x 0 + d * y 0| / a₁ + |c * x 1 + d * y 1| / a₂
        ≤ (c * |x 0| + d * |y 0|) / a₁ + (c * |x 1| + d * |y 1|) / a₂ :=
          add_le_add (div_le_div_of_nonneg_right h0 ha₁.le)
            (div_le_div_of_nonneg_right h1 ha₂.le)
      _ = c * (|x 0| / a₁ + |x 1| / a₂) + d * (|y 0| / a₁ + |y 1| / a₂) := by ring
      _ < c * 1 + d * 1 := by
          rcases eq_or_lt_of_le hc with rfl | hc'
          · rw [zero_add] at hcd; subst hcd; linarith
          · have hd_lt : d * (|y 0| / a₁ + |y 1| / a₂) ≤ d * 1 :=
              mul_le_mul_of_nonneg_left hy'.le hd
            nlinarith
      _ = 1 := by linarith
  have hR_sub : R ⊆ (TorsionalRigidity.openEllipsoidOpen ![a₁, a₂] :
      Set (EuclideanSpace ℝ (Fin 2))) := fun x hx ↦ by
    rw [TorsionalRigidity.coe_openEllipsoidOpen, Convex.mem_openEllipsoid, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hx' : |x 0| / a₁ + |x 1| / a₂ < 1 := hx
    have hu : 0 ≤ |x 0| / a₁ := div_nonneg (abs_nonneg _) ha₁.le
    have hv : 0 ≤ |x 1| / a₂ := div_nonneg (abs_nonneg _) ha₂.le
    have hsq : (x 0 / a₁) ^ 2 + (x 1 / a₂) ^ 2 ≤ (|x 0| / a₁ + |x 1| / a₂) ^ 2 := by
      have h0 : (x 0 / a₁) ^ 2 = (|x 0| / a₁) ^ 2 := by simp only [div_pow, sq_abs]
      have h1 : (x 1 / a₂) ^ 2 = (|x 1| / a₂) ^ 2 := by simp only [div_pow, sq_abs]
      rw [h0, h1]; nlinarith [mul_nonneg hu hv]
    have hlt1 : (|x 0| / a₁ + |x 1| / a₂) ^ 2 < 1 := by nlinarith
    exact hsq.trans_lt hlt1
  have ha : ∀ i : Fin 2, 0 < (![a₁, a₂] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> assumption
  have hE_bdd : Bornology.IsBounded
      (TorsionalRigidity.openEllipsoidOpen ![a₁, a₂] : Set (EuclideanSpace ℝ (Fin 2))) :=
    TorsionalRigidity.isBounded_openEllipsoidOpen ha
  have hper_mono : TauCeti.perimeter volume ⊤ R ≤
      TauCeti.perimeter volume ⊤
        (TorsionalRigidity.openEllipsoidOpen ![a₁, a₂] : Set (EuclideanSpace ℝ (Fin 2))) :=
    Convex.perimeter_le_of_subset hR_conv hR_sub
      (TorsionalRigidity.openEllipsoidOpen ![a₁, a₂]).isOpen.measurableSet.nullMeasurableSet
      hE_bdd.measure_lt_top.ne
  have hper_R : TauCeti.perimeter volume ⊤ R = μHE[1] (frontier R) := by
    simpa [finrank_euclideanSpace_fin] using
      hR_conv.perimeter_eq_euclideanHausdorffMeasure_frontier hR_open
  let L : ℝ := Real.sqrt (a₁ ^ 2 + a₂ ^ 2)
  have hL : 0 < L := Real.sqrt_pos.2 (by positivity)
  let σ₀ : Bool × Bool → ℝ := fun s ↦ if s.1 then 1 else -1
  let σ₁ : Bool × Bool → ℝ := fun s ↦ if s.2 then 1 else -1
  have hσ₀_sq : ∀ s, σ₀ s ^ 2 = 1 := fun s ↦ by
    cases h : s.1 <;> norm_num [σ₀, h]
  have hσ₁_sq : ∀ s, σ₁ s ^ 2 = 1 := fun s ↦ by
    cases h : s.2 <;> norm_num [σ₁, h]
  have hσ₀_abs : ∀ s, |σ₀ s| = 1 := fun s ↦ by
    cases h : s.1 <;> norm_num [σ₀, h]
  have hσ₁_abs : ∀ s, |σ₁ s| = 1 := fun s ↦ by
    cases h : s.2 <;> norm_num [σ₁, h]
  let p : Bool × Bool → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![σ₀ s * a₁, 0]
  let q : Bool × Bool → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![0, σ₁ s * a₂]
  let u : Bool × Bool → EuclideanSpace ℝ (Fin 2) := fun s ↦ L⁻¹ • (q s - p s)
  have hu_norm : ∀ s, ‖u s‖ = 1 := fun s ↦ by
    have hnorm : ‖q s - p s‖ = L := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, p, q, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_sub, sub_zero, norm_neg, Real.norm_eq_abs, sq_abs]
      rw [mul_pow, mul_pow, hσ₀_sq s, hσ₁_sq s, one_mul, one_mul]
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hL).le, hnorm, inv_mul_cancel₀ hL.ne']
  let γ : Bool × Bool → ℝ → EuclideanSpace ℝ (Fin 2) := fun s t ↦ p s + t • u s
  have hγ_iso : ∀ s, Isometry (γ s) := fun s ↦ Isometry.of_dist_eq fun t₁ t₂ ↦ by
    have hdiff : γ s t₁ - γ s t₂ = (t₁ - t₂) • u s := by
      dsimp only [γ]; rw [sub_smul]; abel
    rw [dist_eq_norm, hdiff, norm_smul, hu_norm s, mul_one, Real.norm_eq_abs, Real.dist_eq]
  let S : Bool × Bool → Set (EuclideanSpace ℝ (Fin 2)) := fun s ↦ γ s '' Ioo 0 L
  let T : Bool × Bool → Set (EuclideanSpace ℝ (Fin 2)) := fun s ↦
    frontier R ∩ {x | 0 < σ₀ s * x 0 ∧ 0 < σ₁ s * x 1}
  have hS_sub_T : ∀ s, S s ⊆ T s := fun s ↦ by
    rintro _ ⟨t, ht, rfl⟩
    have h0 : (γ s t) 0 = σ₀ s * a₁ * (1 - t / L) := by
      dsimp only [γ, u, p, q]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        Matrix.cons_val_zero, zero_sub]
      ring
    have h1 : (γ s t) 1 = σ₁ s * a₂ * (t / L) := by
      dsimp only [γ, u, p, q]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero]
      ring
    have ht0 : 0 < t / L := div_pos ht.1 hL
    have ht1 : 0 < 1 - t / L := sub_pos.2 ((div_lt_one hL).2 ht.2)
    have hsgn0 : 0 < σ₀ s * (γ s t) 0 := by
      rw [h0, ← mul_assoc, ← mul_assoc, ← sq, hσ₀_sq s, one_mul]
      exact mul_pos ha₁ ht1
    have hsgn1 : 0 < σ₁ s * (γ s t) 1 := by
      rw [h1, ← mul_assoc, ← mul_assoc, ← sq, hσ₁_sq s, one_mul]
      exact mul_pos ha₂ ht0
    have hsum1 : |(γ s t) 0| / a₁ + |(γ s t) 1| / a₂ = 1 := by
      rw [h0, h1, abs_mul, abs_mul, abs_mul, abs_mul, hσ₀_abs s, hσ₁_abs s,
        abs_of_pos ha₁, abs_of_pos ha₂, abs_of_pos ht1, abs_of_pos ht0]
      field_simp [ha₁.ne', ha₂.ne']; ring
    have hcl : γ s t ∈ closure R := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let θ : ℝ := min (1 / 2) (ε / (2 * (‖γ s t‖ + 1)))
      have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
      have hθ_lt1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
      refine ⟨(1 - θ) • γ s t, ?_, ?_⟩
      · change |(1 - θ) * (γ s t) 0| / a₁ + |(1 - θ) * (γ s t) 1| / a₂ < 1
        rw [abs_mul, abs_mul, abs_of_pos (sub_pos.2 hθ_lt1)]
        have hfac : (1 - θ) * |(γ s t) 0| / a₁ + (1 - θ) * |(γ s t) 1| / a₂ =
            (1 - θ) * (|(γ s t) 0| / a₁ + |(γ s t) 1| / a₂) := by ring
        rw [hfac, hsum1, mul_one]; linarith
      · rw [dist_eq_norm, show γ s t - (1 - θ) • γ s t = θ • γ s t by
            rw [sub_smul, one_smul]; abel, norm_smul, Real.norm_of_nonneg hθ_pos.le]
        have hθ2 : θ ≤ ε / (2 * (‖γ s t‖ + 1)) := min_le_right _ _
        have hnz : ‖γ s t‖ + 1 ≠ 0 := by positivity
        calc θ * ‖γ s t‖ ≤ (ε / (2 * (‖γ s t‖ + 1))) * (‖γ s t‖ + 1) :=
              mul_le_mul hθ2 (by linarith) (norm_nonneg _) (by positivity)
          _ = ε / 2 := by field_simp [hnz]
          _ < ε := half_lt_self hε
    have hnint : γ s t ∉ interior R := by
      rw [hR_open.interior_eq]
      intro hx
      have hx' : |(γ s t) 0| / a₁ + |(γ s t) 1| / a₂ < 1 := hx
      linarith
    exact ⟨⟨hcl, hnint⟩, hsgn0, hsgn1⟩
  have hT_meas : ∀ s, MeasurableSet (T s) := fun s ↦ by
    refine isClosed_frontier.measurableSet.inter (IsOpen.measurableSet ?_)
    exact (isOpen_lt continuous_const (continuous_const.mul
      (EuclideanSpace.proj 0).continuous)).inter
      (isOpen_lt continuous_const (continuous_const.mul (EuclideanSpace.proj 1).continuous))
  have hT_disj : Pairwise (fun s₁ s₂ ↦ Disjoint (T s₁) (T s₂)) := fun s₁ s₂ hne ↦ by
    dsimp only
    rw [Set.disjoint_iff]
    intro x ⟨hx₁, hx₂⟩
    have hb : s₁.1 = s₂.1 ∧ s₁.2 = s₂.2 := by
      constructor
      · by_contra h1
        cases h1s : s₁.1 <;> cases h2s : s₂.1
        · exact h1 (h1s.trans h2s.symm)
        · have a1 : 0 < -x 0 := by simpa [σ₀, h1s] using hx₁.2.1
          have a2 : 0 < x 0 := by simpa [σ₀, h2s] using hx₂.2.1
          linarith
        · have a1 : 0 < x 0 := by simpa [σ₀, h1s] using hx₁.2.1
          have a2 : 0 < -x 0 := by simpa [σ₀, h2s] using hx₂.2.1
          linarith
        · exact h1 (h1s.trans h2s.symm)
      · by_contra h2
        cases h1s : s₁.2 <;> cases h2s : s₂.2
        · exact h2 (h1s.trans h2s.symm)
        · have a1 : 0 < -x 1 := by simpa [σ₁, h1s] using hx₁.2.2
          have a2 : 0 < x 1 := by simpa [σ₁, h2s] using hx₂.2.2
          linarith
        · have a1 : 0 < x 1 := by simpa [σ₁, h1s] using hx₁.2.2
          have a2 : 0 < -x 1 := by simpa [σ₁, h2s] using hx₂.2.2
          linarith
        · exact h2 (h1s.trans h2s.symm)
    exact hne (Prod.ext hb.1 hb.2)
  have hS_mu : ∀ s, μHE[1] (S s) = ENNReal.ofReal L := fun s ↦ by
    dsimp only [S]
    rw [(hγ_iso s).euclideanHausdorffMeasure_image, Measure.euclideanHausdorffMeasure_one,
      hausdorffMeasure_real, Real.volume_Ioo, sub_zero]
  have hsum_le : ∑ _s : Bool × Bool, ENNReal.ofReal L ≤
      TauCeti.perimeter volume ⊤
        (TorsionalRigidity.openEllipsoidOpen ![a₁, a₂] : Set (EuclideanSpace ℝ (Fin 2))) := by
    calc ∑ _s : Bool × Bool, ENNReal.ofReal L
        = ∑ s : Bool × Bool, μHE[1] (S s) := Finset.sum_congr rfl fun s _ ↦ (hS_mu s).symm
      _ ≤ ∑ s : Bool × Bool, μHE[1] (T s) :=
          Finset.sum_le_sum fun s _ ↦ measure_mono (hS_sub_T s)
      _ = μHE[1] (⋃ s ∈ (Finset.univ : Finset (Bool × Bool)), T s) :=
          (measure_biUnion_finset (fun _ _ _ _ h ↦ hT_disj h) (fun s _ ↦ hT_meas s)).symm
      _ ≤ μHE[1] (frontier R) :=
          measure_mono (iUnion₂_subset fun _ _ ↦ inter_subset_left)
      _ = TauCeti.perimeter volume ⊤ R := hper_R.symm
      _ ≤ _ := hper_mono
  have hsum4 : ∑ _s : Bool × Bool, ENNReal.ofReal L = ENNReal.ofReal (4 * L) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      show (2 * 2 : ℕ) = 4 by norm_num, nsmul_eq_mul, Nat.cast_ofNat,
      show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  rw [hsum4] at hsum_le
  have hfinE : TauCeti.perimeter volume ⊤
      (TorsionalRigidity.openEllipsoidOpen ![a₁, a₂] : Set (EuclideanSpace ℝ (Fin 2))) ≠ ∞ :=
    (Convex.perimeter_lt_top (TorsionalRigidity.convex_openEllipsoidOpen _) hE_bdd).ne
  have hreal := ENNReal.toReal_mono hfinE hsum_le
  rw [ENNReal.toReal_ofReal (by positivity), ← perim_def] at hreal
  have h4L : 4 * L = 2 * Real.sqrt (b₁ ^ 2 + b₂ ^ 2) := by
    dsimp only [L, a₁, a₂]
    have hsq : (b₁ / 2) ^ 2 + (b₂ / 2) ^ 2 = (b₁ ^ 2 + b₂ ^ 2) / 4 := by ring
    rw [hsq, Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    ring
  linarith

lemma two_mul_sqrt_le_perim_john_ellipsoid
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ : IsAdmissibleConvex Ω)
    {g : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)} {a : Fin 2 → ℝ}
    (ha : ∀ i, 0 < a i)
    (h_in : TorsionalRigidity.mapOpens g
      (TorsionalRigidity.openEllipsoidOpen ((2 : ℝ)⁻¹ • a)) ≤ Ω) :
    2 * Real.sqrt (a 0 ^ 2 + a 1 ^ 2) ≤ perim (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨_, hbdd, hconv⟩ := (isAdmissibleConvex_iff Ω).1 hΩ
  let E₁ : Opens (EuclideanSpace ℝ (Fin 2)) :=
    TorsionalRigidity.mapOpens g (TorsionalRigidity.openEllipsoidOpen ((2 : ℝ)⁻¹ • a))
  have hconv1 : Convex ℝ (E₁ : Set (EuclideanSpace ℝ (Fin 2))) :=
    TorsionalRigidity.convex_mapOpens g (TorsionalRigidity.convex_openEllipsoidOpen _)
  have hper_mono := perim_convex_mono hconv1 h_in Ω.isOpen.measurableSet.nullMeasurableSet
    hbdd.measure_lt_top.ne (Convex.perimeter_lt_top hconv hbdd).ne
  rw [perim_convex_mapOpens g (TorsionalRigidity.convex_openEllipsoidOpen _)] at hper_mono
  have heq : TorsionalRigidity.openEllipsoidOpen ((2 : ℝ)⁻¹ • a) =
      TorsionalRigidity.openEllipsoidOpen ![a 0 / 2, a 1 / 2] := by
    ext x
    simp only [SetLike.mem_coe, TorsionalRigidity.mem_openEllipsoidOpen, Fin.sum_univ_two,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, inv_mul_eq_div]
  rw [heq] at hper_mono
  exact (two_sqrt_sq_add_sq_le_perim_openEllipsoid (ha 0) (ha 1)).trans hper_mono

/-- **Theorem 7(ii) (``, `(e93)` and `(e100)`)**: for `0 ≤ α ≤ 3 / 2` and every
admissible convex planar domain `Ω`, `H_α(Ω) ≤ 2^{2α} π^{3 - 2α} H_α(B_1)`. -/
theorem the8_ii_convex_le {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 3 / 2)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ : IsAdmissibleConvex Ω) :
    H_alpha α Ω ≤ (2 : ℝ) ^ (2 * α) * Real.pi ^ (3 - 2 * α) *
      H_alpha α (TauCeti.PDE.ballOpen 0 1) := by
  obtain ⟨hne, hbdd, hconv⟩ := (isAdmissibleConvex_iff Ω).1 hΩ
  obtain ⟨g, a, ha, ha_anti, h_in_set, h_out_set⟩ :=
    Convex.exists_affineIsometryEquiv_john_ellipsoid Ω.isOpen hbdd hconv hne
  let E₁ : Opens (EuclideanSpace ℝ (Fin 2)) :=
    TorsionalRigidity.mapOpens g (TorsionalRigidity.openEllipsoidOpen ((2 : ℝ)⁻¹ • a))
  let E₂ : Opens (EuclideanSpace ℝ (Fin 2)) :=
    TorsionalRigidity.mapOpens g (TorsionalRigidity.openEllipsoidOpen a)
  have hE₂_bdd : Bornology.IsBounded (E₂ : Set (EuclideanSpace ℝ (Fin 2))) :=
    TorsionalRigidity.isBounded_mapOpens g (TorsionalRigidity.isBounded_openEllipsoidOpen ha)
  have h_in : E₁ ≤ Ω := fun x hx ↦ by
    rw [TorsionalRigidity.mem_mapOpens, TorsionalRigidity.mem_openEllipsoidOpen] at hx
    exact h_in_set ⟨g.symm x, by simpa [Convex.mem_openEllipsoid] using hx, g.apply_symm_apply x⟩
  have h_out : Ω ≤ E₂ := fun x hx ↦ by
    rw [TorsionalRigidity.mem_mapOpens, TorsionalRigidity.mem_openEllipsoidOpen]
    obtain ⟨y, hy, hyx⟩ := h_out_set hx
    rw [Convex.mem_openEllipsoid] at hy
    simpa [← hyx] using hy
  let b₁ : ℝ := a 0
  let b₂ : ℝ := a 1
  have hb₂ : 0 < b₂ := ha 1
  have hb₁₂ : b₂ ≤ b₁ := ha_anti (Fin.zero_le 1)
  have hb₁ : 0 < b₁ := lt_of_lt_of_le hb₂ hb₁₂
  have hE₂_eq : TorsionalRigidity.openEllipsoidOpen a =
      TorsionalRigidity.openEllipsoidOpen ![b₁, b₂] := by
    ext x
    simp only [SetLike.mem_coe, TorsionalRigidity.mem_openEllipsoidOpen, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, b₁, b₂]
  have ha_pair : ∀ i : Fin 2, 0 < (![b₁, b₂] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> assumption
  have hT_le : Real.sqrt (T_paper Ω) ≤
      Real.sqrt (Real.pi / 2) * (b₁ * b₂) ^ ((3 : ℝ) / 2) / (b₁ + b₂) := by
    have hT1 := Real.sqrt_le_sqrt (T_paper_mono h_out hE₂_bdd)
    rw [T_paper_mapOpens, hE₂_eq, T_paper_openEllipsoidOpen ha_pair, omega_two,
      Fin.prod_univ_two, Fin.sum_univ_two] at hT1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat] at hT1
    have hinv : (b₁⁻¹ ^ 2 + b₂⁻¹ ^ 2)⁻¹ = (b₁ ^ 2 * b₂ ^ 2) / (b₁ ^ 2 + b₂ ^ 2) := by
      field_simp [hb₁.ne', hb₂.ne']; ring
    rw [hinv, show (2 : ℝ) + 2 = 4 by norm_num] at hT1
    have hsq_le : (b₁ + b₂) ^ 2 ≤ 2 * (b₁ ^ 2 + b₂ ^ 2) := by nlinarith [sq_nonneg (b₁ - b₂)]
    have hbd : (Real.pi / 4) * (b₁ * b₂) * (b₁ ^ 2 * b₂ ^ 2 / (b₁ ^ 2 + b₂ ^ 2)) ≤
        (Real.pi / 2) * (b₁ * b₂) ^ 3 / (b₁ + b₂) ^ 2 := by
      have hfac : (Real.pi / 4) * (b₁ * b₂) * (b₁ ^ 2 * b₂ ^ 2 / (b₁ ^ 2 + b₂ ^ 2)) =
          (Real.pi * (b₁ * b₂) ^ 3) / (4 * (b₁ ^ 2 + b₂ ^ 2)) := by
        have hne : b₁ ^ 2 + b₂ ^ 2 ≠ 0 := by positivity
        field_simp [hne]
      have hfac2 : (Real.pi / 2) * (b₁ * b₂) ^ 3 / (b₁ + b₂) ^ 2 =
          (Real.pi * (b₁ * b₂) ^ 3) / (2 * (b₁ + b₂) ^ 2) := by
        have hne : b₁ + b₂ ≠ 0 := by positivity
        field_simp [hne]
      rw [hfac, hfac2]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    refine hT1.trans ((Real.sqrt_le_sqrt hbd).trans_eq ?_)
    have h3 : (b₁ * b₂) ^ 3 = (b₁ * b₂) ^ 2 * (b₁ * b₂) := by ring
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), h3,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity),
      show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (mul_pos hb₁ hb₂), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hcap_le : logCap (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤ (b₁ + b₂) / 2 := by
    have h1 := logCap_mono (closure_mono h_out) hE₂_bdd.closure
    dsimp only [E₂] at h1
    have hcl : closure (g '' (TorsionalRigidity.openEllipsoidOpen a :
        Set (EuclideanSpace ℝ (Fin 2)))) =
        g '' closure (TorsionalRigidity.openEllipsoidOpen a :
          Set (EuclideanSpace ℝ (Fin 2))) :=
      (g.toHomeomorph.image_closure _).symm
    rw [TorsionalRigidity.coe_mapOpens, hcl,
      logCap_image_affineIsometryEquiv g (TorsionalRigidity.isBounded_openEllipsoidOpen ha).closure,
      hE₂_eq, TorsionalRigidity.coe_openEllipsoidOpen,
      logCap_closure (Convex.openEllipsoid ![b₁, b₂]),
      logCap_openEllipsoid_finTwo hb₁ hb₂] at h1
    exact h1
  have hvol_ge : Real.pi * (b₁ * b₂) / 4 ≤ volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hm : volume.real (E₁ : Set (EuclideanSpace ℝ (Fin 2))) ≤
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      measureReal_mono h_in hbdd.measure_lt_top.ne
    dsimp only [E₁] at hm
    rw [TorsionalRigidity.volume_real_mapOpens] at hm
    have heq1 : TorsionalRigidity.openEllipsoidOpen ((2 : ℝ)⁻¹ • a) =
        TorsionalRigidity.openEllipsoidOpen ![b₁ / 2, b₂ / 2] := by
      ext x
      simp only [SetLike.mem_coe, TorsionalRigidity.mem_openEllipsoidOpen, Fin.sum_univ_two,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, inv_mul_eq_div,
        b₁, b₂]
    rw [heq1, TorsionalRigidity.volume_real_openEllipsoidOpen (fun i ↦ by
        fin_cases i
        · change 0 < b₁ / 2; positivity
        · change 0 < b₂ / 2; positivity),
      ← omega_def, omega_two, Fin.prod_univ_two] at hm
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hm
    linarith
  have hper_ge : 2 * b₁ ≤ perim (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    have h2 := two_mul_sqrt_le_perim_john_ellipsoid hΩ ha
      (fun x hx ↦ h_in (by simpa [E₁] using hx))
    have h3 : b₁ ≤ Real.sqrt (a 0 ^ 2 + a 1 ^ 2) := by
      have : b₁ ^ 2 ≤ a 0 ^ 2 + a 1 ^ 2 := by dsimp only [b₁]; linarith [sq_nonneg (a 1)]
      exact (Real.sqrt_sq hb₁.le).symm.trans_le (Real.sqrt_le_sqrt this)
    linarith
  have hvol_rpow : (Real.pi * (b₁ * b₂) / 4) ^ α ≤
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ α :=
    Real.rpow_le_rpow (by positivity) hvol_ge hα0
  have hper_rpow : (2 * b₁) ^ (3 - 2 * α) ≤
      perim (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ (3 - 2 * α) :=
    Real.rpow_le_rpow (by positivity) hper_ge (by linarith)
  have hden_pos : 0 < (Real.pi * (b₁ * b₂) / 4) ^ α * (2 * b₁) ^ (3 - 2 * α) :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_pos_of_pos (by positivity) _)
  have hH_le : H_alpha α Ω ≤
      (2 : ℝ) ^ ((8 * α - 9) / 2) * Real.pi ^ ((1 - 2 * α) / 2) *
        (b₂ / b₁) ^ ((3 - 2 * α) / 2) := by
    rw [H_alpha_def]
    have hnum_le : Real.sqrt (T_paper Ω) *
        logCap (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤
        (Real.sqrt (Real.pi / 2) * (b₁ * b₂) ^ ((3 : ℝ) / 2) / (b₁ + b₂)) * ((b₁ + b₂) / 2) :=
      mul_le_mul hT_le hcap_le
        (logCap_nonneg (closure (Ω : Set (EuclideanSpace ℝ (Fin 2))))) (by positivity)
    have hden_le := mul_le_mul hvol_rpow hper_rpow (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg measureReal_nonneg _)
    refine (div_le_div₀ (by positivity) hnum_le hden_pos hden_le).trans_eq ?_
    have hnum_simp : (Real.sqrt (Real.pi / 2) * (b₁ * b₂) ^ ((3 : ℝ) / 2) / (b₁ + b₂)) *
        ((b₁ + b₂) / 2) =
        2 ^ (-(3 / 2 : ℝ)) * Real.pi ^ ((1 : ℝ) / 2) *
          (b₁ ^ ((3 : ℝ) / 2) * b₂ ^ ((3 : ℝ) / 2)) := by
      have hne : b₁ + b₂ ≠ 0 := by linarith
      rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_eq_rpow Real.pi, Real.sqrt_eq_rpow 2,
        Real.mul_rpow hb₁.le hb₂.le]
      have h2eq : (2 : ℝ) ^ (-(3 / 2 : ℝ)) = ((2 : ℝ) ^ ((1 : ℝ) / 2) * 2)⁻¹ := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        calc (2 : ℝ) ^ (3 / 2 : ℝ)
            = (2 : ℝ) ^ ((1 : ℝ) / 2 + 1) := by congr 1; norm_num
          _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ (1 : ℝ) := Real.rpow_add (by norm_num) _ _
          _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * 2 := by rw [Real.rpow_one]
      rw [h2eq]; field_simp [hne]
    have hden_simp : (Real.pi * (b₁ * b₂) / 4) ^ α * (2 * b₁) ^ (3 - 2 * α) =
        2 ^ (3 - 4 * α) * Real.pi ^ α * (b₁ ^ (3 - α) * b₂ ^ α) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num),
        Real.mul_rpow Real.pi_pos.le (by positivity),
        Real.mul_rpow hb₁.le hb₂.le, Real.mul_rpow (by norm_num) hb₁.le,
        show (4 : ℝ)⁻¹ = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      have h2exp : (2 : ℝ) ^ (-2 * α) * (2 : ℝ) ^ (3 - 2 * α) = (2 : ℝ) ^ (3 - 4 * α) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      have hb1_exp : b₁ ^ α * b₁ ^ (3 - 2 * α) = b₁ ^ (3 - α) := by
        rw [← Real.rpow_add hb₁]; congr 1; ring
      calc (Real.pi ^ α * (b₁ ^ α * b₂ ^ α)) * (2 : ℝ) ^ (-2 * α) *
            ((2 : ℝ) ^ (3 - 2 * α) * b₁ ^ (3 - 2 * α))
          = ((2 : ℝ) ^ (-2 * α) * (2 : ℝ) ^ (3 - 2 * α)) * Real.pi ^ α *
              ((b₁ ^ α * b₁ ^ (3 - 2 * α)) * b₂ ^ α) := by ring
        _ = _ := by rw [h2exp, hb1_exp]
    rw [hnum_simp, hden_simp, Real.div_rpow hb₂.le hb₁.le]
    have hc2 : (2 : ℝ) ^ (-(3 / 2 : ℝ)) / (2 : ℝ) ^ (3 - 4 * α) = (2 : ℝ) ^ ((8 * α - 9) / 2) := by
      rw [← Real.rpow_sub (by norm_num)]; congr 1; ring
    have hcpi : Real.pi ^ ((1 : ℝ) / 2) / Real.pi ^ α = Real.pi ^ ((1 - 2 * α) / 2) := by
      rw [← Real.rpow_sub Real.pi_pos]; congr 1; ring
    have hb1_comb : b₁ ^ ((3 : ℝ) / 2) / b₁ ^ (3 - α) = (b₁ ^ ((3 - 2 * α) / 2))⁻¹ := by
      rw [← Real.rpow_sub hb₁, ← Real.rpow_neg hb₁.le]; congr 1; ring
    have hb2_comb : b₂ ^ ((3 : ℝ) / 2) / b₂ ^ α = b₂ ^ ((3 - 2 * α) / 2) := by
      rw [← Real.rpow_sub hb₂]; congr 1; ring
    calc 2 ^ (-(3 / 2 : ℝ)) * Real.pi ^ ((1 : ℝ) / 2) *
          (b₁ ^ ((3 : ℝ) / 2) * b₂ ^ ((3 : ℝ) / 2)) /
          (2 ^ (3 - 4 * α) * Real.pi ^ α * (b₁ ^ (3 - α) * b₂ ^ α))
        = ((2 : ℝ) ^ (-(3 / 2 : ℝ)) / (2 : ℝ) ^ (3 - 4 * α)) *
            (Real.pi ^ ((1 : ℝ) / 2) / Real.pi ^ α) *
            ((b₁ ^ ((3 : ℝ) / 2) / b₁ ^ (3 - α)) * (b₂ ^ ((3 : ℝ) / 2) / b₂ ^ α)) := by ring
      _ = (2 : ℝ) ^ ((8 * α - 9) / 2) * Real.pi ^ ((1 - 2 * α) / 2) *
            ((b₁ ^ ((3 - 2 * α) / 2))⁻¹ * b₂ ^ ((3 - 2 * α) / 2)) := by
          rw [hc2, hcpi, hb1_comb, hb2_comb]
      _ = _ := by ring
  have hratio_le : (b₂ / b₁) ^ ((3 - 2 * α) / 2) ≤ 1 :=
    Real.rpow_le_one (div_pos hb₂ hb₁).le ((div_le_one hb₁).2 hb₁₂) (by linarith)
  have hconst_eq : (2 : ℝ) ^ ((8 * α - 9) / 2) * Real.pi ^ ((1 - 2 * α) / 2) =
      (2 : ℝ) ^ (2 * α) * Real.pi ^ (3 - 2 * α) * H_alpha α (TauCeti.PDE.ballOpen 0 1) := by
    rw [H_alpha_ballOpen α 0 zero_lt_one]
    have h2e : (2 : ℝ) ^ (2 * α) * (2 : ℝ) ^ ((4 * α - 9) / 2) =
        (2 : ℝ) ^ ((8 * α - 9) / 2) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have hpie : Real.pi ^ (3 - 2 * α) * Real.pi ^ ((2 * α - 5) / 2) =
        Real.pi ^ ((1 - 2 * α) / 2) := by
      rw [← Real.rpow_add Real.pi_pos]; congr 1; ring
    calc (2 : ℝ) ^ ((8 * α - 9) / 2) * Real.pi ^ ((1 - 2 * α) / 2)
        = ((2 : ℝ) ^ (2 * α) * (2 : ℝ) ^ ((4 * α - 9) / 2)) *
            (Real.pi ^ (3 - 2 * α) * Real.pi ^ ((2 * α - 5) / 2)) := by rw [h2e, hpie]
      _ = _ := by ring
  exact hH_le.trans (hconst_eq ▸ mul_le_of_le_one_right
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg Real.pi_pos.le _)) hratio_le)

/-- **Theorem 7(ii) (``), supremum form (`(e93)`)**: for `0 ≤ α ≤ 3 / 2`,
`sup {H_α(Ω) | Ω nonempty, open, bounded, convex} ≤ 2^{2α} π^{3 - 2α} H_α(B_1)`. -/
theorem the8_ii_sSup_le {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 3 / 2) :
    sSup {x : ℝ | ∃ Ω : Opens (EuclideanSpace ℝ (Fin 2)), IsAdmissibleConvex Ω ∧ H_alpha α Ω = x} ≤
      (2 : ℝ) ^ (2 * α) * Real.pi ^ (3 - 2 * α) * H_alpha α (TauCeti.PDE.ballOpen 0 1) := by
  refine csSup_le ⟨H_alpha α (TauCeti.PDE.ballOpen 0 1), TauCeti.PDE.ballOpen 0 1,
      ((isBall_iff _).2 ⟨0, 1, zero_lt_one, rfl⟩).isAdmissibleConvex, rfl⟩ ?_
  rintro _ ⟨Ω, hΩ, rfl⟩; exact the8_ii_convex_le hα0 hα hΩ


end

end

end Papers.arxiv_2109_04915


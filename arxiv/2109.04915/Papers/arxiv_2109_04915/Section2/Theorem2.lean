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

public import Papers.arxiv_2109_04915.Section2.Theorem1

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Section 2, Part 2: Ellipsoid Optimality and Convex Upper Bound for `G` (`arXiv:2109.04915v2`)

Formalizes Theorem 2(i) (`the2_i_ellipsoid_le`, `the2_i_ellipsoid_eq_iff`, `the2_i_sSup_ellipsoids`,
`(e32)`) and Theorem 2(ii) (`the2_ii_convex_le`, `(e32a)`).
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ENNReal Pointwise Topology

namespace Papers.arxiv_2109_04915

public section

noncomputable section

/-! ### Ellipsoid Optimality and Convex Bound: Theorem 2(i)--(ii) -/

private lemma finset_prod_one_add_rpow_unit (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∏ _i : Fin d, ((1 : ℝ) ^ 2 + t)) ^ (-(1 / 2 : ℝ)) = (1 + t) ^ (-(d : ℝ) / 2) := by
  rw [← Real.finsetProd_rpow _ _ fun _ _ ↦ by positivity]
  simp only [one_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + t)]
  congr 1; ring

private lemma amgm_ellipsoid_pointwise {d : ℕ} (hd_pos : (0 : ℝ) < d) {c : Fin d → ℝ}
    (hc : ∀ i, 0 < c i) (t : ℝ) (ht : 0 ≤ t) :
    (1 + ((∑ i : Fin d, c i) / d) * t) ^ (-(d : ℝ) / 2) ≤
      ∏ i : Fin d, (1 + c i * t) ^ (-(1 / 2 : ℝ)) := by
  let Sc : ℝ := ∑ i : Fin d, c i
  have hc_nn : ∀ i, 0 ≤ c i := fun i ↦ (hc i).le
  have hSc_nn : 0 ≤ Sc := Finset.sum_nonneg fun i _ ↦ hc_nn i
  have hci : ∀ i, 0 < 1 + c i * t := fun i ↦
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (hc_nn i) ht)
  have hw_sum : ∑ _i : Fin d, (d : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hd_pos.ne']
  have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (d : ℝ)⁻¹)
    (fun i ↦ 1 + c i * t) (fun _ _ ↦ (inv_pos.2 hd_pos).le) hw_sum (fun i _ ↦ (hci i).le)
  have hsum_eq : ∑ i : Fin d, (d : ℝ)⁻¹ * (1 + c i * t) = 1 + (Sc / d) * t := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, mul_inv_cancel₀ hd_pos.ne', ← Finset.mul_sum,
      ← Finset.sum_mul]
    change 1 + (d : ℝ)⁻¹ * (Sc * t) = 1 + Sc / d * t; ring
  rw [hsum_eq] at ham
  have hpow := Real.rpow_le_rpow
    (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hci i).le _)
    ham (div_nonneg hd_pos.le zero_le_two)
  have h_lhs_pow : (∏ i : Fin d, (1 + c i * t) ^ (d : ℝ)⁻¹) ^ ((d : ℝ) / 2) =
      ∏ i : Fin d, (1 + c i * t) ^ (1 / 2 : ℝ) := by
    rw [← Real.finsetProd_rpow _ _ fun i _ ↦ Real.rpow_nonneg (hci i).le _]
    congr 1; ext i
    rw [← Real.rpow_mul (hci i).le]
    congr 1; field_simp [hd_pos.ne']
  rw [h_lhs_pow] at hpow
  have hinv := Real.rpow_le_rpow_of_nonpos (Finset.prod_pos fun i _ ↦
    Real.rpow_pos_of_pos (hci i) _) hpow (by norm_num : (-1 : ℝ) ≤ 0)
  have hr1 : (∏ i : Fin d, (1 + c i * t) ^ (1 / 2 : ℝ)) ^ (-1 : ℝ) =
      ∏ i : Fin d, (1 + c i * t) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg_one, ← Finset.prod_inv_distrib]
    congr 1; ext i; rw [← Real.rpow_neg (hci i).le]
  have hr2 : ((1 + (Sc / d) * t) ^ ((d : ℝ) / 2)) ^ (-1 : ℝ) =
      (1 + (Sc / d) * t) ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_mul (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (div_nonneg hSc_nn hd_pos.le) ht)).le]
    congr 1; ring
  rwa [hr1, hr2] at hinv

private lemma integrableOn_amgm_lhs {d : ℕ} (hd : 3 ≤ d) {C A : ℝ} (hC : 0 ≤ C) (hA : 0 < A) :
    IntegrableOn (fun t : ℝ ↦ C * (1 + A * t) ^ (-(d : ℝ) / 2)) (Set.Ioi 0) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  let m : ℝ := min A 1
  have hm : 0 < m := lt_min hA zero_lt_one
  refine ((MeasureTheory.integrableOn_ellipsoidCapacity hd
    (fun _ : Fin d ↦ zero_lt_one)).const_mul (C * m ^ (-(d : ℝ) / 2))).mono'
    (Measurable.aestronglyMeasurable (measurable_const.mul ((measurable_const.add
      (measurable_const.mul measurable_id)).pow_const _))).restrict ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ ?_
  have h1' : m * (1 + t) ≤ 1 + A * t := by
    have : m ≤ 1 := min_le_right _ _; have : m ≤ A := min_le_left _ _; nlinarith
  have h1At : 0 < 1 + A * t := add_pos zero_lt_one (mul_pos hA ht)
  have h1t : 0 < 1 + t := add_pos zero_lt_one ht
  have hpow' : (1 + A * t) ^ (-(d : ℝ) / 2) ≤ m ^ (-(d : ℝ) / 2) * (1 + t) ^ (-(d : ℝ) / 2) := by
    rw [← Real.mul_rpow hm.le h1t.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hm h1t) h1' (by linarith)
  rw [Real.norm_of_nonneg (mul_nonneg hC (Real.rpow_nonneg h1At.le _)),
    finset_prod_one_add_rpow_unit d ht.le]
  calc C * (1 + A * t) ^ (-(d : ℝ) / 2)
      ≤ C * (m ^ (-(d : ℝ) / 2) * (1 + t) ^ (-(d : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hpow' hC
    _ = (C * m ^ (-(d : ℝ) / 2)) * (1 + t) ^ (-(d : ℝ) / 2) := by ring

private lemma integral_Ioi_amgm_rhs {d : ℕ} (hd : 3 ≤ d) {A : ℝ} (hA : 0 < A) :
    ∫ t in Set.Ioi (0 : ℝ), ((d : ℝ) * A) * (1 + A * t) ^ (-(d : ℝ) / 2) =
      2 * (d : ℝ) / ((d : ℝ) - 2) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  let F : ℝ → ℝ := fun t ↦ -(2 * (d : ℝ) / ((d : ℝ) - 2)) * (1 + A * t) ^ (1 - (d : ℝ) / 2)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt F (((d : ℝ) * A) * (1 + A * t) ^ (-(d : ℝ) / 2)) t := fun t ht ↦ by
    have h1 : 0 < 1 + A * t := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hA.le ht)
    have hlin : HasDerivAt (fun s ↦ 1 + A * s) A t := by
      simpa using ((hasDerivAt_id t).const_mul A).const_add 1
    refine (((Real.hasDerivAt_rpow_const (Or.inl h1.ne')).comp t hlin).const_mul
      (-(2 * (d : ℝ) / ((d : ℝ) - 2)))).congr_deriv ?_
    rw [show (1 - (d : ℝ) / 2) - 1 = -(d : ℝ) / 2 by ring]
    field_simp [(by linarith : (d : ℝ) - 2 ≠ 0)]; ring
  have hint : IntegrableOn (fun t ↦ ((d : ℝ) * A) * (1 + A * t) ^ (-(d : ℝ) / 2))
      (Set.Ioi 0) :=
    integrableOn_amgm_lhs hd (by positivity) hA
  have htend : Tendsto F atTop (𝓝 0) := by
    have ht0 := (tendsto_rpow_neg_atTop (by linarith : 0 < (d : ℝ) / 2 - 1)).comp
      ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop (tendsto_id.const_mul_atTop hA))
    simpa [F, mul_zero, Function.comp_def,
      show -((d : ℝ) / 2 - 1) = 1 - (d : ℝ) / 2 by ring] using
        ht0.const_mul (-(2 * (d : ℝ) / ((d : ℝ) - 2)))
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  simp [F]

/-- **Theorem 2(i), upper bound (`(e32)`)**: for `d ≥ 3` and any open ellipsoid `Ω ∈ 𝔈_d`,
`G(Ω) ≤ G(B_1)`. -/
theorem the2_i_ellipsoid_le {d : ℕ} (hd : 3 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpenEllipsoid Ω) :
    G Ω ≤ G (TauCeti.PDE.ballOpen (d := d) 0 1) := by
  have : NeZero d := ⟨by omega⟩
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  rcases (isOpenEllipsoid_iff Ω).1 hΩ with ⟨g, a, ha, rfl⟩
  rw [G_mapOpens, G_openEllipsoid_eq hd ha]
  let c : Fin d → ℝ := fun i ↦ (a i)⁻¹ ^ 2
  let Sc : ℝ := ∑ i : Fin d, c i
  have hc_pos : ∀ i, 0 < c i := fun i ↦ sq_pos_of_pos (inv_pos.2 (ha i))
  have hSc_pos : 0 < Sc := Finset.sum_pos (fun i _ ↦ hc_pos i) Finset.univ_nonempty
  have h_pt : ∀ t ∈ Set.Ioi (0 : ℝ),
      Sc * (1 + (Sc / d) * t) ^ (-(d : ℝ) / 2) ≤
        Sc * ∏ i : Fin d, (1 + c i * t) ^ (-(1 / 2 : ℝ)) := fun t ht ↦
    mul_le_mul_of_nonneg_left (amgm_ellipsoid_pointwise hd_pos hc_pos t ht.out.le) hSc_pos.le
  have hint_lhs : IntegrableOn (fun t ↦ Sc * (1 + (Sc / d) * t) ^ (-(d : ℝ) / 2))
      (Set.Ioi 0) :=
    integrableOn_amgm_lhs hd hSc_pos.le (div_pos hSc_pos hd_pos)
  have hint_rhs : IntegrableOn (fun t ↦ Sc * ∏ i : Fin d, (1 + c i * t) ^ (-(1 / 2 : ℝ)))
      (Set.Ioi 0) := (integrableOn_ellipsoid_scaled hd ha).const_mul Sc
  have hI_le : 2 * (d : ℝ) / ((d : ℝ) - 2) ≤
      ∫ t in Set.Ioi (0 : ℝ), Sc * ∏ i : Fin d, (1 + c i * t) ^ (-(1 / 2 : ℝ)) := by
    have h_rhs_eq := integral_Ioi_amgm_rhs hd (div_pos hSc_pos hd_pos)
    have hS_eq : (d : ℝ) * (Sc / d) = Sc := by field_simp [hd_pos.ne']
    rw [hS_eq] at h_rhs_eq
    rw [← h_rhs_eq]
    exact MeasureTheory.setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi h_pt
  have hI_pos : 0 < ∫ t in Set.Ioi (0 : ℝ), Sc * ∏ i : Fin d, (1 + c i * t) ^ (-(1 / 2 : ℝ)) :=
    lt_of_lt_of_le (div_pos (mul_pos two_pos hd_pos) (by linarith)) hI_le
  have h_ratio_le : (2 * (d : ℝ) / ((d : ℝ) - 2)) *
      (∫ t in Set.Ioi (0 : ℝ), Sc * ∏ i : Fin d, (1 + c i * t) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hI_pos]
    exact hI_le
  have hG_pos : 0 ≤ G (TauCeti.PDE.ballOpen (d := d) 0 1) := G_nonneg _
  calc G (TauCeti.PDE.ballOpen (d := d) 0 1) * (2 * (d : ℝ) / ((d : ℝ) - 2)) *
          (∫ t in Set.Ioi (0 : ℝ), Sc * ∏ i : Fin d, (1 + c i * t) ^ (-(1 / 2 : ℝ)))⁻¹
      = G (TauCeti.PDE.ballOpen (d := d) 0 1) *
          ((2 * (d : ℝ) / ((d : ℝ) - 2)) *
            (∫ t in Set.Ioi (0 : ℝ), Sc * ∏ i : Fin d, (1 + c i * t) ^ (-(1 / 2 : ℝ)))⁻¹) := by ring
    _ ≤ G (TauCeti.PDE.ballOpen (d := d) 0 1) * 1 := mul_le_mul_of_nonneg_left h_ratio_le hG_pos
    _ = G (TauCeti.PDE.ballOpen (d := d) 0 1) := mul_one _

/-- **Theorem 2(i), equality characterization (`(e32)`)**: for `d ≥ 3` and `Ω ∈ 𝔈_d`,
`G(Ω) = G(B_1)` if and only if `Ω` is a ball. -/
theorem the2_i_ellipsoid_eq_iff {d : ℕ} (hd : 3 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpenEllipsoid Ω) :
    G Ω = G (TauCeti.PDE.ballOpen (d := d) 0 1) ↔ IsBall Ω := by
  have : NeZero d := ⟨by omega⟩
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  constructor
  · intro heq
    rcases (isOpenEllipsoid_iff Ω).1 hΩ with ⟨g, a, ha, rfl⟩
    have h_all_eq : ∀ i j : Fin d, a i = a j := by
      by_contra hne
      push Not at hne
      obtain ⟨i₀, j₀, hij⟩ := hne
      let c : Fin d → ℝ := fun i ↦ (a i)⁻¹ ^ 2
      let Sc : ℝ := ∑ i : Fin d, c i
      have hc_pos : ∀ i, 0 < c i := fun i ↦ sq_pos_of_pos (inv_pos.2 (ha i))
      have hSc_pos : 0 < Sc := Finset.sum_pos (fun i _ ↦ hc_pos i) Finset.univ_nonempty
      have hcij : c i₀ ≠ c j₀ := fun h ↦ hij (by
        have hsq : (a i₀)⁻¹ ^ 2 = (a j₀)⁻¹ ^ 2 := h
        have hi : (a i₀)⁻¹ = (a j₀)⁻¹ := by
          nlinarith [inv_pos.2 (ha i₀), inv_pos.2 (ha j₀)]
        exact inv_injective hi)
      have hstrict1 : (1 + Sc / d) ^ (-(d : ℝ) / 2) <
          ∏ i : Fin d, (1 + c i) ^ (-(1 / 2 : ℝ)) := by
        have hw_sum : ∑ _i : Fin d, (d : ℝ)⁻¹ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_inv_cancel₀ hd_pos.ne']
        have hlog_lt := StrictConcaveOn.lt_map_sum strictConcaveOn_log_Ioi
          (fun _ _ ↦ inv_pos.2 hd_pos) hw_sum
          (fun i _ ↦ Set.mem_Ioi.2 (add_pos zero_lt_one (hc_pos i)))
          ⟨i₀, Finset.mem_univ i₀, j₀, Finset.mem_univ j₀, fun h ↦ hcij (by linarith)⟩
        simp only [smul_eq_mul] at hlog_lt
        have hsum_log : ∑ i : Fin d, (d : ℝ)⁻¹ * Real.log (1 + c i) =
            Real.log (∏ i : Fin d, (1 + c i) ^ (d : ℝ)⁻¹) := by
          have h1c : ∀ i, 0 < 1 + c i := fun i ↦ add_pos zero_lt_one (hc_pos i)
          rw [Real.log_prod fun i _ ↦ (Real.rpow_pos_of_pos (h1c i) _).ne']
          congr 1; ext i; rw [Real.log_rpow (h1c i)]
        have hsum_ar : ∑ i : Fin d, (d : ℝ)⁻¹ * (1 + c i) = 1 + Sc / d := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one, mul_inv_cancel₀ hd_pos.ne', ← Finset.mul_sum]
          change 1 + (d : ℝ)⁻¹ * Sc = 1 + Sc / d; ring
        rw [hsum_log, hsum_ar] at hlog_lt
        have hexp := Real.exp_lt_exp.2 hlog_lt
        have h1c : ∀ i, 0 < 1 + c i := fun i ↦ add_pos zero_lt_one (hc_pos i)
        rw [Real.exp_log (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (h1c i) _),
          Real.exp_log (add_pos zero_lt_one (div_pos hSc_pos hd_pos))] at hexp
        have hpow := Real.rpow_lt_rpow (Finset.prod_nonneg fun i _ ↦
          Real.rpow_nonneg (h1c i).le _) hexp (by linarith : (0 : ℝ) < (d : ℝ) / 2)
        have hlhs : (∏ i : Fin d, (1 + c i) ^ (d : ℝ)⁻¹) ^ ((d : ℝ) / 2) =
            ∏ i : Fin d, (1 + c i) ^ (1 / 2 : ℝ) := by
          rw [← Real.finsetProd_rpow _ _ fun i _ ↦ Real.rpow_nonneg (h1c i).le _]
          congr 1; ext i
          rw [← Real.rpow_mul (h1c i).le]
          congr 1; field_simp [hd_pos.ne']
        rw [hlhs] at hpow
        have hinv := Real.rpow_lt_rpow_of_neg (Finset.prod_pos fun i _ ↦
          Real.rpow_pos_of_pos (h1c i) _) hpow (by norm_num : (-1 : ℝ) < 0)
        have hr1 : (∏ i : Fin d, (1 + c i) ^ (1 / 2 : ℝ)) ^ (-1 : ℝ) =
            ∏ i : Fin d, (1 + c i) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg_one, ← Finset.prod_inv_distrib]
          congr 1; ext i; rw [← Real.rpow_neg (h1c i).le]
        have hr2 : ((1 + Sc / d) ^ ((d : ℝ) / 2)) ^ (-1 : ℝ) = (1 + Sc / d) ^ (-(d : ℝ) / 2) := by
          rw [← Real.rpow_mul (add_pos zero_lt_one (div_pos hSc_pos hd_pos)).le]; congr 1; ring
        rwa [hr1, hr2] at hinv
      let φ₁ : ℝ → ℝ := fun t ↦ Sc * (1 + (Sc / d) * t) ^ (-(d : ℝ) / 2)
      let φ₂ : ℝ → ℝ := fun t ↦ Sc * ∏ i : Fin d, (1 + c i * t) ^ (-(1 / 2 : ℝ))
      have hdiff1 : 0 < φ₂ 1 - φ₁ 1 := by
        dsimp only [φ₁, φ₂]; simp only [mul_one]; exact sub_pos.2 (mul_lt_mul_of_pos_left
          hstrict1 hSc_pos)
      have hcont_diff : ContinuousAt (fun t ↦ φ₂ t - φ₁ t) 1 := by
        refine ContinuousAt.sub ?_ ?_
        · refine continuousAt_const.mul (tendsto_finsetProd _ fun i _ ↦ ?_)
          exact (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).rpow_const
            (Or.inl (add_pos zero_lt_one (mul_pos (hc_pos i) zero_lt_one)).ne')
        · exact continuousAt_const.mul ((continuousAt_const.add (continuousAt_const.mul
            continuousAt_id)).rpow_const
            (Or.inl (add_pos zero_lt_one (mul_pos (div_pos hSc_pos hd_pos) zero_lt_one)).ne'))
      obtain ⟨δ, hδ_pos, hδ_nhd⟩ := Metric.continuousAt_iff.1 hcont_diff
        ((φ₂ 1 - φ₁ 1) / 2) (half_pos hdiff1)
      let η : ℝ := min δ (1 / 2)
      have hη_pos : 0 < η := lt_min hδ_pos (by norm_num)
      have h_sub : Set.Ioo (1 - η) (1 + η) ⊆ Set.Ioi 0 := fun t ht ↦ by
        rcases Set.mem_Ioo.1 ht with ⟨ht1, _⟩
        have : η ≤ 1 / 2 := min_le_right _ _
        exact Set.mem_Ioi.2 (by linarith)
      have h_ge_nhd : ∀ t ∈ Set.Ioo (1 - η) (1 + η), (φ₂ 1 - φ₁ 1) / 2 ≤ φ₂ t - φ₁ t := by
        intro t ht
        have hdist : dist t 1 < δ := by
          rw [Real.dist_eq, abs_lt]
          have : η ≤ δ := min_le_left _ _
          constructor <;> linarith [ht.1, ht.2]
        have h1 := hδ_nhd hdist
        rw [Real.dist_eq, abs_lt] at h1
        linarith
      have h_ge_all : ∀ t ∈ Set.Ioi 0, 0 ≤ φ₂ t - φ₁ t := fun t ht ↦ by
        rw [sub_nonneg]
        exact mul_le_mul_of_nonneg_left (amgm_ellipsoid_pointwise hd_pos hc_pos t ht.out.le)
          hSc_pos.le
      have hint1 : IntegrableOn φ₁ (Set.Ioi 0) :=
        integrableOn_amgm_lhs hd hSc_pos.le (div_pos hSc_pos hd_pos)
      have hint2 : IntegrableOn φ₂ (Set.Ioi 0) :=
        (integrableOn_ellipsoid_scaled hd ha).const_mul Sc
      have hint_sub : IntegrableOn (fun t ↦ φ₂ t - φ₁ t) (Set.Ioi 0) := hint2.sub hint1
      have h_pos_int : 0 < ∫ t in Set.Ioi 0, (φ₂ t - φ₁ t) := by
        have h_nhd_int : 0 < ∫ t in Set.Ioo (1 - η) (1 + η), (φ₂ t - φ₁ t) := by
          have hc_int : IntegrableOn (fun _ : ℝ ↦ (φ₂ 1 - φ₁ 1) / 2) (Set.Ioo (1 - η) (1 + η)) :=
            integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
          have h1 := MeasureTheory.setIntegral_mono_on hc_int (hint_sub.mono_set h_sub)
            measurableSet_Ioo h_ge_nhd
          rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioo_of_le (by linarith),
            smul_eq_mul] at h1
          have hpos_m : 0 < ((1 + η) - (1 - η)) * ((φ₂ 1 - φ₁ 1) / 2) := by
            have : 0 < (1 + η) - (1 - η) := by linarith
            exact mul_pos this (half_pos hdiff1)
          linarith
        have h_split := MeasureTheory.setIntegral_union
          (disjoint_sdiff_self_right : Disjoint (Set.Ioo (1 - η) (1 + η))
            (Set.Ioi 0 \ Set.Ioo (1 - η) (1 + η)))
          (measurableSet_Ioi.diff measurableSet_Ioo)
          (hint_sub.mono_set h_sub) (hint_sub.mono_set Set.sdiff_subset)
        rw [Set.union_sdiff_cancel h_sub] at h_split
        have h_comp : 0 ≤ ∫ t in Set.Ioi 0 \ Set.Ioo (1 - η) (1 + η), (φ₂ t - φ₁ t) :=
          MeasureTheory.setIntegral_nonneg (measurableSet_Ioi.diff measurableSet_Ioo)
            fun t ht ↦ h_ge_all t ht.1
        linarith
      have hI1_val : ∫ t in Set.Ioi 0, φ₁ t = 2 * (d : ℝ) / ((d : ℝ) - 2) := by
        have h1 := integral_Ioi_amgm_rhs hd (div_pos hSc_pos hd_pos)
        have hS_eq : (d : ℝ) * (Sc / d) = Sc := by field_simp [hd_pos.ne']
        simpa only [φ₁, hS_eq] using h1
      have hI2_gt : 2 * (d : ℝ) / ((d : ℝ) - 2) < ∫ t in Set.Ioi 0, φ₂ t := by
        rw [MeasureTheory.integral_sub hint2 hint1] at h_pos_int
        linarith
      rw [G_mapOpens, G_openEllipsoid_eq hd ha] at heq
      have hI2_pos : 0 < ∫ t in Set.Ioi 0, φ₂ t := by
        have hpos_rhs : 0 < 2 * (d : ℝ) / ((d : ℝ) - 2) :=
          div_pos (mul_pos two_pos hd_pos) (by linarith)
        linarith
      have hG1_pos : 0 < G (TauCeti.PDE.ballOpen (d := d) 0 1) := by
        rw [G_ballOpen hd 0 zero_lt_one]
        exact div_pos (mul_pos (kappa_pos hd) (tau_pos (by omega))) (sq_pos_of_pos (omega_pos d))
      have hlt_G : G (TauCeti.PDE.ballOpen (d := d) 0 1) * (2 * (d : ℝ) / ((d : ℝ) - 2)) *
          (∫ t in Set.Ioi 0, φ₂ t)⁻¹ < G (TauCeti.PDE.ballOpen (d := d) 0 1) := by
        have hlt1 : (2 * (d : ℝ) / ((d : ℝ) - 2)) * (∫ t in Set.Ioi 0, φ₂ t)⁻¹ < 1 := by
          rw [← div_eq_mul_inv, div_lt_one hI2_pos]; exact hI2_gt
        calc G (TauCeti.PDE.ballOpen (d := d) 0 1) * (2 * (d : ℝ) / ((d : ℝ) - 2)) *
                (∫ t in Set.Ioi 0, φ₂ t)⁻¹
            = G (TauCeti.PDE.ballOpen (d := d) 0 1) *
                ((2 * (d : ℝ) / ((d : ℝ) - 2)) * (∫ t in Set.Ioi 0, φ₂ t)⁻¹) := by ring
          _ < G (TauCeti.PDE.ballOpen (d := d) 0 1) * 1 := mul_lt_mul_of_pos_left hlt1 hG1_pos
          _ = G (TauCeti.PDE.ballOpen (d := d) 0 1) := mul_one _
      change G (TauCeti.PDE.ballOpen (d := d) 0 1) * (2 * (d : ℝ) / ((d : ℝ) - 2)) *
          (∫ t in Set.Ioi 0, φ₂ t)⁻¹ = G (TauCeti.PDE.ballOpen (d := d) 0 1) at heq
      linarith
    let r : ℝ := a 0
    have hr : 0 < r := ha 0
    refine (isBall_iff _).2 ⟨g 0, r, hr, ?_⟩
    ext y
    simp only [SetLike.mem_coe, TorsionalRigidity.mem_mapOpens,
      TorsionalRigidity.mem_openEllipsoidOpen, TauCeti.PDE.mem_ballOpen, Metric.mem_ball,
      dist_eq_norm]
    have hiso : ‖y - g 0‖ = ‖g.symm y‖ := by
      rw [← dist_eq_norm, ← g.symm.isometry.dist_eq y (g 0), g.symm_apply_apply, dist_eq_norm,
        sub_zero]
    rw [← sq_lt_sq₀ (norm_nonneg _) hr.le, hiso, EuclideanSpace.norm_sq_eq]
    have hr_eq : ∀ i, a i = r := fun i ↦ h_all_eq i 0
    simp_rw [Real.norm_eq_abs, sq_abs, hr_eq, div_pow, ← Finset.sum_div,
      div_lt_one (sq_pos_of_pos hr)]
  · intro hb; exact G_eq_of_isBall hd hb

/-- **Theorem 2(i), supremum form (`(e32)`)**: for `d ≥ 3`, `sup_{Ω ∈ 𝔈_d} G(Ω) = G(B_1)`. -/
theorem the2_i_sSup_ellipsoids {d : ℕ} (hd : 3 ≤ d) :
    sSup {x : ℝ | ∃ Ω : Opens (EuclideanSpace ℝ (Fin d)), IsOpenEllipsoid Ω ∧ G Ω = x} =
      G (TauCeti.PDE.ballOpen (d := d) 0 1) := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨G (TauCeti.PDE.ballOpen 0 1), TauCeti.PDE.ballOpen 0 1,
        ((isBall_iff _).2 ⟨0, 1, zero_lt_one, rfl⟩).isOpenEllipsoid, rfl⟩ ?_
    rintro _ ⟨Ω, hΩ, rfl⟩; exact the2_i_ellipsoid_le hd hΩ
  · refine le_csSup ?_ ⟨TauCeti.PDE.ballOpen 0 1,
        ((isBall_iff _).2 ⟨0, 1, zero_lt_one, rfl⟩).isOpenEllipsoid, rfl⟩
    exact ⟨G (TauCeti.PDE.ballOpen 0 1), fun _ ⟨_, hΩ, heq⟩ ↦ heq ▸ the2_i_ellipsoid_le hd hΩ⟩

/-- **Theorem 2(ii) (`(e32a)`)**: for `d ≥ 3` and any nonempty open bounded convex set `Ω ⊆ ℝ^d`,
`G(Ω) ≤ d^{2d} G(B_1)`. -/
theorem the2_ii_convex_le {d : ℕ} (hd : 3 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsAdmissibleConvex Ω) :
    G Ω ≤ (d : ℝ) ^ (2 * d) * G (TauCeti.PDE.ballOpen (d := d) 0 1) := by
  have : NeZero d := ⟨by omega⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  obtain ⟨hΩ_ne, hΩ_bdd, hΩ_conv⟩ := (isAdmissibleConvex_iff Ω).1 hΩ
  obtain ⟨g, a, ha, -, h_in, h_out⟩ :=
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
  have hT := T_paper_mono hsub₂ hE₂_bdd
  have hcap := newtonCap_mono (closure_mono hsub₂) hE₂_bdd.closure
  have ha' : ∀ i, 0 < ((d : ℝ)⁻¹ • a) i := fun i ↦ mul_pos (inv_pos.2 hd_pos) (ha i)
  have hvol_E₁ : volume.real (E₁ : Set (EuclideanSpace ℝ (Fin d))) =
      (d : ℝ)⁻¹ ^ d * volume.real (E₂ : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [TorsionalRigidity.volume_real_mapOpens, TorsionalRigidity.volume_real_mapOpens,
      TorsionalRigidity.volume_real_openEllipsoidOpen ha',
      TorsionalRigidity.volume_real_openEllipsoidOpen ha]
    have hprod : ∏ i : Fin d, ((d : ℝ)⁻¹ • a) i = (d : ℝ)⁻¹ ^ d * ∏ i : Fin d, a i := by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    rw [hprod]; ring
  have hvol_le : (d : ℝ)⁻¹ ^ d * volume.real (E₂ : Set (EuclideanSpace ℝ (Fin d))) ≤
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [← hvol_E₁]; exact measureReal_mono hsub₁ hΩ_bdd.measure_lt_top.ne
  have hvol_sq : (d : ℝ)⁻¹ ^ (2 * d) * volume.real (E₂ : Set (EuclideanSpace ℝ (Fin d))) ^ 2 ≤
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hvol_le 2
    rwa [mul_pow, ← pow_mul, show d * 2 = 2 * d by ring] at h1
  have hvol_E₂_pos : 0 < volume.real (E₂ : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [TorsionalRigidity.volume_real_mapOpens,
      TorsionalRigidity.volume_real_openEllipsoidOpen ha, ← omega_def]
    exact mul_pos (Finset.prod_pos fun i _ ↦ ha i) (omega_pos d)
  have hG_le : G Ω ≤ (d : ℝ) ^ (2 * d) * G E₂ := by
    rw [G_def, G_def]
    have h1 := div_le_div₀ (mul_nonneg (T_paper_nonneg E₂) (newtonCap_nonneg _))
      (mul_le_mul hT hcap (newtonCap_nonneg _) (T_paper_nonneg E₂))
      (mul_pos (pow_pos (inv_pos.2 hd_pos) (2 * d)) (sq_pos_of_pos hvol_E₂_pos)) hvol_sq
    refine h1.trans_eq ?_
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
    have hv_ne : volume.real (E₂ : Set (EuclideanSpace ℝ (Fin d))) ≠ 0 := hvol_E₂_pos.ne'
    rw [inv_pow]
    field_simp [hd_ne, hv_ne]
  exact hG_le.trans (mul_le_mul_of_nonneg_left
    (the2_i_ellipsoid_le hd ((isOpenEllipsoid_iff _).2 ⟨g, a, ha, rfl⟩)) (pow_nonneg hd_pos.le _))

/-- **Theorem 2(ii), supremum form (`(e32a)`)**: for `d ≥ 3`,
`sup {G(Ω) | Ω nonempty, open, bounded, convex} ≤ d^{2d} G(B_1)`. -/
theorem the2_ii_sSup_le {d : ℕ} (hd : 3 ≤ d) :
    sSup {x : ℝ | ∃ Ω : Opens (EuclideanSpace ℝ (Fin d)), IsAdmissibleConvex Ω ∧ G Ω = x} ≤
      (d : ℝ) ^ (2 * d) * G (TauCeti.PDE.ballOpen (d := d) 0 1) := by
  refine csSup_le ⟨G (TauCeti.PDE.ballOpen 0 1), TauCeti.PDE.ballOpen 0 1,
      ((isBall_iff _).2 ⟨0, 1, zero_lt_one, rfl⟩).isOpenEllipsoid.isAdmissibleConvex, rfl⟩ ?_
  rintro _ ⟨Ω, hΩ, rfl⟩; exact the2_ii_convex_le hd hΩ

end

end

end Papers.arxiv_2109_04915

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

public import Papers.arxiv_2109_04915.VariationalContinuity

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 2, Part 1: Ellipsoid Integral Formulae and Theorem 1 (`arXiv:2109.04915v2`)

Formalizes coordinate permutation invariance of `T_paper`, `newtonCap`, Lebesgue volume, and
`ellipsoidEccentricity`, the scaled integral formula `G_openEllipsoid_eq`, and Theorem 1
(`the1`, `(e22)`).
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ENNReal Pointwise Topology

namespace Papers.arxiv_2109_04915

public section

noncomputable section

/-! ### 1. Permutations and Ellipsoid Integral Formulae -/

lemma ellipsoid_perm_eq {d : ℕ} {a b : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    (σ : Equiv.Perm (Fin d)) (hσ : b = a ∘ σ) :
    (∀ i, 0 < b i) ∧
      T_paper (TorsionalRigidity.openEllipsoidOpen b) =
        T_paper (TorsionalRigidity.openEllipsoidOpen a) ∧
      newtonCap (Convex.closedEllipsoid b) = newtonCap (Convex.closedEllipsoid a) ∧
      volume.real (TorsionalRigidity.openEllipsoidOpen b : Set (EuclideanSpace ℝ (Fin d))) =
        volume.real (TorsionalRigidity.openEllipsoidOpen a : Set (EuclideanSpace ℝ (Fin d))) := by
  have hb : ∀ i, 0 < b i := fun i ↦ hσ ▸ ha (σ i)
  refine ⟨hb, ?_, ?_, ?_⟩
  · by_cases hd0 : d = 0
    · subst hd0
      have hba : b = a := funext fun i ↦ Fin.elim0 i
      rw [hba]
    · have : NeZero d := ⟨hd0⟩
      rw [T_paper_openEllipsoidOpen hb, T_paper_openEllipsoidOpen ha]
      have hprod : ∏ i : Fin d, b i = ∏ i : Fin d, a i := by
        rw [hσ]; exact Equiv.prod_comp σ a
      have hsum : ∑ i : Fin d, (b i)⁻¹ ^ 2 = ∑ i : Fin d, (a i)⁻¹ ^ 2 := by
        rw [hσ]; exact Equiv.sum_comp σ fun i ↦ (a i)⁻¹ ^ 2
      rw [hprod, hsum]
  · have h_int : MeasureTheory.ellipsoidCapacityIntegral b =
        MeasureTheory.ellipsoidCapacityIntegral a := by
      rw [MeasureTheory.ellipsoidCapacityIntegral_def,
        MeasureTheory.ellipsoidCapacityIntegral_def]
      congr 1; ext t; congr 1
      rw [hσ]; exact Equiv.prod_comp σ fun i ↦ a i ^ 2 + t
    by_cases hd3 : 3 ≤ d
    · rw [newtonCap_closedEllipsoid hd3 hb, newtonCap_closedEllipsoid hd3 ha, h_int]
    · have heq_im : Convex.closedEllipsoid a =
          (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).toAffineIsometryEquiv ''
            Convex.closedEllipsoid b := by
        ext x; simp only [Set.mem_image, Convex.mem_closedEllipsoid, hσ]
        constructor
        · intro hx
          refine ⟨(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).symm x, ?_,
            (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).apply_symm_apply x⟩
          simpa [LinearIsometryEquiv.piLpCongrLeft_symm] using
            (Equiv.sum_comp σ fun i ↦ (x i / a i) ^ 2).trans_le hx
        · rintro ⟨y, hy, rfl⟩
          rw [← Equiv.sum_comp σ.symm] at hy
          simpa [LinearIsometryEquiv.piLpCongrLeft_apply] using hy
      rw [heq_im, newtonCap_image_affineIsometryEquiv]
  · rw [TorsionalRigidity.volume_real_openEllipsoidOpen hb,
      TorsionalRigidity.volume_real_openEllipsoidOpen ha, hσ]
    exact congrArg (· * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))
      (Equiv.prod_comp σ a)

lemma ellipsoidEccentricity_perm_eq {d : ℕ} [NeZero d] {a b : Fin d → ℝ}
    (σ : Equiv.Perm (Fin d)) (hσ : b = a ∘ σ) :
    ellipsoidEccentricity b = ellipsoidEccentricity a := by
  rw [ellipsoidEccentricity_def, ellipsoidEccentricity_def]
  have hsup : Finset.univ.sup' Finset.univ_nonempty b =
      Finset.univ.sup' Finset.univ_nonempty a := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      rw [hσ]; exact Finset.le_sup' a (Finset.mem_univ (σ i))
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have hi : a i = b (σ.symm i) := by simp [hσ]
      rw [hi]; exact Finset.le_sup' b (Finset.mem_univ (σ.symm i))
  have hsum : ∑ i : Fin d, (Finset.univ.sup' Finset.univ_nonempty b / b i) ^ 2 =
      ∑ i : Fin d, (Finset.univ.sup' Finset.univ_nonempty a / a i) ^ 2 := by
    rw [hsup, hσ]
    exact Equiv.sum_comp σ fun i ↦ (Finset.univ.sup' Finset.univ_nonempty a / a i) ^ 2
  rw [hsum]

lemma integrableOn_ellipsoid_scaled {d : ℕ} (hd : 3 ≤ d) {a : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) :
    IntegrableOn (fun t : ℝ ↦ ∏ i : Fin d, (1 + (a i)⁻¹ ^ 2 * t) ^ (-(1 / 2 : ℝ)))
      (Set.Ioi (0 : ℝ)) := by
  have hint := (MeasureTheory.integrableOn_ellipsoidCapacity hd ha).const_mul (∏ i : Fin d, a i)
  refine MeasureTheory.IntegrableOn.congr_fun hint (fun t ht ↦ ?_) measurableSet_Ioi
  have ht_pos : 0 < t := ht
  have h1 : ∀ i, 0 < 1 + (a i)⁻¹ ^ 2 * t := fun i ↦ by positivity
  have hprod_pos : 0 < ∏ i : Fin d, (1 + (a i)⁻¹ ^ 2 * t) := Finset.prod_pos fun i _ ↦ h1 i
  have ha_prod_pos : 0 < ∏ i : Fin d, a i := Finset.prod_pos fun i _ ↦ ha i
  have hprod_eq : ∏ i : Fin d, (a i ^ 2 + t) =
      (∏ i : Fin d, a i) ^ 2 * ∏ i : Fin d, (1 + (a i)⁻¹ ^ 2 * t) := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    congr 1; ext i; field_simp [(ha i).ne']
  rw [hprod_eq, Real.mul_rpow (sq_nonneg _) hprod_pos.le,
    ← Real.rpow_natCast (∏ i, a i) 2, ← Real.rpow_mul ha_prod_pos.le,
    show (↑(2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
    ← mul_assoc, mul_inv_cancel₀ ha_prod_pos.ne', one_mul,
    ← Real.finsetProd_rpow _ _ fun i _ ↦ (h1 i).le]

lemma ellipsoidCapacityIntegral_eq_scaled {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    MeasureTheory.ellipsoidCapacityIntegral a =
      (∏ i : Fin d, a i)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), ∏ i : Fin d, (1 + (a i)⁻¹ ^ 2 * t) ^ (-(1 / 2 : ℝ)) := by
  rw [MeasureTheory.ellipsoidCapacityIntegral_def, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht_pos : 0 < t := ht
  have h1 : ∀ i, 0 < 1 + (a i)⁻¹ ^ 2 * t := fun i ↦ by positivity
  have hprod_pos : 0 < ∏ i : Fin d, (1 + (a i)⁻¹ ^ 2 * t) := Finset.prod_pos fun i _ ↦ h1 i
  have ha_prod_pos : 0 < ∏ i : Fin d, a i := Finset.prod_pos fun i _ ↦ ha i
  have hprod_eq : ∏ i : Fin d, (a i ^ 2 + t) =
      (∏ i : Fin d, a i) ^ 2 * ∏ i : Fin d, (1 + (a i)⁻¹ ^ 2 * t) := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    congr 1; ext i; field_simp [(ha i).ne']
  rw [hprod_eq, Real.mul_rpow (sq_nonneg _) hprod_pos.le,
    ← Real.rpow_natCast (∏ i, a i) 2, ← Real.rpow_mul ha_prod_pos.le,
    show (↑(2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
    ← Real.finsetProd_rpow _ _ fun i _ ↦ (h1 i).le]

lemma G_openEllipsoid_eq {d : ℕ} (hd : 3 ≤ d) {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    G (TorsionalRigidity.openEllipsoidOpen a) =
      G (TauCeti.PDE.ballOpen (d := d) 0 1) * (2 * (d : ℝ) / ((d : ℝ) - 2)) *
        (∫ t in Set.Ioi (0 : ℝ),
          (∑ i : Fin d, (a i)⁻¹ ^ 2) *
            ∏ i : Fin d, (1 + (a i)⁻¹ ^ 2 * t) ^ (-(1 / 2 : ℝ)))⁻¹ := by
  have : NeZero d := ⟨by omega⟩
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hprod_pos : 0 < ∏ i : Fin d, a i := Finset.prod_pos fun i _ ↦ ha i
  have hT : T_paper (TorsionalRigidity.openEllipsoidOpen a) =
      (d : ℝ) * tau d * (∏ i, a i) * (∑ i, (a i)⁻¹ ^ 2)⁻¹ := by
    rw [T_paper_openEllipsoidOpen ha, tau_def]
    have hd0 : (d : ℝ) ≠ 0 := by linarith
    have hd2 : (d : ℝ) + 2 ≠ 0 := by linarith
    field_simp [hd0, hd2]
  have hcap : newtonCap (closure (TorsionalRigidity.openEllipsoidOpen a :
        Set (EuclideanSpace ℝ (Fin d)))) =
      (2 * kappa d / ((d : ℝ) - 2)) * (∏ i, a i) *
        (∫ t in Set.Ioi (0 : ℝ), ∏ i : Fin d, (1 + (a i)⁻¹ ^ 2 * t) ^ (-(1 / 2 : ℝ)))⁻¹ := by
    rw [TorsionalRigidity.coe_openEllipsoidOpen, Convex.closure_openEllipsoid ha,
      newtonCap_closedEllipsoid hd ha, ellipsoidCapacityIntegral_eq_scaled ha, mul_inv]
    have hd2 : (d : ℝ) - 2 ≠ 0 := by linarith
    rw [inv_inv, show (d : ℝ) / 2 - 1 = ((d : ℝ) - 2) / 2 by ring]
    field_simp [hd2]
  have hvol : volume.real (TorsionalRigidity.openEllipsoidOpen a :
        Set (EuclideanSpace ℝ (Fin d))) =
      (∏ i, a i) * omega d := by
    rw [TorsionalRigidity.volume_real_openEllipsoidOpen ha, omega_def]
  rw [G_def, hT, hcap, hvol, G_ballOpen hd 0 zero_lt_one, MeasureTheory.integral_const_mul,
    mul_inv, mul_pow]
  have hSc_pos : 0 < ∑ i : Fin d, (a i)⁻¹ ^ 2 :=
    Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (inv_pos.2 (ha i))) Finset.univ_nonempty
  have hI_pos : 0 < ∫ t in Set.Ioi (0 : ℝ),
      ∏ i : Fin d, (1 + (a i)⁻¹ ^ 2 * t) ^ (-(1 / 2 : ℝ)) := by
    have he := MeasureTheory.ellipsoidCapacityIntegral_pos hd ha
    rw [ellipsoidCapacityIntegral_eq_scaled ha] at he
    exact (mul_pos_iff_of_pos_left (inv_pos.2 hprod_pos)).1 he
  have h1 : (d : ℝ) - 2 ≠ 0 := by linarith
  have h2 : omega d ≠ 0 := (omega_pos d).ne'
  field_simp [hprod_pos.ne', hSc_pos.ne', hI_pos.ne', h1, h2]

/-! ### 2. Bounded Aspect Ratio for Ellipsoid-Dominated Maximizing Sets: Theorem 1 -/

/-- **Theorem 1 (`(e22)`)**: if `d ≥ 3`, `Ω` is an admissible convex domain with `G(Ω) ≥ G(B_1)`
and John's ellipsoid `E(d⁻¹ a)` (`E(d⁻¹ a) ⊆ Ω ⊆ E(a)` up to rigid motion), and `b = a ∘ σ`
is sorted `b_1 ≥ ... ≥ b_d`, then `b_{d-2} / b_d ≤ exp(2^{(d-2)/2} d^{2d+1} / (d-2))`. -/
theorem the1 {d : ℕ} (hd : 3 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsAdmissibleConvex Ω) (hG : G (TauCeti.PDE.ballOpen (d := d) 0 1) ≤ G Ω)
    {g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)}
    {a b : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    (σ : Equiv.Perm (Fin d)) (hσ : b = a ∘ σ) (hb_anti : Antitone b)
    (h_in : TorsionalRigidity.mapOpens g (TorsionalRigidity.openEllipsoidOpen ((d : ℝ)⁻¹ • a)) ≤ Ω)
    (h_out : Ω ≤ TorsionalRigidity.mapOpens g (TorsionalRigidity.openEllipsoidOpen a)) :
    b ⟨d - 3, by omega⟩ / b ⟨d - 1, by omega⟩ ≤
      Real.exp ((2 : ℝ) ^ (((d : ℝ) - 2) / 2) * (d : ℝ) ^ (2 * d + 1) / ((d : ℝ) - 2)) := by
  have : NeZero d := ⟨by omega⟩
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  obtain ⟨hb_pos, hT_perm, hcap_perm, _⟩ := ellipsoid_perm_eq ha σ hσ
  let i2 : Fin d := ⟨d - 3, by omega⟩
  let i1 : Fin d := ⟨d - 2, by omega⟩
  let i0 : Fin d := ⟨d - 1, by omega⟩
  by_cases heq : b i2 = b i0
  · rw [heq, div_self (hb_pos i0).ne']
    exact Real.one_le_exp (div_nonneg (by positivity) (by linarith))
  have hlt : b i0 < b i2 := lt_of_le_of_ne (hb_anti (by simp [i2, i0]; omega)) (Ne.symm heq)
  let E_in := TorsionalRigidity.mapOpens g (TorsionalRigidity.openEllipsoidOpen ((d : ℝ)⁻¹ • a))
  let E_out := TorsionalRigidity.mapOpens g (TorsionalRigidity.openEllipsoidOpen a)
  have hE_out_bdd : Bornology.IsBounded (E_out : Set (EuclideanSpace ℝ (Fin d))) :=
    TorsionalRigidity.isBounded_mapOpens g (TorsionalRigidity.isBounded_openEllipsoidOpen ha)
  have hT_le : T_paper Ω ≤ (d : ℝ) * tau d * (∏ i, b i) * b i0 ^ 2 := by
    have h1 : T_paper Ω ≤ T_paper (TorsionalRigidity.openEllipsoidOpen b) := by
      calc T_paper Ω ≤ T_paper E_out := T_paper_mono h_out hE_out_bdd
        _ = T_paper (TorsionalRigidity.openEllipsoidOpen a) := T_paper_mapOpens g _
        _ = T_paper (TorsionalRigidity.openEllipsoidOpen b) := hT_perm.symm
    rw [T_paper_openEllipsoidOpen hb_pos] at h1
    have hinv_le : (∑ i : Fin d, (b i)⁻¹ ^ 2)⁻¹ ≤ b i0 ^ 2 := by
      have hterm : (b i0)⁻¹ ^ 2 ≤ ∑ i : Fin d, (b i)⁻¹ ^ 2 :=
        Finset.single_le_sum (fun i _ ↦ sq_nonneg ((b i)⁻¹)) (Finset.mem_univ i0)
      have h2 : (b i0 ^ 2)⁻¹ ≤ ∑ i : Fin d, (b i)⁻¹ ^ 2 := by simpa only [inv_pow] using hterm
      have hsum_pos : 0 < ∑ i : Fin d, (b i)⁻¹ ^ 2 :=
        Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (inv_pos.2 (hb_pos i))) Finset.univ_nonempty
      exact (inv_le_iff_one_le_mul₀ hsum_pos).2
        ((inv_le_iff_one_le_mul₀ (sq_pos_of_pos (hb_pos i0))).1 h2 |>.trans_eq (by ring))
    have htau_eq : omega d / ((d : ℝ) + 2) = (d : ℝ) * tau d := by
      rw [tau_def]; field_simp [hd_pos.ne']
    calc T_paper Ω ≤ (omega d / ((d : ℝ) + 2)) * (∏ i, b i) * (∑ i, (b i)⁻¹ ^ 2)⁻¹ := h1
      _ ≤ (d : ℝ) * tau d * (∏ i, b i) * b i0 ^ 2 := by
          rw [htau_eq]
          exact mul_le_mul_of_nonneg_left hinv_le
            (mul_nonneg (mul_nonneg hd_pos.le (tau_pos (by omega)).le)
              (Finset.prod_nonneg fun i _ ↦ (hb_pos i).le))
  have hvol_ge : (d : ℝ)⁻¹ ^ d * omega d * (∏ i, b i) ≤
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    have h1 := measureReal_mono (show (E_in : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω from h_in)
      (((isAdmissibleConvex_iff Ω).1 hΩ).2.1.measure_lt_top (μ := volume)).ne
    have hE_in_vol : volume.real (E_in : Set (EuclideanSpace ℝ (Fin d))) =
        (d : ℝ)⁻¹ ^ d * omega d * (∏ i, b i) := by
      have hvol_sc := TorsionalRigidity.volume_real_openEllipsoidOpen
        (a := (d : ℝ)⁻¹ • a) (fun i ↦ mul_pos (inv_pos.2 hd_pos) (ha i))
      rw [TorsionalRigidity.volume_real_mapOpens, hvol_sc, ← omega_def]
      have hprod_s : ∏ i : Fin d, ((d : ℝ)⁻¹ • a) i = (d : ℝ)⁻¹ ^ d * ∏ i : Fin d, a i := by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
      have hprod_ab : ∏ i : Fin d, a i = ∏ i : Fin d, b i := by
        rw [hσ]; exact (Equiv.prod_comp σ a).symm
      rw [hprod_s, hprod_ab]; ring
    linarith
  let c : Fin d → ℝ := fun i ↦ (b i)⁻¹ ^ 2
  have hc_mono : Monotone c := fun i j hij ↦ by
    have hb_le : b j ≤ b i := hb_anti hij
    have hinv : (b i)⁻¹ ≤ (b j)⁻¹ := inv_anti₀ (hb_pos j) hb_le
    exact sq_le_sq' (by linarith [inv_pos.2 (hb_pos i), inv_pos.2 (hb_pos j)]) hinv
  have h_log_pos : 0 < Real.log (1 + (b i2 / b i0) ^ 2) :=
    Real.log_pos (by linarith [sq_pos_of_pos (div_pos (hb_pos i2) (hb_pos i0))])
  have h_e_lb : (2 : ℝ) ^ (((2 : ℝ) - d) / 2) * (∏ i, b i)⁻¹ * b i0 ^ 2 *
      Real.log (1 + (b i2 / b i0) ^ 2) ≤ MeasureTheory.ellipsoidCapacityIntegral b := by
    rw [ellipsoidCapacityIntegral_eq_scaled hb_pos]
    have hprod_pos : 0 < ∏ i : Fin d, b i := Finset.prod_pos fun i _ ↦ hb_pos i
    rw [mul_assoc, mul_assoc, mul_left_comm ((2 : ℝ) ^ _) (∏ i, b i)⁻¹]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hprod_pos).le
    let f : ℝ → ℝ := fun t ↦ ∏ i : Fin d, (1 + c i * t) ^ (-(1 / 2 : ℝ))
    have hint_f : IntegrableOn f (Set.Ioi 0) := integrableOn_ellipsoid_scaled hd hb_pos
    have h_low : (2 : ℝ) ^ (((2 : ℝ) - d) / 2) * b i0 ^ 2 * Real.log (1 + (b i2 / b i0) ^ 2) ≤
        ∫ t in Set.Ioc 0 (b i2 ^ 2), f t := by
      let S : Finset (Fin d) := (Finset.univ.erase i0).erase i1
      have hi1_ne_i0 : i1 ≠ i0 := by simp [i1, i0, Fin.ext_iff]; omega
      have hS_card : S.card = d - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hi1_ne_i0, Finset.mem_univ i1⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_fin]
        omega
      have h_int_log : ∫ t in (0 : ℝ)..(b i2 ^ 2), (1 + c i0 * t)⁻¹ =
          b i0 ^ 2 * Real.log (1 + (b i2 / b i0) ^ 2) := by
        let Gfn : ℝ → ℝ := fun t ↦ b i0 ^ 2 * Real.log (1 + c i0 * t)
        have hderiv : ∀ t ∈ Set.uIcc 0 (b i2 ^ 2), HasDerivAt Gfn ((1 + c i0 * t)⁻¹) t := by
          intro t ht
          have ht0 : 0 ≤ t := by
            rw [Set.uIcc_of_le (sq_nonneg _)] at ht; exact ht.1
          have h1t : 0 < 1 + c i0 * t := by positivity
          have h1 : HasDerivAt (fun s ↦ 1 + c i0 * s) (c i0) t :=
            (((hasDerivAt_id t).const_mul (c i0)).const_add 1).congr_deriv (by ring)
          refine ((h1.log h1t.ne').const_mul (b i0 ^ 2)).congr_deriv ?_
          dsimp only [c]; field_simp [(hb_pos i0).ne']
        have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (ContinuousOn.intervalIntegrable (by
            refine ContinuousOn.inv₀ (continuousOn_const.add (continuousOn_const.mul
              continuousOn_id)) fun t ht ↦ ?_
            rw [Set.uIcc_of_le (sq_nonneg _)] at ht
            have ht0 : 0 ≤ t := ht.1
            have hc0 : 0 ≤ c i0 := sq_nonneg _
            exact (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hc0 ht0)).ne'))
        rw [heval]
        simp only [Gfn, mul_zero, add_zero, Real.log_one, sub_zero]
        congr 2; dsimp only [c]; ring
      rw [intervalIntegral.integral_of_le (sq_nonneg (b i2))] at h_int_log
      have h_pt : ∀ t ∈ Set.Ioc (0 : ℝ) (b i2 ^ 2),
          (2 : ℝ) ^ (((2 : ℝ) - d) / 2) * (1 + c i0 * t)⁻¹ ≤ f t := fun t ht ↦ by
        have ht0 : 0 < t := ht.1
        have htb : t ≤ b i2 ^ 2 := ht.2
        have hf_fac : f t = ((1 + c i0 * t) ^ (-(1 / 2 : ℝ)) * (1 + c i1 * t) ^ (-(1 / 2 : ℝ))) *
            ∏ i ∈ S, (1 + c i * t) ^ (-(1 / 2 : ℝ)) := by
          dsimp only [f, S]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
            ← Finset.mul_prod_erase (Finset.univ.erase i0) _
              (Finset.mem_erase.2 ⟨hi1_ne_i0, Finset.mem_univ i1⟩)]
          ring
        have h_pair : (1 + c i0 * t)⁻¹ ≤
            (1 + c i0 * t) ^ (-(1 / 2 : ℝ)) * (1 + c i1 * t) ^ (-(1 / 2 : ℝ)) := by
          have hc10 : c i1 ≤ c i0 := hc_mono (by simp [i1, i0]; omega)
          have hle1 : 1 + c i1 * t ≤ 1 + c i0 * t := by nlinarith [ht0]
          have hr1 : (1 + c i0 * t) ^ (-(1 / 2 : ℝ)) ≤ (1 + c i1 * t) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hle1 (by norm_num)
          have hsq : (1 + c i0 * t) ^ (-(1 / 2 : ℝ)) * (1 + c i0 * t) ^ (-(1 / 2 : ℝ)) =
              (1 + c i0 * t)⁻¹ := by
            rw [← Real.rpow_add (by positivity), show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
              Real.rpow_neg_one]
          rw [← hsq]
          exact mul_le_mul_of_nonneg_left hr1 (Real.rpow_nonneg (by positivity) _)
        have h_rest : (2 : ℝ) ^ (((2 : ℝ) - d) / 2) ≤
            ∏ i ∈ S, (1 + c i * t) ^ (-(1 / 2 : ℝ)) := by
          have h_each : ∀ i ∈ S, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤
              (1 + c i * t) ^ (-(1 / 2 : ℝ)) := fun i hi ↦ by
            have hi_lt : i ≤ i2 := by
              rw [Finset.mem_erase, Finset.mem_erase] at hi
              have hne1 : i.1 ≠ d - 2 := fun h ↦ hi.1 (Fin.ext h)
              have hne0 : i.1 ≠ d - 1 := fun h ↦ hi.2.1 (Fin.ext h)
              change i.1 ≤ d - 3; omega
            have hci : c i ≤ c i2 := hc_mono hi_lt
            have h2 : 1 + c i * t ≤ 2 := by
              have hprod_le : c i2 * t ≤ 1 := by
                dsimp only [c]
                calc (b i2)⁻¹ ^ 2 * t ≤ (b i2)⁻¹ ^ 2 * b i2 ^ 2 :=
                      mul_le_mul_of_nonneg_left htb (sq_nonneg _)
                  _ = 1 := by field_simp [(hb_pos i2).ne']
              nlinarith [ht0]
            exact Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by norm_num)
          have hprod_ge := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) h_each
          rw [Finset.prod_const, hS_card, ← Real.rpow_natCast _ (d - 2),
            ← Real.rpow_mul (by norm_num), Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat]
            at hprod_ge
          have hexp_eq : -(1 / 2 : ℝ) * ((d : ℝ) - 2) = ((2 : ℝ) - d) / 2 := by ring
          rwa [hexp_eq] at hprod_ge
        rw [hf_fac]
        exact (mul_le_mul h_rest h_pair (by positivity) (by positivity)).trans_eq (by ring)
      have hint_inv : IntegrableOn (fun t ↦ (1 + c i0 * t)⁻¹) (Set.Ioc 0 (b i2 ^ 2)) :=
        (ContinuousOn.inv₀ (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
          fun t (ht : t ∈ Set.Icc 0 (b i2 ^ 2)) ↦ (add_pos_of_pos_of_nonneg zero_lt_one
            (mul_nonneg (sq_nonneg _) ht.1)).ne').integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self
      calc (2 : ℝ) ^ (((2 : ℝ) - d) / 2) * b i0 ^ 2 * Real.log (1 + (b i2 / b i0) ^ 2)
          = (2 : ℝ) ^ (((2 : ℝ) - d) / 2) * (b i0 ^ 2 * Real.log (1 + (b i2 / b i0) ^ 2)) := by
            ring
        _ = (2 : ℝ) ^ (((2 : ℝ) - d) / 2) * ∫ t in Set.Ioc 0 (b i2 ^ 2), (1 + c i0 * t)⁻¹ := by
            rw [h_int_log]
        _ = ∫ t in Set.Ioc 0 (b i2 ^ 2), (2 : ℝ) ^ (((2 : ℝ) - d) / 2) * (1 + c i0 * t)⁻¹ := by
            rw [MeasureTheory.integral_const_mul]
        _ ≤ ∫ t in Set.Ioc 0 (b i2 ^ 2), f t :=
            MeasureTheory.setIntegral_mono_on (hint_inv.const_mul _)
              (hint_f.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc h_pt
    have h_mono := MeasureTheory.setIntegral_mono_set hint_f
      (ae_restrict_mem measurableSet_Ioi |>.mono fun t (ht : 0 < t) ↦ Finset.prod_nonneg fun _ _ ↦
        Real.rpow_nonneg (add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) ht.le)) _)
      (Eventually.of_forall fun t (ht : t ∈ Set.Ioc 0 (b i2 ^ 2)) ↦ ht.1)
    linarith [h_low, h_mono]
  have hcap_le : newtonCap (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
      (2 ^ ((d : ℝ) / 2) * kappa d / ((d : ℝ) - 2)) * (∏ i, b i) * (b i0 ^ 2)⁻¹ *
        (Real.log (1 + (b i2 / b i0) ^ 2))⁻¹ := by
    have h1 : newtonCap (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
        newtonCap (Convex.closedEllipsoid b) := by
      calc newtonCap (closure (Ω : Set (EuclideanSpace ℝ (Fin d))))
          ≤ newtonCap (closure (E_out : Set (EuclideanSpace ℝ (Fin d)))) :=
            newtonCap_mono (closure_mono (show (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ E_out
              from h_out)) hE_out_bdd.closure
        _ = newtonCap (Convex.closedEllipsoid a) := by
            rw [TorsionalRigidity.coe_mapOpens,
              show (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = g.toHomeomorph
                from rfl,
              ← g.toHomeomorph.image_closure,
              ← show (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = g.toHomeomorph
                from rfl,
              TorsionalRigidity.coe_openEllipsoidOpen, Convex.closure_openEllipsoid ha,
              newtonCap_image_affineIsometryEquiv]
        _ = newtonCap (Convex.closedEllipsoid b) := hcap_perm.symm
    rw [newtonCap_closedEllipsoid hd hb_pos] at h1
    have h_el_pos : 0 < (2 : ℝ) ^ (((2 : ℝ) - d) / 2) * (∏ i, b i)⁻¹ * b i0 ^ 2 *
        Real.log (1 + (b i2 / b i0) ^ 2) :=
      mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (inv_pos.2 (Finset.prod_pos fun i _ ↦ hb_pos i))) (sq_pos_of_pos (hb_pos i0))) h_log_pos
    have hinv_e := inv_anti₀ h_el_pos h_e_lb
    have hpow2 : ((2 : ℝ) ^ (((2 : ℝ) - d) / 2))⁻¹ = (2 : ℝ) ^ (((d : ℝ) - 2) / 2) := by
      rw [← Real.rpow_neg (by norm_num)]; congr 1; ring
    have hconst : kappa d / ((d : ℝ) / 2 - 1) *
        ((2 : ℝ) ^ (((2 : ℝ) - d) / 2) * (∏ i, b i)⁻¹ * b i0 ^ 2 *
          Real.log (1 + (b i2 / b i0) ^ 2))⁻¹ =
        (2 ^ ((d : ℝ) / 2) * kappa d / ((d : ℝ) - 2)) * (∏ i, b i) * (b i0 ^ 2)⁻¹ *
          (Real.log (1 + (b i2 / b i0) ^ 2))⁻¹ := by
      simp only [mul_inv, inv_inv, hpow2]
      have h2d : (2 : ℝ) * (2 : ℝ) ^ (((d : ℝ) - 2) / 2) = (2 : ℝ) ^ ((d : ℝ) / 2) := by
        conv_lhs => lhs; rw [← Real.rpow_one 2]
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      have hd2 : (d : ℝ) - 2 ≠ 0 := by linarith
      rw [show (d : ℝ) / 2 - 1 = ((d : ℝ) - 2) / 2 by ring, ← h2d]
      field_simp [hd2]
    calc newtonCap (closure (Ω : Set (EuclideanSpace ℝ (Fin d))))
        ≤ kappa d / ((d : ℝ) / 2 - 1) * (MeasureTheory.ellipsoidCapacityIntegral b)⁻¹ := h1
      _ ≤ kappa d / ((d : ℝ) / 2 - 1) *
            ((2 : ℝ) ^ (((2 : ℝ) - d) / 2) * (∏ i, b i)⁻¹ * b i0 ^ 2 *
              Real.log (1 + (b i2 / b i0) ^ 2))⁻¹ :=
          mul_le_mul_of_nonneg_left hinv_e (div_nonneg (kappa_pos hd).le (by linarith))
      _ = _ := hconst
  have hG_ub : G Ω ≤ ((2 : ℝ) ^ ((d : ℝ) / 2) * (d : ℝ) ^ (2 * d + 1) / ((d : ℝ) - 2)) *
      (kappa d * tau d / omega d ^ 2) * (Real.log (1 + (b i2 / b i0) ^ 2))⁻¹ := by
    rw [G_def]
    have hprod_pos : 0 < ∏ i, b i := Finset.prod_pos fun i _ ↦ hb_pos i
    have hvol_sq : ((d : ℝ)⁻¹ ^ d * omega d * ∏ i, b i) ^ 2 ≤
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ 2 :=
      pow_le_pow_left₀ (by have := (omega_pos d).le; positivity) hvol_ge 2
    have hnum_le := mul_le_mul hT_le hcap_le (newtonCap_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg hd_pos.le (tau_pos (d := d) (by omega)).le) hprod_pos.le)
        (sq_nonneg _))
    have hdiv := div_le_div₀
      ((mul_nonneg (T_paper_nonneg Ω) (newtonCap_nonneg _)).trans hnum_le)
      hnum_le
      (sq_pos_of_pos (mul_pos (mul_pos (pow_pos (inv_pos.2 hd_pos) d) (omega_pos d)) hprod_pos))
      hvol_sq
    refine hdiv.trans_eq ?_
    have hd0 : (d : ℝ) ≠ 0 := hd_pos.ne'
    have hd2 : (d : ℝ) - 2 ≠ 0 := by linarith
    have hom : omega d ≠ 0 := (omega_pos d).ne'
    have hb0 : b i0 ≠ 0 := (hb_pos i0).ne'
    have hlog : Real.log (1 + (b i2 / b i0) ^ 2) ≠ 0 := h_log_pos.ne'
    simp only [inv_pow]
    field_simp [hprod_pos.ne', hd0, hd2, hom, hb0, hlog]; ring
  rw [G_ballOpen hd 0 zero_lt_one] at hG
  have hG1_pos : 0 < kappa d * tau d / omega d ^ 2 :=
    div_pos (mul_pos (kappa_pos hd) (tau_pos (by omega))) (sq_pos_of_pos (omega_pos d))
  have h1_le : 1 ≤ ((2 : ℝ) ^ ((d : ℝ) / 2) * (d : ℝ) ^ (2 * d + 1) / ((d : ℝ) - 2)) *
      (Real.log (1 + (b i2 / b i0) ^ 2))⁻¹ :=
    (le_mul_iff_one_le_left hG1_pos).1 ((hG.trans hG_ub).trans_eq (by ring))
  have hlog_le : Real.log (1 + (b i2 / b i0) ^ 2) ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * (d : ℝ) ^ (2 * d + 1) / ((d : ℝ) - 2) := by
    rwa [← div_eq_mul_inv, one_le_div h_log_pos] at h1_le
  have hsq_le : (b i2 / b i0) ^ 2 ≤
      Real.exp ((2 : ℝ) ^ ((d : ℝ) / 2) * (d : ℝ) ^ (2 * d + 1) / ((d : ℝ) - 2)) := by
    have hexp := Real.exp_le_exp.2 hlog_le
    rw [Real.exp_log (by positivity)] at hexp
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq (div_pos (hb_pos i2) (hb_pos i0)).le] at hsqrt
  have hexp_half : Real.sqrt (Real.exp ((2 : ℝ) ^ ((d : ℝ) / 2) *
      (d : ℝ) ^ (2 * d + 1) / ((d : ℝ) - 2))) =
      Real.exp ((2 : ℝ) ^ (((d : ℝ) - 2) / 2) * (d : ℝ) ^ (2 * d + 1) / ((d : ℝ) - 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1
    have h2 : (2 : ℝ) ^ ((d : ℝ) / 2) * ((1 : ℝ) / 2) = (2 : ℝ) ^ (((d : ℝ) - 2) / 2) := by
      rw [show (1 : ℝ) / 2 = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
      congr 1; ring
    calc ((2 : ℝ) ^ ((d : ℝ) / 2) * (d : ℝ) ^ (2 * d + 1) / ((d : ℝ) - 2)) * (1 / 2)
        = ((2 : ℝ) ^ ((d : ℝ) / 2) * (1 / 2)) * (d : ℝ) ^ (2 * d + 1) / ((d : ℝ) - 2) := by ring
      _ = _ := by rw [h2]
  exact hsqrt.trans_eq hexp_half

end

end

end Papers.arxiv_2109_04915

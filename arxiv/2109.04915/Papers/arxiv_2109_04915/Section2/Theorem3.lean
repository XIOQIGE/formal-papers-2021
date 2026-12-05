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

public import Papers.arxiv_2109_04915.Section2.Theorem2Eccentricity

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Order.IsLUB

/-!
# Section 2, Part 4: Existence and Aspect-Ratio Bound in `𝔈_d(ε)` (`arXiv:2109.04915v2`)

Formalizes Theorem 3 (`the3`, `(e43)`--`(e45)`), monotonicity of `g_eps` (`g_eps_mono`,
`main.tex:531`), and the fixed-measure scaling corollary (`the3_fixed_measure`, `main.tex:533`).
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ENNReal Pointwise Topology

namespace Papers.arxiv_2109_04915

public section

noncomputable section

/-! ### Existence and Aspect-Ratio Bound in `𝔈_d(ε)`: Theorem 3 -/

private lemma ellipsoidEccentricity_ge_div_sq {d : ℕ} [NeZero d] (hd : 2 ≤ d) {b : Fin d → ℝ}
    (hb : ∀ i, 0 < b i) (hb_anti : Antitone b) (i : Fin d) :
    (b 0 / b i) ^ 2 ≤ ((d : ℝ) - 1) * ellipsoidEccentricity b := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 0 < (d : ℝ) - 1 := by linarith
  have hM : Finset.univ.sup' Finset.univ_nonempty b = b 0 :=
    le_antisymm (Finset.sup'_le _ _ fun j _ ↦ hb_anti (Fin.zero_le j))
      (Finset.le_sup' b (Finset.mem_univ 0))
  rw [ellipsoidEccentricity_def, hM, mul_inv_cancel_left₀ hd1.ne']
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [div_self (hb 0).ne', one_pow]
    have hsum : (d : ℝ) ≤ ∑ j : Fin d, (b 0 / b j) ^ 2 := by
      calc (d : ℝ) = ∑ _j : Fin d, (1 : ℝ) := by simp
        _ ≤ ∑ j : Fin d, (b 0 / b j) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            have h1 : 1 ≤ b 0 / b j := (one_le_div (hb j)).2 (hb_anti (Fin.zero_le j))
            nlinarith
    linarith
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0),
      div_self (hb 0).ne', one_pow, add_sub_cancel_left]
    exact Finset.single_le_sum (f := fun j : Fin d ↦ (b 0 / b j) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_erase.2 ⟨hi0, Finset.mem_univ i⟩)

private lemma high_dim_approx_ellipsoid_aspect_bound {d : ℕ} (hd : 4 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < (((d : ℝ) - 1) * ((d : ℝ) - 2) / ((d : ℝ) * ((d : ℝ) - 3))) ^
      ((1 : ℝ) / 2) - 1)
    {Ω E : Opens (EuclideanSpace ℝ (Fin d))} (hΩ_adm : IsAdmissibleConvex Ω)
    (hΩ_vol : volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) = omega d)
    (hE_ell : IsOpenEllipsoid E) (hΩE : Ω ≤ E)
    (hE_vol : volume.real (E : Set (EuclideanSpace ℝ (Fin d))) ≤ omega d * (1 + ε))
    (hG_gt : G (TauCeti.PDE.ballOpen (d := d) 0 1) < G Ω) :
    let η : ℝ := 1 - ((d : ℝ) * ((d : ℝ) - 3) / (((d : ℝ) - 1) * ((d : ℝ) - 2))) * (1 + ε) ^ 2
    let c_const : ℝ := Real.sqrt ((d : ℝ) - 1) * η⁻¹
    let M : ℝ := 2 * ((((d : ℝ) - 1) * ((d : ℝ) - 2) / ((d : ℝ) * ((d : ℝ) - 3))) ^
      ((1 : ℝ) / (2 * d))) * c_const ^ (((d : ℝ) - 1) / d)
    0 < η ∧
    Metric.diam (E : Set (EuclideanSpace ℝ (Fin d))) ≤ M ∧
    (M / 2) ^ (-((d : ℝ) - 1)) ≤ Convex.inradius (E : Set (EuclideanSpace ℝ (Fin d))) ∧
    Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin d))) /
      Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d))) ≤
        (2 : ℝ) ^ d * (((d : ℝ) * ((d : ℝ) - 1) ^ d * ((d : ℝ) - 2) / ((d : ℝ) - 3)) ^
          ((1 : ℝ) / 2)) * η ^ (1 - (d : ℝ)) := by
  have : NeZero d := ⟨by omega⟩
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have h1e_pos : 0 < 1 + ε := by linarith
  obtain ⟨hΩ_ne, hΩ_bdd, hΩ_conv⟩ := (isAdmissibleConvex_iff Ω).1 hΩ_adm
  let coef_d : ℝ := (d : ℝ) * ((d : ℝ) - 3) / (((d : ℝ) - 1) * ((d : ℝ) - 2))
  have hcoef_pos : 0 < coef_d :=
    div_pos (mul_pos hd_pos (by linarith)) (mul_pos (by linarith) (by linarith))
  have h1e_lt : (1 + ε) ^ 2 < coef_d⁻¹ := by
    have hlt : 1 + ε < (coef_d⁻¹) ^ ((1 : ℝ) / 2) := by
      have : coef_d⁻¹ = ((d : ℝ) - 1) * ((d : ℝ) - 2) / ((d : ℝ) * ((d : ℝ) - 3)) := by
        dsimp only [coef_d]; rw [inv_div]
      rw [this]; linarith
    have hsq := pow_lt_pow_left₀ hlt h1e_pos.le (by norm_num : 2 ≠ 0)
    rw [← Real.rpow_natCast (coef_d⁻¹ ^ ((1 : ℝ) / 2)) 2,
      ← Real.rpow_mul (inv_pos.2 hcoef_pos).le,
      show ((1 : ℝ) / 2) * (↑(2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at hsq
    exact hsq
  let η : ℝ := 1 - coef_d * (1 + ε) ^ 2
  have hη_pos : 0 < η := by
    dsimp only [η]
    rw [sub_pos, ← lt_div_iff₀' hcoef_pos, div_eq_mul_inv, one_mul]
    exact h1e_lt
  rcases (isOpenEllipsoid_iff E).1 hE_ell with ⟨g, a, ha, rfl⟩
  have h_ex_anti : ∃ σ : Equiv.Perm (Fin d), Antitone (a ∘ σ) := by
    let p : Fin d → ℝ := fun i ↦ -a i
    let σ₁ : Equiv.Perm (Fin d) := Tuple.sort p
    refine ⟨σ₁, fun i j hij ↦ ?_⟩
    have hm := Tuple.monotone_sort p hij
    dsimp only [Function.comp_def, p] at hm ⊢; linarith
  obtain ⟨σ, hb_anti⟩ := h_ex_anti
  let b' : Fin d → ℝ := a ∘ σ
  obtain ⟨hb', hT_p, hcap_p, hvol_p⟩ := ellipsoid_perm_eq ha σ rfl
  have hE_bdd : Bornology.IsBounded
      (TorsionalRigidity.mapOpens g (TorsionalRigidity.openEllipsoidOpen a) :
        Set (EuclideanSpace ℝ (Fin d))) :=
    TorsionalRigidity.isBounded_mapOpens g (TorsionalRigidity.isBounded_openEllipsoidOpen ha)
  have hG_chain : G Ω ≤ (1 + ε) ^ 2 * G (TorsionalRigidity.openEllipsoidOpen b') := by
    have hT := T_paper_mono hΩE hE_bdd
    have hcap := newtonCap_mono (closure_mono hΩE) hE_bdd.closure
    rw [T_paper_mapOpens] at hT
    have hcap' : newtonCap (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
        newtonCap (Convex.closedEllipsoid b') := by
      calc newtonCap (closure (Ω : Set (EuclideanSpace ℝ (Fin d))))
          ≤ newtonCap (closure (TorsionalRigidity.mapOpens g
              (TorsionalRigidity.openEllipsoidOpen a) :
                Set (EuclideanSpace ℝ (Fin d)))) := hcap
        _ = newtonCap (Convex.closedEllipsoid a) := by
            have hcl : closure (g '' (TorsionalRigidity.openEllipsoidOpen a :
                Set (EuclideanSpace ℝ (Fin d)))) =
                g '' closure (TorsionalRigidity.openEllipsoidOpen a :
                  Set (EuclideanSpace ℝ (Fin d))) :=
              (g.toHomeomorph.image_closure _).symm
            rw [TorsionalRigidity.coe_mapOpens, hcl,
              TorsionalRigidity.coe_openEllipsoidOpen, Convex.closure_openEllipsoid ha,
              newtonCap_image_affineIsometryEquiv]
        _ = newtonCap (Convex.closedEllipsoid b') := hcap_p.symm
    have hT' : T_paper Ω ≤ T_paper (TorsionalRigidity.openEllipsoidOpen b') := by
      rwa [hT_p]
    have hvolE : volume.real (TorsionalRigidity.openEllipsoidOpen b' :
        Set (EuclideanSpace ℝ (Fin d))) ≤ omega d * (1 + ε) := by
      rw [hvol_p, ← TorsionalRigidity.volume_real_mapOpens g]; exact hE_vol
    have hvolE_pos : 0 < volume.real (TorsionalRigidity.openEllipsoidOpen b' :
        Set (EuclideanSpace ℝ (Fin d))) := by
      rw [TorsionalRigidity.volume_real_openEllipsoidOpen hb', ← omega_def]
      exact mul_pos (Finset.prod_pos fun i _ ↦ hb' i) (omega_pos d)
    have hvol_sq : volume.real (TorsionalRigidity.openEllipsoidOpen b' :
        Set (EuclideanSpace ℝ (Fin d))) ^ 2 ≤ (omega d * (1 + ε)) ^ 2 :=
      pow_le_pow_left₀ hvolE_pos.le hvolE 2
    rw [G_def, G_def, hΩ_vol, TorsionalRigidity.coe_openEllipsoidOpen,
      Convex.closure_openEllipsoid hb', ← TorsionalRigidity.coe_openEllipsoidOpen (a := b')]
    calc T_paper Ω * newtonCap (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) / omega d ^ 2
        ≤ T_paper (TorsionalRigidity.openEllipsoidOpen b') *
            newtonCap (Convex.closedEllipsoid b') / omega d ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul hT' hcap' (newtonCap_nonneg _)
            (T_paper_nonneg _)) (sq_nonneg _)
      _ = (1 + ε) ^ 2 * (T_paper (TorsionalRigidity.openEllipsoidOpen b') *
            newtonCap (Convex.closedEllipsoid b') / (omega d * (1 + ε)) ^ 2) := by
          field_simp [(omega_pos d).ne', h1e_pos.ne']
      _ ≤ (1 + ε) ^ 2 * (T_paper (TorsionalRigidity.openEllipsoidOpen b') *
            newtonCap (Convex.closedEllipsoid b') /
            volume.real (TorsionalRigidity.openEllipsoidOpen b' :
              Set (EuclideanSpace ℝ (Fin d))) ^ 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (mul_nonneg (T_paper_nonneg _)
            (newtonCap_nonneg _)) (sq_pos_of_pos hvolE_pos) hvol_sq) (sq_nonneg _)
  let C : ℝ := ellipsoidEccentricity b'
  have hC_ge : 1 ≤ C := ellipsoidEccentricity_ge_one (by omega) hb'
  have hC_pos : 0 < C := by linarith
  have hGB1_pos : 0 < G (TauCeti.PDE.ballOpen (d := d) 0 1) := by
    rw [G_ballOpen (by omega) 0 zero_lt_one]
    exact div_pos (mul_pos (kappa_pos (by omega)) (tau_pos (by omega)))
      (sq_pos_of_pos (omega_pos d))
  have h_one_lt : 1 < (1 - η) * (1 - (1 + Real.sqrt C)⁻¹)⁻¹ := by
    have h3 := the2_iii_ellipsoid_eccentricity hd hb'
    have hlt : G (TauCeti.PDE.ballOpen (d := d) 0 1) <
        ((1 - η) * (1 - (1 + Real.sqrt C)⁻¹)⁻¹) * G (TauCeti.PDE.ballOpen (d := d) 0 1) := by
      have hm := mul_le_mul_of_nonneg_left h3 (sq_nonneg (1 + ε))
      have heq1 : (1 + ε) ^ 2 * (G (TauCeti.PDE.ballOpen (d := d) 0 1) * coef_d *
          (1 - (1 + Real.sqrt C)⁻¹)⁻¹) =
          ((1 - η) * (1 - (1 + Real.sqrt C)⁻¹)⁻¹) * G (TauCeti.PDE.ballOpen (d := d) 0 1) := by
        dsimp only [η]; ring
      exact lt_of_lt_of_le (hG_gt.trans_le hG_chain) (hm.trans_eq heq1)
    exact (lt_mul_iff_one_lt_left hGB1_pos).1 hlt
  have h_sqrtC : Real.sqrt C < η⁻¹ := by
    have h1_pos : 0 < 1 - (1 + Real.sqrt C)⁻¹ := by
      rw [sub_pos, inv_lt_one_iff₀]; exact Or.inr (by linarith [Real.sqrt_pos.2 hC_pos])
    have h1 : 1 - (1 + Real.sqrt C)⁻¹ < 1 - η := by
      rwa [← div_eq_mul_inv, one_lt_div h1_pos] at h_one_lt
    have h2 : η < (1 + Real.sqrt C)⁻¹ := by linarith
    have h3 : 1 + Real.sqrt C < η⁻¹ :=
      (lt_inv_comm₀ hη_pos (add_pos zero_lt_one (Real.sqrt_pos.2 hC_pos))).1 h2
    linarith
  have hC_lt : C < η ^ (-2 : ℝ) := by
    have hsq := pow_lt_pow_left₀ h_sqrtC (Real.sqrt_nonneg C) (by norm_num : 2 ≠ 0)
    rw [Real.sq_sqrt hC_pos.le, inv_pow, ← Real.rpow_natCast η 2, ← Real.rpow_neg hη_pos.le] at hsq
    simpa only [Nat.cast_ofNat] using hsq
  let c_const : ℝ := Real.sqrt ((d : ℝ) - 1) * η⁻¹
  have hc_pos : 0 < c_const := mul_pos (Real.sqrt_pos.2 (by linarith)) (inv_pos.2 hη_pos)
  have h_ratio : ∀ i : Fin d, b' 0 / b' i < c_const := fun i ↦ by
    have h1 := ellipsoidEccentricity_ge_div_sq (by omega) hb' hb_anti i
    have h2 : (b' 0 / b' i) ^ 2 < c_const ^ 2 := by
      dsimp only [c_const]
      rw [mul_pow, Real.sq_sqrt (by linarith), inv_pow]
      have hC_lt' : C < (η ^ 2)⁻¹ := by
        simpa only [← Real.rpow_natCast, ← Real.rpow_neg hη_pos.le, Nat.cast_ofNat] using hC_lt
      exact h1.trans_lt (mul_lt_mul_of_pos_left hC_lt' (by linarith))
    have h3 := Real.sqrt_lt_sqrt (sq_nonneg _) h2
    rwa [Real.sqrt_sq (div_pos (hb' 0) (hb' i)).le, Real.sqrt_sq hc_pos.le] at h3
  have hb0_prod : (b' 0) ^ d * c_const ^ (1 - (d : ℝ)) ≤ 1 + ε := by
    have hvol_ub : ∏ i : Fin d, b' i ≤ 1 + ε := by
      have h1 : volume.real (TorsionalRigidity.openEllipsoidOpen b' :
          Set (EuclideanSpace ℝ (Fin d))) ≤ omega d * (1 + ε) := by
        rw [hvol_p, ← TorsionalRigidity.volume_real_mapOpens g]; exact hE_vol
      rw [TorsionalRigidity.volume_real_openEllipsoidOpen hb', ← omega_def] at h1
      nlinarith [omega_pos d]
    have hprod_lb : (b' 0) ^ d * c_const ^ (1 - (d : ℝ)) ≤ ∏ i : Fin d, b' i := by
      have h1 : ∀ i ∈ Finset.univ.erase (0 : Fin d), b' 0 * c_const⁻¹ ≤ b' i := fun i _ ↦ by
        have hr := (h_ratio i).le
        rw [div_le_iff₀ (hb' i)] at hr
        calc b' 0 * c_const⁻¹ ≤ (c_const * b' i) * c_const⁻¹ :=
              mul_le_mul_of_nonneg_right hr (inv_nonneg.2 hc_pos.le)
          _ = b' i := by field_simp [hc_pos.ne']
      have hprod_er :=
        Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (hb' 0).le (inv_nonneg.2 hc_pos.le)) h1
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin]
        at hprod_er
      calc (b' 0) ^ d * c_const ^ (1 - (d : ℝ))
          = b' 0 * (b' 0 * c_const⁻¹) ^ (d - 1) := by
            rw [mul_pow, ← Real.rpow_natCast c_const⁻¹ (d - 1), Real.inv_rpow hc_pos.le,
              ← Real.rpow_neg hc_pos.le, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one,
              ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d),
              show -((d : ℝ) - 1) = 1 - (d : ℝ) by ring]
        _ ≤ b' 0 * ∏ i ∈ Finset.univ.erase (0 : Fin d), b' i :=
            mul_le_mul_of_nonneg_left hprod_er (hb' 0).le
        _ = ∏ i : Fin d, b' i := Finset.mul_prod_erase Finset.univ b' (Finset.mem_univ 0)
    exact hprod_lb.trans hvol_ub
  let M : ℝ := 2 * (coef_d⁻¹ ^ ((1 : ℝ) / (2 * d))) * c_const ^ (((d : ℝ) - 1) / d)
  have hM2_pos : 0 < M / 2 := by
    have hM_pos : 0 < M := mul_pos (mul_pos two_pos
      (Real.rpow_pos_of_pos (inv_pos.2 hcoef_pos) _)) (Real.rpow_pos_of_pos hc_pos _)
    exact half_pos hM_pos
  have hb0_le : b' 0 ≤ M / 2 := by
    have hpow_d : (b' 0) ^ d ≤ (1 + ε) * c_const ^ ((d : ℝ) - 1) := by
      calc (b' 0) ^ d = ((b' 0) ^ d * c_const ^ (1 - (d : ℝ))) * c_const ^ ((d : ℝ) - 1) := by
            rw [mul_assoc, ← Real.rpow_add hc_pos, show (1 - (d : ℝ)) + ((d : ℝ) - 1) = 0 by ring,
              Real.rpow_zero, mul_one]
        _ ≤ (1 + ε) * c_const ^ ((d : ℝ) - 1) :=
            mul_le_mul_of_nonneg_right hb0_prod (Real.rpow_nonneg hc_pos.le _)
    have hpow_le : (b' 0) ^ (d : ℝ) ≤ (M / 2) ^ (d : ℝ) := by
      have h1e_d : (1 + ε) ≤ (coef_d⁻¹) ^ ((1 : ℝ) / 2) := by
        have hlt := Real.sqrt_lt_sqrt (sq_nonneg _) h1e_lt
        rw [Real.sqrt_sq h1e_pos.le, Real.sqrt_eq_rpow] at hlt
        exact hlt.le
      calc (b' 0) ^ (d : ℝ) = (b' 0) ^ d := Real.rpow_natCast _ d
        _ ≤ (1 + ε) * c_const ^ ((d : ℝ) - 1) := hpow_d
        _ ≤ (coef_d⁻¹) ^ ((1 : ℝ) / 2) * c_const ^ ((d : ℝ) - 1) :=
            mul_le_mul_of_nonneg_right h1e_d (Real.rpow_nonneg hc_pos.le _)
        _ = (M / 2) ^ (d : ℝ) := by
            have hM2 : M / 2 =
                (coef_d⁻¹) ^ ((1 : ℝ) / (2 * d)) * c_const ^ (((d : ℝ) - 1) / d) := by
              dsimp only [M]; ring
            rw [hM2, Real.mul_rpow (Real.rpow_nonneg (inv_pos.2 hcoef_pos).le _)
              (Real.rpow_nonneg hc_pos.le _), ← Real.rpow_mul (inv_pos.2 hcoef_pos).le,
              ← Real.rpow_mul hc_pos.le]
            congr 2 <;> field_simp [hd_pos.ne']
    exact (Real.rpow_le_rpow_iff (hb' 0).le hM2_pos.le hd_pos).1 hpow_le
  have hdiam_E : Metric.diam
      (TorsionalRigidity.mapOpens g (TorsionalRigidity.openEllipsoidOpen a) :
        Set (EuclideanSpace ℝ (Fin d))) = 2 * b' 0 := by
    rw [TorsionalRigidity.coe_mapOpens, g.isometry.diam_image,
      TorsionalRigidity.coe_openEllipsoidOpen, Convex.diam_openEllipsoid ha]
    congr 1
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have hi : a i = b' (σ.symm i) := by simp [b']
      rw [hi]; exact hb_anti (Fin.zero_le _)
    · exact Finset.le_sup' a (Finset.mem_univ (σ 0))
  have hinr_E : Convex.inradius
      (TorsionalRigidity.mapOpens g (TorsionalRigidity.openEllipsoidOpen a) :
        Set (EuclideanSpace ℝ (Fin d))) = b' ⟨d - 1, by omega⟩ := by
    rw [TorsionalRigidity.coe_mapOpens, Convex.inradius_image_of_isometry g.isometry g.bijective,
      TorsionalRigidity.coe_openEllipsoidOpen, Convex.inradius_openEllipsoid ha]
    apply le_antisymm
    · exact Finset.inf'_le a (Finset.mem_univ (σ ⟨d - 1, by omega⟩))
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      have hi : a i = b' (σ.symm i) := by simp [b']
      rw [hi]; exact hb_anti (Fin.le_iff_val_le_val.2 (Nat.le_sub_one_of_lt (σ.symm i).isLt))
  have hb_min_lb : (M / 2) ^ (-((d : ℝ) - 1)) ≤ b' ⟨d - 1, by omega⟩ := by
    have hvol_lb : 1 ≤ ∏ i : Fin d, b' i := by
      have h1 : omega d ≤ volume.real (TorsionalRigidity.openEllipsoidOpen b' :
          Set (EuclideanSpace ℝ (Fin d))) := by
        rw [hvol_p, ← TorsionalRigidity.volume_real_mapOpens g, ← hΩ_vol]
        exact measureReal_mono hΩE hE_bdd.measure_lt_top.ne
      rw [TorsionalRigidity.volume_real_openEllipsoidOpen hb', ← omega_def] at h1
      exact (le_mul_iff_one_le_left (omega_pos d)).1 h1
    have hprod_ub : ∏ i : Fin d, b' i ≤ (M / 2) ^ (d - 1) * b' ⟨d - 1, by omega⟩ := by
      have hi_le : ∀ i ∈ Finset.univ.erase (⟨d - 1, by omega⟩ : Fin d), b' i ≤ M / 2 := fun i _ ↦
        (hb_anti (Fin.zero_le i)).trans hb0_le
      have hpr := Finset.prod_le_prod₀ (fun i _ ↦ (hb' i).le) hi_le
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at hpr
      calc ∏ i : Fin d, b' i = b' ⟨d - 1, by omega⟩ *
            ∏ i ∈ Finset.univ.erase (⟨d - 1, by omega⟩ : Fin d), b' i :=
            (Finset.mul_prod_erase Finset.univ b' (Finset.mem_univ _)).symm
        _ ≤ b' ⟨d - 1, by omega⟩ * (M / 2) ^ (d - 1) :=
            mul_le_mul_of_nonneg_left hpr (hb' _).le
        _ = (M / 2) ^ (d - 1) * b' ⟨d - 1, by omega⟩ := by ring
    have hpow_eq : (M / 2) ^ (-((d : ℝ) - 1)) = ((M / 2) ^ (d - 1))⁻¹ := by
      rw [Real.rpow_neg hM2_pos.le, ← Real.rpow_natCast (M / 2) (d - 1),
        Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    rw [hpow_eq, inv_le_iff_one_le_mul₀' (pow_pos hM2_pos _)]
    exact hvol_lb.trans hprod_ub
  have hdiam_Ω : Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin d))) ≤ M :=
    (Metric.diam_mono hΩE hE_bdd).trans (hdiam_E.symm ▸ by linarith)
  have hvol_inr := Convex.volume_real_le_inradius_mul_diam_rpow Ω.isOpen hΩ_bdd hΩ_conv hΩ_ne
  rw [hΩ_vol, ← omega_def] at hvol_inr
  have hr_pos : 0 < Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    Convex.inradius_pos_of_isOpen Ω.isOpen hΩ_ne hΩ_bdd
  have h_1_le : 1 ≤ Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d))) * (d : ℝ) *
      Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ (d - 1) := by
    have h1 : omega d ≤ omega d * (Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d))) *
        (d : ℝ) * Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ (d - 1)) := by linarith
    exact (le_mul_iff_one_le_right (omega_pos d)).1 h1
  have h_dr : Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin d))) /
      Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d))) ≤ (d : ℝ) * M ^ d := by
    rw [div_le_iff₀ hr_pos]
    have h1 : Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin d))) ≤
        Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d))) * (d : ℝ) *
          Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ d := by
      calc Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin d)))
          = 1 * Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin d))) := (one_mul _).symm
        _ ≤ (Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d))) * (d : ℝ) *
              Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ (d - 1)) *
              Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
            mul_le_mul_of_nonneg_right h_1_le Metric.diam_nonneg
        _ = Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d))) * (d : ℝ) *
              (Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ (d - 1) *
                Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by ring
        _ = Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d))) * (d : ℝ) *
              Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ d := by
            congr 1; rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
    have h2 : Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ d ≤ M ^ d :=
      pow_le_pow_left₀ Metric.diam_nonneg hdiam_Ω d
    calc Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin d)))
        ≤ Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d))) * (d : ℝ) *
            Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ d := h1
      _ ≤ Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d))) * (d : ℝ) * M ^ d :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hr_pos.le hd_pos.le)
      _ = (d : ℝ) * M ^ d * Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin d))) := by ring
  have h_dMd : (d : ℝ) * M ^ d =
      (2 : ℝ) ^ d * (((d : ℝ) * ((d : ℝ) - 1) ^ d * ((d : ℝ) - 2) / ((d : ℝ) - 3)) ^
        ((1 : ℝ) / 2)) * η ^ (1 - (d : ℝ)) := by
    dsimp only [M]
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (_ ^ _) d, ← Real.rpow_natCast (_ ^ _) d,
      ← Real.rpow_mul (inv_pos.2 hcoef_pos).le, ← Real.rpow_mul hc_pos.le,
      show (1 : ℝ) / (2 * d) * (↑d : ℝ) = 1 / 2 by field_simp [hd_pos.ne'],
      show (((d : ℝ) - 1) / d) * (↑d : ℝ) = (d : ℝ) - 1 by field_simp [hd_pos.ne']]
    have hsqrt_pow : ((d : ℝ) - 1) ^ (((d : ℝ) - 1) / 2) =
        (((d : ℝ) - 1) ^ (d - 1)) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast ((d : ℝ) - 1) (d - 1), ← Real.rpow_mul (by linarith),
        Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring_nf
    have hc_pow : c_const ^ ((d : ℝ) - 1) =
        (((d : ℝ) - 1) ^ (d - 1)) ^ ((1 : ℝ) / 2) * η ^ (1 - (d : ℝ)) := by
      dsimp only [c_const]
      rw [Real.mul_rpow (Real.sqrt_nonneg _) (inv_pos.2 hη_pos).le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by linarith), show ((1 : ℝ) / 2) * ((d : ℝ) - 1) = ((d : ℝ) - 1) / 2 by
          ring, hsqrt_pow, Real.inv_rpow hη_pos.le, ← Real.rpow_neg hη_pos.le]
      congr 2; ring
    rw [hc_pow]
    have hcoef_inv : coef_d⁻¹ = ((d : ℝ) - 1) * ((d : ℝ) - 2) / ((d : ℝ) * ((d : ℝ) - 3)) := by
      dsimp only [coef_d]; rw [inv_div]
    have hprod_sqrt : (d : ℝ) * (coef_d⁻¹ ^ ((1 : ℝ) / 2) *
        (((d : ℝ) - 1) ^ (d - 1)) ^ ((1 : ℝ) / 2)) =
        ((d : ℝ) * ((d : ℝ) - 1) ^ d * ((d : ℝ) - 2) / ((d : ℝ) - 3)) ^ ((1 : ℝ) / 2) := by
      have hd_sqrt : (d : ℝ) = ((d : ℝ) ^ 2) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_mul hd_pos.le]; simp
      conv_lhs => lhs; rw [hd_sqrt]
      have h_d1_nn : 0 ≤ ((d : ℝ) - 1) ^ (d - 1) := pow_nonneg (by linarith) (d - 1)
      rw [← Real.mul_rpow (inv_pos.2 hcoef_pos).le h_d1_nn,
        ← Real.mul_rpow (sq_nonneg _) (mul_nonneg (inv_pos.2 hcoef_pos).le h_d1_nn),
        hcoef_inv]
      congr 1
      rw [show (d : ℝ) ^ 2 * (((d : ℝ) - 1) * ((d : ℝ) - 2) / ((d : ℝ) * ((d : ℝ) - 3)) *
          ((d : ℝ) - 1) ^ (d - 1)) = (d : ℝ) * (((d : ℝ) - 1) * ((d : ℝ) - 1) ^ (d - 1)) *
          ((d : ℝ) - 2) / ((d : ℝ) - 3) by field_simp [hd_pos.ne', (by linarith : (d : ℝ) - 3 ≠ 0)],
        ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
    calc (d : ℝ) * ((2 : ℝ) ^ d * (coef_d⁻¹ ^ ((1 : ℝ) / 2)) *
            ((((d : ℝ) - 1) ^ (d - 1)) ^ ((1 : ℝ) / 2) * η ^ (1 - (d : ℝ))))
        = (2 : ℝ) ^ d * ((d : ℝ) * (coef_d⁻¹ ^ ((1 : ℝ) / 2) *
            (((d : ℝ) - 1) ^ (d - 1)) ^ ((1 : ℝ) / 2))) * η ^ (1 - (d : ℝ)) := by ring
      _ = _ := by rw [hprod_sqrt]
  refine ⟨hη_pos, ?_, ?_, h_dr.trans_eq h_dMd⟩
  · refine hdiam_E.trans_le ?_
    have hM_eq : 2 * ((((d : ℝ) - 1) * ((d : ℝ) - 2) / ((d : ℝ) * ((d : ℝ) - 3))) ^
        ((1 : ℝ) / (2 * d))) * c_const ^ (((d : ℝ) - 1) / d) = M := by
      dsimp only [M, coef_d]; rw [inv_div]
    rw [hM_eq]; linarith
  · refine hinr_E.symm ▸ hb_min_lb.trans_eq' ?_
    have hM_eq : 2 * ((((d : ℝ) - 1) * ((d : ℝ) - 2) / ((d : ℝ) * ((d : ℝ) - 3))) ^
        ((1 : ℝ) / (2 * d))) * c_const ^ (((d : ℝ) - 1) / d) = M := by
      dsimp only [M, coef_d]; rw [inv_div]
    rw [hM_eq]

/-- **Theorem 3 (`(e43)`--`(e45)`)**: if `d ≥ 4` and `0 ≤ ε < ((d-1)(d-2)/(d(d-3)))^{1/2} - 1`,
then `𝔈_d(ε)` admits a maximizer `Ωε` of `G` with `|Ωε| = ω_d` and aspect-ratio bound `(e45)`. -/
theorem the3 {d : ℕ} (hd : 4 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < (((d : ℝ) - 1) * ((d : ℝ) - 2) / ((d : ℝ) * ((d : ℝ) - 3))) ^
      ((1 : ℝ) / 2) - 1) :
    ∃ Ωε : Opens (EuclideanSpace ℝ (Fin d)),
      IsInApproxEllipsoidClass ε Ωε ∧
      G Ωε = g_eps (d := d) ε ∧
      (∀ Ω : Opens (EuclideanSpace ℝ (Fin d)), IsInApproxEllipsoidClass ε Ω → G Ω ≤ G Ωε) ∧
      Metric.diam (Ωε : Set (EuclideanSpace ℝ (Fin d))) /
        Convex.inradius (Ωε : Set (EuclideanSpace ℝ (Fin d))) ≤
          (2 : ℝ) ^ d * (((d : ℝ) * ((d : ℝ) - 1) ^ d * ((d : ℝ) - 2) / ((d : ℝ) - 3)) ^
            ((1 : ℝ) / 2)) *
            (1 - ((d : ℝ) * ((d : ℝ) - 3) / (((d : ℝ) - 1) * ((d : ℝ) - 2))) *
              (1 + ε) ^ 2) ^ (1 - (d : ℝ)) := by
  have : NeZero d := ⟨by omega⟩
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  let B₁ : Opens (EuclideanSpace ℝ (Fin d)) := TauCeti.PDE.ballOpen 0 1
  have hB₁_mem : IsInApproxEllipsoidClass ε B₁ := ballOpen_one_mem_approxEllipsoidClass hε0
  let S : Set ℝ :=
    {x : ℝ | ∃ Ω : Opens (EuclideanSpace ℝ (Fin d)), IsInApproxEllipsoidClass ε Ω ∧ G Ω = x}
  have hS_ne : S.Nonempty := ⟨G B₁, B₁, hB₁_mem, rfl⟩
  have hS_bdd : BddAbove S := ⟨(d : ℝ) ^ (2 * d) * G B₁, fun _ ⟨Ω, hΩ, heq⟩ ↦
    heq ▸ the2_ii_convex_le (by omega) hΩ.isAdmissibleConvex⟩
  have hg_ge : G B₁ ≤ g_eps (d := d) ε := by
    rw [g_eps_def]; exact le_csSup hS_bdd ⟨B₁, hB₁_mem, rfl⟩
  let η : ℝ := 1 - ((d : ℝ) * ((d : ℝ) - 3) / (((d : ℝ) - 1) * ((d : ℝ) - 2))) * (1 + ε) ^ 2
  have hη_pos : 0 < η := by
    have h1e : 0 < 1 + ε := by linarith
    have h1e_lt : 1 + ε < (((d : ℝ) - 1) * ((d : ℝ) - 2) / ((d : ℝ) * ((d : ℝ) - 3))) ^
        ((1 : ℝ) / 2) := by linarith
    have hc_pos : 0 < (d : ℝ) * ((d : ℝ) - 3) / (((d : ℝ) - 1) * ((d : ℝ) - 2)) :=
      div_pos (mul_pos hd_pos (by linarith)) (mul_pos (by linarith) (by linarith))
    have hc_inv_pos : 0 < ((d : ℝ) - 1) * ((d : ℝ) - 2) / ((d : ℝ) * ((d : ℝ) - 3)) :=
      div_pos (mul_pos (by linarith) (by linarith)) (mul_pos hd_pos (by linarith))
    have hsq := pow_lt_pow_left₀ h1e_lt h1e.le (by norm_num : 2 ≠ 0)
    rw [← Real.rpow_natCast ((((d : ℝ) - 1) * ((d : ℝ) - 2) / ((d : ℝ) * ((d : ℝ) - 3))) ^
        ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hc_inv_pos.le,
      show ((1 : ℝ) / 2) * (↑(2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at hsq
    dsimp only [η]; rw [sub_pos, ← lt_div_iff₀' hc_pos, one_div, inv_div]; exact hsq
  rcases eq_or_lt_of_le hg_ge with hg_eq | hg_lt
  · refine ⟨B₁, hB₁_mem, hg_eq, fun Ω hΩ ↦ ?_, ?_⟩
    · rw [hg_eq, g_eps_def]; exact le_csSup hS_bdd ⟨Ω, hΩ, rfl⟩
    · have hdiam : Metric.diam (B₁ : Set (EuclideanSpace ℝ (Fin d))) ≤ 2 := by
        rw [TauCeti.PDE.coe_ballOpen]
        exact (Metric.diam_ball zero_le_one).trans_eq (by ring)
      have hinr : Convex.inradius (B₁ : Set (EuclideanSpace ℝ (Fin d))) = 1 := by
        rw [← TorsionalRigidity.inradius_eq_convexInradius,
          TauCeti.PDE.inradius_ballOpen 0 zero_lt_one]
      have hratio_le : Metric.diam (B₁ : Set (EuclideanSpace ℝ (Fin d))) /
          Convex.inradius (B₁ : Set (EuclideanSpace ℝ (Fin d))) ≤ 2 := by
        rw [hinr, div_one]; exact hdiam
      have h2d : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
        simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ d)
      have hrad : (1 : ℝ) ≤ ((d : ℝ) * ((d : ℝ) - 1) ^ d * ((d : ℝ) - 2) / ((d : ℝ) - 3)) ^
          ((1 : ℝ) / 2) := by
        refine Real.one_le_rpow ?_ (by norm_num)
        rw [le_div_iff₀ (by linarith)]
        have hp : (1 : ℝ) ≤ ((d : ℝ) - 1) ^ d := one_le_pow₀ (by linarith)
        have hdp : (4 : ℝ) ≤ (d : ℝ) * ((d : ℝ) - 1) ^ d := by nlinarith
        nlinarith
      have hη_le1 : η ≤ 1 := by
        have hnn : 0 ≤ (d : ℝ) * ((d : ℝ) - 3) / (((d : ℝ) - 1) * ((d : ℝ) - 2)) *
            (1 + ε) ^ 2 :=
          mul_nonneg (div_nonneg (mul_nonneg hd_pos.le (by linarith))
            (mul_nonneg (by linarith) (by linarith))) (sq_nonneg _)
        dsimp only [η]; linarith
      have hη_ge1 : (1 : ℝ) ≤ η ^ (1 - (d : ℝ)) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hη_pos hη_le1 (by linarith)
      have h2d_nn : (0 : ℝ) ≤ (2 : ℝ) ^ d := pow_nonneg (by norm_num) d
      have hrad_nn : 0 ≤ ((d : ℝ) * ((d : ℝ) - 1) ^ d * ((d : ℝ) - 2) / ((d : ℝ) - 3)) ^
          ((1 : ℝ) / 2) :=
        Real.rpow_nonneg (div_nonneg (mul_nonneg (mul_nonneg hd_pos.le
          (pow_nonneg (by linarith) d)) (by linarith)) (by linarith)) _
      calc Metric.diam (B₁ : Set (EuclideanSpace ℝ (Fin d))) /
            Convex.inradius (B₁ : Set (EuclideanSpace ℝ (Fin d))) ≤ 2 := hratio_le
        _ ≤ (2 : ℝ) ^ d := h2d
        _ = (2 : ℝ) ^ d * 1 * 1 := by ring
        _ ≤ (2 : ℝ) ^ d * (((d : ℝ) * ((d : ℝ) - 1) ^ d * ((d : ℝ) - 2) / ((d : ℝ) - 3)) ^
              ((1 : ℝ) / 2)) * η ^ (1 - (d : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrad h2d_nn) hη_ge1 zero_le_one
              (mul_nonneg h2d_nn hrad_nn)
  · obtain ⟨u, -, hu_tend, hu_mem⟩ := exists_seq_tendsto_sSup hS_ne hS_bdd
    rw [← g_eps_def] at hu_tend
    have h_ev : ∃ N : ℕ, ∀ n ≥ N, G B₁ < u n := by
      have hnhd := Metric.tendsto_atTop.1 hu_tend ((g_eps (d := d) ε - G B₁) / 2) (by linarith)
      obtain ⟨N, hN⟩ := hnhd
      refine ⟨N, fun n hn ↦ ?_⟩
      have h1 := hN n hn
      rw [Real.dist_eq, abs_lt] at h1
      linarith
    obtain ⟨N, hN⟩ := h_ev
    have hu_mem' : ∀ n, ∃ Ω : Opens (EuclideanSpace ℝ (Fin d)),
        IsInApproxEllipsoidClass ε Ω ∧ G Ω = u (n + N) := fun n ↦ hu_mem (n + N)
    choose Ωₙ hΩₙ_mem hΩₙ_eq using hu_mem'
    have hΩₙ_gt : ∀ n, G B₁ < G (Ωₙ n) := fun n ↦ by
      rw [hΩₙ_eq n]; exact hN (n + N) (Nat.le_add_left N n)
    let c_const : ℝ := Real.sqrt ((d : ℝ) - 1) * η⁻¹
    let M : ℝ := 2 * ((((d : ℝ) - 1) * ((d : ℝ) - 2) / ((d : ℝ) * ((d : ℝ) - 3))) ^
      ((1 : ℝ) / (2 * d))) * c_const ^ (((d : ℝ) - 1) / d)
    have hc_pos : 0 < c_const := mul_pos (Real.sqrt_pos.2 (by linarith)) (inv_pos.2 hη_pos)
    have hM_pos : 0 < M := mul_pos (mul_pos two_pos
      (Real.rpow_pos_of_pos (div_pos (mul_pos (by linarith) (by linarith))
        (mul_pos hd_pos (by linarith))) _)) (Real.rpow_pos_of_pos hc_pos _)
    let δ₀ : ℝ := (M / 2) ^ (-((d : ℝ) - 1))
    let r₀ : ℝ := ((d : ℝ) * M ^ (d - 1))⁻¹
    have hδ₀_pos : 0 < δ₀ := Real.rpow_pos_of_pos (half_pos hM_pos) _
    have hr₀_pos : 0 < r₀ := inv_pos.2 (mul_pos hd_pos (pow_pos hM_pos _))
    have h_ell_data : ∀ n, ∃ E : Opens (EuclideanSpace ℝ (Fin d)),
        IsOpenEllipsoid E ∧ Ωₙ n ≤ E ∧
        volume.real (E : Set (EuclideanSpace ℝ (Fin d))) ≤ omega d * (1 + ε) ∧
        Metric.diam (E : Set (EuclideanSpace ℝ (Fin d))) ≤ M ∧
        δ₀ ≤ Convex.inradius (E : Set (EuclideanSpace ℝ (Fin d))) := fun n ↦ by
      obtain ⟨hconv, hvol, E, hE, hEvol, hΩE⟩ := (isInApproxEllipsoidClass_iff ε (Ωₙ n)).1
        (hΩₙ_mem n)
      obtain ⟨-, hEdiam, hEinr, -⟩ := high_dim_approx_ellipsoid_aspect_bound hd hε0 hε1
        (hΩₙ_mem n).isAdmissibleConvex hvol hE hΩE hEvol (hΩₙ_gt n)
      exact ⟨E, hE, hΩE, hEvol, hEdiam, hEinr⟩
    choose Eₙ hEₙ_ell hΩE hEvol hEdiam hEinr using h_ell_data
    have hΩ_diam : ∀ n, Metric.diam (Ωₙ n : Set (EuclideanSpace ℝ (Fin d))) ≤ M := fun n ↦
      (Metric.diam_mono (hΩE n) ((isAdmissibleConvex_iff _).1
        (hEₙ_ell n).isAdmissibleConvex).2.1).trans (hEdiam n)
    have hΩ_inr : ∀ n, r₀ ≤ Convex.inradius (Ωₙ n : Set (EuclideanSpace ℝ (Fin d))) := fun n ↦ by
      obtain ⟨hΩₙ_ne, hΩₙ_bdd, hΩₙ_conv⟩ :=
        (isAdmissibleConvex_iff _).1 (hΩₙ_mem n).isAdmissibleConvex
      obtain ⟨_, hΩₙ_vol, _⟩ := (isInApproxEllipsoidClass_iff ε (Ωₙ n)).1 (hΩₙ_mem n)
      have hvol_inr := Convex.volume_real_le_inradius_mul_diam_rpow (Ωₙ n).isOpen
        hΩₙ_bdd hΩₙ_conv hΩₙ_ne
      rw [hΩₙ_vol, ← omega_def] at hvol_inr
      have h1 : 1 ≤ Convex.inradius (Ωₙ n : Set (EuclideanSpace ℝ (Fin d))) * (d : ℝ) *
          Metric.diam (Ωₙ n : Set (EuclideanSpace ℝ (Fin d))) ^ (d - 1) :=
        (le_mul_iff_one_le_right (omega_pos d)).1 (by linarith)
      have h2 : 1 ≤ Convex.inradius (Ωₙ n : Set (EuclideanSpace ℝ (Fin d))) *
          ((d : ℝ) * M ^ (d - 1)) := by
        have hpow := pow_le_pow_left₀ Metric.diam_nonneg (hΩ_diam n) (d - 1)
        calc 1 ≤ Convex.inradius (Ωₙ n : Set (EuclideanSpace ℝ (Fin d))) * (d : ℝ) *
              Metric.diam (Ωₙ n : Set (EuclideanSpace ℝ (Fin d))) ^ (d - 1) := h1
          _ ≤ Convex.inradius (Ωₙ n : Set (EuclideanSpace ℝ (Fin d))) * (d : ℝ) * M ^ (d - 1) :=
              mul_le_mul_of_nonneg_left hpow (mul_nonneg
                (Convex.inradius_nonneg (Ωₙ n : Set (EuclideanSpace ℝ (Fin d)))) hd_pos.le)
          _ = Convex.inradius (Ωₙ n : Set (EuclideanSpace ℝ (Fin d))) *
              ((d : ℝ) * M ^ (d - 1)) := by ring
      exact (inv_le_iff_one_le_mul₀ (mul_pos hd_pos (pow_pos hM_pos _))).2 h2
    obtain ⟨xseq, ψ, Ω, E_lim, hψ, hΩ_adm, hElim_ell, hΩ_sub_Elim, hvol_Elim, hΩ_ball, htend_Ω⟩ :=
      exists_blaschke_ellipsoid_limit (fun n ↦ (hΩₙ_mem n).isAdmissibleConvex) hEₙ_ell hΩE
        hr₀_pos hΩ_inr hΩ_diam hδ₀_pos hEinr hEdiam hEvol
    obtain ⟨hΩ_ne, hΩ_bdd, hΩ_conv⟩ := (isAdmissibleConvex_iff Ω).1 hΩ_adm
    let Ω' : ℕ → Opens (EuclideanSpace ℝ (Fin d)) := fun k ↦
      TorsionalRigidity.mapOpens (AffineIsometryEquiv.vaddConst ℝ (-xseq (ψ k))) (Ωₙ (ψ k))
    have hΩ'_adm : ∀ k, IsAdmissibleConvex (Ω' k) := fun k ↦ by
      obtain ⟨hk_ne, hk_bdd, hk_conv⟩ :=
        (isAdmissibleConvex_iff _).1 (hΩₙ_mem (ψ k)).isAdmissibleConvex
      exact (isAdmissibleConvex_iff _).2
        ⟨TorsionalRigidity.nonempty_mapOpens _ hk_ne,
         TorsionalRigidity.isBounded_mapOpens _ hk_bdd,
         TorsionalRigidity.convex_mapOpens _ hk_conv⟩
    have hcl_ball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r₀ / 2) ⊆
        closure (Ω : Set (EuclideanSpace ℝ (Fin d))) := hΩ_ball.trans subset_closure
    have hcont := tendsto_functionals_of_tendsto_hausdorffDist_convex
      hΩ_bdd.isCompact_closure hΩ_conv.closure (half_pos hr₀_pos) hcl_ball hΩ'_adm htend_Ω
    have hΩ_eq : Ω =
        ⟨interior (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))), isOpen_interior⟩ := by
      ext y
      simp only [Convex.interior_closure_eq_of_isOpen_convex Ω.isOpen hΩ_conv]
      rfl
    rcases hcont with ⟨_, _, hvol_t, hT_t, hcap_t, _, _, _, _⟩
    have hvol_Ω : volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) = omega d := by
      have hvol_const : (fun k ↦ volume.real (Ω' k : Set (EuclideanSpace ℝ (Fin d)))) =
          fun _ ↦ omega d := by
        ext k; rw [TorsionalRigidity.volume_real_mapOpens]
        exact ((isInApproxEllipsoidClass_iff ε (Ωₙ (ψ k))).1 (hΩₙ_mem (ψ k))).2.1
      rw [← hΩ_eq] at hvol_t
      rw [hvol_const] at hvol_t
      exact tendsto_nhds_unique hvol_t tendsto_const_nhds
    have hΩ_mem : IsInApproxEllipsoidClass ε Ω :=
      (isInApproxEllipsoidClass_iff ε Ω).2
        ⟨hΩ_conv, hvol_Ω, E_lim, hElim_ell, hvol_Elim, hΩ_sub_Elim⟩
    have hG_tend : Tendsto (fun k ↦ G (Ω' k)) atTop (𝓝 (G Ω)) := by
      rw [← hΩ_eq] at hT_t hvol_t
      have hcap3 := hcap_t (by omega)
      rw [← hΩ_eq] at hcap3
      simp_rw [G_def]
      refine (hT_t.mul hcap3).div (hvol_t.pow 2) ?_
      rw [hvol_Ω]; exact (sq_pos_of_pos (omega_pos d)).ne'
    have hG_const : (fun k ↦ G (Ω' k)) = fun k ↦ u (ψ k + N) := by
      ext k; rw [G_mapOpens, hΩₙ_eq (ψ k)]
    have hG_tend' : Tendsto (fun k ↦ u (ψ k + N)) atTop (𝓝 (G Ω)) := by rwa [← hG_const]
    have hu_sub : Tendsto (fun k ↦ u (ψ k + N)) atTop (𝓝 (g_eps (d := d) ε)) :=
      hu_tend.comp (Filter.tendsto_atTop.2 fun m ↦
        (Filter.tendsto_atTop.1 hψ.tendsto_atTop m).mono fun k hk ↦
          Nat.le_trans hk (Nat.le_add_right _ _))
    have hG_eq : G Ω = g_eps (d := d) ε := tendsto_nhds_unique hG_tend' hu_sub
    have hG_gt_Ω : G B₁ < G Ω := hG_eq ▸ hg_lt
    obtain ⟨-, -, -, h_dr⟩ := high_dim_approx_ellipsoid_aspect_bound hd hε0 hε1 hΩ_adm hvol_Ω
      hElim_ell hΩ_sub_Elim hvol_Elim hG_gt_Ω
    refine ⟨Ω, hΩ_mem, hG_eq, fun Ω₀ hΩ₀ ↦ ?_, h_dr⟩
    rw [hG_eq, g_eps_def]; exact le_csSup hS_bdd ⟨Ω₀, hΩ₀, rfl⟩

/-- **Monotonicity of `ε ↦ g_eps (d := d) ε` (`main.tex:531`)**. -/
theorem g_eps_mono {d : ℕ} (hd : 3 ≤ d) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) :
    g_eps (d := d) ε₁ ≤ g_eps (d := d) ε₂ := by
  have : NeZero d := ⟨by omega⟩
  rw [g_eps_def, g_eps_def]
  have hS₁ : {x : ℝ | ∃ Ω : Opens (EuclideanSpace ℝ (Fin d)),
      IsInApproxEllipsoidClass ε₁ Ω ∧ G Ω = x}.Nonempty :=
    ⟨G (TauCeti.PDE.ballOpen (d := d) 0 1), TauCeti.PDE.ballOpen (d := d) 0 1,
      ballOpen_one_mem_approxEllipsoidClass hε₁, rfl⟩
  have hS₂_bdd : BddAbove {x : ℝ | ∃ Ω : Opens (EuclideanSpace ℝ (Fin d)),
      IsInApproxEllipsoidClass ε₂ Ω ∧ G Ω = x} :=
    ⟨(d : ℝ) ^ (2 * d) * G (TauCeti.PDE.ballOpen (d := d) 0 1), fun _ ⟨Ω, hΩ, heq⟩ ↦
      heq ▸ the2_ii_convex_le hd hΩ.isAdmissibleConvex⟩
  refine csSup_le_csSup hS₂_bdd hS₁ ?_
  rintro x ⟨Ω, hΩ, rfl⟩
  obtain ⟨hconv, hvol, E, hE, hEvol, hΩE⟩ := (isInApproxEllipsoidClass_iff ε₁ Ω).1 hΩ
  refine ⟨Ω, (isInApproxEllipsoidClass_iff ε₂ Ω).2 ⟨hconv, hvol, E, hE, hEvol.trans ?_, hΩE⟩, rfl⟩
  exact mul_le_mul_of_nonneg_left (by linarith) (omega_pos d).le

/-- **Fixed-measure scaling corollary (`main.tex:533`)**: replacing `ω_d` by any `v > 0` in the
definition of `𝔈_d(ε)` preserves the existence of a maximizer `Ω^{ε, v}` of `G` with volume `v`
and the same aspect-ratio bound `(e45)`. -/
theorem the3_fixed_measure {d : ℕ} (hd : 4 ≤ d) {ε v : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < (((d : ℝ) - 1) * ((d : ℝ) - 2) / ((d : ℝ) * ((d : ℝ) - 3))) ^
      ((1 : ℝ) / 2) - 1)
    (hv : 0 < v) :
    ∃ Ωv : Opens (EuclideanSpace ℝ (Fin d)),
      Convex ℝ (Ωv : Set (EuclideanSpace ℝ (Fin d))) ∧
      volume.real (Ωv : Set (EuclideanSpace ℝ (Fin d))) = v ∧
      (∃ E : Opens (EuclideanSpace ℝ (Fin d)), IsOpenEllipsoid E ∧
        volume.real (E : Set (EuclideanSpace ℝ (Fin d))) ≤ v * (1 + ε) ∧ Ωv ≤ E) ∧
      (∀ Ω : Opens (EuclideanSpace ℝ (Fin d)),
        Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))) →
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) = v →
        (∃ E : Opens (EuclideanSpace ℝ (Fin d)), IsOpenEllipsoid E ∧
          volume.real (E : Set (EuclideanSpace ℝ (Fin d))) ≤ v * (1 + ε) ∧ Ω ≤ E) →
        G Ω ≤ G Ωv) ∧
      Metric.diam (Ωv : Set (EuclideanSpace ℝ (Fin d))) /
        Convex.inradius (Ωv : Set (EuclideanSpace ℝ (Fin d))) ≤
          (2 : ℝ) ^ d * (((d : ℝ) * ((d : ℝ) - 1) ^ d * ((d : ℝ) - 2) / ((d : ℝ) - 3)) ^
            ((1 : ℝ) / 2)) *
            (1 - ((d : ℝ) * ((d : ℝ) - 3) / (((d : ℝ) - 1) * ((d : ℝ) - 2))) *
              (1 + ε) ^ 2) ^ (1 - (d : ℝ)) := by
  have : NeZero d := ⟨by omega⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  obtain ⟨Ωε, hΩε_mem, -, hΩε_max, hΩε_dr⟩ := the3 hd hε0 hε1
  obtain ⟨hΩε_conv, hΩε_vol, Eε, hEε_ell, hEε_vol, hΩε_E⟩ :=
    (isInApproxEllipsoidClass_iff ε Ωε).1 hΩε_mem
  obtain ⟨-, hΩε_bdd, -⟩ := (isAdmissibleConvex_iff Ωε).1 hΩε_mem.isAdmissibleConvex
  let t : ℝ := (v / omega d) ^ ((1 : ℝ) / d)
  have ht : 0 < t := Real.rpow_pos_of_pos (div_pos hv (omega_pos d)) _
  have ht_pow : t ^ d = v / omega d := by
    rw [← Real.rpow_natCast t d]
    dsimp only [t]
    rw [← Real.rpow_mul (div_pos hv (omega_pos d)).le,
      one_div_mul_cancel hd_pos.ne', Real.rpow_one]
  let Ωv := scaleOpens t Ωε
  have hΩv_conv : Convex ℝ (Ωv : Set (EuclideanSpace ℝ (Fin d))) :=
    convex_scaleOpens ht hΩε_conv
  have hΩv_vol : volume.real (Ωv : Set (EuclideanSpace ℝ (Fin d))) = v := by
    rw [volume_real_scaleOpens ht, hΩε_vol, ht_pow]
    field_simp [(omega_pos d).ne']
  have hEv_ell : IsOpenEllipsoid (scaleOpens t Eε) := by
    rcases (isOpenEllipsoid_iff Eε).1 hEε_ell with ⟨g, a, ha, rfl⟩
    let g_t : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d) :=
      g.linearIsometryEquiv.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ (t • g 0))
    refine (isOpenEllipsoid_iff _).2 ⟨g_t, t • a, fun i ↦ mul_pos ht (ha i), ?_⟩
    ext y
    simp only [SetLike.mem_coe, mem_scaleOpens, TorsionalRigidity.mem_mapOpens,
      TorsionalRigidity.mem_openEllipsoidOpen]
    have hg_apply : ∀ z : EuclideanSpace ℝ (Fin d),
        g z = g.linearIsometryEquiv z +ᵥ g 0 := fun z ↦ by
      simpa only [vadd_eq_add, add_zero] using g.map_vadd 0 z
    have hgt_symm : ∀ z : EuclideanSpace ℝ (Fin d),
        g_t.symm z = g.linearIsometryEquiv.symm (z - t • g 0) := fun z ↦ rfl
    have hsymm_eq : g.symm (t⁻¹ • y) = t⁻¹ • g_t.symm y := by
      have hsymm_g : ∀ w, g.symm w = g.linearIsometryEquiv.symm (w - g 0) := fun w ↦ by
        apply g.injective; rw [g.apply_symm_apply, hg_apply]; simp
      rw [hsymm_g, hgt_symm, ← map_smul, smul_sub, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    rw [hsymm_eq]
    refine iff_of_eq (congrArg (· < 1) (Finset.sum_congr rfl fun i _ ↦ ?_))
    simp only [PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]
    congr 1; field_simp [ht.ne']
  have hEv_vol : volume.real (scaleOpens t Eε : Set (EuclideanSpace ℝ (Fin d))) ≤ v * (1 + ε) := by
    rw [volume_real_scaleOpens ht, ht_pow]
    calc (v / omega d) * volume.real (Eε : Set (EuclideanSpace ℝ (Fin d)))
        ≤ (v / omega d) * (omega d * (1 + ε)) :=
          mul_le_mul_of_nonneg_left hEε_vol (div_nonneg hv.le (omega_pos d).le)
      _ = v * (1 + ε) := by field_simp [(omega_pos d).ne']
  have hΩv_E : Ωv ≤ scaleOpens t Eε := fun x hx ↦
    mem_scaleOpens.2 (hΩε_E (mem_scaleOpens.1 hx))
  refine ⟨Ωv, hΩv_conv, hΩv_vol, ⟨scaleOpens t Eε, hEv_ell, hEv_vol, hΩv_E⟩, ?_, ?_⟩
  · intro Ω hconv hvol ⟨E, hE, hEvol, hΩE⟩
    let Ω_scaled := scaleOpens t⁻¹ Ω
    let E_scaled := scaleOpens t⁻¹ E
    have hE_scaled : IsOpenEllipsoid E_scaled := by
      rcases (isOpenEllipsoid_iff E).1 hE with ⟨g, a, ha, rfl⟩
      let g_inv : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d) :=
        g.linearIsometryEquiv.toAffineIsometryEquiv.trans
          (AffineIsometryEquiv.vaddConst ℝ (t⁻¹ • g 0))
      refine (isOpenEllipsoid_iff _).2 ⟨g_inv, t⁻¹ • a, fun i ↦ mul_pos (inv_pos.2 ht) (ha i), ?_⟩
      ext y
      simp only [E_scaled, SetLike.mem_coe, mem_scaleOpens, TorsionalRigidity.mem_mapOpens,
        TorsionalRigidity.mem_openEllipsoidOpen, inv_inv]
      have hg_apply : ∀ z : EuclideanSpace ℝ (Fin d),
          g z = g.linearIsometryEquiv z +ᵥ g 0 := fun z ↦ by
        simpa only [vadd_eq_add, add_zero] using g.map_vadd 0 z
      have hsymm_eq : g.symm (t • y) = t • g_inv.symm y := by
        have hsymm_g : ∀ w, g.symm w = g.linearIsometryEquiv.symm (w - g 0) := fun w ↦ by
          apply g.injective; rw [g.apply_symm_apply, hg_apply]; simp
        have hgi : g_inv.symm y = g.linearIsometryEquiv.symm (y - t⁻¹ • g 0) := rfl
        rw [hsymm_g, hgi, ← map_smul, smul_sub, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
      rw [hsymm_eq]
      refine iff_of_eq (congrArg (· < 1) (Finset.sum_congr rfl fun i _ ↦ ?_))
      simp only [PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]
      congr 1; field_simp [ht.ne']
    have hΩ_mem : IsInApproxEllipsoidClass ε Ω_scaled := by
      refine (isInApproxEllipsoidClass_iff ε Ω_scaled).2 ⟨convex_scaleOpens (inv_pos.2 ht) hconv,
        ?_, E_scaled, hE_scaled, ?_, fun x hx ↦ mem_scaleOpens.2 (hΩE (mem_scaleOpens.1 hx))⟩
      · rw [volume_real_scaleOpens (inv_pos.2 ht), hvol, inv_pow, ht_pow]
        field_simp [hv.ne', (omega_pos d).ne']
      · rw [volume_real_scaleOpens (inv_pos.2 ht), inv_pow, ht_pow]
        calc (v / omega d)⁻¹ * volume.real (E : Set (EuclideanSpace ℝ (Fin d)))
            ≤ (v / omega d)⁻¹ * (v * (1 + ε)) :=
              mul_le_mul_of_nonneg_left hEvol (inv_nonneg.2 (div_nonneg hv.le (omega_pos d).le))
          _ = omega d * (1 + ε) := by field_simp [hv.ne', (omega_pos d).ne']
    have hE_bdd : Bornology.IsBounded (E : Set (EuclideanSpace ℝ (Fin d))) :=
      ((isAdmissibleConvex_iff E).1 hE.isAdmissibleConvex).2.1
    have hG_sc1 : G Ω_scaled = G Ω := G_scaleOpens (by omega) (inv_pos.2 ht) (hE_bdd.subset hΩE)
    have hG_sc2 : G Ωv = G Ωε := G_scaleOpens (by omega) ht hΩε_bdd
    rw [← hG_sc1, hG_sc2]
    exact hΩε_max Ω_scaled hΩ_mem
  · rw [diam_scaleOpens ht Ωε, coe_scaleOpens ht, Set.image_smul, Convex.inradius_smul ht,
      mul_div_mul_left _ _ ht.ne']
    exact hΩε_dr

end

end

end Papers.arxiv_2109_04915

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

import Mathlib.Topology.Order.IsLUB

/-!
# Section 3: Logarithmic Capacity and Planar Variational Problems (`arXiv:2109.04915v2`)

Formalizes Theorem 4 (`the4`, `(e65)`--`(e68)`) and Theorem 5 (`the5`, `(e69)`--`(e78)`) of
van den Berg and Malchiodi (2022) for the planar functional `H` involving logarithmic capacity.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ENNReal Pointwise Topology

namespace Papers.arxiv_2109_04915

public section

noncomputable section

/-! ### 1. Explicit Evaluation and Ellipsoid/Convex Bounds: Theorem 4 -/

/-- **Explicit formula `(e67)` for `H` on a planar ellipse**:
`H(E(b₁, b₂)) = (b₁ + b₂) / (4π √(b₁² + b₂²))`. -/
theorem H_openEllipsoid_finTwo {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    H (TorsionalRigidity.openEllipsoidOpen ![b₁, b₂]) =
      (b₁ + b₂) / (4 * Real.pi * Real.sqrt (b₁ ^ 2 + b₂ ^ 2)) := by
  let a : Fin 2 → ℝ := ![b₁, b₂]
  have ha : ∀ i, 0 < a i := fun i ↦ by fin_cases i <;> assumption
  have hT : T_paper (TorsionalRigidity.openEllipsoidOpen a) =
      (Real.pi / 4) * (b₁ ^ 3 * b₂ ^ 3) / (b₁ ^ 2 + b₂ ^ 2) := by
    rw [T_paper_openEllipsoidOpen ha, omega_two, Fin.prod_univ_two, Fin.sum_univ_two]
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
    have hinv : (b₁⁻¹ ^ 2 + b₂⁻¹ ^ 2)⁻¹ = (b₁ ^ 2 * b₂ ^ 2) / (b₁ ^ 2 + b₂ ^ 2) := by
      field_simp [hb₁.ne', hb₂.ne']; ring
    rw [hinv]; field_simp [hb₁.ne', hb₂.ne']; ring
  have hcap : logCap (closure (TorsionalRigidity.openEllipsoidOpen a :
      Set (EuclideanSpace ℝ (Fin 2)))) = (b₁ + b₂) / 2 := by
    rw [TorsionalRigidity.coe_openEllipsoidOpen, logCap_closure]
    exact logCap_openEllipsoid_finTwo hb₁ hb₂
  have hvol : volume.real (TorsionalRigidity.openEllipsoidOpen a :
      Set (EuclideanSpace ℝ (Fin 2))) = Real.pi * (b₁ * b₂) := by
    rw [TorsionalRigidity.volume_real_openEllipsoidOpen ha, ← omega_def, omega_two,
      Fin.prod_univ_two]
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [H_def, hT, hcap, hvol]
  have hsqrtT :
      Real.sqrt ((Real.pi / 4) * (b₁ ^ 3 * b₂ ^ 3) / (b₁ ^ 2 + b₂ ^ 2)) =
        (Real.sqrt Real.pi / 2) * ((b₁ * b₂) * Real.sqrt (b₁ * b₂)) /
          Real.sqrt (b₁ ^ 2 + b₂ ^ 2) := by
    have h3 : (b₁ ^ 3 * b₂ ^ 3) = (b₁ * b₂) ^ 2 * (b₁ * b₂) := by ring
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), h3,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_div Real.pi_pos.le,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hvol_pow :
      (Real.pi * (b₁ * b₂)) ^ ((3 : ℝ) / 2) =
        (Real.pi * Real.sqrt Real.pi) * ((b₁ * b₂) * Real.sqrt (b₁ * b₂)) := by
    rw [Real.mul_rpow Real.pi_pos.le (by positivity),
      show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos,
      Real.rpow_add (mul_pos hb₁ hb₂), Real.rpow_one, Real.rpow_one, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow]
  rw [hsqrtT, hvol_pow]
  have hne1 : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.2 Real.pi_pos
  have hne2 : Real.sqrt (b₁ * b₂) ≠ 0 := Real.sqrt_ne_zero'.2 (mul_pos hb₁ hb₂)
  have hne3 : Real.sqrt (b₁ ^ 2 + b₂ ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 (by positivity)
  field_simp [Real.pi_ne_zero, hb₁.ne', hb₂.ne', hne1, hne2, hne3]; ring

/-- **Theorem 4(i), upper bound (`(e65)`)**: for any open ellipse `Ω ∈ 𝔈_2`, `H(Ω) ≤ H(B_1)`. -/
theorem the4_i_ellipsoid_le {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpenEllipsoid Ω) :
    H Ω ≤ H (TauCeti.PDE.ballOpen 0 1) := by
  rcases (isOpenEllipsoid_iff Ω).1 hΩ with ⟨g, a, ha, rfl⟩
  have ha0 : 0 < a 0 := ha 0
  have ha1 : 0 < a 1 := ha 1
  have hΩ_eq : H (TorsionalRigidity.mapOpens g (TorsionalRigidity.openEllipsoidOpen a)) =
      (a 0 + a 1) / (4 * Real.pi * Real.sqrt (a 0 ^ 2 + a 1 ^ 2)) := by
    rw [H_mapOpens g (TorsionalRigidity.isBounded_openEllipsoidOpen ha)]
    have ha_eq : TorsionalRigidity.openEllipsoidOpen a =
        TorsionalRigidity.openEllipsoidOpen ![a 0, a 1] := by
      ext x
      simp only [SetLike.mem_coe, TorsionalRigidity.mem_openEllipsoidOpen, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [ha_eq, H_openEllipsoid_finTwo ha0 ha1]
  rw [hΩ_eq, H_ballOpen 0 zero_lt_one]
  have hsq : (a 0 + a 1) ^ 2 ≤ 2 * (a 0 ^ 2 + a 1 ^ 2) := by
    have h : 0 ≤ (a 0 - a 1) ^ 2 := sq_nonneg _
    linarith
  have hsqrt : a 0 + a 1 ≤ Real.sqrt 2 * Real.sqrt (a 0 ^ 2 + a 1 ^ 2) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact (Real.sqrt_sq (by linarith)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have h2pow : (2 : ℝ) ^ (-(3 / 2 : ℝ)) * Real.pi⁻¹ =
      Real.sqrt 2 / (4 * Real.pi) := by
    have h32 : (2 : ℝ) ^ (-(3 / 2 : ℝ)) = Real.sqrt 2 / 4 := by
      rw [show -(3 / 2 : ℝ) = (1 / 2 : ℝ) - 2 by norm_num, Real.rpow_sub (by norm_num),
        ← Real.sqrt_eq_rpow, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
    rw [h32]; ring
  rw [h2pow]
  have hne : Real.sqrt (a 0 ^ 2 + a 1 ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.pi_pos]

/-- **Theorem 4(i), equality characterization (`(e65)`)**: for an open ellipse `Ω ∈ 𝔈_2`,
`H(Ω) = H(B_1)` if and only if `Ω` is a ball. -/
theorem the4_i_ellipsoid_eq_iff {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpenEllipsoid Ω) :
    H Ω = H (TauCeti.PDE.ballOpen 0 1) ↔ IsBall Ω := by
  constructor
  · intro heq
    rcases (isOpenEllipsoid_iff Ω).1 hΩ with ⟨g, a, ha, rfl⟩
    have ha0 : 0 < a 0 := ha 0
    have ha1 : 0 < a 1 := ha 1
    have ha_eq : TorsionalRigidity.openEllipsoidOpen a =
        TorsionalRigidity.openEllipsoidOpen ![a 0, a 1] := by
      ext x
      simp only [SetLike.mem_coe, TorsionalRigidity.mem_openEllipsoidOpen, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [H_mapOpens g (TorsionalRigidity.isBounded_openEllipsoidOpen ha), ha_eq,
      H_openEllipsoid_finTwo ha0 ha1, H_ballOpen 0 zero_lt_one] at heq
    have h2pow : (2 : ℝ) ^ (-(3 / 2 : ℝ)) * Real.pi⁻¹ = Real.sqrt 2 / (4 * Real.pi) := by
      rw [show -(3 / 2 : ℝ) = (1 / 2 : ℝ) - 2 by norm_num, Real.rpow_sub (by norm_num),
        ← Real.sqrt_eq_rpow, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]; ring
    rw [h2pow] at heq
    have hprod : a 0 + a 1 = Real.sqrt 2 * Real.sqrt (a 0 ^ 2 + a 1 ^ 2) := by
      have hne : Real.sqrt (a 0 ^ 2 + a 1 ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 (by positivity)
      rw [div_eq_div_iff (by positivity) (by positivity)] at heq
      have hcancel : (a 0 + a 1) * 4 * Real.pi =
          Real.sqrt 2 * Real.sqrt (a 0 ^ 2 + a 1 ^ 2) * 4 * Real.pi := by linarith
      nlinarith [Real.pi_pos]
    have hsq := congrArg (· ^ 2) hprod
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)] at hsq
    have hdiff : (a 0 - a 1) ^ 2 = 0 := by linarith
    have ha01 : a 0 = a 1 := sub_eq_zero.1 (sq_eq_zero_iff.1 hdiff)
    refine (isBall_iff _).2 ⟨g 0, a 0, ha0, ?_⟩
    ext y
    simp only [SetLike.mem_coe, TorsionalRigidity.mem_mapOpens,
      TorsionalRigidity.mem_openEllipsoidOpen, TauCeti.PDE.mem_ballOpen, Metric.mem_ball,
      dist_eq_norm, Fin.sum_univ_two]
    have hiso : ‖y - g 0‖ = ‖g.symm y‖ := by
      rw [← dist_eq_norm, ← (g.symm.isometry).dist_eq y (g 0), g.symm_apply_apply, dist_zero_right]
    rw [hiso, ← sq_lt_sq₀ (norm_nonneg _) ha0.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp_rw [Real.norm_eq_abs, sq_abs, ha01, div_pow, ← add_div, div_lt_one (sq_pos_of_pos ha1)]
  · intro hb; exact H_eq_of_isBall hb

/-- **Theorem 4(i), supremum form (`(e65)`)**: `sup_{Ω ∈ 𝔈_2} H(Ω) = H(B_1)`. -/
theorem the4_i_sSup_ellipsoids :
    sSup {x : ℝ | ∃ Ω : Opens (EuclideanSpace ℝ (Fin 2)), IsOpenEllipsoid Ω ∧ H Ω = x} =
      H (TauCeti.PDE.ballOpen 0 1) := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨H (TauCeti.PDE.ballOpen 0 1), TauCeti.PDE.ballOpen 0 1,
        ((isBall_iff _).2 ⟨0, 1, zero_lt_one, rfl⟩).isOpenEllipsoid, rfl⟩ ?_
    rintro _ ⟨Ω, hΩ, rfl⟩; exact the4_i_ellipsoid_le hΩ
  · refine le_csSup ?_ ⟨TauCeti.PDE.ballOpen 0 1,
        ((isBall_iff _).2 ⟨0, 1, zero_lt_one, rfl⟩).isOpenEllipsoid, rfl⟩
    exact ⟨H (TauCeti.PDE.ballOpen 0 1), fun _ ⟨_, hΩ, heq⟩ ↦ heq ▸ the4_i_ellipsoid_le hΩ⟩

/-- **Theorem 4(ii) (`(e65a)`)**: for every nonempty open bounded planar convex set `Ω`,
`H(Ω) ≤ 8 H(B_1)`. -/
theorem the4_ii_convex_le {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ : IsAdmissibleConvex Ω) :
    H Ω ≤ 8 * H (TauCeti.PDE.ballOpen 0 1) := by
  obtain ⟨hΩ_ne, hΩ_bdd, hΩ_conv⟩ := (isAdmissibleConvex_iff Ω).1 hΩ
  obtain ⟨g, a, ha, -, h_in, h_out⟩ :=
    Convex.exists_affineIsometryEquiv_john_ellipsoid Ω.isOpen hΩ_bdd hΩ_conv hΩ_ne
  let E₁ : Opens (EuclideanSpace ℝ (Fin 2)) :=
    TorsionalRigidity.mapOpens g (TorsionalRigidity.openEllipsoidOpen ((2 : ℝ)⁻¹ • a))
  let E₂ : Opens (EuclideanSpace ℝ (Fin 2)) :=
    TorsionalRigidity.mapOpens g (TorsionalRigidity.openEllipsoidOpen a)
  have hE₂_bdd : Bornology.IsBounded (E₂ : Set (EuclideanSpace ℝ (Fin 2))) :=
    TorsionalRigidity.isBounded_mapOpens g (TorsionalRigidity.isBounded_openEllipsoidOpen ha)
  have hsub₁ : E₁ ≤ Ω := fun x hx ↦ by
    rw [TorsionalRigidity.mem_mapOpens, TorsionalRigidity.mem_openEllipsoidOpen] at hx
    exact h_in ⟨g.symm x, by simpa [Convex.mem_openEllipsoid] using hx, g.apply_symm_apply x⟩
  have hsub₂ : Ω ≤ E₂ := fun x hx ↦ by
    rw [TorsionalRigidity.mem_mapOpens, TorsionalRigidity.mem_openEllipsoidOpen]
    obtain ⟨y, hy, hyx⟩ := h_out hx
    rw [Convex.mem_openEllipsoid] at hy
    simpa [← hyx] using hy
  have hT : T_paper Ω ≤ T_paper E₂ := T_paper_mono hsub₂ hE₂_bdd
  have hcap : logCap (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤
      logCap (closure (E₂ : Set (EuclideanSpace ℝ (Fin 2)))) :=
    logCap_mono (closure_mono hsub₂) hE₂_bdd.closure
  have hvol_E₁ : volume.real (E₁ : Set (EuclideanSpace ℝ (Fin 2))) =
      volume.real (E₂ : Set (EuclideanSpace ℝ (Fin 2))) / 4 := by
    have hsm : (2 : ℝ)⁻¹ • a = fun i ↦ (2 : ℝ)⁻¹ * a i := rfl
    rw [TorsionalRigidity.volume_real_mapOpens, TorsionalRigidity.volume_real_mapOpens, hsm,
      TorsionalRigidity.volume_real_openEllipsoidOpen (fun i ↦ mul_pos (by norm_num) (ha i)),
      TorsionalRigidity.volume_real_openEllipsoidOpen ha, Fin.prod_univ_two, Fin.prod_univ_two]
    ring
  have hvol_le : volume.real (E₂ : Set (EuclideanSpace ℝ (Fin 2))) / 4 ≤
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← hvol_E₁]; exact measureReal_mono hsub₁ hΩ_bdd.measure_lt_top.ne
  have hvol_E₂_pos : 0 < volume.real (E₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [TorsionalRigidity.volume_real_mapOpens,
      TorsionalRigidity.volume_real_openEllipsoidOpen ha, ← omega_def]
    exact mul_pos (Finset.prod_pos fun i _ ↦ ha i) (omega_pos 2)
  have hvol_rpow : volume.real (E₂ : Set (EuclideanSpace ℝ (Fin 2))) ^ ((3 : ℝ) / 2) / 8 ≤
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ ((3 : ℝ) / 2) := by
    have h1 := Real.rpow_le_rpow (by positivity) hvol_le (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 2)
    have h4 : (volume.real (E₂ : Set (EuclideanSpace ℝ (Fin 2))) / 4) ^ ((3 : ℝ) / 2) =
        volume.real (E₂ : Set (EuclideanSpace ℝ (Fin 2))) ^ ((3 : ℝ) / 2) / 8 := by
      rw [div_eq_mul_inv (volume.real _), Real.mul_rpow hvol_E₂_pos.le (by norm_num),
        show (4 : ℝ)⁻¹ = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num), show (-2 : ℝ) * ((3 : ℝ) / 2) = -3 by norm_num,
        Real.rpow_neg (by norm_num), show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num, ← div_eq_mul_inv]
    linarith
  have hH_le : H Ω ≤ 8 * H E₂ := by
    rw [H_def, H_def]
    have h1 : Real.sqrt (T_paper Ω) * logCap (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) /
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ ((3 : ℝ) / 2) ≤
        Real.sqrt (T_paper E₂) * logCap (closure (E₂ : Set (EuclideanSpace ℝ (Fin 2)))) /
          (volume.real (E₂ : Set (EuclideanSpace ℝ (Fin 2))) ^ ((3 : ℝ) / 2) / 8) :=
      div_le_div₀ (mul_nonneg (Real.sqrt_nonneg _) (logCap_nonneg _))
        (mul_le_mul (Real.sqrt_le_sqrt hT) hcap (logCap_nonneg _) (Real.sqrt_nonneg _))
        (div_pos (Real.rpow_pos_of_pos hvol_E₂_pos _) (by norm_num)) hvol_rpow
    have h2 : Real.sqrt (T_paper E₂) * logCap (closure (E₂ : Set (EuclideanSpace ℝ (Fin 2)))) /
          (volume.real (E₂ : Set (EuclideanSpace ℝ (Fin 2))) ^ ((3 : ℝ) / 2) / 8) =
        8 * (Real.sqrt (T_paper E₂) * logCap (closure (E₂ : Set (EuclideanSpace ℝ (Fin 2)))) /
          volume.real (E₂ : Set (EuclideanSpace ℝ (Fin 2))) ^ ((3 : ℝ) / 2)) := by ring
    linarith
  exact hH_le.trans (mul_le_mul_of_nonneg_left
    (the4_i_ellipsoid_le ((isOpenEllipsoid_iff _).2 ⟨g, a, ha, rfl⟩)) (by norm_num))

/-- **Theorem 4(ii), supremum form (`(e65a)`)**:
`sup {H(Ω) | Ω nonempty, open, bounded, convex} ≤ 8 H(B_1)`. -/
theorem the4_ii_sSup_le :
    sSup {x : ℝ | ∃ Ω : Opens (EuclideanSpace ℝ (Fin 2)), IsAdmissibleConvex Ω ∧ H Ω = x} ≤
      8 * H (TauCeti.PDE.ballOpen 0 1) := by
  refine csSup_le ⟨H (TauCeti.PDE.ballOpen 0 1), TauCeti.PDE.ballOpen 0 1,
      ((isBall_iff _).2 ⟨0, 1, zero_lt_one, rfl⟩).isAdmissibleConvex, rfl⟩ ?_
  rintro _ ⟨Ω, hΩ, rfl⟩; exact the4_ii_convex_le hΩ

/-- **Theorem 4(iii) (`(e66)`)**: if `0 < b₂ ≤ b₁`, then
`H(E(b₁, b₂)) ≤ 2^{-1/2} H(B_1) (1 + b₂ / b₁)`. -/
theorem the4_iii_ellipsoid_ratio {b₁ b₂ : ℝ} (hb₂ : 0 < b₂) (hb₁₂ : b₂ ≤ b₁) :
    H (TorsionalRigidity.openEllipsoidOpen ![b₁, b₂]) ≤
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) * H (TauCeti.PDE.ballOpen 0 1) * (1 + b₂ / b₁) := by
  have hb₁ : 0 < b₁ := lt_of_lt_of_le hb₂ hb₁₂
  rw [H_openEllipsoid_finTwo hb₁ hb₂, H_ballOpen 0 zero_lt_one]
  have hnum : (b₁ + b₂) / (4 * Real.pi * Real.sqrt (b₁ ^ 2 + b₂ ^ 2)) ≤
      (1 + b₂ / b₁) / (4 * Real.pi) := by
    have hsqrt_ge : b₁ ≤ Real.sqrt (b₁ ^ 2 + b₂ ^ 2) := by
      conv_lhs => rw [← Real.sqrt_sq hb₁.le]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg b₂])
    calc (b₁ + b₂) / (4 * Real.pi * Real.sqrt (b₁ ^ 2 + b₂ ^ 2))
        ≤ (b₁ + b₂) / (4 * Real.pi * b₁) := by
          refine div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hsqrt_ge (by positivity))
      _ = (1 + b₂ / b₁) / (4 * Real.pi) := by field_simp [hb₁.ne', Real.pi_ne_zero]
  have hrhs : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ (-(3 / 2 : ℝ)) * Real.pi⁻¹) *
      (1 + b₂ / b₁) = (1 + b₂ / b₁) / (4 * Real.pi) := by
    have hpow : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / 4 := by
      rw [← Real.rpow_add (by norm_num), show -(1 / 2 : ℝ) + -(3 / 2 : ℝ) = -2 by norm_num,
        Real.rpow_neg (by norm_num), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]; ring
    rw [← mul_assoc, hpow]; ring
  linarith

/-! ### 2. Existence and Aspect-Ratio Bound in `𝔈_2(ε)`: Theorem 5 -/

private lemma planar_approx_H_chain {ε : ℝ} (hε0 : 0 ≤ ε)
    {Ω E : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_vol : volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) = omega 2)
    (hE_bdd : Bornology.IsBounded (E : Set (EuclideanSpace ℝ (Fin 2))))
    (hE_pos : 0 < volume.real (E : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩE : Ω ≤ E)
    (hE_vol : volume.real (E : Set (EuclideanSpace ℝ (Fin 2))) ≤ omega 2 * (1 + ε)) :
    H Ω ≤ (1 + ε) ^ ((3 : ℝ) / 2) * H E := by
  have h1e_pos : 0 < 1 + ε := by linarith
  have hT := T_paper_mono hΩE hE_bdd
  have hcap := logCap_mono (closure_mono hΩE) hE_bdd.closure
  rw [H_def, H_def, hΩ_vol, omega_two]
  have hvolE_pow : volume.real (E : Set (EuclideanSpace ℝ (Fin 2))) ^ ((3 : ℝ) / 2) ≤
      (Real.pi * (1 + ε)) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow hE_pos.le (by rwa [omega_two] at hE_vol) (by norm_num)
  rw [Real.mul_rpow Real.pi_pos.le h1e_pos.le] at hvolE_pow
  calc Real.sqrt (T_paper Ω) *
        logCap (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) / Real.pi ^ ((3 : ℝ) / 2)
      ≤ Real.sqrt (T_paper E) *
          logCap (closure (E : Set (EuclideanSpace ℝ (Fin 2)))) / Real.pi ^ ((3 : ℝ) / 2) :=
        div_le_div_of_nonneg_right
          (mul_le_mul (Real.sqrt_le_sqrt hT) hcap (logCap_nonneg _) (Real.sqrt_nonneg _))
          (Real.rpow_nonneg Real.pi_pos.le _)
    _ = (1 + ε) ^ ((3 : ℝ) / 2) *
          (Real.sqrt (T_paper E) *
            logCap (closure (E : Set (EuclideanSpace ℝ (Fin 2)))) /
            (Real.pi ^ ((3 : ℝ) / 2) * (1 + ε) ^ ((3 : ℝ) / 2))) := by
        have hne : (1 + ε) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h1e_pos _).ne'
        field_simp [hne]
    _ ≤ (1 + ε) ^ ((3 : ℝ) / 2) *
          (Real.sqrt (T_paper E) *
            logCap (closure (E : Set (EuclideanSpace ℝ (Fin 2)))) /
            volume.real (E : Set (EuclideanSpace ℝ (Fin 2))) ^ ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) (logCap_nonneg _))
            (Real.rpow_pos_of_pos hE_pos _) hvolE_pow)
          (Real.rpow_nonneg h1e_pos.le _)

private lemma planar_approx_alg_ineq {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < (2 : ℝ) ^ ((1 : ℝ) / 3) - 1) :
    8 * ((1 + ε) / ((2 : ℝ) ^ ((1 : ℝ) / 2) * (1 + ε) ^ (-(3 / 2 : ℝ)) - 1)) ≤
      (2 : ℝ) ^ ((11 : ℝ) / 3) / ((2 : ℝ) ^ ((1 : ℝ) / 3) - 1 - ε) := by
  let x : ℝ := 1 + ε
  have hx0 : 0 < x := by linarith
  have hx1 : x < (2 : ℝ) ^ ((1 : ℝ) / 3) := by linarith
  have hx_32_lt : x ^ ((3 : ℝ) / 2) < (2 : ℝ) ^ ((1 : ℝ) / 2) := by
    have hpow := Real.rpow_lt_rpow hx0.le hx1 (by norm_num : (0 : ℝ) < 3 / 2)
    rwa [← Real.rpow_mul (by norm_num), show ((1 : ℝ) / 3) * (3 / 2) = 1 / 2 by norm_num] at hpow
  let t : ℝ := Real.sqrt (x / (2 : ℝ) ^ ((1 : ℝ) / 3))
  have ht0 : 0 < t := Real.sqrt_pos.2 (div_pos hx0 (Real.rpow_pos_of_pos (by norm_num) _))
  have ht1 : t < 1 := by
    rw [Real.sqrt_lt' (by positivity), one_pow, div_lt_one (Real.rpow_pos_of_pos (by norm_num) _)]
    exact hx1
  have ht_sq : t ^ 2 = x / (2 : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.sq_sqrt (div_pos hx0 (Real.rpow_pos_of_pos (by norm_num) _)).le
  have hx_eq : x = (2 : ℝ) ^ ((1 : ℝ) / 3) * t ^ 2 := by
    rw [ht_sq]; field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne']
  have hx_32 : x ^ ((3 : ℝ) / 2) = (2 : ℝ) ^ ((1 : ℝ) / 2) * t ^ 3 := by
    rw [hx_eq, Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (sq_nonneg t),
      ← Real.rpow_mul (by norm_num), show ((1 : ℝ) / 3) * (3 / 2) = 1 / 2 by norm_num,
      ← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le,
      show (↑(2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = (3 : ℝ) by norm_num,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hx_52 : x ^ ((5 : ℝ) / 2) = (2 : ℝ) ^ ((5 : ℝ) / 6) * t ^ 5 := by
    rw [hx_eq, Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (sq_nonneg t),
      ← Real.rpow_mul (by norm_num), show ((1 : ℝ) / 3) * (5 / 2) = 5 / 6 by norm_num,
      ← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le,
      show (↑(2 : ℕ) : ℝ) * ((5 : ℝ) / 2) = (5 : ℝ) by norm_num,
      show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h_lhs : 8 * (x / ((2 : ℝ) ^ ((1 : ℝ) / 2) * x ^ (-(3 / 2 : ℝ)) - 1)) =
      (8 * x ^ ((5 : ℝ) / 2)) / ((2 : ℝ) ^ ((1 : ℝ) / 2) - x ^ ((3 : ℝ) / 2)) := by
    have hneg : x ^ (-(3 / 2 : ℝ)) = (x ^ ((3 : ℝ) / 2))⁻¹ := Real.rpow_neg hx0.le _
    have hmul : x * x ^ ((3 : ℝ) / 2) = x ^ ((5 : ℝ) / 2) := by
      conv_lhs => lhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx0]; congr 1; norm_num
    rw [hneg]
    have hne1 : x ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
    have hne2 : (2 : ℝ) ^ ((1 : ℝ) / 2) - x ^ ((3 : ℝ) / 2) ≠ 0 := by linarith
    calc 8 * (x / ((2 : ℝ) ^ ((1 : ℝ) / 2) * (x ^ ((3 : ℝ) / 2))⁻¹ - 1))
        = 8 * ((x * x ^ ((3 : ℝ) / 2)) / ((2 : ℝ) ^ ((1 : ℝ) / 2) - x ^ ((3 : ℝ) / 2))) := by
            congr 1; field_simp [hne1, hne2]
      _ = (8 * x ^ ((5 : ℝ) / 2)) / ((2 : ℝ) ^ ((1 : ℝ) / 2) - x ^ ((3 : ℝ) / 2)) := by
          rw [hmul]; ring
  rw [show (2 : ℝ) ^ ((1 : ℝ) / 3) - 1 - ε = (2 : ℝ) ^ ((1 : ℝ) / 3) - x by
    dsimp only [x]; ring]
  change 8 * (x / ((2 : ℝ) ^ ((1 : ℝ) / 2) * x ^ (-(3 / 2 : ℝ)) - 1)) ≤
    (2 : ℝ) ^ ((11 : ℝ) / 3) / ((2 : ℝ) ^ ((1 : ℝ) / 3) - x)
  rw [h_lhs, div_le_div_iff₀ (by linarith) (by linarith), hx_32, hx_52, hx_eq]
  have hpoly : t ^ 5 * (1 - t ^ 2) ≤ 1 - t ^ 3 := by
    have hfac : (1 - t ^ 3) - t ^ 5 * (1 - t ^ 2) =
        (1 - t) * (1 + t * (1 - t ^ 4) + t ^ 2 * (1 - t ^ 4)) := by ring
    have ht4 : t ^ 4 ≤ 1 := pow_le_one₀ ht0.le ht1.le
    have hnn : 0 ≤ (1 - t) * (1 + t * (1 - t ^ 4) + t ^ 2 * (1 - t ^ 4)) := by
      refine mul_nonneg (by linarith only [ht1]) ?_
      have h1 : 0 ≤ t * (1 - t ^ 4) := mul_nonneg ht0.le (by linarith only [ht4])
      have h2 : 0 ≤ t ^ 2 * (1 - t ^ 4) := mul_nonneg (sq_nonneg t) (by linarith only [ht4])
      linarith only [h1, h2]
    linarith only [hfac, hnn]
  have hpowL : 8 * (2 : ℝ) ^ ((5 : ℝ) / 6) * (2 : ℝ) ^ ((1 : ℝ) / 3) =
      (2 : ℝ) ^ ((25 : ℝ) / 6) := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, mul_assoc,
      ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1; norm_num
  have hpowR : (2 : ℝ) ^ ((11 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 2) =
      (2 : ℝ) ^ ((25 : ℝ) / 6) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; norm_num
  calc 8 * ((2 : ℝ) ^ ((5 : ℝ) / 6) * t ^ 5) * ((2 : ℝ) ^ ((1 : ℝ) / 3) -
          (2 : ℝ) ^ ((1 : ℝ) / 3) * t ^ 2)
      = (8 * (2 : ℝ) ^ ((5 : ℝ) / 6) * (2 : ℝ) ^ ((1 : ℝ) / 3)) * (t ^ 5 * (1 - t ^ 2)) := by
          ring
    _ = (2 : ℝ) ^ ((25 : ℝ) / 6) * (t ^ 5 * (1 - t ^ 2)) := by rw [hpowL]
    _ ≤ (2 : ℝ) ^ ((25 : ℝ) / 6) * (1 - t ^ 3) :=
          mul_le_mul_of_nonneg_left hpoly (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ ((11 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 2) * (1 - t ^ 3) := by rw [hpowR]
    _ = (2 : ℝ) ^ ((11 : ℝ) / 3) * ((2 : ℝ) ^ ((1 : ℝ) / 2) - (2 : ℝ) ^ ((1 : ℝ) / 2) * t ^ 3) :=
          by ring

private lemma planar_approx_ellipsoid_aspect_bound {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < (2 : ℝ) ^ ((1 : ℝ) / 3) - 1)
    {Ω E : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ_adm : IsAdmissibleConvex Ω)
    (hΩ_vol : volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) = omega 2)
    (hE_ell : IsOpenEllipsoid E) (hΩE : Ω ≤ E)
    (hE_vol : volume.real (E : Set (EuclideanSpace ℝ (Fin 2))) ≤ omega 2 * (1 + ε))
    (hH_gt : H (TauCeti.PDE.ballOpen 0 1) < H Ω) :
    ∃ (b₁ b₂ : ℝ),
      0 < b₂ ∧ b₂ ≤ b₁ ∧
      Metric.diam (E : Set (EuclideanSpace ℝ (Fin 2))) = 2 * b₁ ∧
      Convex.inradius (E : Set (EuclideanSpace ℝ (Fin 2))) = b₂ ∧
      b₁ ^ 2 < (1 + ε) / ((2 : ℝ) ^ ((1 : ℝ) / 2) * (1 + ε) ^ (-(3 / 2 : ℝ)) - 1) ∧
      (1 + ε) / ((2 : ℝ) ^ ((1 : ℝ) / 2) * (1 + ε) ^ (-(3 / 2 : ℝ)) - 1) > 0 ∧
      b₁⁻¹ ≤ b₂ ∧
      Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin 2))) /
        Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≤
          (2 : ℝ) ^ ((11 : ℝ) / 3) / ((2 : ℝ) ^ ((1 : ℝ) / 3) - 1 - ε) := by
  obtain ⟨hΩ_ne, hΩ_bdd, hΩ_conv⟩ := (isAdmissibleConvex_iff Ω).1 hΩ_adm
  rcases (isOpenEllipsoid_iff E).1 hE_ell with ⟨g, a, ha, rfl⟩
  let b₁ : ℝ := max (a 0) (a 1)
  let b₂ : ℝ := min (a 0) (a 1)
  have hb₂ : 0 < b₂ := lt_min (ha 0) (ha 1)
  have hb₁₂ : b₂ ≤ b₁ := min_le_max
  have hb₁ : 0 < b₁ := lt_of_lt_of_le hb₂ hb₁₂
  have hprod : b₁ * b₂ = a 0 * a 1 := max_mul_min (a 0) (a 1)
  have hsum2 : b₁ ^ 2 + b₂ ^ 2 = a 0 ^ 2 + a 1 ^ 2 := by
    rcases le_total (a 0) (a 1) with h01 | h10
    · simp [b₁, b₂, max_eq_right h01, min_eq_left h01, add_comm]
    · simp [b₁, b₂, max_eq_left h10, min_eq_right h10]
  have hsum1 : b₁ + b₂ = a 0 + a 1 := by
    rcases le_total (a 0) (a 1) with h01 | h10
    · simp [b₁, b₂, max_eq_right h01, min_eq_left h01, add_comm]
    · simp [b₁, b₂, max_eq_left h10, min_eq_right h10]
  have hHE_eq : H (TorsionalRigidity.mapOpens g (TorsionalRigidity.openEllipsoidOpen a)) =
      H (TorsionalRigidity.openEllipsoidOpen ![b₁, b₂]) := by
    rw [H_mapOpens g (TorsionalRigidity.isBounded_openEllipsoidOpen ha)]
    have ha_eq : TorsionalRigidity.openEllipsoidOpen a =
        TorsionalRigidity.openEllipsoidOpen ![a 0, a 1] := by
      ext x
      simp only [SetLike.mem_coe, TorsionalRigidity.mem_openEllipsoidOpen, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [ha_eq, H_openEllipsoid_finTwo (ha 0) (ha 1), H_openEllipsoid_finTwo hb₁ hb₂, hsum1, hsum2]
  have hE_bdd : Bornology.IsBounded
      (TorsionalRigidity.mapOpens g (TorsionalRigidity.openEllipsoidOpen a) :
        Set (EuclideanSpace ℝ (Fin 2))) :=
    TorsionalRigidity.isBounded_mapOpens g (TorsionalRigidity.isBounded_openEllipsoidOpen ha)
  have hvol_E_eq : volume.real
      (TorsionalRigidity.mapOpens g (TorsionalRigidity.openEllipsoidOpen a) :
        Set (EuclideanSpace ℝ (Fin 2))) =
      Real.pi * (b₁ * b₂) := by
    rw [TorsionalRigidity.volume_real_mapOpens,
      TorsionalRigidity.volume_real_openEllipsoidOpen ha, ← omega_def, omega_two,
      Fin.prod_univ_two, ← hprod]; ring
  have h1e_pos : 0 < 1 + ε := by linarith only [hε0]
  have hb₁b₂_le : b₁ * b₂ ≤ 1 + ε := by
    rw [hvol_E_eq, omega_two] at hE_vol
    nlinarith only [hE_vol, Real.pi_pos]
  have hb₁b₂_ge : 1 ≤ b₁ * b₂ := by
    have hvol_mono : volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≤
        volume.real (TorsionalRigidity.mapOpens g (TorsionalRigidity.openEllipsoidOpen a) :
          Set (EuclideanSpace ℝ (Fin 2))) :=
      measureReal_mono hΩE hE_bdd.measure_lt_top.ne
    rw [hΩ_vol, omega_two, hvol_E_eq] at hvol_mono
    nlinarith only [hvol_mono, Real.pi_pos]
  have hE_pos : 0 < volume.real
      (TorsionalRigidity.mapOpens g (TorsionalRigidity.openEllipsoidOpen a) :
        Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hvol_E_eq]; exact mul_pos Real.pi_pos (mul_pos hb₁ hb₂)
  have hH_chain : H Ω ≤ (1 + ε) ^ ((3 : ℝ) / 2) *
      H (TorsionalRigidity.mapOpens g (TorsionalRigidity.openEllipsoidOpen a)) :=
    planar_approx_H_chain hε0 hΩ_vol hE_bdd hE_pos hΩE hE_vol
  have hH_B1_pos : 0 < H (TauCeti.PDE.ballOpen 0 1) := by
    rw [H_ballOpen 0 zero_lt_one]; positivity
  have h_one_lt : 1 < (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 + b₂ / b₁) * (1 + ε) ^ ((3 : ℝ) / 2) := by
    have h4 := the4_iii_ellipsoid_ratio hb₂ hb₁₂
    rw [← hHE_eq] at h4
    have hlt : H (TauCeti.PDE.ballOpen 0 1) <
        ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 + b₂ / b₁) * (1 + ε) ^ ((3 : ℝ) / 2)) *
          H (TauCeti.PDE.ballOpen 0 1) := by
      have hmul : (1 + ε) ^ ((3 : ℝ) / 2) *
          H (TorsionalRigidity.mapOpens g (TorsionalRigidity.openEllipsoidOpen a)) ≤
          ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 + b₂ / b₁) * (1 + ε) ^ ((3 : ℝ) / 2)) *
            H (TauCeti.PDE.ballOpen 0 1) := by
        have h' := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg h1e_pos.le ((3 : ℝ) / 2))
        linarith only [h']
      exact lt_of_lt_of_le (hH_gt.trans_le hH_chain) hmul
    exact (lt_mul_iff_one_lt_left hH_B1_pos).1 hlt
  have h1e_213 : 1 + ε < (2 : ℝ) ^ ((1 : ℝ) / 3) := by linarith only [hε1]
  have h1e_32 : (1 + ε) ^ ((3 : ℝ) / 2) < (2 : ℝ) ^ ((1 : ℝ) / 2) := by
    have hpow := Real.rpow_lt_rpow h1e_pos.le h1e_213 (by norm_num : (0 : ℝ) < 3 / 2)
    rwa [← Real.rpow_mul (by norm_num), show ((1 : ℝ) / 3) * (3 / 2) = 1 / 2 by norm_num] at hpow
  have hdenom_pos : 0 < (2 : ℝ) ^ ((1 : ℝ) / 2) * (1 + ε) ^ (-(3 / 2 : ℝ)) - 1 := by
    have hneg : (1 + ε) ^ (-(3 / 2 : ℝ)) = ((1 + ε) ^ ((3 : ℝ) / 2))⁻¹ :=
      Real.rpow_neg h1e_pos.le _
    rw [hneg, sub_pos, lt_mul_inv_iff₀ (Real.rpow_pos_of_pos h1e_pos _), one_mul]
    exact h1e_32
  have hratio_lb : (2 : ℝ) ^ ((1 : ℝ) / 2) * (1 + ε) ^ (-(3 / 2 : ℝ)) - 1 < b₂ / b₁ := by
    have h2inv : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = ((2 : ℝ) ^ ((1 : ℝ) / 2))⁻¹ :=
      Real.rpow_neg (by norm_num) _
    have he_inv : (1 + ε) ^ (-(3 / 2 : ℝ)) = ((1 + ε) ^ ((3 : ℝ) / 2))⁻¹ :=
      Real.rpow_neg h1e_pos.le _
    rw [h2inv] at h_one_lt
    have hm := mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left h_one_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2)
        ((1 : ℝ) / 2)))
      (Real.rpow_pos_of_pos h1e_pos (-(3 / 2 : ℝ)))
    have hc1 : (2 : ℝ) ^ ((1 : ℝ) / 2) * ((2 : ℝ) ^ ((1 : ℝ) / 2))⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hc2 : (1 + ε) ^ ((3 : ℝ) / 2) * (1 + ε) ^ (-(3 / 2 : ℝ)) = 1 := by
      rw [he_inv]; exact mul_inv_cancel₀ (Real.rpow_pos_of_pos h1e_pos _).ne'
    have hsimp : (2 : ℝ) ^ ((1 : ℝ) / 2) * (((2 : ℝ) ^ ((1 : ℝ) / 2))⁻¹ * (1 + b₂ / b₁) *
        (1 + ε) ^ ((3 : ℝ) / 2)) * (1 + ε) ^ (-(3 / 2 : ℝ)) = 1 + b₂ / b₁ := by
      calc (2 : ℝ) ^ ((1 : ℝ) / 2) * (((2 : ℝ) ^ ((1 : ℝ) / 2))⁻¹ * (1 + b₂ / b₁) *
              (1 + ε) ^ ((3 : ℝ) / 2)) * (1 + ε) ^ (-(3 / 2 : ℝ))
          = ((2 : ℝ) ^ ((1 : ℝ) / 2) * ((2 : ℝ) ^ ((1 : ℝ) / 2))⁻¹) * (1 + b₂ / b₁) *
              ((1 + ε) ^ ((3 : ℝ) / 2) * (1 + ε) ^ (-(3 / 2 : ℝ))) := by ring
        _ = 1 + b₂ / b₁ := by rw [hc1, hc2, one_mul, mul_one]
    rw [hsimp, mul_one] at hm
    linarith only [hm]
  have hb1_sq_lt : b₁ ^ 2 < (1 + ε) / ((2 : ℝ) ^ ((1 : ℝ) / 2) * (1 + ε) ^ (-(3 / 2 : ℝ)) - 1) := by
    have hdiv_lt : (b₁ * b₂) / (b₂ / b₁) <
        (1 + ε) / ((2 : ℝ) ^ ((1 : ℝ) / 2) * (1 + ε) ^ (-(3 / 2 : ℝ)) - 1) := by
      calc (b₁ * b₂) / (b₂ / b₁)
          ≤ (1 + ε) / (b₂ / b₁) := div_le_div_of_nonneg_right hb₁b₂_le (div_pos hb₂ hb₁).le
        _ < (1 + ε) / ((2 : ℝ) ^ ((1 : ℝ) / 2) * (1 + ε) ^ (-(3 / 2 : ℝ)) - 1) :=
            div_lt_div_of_pos_left h1e_pos hdenom_pos hratio_lb
    have hb1_eq : (b₁ * b₂) / (b₂ / b₁) = b₁ ^ 2 := by field_simp [hb₁.ne', hb₂.ne']
    rwa [hb1_eq] at hdiv_lt
  have hdiam_E : Metric.diam
      (TorsionalRigidity.mapOpens g (TorsionalRigidity.openEllipsoidOpen a) :
        Set (EuclideanSpace ℝ (Fin 2))) = 2 * b₁ := by
    rw [TorsionalRigidity.coe_mapOpens, g.isometry.diam_image,
      TorsionalRigidity.coe_openEllipsoidOpen, Convex.diam_openEllipsoid ha]
    congr 1
  have hinr_E : Convex.inradius
      (TorsionalRigidity.mapOpens g (TorsionalRigidity.openEllipsoidOpen a) :
        Set (EuclideanSpace ℝ (Fin 2))) = b₂ := by
    rw [TorsionalRigidity.coe_mapOpens, Convex.inradius_image_of_isometry g.isometry g.bijective,
      TorsionalRigidity.coe_openEllipsoidOpen, Convex.inradius_openEllipsoid ha]
    apply le_antisymm
    · exact le_min (Finset.inf'_le a (Finset.mem_univ 0)) (Finset.inf'_le a (Finset.mem_univ 1))
    · exact Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> simp [b₂]
  have hdiam_Ω : Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≤ 2 * b₁ :=
    (Metric.diam_mono hΩE hE_bdd).trans_eq hdiam_E
  have h_1_le : 1 ≤ 2 * Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin 2))) *
      Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hvol_inr := Convex.volume_real_le_inradius_mul_diam_rpow Ω.isOpen hΩ_bdd hΩ_conv hΩ_ne
    rw [hΩ_vol, ← omega_def, omega_two] at hvol_inr
    have hdiv : Real.pi ≤ Real.pi * (2 * Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin 2))) *
        Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at hvol_inr
      linarith only [hvol_inr]
    exact (le_mul_iff_one_le_right Real.pi_pos).1 hdiv
  have hr_pos : 0 < Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    Convex.inradius_pos_of_isOpen Ω.isOpen hΩ_ne hΩ_bdd
  have h_dr : Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin 2))) /
      Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≤ 8 * b₁ ^ 2 := by
    rw [div_le_iff₀ hr_pos]
    have h1 : Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≤
        2 * Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin 2))) *
          Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 := by
      nlinarith only [h_1_le, Metric.diam_nonneg (s := (Ω : Set (EuclideanSpace ℝ (Fin 2))))]
    have h2 : Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 ≤ (2 * b₁) ^ 2 :=
      pow_le_pow_left₀ Metric.diam_nonneg hdiam_Ω 2
    nlinarith only [h1, h2, hr_pos]
  exact ⟨b₁, b₂, hb₂, hb₁₂, hdiam_E, hinr_E, hb1_sq_lt, div_pos h1e_pos hdenom_pos,
    (inv_le_iff_one_le_mul₀' hb₁).2 hb₁b₂_ge,
    h_dr.trans ((mul_le_mul_of_nonneg_left hb1_sq_lt.le (by norm_num)).trans
      (planar_approx_alg_ineq hε0 hε1))⟩

/-- **Theorem 5 (`(e69)`--`(e71)`)**: if `0 ≤ ε < 2^{1/3} - 1`, then `𝔈_2(ε)` admits a
maximizer `Ωε` of `H` with `|Ωε| = ω_2 = π` and aspect ratio bound
`diam(Ωε) / r(Ωε) ≤ 2^{11/3} / (2^{1/3} - 1 - ε)`. -/
theorem the5 {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < (2 : ℝ) ^ ((1 : ℝ) / 3) - 1) :
    ∃ Ωε : Opens (EuclideanSpace ℝ (Fin 2)),
      IsInApproxEllipsoidClass ε Ωε ∧
      H Ωε = h_eps ε ∧
      (∀ Ω : Opens (EuclideanSpace ℝ (Fin 2)), IsInApproxEllipsoidClass ε Ω → H Ω ≤ H Ωε) ∧
      Metric.diam (Ωε : Set (EuclideanSpace ℝ (Fin 2))) /
        Convex.inradius (Ωε : Set (EuclideanSpace ℝ (Fin 2))) ≤
          (2 : ℝ) ^ ((11 : ℝ) / 3) / ((2 : ℝ) ^ ((1 : ℝ) / 3) - 1 - ε) := by
  let B₁ : Opens (EuclideanSpace ℝ (Fin 2)) := TauCeti.PDE.ballOpen 0 1
  have hB₁_mem : IsInApproxEllipsoidClass ε B₁ := ballOpen_one_mem_approxEllipsoidClass hε0
  let S : Set ℝ :=
    {x : ℝ | ∃ Ω : Opens (EuclideanSpace ℝ (Fin 2)), IsInApproxEllipsoidClass ε Ω ∧ H Ω = x}
  have hS_ne : S.Nonempty := ⟨H B₁, B₁, hB₁_mem, rfl⟩
  have hS_bdd : BddAbove S := ⟨8 * H B₁, fun _ ⟨Ω, hΩ, heq⟩ ↦
    heq ▸ the4_ii_convex_le hΩ.isAdmissibleConvex⟩
  have hh_ge : H B₁ ≤ h_eps ε := by rw [h_eps_def]; exact le_csSup hS_bdd ⟨B₁, hB₁_mem, rfl⟩
  have hdenom_pos : 0 < (2 : ℝ) ^ ((1 : ℝ) / 3) - 1 - ε := by linarith
  rcases eq_or_lt_of_le hh_ge with hh_eq | hh_lt
  · refine ⟨B₁, hB₁_mem, hh_eq, fun Ω hΩ ↦ ?_, ?_⟩
    · rw [hh_eq, h_eps_def]; exact le_csSup hS_bdd ⟨Ω, hΩ, rfl⟩
    · have hdiam : Metric.diam (B₁ : Set (EuclideanSpace ℝ (Fin 2))) ≤ 2 := by
        rw [TauCeti.PDE.coe_ballOpen]
        exact (Metric.diam_ball zero_le_one).trans_eq (by ring)
      have hinr : Convex.inradius (B₁ : Set (EuclideanSpace ℝ (Fin 2))) = 1 := by
        rw [← TorsionalRigidity.inradius_eq_convexInradius,
          TauCeti.PDE.inradius_ballOpen 0 zero_lt_one]
      have hratio_le : Metric.diam (B₁ : Set (EuclideanSpace ℝ (Fin 2))) /
          Convex.inradius (B₁ : Set (EuclideanSpace ℝ (Fin 2))) ≤ 2 := by
        rw [hinr, div_one]; exact hdiam
      have h_num : (2 : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 3) - 1 - ε) ≤ (2 : ℝ) ^ ((11 : ℝ) / 3) := by
        have hlt1 : (2 : ℝ) ^ ((1 : ℝ) / 3) - 1 - ε < (2 : ℝ) ^ ((1 : ℝ) / 3) := by linarith
        have h2p : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 : ℝ) / 3 ≤ 1)
        have h211 : (4 : ℝ) ≤ (2 : ℝ) ^ ((11 : ℝ) / 3) := by
          simpa only [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] using
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
              (by norm_num : (2 : ℝ) ≤ 11 / 3)
        linarith
      exact hratio_le.trans ((le_div_iff₀ hdenom_pos).2 h_num)
  · obtain ⟨u, -, hu_tend, hu_mem⟩ := exists_seq_tendsto_sSup hS_ne hS_bdd
    rw [← h_eps_def] at hu_tend
    have h_ev : ∃ N : ℕ, ∀ n ≥ N, H B₁ < u n := by
      have hnhd := Metric.tendsto_atTop.1 hu_tend ((h_eps ε - H B₁) / 2) (by linarith)
      obtain ⟨N, hN⟩ := hnhd
      refine ⟨N, fun n hn ↦ ?_⟩
      have h1 := hN n hn
      rw [Real.dist_eq, abs_lt] at h1
      linarith
    obtain ⟨N, hN⟩ := h_ev
    have hu_mem' : ∀ n, ∃ Ω : Opens (EuclideanSpace ℝ (Fin 2)),
        IsInApproxEllipsoidClass ε Ω ∧ H Ω = u (n + N) := fun n ↦ hu_mem (n + N)
    choose Ωₙ hΩₙ_mem hΩₙ_eq using hu_mem'
    have hΩₙ_gt : ∀ n, H B₁ < H (Ωₙ n) := fun n ↦ by
      rw [hΩₙ_eq n]; exact hN (n + N) (Nat.le_add_left N n)
    let UB_sq : ℝ := (1 + ε) / ((2 : ℝ) ^ ((1 : ℝ) / 2) * (1 + ε) ^ (-(3 / 2 : ℝ)) - 1)
    have h_ell_data : ∀ n, ∃ E : Opens (EuclideanSpace ℝ (Fin 2)),
        IsOpenEllipsoid E ∧ Ωₙ n ≤ E ∧
        volume.real (E : Set (EuclideanSpace ℝ (Fin 2))) ≤ omega 2 * (1 + ε) ∧
        Metric.diam (E : Set (EuclideanSpace ℝ (Fin 2))) ≤ 2 * Real.sqrt UB_sq ∧
        (Real.sqrt UB_sq)⁻¹ ≤ Convex.inradius (E : Set (EuclideanSpace ℝ (Fin 2))) := fun n ↦ by
      obtain ⟨hconv, hvol, E, hE, hEvol, hΩE⟩ := (isInApproxEllipsoidClass_iff ε (Ωₙ n)).1
        (hΩₙ_mem n)
      obtain ⟨b₁, b₂, hb₂, hb₁₂, hdiamE, hinrE, hb1sq, hUB_pos, hb1inv, -⟩ :=
        planar_approx_ellipsoid_aspect_bound hε0 hε1 (hΩₙ_mem n).isAdmissibleConvex hvol hE hΩE
          hEvol (hΩₙ_gt n)
      have hb1_le : b₁ ≤ Real.sqrt UB_sq := (Real.sqrt_sq (by linarith [hb₂, hb₁₂])).symm.trans_le
        (Real.sqrt_le_sqrt hb1sq.le)
      exact ⟨E, hE, hΩE, hEvol, hdiamE ▸ by linarith,
        hinrE ▸ hb1inv.trans' (inv_anti₀ (lt_of_lt_of_le hb₂ hb₁₂) hb1_le)⟩
    choose Eₙ hEₙ_ell hΩE hEvol hEdiam hEinr using h_ell_data
    have hUB_pos : 0 < UB_sq := by
      have h1e : 0 < 1 + ε := by linarith
      have h1e_213 : 1 + ε < (2 : ℝ) ^ ((1 : ℝ) / 3) := by linarith
      have h1e_32 : (1 + ε) ^ ((3 : ℝ) / 2) < (2 : ℝ) ^ ((1 : ℝ) / 2) := by
        have hpow := Real.rpow_lt_rpow h1e.le h1e_213 (by norm_num : (0 : ℝ) < 3 / 2)
        rwa [← Real.rpow_mul (by norm_num), show ((1 : ℝ) / 3) * (3 / 2) = 1 / 2 by norm_num]
          at hpow
      have hdp : 0 < (2 : ℝ) ^ ((1 : ℝ) / 2) * (1 + ε) ^ (-(3 / 2 : ℝ)) - 1 := by
        rw [Real.rpow_neg h1e.le, sub_pos, lt_mul_inv_iff₀ (Real.rpow_pos_of_pos h1e _), one_mul]
        exact h1e_32
      exact div_pos h1e hdp
    let M : ℝ := 2 * Real.sqrt UB_sq
    let r₀ : ℝ := (2 * M)⁻¹
    let δ₀ : ℝ := (Real.sqrt UB_sq)⁻¹
    have hM_pos : 0 < M := mul_pos (by norm_num) (Real.sqrt_pos.2 hUB_pos)
    have hr₀_pos : 0 < r₀ := inv_pos.2 (mul_pos (by norm_num) hM_pos)
    have hδ₀_pos : 0 < δ₀ := inv_pos.2 (Real.sqrt_pos.2 hUB_pos)
    have hΩ_diam : ∀ n, Metric.diam (Ωₙ n : Set (EuclideanSpace ℝ (Fin 2))) ≤ M := fun n ↦
      (Metric.diam_mono (hΩE n) ((isAdmissibleConvex_iff _).1
        (hEₙ_ell n).isAdmissibleConvex).2.1).trans (hEdiam n)
    have hΩ_inr : ∀ n, r₀ ≤ Convex.inradius (Ωₙ n : Set (EuclideanSpace ℝ (Fin 2))) := fun n ↦ by
      obtain ⟨hΩₙ_ne, hΩₙ_bdd, hΩₙ_conv⟩ :=
        (isAdmissibleConvex_iff _).1 (hΩₙ_mem n).isAdmissibleConvex
      obtain ⟨_, hΩₙ_vol, _⟩ := (isInApproxEllipsoidClass_iff ε (Ωₙ n)).1 (hΩₙ_mem n)
      have hvol_inr := Convex.volume_real_le_inradius_mul_diam_rpow (Ωₙ n).isOpen
        hΩₙ_bdd hΩₙ_conv hΩₙ_ne
      rw [hΩₙ_vol, ← omega_def, omega_two] at hvol_inr
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at hvol_inr
      have h1 : 1 ≤ 2 * Convex.inradius (Ωₙ n : Set (EuclideanSpace ℝ (Fin 2))) *
          Metric.diam (Ωₙ n : Set (EuclideanSpace ℝ (Fin 2))) :=
        (le_mul_iff_one_le_right Real.pi_pos).1 (by linarith)
      have h2 : 1 ≤ 2 * M * Convex.inradius (Ωₙ n : Set (EuclideanSpace ℝ (Fin 2))) := by
        have := mul_le_mul_of_nonneg_left (hΩ_diam n)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
            (Convex.inradius_nonneg (Ωₙ n : Set (EuclideanSpace ℝ (Fin 2)))))
        linarith
      exact (inv_le_iff_one_le_mul₀' (mul_pos (by norm_num) hM_pos)).2 h2
    obtain ⟨xseq, ψ, Ω, E_lim, hψ, hΩ_adm, hElim_ell, hΩ_sub_Elim, hvol_Elim, hΩ_ball, htend_Ω⟩ :=
      exists_blaschke_ellipsoid_limit (fun n ↦ (hΩₙ_mem n).isAdmissibleConvex) hEₙ_ell hΩE
        hr₀_pos hΩ_inr hΩ_diam hδ₀_pos hEinr hEdiam hEvol
    obtain ⟨hΩ_ne, hΩ_bdd, hΩ_conv⟩ := (isAdmissibleConvex_iff Ω).1 hΩ_adm
    let Ω' : ℕ → Opens (EuclideanSpace ℝ (Fin 2)) := fun k ↦
      TorsionalRigidity.mapOpens (AffineIsometryEquiv.vaddConst ℝ (-xseq (ψ k))) (Ωₙ (ψ k))
    have hΩ'_adm : ∀ k, IsAdmissibleConvex (Ω' k) := fun k ↦ by
      obtain ⟨hk_ne, hk_bdd, hk_conv⟩ :=
        (isAdmissibleConvex_iff _).1 (hΩₙ_mem (ψ k)).isAdmissibleConvex
      exact (isAdmissibleConvex_iff _).2
        ⟨TorsionalRigidity.nonempty_mapOpens _ hk_ne,
         TorsionalRigidity.isBounded_mapOpens _ hk_bdd,
         TorsionalRigidity.convex_mapOpens _ hk_conv⟩
    have hcl_ball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r₀ / 2) ⊆
        closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) := hΩ_ball.trans subset_closure
    have hcont := tendsto_functionals_of_tendsto_hausdorffDist_convex
      hΩ_bdd.isCompact_closure hΩ_conv.closure (half_pos hr₀_pos) hcl_ball hΩ'_adm htend_Ω
    have hΩ_eq : Ω =
        ⟨interior (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))), isOpen_interior⟩ := by
      ext y
      simp only [Convex.interior_closure_eq_of_isOpen_convex Ω.isOpen hΩ_conv]
      rfl
    rcases hcont with ⟨_, _, hvol_t, hT_t, _, hcap_t, _, _, _⟩
    have hvol_Ω : volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) = omega 2 := by
      have hvol_const : (fun k ↦ volume.real (Ω' k : Set (EuclideanSpace ℝ (Fin 2)))) =
          fun _ ↦ omega 2 := by
        ext k; rw [TorsionalRigidity.volume_real_mapOpens]
        exact ((isInApproxEllipsoidClass_iff ε (Ωₙ (ψ k))).1 (hΩₙ_mem (ψ k))).2.1
      rw [← hΩ_eq] at hvol_t
      rw [hvol_const] at hvol_t
      exact tendsto_nhds_unique hvol_t tendsto_const_nhds
    have hΩ_mem : IsInApproxEllipsoidClass ε Ω :=
      (isInApproxEllipsoidClass_iff ε Ω).2
        ⟨hΩ_conv, hvol_Ω, E_lim, hElim_ell, hvol_Elim, hΩ_sub_Elim⟩
    have hH_tend : Tendsto (fun k ↦ H (Ω' k)) atTop (𝓝 (H Ω)) := by
      rw [← hΩ_eq] at hT_t hvol_t
      have hcap2 := hcap_t rfl
      rw [← hΩ_eq] at hcap2
      simp_rw [H_def]
      refine ((hT_t.sqrt.mul hcap2).div (hvol_t.rpow_const (Or.inl ?_)) ?_)
      · rw [hvol_Ω, omega_two]; exact Real.pi_ne_zero
      · rw [hvol_Ω, omega_two]; exact (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have hH_const : (fun k ↦ H (Ω' k)) = fun k ↦ u (ψ k + N) := by
      ext k
      rw [H_mapOpens _ ((isAdmissibleConvex_iff _).1
        (hΩₙ_mem (ψ k)).isAdmissibleConvex).2.1, hΩₙ_eq (ψ k)]
    have hH_tend' : Tendsto (fun k ↦ u (ψ k + N)) atTop (𝓝 (H Ω)) := by rwa [← hH_const]
    have hu_sub : Tendsto (fun k ↦ u (ψ k + N)) atTop (𝓝 (h_eps ε)) :=
      hu_tend.comp (Filter.tendsto_atTop.2 fun m ↦
        (Filter.tendsto_atTop.1 hψ.tendsto_atTop m).mono fun k hk ↦
          Nat.le_trans hk (Nat.le_add_right _ _))
    have hH_eq : H Ω = h_eps ε := tendsto_nhds_unique hH_tend' hu_sub
    have hH_gt_Ω : H B₁ < H Ω := hH_eq ▸ hh_lt
    obtain ⟨_, _, _, _, _, _, _, _, _, h_dr⟩ :=
      planar_approx_ellipsoid_aspect_bound hε0 hε1 hΩ_adm hvol_Ω hElim_ell hΩ_sub_Elim hvol_Elim
        hH_gt_Ω
    refine ⟨Ω, hΩ_mem, hH_eq, fun Ω₀ hΩ₀ ↦ ?_, h_dr⟩
    rw [hH_eq, h_eps_def]; exact le_csSup hS_bdd ⟨Ω₀, hΩ₀, rfl⟩

end

end

end Papers.arxiv_2109_04915

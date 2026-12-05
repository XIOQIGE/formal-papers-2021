module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Cueto-Avellaneda, Daisuke Hirota,
   Takeshi Miura, Antonio M. Peralta, "Exploring new solutions to Tingley's problem for function
   algebras", arXiv:2110.11120, https://arxiv.org/abs/2110.11120. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11120.AbelianJBTriplesIsometries
public import Papers.arxiv_2110_11120.AbelianJBTriplesTingley

import Mathlib.Analysis.Normed.Affine.MazurUlam

/-!
# Tingley's Extension Theorem for Commutative JB*-Triples (`arXiv:2110.11120`, Section 3)

Formalization of the remaining Section 3 results from Cueto-Avellaneda, Hirota, Miura, and Peralta
(2021), *Exploring new solutions to Tingley's problem for function algebras* (`arXiv:2110.11120`),
proved under standard Lean axioms:

- `circlePhase`: polar phase map `z ↦ z / ‖z‖` (with `circlePhase 0 = 1`) on `ℂ`.
- `exists_variation_tripleFuncCalc`: `Lemma \ref{l variation of the functional calculus}`.
- `sphere_isometry_eval_phiMap`: `Proposition \ref{p evaluations of images at phi t0}`.
- `abelianJBTriple_tingleyExtension` and `thm_tingley_commutative_JBTriples`:
  `Theorem \ref{t Tingleys problem for commutative JBstar triples}` (with the repaired
  conjugate-`𝕋`-equivariance on `Y \ φ⁻¹(D)`).
- `not_circleEquivariant_global_tingley_counterexample`: counterexample on `X = Y = 𝕋 ⊆ ℂ`
  refuting global `𝕋`-equivariance of `φ` in `Theorem \ref{t Tingleys problem for ...}`.
-/

public section

namespace Papers.arxiv_2110_11120

open Filter Topology
open scoped ZeroAtInfty

private abbrev C0T (X : Type*) [TopologicalSpace X] [MulAction Circle X] :=
  circleZeroAtInftySubmodule X

private lemma norm_c0t_le {X : Type*} [TopologicalSpace X] [MulAction Circle X]
    {a : C0T X} {r : ℝ} (hr : 0 ≤ r) (h : ∀ t, ‖a.1 t‖ ≤ r) : ‖a‖ ≤ r :=
  (ZeroAtInftyContinuousMap.norm_le hr).mpr h

private lemma norm_apply_le {X : Type*} [TopologicalSpace X] [MulAction Circle X]
    (a : C0T X) (t : X) : ‖a.1 t‖ ≤ ‖a‖ :=
  ZeroAtInftyContinuousMap.norm_coe_le_norm a.1 t

private lemma c0t_smul_apply {X : Type*} [TopologicalSpace X] [MulAction Circle X]
    (a : C0T X) (lam : Circle) (t : X) : a.1 (lam • t) = (lam : ℂ) * a.1 t :=
  mem_circleZeroAtInftySubmodule_iff.mp a.2 lam t

/-- Polar phase `z / ‖z‖` on `ℂ` for `z ≠ 0`, and `1` at `z = 0`. -/
noncomputable def circlePhase (z : ℂ) : Circle :=
  if h0 : z = 0 then 1
  else ⟨(‖z‖⁻¹ : ℝ) • z, mem_sphere_zero_iff_norm.mpr (by
    have hp : 0 < ‖z‖ := norm_pos_iff.mpr h0
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne'])⟩

/-- Value of `circlePhase` at `0`. -/
@[simp]
theorem circlePhase_zero : circlePhase 0 = 1 := by
  simp [circlePhase]

/-- Polar decomposition `circlePhase z * ‖z‖ = z`. -/
theorem circlePhase_mul_norm (z : ℂ) : (circlePhase z : ℂ) * (‖z‖ : ℂ) = z := by
  by_cases h0 : z = 0
  · simp [h0]
  · have hcoe : (circlePhase z : ℂ) = (‖z‖⁻¹ : ℝ) • z := by
      simp [circlePhase, h0]
    have hnz : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h0)
    rw [hcoe, Complex.real_smul, Complex.ofReal_inv, mul_comm (‖z‖ : ℂ)⁻¹ z, mul_assoc,
      inv_mul_cancel₀ hnz, mul_one]

/-- When `‖z‖ = 1`, `(circlePhase z : ℂ) = z`. -/
theorem circlePhase_coe_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : (circlePhase z : ℂ) = z := by
  have h := circlePhase_mul_norm z; rwa [hz, Complex.ofReal_one, mul_one] at h

/-! ### 1. Variation of the continuous triple functional calculus -/

section FunctionalCalculusVariation

private lemma continuous_piecewise_le {α : Type*} [TopologicalSpace α] (a : ℝ)
    {f g : ℝ → α} (hf : Continuous f) (hg : Continuous g) (heq : f a = g a) :
    Continuous fun r : ℝ ↦ if r ≤ a then f r else g r := by
  refine continuousOn_univ.mp ((Set.Iic_union_Ici (a := a)) ▸ ContinuousOn.union_of_isClosed
    (hf.continuousOn.congr fun (r : ℝ) (hr : r ≤ a) ↦ by simp [hr])
    (hg.continuousOn.congr fun (r : ℝ) (hr : a ≤ r) ↦ by
      split_ifs with hle; · rw [le_antisymm hle hr, heq]
      · rfl) isClosed_Iic isClosed_Ici)

private noncomputable def varProfile (r₀ δ s : ℝ) : ℝ :=
  if s ≤ r₀ then s
  else if s ≤ r₀ + δ / 2 then 2 * r₀ - s
  else if s ≤ r₀ + δ then 3 * s - 2 * r₀ - 2 * δ
  else s

private lemma continuous_varProfile (r₀ δ : ℝ) (hδ : 0 ≤ δ) : Continuous (varProfile r₀ δ) := by
  have h1 : Continuous fun s : ℝ ↦ 2 * r₀ - s := continuous_const.sub continuous_id
  have h2 : Continuous fun s : ℝ ↦ 3 * s - 2 * r₀ - 2 * δ :=
    ((continuous_const.mul continuous_id).sub continuous_const).sub continuous_const
  have hp3 := continuous_piecewise_le (r₀ + δ) h2 continuous_id (by dsimp; ring)
  have hp2 := continuous_piecewise_le (r₀ + δ / 2) h1 hp3 (by
    have hle : r₀ + δ / 2 ≤ r₀ + δ := by linarith
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]; ring)
  exact continuous_piecewise_le r₀ continuous_id hp2 (by
    have hle : r₀ ≤ r₀ + δ / 2 := by linarith
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]; ring)

private lemma varProfile_bounds {r₀ δ : ℝ} (hδ0 : 0 < δ) (hδr : δ ≤ r₀) (hδ1 : r₀ + δ < 1)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ varProfile r₀ δ s ∧ varProfile r₀ δ s ≤ 1 ∧ |varProfile r₀ δ s - s| ≤ δ := by
  unfold varProfile; split_ifs with h1 h2 h3
  · exact ⟨hs0, hs1, by simpa using hδ0.le⟩
  · refine ⟨by linarith, by linarith, ?_⟩
    rw [abs_of_nonpos (by linarith)]; linarith
  · refine ⟨by linarith, by linarith, ?_⟩
    rw [abs_of_nonpos (by linarith)]; linarith
  · exact ⟨hs0, hs1, by simpa using hδ0.le⟩

private lemma varProfile_le_r₀_of_lt {r₀ δ s : ℝ} (hs : s < r₀ + δ / 2) :
    varProfile r₀ δ s ≤ r₀ := by
  unfold varProfile; split_ifs <;> linarith

/-- `Lemma \ref{l variation of the functional calculus}`: for any `a ∈ S(C₀ᵀ(X))` and `t₀ ∈ X`
with `‖a(t₀)‖ < 1`, setting `λ = circlePhase (a(t₀))`, for every `ε > 0` there exist
`b_ε ∈ F_{t₀, 1}^X` and `a_ε ∈ S(C₀ᵀ(X))` such that `a_ε(t₀) = a(t₀)`, `‖a - a_ε‖ < ε`, and
`r • a_ε + (1 - r * ‖a(t₀)‖) • λ • b_ε ∈ F_{t₀, λ}^X` for all `0 < r < 1`. -/
theorem exists_variation_tripleFuncCalc {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [T2Space E] [ContinuousSMul ℂ E] {X : Set E}
    (hX : IsPrincipalCircleBundle X) (t₀ : X)
    {a : (let _ := hX.mulActionCircle; circleZeroAtInftySubmodule X)}
    (ha_norm : ‖a‖ = 1) (hat₀ : ‖(a : C₀(X, ℂ)) t₀‖ < 1)
    {ε : ℝ} (hε : 0 < ε) :
    let _ := hX.mulActionCircle
    let lam : Circle := circlePhase ((a : C₀(X, ℂ)) t₀)
    ∃ (bε aε : circleZeroAtInftySubmodule X),
      bε ∈ ballFace X t₀ 1 ∧ ‖aε‖ = 1 ∧ (aε : C₀(X, ℂ)) t₀ = (a : C₀(X, ℂ)) t₀ ∧
      ‖a - aε‖ < ε ∧
      ∀ r : ℝ, 0 < r → r < 1 →
        r • aε + ((1 - r * ‖(a : C₀(X, ℂ)) t₀‖ : ℝ) • ((lam : ℂ) • bε)) ∈ ballFace X t₀ lam := by
  let _ := hX.mulActionCircle
  have _ := hX.t2Space; have _ := hX.locallyCompactSpace; have _ := hX.continuousSMulCircle
  have hfree (t : X) (lam : Circle) (hlam : lam • t = t) : lam = 1 :=
    (hX.subtype_smul_eq_iff t).mp (by simpa using hlam)
  by_cases h0 : a.1 t₀ = 0
  · set δ := min (ε / 2) (1 / 2)
    have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    obtain ⟨aε, bε, haε_norm, haε_t₀, hbε_norm, hbε_t₀, ha_diff, hdisj⟩ :=
      exists_disjointSupport_approx_of_apply_eq_zero (hfree t₀) ha_norm h0 hδ0 hδ1
    refine ⟨bε, aε, mem_ballFace_iff.mpr ⟨mem_closedBall_zero_iff.mpr hbε_norm, by simp [hbε_t₀]⟩,
      haε_norm, by rw [haε_t₀, h0], ha_diff.trans_le (min_le_left _ _ |>.trans (by linarith)),
      fun r hr0 hr1 ↦ mem_ballFace_iff.mpr ⟨mem_closedBall_zero_iff.mpr ?_, ?_⟩⟩
    · refine norm_c0t_le zero_le_one fun t ↦ ?_
      change ‖r • aε.1 t + (1 - r * ‖a.1 t₀‖) • ((circlePhase (a.1 t₀) : ℂ) * bε.1 t)‖ ≤ 1
      rw [h0, norm_zero, mul_zero, sub_zero, circlePhase_zero, Circle.coe_one, one_mul, one_smul]
      rcases hdisj t with ht | ht
      · rw [ht, smul_zero, zero_add]; exact (norm_apply_le bε t).trans hbε_norm
      · rw [ht, add_zero, norm_smul, Real.norm_of_nonneg hr0.le]
        exact (mul_le_mul_of_nonneg_left ((norm_apply_le aε t).trans haε_norm.le) hr0.le).trans
          (by linarith)
    · change (r : ℂ) * aε.1 t₀ +
          ((1 - r * ‖a.1 t₀‖ : ℝ) : ℂ) * ((circlePhase (a.1 t₀) : ℂ) * bε.1 t₀) = _
      rw [h0, norm_zero, mul_zero, sub_zero, circlePhase_zero, Circle.coe_one, haε_t₀, hbε_t₀]
      push_cast; ring
  · set r₀ : ℝ := ‖a.1 t₀‖
    have hr₀_pos : 0 < r₀ := norm_pos_iff.mpr h0
    set δ : ℝ := min (ε / 2) (min r₀ ((1 - r₀) / 2))
    have hδ0 : 0 < δ := lt_min (half_pos hε) (lt_min hr₀_pos (by linarith))
    have hδr : δ ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_half : δ ≤ (1 - r₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hδ1 : r₀ + δ < 1 := by linarith
    have hδ_eps : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    let U : Set X := {s : X | ‖a.1 s‖ < r₀ + δ / 2}
    have hU_open : IsOpen U := isOpen_lt (map_continuous a.1).norm continuous_const
    have ht₀U : t₀ ∈ U := by change ‖a.1 t₀‖ < r₀ + δ / 2; linarith
    have hU_inv : ∀ (lam : Circle) {s : X}, s ∈ U → lam • s ∈ U := fun lam s hs ↦ by
      change ‖a.1 (lam • s)‖ < r₀ + δ / 2
      rw [c0t_smul_apply, norm_mul, Circle.norm_coe, one_mul]; exact hs
    obtain ⟨W, K, hW_open, ht₀W, hW_inv, hK_comp, hWK, hKU⟩ :=
      exists_circleInvariant_nhd_between hU_open ht₀U hU_inv
    obtain ⟨bε, hbε_norm, hbε_t₀, hbε_W⟩ :=
      urysohn_circleZeroAtInfty (hfree t₀) hW_open ht₀W hW_inv hK_comp hWK
    have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
    let raw : Metric.closedBall (0 : ℂ) 1 → ℂ := fun ζ ↦
      if ‖(ζ : ℂ)‖ ≤ r₀ then (ζ : ℂ)
      else ((varProfile r₀ δ ‖(ζ : ℂ)‖ / ‖(ζ : ℂ)‖ : ℝ) : ℂ) * (ζ : ℂ)
    have hraw_cont : Continuous raw := by
      have hunion : {ζ : Metric.closedBall (0 : ℂ) 1 | ‖(ζ : ℂ)‖ ≤ r₀} ∪
          {ζ : Metric.closedBall (0 : ℂ) 1 | r₀ ≤ ‖(ζ : ℂ)‖} = Set.univ := by
        ext ζ; simp [le_total ‖(ζ : ℂ)‖ r₀]
      refine continuousOn_univ.mp (hunion ▸ ContinuousOn.union_of_isClosed
        (continuous_subtype_val.continuousOn.congr fun ζ (hζ : ‖(ζ : ℂ)‖ ≤ r₀) ↦
          ite_eq_left_iff.mpr fun h ↦ absurd hζ h)
        (((Complex.continuous_ofReal.comp_continuousOn
            (((continuous_varProfile r₀ δ hδ0.le).comp
                continuous_subtype_val.norm).continuousOn.div
              continuous_subtype_val.norm.continuousOn
              fun ζ (hζ : r₀ ≤ ‖(ζ : ℂ)‖) ↦ ne_of_gt (lt_of_lt_of_le hr₀_pos hζ))).mul
            continuous_subtype_val.continuousOn).congr fun ζ (hζ : r₀ ≤ ‖(ζ : ℂ)‖) ↦ by
          dsimp [raw]; split_ifs with hle
          · have heq : ‖(ζ : ℂ)‖ = r₀ := le_antisymm hle hζ
            rw [heq]; unfold varProfile; rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
            rw [div_self hr₀_pos.ne', Complex.ofReal_one, one_mul]
          · rfl)
        (isClosed_le continuous_subtype_val.norm continuous_const)
        (isClosed_le continuous_const continuous_subtype_val.norm))
    let kε : C0T (Metric.closedBall (0 : ℂ) 1) :=
      circleZeroAtInfty_ofCompact raw hraw_cont fun lam ζ ↦ by
        have hnorm : ‖((lam • ζ : Metric.closedBall (0 : ℂ) 1) : ℂ)‖ = ‖(ζ : ℂ)‖ := by
          change ‖(lam : ℂ) * (ζ : ℂ)‖ = ‖(ζ : ℂ)‖; rw [norm_mul, Circle.norm_coe, one_mul]
        dsimp [raw]; rw [hnorm]; split_ifs
        · rfl
        · change ((varProfile r₀ δ ‖(ζ : ℂ)‖ / ‖(ζ : ℂ)‖ : ℝ) : ℂ) * ((lam : ℂ) * (ζ : ℂ)) = _
          ring
    let aε : C0T X := tripleFuncCalc kε a
    have haε_pt (t : X) : aε.1 t =
        if ‖a.1 t‖ ≤ r₀ then a.1 t
        else ((varProfile r₀ δ ‖a.1 t‖ / ‖a.1 t‖ : ℝ) : ℂ) * a.1 t := by
      dsimp [aε]; rw [tripleFuncCalc_apply kε ha_norm.le t]
      dsimp [kε]; rw [circleZeroAtInfty_ofCompact_apply]
    have haε_le : ‖aε‖ ≤ 1 := norm_c0t_le zero_le_one fun t ↦ by
      rw [haε_pt t]; split_ifs with hle
      · exact hle.trans hat₀.le
      · have hpos : 0 < ‖a.1 t‖ := lt_of_lt_of_le hr₀_pos (not_le.mp hle).le
        have hle1 : ‖a.1 t‖ ≤ 1 := (norm_apply_le a t).trans ha_norm.le
        obtain ⟨hp0, hp1, _⟩ := varProfile_bounds hδ0 hδr hδ1 (norm_nonneg _) hle1
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hp0 hpos.le),
          div_mul_cancel₀ _ hpos.ne']
        exact hp1
    have ha_ne0 : (a : C₀(X, ℂ)) ≠ 0 := fun h0' ↦ by
      have hn : ‖a‖ = 0 := by change ‖(a : C₀(X, ℂ))‖ = 0; rw [h0', norm_zero]
      linarith
    obtain ⟨t₁, ht₁_norm⟩ := exists_norm_eq_of_ne_zero_zeroAtInfty ha_ne0
    have ht₁_1 : ‖a.1 t₁‖ = 1 := by
      have ha1 : ‖(a : C₀(X, ℂ))‖ = 1 := ha_norm
      exact ht₁_norm.trans ha1
    have haε_ge : 1 ≤ ‖aε‖ := by
      have hgt : ¬ (1 ≤ r₀) := not_le.mpr hat₀
      have hprof1 : varProfile r₀ δ 1 = 1 := by
        unfold varProfile; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (by linarith)),
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hδ1)]
      have hval1 : ‖aε.1 t₁‖ = 1 := by
        rw [haε_pt t₁, ht₁_1, ite_eq_right_iff.mpr fun h ↦ absurd h hgt, hprof1]
        simp [ht₁_1]
      exact hval1 ▸ norm_apply_le aε t₁
    have haε_t₀ : aε.1 t₀ = a.1 t₀ := by rw [haε_pt t₀, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    have ha_diff : ‖a - aε‖ ≤ δ := norm_c0t_le hδ0.le fun t ↦ by
      change ‖a.1 t - aε.1 t‖ ≤ δ; rw [haε_pt t]; split_ifs with hle
      · simp [hδ0.le]
      · have hpos : 0 < ‖a.1 t‖ := lt_of_lt_of_le hr₀_pos (not_le.mp hle).le
        have hle1 : ‖a.1 t‖ ≤ 1 := (norm_apply_le a t).trans ha_norm.le
        obtain ⟨_, _, hbd⟩ := varProfile_bounds hδ0 hδr hδ1 (norm_nonneg _) hle1
        have hfact : a.1 t - ((varProfile r₀ δ ‖a.1 t‖ / ‖a.1 t‖ : ℝ) : ℂ) * a.1 t =
            ((1 - varProfile r₀ δ ‖a.1 t‖ / ‖a.1 t‖ : ℝ) : ℂ) * a.1 t := by
          push_cast; ring
        rw [hfact, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |1 - varProfile r₀ δ ‖a.1 t‖ / ‖a.1 t‖| * ‖a.1 t‖
            = |1 - varProfile r₀ δ ‖a.1 t‖ / ‖a.1 t‖| * |‖a.1 t‖| := by
              congr 1; exact (abs_of_pos hpos).symm
          _ = |(1 - varProfile r₀ δ ‖a.1 t‖ / ‖a.1 t‖) * ‖a.1 t‖| := (abs_mul _ _).symm
          _ = |‖a.1 t‖ - varProfile r₀ δ ‖a.1 t‖| := by
              rw [sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
          _ = |varProfile r₀ δ ‖a.1 t‖ - ‖a.1 t‖| := abs_sub_comm _ _
          _ ≤ δ := hbd
    refine ⟨bε, aε, mem_ballFace_iff.mpr ⟨mem_closedBall_zero_iff.mpr hbε_norm, by simp [hbε_t₀]⟩,
      le_antisymm haε_le haε_ge, haε_t₀, ha_diff.trans_lt hδ_eps, fun r hr0 hr1 ↦ ?_⟩
    refine mem_ballFace_iff.mpr
      ⟨mem_closedBall_zero_iff.mpr (norm_c0t_le zero_le_one fun s ↦ ?_), ?_⟩
    · change ‖r • aε.1 s + (1 - r * r₀) • ((circlePhase (a.1 t₀) : ℂ) * bε.1 s)‖ ≤ 1
      have h1r_nonneg : 0 ≤ 1 - r * r₀ := by nlinarith
      by_cases hsW : s ∈ W
      · have hs_lt : ‖a.1 s‖ < r₀ + δ / 2 := hKU (hWK hsW)
        have haε_s_le : ‖aε.1 s‖ ≤ r₀ := by
          rw [haε_pt s]; split_ifs with hle
          · exact hle
          · have hpos : 0 < ‖a.1 s‖ := lt_of_lt_of_le hr₀_pos (not_le.mp hle).le
            have hle1 : ‖a.1 s‖ ≤ 1 := (norm_apply_le a s).trans ha_norm.le
            obtain ⟨hp0, _, _⟩ := varProfile_bounds hδ0 hδr hδ1 (norm_nonneg _) hle1
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hp0 hpos.le),
              div_mul_cancel₀ _ hpos.ne']
            exact varProfile_le_r₀_of_lt hs_lt
        calc ‖r • aε.1 s + (1 - r * r₀) • ((circlePhase (a.1 t₀) : ℂ) * bε.1 s)‖
            ≤ ‖r • aε.1 s‖ + ‖(1 - r * r₀) • ((circlePhase (a.1 t₀) : ℂ) * bε.1 s)‖ :=
              norm_add_le _ _
          _ = r * ‖aε.1 s‖ + (1 - r * r₀) * ‖bε.1 s‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hr0.le, Real.norm_of_nonneg h1r_nonneg,
                norm_mul, Circle.norm_coe, one_mul]
          _ ≤ r * r₀ + (1 - r * r₀) * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left haε_s_le hr0.le)
                (mul_le_mul_of_nonneg_left ((norm_apply_le bε s).trans hbε_norm) h1r_nonneg)
          _ = 1 := by ring
      · rw [hbε_W s hsW, mul_zero, smul_zero, add_zero, norm_smul, Real.norm_of_nonneg hr0.le]
        exact (mul_le_mul_of_nonneg_left ((norm_apply_le aε s).trans haε_le) hr0.le).trans
          (by linarith)
    · change (r : ℂ) * aε.1 t₀ +
          ((1 - r * r₀ : ℝ) : ℂ) * ((circlePhase (a.1 t₀) : ℂ) * bε.1 t₀) = _
      rw [haε_t₀, hbε_t₀, mul_one,
        show (r : ℂ) * a.1 t₀ = (r : ℂ) * ((circlePhase (a.1 t₀) : ℂ) * (‖a.1 t₀‖ : ℂ)) by
          rw [circlePhase_mul_norm]]
      push_cast; ring

end FunctionalCalculusVariation

/-! ### 2. Point-evaluation formula for `Δ(a)(φ(t₀))` and positive-homogeneous extension -/

section PointEvaluationsAndExtension

variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℂ E₁] [TopologicalSpace E₁] [T2Space E₁]
  [ContinuousSMul ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂] [TopologicalSpace E₂] [T2Space E₂]
  [ContinuousSMul ℂ E₂]

private lemma norm_sub_sigma_le_one_sub_norm {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1))
    {X₀ : Set X} (hX₀ : let _ := hX.mulActionCircle; IsMaximalNonOverlapping X₀)
    {t₀ : X} (ht₀ : t₀ ∈ X₀)
    (a : (let _ := hX.mulActionCircle; Metric.sphere (0 : C0T X) 1))
    (hat₀ : (let _ := hX.mulActionCircle; ‖(a : C0T X).1 t₀‖ < 1)) :
    let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
    ‖(sigmaMap hX hY Δ hX₀ t₀ (circlePhase ((a : C0T X).1 t₀)) : ℂ) -
        (Δ a : C0T Y).1 (phiMap hX hY Δ t₀)‖ ≤
      1 - ‖(a : C0T X).1 t₀‖ := by
  classical
  let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
  have ha_norm : ‖(a : C0T X)‖ = 1 := mem_sphere_zero_iff_norm.mp a.2
  set r₀ := ‖(a : C0T X).1 t₀‖; set lam := circlePhase ((a : C0T X).1 t₀)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨bε, aε, hbε_face, haε_norm, _, ha_diff, hcomb⟩ :=
    exists_variation_tripleFuncCalc hX t₀ ha_norm hat₀ (half_pos hδ)
  let r : ℝ := 1 - min (1 / 2) (δ / 8)
  have hr0 : 0 < r := by linarith [min_le_left (1 / 2 : ℝ) (δ / 8)]
  have hr1 : r < 1 := by
    linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : 0 < δ / 8)]
  have h1mr : 1 - r ≤ δ / 8 := by linarith [min_le_right (1 / 2 : ℝ) (δ / 8)]
  let c : C0T X := r • aε + (1 - r * r₀) • ((lam : ℂ) • bε)
  have hc_face : c ∈ ballFace X t₀ lam := hcomb r hr0 hr1
  let c_sph : Metric.sphere (0 : C0T X) 1 := ⟨c, ballFace_subset_sphere t₀ lam hc_face⟩
  let aε_sph : Metric.sphere (0 : C0T X) 1 := ⟨aε, mem_sphere_zero_iff_norm.mpr haε_norm⟩
  have hΔc_mem : (Δ c_sph : C0T Y) ∈
      ballFace Y (phiMap hX hY Δ t₀) (sigmaMap hX hY Δ hX₀ t₀ lam) := by
    rw [← ballFace_image_eq_phiMap_sigma hX hY Δ hX₀ ht₀ lam]
    exact sphereImg_apply_mem Δ hc_face
  have hΔc_val : (Δ c_sph : C0T Y).1 (phiMap hX hY Δ t₀) =
      (sigmaMap hX hY Δ hX₀ t₀ lam : ℂ) := (mem_ballFace_iff.mp hΔc_mem).2
  have hc_diff : ‖c - aε‖ ≤ 2 - r - r * r₀ := by
    have hca : c - aε = (r - 1) • aε + (1 - r * r₀) • ((lam : ℂ) • bε) := by
      change (r • aε + (1 - r * r₀) • ((lam : ℂ) • bε)) - aε = _
      rw [add_sub_right_comm]; congr 1
      calc r • aε - aε = r • aε - (1 : ℝ) • aε := by rw [one_smul]
        _ = (r - 1) • aε := (sub_smul r 1 aε).symm
    have hbε_le : ‖bε‖ ≤ 1 := mem_closedBall_zero_iff.mp (mem_ballFace_iff.mp hbε_face).1
    have h1r0 : 0 ≤ 1 - r * r₀ := by nlinarith [norm_nonneg ((a : C0T X).1 t₀)]
    calc ‖c - aε‖
        = ‖(r - 1) • aε + (1 - r * r₀) • ((lam : ℂ) • bε)‖ := by rw [hca]
      _ ≤ ‖(r - 1) • aε‖ + ‖(1 - r * r₀) • ((lam : ℂ) • bε)‖ := norm_add_le _ _
      _ = (1 - r) * ‖aε‖ + (1 - r * r₀) * (1 * ‖bε‖) := by
          rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonpos (by linarith), neg_sub,
            Real.norm_of_nonneg h1r0, Circle.norm_coe]
      _ ≤ (1 - r) * 1 + (1 - r * r₀) * (1 * 1) :=
          add_le_add (mul_le_mul_of_nonneg_left haε_norm.le (by linarith))
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbε_le zero_le_one) h1r0)
      _ = 2 - r - r * r₀ := by ring
  have h1 : ‖(Δ c_sph : C0T Y).1 (phiMap hX hY Δ t₀) -
      (Δ aε_sph : C0T Y).1 (phiMap hX hY Δ t₀)‖ ≤ 2 - r - r * r₀ := by
    change ‖((Δ c_sph : C0T Y) - (Δ aε_sph : C0T Y)).1 (phiMap hX hY Δ t₀)‖ ≤ _
    calc ‖((Δ c_sph : C0T Y) - (Δ aε_sph : C0T Y)).1 (phiMap hX hY Δ t₀)‖
        ≤ ‖(Δ c_sph : C0T Y) - (Δ aε_sph : C0T Y)‖ := norm_apply_le _ _
      _ = dist (Δ c_sph) (Δ aε_sph) := by rw [Subtype.dist_eq, dist_eq_norm]
      _ = dist c_sph aε_sph := Δ.dist_eq c_sph aε_sph
      _ = ‖c - aε‖ := by rw [Subtype.dist_eq, dist_eq_norm]
      _ ≤ 2 - r - r * r₀ := hc_diff
  have h2 : ‖(Δ aε_sph : C0T Y).1 (phiMap hX hY Δ t₀) -
      (Δ a : C0T Y).1 (phiMap hX hY Δ t₀)‖ ≤ δ / 2 := by
    change ‖((Δ aε_sph : C0T Y) - (Δ a : C0T Y)).1 (phiMap hX hY Δ t₀)‖ ≤ _
    calc ‖((Δ aε_sph : C0T Y) - (Δ a : C0T Y)).1 (phiMap hX hY Δ t₀)‖
        ≤ ‖(Δ aε_sph : C0T Y) - (Δ a : C0T Y)‖ := norm_apply_le _ _
      _ = dist (Δ aε_sph) (Δ a) := by rw [Subtype.dist_eq, dist_eq_norm]
      _ = dist aε_sph a := Δ.dist_eq aε_sph a
      _ = ‖aε - (a : C0T X)‖ := by rw [Subtype.dist_eq, dist_eq_norm]
      _ = ‖(a : C0T X) - aε‖ := norm_sub_rev _ _
      _ ≤ δ / 2 := ha_diff.le
  rw [← hΔc_val]
  have htri : ‖(Δ c_sph : C0T Y).1 (phiMap hX hY Δ t₀) - (Δ a : C0T Y).1 (phiMap hX hY Δ t₀)‖ ≤
      (2 - r - r * r₀) + δ / 2 :=
    (norm_sub_le_norm_sub_add_norm_sub _ ((Δ aε_sph : C0T Y).1 (phiMap hX hY Δ t₀)) _).trans
      (add_le_add h1 h2)
  have hrem : (2 - r - r * r₀) + δ / 2 ≤ 1 - r₀ + δ := by
    nlinarith [norm_nonneg ((a : C0T X).1 t₀)]
  exact htri.trans hrem

private lemma norm_apply_le_norm_eval_phiMap {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1))
    {X₀ : Set X} (hX₀ : let _ := hX.mulActionCircle; IsMaximalNonOverlapping X₀)
    {t₀ : X} (ht₀ : t₀ ∈ X₀)
    (a : (let _ := hX.mulActionCircle; Metric.sphere (0 : C0T X) 1)) :
    let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
    ‖(a : C0T X).1 t₀‖ ≤ ‖(Δ a : C0T Y).1 (phiMap hX hY Δ t₀)‖ := by
  let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
  have ha_le : ‖(a : C0T X).1 t₀‖ ≤ 1 :=
    (norm_apply_le (a : C0T X) t₀).trans (mem_sphere_zero_iff_norm.mp a.2).le
  rcases eq_or_lt_of_le ha_le with h1 | hlt
  · set lam := circlePhase ((a : C0T X).1 t₀)
    have ha_face : (a : C0T X) ∈ ballFace X t₀ lam := mem_ballFace_iff.mpr
      ⟨mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp a.2).le,
        (circlePhase_coe_of_norm_eq_one h1).symm⟩
    have hΔa_face : (Δ a : C0T Y) ∈
        ballFace Y (phiMap hX hY Δ t₀) (sigmaMap hX hY Δ hX₀ t₀ lam) := by
      rw [← ballFace_image_eq_phiMap_sigma hX hY Δ hX₀ ht₀ lam]
      exact sphereImg_apply_mem Δ ha_face
    rw [h1, (mem_ballFace_iff.mp hΔa_face).2, Circle.norm_coe]
  · have hsub := norm_sub_sigma_le_one_sub_norm hX hY Δ hX₀ ht₀ a hlt
    have htri : ‖(sigmaMap hX hY Δ hX₀ t₀ (circlePhase ((a : C0T X).1 t₀)) : ℂ)‖ ≤
        ‖(sigmaMap hX hY Δ hX₀ t₀ (circlePhase ((a : C0T X).1 t₀)) : ℂ) -
            (Δ a : C0T Y).1 (phiMap hX hY Δ t₀)‖ +
          ‖(Δ a : C0T Y).1 (phiMap hX hY Δ t₀)‖ := by
      set u : ℂ := (sigmaMap hX hY Δ hX₀ t₀ (circlePhase ((a : C0T X).1 t₀)) : ℂ)
      set w : ℂ := (Δ a : C0T Y).1 (phiMap hX hY Δ t₀)
      calc ‖u‖ = ‖(u - w) + w‖ := by rw [sub_add_cancel]
        _ ≤ ‖u - w‖ + ‖w‖ := norm_add_le _ _
    rw [Circle.norm_coe] at htri
    linarith

/-- `Proposition \ref{p evaluations of images at phi t0}`: for every `t₀ ∈ X₀` and
`a ∈ S(C₀ᵀ(X))`, `Δ(a)(φ(t₀)) = σ^Δ(t₀, circlePhase(a(t₀))) * ‖a(t₀)‖`, and hence equals
`σ^Δ(t₀, 1) * a(t₀)` for `t₀ ∈ X₀⁺` and `σ^Δ(t₀, 1) * star (a(t₀))` for `t₀ ∈ X₀⁻`. -/
theorem sphere_isometry_eval_phiMap {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1))
    {X₀ : Set X} (hX₀ : let _ := hX.mulActionCircle; IsMaximalNonOverlapping X₀)
    {t₀ : X} (ht₀ : t₀ ∈ X₀)
    (a : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1)) :
    (Δ a : (let _ := hY.mulActionCircle; circleZeroAtInftySubmodule Y)).1 (phiMap hX hY Δ t₀) =
      (sigmaMap hX hY Δ hX₀ t₀
        (circlePhase ((a : (let _ := hX.mulActionCircle; circleZeroAtInftySubmodule X)).1 t₀)) :
          ℂ) *
        (‖(a : (let _ := hX.mulActionCircle; circleZeroAtInftySubmodule X)).1 t₀‖ : ℂ) ∧
    (t₀ ∈ plusOrbitSlice hX hY Δ hX₀ →
      (Δ a : (let _ := hY.mulActionCircle; circleZeroAtInftySubmodule Y)).1 (phiMap hX hY Δ t₀) =
        (sigmaMap hX hY Δ hX₀ t₀ 1 : ℂ) *
          (a : (let _ := hX.mulActionCircle; circleZeroAtInftySubmodule X)).1 t₀) ∧
    (t₀ ∈ minusOrbitSlice hX hY Δ hX₀ →
      (Δ a : (let _ := hY.mulActionCircle; circleZeroAtInftySubmodule Y)).1 (phiMap hX hY Δ t₀) =
        (sigmaMap hX hY Δ hX₀ t₀ 1 : ℂ) *
          star ((a : (let _ := hX.mulActionCircle; circleZeroAtInftySubmodule X)).1 t₀)) := by
  let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
  have hY₀ := phiMap_image_isMaximalNonOverlapping hX hY Δ hX₀
  have hmain : (Δ a : C0T Y).1 (phiMap hX hY Δ t₀) =
      (sigmaMap hX hY Δ hX₀ t₀ (circlePhase ((a : C0T X).1 t₀)) : ℂ) *
        (‖(a : C0T X).1 t₀‖ : ℂ) := by
    by_cases h0 : (a : C0T X).1 t₀ = 0
    · rw [apply_phiMap_eq_zero_of_apply_eq_zero hX hY Δ h0, h0, norm_zero, Complex.ofReal_zero,
        mul_zero]
    · have ha_le : ‖(a : C0T X).1 t₀‖ ≤ 1 :=
        (norm_apply_le (a : C0T X) t₀).trans (mem_sphere_zero_iff_norm.mp a.2).le
      rcases eq_or_lt_of_le ha_le with h1 | hlt
      · set lam := circlePhase ((a : C0T X).1 t₀)
        have ha_face : (a : C0T X) ∈ ballFace X t₀ lam := mem_ballFace_iff.mpr
          ⟨mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp a.2).le,
            (circlePhase_coe_of_norm_eq_one h1).symm⟩
        have hΔa_face : (Δ a : C0T Y) ∈
            ballFace Y (phiMap hX hY Δ t₀) (sigmaMap hX hY Δ hX₀ t₀ lam) := by
          rw [← ballFace_image_eq_phiMap_sigma hX hY Δ hX₀ ht₀ lam]
          exact sphereImg_apply_mem Δ ha_face
        rw [(mem_ballFace_iff.mp hΔa_face).2, h1, Complex.ofReal_one, mul_one]
      · have hnorm_le := norm_apply_le_norm_eval_phiMap hX hY Δ hX₀ ht₀ a
        have hnorm_ge : ‖(Δ a : C0T Y).1 (phiMap hX hY Δ t₀)‖ ≤ ‖(a : C0T X).1 t₀‖ := by
          have h := norm_apply_le_norm_eval_phiMap hY hX Δ.symm hY₀ ⟨t₀, ht₀, rfl⟩ (Δ a)
          simpa only [phiMap_symm_apply, IsometryEquiv.symm_apply_apply] using h
        have hnorm_eq : ‖(Δ a : C0T Y).1 (phiMap hX hY Δ t₀)‖ = ‖(a : C0T X).1 t₀‖ :=
          le_antisymm hnorm_ge hnorm_le
        have hsub := norm_sub_sigma_le_one_sub_norm hX hY Δ hX₀ ht₀ a hlt
        set u : ℂ := (sigmaMap hX hY Δ hX₀ t₀ (circlePhase ((a : C0T X).1 t₀)) : ℂ)
        set w : ℂ := (Δ a : C0T Y).1 (phiMap hX hY Δ t₀)
        set r₀ : ℝ := ‖(a : C0T X).1 t₀‖
        have hu_norm : ‖u‖ = 1 := Circle.norm_coe _
        have hu_ne : u ≠ 0 := Circle.coe_ne_zero _
        have hw_norm : ‖w‖ = r₀ := hnorm_eq
        set z : ℂ := u⁻¹ * w
        have hz_norm : ‖z‖ = r₀ := by rw [norm_mul, norm_inv, hu_norm, inv_one, one_mul, hw_norm]
        have h1mz : ‖1 - z‖ ≤ 1 - r₀ := by
          have hfactor : 1 - z = u⁻¹ * (u - w) := by simp [z, mul_sub, inv_mul_cancel₀ hu_ne]
          rwa [hfactor, norm_mul, norm_inv, hu_norm, inv_one, one_mul]
        have hz_re_le : z.re ≤ r₀ := (Complex.re_le_norm z).trans_eq hz_norm
        have h1mz_re : 1 - z.re ≤ 1 - r₀ := by
          have h := Complex.re_le_norm (1 - z)
          rw [Complex.sub_re, Complex.one_re] at h; exact h.trans h1mz
        have hz_re : z.re = r₀ := by linarith
        have hz_sq : z.re * z.re + z.im * z.im = r₀ * r₀ := by
          rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz_norm]; ring
        have hz_im : z.im = 0 := sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg z.im))
        have hz_eq : z = (r₀ : ℂ) := Complex.ext hz_re (by simp [hz_im])
        calc w = u * z := by simp [z, mul_inv_cancel_left₀ hu_ne]
          _ = u * (r₀ : ℂ) := by rw [hz_eq]
  refine ⟨hmain, ?_, ?_⟩
  · intro hmem
    have hp := ((mem_plusOrbitSlice_iff hX hY Δ hX₀).mp hmem).2
    rw [hmain, hp, Circle.coe_mul, mul_assoc, circlePhase_mul_norm]
  · intro hm_mem
    have hm := ((mem_minusOrbitSlice_iff hX hY Δ hX₀).mp hm_mem).2
    rw [hmain, hm, Circle.coe_mul, Circle.coe_inv_eq_conj, mul_assoc]
    congr 1
    calc star (circlePhase ((a : C0T X).1 t₀) : ℂ) * (‖(a : C0T X).1 t₀‖ : ℂ)
        = star (circlePhase ((a : C0T X).1 t₀) : ℂ) * star (‖(a : C0T X).1 t₀‖ : ℂ) := by
          simp
      _ = star ((circlePhase ((a : C0T X).1 t₀) : ℂ) * (‖(a : C0T X).1 t₀‖ : ℂ)) := by
          rw [star_mul, mul_comm]
      _ = star ((a : C0T X).1 t₀) := by rw [circlePhase_mul_norm]

omit E₁ E₂ [AddCommGroup E₁] [Module ℂ E₁] [TopologicalSpace E₁] [T2Space E₁] [ContinuousSMul ℂ E₁]
  [AddCommGroup E₂] [Module ℂ E₂] [TopologicalSpace E₂] [T2Space E₂] [ContinuousSMul ℂ E₂] in
private noncomputable def homogCircleExt {X Y : Type*} [TopologicalSpace X] [MulAction Circle X]
    [TopologicalSpace Y] [MulAction Circle Y]
    (Δ : Metric.sphere (0 : circleZeroAtInftySubmodule X) 1 ≃ᵢ
      Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1)
    (a : C0T X) : C0T Y := by
  classical
  exact if h0 : a = 0 then 0
  else ‖a‖ • (Δ ⟨(‖a‖⁻¹ : ℝ) • a, mem_sphere_zero_iff_norm.mpr (by
    have hp : 0 < ‖a‖ := norm_pos_iff.mpr h0
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne'])⟩ : C0T Y)

omit E₁ E₂ [AddCommGroup E₁] [Module ℂ E₁] [TopologicalSpace E₁] [T2Space E₁] [ContinuousSMul ℂ E₁]
  [AddCommGroup E₂] [Module ℂ E₂] [TopologicalSpace E₂] [T2Space E₂] [ContinuousSMul ℂ E₂] in
private lemma homogCircleExt_zero {X Y : Type*} [TopologicalSpace X] [MulAction Circle X]
    [TopologicalSpace Y] [MulAction Circle Y]
    (Δ : Metric.sphere (0 : circleZeroAtInftySubmodule X) 1 ≃ᵢ
      Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1) :
    homogCircleExt Δ 0 = 0 := by
  classical
  unfold homogCircleExt; split_ifs with h0
  · rfl
  · exact absurd rfl h0

omit E₁ E₂ [AddCommGroup E₁] [Module ℂ E₁] [TopologicalSpace E₁] [T2Space E₁] [ContinuousSMul ℂ E₁]
  [AddCommGroup E₂] [Module ℂ E₂] [TopologicalSpace E₂] [T2Space E₂] [ContinuousSMul ℂ E₂] in
private lemma homogCircleExt_of_eq {X Y : Type*} [TopologicalSpace X] [MulAction Circle X]
    [TopologicalSpace Y] [MulAction Circle Y]
    (Δ : Metric.sphere (0 : circleZeroAtInftySubmodule X) 1 ≃ᵢ
      Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1)
    {a : C0T X} (ha : a ≠ 0) (u : Metric.sphere (0 : C0T X) 1)
    (hu : (u : C0T X) = (‖a‖⁻¹ : ℝ) • a) :
    homogCircleExt Δ a = ‖a‖ • (Δ u : C0T Y) := by
  classical
  unfold homogCircleExt; rw [dite_eq_right ha]
  exact congrArg (fun v : Metric.sphere (0 : C0T X) 1 ↦ ‖a‖ • (Δ v : C0T Y)) (Subtype.ext hu.symm)

private lemma homogCircleExt_eval_phiMap {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1))
    {X₀ : Set X} (hX₀ : let _ := hX.mulActionCircle; IsMaximalNonOverlapping X₀)
    {t₀ : X} (ht₀ : t₀ ∈ X₀) (a : (let _ := hX.mulActionCircle; C0T X)) :
    (let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
      (t₀ ∈ plusOrbitSlice hX hY Δ hX₀ →
        (homogCircleExt Δ a).1 (phiMap hX hY Δ t₀) =
          (sigmaMap hX hY Δ hX₀ t₀ 1 : ℂ) * a.1 t₀) ∧
      (t₀ ∈ minusOrbitSlice hX hY Δ hX₀ →
        (homogCircleExt Δ a).1 (phiMap hX hY Δ t₀) =
          (sigmaMap hX hY Δ hX₀ t₀ 1 : ℂ) * star (a.1 t₀))) := by
  let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
  by_cases h0 : a = 0
  · subst h0; rw [homogCircleExt_zero]; constructor <;> intro _ <;> simp
  · have hpos : 0 < ‖a‖ := norm_pos_iff.mpr h0
    let a_sph : Metric.sphere (0 : C0T X) 1 := ⟨(‖a‖⁻¹ : ℝ) • a, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne'])⟩
    have hev := sphere_isometry_eval_phiMap hX hY Δ hX₀ ht₀ a_sph
    rw [homogCircleExt_of_eq Δ h0 a_sph rfl]
    constructor <;> intro ht₀_slice
    · change (‖a‖ : ℂ) * (Δ a_sph : C0T Y).1 (phiMap hX hY Δ t₀) = _
      have ha_s : (a_sph : C0T X).1 t₀ = (‖a‖⁻¹ : ℂ) * a.1 t₀ := by
        change (‖a‖⁻¹ : ℝ) • a.1 t₀ = _; simp [Complex.real_smul]
      have hnz : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      rw [hev.2.1 ht₀_slice, ha_s]
      calc (‖a‖ : ℂ) * ((sigmaMap hX hY Δ hX₀ t₀ 1 : ℂ) * ((‖a‖⁻¹ : ℂ) * a.1 t₀))
          = ((‖a‖ : ℂ) * (‖a‖ : ℂ)⁻¹) * ((sigmaMap hX hY Δ hX₀ t₀ 1 : ℂ) * a.1 t₀) := by ring
        _ = (sigmaMap hX hY Δ hX₀ t₀ 1 : ℂ) * a.1 t₀ := by rw [mul_inv_cancel₀ hnz, one_mul]
    · change (‖a‖ : ℂ) * (Δ a_sph : C0T Y).1 (phiMap hX hY Δ t₀) = _
      have ha_s : star ((a_sph : C0T X).1 t₀) = (‖a‖⁻¹ : ℂ) * star (a.1 t₀) := by
        change star ((‖a‖⁻¹ : ℝ) • a.1 t₀) = _
        rw [Complex.real_smul, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_inv,
          mul_comm]
      have hnz : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      rw [hev.2.2 ht₀_slice, ha_s]
      calc (‖a‖ : ℂ) * ((sigmaMap hX hY Δ hX₀ t₀ 1 : ℂ) * ((‖a‖⁻¹ : ℂ) * star (a.1 t₀)))
          = ((‖a‖ : ℂ) * (‖a‖ : ℂ)⁻¹) * ((sigmaMap hX hY Δ hX₀ t₀ 1 : ℂ) * star (a.1 t₀)) := by
            ring
        _ = (sigmaMap hX hY Δ hX₀ t₀ 1 : ℂ) * star (a.1 t₀) := by rw [mul_inv_cancel₀ hnz, one_mul]

/-- Surjective real-linear isometric extension `T : C₀ᵀ(X) ≃ₗᵢ[ℝ] C₀ᵀ(Y)` of
`Δ : S(C₀ᵀ(X)) ≃ᵢ S(C₀ᵀ(Y))` (`Theorem \ref{t Tingleys problem for commutative JBstar triples}`,
extension part). -/
noncomputable def abelianJBTriple_tingleyExtension {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1)) :
    (let _ := hX.mulActionCircle; circleZeroAtInftySubmodule X) ≃ₗᵢ[ℝ]
      (let _ := hY.mulActionCircle; circleZeroAtInftySubmodule Y) := by
  classical
  by_cases hX_empty : IsEmpty X
  · let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
    have _ := hY.t2Space; have _ := hY.locallyCompactSpace; have _ := hY.continuousSMulCircle
    have hfreeY (s : Y) (lam : Circle) (hlam : lam • s = s) : lam = 1 :=
      (hY.subtype_smul_eq_iff s).mp (by simpa using hlam)
    have hY_empty : IsEmpty Y := ⟨fun s ↦ by
      obtain ⟨b, hb_norm, hb_val⟩ := ballFace_one_val (hfreeY s)
      let b_sph : Metric.sphere (0 : C0T Y) 1 :=
        ⟨b, ballFace_subset_sphere s 1 (mem_ballFace_iff.mpr
          ⟨mem_closedBall_zero_iff.mpr hb_norm, by simpa using hb_val⟩)⟩
      have h0 : ((Δ.symm b_sph : C0T X) : C₀(X, ℂ)) = 0 := by
        ext t; exact False.elim (hX_empty.false t)
      have hn : ‖(Δ.symm b_sph : C0T X)‖ = 0 := by
        change ‖((Δ.symm b_sph : C0T X) : C₀(X, ℂ))‖ = 0; rw [h0, norm_zero]
      have h1 : (1 : ℝ) = 0 := (mem_sphere_zero_iff_norm.mp (Δ.symm b_sph).2).symm.trans hn
      norm_num at h1⟩
    have _ : Subsingleton (C0T X) := ⟨fun a b ↦ by ext t; exact False.elim (hX_empty.false t)⟩
    have _ : Subsingleton (C0T Y) := ⟨fun a b ↦ by ext s; exact False.elim (hY_empty.false s)⟩
    exact
      { toFun := fun _ ↦ 0, invFun := fun _ ↦ 0
        left_inv := fun a ↦ Subsingleton.elim _ _, right_inv := fun b ↦ Subsingleton.elim _ _
        map_add' := fun _ _ ↦ (add_zero 0).symm, map_smul' := fun _ _ ↦ (smul_zero _).symm
        norm_map' := fun a ↦ by simp [Subsingleton.elim a 0] }
  · let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
    have _ := hX.t2Space; have _ := hX.locallyCompactSpace; have _ := hX.continuousSMulCircle
    have _ := hY.t2Space; have _ := hY.locallyCompactSpace; have _ := hY.continuousSMulCircle
    have _ : Nonempty X := not_isEmpty_iff.mp hX_empty
    let X₀ := Classical.choose (exists_isMaximalNonOverlapping (X := X))
    have hX₀ : IsMaximalNonOverlapping X₀ :=
      Classical.choose_spec (exists_isMaximalNonOverlapping (X := X))
    have hY₀ := phiMap_image_isMaximalNonOverlapping hX hY Δ hX₀
    have hhom_dist (a b : C0T X) : dist (homogCircleExt Δ a) (homogCircleExt Δ b) = dist a b := by
      rw [dist_eq_norm, dist_eq_norm]
      have hpt_eq (t₀ : X) (ht₀ : t₀ ∈ X₀) :
          ‖(homogCircleExt Δ a - homogCircleExt Δ b).1 (phiMap hX hY Δ t₀)‖ = ‖(a - b).1 t₀‖ := by
        change ‖(homogCircleExt Δ a).1 (phiMap hX hY Δ t₀) -
            (homogCircleExt Δ b).1 (phiMap hX hY Δ t₀)‖ = ‖a.1 t₀ - b.1 t₀‖
        have ha_ev := homogCircleExt_eval_phiMap hX hY Δ hX₀ ht₀ a
        have hb_ev := homogCircleExt_eval_phiMap hX hY Δ hX₀ ht₀ b
        rcases sigmaMap_circle_dichotomy hX hY Δ hX₀ ht₀ with hp | hm
        · have hmem : t₀ ∈ plusOrbitSlice hX hY Δ hX₀ :=
            (mem_plusOrbitSlice_iff hX hY Δ hX₀).mpr ⟨ht₀, hp⟩
          rw [ha_ev.1 hmem, hb_ev.1 hmem, ← mul_sub, norm_mul, Circle.norm_coe, one_mul]
        · have hmem : t₀ ∈ minusOrbitSlice hX hY Δ hX₀ :=
            (mem_minusOrbitSlice_iff hX hY Δ hX₀).mpr ⟨ht₀, hm⟩
          rw [ha_ev.2 hmem, hb_ev.2 hmem, ← mul_sub, ← star_sub, norm_mul, Circle.norm_coe,
            one_mul, norm_star]
      refine le_antisymm ?_ ?_
      · refine norm_le_of_isMaximalNonOverlapping hY₀ (norm_nonneg _) ?_
        rintro _ ⟨t₀, ht₀, rfl⟩; rw [hpt_eq t₀ ht₀]; exact norm_apply_le (a - b) t₀
      · refine norm_le_of_isMaximalNonOverlapping hX₀ (norm_nonneg _) fun t₀ ht₀ ↦ ?_
        rw [← hpt_eq t₀ ht₀]; exact norm_apply_le _ _
    let invExt : C0T Y → C0T X := homogCircleExt Δ.symm
    have hinv_left (a : C0T X) : invExt (homogCircleExt Δ a) = a := by
      by_cases ha0 : a = 0
      · rw [ha0, homogCircleExt_zero]; exact homogCircleExt_zero Δ.symm
      · have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
        let a_sph : Metric.sphere (0 : C0T X) 1 :=
          ⟨(‖a‖⁻¹ : ℝ) • a, mem_sphere_zero_iff_norm.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
              inv_mul_cancel₀ hpos.ne'])⟩
        have hy_eq : homogCircleExt Δ a = ‖a‖ • (Δ a_sph : C0T Y) :=
          homogCircleExt_of_eq Δ ha0 a_sph rfl
        have hy_norm : ‖homogCircleExt Δ a‖ = ‖a‖ := by
          rw [hy_eq, norm_smul, Real.norm_of_nonneg hpos.le,
            mem_sphere_zero_iff_norm.mp (Δ a_sph).2, mul_one]
        have hy0 : homogCircleExt Δ a ≠ 0 := fun h ↦ by
          rw [h, norm_zero] at hy_norm; linarith
        change homogCircleExt Δ.symm (homogCircleExt Δ a) = a
        rw [homogCircleExt_of_eq Δ.symm hy0 (Δ a_sph) (by
            rw [hy_norm, hy_eq, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]),
          IsometryEquiv.symm_apply_apply, hy_norm]
        dsimp [a_sph]; rw [smul_smul]
        change (‖a‖ * ‖a‖⁻¹) • a = a
        rw [mul_inv_cancel₀ hpos.ne', one_smul]
    have hinv_right (b : C0T Y) : homogCircleExt Δ (invExt b) = b := by
      by_cases hb0 : b = 0
      · have hi0 : invExt 0 = 0 := homogCircleExt_zero Δ.symm
        rw [hb0, hi0, homogCircleExt_zero]
      · have hpos : 0 < ‖b‖ := norm_pos_iff.mpr hb0
        let b_sph : Metric.sphere (0 : C0T Y) 1 :=
          ⟨(‖b‖⁻¹ : ℝ) • b, mem_sphere_zero_iff_norm.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
              inv_mul_cancel₀ hpos.ne'])⟩
        have hx_eq : invExt b = ‖b‖ • (Δ.symm b_sph : C0T X) :=
          homogCircleExt_of_eq Δ.symm hb0 b_sph rfl
        have hx_norm : ‖invExt b‖ = ‖b‖ := by
          rw [hx_eq, norm_smul, Real.norm_of_nonneg hpos.le,
            mem_sphere_zero_iff_norm.mp (Δ.symm b_sph).2, mul_one]
        have hx0 : invExt b ≠ 0 := fun h ↦ by rw [h, norm_zero] at hx_norm; linarith
        rw [homogCircleExt_of_eq Δ hx0 (Δ.symm b_sph) (by
            rw [hx_norm, hx_eq, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]),
          IsometryEquiv.apply_symm_apply, hx_norm]
        dsimp [b_sph]; rw [smul_smul]
        change (‖b‖ * ‖b‖⁻¹) • b = b
        rw [mul_inv_cancel₀ hpos.ne', one_smul]
    let iso : C0T X ≃ᵢ C0T Y :=
      { toFun := homogCircleExt Δ, invFun := invExt
        left_inv := hinv_left, right_inv := hinv_right
        isometry_toFun := isometry_iff_dist_eq.mpr hhom_dist }
    exact iso.toRealLinearIsometryEquivOfMapZero (homogCircleExt_zero Δ)

/-- `abelianJBTriple_tingleyExtension` agrees with `Δ` on the unit sphere `S(C₀ᵀ(X))`. -/
@[simp]
theorem abelianJBTriple_tingleyExtension_apply_sphere {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1))
    (a : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1)) :
    let _ := hX.mulActionCircle
    (abelianJBTriple_tingleyExtension hX hY Δ) a.1 = (Δ a).1 := by
  classical
  let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
  have hX_ne : ¬IsEmpty X := fun hX_empty ↦ by
    have h0 : ((a : C0T X) : C₀(X, ℂ)) = 0 := by ext t; exact False.elim (hX_empty.false t)
    have hn : ‖(a : C0T X)‖ = 0 := by change ‖((a : C0T X) : C₀(X, ℂ))‖ = 0; rw [h0, norm_zero]
    have h1 : (1 : ℝ) = 0 := (mem_sphere_zero_iff_norm.mp a.2).symm.trans hn
    exact one_ne_zero h1
  unfold abelianJBTriple_tingleyExtension
  rw [dite_eq_right hX_ne]
  dsimp only [IsometryEquiv.coe_toRealLinearIsometryEquivOfMapZero]
  change homogCircleExt Δ a.1 = (Δ a).1
  have ha_norm : ‖(a : C0T X)‖ = 1 := mem_sphere_zero_iff_norm.mp a.2
  have ha0 : (a : C0T X) ≠ 0 := fun h ↦ by rw [h, norm_zero] at ha_norm; linarith
  rw [homogCircleExt_of_eq Δ ha0 a (by simp [ha_norm]), ha_norm, one_smul]

/-- **Tingley's theorem for commutative JB*-triples**
(`Theorem \ref{t Tingleys problem for commutative JBstar triples}`): every surjective isometry
`Δ : S(C₀ᵀ(X)) ≃ᵢ S(C₀ᵀ(Y))` between principal `𝕋`-bundles extends to a surjective real-linear
isometry `T : C₀ᵀ(X) ≃ₗᵢ[ℝ] C₀ᵀ(Y)`. Moreover, there exist a `𝕋`-invariant clopen subset `D ⊆ X`
and a homeomorphism `φ : Y ≃ₜ X` (`𝕋`-equivariant on `φ⁻¹(D)` and conjugate-`𝕋`-equivariant on
`Y \ φ⁻¹(D)`) such that `Δ(a)(s) = a(φ s)` on `φ⁻¹(D)` and `Δ(a)(s) = star (a(φ s))` off
`φ⁻¹(D)`, with `T` complex-linear on `C₀ᵀ(D)` and conjugate-linear on `C₀ᵀ(X \ D)`. -/
theorem thm_tingley_commutative_JBTriples {X : Set E₁} (hX : IsPrincipalCircleBundle X)
    {Y : Set E₂} (hY : IsPrincipalCircleBundle Y)
    (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
      (let _ := hY.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule Y) 1)) :
    let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
    ∃ T : circleZeroAtInftySubmodule X ≃ₗᵢ[ℝ] circleZeroAtInftySubmodule Y,
      (∀ a : Metric.sphere (0 : circleZeroAtInftySubmodule X) 1, T a.1 = (Δ a).1) ∧
      ∃ (D : Set X) (φ : Y ≃ₜ X), IsClopen D ∧ (∀ (lam : Circle) {t : X}, t ∈ D → lam • t ∈ D) ∧
        IsClopen (φ ⁻¹' D) ∧ (∀ (lam : Circle) {s : Y}, s ∈ φ ⁻¹' D → lam • s ∈ φ ⁻¹' D) ∧
        (∀ s ∈ φ ⁻¹' D, ∀ lam : Circle, φ (lam • s) = lam • φ s) ∧
        (∀ s ∉ φ ⁻¹' D, ∀ lam : Circle, φ (lam • s) = lam⁻¹ • φ s) ∧
        (∀ a : Metric.sphere (0 : circleZeroAtInftySubmodule X) 1, ∀ s ∈ φ ⁻¹' D,
          ((Δ a : circleZeroAtInftySubmodule Y) : C₀(Y, ℂ)) s =
            ((a : circleZeroAtInftySubmodule X) : C₀(X, ℂ)) (φ s)) ∧
        (∀ a : Metric.sphere (0 : circleZeroAtInftySubmodule X) 1, ∀ s ∉ φ ⁻¹' D,
          ((Δ a : circleZeroAtInftySubmodule Y) : C₀(Y, ℂ)) s =
            star (((a : circleZeroAtInftySubmodule X) : C₀(X, ℂ)) (φ s))) ∧
        (∀ a : circleZeroAtInftySubmodule X, (∀ t ∉ D, (a : C₀(X, ℂ)) t = 0) →
          ∀ c : ℂ, T (c • a) = c • T a) ∧
        (∀ a : circleZeroAtInftySubmodule X, (∀ t ∈ D, (a : C₀(X, ℂ)) t = 0) →
          ∀ c : ℂ, T (c • a) = star c • T a) := by
  let _ := hX.mulActionCircle; let _ := hY.mulActionCircle
  let T := abelianJBTriple_tingleyExtension hX hY Δ
  have hText : ∀ a : Metric.sphere (0 : C0T X) 1, T a.1 = (Δ a).1 :=
    abelianJBTriple_tingleyExtension_apply_sphere hX hY Δ
  obtain ⟨D, φ, hD_clopen, hD_inv, hpreD_clopen, hpreD_inv, hφ_lin, hφ_conj,
      hT_lin, hT_conj, -⟩ :=
    surjective_realLinearIsometryEquiv_circleZeroAtInfty hX hY T
  refine ⟨T, hText, D, φ, hD_clopen, hD_inv, hpreD_clopen, hpreD_inv, hφ_lin, hφ_conj, ?_, ?_,
    ?_, ?_⟩
  · intro a s hs; rw [← hText a]; exact hT_lin a.1 s hs
  · intro a s hs; rw [← hText a]; exact hT_conj a.1 s hs
  · intro a ha c; ext s; change (T (c • a)).1 s = c * (T a).1 s
    by_cases hs : s ∈ φ ⁻¹' D
    · rw [hT_lin (c • a) s hs, hT_lin a s hs]; rfl
    · rw [hT_conj (c • a) s hs, hT_conj a s hs]
      change star (c * a.1 (φ s)) = c * star (a.1 (φ s))
      rw [ha (φ s) hs, mul_zero, star_zero, mul_zero]
  · intro a ha c; ext s; change (T (c • a)).1 s = star c * (T a).1 s
    by_cases hs : s ∈ φ ⁻¹' D
    · rw [hT_lin (c • a) s hs, hT_lin a s hs]
      change c * a.1 (φ s) = star c * a.1 (φ s)
      rw [ha (φ s) hs, mul_zero, mul_zero]
    · rw [hT_conj (c • a) s hs, hT_conj a s hs]
      change star (c * a.1 (φ s)) = star c * star (a.1 (φ s))
      rw [star_mul, mul_comm]

/-- Counterexample showing that the homeomorphism `φ : Y ≃ₜ X` induced by a surjective sphere
isometry `Δ : S(C₀ᵀ(X)) ≃ᵢ S(C₀ᵀ(Y))` in `thm_tingley_commutative_JBTriples` need not be
globally `𝕋`-equivariant (`φ (λ • s) = λ • φ s`), as claimed in `main.tex:1268`: on
`X = Y = Circle ⊆ ℂ`, `Δ(a)(s) = star (a (star s))` has `φ(s) = star s`. -/
theorem not_circleEquivariant_global_tingley_counterexample :
    ∃ (X : Set ℂ) (hX : IsPrincipalCircleBundle X)
      (Δ : (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1) ≃ᵢ
        (let _ := hX.mulActionCircle; Metric.sphere (0 : circleZeroAtInftySubmodule X) 1)),
      let _ := hX.mulActionCircle
      ∀ (D : Set X) (φ : X ≃ₜ X),
        (∀ a : Metric.sphere (0 : circleZeroAtInftySubmodule X) 1, ∀ s ∈ φ ⁻¹' D,
          ((Δ a : circleZeroAtInftySubmodule X) : C₀(X, ℂ)) s =
            ((a : circleZeroAtInftySubmodule X) : C₀(X, ℂ)) (φ s)) →
        (∀ a : Metric.sphere (0 : circleZeroAtInftySubmodule X) 1, ∀ s ∉ φ ⁻¹' D,
          ((Δ a : circleZeroAtInftySubmodule X) : C₀(X, ℂ)) s =
            star (((a : circleZeroAtInftySubmodule X) : C₀(X, ℂ)) (φ s))) →
        ¬ ∀ (lam : Circle) (s : X), φ (lam • s) = lam • φ s := by
  let X : Set ℂ := Metric.sphere (0 : ℂ) 1
  have hX : IsPrincipalCircleBundle X := isPrincipalCircleBundle_sphere_one
  let _ := hX.mulActionCircle
  have : CompactSpace X := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let conjX : X → X := fun s ↦ ⟨star (s : ℂ), by simp [X]⟩
  have hconj_cont : Continuous conjX := (continuous_star.comp continuous_subtype_val).subtype_mk _
  let mapRaw (a : C0T X) : C0T X := circleZeroAtInfty_ofCompact (fun s ↦ star (a.1 (conjX s)))
    (continuous_star.comp ((map_continuous a.1).comp hconj_cont)) fun lam s ↦ by
      have hcs : conjX (lam • s) = lam⁻¹ • conjX s := by
        ext; change star ((lam : ℂ) * (s : ℂ)) = (lam⁻¹ : ℂ) * star (s : ℂ)
        rw [star_mul, Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv, mul_comm]
      rw [hcs, c0t_smul_apply a, star_mul,
        Circle.coe_inv_eq_conj, Complex.star_def, starRingEnd_self_apply, mul_comm]
  have hinv (a : C0T X) : mapRaw (mapRaw a) = a := by
    ext s; dsimp only [mapRaw]
    rw [circleZeroAtInfty_ofCompact_apply, circleZeroAtInfty_ofCompact_apply]
    have hcc : conjX (conjX s) = s := by ext; simp [conjX]
    rw [hcc, star_star]
  have hnorm_map (a : C0T X) : ‖mapRaw a‖ = ‖a‖ := by
    refine le_antisymm ?_ ?_
    · refine norm_c0t_le (norm_nonneg a) fun s ↦ ?_
      dsimp only [mapRaw]
      rw [circleZeroAtInfty_ofCompact_apply, norm_star]; exact norm_apply_le a _
    · refine norm_c0t_le (norm_nonneg (mapRaw a)) fun s ↦ ?_
      have hss : a.1 s = star ((mapRaw a).1 (conjX s)) := by
        dsimp only [mapRaw]; rw [circleZeroAtInfty_ofCompact_apply, star_star]
        rw [show conjX (conjX s) = s by ext; simp [conjX]]
      change ‖a.1 s‖ ≤ ‖mapRaw a‖; rw [hss, norm_star]; exact norm_apply_le _ _
  have hmap_sub (a b : C0T X) : mapRaw (a - b) = mapRaw a - mapRaw b := by
    ext s; change (mapRaw (a - b)).1 s = (mapRaw a).1 s - (mapRaw b).1 s
    dsimp only [mapRaw]; simp only [circleZeroAtInfty_ofCompact_apply]; exact star_sub _ _
  let Δ : Metric.sphere (0 : C0T X) 1 ≃ᵢ Metric.sphere (0 : C0T X) 1 :=
    { toFun := fun a ↦ ⟨mapRaw a.1, mem_sphere_zero_iff_norm.mpr
        ((hnorm_map a.1).trans (mem_sphere_zero_iff_norm.mp a.2))⟩
      invFun := fun a ↦ ⟨mapRaw a.1, mem_sphere_zero_iff_norm.mpr
        ((hnorm_map a.1).trans (mem_sphere_zero_iff_norm.mp a.2))⟩
      left_inv := fun a ↦ Subtype.ext (hinv a.1)
      right_inv := fun a ↦ Subtype.ext (hinv a.1)
      isometry_toFun := isometry_iff_dist_eq.mpr fun a b ↦ by
        change dist (mapRaw a.1) (mapRaw b.1) = dist a.1 b.1
        rw [dist_eq_norm, dist_eq_norm, ← hmap_sub, hnorm_map] }
  refine ⟨X, hX, Δ, fun D φ hD hDc heq ↦ ?_⟩
  let a₀ : C0T X :=
    circleZeroAtInfty_ofCompact (fun s ↦ (s : ℂ)) continuous_subtype_val fun _ _ ↦ rfl
  have ha₀_norm : ‖a₀‖ = 1 := by
    refine le_antisymm (norm_c0t_le zero_le_one fun s ↦ ?_) ?_
    · dsimp only [a₀]; rw [circleZeroAtInfty_ofCompact_apply]
      exact (mem_sphere_zero_iff_norm.mp s.2).le
    · have h1 : ‖a₀.1 ⟨1, by simp [X]⟩‖ = 1 := by
        dsimp only [a₀]; rw [circleZeroAtInfty_ofCompact_apply]; simp
      exact h1 ▸ norm_apply_le a₀ ⟨1, by simp [X]⟩
  let a₀_sph : Metric.sphere (0 : C0T X) 1 := ⟨a₀, mem_sphere_zero_iff_norm.mpr ha₀_norm⟩
  let Ia₀_sph : Metric.sphere (0 : C0T X) 1 := ⟨Complex.I • a₀, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Complex.norm_I, one_mul, ha₀_norm])⟩
  let s₀ : X := ⟨1, by simp [X]⟩; let s₁ : X := ⟨Complex.I, by simp [X]⟩
  let lamI : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  have hs₁_eq : s₁ = lamI • s₀ := by
    ext; change Complex.I = (lamI : ℂ) * 1; dsimp [lamI]; ring
  have hφs₀ : (φ s₀ : ℂ) = 1 := by
    have hΔ0 : (Δ a₀_sph : C0T X).1 s₀ = 1 := by
      change (mapRaw a₀).1 s₀ = 1; dsimp only [mapRaw, a₀]
      rw [circleZeroAtInfty_ofCompact_apply, circleZeroAtInfty_ofCompact_apply]
      dsimp [s₀, conjX]; simp
    by_cases hs₀D : s₀ ∈ φ ⁻¹' D
    · have h1 := hD a₀_sph s₀ hs₀D; rw [hΔ0] at h1
      simpa [a₀_sph, a₀, circleZeroAtInfty_ofCompact_apply] using h1.symm
    · have h1 := hDc a₀_sph s₀ hs₀D; rw [hΔ0] at h1
      simpa [a₀_sph, a₀, circleZeroAtInfty_ofCompact_apply] using congrArg star h1.symm
  have hφs₁ : (φ s₁ : ℂ) = Complex.I := by
    rw [hs₁_eq, heq lamI s₀]
    change (lamI : ℂ) * (φ s₀ : ℂ) = Complex.I; rw [hφs₀]; dsimp [lamI]; ring
  have hΔ_Ia₀ : (Δ Ia₀_sph : C0T X).1 s₁ = 1 := by
    change (mapRaw (Complex.I • a₀)).1 s₁ = 1; dsimp only [mapRaw]
    rw [circleZeroAtInfty_ofCompact_apply]
    change star (Complex.I * a₀.1 (conjX s₁)) = 1; dsimp only [a₀]
    rw [circleZeroAtInfty_ofCompact_apply]; simp [s₁, conjX]
  by_cases hs₁D : s₁ ∈ φ ⁻¹' D
  · have h1 := hD Ia₀_sph s₁ hs₁D; rw [hΔ_Ia₀] at h1
    change (1 : ℂ) = Complex.I * a₀.1 (φ s₁) at h1; dsimp only [a₀] at h1
    rw [circleZeroAtInfty_ofCompact_apply, hφs₁, Complex.I_mul_I] at h1; norm_num at h1
  · have h1 := hDc Ia₀_sph s₁ hs₁D; rw [hΔ_Ia₀] at h1
    change (1 : ℂ) = star (Complex.I * a₀.1 (φ s₁)) at h1; dsimp only [a₀] at h1
    rw [circleZeroAtInfty_ofCompact_apply, hφs₁, Complex.I_mul_I, star_neg, star_one] at h1
    norm_num at h1

end PointEvaluationsAndExtension

end Papers.arxiv_2110_11120

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordi Penalva, Mathieu Desroches, Antonio
   E. Teruel, Catalina Vich, "Slow passage through a Hopf-like bifurcation in piecewise linear
   systems: application to elliptic bursting", arXiv:2111.12416,
   https://arxiv.org/abs/2111.12416, DOI: https://doi.org/10.1063/5.0101778. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PiecewiseLinear.OrbitalStability
public import Papers.arxiv_2111_12416.ThreeRegions

import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Fast-Subsystem Hopf-Like Bifurcations in the Three-Region System

Formalization of Section 3 Lemma 5 (`\label{lema:l.hopf}`, `\eqref{sys:aux1}`, lines 513–550) of
Penalva, Desroches, Teruel, and Vich (`arXiv:2111.12416v1`) under standard Lean axioms:

1. **Fast-subsystem vector field, flow, and equilibria (`\eqref{eq:odeInit}`)**: defines
   `threeRegionFastField`, `threeRegionFastFlow`, and unique equilibrium `threeRegionFastEq`,
   with exact affine conjugacies (`threeRegionFastFlow_conj_left`,
   `threeRegionFastFlow_conj_right`) to `Dynamics.planarTwoZoneFlow` on `{x < μ}` and `{ρ < x}`.
2. **Lemma 5**: proves equilibrium stability transitions across `z = ρ`
   (when `l > 0`) and `z = μ` (when `l < 0`), non-existence of domain-confined closed orbits on the
   non-bifurcating side, unique primitive `Flow.ClosedOrbit` families with linear amplitude scaling
   and constant period on the bifurcating side, orbital instability in the subcritical regimes
   (`l - m > 0` for `l > 0`; `l + k > 0` for `l < 0`), orbital Lyapunov stability and local
   asymptotic attraction in the supercritical regimes (`l - m < 0` for `l > 0`; `l + k < 0` for
   `l < 0`), and the degenerate balanced center/non-existence cases (`l = m`, `l = -k`).

## Source correspondence & errata

Corresponds to `PDTV.tex` Lemma 5 (`\label{lema:l.hopf}`,
lines 513–550) and `\eqref{sys:aux1}` (lines 523–528). While Lemma 5's statement (lines 516–517)
matches standard criticality terminology (`l - m > 0` / `l + k > 0` subcritical with unstable cycle
for `z < z_c`; `< 0` supercritical with stable cycle for `z > z_c`), lines 542–544 in the prose of
its proof reverse the adjectives `"supercritical"` and `"subcritical"` despite describing the exact
same stability and bifurcation sides. See `README.md#formalization-notes`.
-/

public section

open Filter Function Set
open scoped NNReal Topology

namespace Papers.arxiv_2111_12416

/-! ### Private Euclidean, flow-conjugacy, and balanced-center helpers -/

private theorem euclideanTwo_ext {u v : EuclideanSpace ℝ (Fin 2)}
    (h0 : u.ofLp 0 = v.ofLp 0) (h1 : u.ofLp 1 = v.ofLp 1) : u = v := by
  ext i; fin_cases i; exacts [h0, h1]

private theorem norm_sq_euclideanTwo (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private theorem hasDerivAt_toLp_two {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 ![f s, g s] : EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 ![f', g']) t := by
  have heq : ∀ a b : ℝ, (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) =
      a • PiLp.single 2 0 1 + b • PiLp.single 2 1 1 :=
    fun _ _ ↦ by apply euclideanTwo_ext <;> simp
  simp_rw [heq]; exact (hf.smul_const _).add (hg.smul_const _)

private theorem flow_zsmul_fix {X : Type*} [TopologicalSpace X] {φ : Flow ℝ X} {x : X} {T : ℝ}
    (hT : φ T x = x) (k : ℤ) : φ (k • T) x = x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ _ ih => rw [add_zsmul, one_zsmul, add_comm, Flow.map_add, ih, hT]
  | pred i ih =>
    apply (φ.toHomeomorph T).injective; simp only [Flow.toHomeomorph_apply, ← Flow.map_add, hT]
    rw [show T + (-(i : ℤ) - 1) • T = (-(i : ℤ)) • T by rw [sub_zsmul, one_zsmul]; abel, ih]

private theorem flow_fract_eq {X : Type*} [TopologicalSpace X] {φ : Flow ℝ X} {p : X} {T : ℝ}
    (hT0 : T ≠ 0) (hT : φ T p = p) (t : ℝ) : φ (Int.fract (t / T) * T) p = φ t p := by
  conv_rhs => rw [show t = Int.fract (t / T) * T + (⌊t / T⌋ : ℤ) • T by
    simp only [Int.fract, zsmul_eq_mul, sub_mul, div_mul_cancel₀ _ hT0, sub_add_cancel]]
  rw [Flow.map_add, flow_zsmul_fix hT]

private theorem infDist_translate {E : Type*} [NormedAddCommGroup E]
    (c : E) (S : Set E) (u : E) :
    Metric.infDist (u + c) ((fun w ↦ w + c) '' S) = Metric.infDist u S := by
  by_cases hS : S.Nonempty
  · refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨q, hq, hdist⟩ := (Metric.infDist_lt_iff hS).1 (lt_add_of_pos_right _ hε)
      refine (Metric.infDist_le_dist_of_mem (x := u + c) (s := (fun w ↦ w + c) '' S)
        (y := q + c) ⟨q, hq, rfl⟩).trans_lt ?_
      simpa [dist_add_right] using hdist
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨q', ⟨q, hq, rfl⟩, hdist⟩ :=
        (Metric.infDist_lt_iff (hS.image (· + c))).1 (lt_add_of_pos_right _ hε)
      rw [dist_add_right] at hdist
      exact (Metric.infDist_le_dist_of_mem hq).trans_lt hdist
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    simp [hS]

/-! ### 1. Fast-subsystem vector field, flow, equilibria, and two-zone conjugacies -/

/-- Planar fast-subsystem (`ε = 0`) three-zone PWL Liénard vector field `\eqref{eq:odeInit}`. -/
@[expose] noncomputable def threeRegionFastField (m k ρ μ z : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![threeRegionMap m k ρ μ (w.ofLp 0) - w.ofLp 1, w.ofLp 0 - z]

/-- Definitional expansion of `threeRegionFastField`. -/
theorem threeRegionFastField_def (m k ρ μ z : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    threeRegionFastField m k ρ μ z w =
      WithLp.toLp 2 ![threeRegionMap m k ρ μ (w.ofLp 0) - w.ofLp 1, w.ofLp 0 - z] := rfl

@[simp, grind =] theorem threeRegionFastField_ofLp_zero (m k ρ μ z : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    (threeRegionFastField m k ρ μ z w).ofLp 0 = threeRegionMap m k ρ μ (w.ofLp 0) - w.ofLp 1 := rfl

@[simp, grind =] theorem threeRegionFastField_ofLp_one (m k ρ μ z : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    (threeRegionFastField m k ρ μ z w).ofLp 1 = w.ofLp 0 - z := rfl

/-- Unique fast-subsystem (`ε = 0`) equilibrium `(z, f(z))` of `\eqref{eq:odeInit}`. -/
@[expose] noncomputable def threeRegionFastEq (m k ρ μ z : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![z, threeRegionMap m k ρ μ z]

/-- Definitional expansion of `threeRegionFastEq`. -/
theorem threeRegionFastEq_def (m k ρ μ z : ℝ) :
    threeRegionFastEq m k ρ μ z = WithLp.toLp 2 ![z, threeRegionMap m k ρ μ z] := rfl

@[simp, grind =] theorem threeRegionFastEq_ofLp_zero (m k ρ μ z : ℝ) :
    (threeRegionFastEq m k ρ μ z).ofLp 0 = z := rfl

@[simp, grind =] theorem threeRegionFastEq_ofLp_one (m k ρ μ z : ℝ) :
    (threeRegionFastEq m k ρ μ z).ofLp 1 = threeRegionMap m k ρ μ z := rfl

/-- Characterization of zeros of `threeRegionFastField m k ρ μ z`. -/
theorem threeRegionFastField_eq_zero_iff (m k ρ μ z : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    threeRegionFastField m k ρ μ z w = 0 ↔ w = threeRegionFastEq m k ρ μ z := by
  constructor
  · intro h
    have h0 : (threeRegionFastField m k ρ μ z w).ofLp 0 = 0 := by rw [h]; rfl
    have h1 : (threeRegionFastField m k ρ μ z w).ofLp 1 = 0 := by rw [h]; rfl
    simp only [threeRegionFastField_ofLp_zero, threeRegionFastField_ofLp_one, sub_eq_zero] at h0 h1
    exact euclideanTwo_ext h1 (by rw [← h0, h1]; rfl)
  · rintro rfl; exact euclideanTwo_ext (by simp) (by simp)

/-- Global Lipschitz bound `max |m| |k| + 2` for `threeRegionFastField m k ρ μ z` (`ρ < 0 < μ`). -/
theorem lipschitzWith_threeRegionFastField (m k ρ μ z : ℝ) (hρ : ρ < 0) (hμ : 0 < μ) :
    LipschitzWith (Real.toNNReal (max |m| |k| + 2)) (threeRegionFastField m k ρ μ z) := by
  set M := max |m| |k|; have hM : 0 ≤ M := le_max_of_le_left (abs_nonneg m)
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  set dF := threeRegionFastField m k ρ μ z u - threeRegionFastField m k ρ μ z v
  rw [Real.coe_toNNReal _ (by linarith), dist_eq_norm, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sq_euclideanTwo, ← sq_abs (dF.ofLp 0),
    ← sq_abs (dF.ofLp 1)]
  have hf : |threeRegionMap m k ρ μ (u.ofLp 0) - threeRegionMap m k ρ μ (v.ofLp 0)| ≤
      M * ‖u - v‖ := by
    have h1 := (lipschitzWith_threeRegionMap (m := m) (k := k) hρ hμ).dist_le_mul
      (u.ofLp 0) (v.ofLp 0)
    rw [Real.coe_toNNReal _ hM, Real.dist_eq, Real.dist_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (u - v) 0) hM)
  have hc0 : |dF.ofLp 0| ≤ (M + 1) * ‖u - v‖ := by
    simpa [dF, sub_sub_sub_comm] using
      ((abs_sub _ _).trans (add_le_add hf (PiLp.norm_apply_le (u - v) 1))).trans_eq (by ring)
  have hc1 : |dF.ofLp 1| ≤ ‖u - v‖ := by simpa [dF] using PiLp.norm_apply_le (u - v) 0
  linarith [pow_le_pow_left₀ (abs_nonneg _) hc0 2, pow_le_pow_left₀ (abs_nonneg _) hc1 2,
    mul_nonneg hM (sq_nonneg ‖u - v‖), sq_nonneg ‖u - v‖]

/-- Global planar flow on `EuclideanSpace ℝ (Fin 2)` generated by `threeRegionFastField`. -/
@[expose] noncomputable def threeRegionFastFlow (m k ρ μ z : ℝ) (hρ : ρ < 0) (hμ : 0 < μ) :
    Flow ℝ (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.flowOfLipschitz (threeRegionFastField m k ρ μ z)
    (lipschitzWith_threeRegionFastField m k ρ μ z hρ hμ)

/-- Definitional expansion of `threeRegionFastFlow`. -/
theorem threeRegionFastFlow_def (m k ρ μ z : ℝ) (hρ : ρ < 0) (hμ : 0 < μ) :
    threeRegionFastFlow m k ρ μ z hρ hμ =
      TauCeti.flowOfLipschitz (threeRegionFastField m k ρ μ z)
        (lipschitzWith_threeRegionFastField m k ρ μ z hρ hμ) := rfl

/-- Differential equation satisfied everywhere by `threeRegionFastFlow`. -/
theorem hasDerivAt_threeRegionFastFlow (m k ρ μ z : ℝ) (hρ : ρ < 0) (hμ : 0 < μ)
    (w : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun s ↦ threeRegionFastFlow m k ρ μ z hρ hμ s w)
      (threeRegionFastField m k ρ μ z (threeRegionFastFlow m k ρ μ z hρ hμ t w)) t :=
  TauCeti.hasDerivAt_flowOfLipschitz (lipschitzWith_threeRegionFastField m k ρ μ z hρ hμ) w t

/-- Global uniqueness of integral curves of `threeRegionFastField` against `threeRegionFastFlow`. -/
theorem eq_threeRegionFastFlow {m k ρ μ z : ℝ} (hρ : ρ < 0) (hμ : 0 < μ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ∀ t, HasDerivAt γ (threeRegionFastField m k ρ μ z (γ t)) t) (t : ℝ) :
    γ t = threeRegionFastFlow m k ρ μ z hρ hμ t (γ 0) :=
  TauCeti.eq_flowOfLipschitz (lipschitzWith_threeRegionFastField m k ρ μ z hρ hμ) hγ t

private theorem threeRegionFastFlow_conj_shift {m k ρ μ z t tL tR x₀ y₀ : ℝ}
    (hρ : ρ < 0) (hμ : 0 < μ) {Z : Set (EuclideanSpace ℝ (Fin 2))}
    (hzone : ∀ u ∈ Z, threeRegionMap m k ρ μ (u.ofLp 0) - u.ofLp 1 =
      Dynamics.planarTwoZoneSlope tL tR (u.ofLp 0 - x₀) - (u.ofLp 1 - y₀))
    (w : EuclideanSpace ℝ (Fin 2)) (hmem : ∀ s ∈ uIcc 0 t,
      WithLp.toLp 2 ![(Dynamics.planarTwoZoneFlow tL tR (z - x₀) s w).ofLp 0 + x₀,
        (Dynamics.planarTwoZoneFlow tL tR (z - x₀) s w).ofLp 1 + y₀] ∈ Z) :
    let shift : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun u ↦ WithLp.toLp 2 ![u.ofLp 0 + x₀, u.ofLp 1 + y₀]
    threeRegionFastFlow m k ρ μ z hρ hμ t (shift w) =
      shift (Dynamics.planarTwoZoneFlow tL tR (z - x₀) t w) := by
  intro shift; let γ := fun s ↦ shift (Dynamics.planarTwoZoneFlow tL tR (z - x₀) s w)
  have hwF : EqOn (fun u : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2
      ![Dynamics.planarTwoZoneSlope tL tR (u.ofLp 0 - x₀) - (u.ofLp 1 - y₀), u.ofLp 0 - z])
      (threeRegionFastField m k ρ μ z) Z := fun u hu ↦
    euclideanTwo_ext (by simp [threeRegionFastField, (hzone u hu).symm])
      (by simp [threeRegionFastField])
  have hγd : ∀ s ∈ uIcc 0 t, HasDerivAt γ (WithLp.toLp 2 ![Dynamics.planarTwoZoneSlope tL tR
      ((γ s).ofLp 0 - x₀) - ((γ s).ofLp 1 - y₀), (γ s).ofLp 0 - z]) s := fun s _ ↦
    have hd2 := Dynamics.hasDerivAt_planarTwoZoneFlow tL tR (z - x₀) w s
    let pr (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i
    hasDerivAt_toLp_two
      ((((pr 0).hasFDerivAt.comp_hasDerivAt s hd2).add_const x₀).congr_deriv
        (by simp [pr, γ, shift]))
      ((((pr 1).hasFDerivAt.comp_hasDerivAt s hd2).add_const y₀).congr_deriv
        (by simp [pr, γ, shift]; ring))
  simpa [threeRegionFastFlow_def, show γ 0 = shift w by simp [γ, Flow.map_zero_apply]] using
    (Dynamics.eq_flowOfLipschitz_apply_of_hasDerivAt_of_mem_zone
      (lipschitzWith_threeRegionFastField m k ρ μ z hρ hμ) hwF hγd hmem).symm

/-- Affine shift `(x̂, ŷ) ↦ (x̂ + ρ, ŷ - m * ρ)` conjugating
`Dynamics.planarTwoZoneFlow (-m) l (z - ρ)` to `threeRegionFastFlow m k ρ μ z` on `{x < μ}`. -/
theorem threeRegionFastFlow_conj_left {m k ρ μ z t : ℝ} (hρ : ρ < 0) (hμ : 0 < μ)
    (w : EuclideanSpace ℝ (Fin 2))
    (hmem : ∀ s ∈ uIcc 0 t,
      (Dynamics.planarTwoZoneFlow (-m) (threeRegionSlope m k ρ μ) (z - ρ) s w).ofLp 0 + ρ < μ) :
    let l := threeRegionSlope m k ρ μ
    let shiftL : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun u ↦ WithLp.toLp 2 ![u.ofLp 0 + ρ, u.ofLp 1 - m * ρ]
    threeRegionFastFlow m k ρ μ z hρ hμ t (shiftL w) =
      shiftL (Dynamics.planarTwoZoneFlow (-m) l (z - ρ) t w) := by
  intro l shiftL
  simpa [shiftL, sub_eq_add_neg] using threeRegionFastFlow_conj_shift (m := m) (k := k)
    (tL := -m) (tR := l) (x₀ := ρ) (y₀ := -m * ρ) hρ hμ (Z := { u | u.ofLp 0 < μ })
    (fun u hu ↦ by
      rcases le_or_gt (u.ofLp 0) ρ with hx | hx
      · rw [threeRegionMap_of_le_left (hρ.trans hμ) hx,
          Dynamics.planarTwoZoneSlope_of_nonpos (sub_nonpos.2 hx)]; ring
      · rw [threeRegionMap_of_mem_Icc (hρ.trans hμ) ⟨hx.le, hu.le⟩,
          Dynamics.planarTwoZoneSlope_of_nonneg (sub_nonneg.2 hx.le)]
        linear_combination threeRegionSlope_mul_left_add_intercept (m := m) (k := k) (hρ.trans hμ))
    w hmem

/-- Affine shift `(x̂, ŷ) ↦ (x̂ + μ, ŷ + k * μ)` conjugating
`Dynamics.planarTwoZoneFlow l k (z - μ)` to `threeRegionFastFlow m k ρ μ z` on `{ρ < x}`. -/
theorem threeRegionFastFlow_conj_right {m k ρ μ z t : ℝ} (hρ : ρ < 0) (hμ : 0 < μ)
    (w : EuclideanSpace ℝ (Fin 2))
    (hmem : ∀ s ∈ uIcc 0 t,
      ρ < (Dynamics.planarTwoZoneFlow (threeRegionSlope m k ρ μ) k (z - μ) s w).ofLp 0 + μ) :
    let l := threeRegionSlope m k ρ μ
    let shiftR : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun u ↦ WithLp.toLp 2 ![u.ofLp 0 + μ, u.ofLp 1 + k * μ]
    threeRegionFastFlow m k ρ μ z hρ hμ t (shiftR w) =
      shiftR (Dynamics.planarTwoZoneFlow l k (z - μ) t w) := by
  intro l shiftR
  exact threeRegionFastFlow_conj_shift (m := m) (k := k)
    (tL := l) (tR := k) (x₀ := μ) (y₀ := k * μ) hρ hμ (Z := { u | ρ < u.ofLp 0 })
    (fun u hu ↦ by
      rcases le_or_gt (u.ofLp 0) μ with hx | hx
      · rw [threeRegionMap_of_mem_Icc (hρ.trans hμ) ⟨hu.le, hx⟩,
          Dynamics.planarTwoZoneSlope_of_nonpos (sub_nonpos.2 hx)]
        linear_combination threeRegionSlope_mul_right_add_intercept (m := m) (k := k) (hρ.trans hμ)
      · rw [threeRegionMap_of_ge_right (hρ.trans hμ) hx.le,
          Dynamics.planarTwoZoneSlope_of_nonneg (sub_nonneg.2 hx.le)]; ring) w hmem

/-! ### 2. Balanced center (`tL + tR = 0`) periodic exclusion & norm growth -/

private theorem planarFocusSol_endpoint_of_Ioo {t σ τ : ℝ} {w : EuclideanSpace ℝ (Fin 2)}
    (hτ : 0 < τ) {S : Set ℝ} (hS : IsClosed S) (h0 : w.ofLp 0 ∈ S)
    (hIoo : ∀ u ∈ Ioo 0 τ, (Dynamics.planarFocusSol t σ u w).ofLp 0 ∈ S) :
    ∀ r ∈ uIcc 0 τ, (Dynamics.planarFocusSol t σ r w).ofLp 0 ∈ S := by
  rw [uIcc_of_le hτ.le]; intro r hr
  rcases hr.1.eq_or_lt with rfl | hr0; · simpa [Dynamics.planarFocusSol_zero] using h0
  rcases hr.2.eq_or_lt with rfl | hrτ
  · exact (hS.preimage (by simp only [Dynamics.planarFocusSol_ofLp_zero]; fun_prop))
      |>.closure_subset_iff.2 hIoo (by rw [closure_Ioo hτ.ne]; exact ⟨hτ.le, le_rfl⟩)
  · exact hIoo r ⟨hr0, hrτ⟩

private theorem focusQuadForm_balanced_scaled {t τ z₀ y₁ y₂ : ℝ} (hz₀ : z₀ ≠ 0) (ht : |t| < 2)
    (hsol : Dynamics.planarFocusSol t 1 τ (WithLp.toLp 2 ![0, y₁ / z₀]) =
      WithLp.toLp 2 ![0, y₂ / z₀]) :
    z₀ ^ 2 - t * z₀ * y₂ + y₂ ^ 2 = Real.exp (t * τ) * (z₀ ^ 2 - t * z₀ * y₁ + y₁ ^ 2) := by
  have hQ := congrArg (z₀ ^ 2 * ·)
    (Dynamics.focusQuadForm_planarFocusSol ht 1 τ (WithLp.toLp 2 ![0, y₁ / z₀]))
  rw [hsol, Dynamics.focusQuadForm_def, Dynamics.focusQuadForm_def] at hQ
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hQ
  field_simp [hz₀] at hQ; linear_combination hQ

private theorem balanced_flow_conj_step {m z₀ : ℝ} (hz₀ : 0 < z₀)
    (w₀ : EuclideanSpace ℝ (Fin 2)) (t y u : ℝ)
    (hpt : Dynamics.planarTwoZoneFlow (-m) m z₀ t w₀ = WithLp.toLp 2 ![0, y]) :
    Dynamics.planarTwoZoneFlow (-m) m z₀ (t + u) w₀ =
      z₀ • Dynamics.planarTwoZoneFlow (-m) m 1 u (WithLp.toLp 2 ![0, y / z₀]) := by
  have hsm := Dynamics.planarTwoZoneFlow_smul hz₀ (-m) m 1 u (WithLp.toLp 2 ![0, y / z₀])
  rw [mul_one, show z₀ • (WithLp.toLp 2 ![0, y / z₀] : EuclideanSpace ℝ (Fin 2)) =
    WithLp.toLp 2 ![0, y] by apply euclideanTwo_ext <;> simp [mul_div_cancel₀ y hz₀.ne']] at hsm
  rw [add_comm t u, Flow.map_add, hpt, hsm]

private theorem balanced_right_half_step {m z₀ : ℝ} (hm0 : 0 < m) (hm2 : m < 2) (hz₀ : 0 < z₀)
    (w₀ : EuclideanSpace ℝ (Fin 2)) (t y₁ : ℝ) (hy₁ : 0 < y₁)
    (hpt : Dynamics.planarTwoZoneFlow (-m) m z₀ t w₀ = WithLp.toLp 2 ![0, -y₁]) :
    ∃ τ > Real.pi / Dynamics.focusFreq m, ∃ y' > 0,
      Dynamics.planarTwoZoneFlow (-m) m z₀ (t + τ) w₀ = WithLp.toLp 2 ![0, y'] ∧
      z₀ ^ 2 - m * z₀ * y' + y' ^ 2 = Real.exp (m * τ) * (z₀ ^ 2 + m * z₀ * y₁ + y₁ ^ 2) ∧
      ∀ v ∈ Ioo 0 τ, 0 < (Dynamics.planarTwoZoneFlow (-m) m z₀ (t + v) w₀).ofLp 0 := by
  have hm_abs : |m| < 2 := abs_lt.2 ⟨by linarith, hm2⟩
  obtain ⟨τ, hτ_mem, hτ_eq⟩ :=
    Dynamics.exists_hopfLikeRightEntry_eq (tR := m) (y₁ := y₁ / z₀) hm0 hm2
  have he : 0 < Dynamics.hopfLikeRightEntry m τ := hτ_eq ▸ div_pos hy₁ hz₀
  have hret1 := hτ_eq ▸
    Dynamics.planarTwoZoneFlow_one_half_return_right (tL := -m) hm0 hm2 hτ_mem he
  have hτ_pos : 0 < τ := (div_pos Real.pi_pos (Dynamics.focusFreq_pos hm_abs)).trans hτ_mem.1
  have hIcc_pos : ∀ r ∈ uIcc 0 τ,
      (Dynamics.planarFocusSol m 1 r (WithLp.toLp 2 ![0, -(y₁ / z₀)])).ofLp 0 ∈ Ici 0 :=
    hτ_eq ▸ planarFocusSol_endpoint_of_Ioo hτ_pos isClosed_Ici (by simp) fun u hu ↦
      (Dynamics.planarFocusSol_one_hopfLikeRightEntry_ofLp_zero_pos hm0 hm2 hτ_mem he hu).le
  set y' := z₀ * Dynamics.hopfLikeRightExit m τ
  refine ⟨τ, hτ_mem.1, y', mul_pos hz₀ (Dynamics.hopfLikeRightExit_pos hm0 hm2 hτ_mem),
    by rw [balanced_flow_conj_step hz₀ w₀ t (-y₁) τ hpt, neg_div, hret1]
       exact euclideanTwo_ext (by simp) (by simp [y']),
    by linarith [focusQuadForm_balanced_scaled hz₀.ne' hm_abs (y₁ := -y₁) (y₂ := y') <| by
        rw [neg_div, mul_div_cancel_left₀ _ hz₀.ne', ← hret1,
          Dynamics.planarTwoZoneFlow_eq_planarFocusSol_right_of_sol_mem hm_abs hIcc_pos]],
    fun v hv ↦ ?_⟩
  rw [balanced_flow_conj_step hz₀ w₀ t (-y₁) v hpt, neg_div, PiLp.smul_apply, smul_eq_mul,
    Dynamics.planarTwoZoneFlow_eq_planarFocusSol_right_of_sol_mem hm_abs (uIcc_of_le hv.1.le ▸
      fun q hq ↦ hIcc_pos q (uIcc_of_le hτ_pos.le ▸ ⟨hq.1, hq.2.trans hv.2.le⟩))]
  exact mul_pos hz₀ (hτ_eq ▸
    Dynamics.planarFocusSol_one_hopfLikeRightEntry_ofLp_zero_pos hm0 hm2 hτ_mem he hv)

private theorem balanced_pos_half_step {m z₀ : ℝ} (hm0 : 0 < m) (hm2 : m < 2) (hz₀ : 0 < z₀)
    (w₀ : EuclideanSpace ℝ (Fin 2)) (t y : ℝ) (hy : 0 < y)
    (hpt : Dynamics.planarTwoZoneFlow (-m) m z₀ t w₀ = WithLp.toLp 2 ![0, y]) :
    ∃ t' > t + Real.pi / Dynamics.focusFreq m, ∃ y' > y,
      Dynamics.planarTwoZoneFlow (-m) m z₀ t' w₀ = WithLp.toLp 2 ![0, y'] ∧
      ∀ u ∈ Ioo 0 (t' - t), (Dynamics.planarTwoZoneFlow (-m) m z₀ (t + u) w₀).ofLp 0 ≠ 0 ∨
        (Dynamics.planarTwoZoneFlow (-m) m z₀ (t + u) w₀).ofLp 1 ≤ 0 := by
  have hm_abs : |m| < 2 := abs_lt.2 ⟨by linarith, hm2⟩
  have hnm_abs : |-m| < 2 := by rwa [abs_neg]
  have hfreq_neg : Real.pi / Dynamics.focusFreq m = Real.pi / Dynamics.focusFreq (-m) := by
    simp [Dynamics.focusFreq_def]
  obtain ⟨s, hs_mem, hs_eq⟩ : ∃ s ∈ Ioo 0 (Real.pi / Dynamics.focusFreq (-m)),
      Dynamics.hopfLikeLeftEntry (-m) s = y / z₀ := by
    obtain ⟨sa, hsa_lt, hsa_mem⟩ := ((tendsto_order.1
      (Dynamics.tendsto_hopfLikeLeftEntry_nhdsGT_zero (by linarith) (neg_lt_zero.2 hm0))).2
      (y / z₀) (div_pos hy hz₀) |>.and
      (Ioo_mem_nhdsGT (hfreq_neg ▸ div_pos Real.pi_pos (Dynamics.focusFreq_pos hm_abs)))).exists
    obtain ⟨sb, _, hsb_mem⟩ := ((tendsto_atTop.1 (Dynamics.tendsto_hopfLikeLeftEntry_nhdsLT_pi
      (by linarith) (neg_lt_zero.2 hm0)) (y / z₀ + 1)).and (Ioo_mem_nhdsLT hsa_mem.2)).exists
    obtain ⟨s, hs_cc, hs_eq⟩ := intermediate_value_Icc hsb_mem.1.le
      ((Dynamics.continuousOn_hopfLikeLeftEntry hnm_abs).mono
        fun _ hr ↦ ⟨hsa_mem.1.trans_le hr.1, hr.2.trans_lt hsb_mem.2⟩) ⟨hsa_lt.le, by linarith⟩
    exact ⟨s, ⟨hsa_mem.1.trans_le hs_cc.1, hs_cc.2.trans_lt hsb_mem.2⟩, hs_eq⟩
  have hretL1 := hs_eq ▸ Dynamics.planarTwoZoneFlow_one_half_return_left
    (tR := m) (by linarith) (neg_lt_zero.2 hm0) hs_mem
  set yMid := z₀ * Dynamics.hopfLikeLeftExit (-m) s
  have hyMid_pos : 0 < yMid :=
    mul_pos hz₀ (Dynamics.hopfLikeLeftExit_pos (by linarith) (neg_lt_zero.2 hm0) hs_mem)
  have hptMid : Dynamics.planarTwoZoneFlow (-m) m z₀ (t + s) w₀ = WithLp.toLp 2 ![0, -yMid] := by
    rw [balanced_flow_conj_step hz₀ w₀ t y s hpt, hretL1]
    exact euclideanTwo_ext (by simp) (by simp [yMid])
  have hIccL := hs_eq ▸ planarFocusSol_endpoint_of_Ioo hs_mem.1 isClosed_Iic (by simp) fun u hu ↦
    (Dynamics.planarFocusSol_one_hopfLikeLeftEntry_ofLp_zero_neg
      (by linarith) (neg_lt_zero.2 hm0) hs_mem hu).le
  have hQL_scaled := focusQuadForm_balanced_scaled hz₀.ne' hnm_abs (y₁ := y) (y₂ := -yMid) <| by
    rw [neg_div, mul_div_cancel_left₀ _ hz₀.ne', ← hretL1,
      Dynamics.planarTwoZoneFlow_eq_planarFocusSol_left_of_sol_mem hnm_abs hIccL]
  obtain ⟨τ, hτ_gt, y', hy'_pos, hptEnd, hQR_scaled, hposR⟩ :=
    balanced_right_half_step hm0 hm2 hz₀ w₀ (t + s) yMid hyMid_pos hptMid
  have hΦ_gt : z₀ ^ 2 + m * z₀ * y + y ^ 2 < z₀ ^ 2 + m * z₀ * y' + y' ^ 2 := by
    have h1 := lt_mul_of_one_lt_left (by positivity : 0 < z₀ ^ 2 + m * z₀ * y + y ^ 2) <|
      (Real.exp_add (m * τ) (-m * s)).symm ▸
        Real.one_lt_exp_iff.2 (by nlinarith [hfreq_neg ▸ hs_mem.2])
    nlinarith [mul_pos (mul_pos hm0 hz₀) hyMid_pos, mul_pos (mul_pos hm0 hz₀) hy'_pos,
      Real.exp_pos (m * τ)]
  refine ⟨t + s + τ, by linarith [hs_mem.1], y',
    by nlinarith [mul_nonneg hm0.le hz₀.le, mul_pos (mul_pos hm0 hz₀) hy'_pos],
    hptEnd, fun u hu ↦ ?_⟩
  rcases lt_trichotomy u s with hus | rfl | hus
  · left; rw [balanced_flow_conj_step hz₀ w₀ t y u hpt, PiLp.smul_apply, smul_eq_mul,
      Dynamics.planarTwoZoneFlow_eq_planarFocusSol_left_of_sol_mem hnm_abs (uIcc_of_le hu.1.le ▸
        fun _ hq ↦ hIccL _ (uIcc_of_le hs_mem.1.le ▸ ⟨hq.1, hq.2.trans hus.le⟩))]
    exact (mul_neg_of_pos_of_neg hz₀ (hs_eq ▸
      Dynamics.planarFocusSol_one_hopfLikeLeftEntry_ofLp_zero_neg
        (by linarith) (neg_lt_zero.2 hm0) hs_mem ⟨hu.1, hus⟩)).ne
  · right; rw [hptMid]; simp [hyMid_pos.le]
  · left; simpa [add_add_sub_cancel] using (hposR (u - s) ⟨sub_pos.2 hus, by linarith [hu.2]⟩).ne'

private theorem last_nonpos_crossing {X Y : ℝ → ℝ} (hXc : Continuous X)
    (hXd : ∀ t, X t = 0 → HasDerivAt X (-Y t) t)
    {a b : ℝ} (hab : a < b) (ha : X a < 0) (hb : 0 < X b) :
    ∃ τ ∈ Ico a b, X τ = 0 ∧ Y τ ≤ 0 ∧ ∀ t ∈ Ioc τ b, 0 < X t := by
  let S : Set ℝ := { t ∈ Icc a b | X t ≤ 0 }; set τ := sSup S
  have hS : BddAbove S := ⟨b, fun _ ht ↦ ht.1.2⟩
  have hτ : τ ∈ S := (isClosed_Icc.inter (isClosed_le hXc continuous_const)).csSup_mem
    ⟨a, ⟨le_rfl, hab.le⟩, ha.le⟩ hS
  have hpos : ∀ t ∈ Ioc τ b, 0 < X t := fun _ ht ↦ by
    by_contra! hle; exact notMem_of_csSup_lt ht.1 hS ⟨⟨hτ.1.1.trans ht.1.le, ht.2⟩, hle⟩
  have hlt : τ < b := hτ.1.2.lt_of_ne fun h ↦ by linarith [h ▸ hτ.2]
  have hXτ : X τ = 0 := le_antisymm hτ.2 <| (isClosed_le continuous_const hXc).closure_subset_iff.2
    (fun _ ht ↦ (hpos _ ht).le) (by rw [closure_Ioc hlt.ne]; exact ⟨le_rfl, hlt.le⟩)
  have hle : 0 ≤ deriv X τ := ge_of_tendsto ((hXd τ hXτ).deriv ▸ (hasDerivAt_iff_tendsto_slope.1
    (hXd τ hXτ)).mono_left (nhdsWithin_mono _ fun _ hx ↦ ne_of_gt hx))
    (by filter_upwards [Ioo_mem_nhdsGT hlt] with t ht; rw [slope_def_field, hXτ, sub_zero]
        exact div_nonneg (hpos t ⟨ht.1, ht.2.le⟩).le (sub_nonneg.2 ht.1.le))
  rw [(hXd τ hXτ).deriv] at hle; exact ⟨τ, ⟨hτ.1.1, hlt⟩, hXτ, by linarith, hpos⟩

private theorem first_nonpos_crossing {X Y : ℝ → ℝ} (hXc : Continuous X)
    (hXd : ∀ t, X t = 0 → HasDerivAt X (-Y t) t)
    {a b : ℝ} (hab : a < b) (ha : 0 < X a) (hb : X b < 0) :
    ∃ τ ∈ Ioc a b, X τ = 0 ∧ 0 ≤ Y τ ∧ ∀ t ∈ Ico a τ, 0 < X t := by
  obtain ⟨τ, hτ_mem, hXτ, hYτ, hpos⟩ := last_nonpos_crossing (X := fun t ↦ X (-t))
    (Y := fun t ↦ -Y (-t)) (hXc.comp continuous_neg)
    (fun t ht ↦ ((hXd (-t) ht).comp (x := t) (hasDerivAt_neg t)).congr_deriv (by simp))
    (neg_lt_neg hab) (by simpa using hb) (by simpa using ha)
  exact ⟨-τ, ⟨by linarith [hτ_mem.2], by linarith [hτ_mem.1]⟩, hXτ, by linarith,
    fun t ht ↦ by simpa using hpos (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩

private theorem isEmpty_closedOrbit_planarTwoZoneFlow_balanced_pos {m z₀ : ℝ}
    (hm0 : 0 < m) (hm2 : m < 2) (hz₀ : 0 < z₀) :
    IsEmpty (Flow.ClosedOrbit (Dynamics.planarTwoZoneFlow (-m) m z₀)) := by
  set T₁ := Real.pi / Dynamics.focusFreq m
  have hT₁_pos : 0 < T₁ :=
    div_pos Real.pi_pos (Dynamics.focusFreq_pos (abs_lt.2 ⟨by linarith, hm2⟩))
  refine ⟨Flow.ClosedOrbit.ind fun p ↦ ?_⟩
  obtain ⟨⟨t₁, ht₁_mem, hx₁⟩, ⟨t₂, ht₂_mem, hx₂⟩⟩ :=
    Dynamics.exists_neg_pos_of_periodicTrajectory_planarTwoZoneFlow
      (by linarith) (neg_lt_zero.2 hm0) hm0 hm2 p
  let φ := Dynamics.planarTwoZoneFlow (-m) m z₀
  let X : ℝ → ℝ := fun t ↦ (φ t p.point).ofLp 0; let Y : ℝ → ℝ := fun t ↦ (φ t p.point).ofLp 1
  let pr0 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hXc : Continuous X := pr0.continuous.comp (φ.continuous continuous_id continuous_const)
  have hXd : ∀ t, X t = 0 → HasDerivAt X (-Y t) t := fun t ht ↦
    (pr0.hasFDerivAt.comp_hasDerivAt t (Dynamics.hasDerivAt_planarTwoZoneFlow
      (-m) m z₀ p.point t)).congr_deriv (by simp [pr0, X, Y, φ, ht])
  set t₂' := if t₁ < t₂ then t₂ else t₂ + p.period
  have ht₁₂ : t₁ < t₂' := by dsimp [t₂']; split_ifs <;> linarith [ht₁_mem.2, ht₂_mem.1]
  have hx₂' : 0 < X t₂' := by
    dsimp [t₂', X]; split_ifs; exacts [hx₂, by rw [Flow.map_add, p.apply_period]; exact hx₂]
  obtain ⟨τ₀, hτ₀_mem, hXτ₀, hYτ₀_nonpos, hIoc_pos⟩ := last_nonpos_crossing hXc hXd ht₁₂ hx₁ hx₂'
  have hstep := fun t y hy hpt ↦ balanced_pos_half_step hm0 hm2 hz₀ p.point t y hy hpt
  have hinit : ∃ q₀ : ℝ × ℝ, 0 < q₀.2 ∧ φ q₀.1 p.point = WithLp.toLp 2 ![0, q₀.2] := by
    rcases hYτ₀_nonpos.eq_or_lt with hY0 | hY_neg
    · set N₁ := ⌊(t₂' - t₁) / p.period⌋₊ + 1; set t₃ := t₁ + (N₁ : ℤ) • p.period
      have ht₂₃ : t₂' < t₃ := by
        dsimp [t₃, N₁]; rw [zsmul_eq_mul]; push_cast
        linarith [(div_lt_iff₀ p.period_pos).1 (Nat.lt_floor_add_one ((t₂' - t₁) / p.period))]
      have hx₃ : X t₃ < 0 := by
        dsimp [X, t₃]; rw [Flow.map_add, flow_zsmul_fix p.apply_period]; exact hx₁
      obtain ⟨τ₁, hτ₁_mem, hXτ₁, hYτ₁_nonneg, hIco_pos⟩ :=
        first_nonpos_crossing hXc hXd ht₂₃ hx₂' hx₃
      rcases hYτ₁_nonneg.eq_or_lt with hY1_zero | hY1_pos
      · exfalso; set T := τ₁ - τ₀; have hT_pos : 0 < T := by linarith [hτ₀_mem.2, hτ₁_mem.1]
        have hperT : φ T (φ τ₀ p.point) = φ τ₀ p.point := by
          rw [← Flow.map_add, sub_add_cancel]
          exact (euclideanTwo_ext (by dsimp [X] at hXτ₀ hXτ₁; rw [hXτ₀, hXτ₁])
            (by dsimp [Y] at hY0 hY1_zero; rw [hY0, hY1_zero])).symm
        let r₁ := τ₀ + Int.fract ((t₁ - τ₀) / T) * T
        have hr₁_mem : r₁ ∈ Ico τ₀ τ₁ :=
          ⟨le_add_of_nonneg_right (mul_nonneg (Int.fract_nonneg _) hT_pos.le), by
            linarith [mul_lt_of_lt_one_left hT_pos (Int.fract_lt_one ((t₁ - τ₀) / T))]⟩
        have hXr₁ : X r₁ = X t₁ := by dsimp [X, r₁]; rw [add_comm τ₀, Flow.map_add,
          flow_fract_eq hT_pos.ne' hperT, ← Flow.map_add, sub_add_cancel]
        rcases le_or_gt r₁ t₂' with hle | hgt
        · rcases hr₁_mem.1.eq_or_lt with h | h
          · linarith [h ▸ hXτ₀]
          · linarith [hIoc_pos r₁ ⟨h, hle⟩]
        · linarith [hIco_pos r₁ ⟨hgt.le, hr₁_mem.2⟩]
      · obtain ⟨t', _, y₁, hy₁_pos, hpt₁, _⟩ := hstep τ₁ (Y τ₁) hY1_pos (euclideanTwo_ext hXτ₁ rfl)
        exact ⟨(t', y₁), hY1_pos.trans hy₁_pos, hpt₁⟩
    · obtain ⟨τ₁, _, y₁, hy₁_pos, hpt₁, _, _⟩ := balanced_right_half_step hm0 hm2 hz₀ p.point
        τ₀ (-Y τ₀) (neg_pos.2 hY_neg) (euclideanTwo_ext hXτ₀ (by simp [Y, φ]))
      exact ⟨(τ₀ + τ₁, y₁), hy₁_pos, hpt₁⟩
  obtain ⟨q₀, hq₀_pos, hq₀_pt⟩ := hinit
  let seq : ℕ → { q : ℝ × ℝ // 0 < q.2 ∧ φ q.1 p.point = WithLp.toLp 2 ![0, q.2] } :=
    Nat.rec ⟨q₀, hq₀_pos, hq₀_pt⟩ fun _ a ↦ let h := hstep a.1.1 a.1.2 a.2.1 a.2.2
      ⟨(h.choose, h.choose_spec.2.choose), a.2.1.trans h.choose_spec.2.choose_spec.1,
        h.choose_spec.2.choose_spec.2.1⟩
  have hseq_mono : StrictMono (fun n : ℕ ↦ (seq n).1.2) := strictMono_nat_of_lt_succ fun n ↦
    (hstep (seq n).1.1 (seq n).1.2 (seq n).2.1 (seq n).2.2).choose_spec.2.choose_spec.1
  let r : ℕ → ℝ := fun n ↦ Int.fract ((seq n).1.1 / p.period) * p.period
  have hr_mem : ∀ n : ℕ, r n ∈ Icc 0 p.period := fun _ ↦ ⟨mul_nonneg (Int.fract_nonneg _)
    p.period_pos.le, mul_le_of_le_one_left p.period_pos.le (Int.fract_lt_one _).le⟩
  have hflow_r : ∀ n : ℕ, φ (r n) p.point = WithLp.toLp 2 ![0, (seq n).1.2] := fun n ↦ by
    rw [flow_fract_eq p.period_pos.ne' p.apply_period]; exact (seq n).2.2
  have hr_sep : ∀ {i j : ℕ}, r i < r j → r i + T₁ ≤ r j := fun {i j} hlt ↦ by
    by_contra! hclose; have hs0 := hstep (seq i).1.1 (seq i).1.2 (seq i).2.1 (seq i).2.2
    have heq_flow : φ ((seq i).1.1 + (r j - r i)) p.point = WithLp.toLp 2 ![0, (seq j).1.2] := by
      rw [add_comm (seq i).1.1, Flow.map_add, (seq i).2.2, ← hflow_r i, ← Flow.map_add,
        sub_add_cancel, hflow_r j]
    rcases hs0.choose_spec.2.choose_spec.2.2 (r j - r i)
      ⟨sub_pos.2 hlt, by linarith [hs0.choose_spec.1]⟩ with hne | hle0
    · exact hne (by rw [heq_flow]; simp)
    · rw [heq_flow] at hle0; exact (seq j).2.1.not_ge hle0
  set N := ⌊p.period / T₁⌋₊ + 1
  let g : Fin (N + 1) → Fin N := fun i ↦ ⟨⌊r i.1 / T₁⌋₊, (Nat.floor_lt (div_nonneg
    (hr_mem i.1).1 hT₁_pos.le)).2 ((div_lt_iff₀ hT₁_pos).2 ((hr_mem i.1).2.trans_lt <| by
      dsimp [N]; push_cast; exact (div_lt_iff₀ hT₁_pos).1 (Nat.lt_floor_add_one _)))⟩
  obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  have hr_ne : r i.1 ≠ r j.1 := fun heq ↦ hij_ne <| Fin.ext <| hseq_mono.injective <| by
    have h1 := hflow_r i.1; rw [heq, hflow_r j.1] at h1
    simpa using (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h1).symm
  have hstep_floor : ∀ {a b : ℕ}, r a < r b → ⌊r a / T₁⌋₊ + 1 ≤ ⌊r b / T₁⌋₊ := fun {a b} hlt ↦
    Nat.floor_add_one (div_nonneg (hr_mem a).1 hT₁_pos.le) ▸ Nat.floor_mono
      ((div_le_div_of_nonneg_right (hr_sep hlt) hT₁_pos.le).trans_eq'
        (by rw [add_div, div_self hT₁_pos.ne']))
  have hij_val : ⌊r i.1 / T₁⌋₊ = ⌊r j.1 / T₁⌋₊ := congrArg Fin.val hij_eq
  rcases lt_or_gt_of_ne hr_ne with h | h <;> linarith [hstep_floor h]

private theorem norm_planarTwoZoneFlow_balanced_zero_le {m s : ℝ} (hm0 : 0 < m)
    (hs : 0 ≤ s) (w : EuclideanSpace ℝ (Fin 2)) :
    ‖Dynamics.planarTwoZoneFlow (-m) m 0 s w‖ ≤ Real.exp (m * s) * ‖w‖ := by
  let u := fun r ↦ Dynamics.planarTwoZoneFlow (-m) m 0 r w
  let g : ℝ → ℝ := fun r ↦ Real.exp (-2 * m * r) * ‖u r‖ ^ 2
  have hg_deriv : ∀ r : ℝ, HasDerivAt g (Real.exp (-2 * m * r) *
      (2 * (u r).ofLp 0 * Dynamics.planarTwoZoneSlope (-m) m ((u r).ofLp 0) -
        2 * m * ‖u r‖ ^ 2)) r := fun r ↦ by
    have hd2 := Dynamics.hasDerivAt_planarTwoZoneFlow (-m) m 0 w r
    let pr (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i
    have hd0 : HasDerivAt (fun τ ↦ (u τ).ofLp 0)
        (Dynamics.planarTwoZoneSlope (-m) m ((u r).ofLp 0) - (u r).ofLp 1) r :=
      ((pr 0).hasFDerivAt.comp_hasDerivAt r hd2).congr_deriv (by simp [pr, u])
    have hd1 : HasDerivAt (fun τ ↦ (u τ).ofLp 1) ((u r).ofLp 0) r :=
      ((pr 1).hasFDerivAt.comp_hasDerivAt r hd2).congr_deriv (by simp [pr, u])
    have hnsq : HasDerivAt (fun τ ↦ ‖u τ‖ ^ 2)
        (2 * (u r).ofLp 0 * Dynamics.planarTwoZoneSlope (-m) m ((u r).ofLp 0)) r := by
      simp_rw [norm_sq_euclideanTwo]
      exact ((hd0.pow 2).add (hd1.pow 2)).congr_deriv (by simp; ring)
    have hexp : HasDerivAt (fun τ ↦ Real.exp (-2 * m * τ)) (-2 * m * Real.exp (-2 * m * r)) r :=
      ((hasDerivAt_id' r).const_mul (-2 * m)).exp.congr_deriv (by ring)
    exact (hexp.mul hnsq).congr_deriv (by ring)
  have h0_le : g s ≤ g 0 := antitone_of_deriv_nonpos (fun r ↦ (hg_deriv r).differentiableAt)
    (fun r ↦ by
      rw [(hg_deriv r).deriv, norm_sq_euclideanTwo]
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
      set ux := (u r).ofLp 0; set uy := (u r).ofLp 1
      rcases le_or_gt ux 0 with hx | hx
      · rw [Dynamics.planarTwoZoneSlope_of_nonpos hx]; nlinarith [sq_nonneg ux, sq_nonneg uy]
      · rw [Dynamics.planarTwoZoneSlope_of_nonneg hx.le]; nlinarith [sq_nonneg ux, sq_nonneg uy]) hs
  dsimp [g, u] at h0_le; rw [Flow.map_zero_apply, mul_zero, Real.exp_zero, one_mul] at h0_le
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, ← Real.exp_nat_mul,
    show ((2 : ℕ) : ℝ) * (m * s) = 2 * m * s by push_cast; ring]
  have hmul := mul_le_mul_of_nonneg_left h0_le (Real.exp_pos (2 * m * s)).le
  rwa [← mul_assoc, ← Real.exp_add, show 2 * m * s + -2 * m * s = 0 by ring,
    Real.exp_zero, one_mul] at hmul

/-! ### 3. General two-region Hopf-like bifurcation transport onto `threeRegionFastFlow` -/

private theorem conj_orbit_of_stay {m k ρ μ tL tR zc yc z : ℝ}
    (hρ : ρ < 0) (hμ : 0 < μ) (P : ℝ → Prop) (hP_closed : IsClosed { x : ℝ | ¬ P x })
    (hconj : ∀ {z : ℝ} {w : EuclideanSpace ℝ (Fin 2)} {t : ℝ},
      (∀ s ∈ uIcc 0 t, P ((Dynamics.planarTwoZoneFlow tL tR (z - zc) s w).ofLp 0 + zc)) →
      threeRegionFastFlow m k ρ μ z hρ hμ t (WithLp.toLp 2 ![w.ofLp 0 + zc, w.ofLp 1 + yc]) =
        WithLp.toLp 2 ![(Dynamics.planarTwoZoneFlow tL tR (z - zc) t w).ofLp 0 + zc,
          (Dynamics.planarTwoZoneFlow tL tR (z - zc) t w).ofLp 1 + yc])
    (p : Flow.PeriodicTrajectory (threeRegionFastFlow m k ρ μ z hρ hμ))
    (hstay : ∀ t : ℝ, P ((threeRegionFastFlow m k ρ μ z hρ hμ t p.point).ofLp 0)) :
    let shift : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun u ↦ WithLp.toLp 2 ![u.ofLp 0 + zc, u.ofLp 1 + yc]
    let unshift : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun u ↦ WithLp.toLp 2 ![u.ofLp 0 - zc, u.ofLp 1 - yc]
    ∃ q : Flow.PeriodicTrajectory (Dynamics.planarTwoZoneFlow tL tR (z - zc)),
      q.point = unshift p.point ∧ q.period = p.period ∧
      (∀ t : ℝ, 0 ≤ t →
        threeRegionFastFlow m k ρ μ z hρ hμ t p.point = shift (Dynamics.planarTwoZoneFlow tL tR
          (z - zc) t q.point)) ∧
      (∀ s : ℝ, P ((Dynamics.planarTwoZoneFlow tL tR (z - zc) s q.point).ofLp 0 + zc)) := by
  intro shift unshift
  let φ := Dynamics.planarTwoZoneFlow tL tR (z - zc)
  let w₀ := unshift p.point
  have hsurj : ∀ u, shift (unshift u) = u := fun _ ↦
    euclideanTwo_ext (by simp [shift, unshift]) (by simp [shift, unshift])
  have hleft : ∀ u, unshift (shift u) = u := fun _ ↦
    euclideanTwo_ext (by simp [shift, unshift]) (by simp [shift, unshift])
  have hinj : Function.Injective shift := fun _ _ h ↦ by simpa [hleft] using congrArg unshift h
  have hshift_x : ∀ u, (shift u).ofLp 0 = u.ofLp 0 + zc := fun _ ↦ rfl
  have hshift_cont : Continuous shift := (show shift = fun u ↦ u + WithLp.toLp 2 ![zc, yc] from
    funext fun _ ↦ euclideanTwo_ext (by simp [shift]) (by simp [shift])).symm ▸
    (continuous_id.add continuous_const)
  have hconj_t : ∀ t : ℝ, 0 ≤ t → threeRegionFastFlow m k ρ μ z hρ hμ t p.point = shift (φ t w₀) :=
    fun t ht ↦ by
      rw [← hsurj p.point]; refine hconj fun s hs ↦ ?_; by_contra hnotP
      let S : Set ℝ := { r ∈ Icc 0 t | ¬ P ((φ r w₀).ofLp 0 + zc) }
      set sStar := sInf S; have hS_bdd : BddBelow S := ⟨0, fun _ hr ↦ hr.1.1⟩
      have hsStar_mem : sStar ∈ S := (isClosed_Icc.inter (hP_closed.preimage
        (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).continuous.comp
          (φ.continuous continuous_id' continuous_const)).add continuous_const))).csInf_mem
          ⟨s, uIcc_of_le ht ▸ hs, hnotP⟩ hS_bdd
      have hsStar_pos : 0 < sStar := hsStar_mem.1.1.lt_of_ne fun h0 ↦ by
        have h0' := hstay 0; rw [← hsurj p.point, Flow.map_zero_apply, hshift_x] at h0'
        exact hsStar_mem.2 (h0 ▸ by simpa [φ, Flow.map_zero_apply] using h0')
      have hev_eq : (fun r ↦ threeRegionFastFlow m k ρ μ z hρ hμ r (shift w₀)) =ᶠ[𝓝[<] sStar]
          (fun r ↦ shift (φ r w₀)) := by
        filter_upwards [Ioo_mem_nhdsLT hsStar_pos] with r hr
        refine hconj (uIcc_of_le hr.1.le ▸ fun q hq ↦ ?_); by_contra hq_notP
        exact notMem_of_lt_csInf (hq.2.trans_lt hr.2) hS_bdd
          ⟨⟨hq.1, hq.2.trans (hr.2.le.trans hsStar_mem.1.2)⟩, hq_notP⟩
      have heq_at := tendsto_nhds_unique ((((threeRegionFastFlow m k ρ μ z hρ hμ).continuous
          continuous_id' continuous_const).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds).congr' hev_eq) ((hshift_cont.comp (φ.continuous continuous_id'
          continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      dsimp only [Function.comp_apply] at heq_at
      have hx_P := hstay sStar; rw [← hsurj p.point, heq_at, hshift_x] at hx_P
      exact hsStar_mem.2 hx_P
  obtain ⟨t₀, ht₀⟩ := p.exists_apply_ne; let r := Int.fract (t₀ / p.period) * p.period
  let q : Flow.PeriodicTrajectory φ :=
    ⟨w₀, p.period, p.period_pos,
      hinj (by rw [← hconj_t p.period p.period_pos.le, p.apply_period, hsurj p.point]),
      ⟨r, fun heq ↦ ht₀ <| by rw [← flow_fract_eq p.period_pos.ne' p.apply_period t₀,
        hconj_t r (mul_nonneg (Int.fract_nonneg _) p.period_pos.le), heq, hsurj p.point]⟩⟩
  refine ⟨q, rfl, rfl, hconj_t, fun s ↦ ?_⟩
  let r_s := Int.fract (s / p.period) * p.period
  have hr_s_nn : 0 ≤ r_s := mul_nonneg (Int.fract_nonneg _) p.period_pos.le
  have h1 : φ r_s w₀ = φ s w₀ := flow_fract_eq q.period_pos.ne' q.apply_period s
  have h2 := hstay r_s
  rw [hconj_t r_s hr_s_nn, hshift_x] at h2
  simpa [q, w₀, h1] using h2

private theorem lift_closedOrbit_of_stay {m k ρ μ tL tR zc yc z : ℝ}
    (hρ : ρ < 0) (hμ : 0 < μ) (P : ℝ → Prop) (hP_closed : IsClosed { x : ℝ | ¬ P x })
    (hP_ball : ∀ x : ℝ, |x| < μ - ρ → P (x + zc))
    (hconj : ∀ {z : ℝ} {w : EuclideanSpace ℝ (Fin 2)} {t : ℝ},
      (∀ s ∈ uIcc 0 t, P ((Dynamics.planarTwoZoneFlow tL tR (z - zc) s w).ofLp 0 + zc)) →
      threeRegionFastFlow m k ρ μ z hρ hμ t (WithLp.toLp 2 ![w.ofLp 0 + zc, w.ofLp 1 + yc]) =
        WithLp.toLp 2 ![(Dynamics.planarTwoZoneFlow tL tR (z - zc) t w).ofLp 0 + zc,
          (Dynamics.planarTwoZoneFlow tL tR (z - zc) t w).ofLp 1 + yc])
    (c₀ : Flow.ClosedOrbit (Dynamics.planarTwoZoneFlow tL tR (z - zc)))
    (hc₀_stay : ∀ w ∈ c₀.support, |w.ofLp 0| < μ - ρ)
    (huniq_c₀ : ∀ q : Flow.ClosedOrbit (Dynamics.planarTwoZoneFlow tL tR (z - zc)),
      q.support = c₀.support ∧ q.minimalPeriod = c₀.minimalPeriod) :
    let shift : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun u ↦ WithLp.toLp 2 ![u.ofLp 0 + zc, u.ofLp 1 + yc]
    ∃ c : Flow.ClosedOrbit (threeRegionFastFlow m k ρ μ z hρ hμ),
      c.IsPrimitive ∧ c.support = shift '' c₀.support ∧ c.minimalPeriod = c₀.minimalPeriod ∧
      (∀ c' : Flow.ClosedOrbit (threeRegionFastFlow m k ρ μ z hρ hμ),
        (∀ u ∈ c'.support, P (u.ofLp 0)) →
        c'.support = c.support ∧ c'.minimalPeriod = c.minimalPeriod ∧
        (c'.IsPrimitive → c' = c)) := by
  intro shift
  let unshift : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ WithLp.toLp 2 ![u.ofLp 0 - zc, u.ofLp 1 - yc]
  have hsurj : ∀ u, shift (unshift u) = u := fun _ ↦
    euclideanTwo_ext (by simp [shift, unshift]) (by simp [shift, unshift])
  have hleft : ∀ u, unshift (shift u) = u := fun _ ↦
    euclideanTwo_ext (by simp [shift, unshift]) (by simp [shift, unshift])
  have hinj : Function.Injective shift := fun _ _ h ↦ by simpa [hleft] using congrArg unshift h
  obtain ⟨p₀, hp₀_eq⟩ := Flow.ClosedOrbit.mk_surjective c₀
  have hp₀_stay : ∀ t : ℝ,
      P ((Dynamics.planarTwoZoneFlow tL tR (z - zc) t p₀.point).ofLp 0 + zc) := fun t ↦
    hP_ball _ (hc₀_stay _ (by rw [← hp₀_eq, Flow.ClosedOrbit.support_mk]; exact ⟨t, rfl⟩))
  let p_raw : Flow.PeriodicTrajectory (threeRegionFastFlow m k ρ μ z hρ hμ) :=
    ⟨shift p₀.point, p₀.period, p₀.period_pos,
      by rw [hconj (fun s _ ↦ hp₀_stay s), p₀.apply_period],
      let ⟨t, ht⟩ := p₀.exists_apply_ne
      ⟨t, fun heq ↦ ht <| hinj ((hconj (fun s _ ↦ hp₀_stay s)).symm.trans heq)⟩⟩
  let c := (Flow.ClosedOrbit.mk p_raw).primitive
  have hc_prim : c.IsPrimitive := Flow.ClosedOrbit.isPrimitive_primitive _
  have hc_sup : c.support = shift '' c₀.support := by
    rw [Flow.ClosedOrbit.support_primitive, Flow.ClosedOrbit.support_mk, ← hp₀_eq,
      Flow.ClosedOrbit.support_mk]
    ext v; simp only [Flow.mem_orbit_iff, mem_image, p_raw]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨Dynamics.planarTwoZoneFlow tL tR (z - zc) t p₀.point, ⟨t, rfl⟩,
        (hconj fun s _ ↦ hp₀_stay s).symm⟩
    · rintro ⟨w, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, hconj fun s _ ↦ hp₀_stay s⟩
  have hmin_eq : c.minimalPeriod = c₀.minimalPeriod := by
    rw [Flow.ClosedOrbit.minimalPeriod_primitive, Flow.ClosedOrbit.minimalPeriod_mk, ← hp₀_eq,
      Flow.ClosedOrbit.minimalPeriod_mk]
    refine le_antisymm ?_ ?_
    · refine Flow.minimalPeriod_le _ ?_ p₀.minimalPeriod_pos
      have h1 := (Dynamics.planarTwoZoneFlow tL tR (z - zc)).apply_minimalPeriod p₀.point
      dsimp only [p_raw]
      rw [hconj (fun s _ ↦ hp₀_stay s), h1]
    · refine Flow.minimalPeriod_le _ ?_ p_raw.minimalPeriod_pos
      have h1 := (threeRegionFastFlow m k ρ μ z hρ hμ).apply_minimalPeriod p_raw.point
      dsimp only [p_raw] at h1
      rw [hconj (fun s _ ↦ hp₀_stay s)] at h1
      exact hinj h1
  refine ⟨c, hc_prim, hc_sup, hmin_eq, fun c' hc'_stay ↦ ?_⟩
  obtain ⟨p', rfl⟩ := Flow.ClosedOrbit.mk_surjective c'
  have hp'_stay : ∀ t : ℝ, P ((threeRegionFastFlow m k ρ μ z hρ hμ t p'.point).ofLp 0) :=
    fun t ↦ hc'_stay _ (by rw [Flow.ClosedOrbit.support_mk]; exact ⟨t, rfl⟩)
  obtain ⟨q', hq'_pt, _, hq'_conj, hq'_P⟩ :=
    conj_orbit_of_stay hρ hμ P hP_closed hconj p' hp'_stay
  obtain ⟨hq'_sup, hq'_min⟩ := huniq_c₀ (Flow.ClosedOrbit.mk q')
  have hsup' : (Flow.ClosedOrbit.mk p').support = c.support := by
    rw [hc_sup, ← hq'_sup, Flow.ClosedOrbit.support_mk, Flow.ClosedOrbit.support_mk]
    ext v; simp only [Flow.mem_orbit_iff, mem_image]
    constructor
    · rintro ⟨t, rfl⟩
      let r := Int.fract (t / p'.period) * p'.period
      have hr_nn : 0 ≤ r := mul_nonneg (Int.fract_nonneg _) p'.period_pos.le
      refine ⟨Dynamics.planarTwoZoneFlow tL tR (z - zc) r q'.point, ⟨r, rfl⟩, ?_⟩
      exact (hq'_conj r hr_nn).symm.trans (flow_fract_eq p'.period_pos.ne' p'.apply_period t)
    · rintro ⟨w, ⟨t, rfl⟩, rfl⟩
      let r := Int.fract (t / q'.period) * q'.period
      have hr_nn : 0 ≤ r := mul_nonneg (Int.fract_nonneg _) q'.period_pos.le
      refine ⟨r, ?_⟩
      exact (hq'_conj r hr_nn).trans
        (congrArg shift (flow_fract_eq q'.period_pos.ne' q'.apply_period t))
  have hper' : (Flow.ClosedOrbit.mk p').minimalPeriod = c.minimalPeriod := by
    rw [hmin_eq, ← hq'_min, Flow.ClosedOrbit.minimalPeriod_mk, Flow.ClosedOrbit.minimalPeriod_mk]
    refine le_antisymm ?_ ?_
    · refine Flow.minimalPeriod_le _ ?_ q'.minimalPeriod_pos
      have hT := (Dynamics.planarTwoZoneFlow tL tR (z - zc)).apply_minimalPeriod q'.point
      have hm_nn := q'.minimalPeriod_pos.le
      refine (hq'_conj _ hm_nn).trans ?_
      rw [hT, hq'_pt]
      exact hsurj p'.point
    · refine Flow.minimalPeriod_le _ ?_ p'.minimalPeriod_pos
      have hT := (threeRegionFastFlow m k ρ μ z hρ hμ).apply_minimalPeriod p'.point
      have hm_nn := p'.minimalPeriod_pos.le
      have h1 := congrArg unshift ((hq'_conj _ hm_nn).symm.trans hT)
      exact (hleft _).symm.trans (h1.trans hq'_pt.symm)
  refine ⟨hsup', hper', fun hc'_prim ↦ ?_⟩
  exact Flow.ClosedOrbit.ext hsup'
    ((Flow.ClosedOrbit.isPrimitive_iff.1 hc'_prim).trans
      (hper'.trans (Flow.ClosedOrbit.isPrimitive_iff.1 hc_prim).symm))

private theorem hopf_like_bifurcation_branch {m k ρ μ tL tR zc yc c : ℝ}
    (hρ : ρ < 0) (hμ : 0 < μ) (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2)
    (hc0 : 0 < c) (hc2 : c < 2) (hbal_eq : tL + tR = 0 → tL = -c ∧ tR = c)
    (P : ℝ → Prop) (hP_closed : IsClosed { x : ℝ | ¬ P x })
    (hP_ball : ∀ x : ℝ, |x| < μ - ρ → P (x + zc))
    (hconj : ∀ {z : ℝ} {w : EuclideanSpace ℝ (Fin 2)} {t : ℝ},
      (∀ s ∈ uIcc 0 t, P ((Dynamics.planarTwoZoneFlow tL tR (z - zc) s w).ofLp 0 + zc)) →
      threeRegionFastFlow m k ρ μ z hρ hμ t (WithLp.toLp 2 ![w.ofLp 0 + zc, w.ofLp 1 + yc]) =
        WithLp.toLp 2 ![(Dynamics.planarTwoZoneFlow tL tR (z - zc) t w).ofLp 0 + zc,
          (Dynamics.planarTwoZoneFlow tL tR (z - zc) t w).ofLp 1 + yc])
    (heq_shift : ∀ z : ℝ, P z →
      WithLp.toLp 2 ![(Dynamics.planarTwoZoneEq tL tR (z - zc)).ofLp 0 + zc,
        (Dynamics.planarTwoZoneEq tL tR (z - zc)).ofLp 1 + yc] =
        threeRegionFastEq m k ρ μ z) :
    let shift : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun u ↦ WithLp.toLp 2 ![u.ofLp 0 + zc, u.ofLp 1 + yc]
    -- (1) Equilibrium stability switch across z = zc inside { |z - zc| < (μ - ρ) / 2 }
    (∀ z ∈ Ioo (zc - (μ - ρ) / 2) zc,
      (∀ ε > 0, ∃ δ > 0, ∀ u ∈ Metric.ball (threeRegionFastEq m k ρ μ z) δ,
        ∀ t ≥ 0, P ((threeRegionFastFlow m k ρ μ z hρ hμ t u).ofLp 0) ∧
          threeRegionFastFlow m k ρ μ z hρ hμ t u ∈
            Metric.ball (threeRegionFastEq m k ρ μ z) ε) ∧
      (∃ δ > 0, ∀ u ∈ Metric.ball (threeRegionFastEq m k ρ μ z) δ,
        (∀ t ≥ 0, P ((threeRegionFastFlow m k ρ μ z hρ hμ t u).ofLp 0)) ∧
        Tendsto (fun t ↦ threeRegionFastFlow m k ρ μ z hρ hμ t u) atTop
          (𝓝 (threeRegionFastEq m k ρ μ z)))) ∧
    (∀ z ∈ Ioo zc (zc + (μ - ρ) / 2),
      (∀ u ∈ Metric.ball (threeRegionFastEq m k ρ μ z) ((z - zc) / 2),
        u ≠ threeRegionFastEq m k ρ μ z →
        ∃ t > 0, (∀ s ∈ Icc 0 t, P ((threeRegionFastFlow m k ρ μ z hρ hμ s u).ofLp 0)) ∧
          (z - zc) / 2 ≤ dist (threeRegionFastFlow m k ρ μ z hρ hμ t u)
            (threeRegionFastEq m k ρ μ z)) ∧
      (∀ δ > 0, ∃ u ∈ Metric.ball (threeRegionFastEq m k ρ μ z) δ,
        ∃ t > 0, (∀ s ∈ Icc 0 t, P ((threeRegionFastFlow m k ρ μ z hρ hμ s u).ofLp 0)) ∧
          (z - zc) / 2 ≤ dist (threeRegionFastFlow m k ρ μ z hρ hμ t u)
            (threeRegionFastEq m k ρ μ z))) ∧
    -- (2) Subcritical (0 < tL + tR)
    (0 < tL + tR →
      (∀ z ≥ zc, ∀ p : Flow.PeriodicTrajectory (threeRegionFastFlow m k ρ μ z hρ hμ),
        ¬ ∀ t : ℝ, P ((threeRegionFastFlow m k ρ μ z hρ hμ t p.point).ofLp 0)) ∧
      ∃ δ > 0, ∃ ε₀ > 0, ∃ c₁ : Flow.ClosedOrbit (Dynamics.planarTwoZoneFlow tL tR (-1)),
        c₁.IsPrimitive ∧
        ∀ z ∈ Ioo (zc - δ) zc,
          ∃ c : Flow.ClosedOrbit (threeRegionFastFlow m k ρ μ z hρ hμ), c.IsPrimitive ∧
            c.support = shift '' ((fun w : EuclideanSpace ℝ (Fin 2) ↦ |z - zc| • w) '' c₁.support) ∧
            c.minimalPeriod = c₁.minimalPeriod ∧
            (∀ c' : Flow.ClosedOrbit (threeRegionFastFlow m k ρ μ z hρ hμ),
              (∀ u ∈ c'.support, P (u.ofLp 0)) →
              c'.support = c.support ∧ c'.minimalPeriod = c.minimalPeriod ∧
              (c'.IsPrimitive → c' = c)) ∧
            (∀ η > 0, ∃ u : EuclideanSpace ℝ (Fin 2), Metric.infDist u c.support < η ∧
              ∃ t > 0, (∀ s ∈ Icc 0 t, P ((threeRegionFastFlow m k ρ μ z hρ hμ s u).ofLp 0)) ∧
                ε₀ ≤ Metric.infDist (threeRegionFastFlow m k ρ μ z hρ hμ t u) c.support)) ∧
    -- (3) Supercritical (tL + tR < 0)
    (tL + tR < 0 →
      (∀ z ≤ zc, ∀ p : Flow.PeriodicTrajectory (threeRegionFastFlow m k ρ μ z hρ hμ),
        ¬ ∀ t : ℝ, P ((threeRegionFastFlow m k ρ μ z hρ hμ t p.point).ofLp 0)) ∧
      ∃ δ > 0, ∃ c₁ : Flow.ClosedOrbit (Dynamics.planarTwoZoneFlow tL tR 1), c₁.IsPrimitive ∧
        ∀ z ∈ Ioo zc (zc + δ),
          ∃ c : Flow.ClosedOrbit (threeRegionFastFlow m k ρ μ z hρ hμ), c.IsPrimitive ∧
            c.support = shift '' ((fun w : EuclideanSpace ℝ (Fin 2) ↦ |z - zc| • w) '' c₁.support) ∧
            c.minimalPeriod = c₁.minimalPeriod ∧
            (∀ c' : Flow.ClosedOrbit (threeRegionFastFlow m k ρ μ z hρ hμ),
              (∀ u ∈ c'.support, P (u.ofLp 0)) →
              c'.support = c.support ∧ c'.minimalPeriod = c.minimalPeriod ∧
              (c'.IsPrimitive → c' = c)) ∧
            (∀ ε > 0, ∃ η > 0, ∀ u : EuclideanSpace ℝ (Fin 2), Metric.infDist u c.support < η →
              ∀ t ≥ 0, P ((threeRegionFastFlow m k ρ μ z hρ hμ t u).ofLp 0) ∧
                Metric.infDist (threeRegionFastFlow m k ρ μ z hρ hμ t u) c.support < ε) ∧
            (∃ η > 0, ∀ u : EuclideanSpace ℝ (Fin 2), Metric.infDist u c.support < η →
              (∀ t ≥ 0, P ((threeRegionFastFlow m k ρ μ z hρ hμ t u).ofLp 0)) ∧
              Tendsto (fun t ↦ Metric.infDist (threeRegionFastFlow m k ρ μ z hρ hμ t u) c.support)
                atTop (𝓝 0))) ∧
    -- (4) Balanced center (tL + tR = 0)
    (tL + tR = 0 → (∀ z : ℝ, z ≠ zc →
      ∀ p : Flow.PeriodicTrajectory (threeRegionFastFlow m k ρ μ z hρ hμ),
        ¬ ∀ t : ℝ, P ((threeRegionFastFlow m k ρ μ z hρ hμ t p.point).ofLp 0)) ∧
      ∃ δ > 0, ∀ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 → ‖w‖ < δ →
        threeRegionFastFlow m k ρ μ zc hρ hμ
          (Real.pi / Dynamics.focusFreq (-c) + Real.pi / Dynamics.focusFreq c) (shift w) =
            shift w) := by
  intro shift
  let unshift : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ WithLp.toLp 2 ![p.ofLp 0 - zc, p.ofLp 1 - yc]
  let cShift : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![zc, yc]
  have hshift_eq : ∀ u, shift u = u + cShift := fun _ ↦
    euclideanTwo_ext (by simp [shift, cShift]) (by simp [shift, cShift])
  have hsurj : ∀ p, shift (unshift p) = p := fun _ ↦
    euclideanTwo_ext (by simp [shift, unshift]) (by simp [shift, unshift])
  have hleft : ∀ u, unshift (shift u) = u := fun _ ↦
    euclideanTwo_ext (by simp [shift, unshift]) (by simp [shift, unshift])
  have hdist_shift : ∀ u v, dist (shift u) (shift v) = dist u v := fun u v ↦ by
    rw [hshift_eq u, hshift_eq v, dist_add_right]
  have hinfDist_shift : ∀ S u, Metric.infDist (shift u) (shift '' S) = Metric.infDist u S := by
    intro S u; rw [show shift '' S = (· + cShift) '' S from by ext v; simp [hshift_eq],
      hshift_eq u, infDist_translate]
  have hshift_cont : Continuous shift :=
    (show shift = fun u ↦ u + cShift from funext hshift_eq).symm ▸
      (continuous_id.add continuous_const)
  have hshift_x : ∀ u, (shift u).ofLp 0 = u.ofLp 0 + zc := fun _ ↦ rfl
  have hw_bound : ∀ {σ : ℝ} (c₀ : Flow.ClosedOrbit (Dynamics.planarTwoZoneFlow tL tR σ)),
      ∃ R > 0, ∀ w ∈ c₀.support, ‖w‖ < R := by
    intro σ c₀
    obtain ⟨p₀, hp₀⟩ := Flow.ClosedOrbit.mk_surjective c₀
    let φσ := Dynamics.planarTwoZoneFlow tL tR σ
    have hφσ_cont : Continuous (fun t : ℝ ↦ φσ t p₀.point) :=
      φσ.continuous continuous_id' continuous_const
    obtain ⟨tMax, _, htMax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, p₀.period_pos.le⟩
      (continuous_norm.comp hφσ_cont).continuousOn
    refine ⟨‖φσ tMax p₀.point‖ + 1, by positivity, fun w hw ↦ ?_⟩
    rw [← hp₀, Flow.ClosedOrbit.support_mk] at hw
    obtain ⟨s, rfl⟩ := (Flow.mem_orbit_iff φσ).1 hw
    rw [← flow_fract_eq p₀.period_pos.ne' p₀.apply_period s]
    have hmax : ‖φσ (Int.fract (s / p₀.period) * p₀.period) p₀.point‖ ≤ ‖φσ tMax p₀.point‖ :=
      htMax ⟨mul_nonneg (Int.fract_nonneg _) p₀.period_pos.le,
        mul_le_of_le_one_left p₀.period_pos.le (Int.fract_lt_one _).le⟩
    exact hmax.trans_lt (by linarith)
  have hscale_sup : ∀ {σ c₁_pt z₂ : ℝ} (hc_pos : 0 < c₁_pt)
      (hcz : c₁_pt * σ = z₂)
      (c₁ : Flow.ClosedOrbit (Dynamics.planarTwoZoneFlow tL tR σ))
      (c_z : Flow.ClosedOrbit (Dynamics.planarTwoZoneFlow tL tR z₂))
      (hsup_eq : ∀ q : Flow.ClosedOrbit (Dynamics.planarTwoZoneFlow tL tR z₂),
        q.support = c_z.support ∧ q.minimalPeriod = c_z.minimalPeriod),
      c_z.support = (fun w : EuclideanSpace ℝ (Fin 2) ↦ c₁_pt • w) '' c₁.support ∧
        c_z.minimalPeriod = c₁.minimalPeriod := by
    intro σ c₁_pt z₂ hc_pos hcz c₁ c_z hsup_eq
    obtain ⟨p₁, rfl⟩ := Flow.ClosedOrbit.mk_surjective c₁
    let pz : Flow.PeriodicTrajectory (Dynamics.planarTwoZoneFlow tL tR z₂) :=
      { point := c₁_pt • p₁.point
        period := p₁.period
        period_pos := p₁.period_pos
        apply_period := by
          have hsm := Dynamics.planarTwoZoneFlow_smul hc_pos tL tR σ p₁.period p₁.point
          rw [hcz] at hsm; rw [hsm, p₁.apply_period]
        exists_apply_ne := let ⟨t, ht⟩ := p₁.exists_apply_ne; ⟨t, fun heq ↦ ht <|
          smul_right_injective _ hc_pos.ne' (by
            have hsm := Dynamics.planarTwoZoneFlow_smul hc_pos tL tR σ t p₁.point
            rw [hcz] at hsm; exact hsm.symm.trans heq)⟩ }
    obtain ⟨hsup, hper⟩ := hsup_eq (Flow.ClosedOrbit.mk pz)
    refine ⟨?_, ?_⟩
    · rw [← hsup, Flow.ClosedOrbit.support_mk, Flow.ClosedOrbit.support_mk]
      ext v; simp only [Flow.mem_orbit_iff, mem_image, pz]
      constructor
      · rintro ⟨t, rfl⟩
        have hsm := Dynamics.planarTwoZoneFlow_smul hc_pos tL tR σ t p₁.point
        rw [hcz] at hsm
        exact ⟨Dynamics.planarTwoZoneFlow tL tR σ t p₁.point, ⟨t, rfl⟩, hsm.symm⟩
      · rintro ⟨w, ⟨t, rfl⟩, rfl⟩
        have hsm := Dynamics.planarTwoZoneFlow_smul hc_pos tL tR σ t p₁.point
        rw [hcz] at hsm
        exact ⟨t, hsm⟩
    · rw [← hper, Flow.ClosedOrbit.minimalPeriod_mk, Flow.ClosedOrbit.minimalPeriod_mk]
      refine le_antisymm ?_ ?_
      · refine Flow.minimalPeriod_le _ ?_ p₁.minimalPeriod_pos
        have hsm := Dynamics.planarTwoZoneFlow_smul hc_pos tL tR σ
          ((Dynamics.planarTwoZoneFlow tL tR σ).minimalPeriod p₁.point) p₁.point
        rw [hcz] at hsm
        dsimp [pz]
        rw [hsm, (Dynamics.planarTwoZoneFlow tL tR σ).apply_minimalPeriod p₁.point]
      · refine Flow.minimalPeriod_le _ ?_ pz.minimalPeriod_pos
        have hpz := (Dynamics.planarTwoZoneFlow tL tR z₂).apply_minimalPeriod pz.point
        have hsm := Dynamics.planarTwoZoneFlow_smul hc_pos tL tR σ
          ((Dynamics.planarTwoZoneFlow tL tR z₂).minimalPeriod (c₁_pt • p₁.point)) p₁.point
        rw [hcz] at hsm
        dsimp [pz] at hpz ⊢; rw [hsm] at hpz
        exact smul_right_injective _ hc_pos.ne' hpz
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Equilibrium stability on z < zc inside {zc - (μ - ρ)/2 < z < zc}
    intro z hz
    have hP_z : P z := hP_ball (z - zc) (by rw [abs_lt]; constructor <;> linarith [hz.1, hz.2]) |>
      fun h ↦ by simpa [sub_add_cancel] using h
    have heq : shift (Dynamics.planarTwoZoneEq tL tR (z - zc)) = threeRegionFastEq m k ρ μ z :=
      heq_shift z hP_z
    obtain ⟨hstab, hattr⟩ := Dynamics.stable_planarTwoZoneEq_of_neg htL₁ htL₂ tR (sub_neg.2 hz.2)
    set r_dom : ℝ := (μ - ρ) / 2
    have hr_dom : 0 < r_dom := by dsimp [r_dom]; linarith
    have hz_lo : zc - (μ - ρ) / 2 < z := hz.1
    refine ⟨fun ε hε ↦ ?_, ?_⟩
    · obtain ⟨δ, hδ, hδ_prop⟩ := hstab (min ε r_dom) (lt_min hε hr_dom)
      refine ⟨δ, hδ, fun u hu t ht ↦ ?_⟩
      have hu' : unshift u ∈ Metric.ball (Dynamics.planarTwoZoneEq tL tR (z - zc)) δ := by
        rw [Metric.mem_ball] at hu ⊢
        rwa [← hdist_shift (unshift u), hsurj, heq]
      have hstay_P : ∀ s ∈ uIcc 0 t,
          P ((Dynamics.planarTwoZoneFlow tL tR (z - zc) s (unshift u)).ofLp 0 + zc) := by
        rw [uIcc_of_le ht]; intro s hs
        have hball := hδ_prop (unshift u) hu' s hs.1
        rw [Metric.mem_ball, dist_eq_norm] at hball
        have hx0 := abs_lt.1
          ((PiLp.norm_apply_le _ 0).trans_lt (hball.trans_le (min_le_right _ _)))
        simp only [PiLp.sub_apply, Dynamics.planarTwoZoneEq_ofLp_zero] at hx0
        dsimp [r_dom] at hx0
        have hxb : |(Dynamics.planarTwoZoneFlow tL tR (z - zc) s (unshift u)).ofLp 0| < μ - ρ :=
          abs_lt.2 ⟨by linarith [hρ, hμ, hz_lo, hx0.1],
            by linarith [hρ, hμ, hz.2, hx0.2]⟩
        exact hP_ball _ hxb
      have hfl : threeRegionFastFlow m k ρ μ z hρ hμ t u =
          shift (Dynamics.planarTwoZoneFlow tL tR (z - zc) t (unshift u)) := by
        have h0 := hconj hstay_P
        change threeRegionFastFlow m k ρ μ z hρ hμ t (shift (unshift u)) =
          shift (Dynamics.planarTwoZoneFlow tL tR (z - zc) t (unshift u)) at h0
        rwa [hsurj] at h0
      have hball := hδ_prop (unshift u) hu' t ht
      refine ⟨?_, ?_⟩
      · rw [hfl, hshift_x]; exact hstay_P t right_mem_uIcc
      · rw [Metric.mem_ball, hfl, ← heq, hdist_shift]
        exact (Metric.mem_ball.1 hball).trans_le (min_le_left _ _)
    · obtain ⟨δ_a, hδ_a, ha_lim⟩ := hattr
      obtain ⟨δ_s, hδ_s, hs_prop⟩ := hstab r_dom hr_dom
      refine ⟨min δ_a δ_s, lt_min hδ_a hδ_s, fun u hu ↦ ?_⟩
      have hu' :
          unshift u ∈ Metric.ball (Dynamics.planarTwoZoneEq tL tR (z - zc)) (min δ_a δ_s) := by
        rw [Metric.mem_ball] at hu ⊢; rwa [← hdist_shift (unshift u), hsurj, heq]
      have hstay_all : ∀ s ≥ 0,
          P ((Dynamics.planarTwoZoneFlow tL tR (z - zc) s (unshift u)).ofLp 0 + zc) := by
        intro s hs
        have hball := hs_prop (unshift u) (Metric.mem_ball.2 ((Metric.mem_ball.1 hu').trans_le
          (min_le_right _ _))) s hs
        rw [Metric.mem_ball, dist_eq_norm] at hball
        have hx0 := (abs_lt.1 ((PiLp.norm_apply_le _ 0).trans_lt hball))
        simp only [PiLp.sub_apply, Dynamics.planarTwoZoneEq_ofLp_zero] at hx0
        dsimp [r_dom] at hx0
        exact hP_ball _ (abs_lt.2
          ⟨by linarith [hρ, hμ, hz_lo, hx0.1], by linarith [hρ, hμ, hz.2, hx0.2]⟩)
      have hfl_all : ∀ s ≥ 0, threeRegionFastFlow m k ρ μ z hρ hμ s u =
          shift (Dynamics.planarTwoZoneFlow tL tR (z - zc) s (unshift u)) := fun s hs ↦ by
        have hfl := hconj fun r hr ↦ hstay_all r (by rw [uIcc_of_le hs] at hr; exact hr.1)
        change threeRegionFastFlow m k ρ μ z hρ hμ s (shift (unshift u)) =
          shift (Dynamics.planarTwoZoneFlow tL tR (z - zc) s (unshift u)) at hfl
        rwa [hsurj] at hfl
      refine ⟨fun s hs ↦ ?_, ?_⟩
      · rw [hfl_all s hs, hshift_x]; exact hstay_all s hs
      · have hlim := (hshift_cont.continuousAt.tendsto.comp
          (ha_lim (unshift u) (Metric.mem_ball.2 ((Metric.mem_ball.1 hu').trans_le
            (min_le_left _ _))))).congr'
          ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hfl_all t ht).symm)
        simpa only [Function.comp_apply, heq] using hlim
  · -- Equilibrium instability on z > zc inside {zc < z < zc + (μ - ρ)/2}
    intro z hz
    have hP_z : P z := hP_ball (z - zc) (by rw [abs_lt]; constructor <;> linarith [hz.1, hz.2]) |>
      fun h ↦ by simpa [sub_add_cancel] using h
    have heq : shift (Dynamics.planarTwoZoneEq tL tR (z - zc)) = threeRegionFastEq m k ρ μ z :=
      heq_shift z hP_z
    set r_e := (z - zc) / 2
    have hr_e : 0 < r_e := half_pos (sub_pos.2 hz.1)
    let φ := Dynamics.planarTwoZoneFlow tL tR (z - zc)
    let eq₀ := Dynamics.planarTwoZoneEq tL tR (z - zc)
    have h_of_unstab : ∀ w ∈ Metric.ball eq₀ r_e, w ≠ eq₀ →
        ∃ t > 0, (∀ s ∈ Icc 0 t, P ((threeRegionFastFlow m k ρ μ z hρ hμ s (shift w)).ofLp 0)) ∧
          r_e ≤ dist (threeRegionFastFlow m k ρ μ z hρ hμ t (shift w))
            (threeRegionFastEq m k ρ μ z) := by
      intro w hw hw_ne
      obtain ⟨T, hT_pos, hT_out⟩ := (Dynamics.unstable_planarTwoZoneEq_of_pos htR₁ htR₂ tL
        (sub_pos.2 hz.1)).1 w hw hw_ne
      let f : ℝ → ℝ := fun t ↦ dist (φ t w) eq₀
      have hf_cont : Continuous f :=
        (φ.continuous continuous_id' continuous_const).dist continuous_const
      set S : Set ℝ := { t : ℝ | 0 ≤ t ∧ r_e ≤ f t }
      have hS_ne : S.Nonempty := ⟨T, hT_pos.le, by simpa [f, Metric.mem_ball, not_lt] using hT_out⟩
      have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
      have hS_eq : Ici (0 : ℝ) ∩ (f ⁻¹' Ici r_e) = S := by ext t; rfl
      have hS_closed : IsClosed S := hS_eq ▸ isClosed_Ici.inter (isClosed_Ici.preimage hf_cont)
      set t_ex := sInf S
      have ht_mem : t_ex ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have hf0 : f 0 < r_e := by simpa [f, φ, Flow.map_zero_apply] using Metric.mem_ball.1 hw
      have ht_pos : 0 < t_ex :=
        ht_mem.1.lt_of_ne fun h0 ↦ by rw [← h0] at ht_mem; linarith [ht_mem.2]
      have hle_ex : ∀ s ∈ Icc 0 t_ex, f s ≤ r_e := fun s hs ↦ by
        rcases hs.2.eq_or_lt with rfl | hlt
        · by_contra! hgt
          obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc ht_mem.1 hf_cont.continuousOn
            ⟨hf0.le, hgt.le⟩
          have hr_le : t_ex ≤ r := csInf_le hS_bdd ⟨hr_mem.1, hr_eq.ge⟩
          have hne : r ≠ t_ex := fun h ↦ by rw [h] at hr_eq; linarith
          exact hne (le_antisymm hr_mem.2 hr_le)
        · by_contra! hgt; exact notMem_of_lt_csInf hlt hS_bdd ⟨hs.1, hgt.le⟩
      have hstay_P : ∀ s ∈ Icc 0 t_ex, P ((φ s w).ofLp 0 + zc) := fun s hs ↦ by
        have hfs : dist (φ s w) eq₀ ≤ r_e := hle_ex s hs
        rw [dist_eq_norm] at hfs
        have hx0 := abs_le.1 ((PiLp.norm_apply_le _ 0).trans hfs)
        simp only [PiLp.sub_apply, eq₀, Dynamics.planarTwoZoneEq_ofLp_zero] at hx0
        dsimp [r_e] at hx0
        exact hP_ball _ (abs_lt.2
          ⟨by linarith [hz.1, hz.2, hx0.1], by linarith [hz.1, hz.2, hx0.2]⟩)
      have hfl_all : ∀ s ∈ Icc 0 t_ex, threeRegionFastFlow m k ρ μ z hρ hμ s (shift w) =
          shift (φ s w) := fun s hs ↦ hconj fun q hq ↦ by
        rw [uIcc_of_le hs.1] at hq
        exact hstay_P q ⟨hq.1, hq.2.trans hs.2⟩
      refine ⟨t_ex, ht_pos, fun s hs ↦ by rw [hfl_all s hs, hshift_x]; exact hstay_P s hs, ?_⟩
      rw [hfl_all t_ex ⟨ht_pos.le, le_rfl⟩, ← heq, hdist_shift]; exact ht_mem.2
    refine ⟨fun u hu hu_ne ↦ ?_, fun δ hδ ↦ ?_⟩
    · have hw : unshift u ∈ Metric.ball eq₀ r_e := by
        rw [Metric.mem_ball] at hu ⊢; rwa [← hdist_shift (unshift u), hsurj, heq]
      have hw_ne : unshift u ≠ eq₀ := fun h ↦ hu_ne (by rw [← hsurj u, h, heq])
      simpa only [hsurj] using h_of_unstab (unshift u) hw hw_ne
    · set r := min (δ / 2) (r_e / 2)
      have hr : 0 < r := lt_min (half_pos hδ) (half_pos hr_e)
      let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![eq₀.ofLp 0 + r, eq₀.ofLp 1]
      have hw_dist : dist w eq₀ = r := by
        rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sq_euclideanTwo]
        simp [w, Real.sqrt_sq hr.le]
      have hw_ne : w ≠ eq₀ := fun h ↦ by rw [h, dist_self] at hw_dist; linarith
      obtain ⟨t, ht_pos, hP_t, hdist_t⟩ := h_of_unstab w
        (Metric.mem_ball.2 (hw_dist.symm ▸ (min_le_right _ _).trans_lt (half_lt_self hr_e)))
        hw_ne
      refine ⟨shift w, Metric.mem_ball.2 ?_, t, ht_pos, hP_t, hdist_t⟩
      rw [← heq, hdist_shift, hw_dist]; exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  · -- Subcritical (0 < tL + tR)
    intro hsub
    refine ⟨fun z hz p hstay_P ↦ ?_, ?_⟩
    · obtain ⟨q, _, _, _, hq_P⟩ := conj_orbit_of_stay hρ hμ P hP_closed hconj p hstay_P
      exact (Dynamics.isEmpty_closedOrbit_planarTwoZoneFlow_of_nonneg_of_add_pos
        htL₁ htL₂ htR₁ htR₂ hsub (sub_nonneg.2 hz)).false (Flow.ClosedOrbit.mk q)
    · obtain ⟨c₁, hc₁_prim, -, _⟩ :=
        Dynamics.existsUnique_primitive_closedOrbit_planarTwoZoneFlow_of_neg_of_add_pos
          htL₁ htL₂ htR₁ htR₂ hsub (by norm_num : (-1 : ℝ) < 0)
      obtain ⟨R₁, hR₁_pos, hR₁_bound⟩ := hw_bound c₁
      set δ := (μ - ρ) / (3 * R₁)
      have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
      set ε₀ := (μ - ρ) / 3
      have hε₀_pos : 0 < ε₀ := div_pos (by linarith) (by norm_num)
      refine ⟨δ, hδ_pos, ε₀, hε₀_pos, c₁, hc₁_prim, fun z hz ↦ ?_⟩
      have hz_neg : z - zc < 0 := sub_neg.2 hz.2
      have hzn_pos : 0 < -(z - zc) := neg_pos.2 hz_neg
      have habs_eq : |z - zc| = -(z - zc) := abs_of_neg hz_neg
      have hscale_mul : -(z - zc) * (-1) = z - zc := by ring
      obtain ⟨cz, hcz_prim, _, hcz_all⟩ :=
        Dynamics.existsUnique_primitive_closedOrbit_planarTwoZoneFlow_of_neg_of_add_pos
          htL₁ htL₂ htR₁ htR₂ hsub hz_neg
      have hcz_scale :
          cz.support = (fun w : EuclideanSpace ℝ (Fin 2) ↦ |z - zc| • w) '' c₁.support ∧
          cz.minimalPeriod = c₁.minimalPeriod := by
        rw [habs_eq]
        exact hscale_sup hzn_pos hscale_mul c₁ cz hcz_all
      have hcz_stay : ∀ w ∈ cz.support, |w.ofLp 0| < μ - ρ := by
        intro w hw; rw [hcz_scale.1] at hw; obtain ⟨w₁, hw₁, rfl⟩ := hw
        have hw₁_x : |w₁.ofLp 0| < R₁ := (PiLp.norm_apply_le w₁ 0).trans_lt (hR₁_bound w₁ hw₁)
        rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (abs_nonneg _), habs_eq]
        have hlt1 : -(z - zc) * R₁ < (μ - ρ) / 3 := by
          have := (lt_div_iff₀ (by positivity : 0 < 3 * R₁)).1 (show zc - z < δ by linarith [hz.1])
          linarith
        calc -(z - zc) * |w₁.ofLp 0|
            ≤ -(z - zc) * R₁ := mul_le_mul_of_nonneg_left hw₁_x.le hzn_pos.le
          _ < (μ - ρ) / 3 := hlt1
          _ < μ - ρ := by linarith
      obtain ⟨c, hc_prim, hc_sup, hc_min, hc_uniq⟩ := lift_closedOrbit_of_stay hρ hμ P hP_closed
        hP_ball hconj cz hcz_stay hcz_all
      have hc_sup' : c.support = shift '' cz.support := hc_sup
      have hunstab := (Dynamics.orbitalUnstable_closedOrbit_planarTwoZoneFlow_of_neg_of_add_pos
        htL₁ htL₂ htR₁ htR₂ hsub hz_neg cz).1
      refine ⟨c, hc_prim, by rw [hc_sup, hcz_scale.1], hc_min.trans hcz_scale.2, hc_uniq,
        fun η hη ↦ ?_⟩
      obtain ⟨w, hw_dist, T, hT_pos, hw_esc⟩ := hunstab (min η (ε₀ / 2))
        (lt_min hη (half_pos hε₀_pos)) (ε₀ + 1) (by positivity)
      let φ := Dynamics.planarTwoZoneFlow tL tR (z - zc)
      have hcz_ne : cz.support.Nonempty := by
        obtain ⟨q, hq⟩ := Flow.ClosedOrbit.mk_surjective cz
        rw [← hq, Flow.ClosedOrbit.support_mk]; exact ⟨q.point, Flow.mem_orbit_self _ _⟩
      let f : ℝ → ℝ := fun t ↦ Metric.infDist (φ t w) cz.support
      have hf_cont : Continuous f := (Metric.continuous_infDist_pt (s := cz.support)).comp
        (φ.continuous continuous_id' continuous_const)
      set S : Set ℝ := { t : ℝ | 0 ≤ t ∧ ε₀ ≤ f t }
      have hS_ne : S.Nonempty := ⟨T, hT_pos.le, by linarith⟩
      have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
      have hS_eq : Ici (0 : ℝ) ∩ (f ⁻¹' Ici ε₀) = S := by ext t; rfl
      have hS_closed : IsClosed S := hS_eq ▸ isClosed_Ici.inter (isClosed_Ici.preimage hf_cont)
      set t_ex := sInf S
      have ht_mem : t_ex ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have hf0 : f 0 < ε₀ := by
        simpa [f, φ, Flow.map_zero_apply] using
          lt_trans (lt_of_lt_of_le hw_dist (min_le_right _ _)) (half_lt_self hε₀_pos)
      have ht_pos : 0 < t_ex :=
        ht_mem.1.lt_of_ne fun h0 ↦ by rw [← h0] at ht_mem; linarith [ht_mem.2]
      have hle_ex : ∀ s ∈ Icc 0 t_ex, f s ≤ ε₀ := fun s hs ↦ by
        rcases hs.2.eq_or_lt with rfl | hlt
        · by_contra! hgt
          obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc ht_mem.1 hf_cont.continuousOn
            ⟨hf0.le, hgt.le⟩
          have hr_le : t_ex ≤ r := csInf_le hS_bdd ⟨hr_mem.1, hr_eq.ge⟩
          have hne : r ≠ t_ex := fun h ↦ by rw [h] at hr_eq; linarith
          exact hne (le_antisymm hr_mem.2 hr_le)
        · by_contra! hgt; exact notMem_of_lt_csInf hlt hS_bdd ⟨hs.1, hgt.le⟩
      have hstay_P : ∀ s ∈ Icc 0 t_ex, P ((φ s w).ofLp 0 + zc) := fun s hs ↦ by
        have hlt : f s < ε₀ + (μ - ρ) / 6 := (hle_ex s hs).trans_lt (by linarith)
        obtain ⟨q, hq_mem, hq_dist⟩ := (Metric.infDist_lt_iff hcz_ne).1 hlt
        have hq_x : |q.ofLp 0| < (μ - ρ) / 3 := by
          rw [hcz_scale.1] at hq_mem; obtain ⟨w₁, hw₁, rfl⟩ := hq_mem
          have hw₁_x : |w₁.ofLp 0| < R₁ := (PiLp.norm_apply_le w₁ 0).trans_lt (hR₁_bound w₁ hw₁)
          rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (abs_nonneg _), habs_eq]
          have hlt1 : -(z - zc) * R₁ < (μ - ρ) / 3 := by
            have := (lt_div_iff₀ (by positivity : 0 < 3 * R₁)).1
              (show zc - z < δ by linarith [hz.1])
            linarith
          exact (mul_le_mul_of_nonneg_left hw₁_x.le hzn_pos.le).trans_lt hlt1
        have hdx : |(φ s w).ofLp 0 - q.ofLp 0| ≤ dist (φ s w) q := by
          simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (φ s w - q) 0
        have habs : |(φ s w).ofLp 0| < μ - ρ := by
          calc |(φ s w).ofLp 0| ≤ |(φ s w).ofLp 0 - q.ofLp 0| + |q.ofLp 0| := by
                simpa [sub_add_cancel] using abs_add_le ((φ s w).ofLp 0 - q.ofLp 0) (q.ofLp 0)
            _ < (ε₀ + (μ - ρ) / 6) + (μ - ρ) / 3 := add_lt_add (hdx.trans_lt hq_dist) hq_x
            _ < μ - ρ := by dsimp [ε₀]; linarith
        exact hP_ball _ habs
      have hfl_all : ∀ s ∈ Icc 0 t_ex, threeRegionFastFlow m k ρ μ z hρ hμ s (shift w) =
          shift (φ s w) := fun s hs ↦ hconj fun q hq ↦ by
        rw [uIcc_of_le hs.1] at hq
        exact hstay_P q ⟨hq.1, hq.2.trans hs.2⟩
      refine ⟨shift w, ?_, t_ex, ht_pos,
        fun s hs ↦ by rw [hfl_all s hs, hshift_x]; exact hstay_P s hs, ?_⟩
      · rw [hc_sup', hinfDist_shift]; exact hw_dist.trans_le (min_le_left _ _)
      · rw [hfl_all t_ex ⟨ht_pos.le, le_rfl⟩, hc_sup', hinfDist_shift]; exact ht_mem.2
  · -- Supercritical (tL + tR < 0)
    intro hsup
    refine ⟨fun z hz p hstay_P ↦ ?_, ?_⟩
    · obtain ⟨q, _, _, _, hq_P⟩ := conj_orbit_of_stay hρ hμ P hP_closed hconj p hstay_P
      exact (Dynamics.isEmpty_closedOrbit_planarTwoZoneFlow_of_nonpos_of_add_neg
        htL₁ htL₂ htR₁ htR₂ hsup (sub_nonpos.2 hz)).false (Flow.ClosedOrbit.mk q)
    · obtain ⟨c₁, hc₁_prim, -, _⟩ :=
        Dynamics.existsUnique_primitive_closedOrbit_planarTwoZoneFlow_of_pos_of_add_neg
          htL₁ htL₂ htR₁ htR₂ hsup (by norm_num : (0 : ℝ) < 1)
      obtain ⟨R₁, hR₁_pos, hR₁_bound⟩ := hw_bound c₁
      set δ := (μ - ρ) / (3 * R₁)
      have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
      set ε_stay := (μ - ρ) / 3
      have hε_stay : 0 < ε_stay := div_pos (by linarith) (by norm_num)
      refine ⟨δ, hδ_pos, c₁, hc₁_prim, fun z hz ↦ ?_⟩
      have hz_pos : 0 < z - zc := sub_pos.2 hz.1
      have habs_eq : |z - zc| = z - zc := abs_of_pos hz_pos
      have hscale_mul : (z - zc) * 1 = z - zc := mul_one _
      obtain ⟨cz, hcz_prim, _, hcz_all⟩ :=
        Dynamics.existsUnique_primitive_closedOrbit_planarTwoZoneFlow_of_pos_of_add_neg
          htL₁ htL₂ htR₁ htR₂ hsup hz_pos
      have hcz_scale :
          cz.support = (fun w : EuclideanSpace ℝ (Fin 2) ↦ |z - zc| • w) '' c₁.support ∧
          cz.minimalPeriod = c₁.minimalPeriod := by
        rw [habs_eq]
        exact hscale_sup hz_pos hscale_mul c₁ cz hcz_all
      have hcz_x_bound : ∀ w ∈ cz.support, |w.ofLp 0| < (μ - ρ) / 3 := by
        intro w hw; rw [hcz_scale.1] at hw; obtain ⟨w₁, hw₁, rfl⟩ := hw
        have hw₁_x : |w₁.ofLp 0| < R₁ := (PiLp.norm_apply_le w₁ 0).trans_lt (hR₁_bound w₁ hw₁)
        rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (abs_nonneg _), habs_eq]
        have hlt1 : (z - zc) * R₁ < (μ - ρ) / 3 := by
          have := (lt_div_iff₀ (by positivity : 0 < 3 * R₁)).1 (show z - zc < δ by linarith [hz.2])
          linarith
        exact (mul_le_mul_of_nonneg_left hw₁_x.le hz_pos.le).trans_lt hlt1
      obtain ⟨c, hc_prim, hc_sup, hc_min, hc_uniq⟩ := lift_closedOrbit_of_stay hρ hμ P hP_closed
        hP_ball hconj cz (fun w hw ↦ (hcz_x_bound w hw).trans (by linarith)) hcz_all
      have hc_sup' : c.support = shift '' cz.support := hc_sup
      obtain ⟨hstab_cz, hattr_cz⟩ :=
        Dynamics.orbitalAsympStable_closedOrbit_planarTwoZoneFlow_of_pos_of_add_neg
          htL₁ htL₂ htR₁ htR₂ hsup hz_pos cz
      have hcz_ne : cz.support.Nonempty := by
        obtain ⟨q, hq⟩ := Flow.ClosedOrbit.mk_surjective cz
        rw [← hq, Flow.ClosedOrbit.support_mk]; exact ⟨q.point, Flow.mem_orbit_self _ _⟩
      have hinf_P : ∀ {w : EuclideanSpace ℝ (Fin 2)},
          Metric.infDist w cz.support < ε_stay → P (w.ofLp 0 + zc) := fun {w} hw ↦ by
        obtain ⟨q, hq_mem, hq_dist⟩ := (Metric.infDist_lt_iff hcz_ne).1 hw
        have hdx : |w.ofLp 0 - q.ofLp 0| ≤ dist w q := by
          simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (w - q) 0
        have habs : |w.ofLp 0| < μ - ρ := by
          calc |w.ofLp 0| ≤ |w.ofLp 0 - q.ofLp 0| + |q.ofLp 0| := by
                simpa [sub_add_cancel] using abs_add_le (w.ofLp 0 - q.ofLp 0) (q.ofLp 0)
            _ < ε_stay + (μ - ρ) / 3 := add_lt_add (hdx.trans_lt hq_dist) (hcz_x_bound q hq_mem)
            _ < μ - ρ := by dsimp [ε_stay]; linarith
        exact hP_ball _ habs
      refine ⟨c, hc_prim, by rw [hc_sup, hcz_scale.1], hc_min.trans hcz_scale.2, hc_uniq,
        fun ε hε ↦ ?_, ?_⟩
      · obtain ⟨η, hη, hstab_η⟩ := hstab_cz (min ε ε_stay) (lt_min hε hε_stay)
        refine ⟨η, hη, fun u hu t ht ↦ ?_⟩
        have hu' : Metric.infDist (unshift u) cz.support < η := by
          rwa [← hinfDist_shift cz.support (unshift u), hsurj, ← hc_sup']
        have hstay_all : ∀ s ≥ 0,
            P ((Dynamics.planarTwoZoneFlow tL tR (z - zc) s (unshift u)).ofLp 0 + zc) :=
          fun s hs ↦ hinf_P ((hstab_η (unshift u) hu' s hs).trans_le (min_le_right _ _))
        have hfl := hconj fun s hs ↦ hstay_all s (by rw [uIcc_of_le ht] at hs; exact hs.1)
        change threeRegionFastFlow m k ρ μ z hρ hμ t (shift (unshift u)) =
          shift (Dynamics.planarTwoZoneFlow tL tR (z - zc) t (unshift u)) at hfl
        rw [hsurj] at hfl
        refine ⟨by rw [hfl, hshift_x]; exact hstay_all t ht, ?_⟩
        rw [hfl, hc_sup', hinfDist_shift]
        exact (hstab_η (unshift u) hu' t ht).trans_le (min_le_left _ _)
      · obtain ⟨η_s, hη_s, hstab_s⟩ := hstab_cz ε_stay hε_stay
        obtain ⟨η_a, hη_a, hattr_a⟩ := hattr_cz
        refine ⟨min η_s η_a, lt_min hη_s hη_a, fun u hu ↦ ?_⟩
        have hu' : Metric.infDist (unshift u) cz.support < min η_s η_a := by
          rwa [← hinfDist_shift cz.support (unshift u), hsurj, ← hc_sup']
        have hstay_all : ∀ s ≥ 0,
            P ((Dynamics.planarTwoZoneFlow tL tR (z - zc) s (unshift u)).ofLp 0 + zc) :=
          fun s hs ↦ hinf_P (hstab_s (unshift u) (hu'.trans_le (min_le_left _ _)) s hs)
        have hfl_all : ∀ t ≥ 0, threeRegionFastFlow m k ρ μ z hρ hμ t u =
            shift (Dynamics.planarTwoZoneFlow tL tR (z - zc) t (unshift u)) := fun t ht ↦ by
          have hfl := hconj fun s hs ↦ hstay_all s (by rw [uIcc_of_le ht] at hs; exact hs.1)
          change threeRegionFastFlow m k ρ μ z hρ hμ t (shift (unshift u)) =
            shift (Dynamics.planarTwoZoneFlow tL tR (z - zc) t (unshift u)) at hfl
          rwa [hsurj] at hfl
        refine ⟨fun t ht ↦ by rw [hfl_all t ht, hshift_x]; exact hstay_all t ht, ?_⟩
        exact (hattr_a (unshift u) (hu'.trans_le (min_le_right _ _))).congr'
          ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
            rw [← hinfDist_shift cz.support
              (Dynamics.planarTwoZoneFlow tL tR (z - zc) t (unshift u)),
              ← hc_sup', ← hfl_all t ht])
  · -- Balanced center (tL + tR = 0)
    intro hbal; obtain ⟨htL_eq, htR_eq⟩ := hbal_eq hbal; rw [htL_eq, htR_eq] at hconj
    refine ⟨fun z hz p hstay_P ↦ ?_, ?_⟩
    · obtain ⟨q, _, _, _, _⟩ := conj_orbit_of_stay hρ hμ P hP_closed hconj p hstay_P
      rcases lt_or_gt_of_ne (sub_ne_zero.2 hz) with hz_neg | hz_pos
      · exact (isEmpty_closedOrbit_planarTwoZoneFlow_balanced_pos
          hc0 hc2 (neg_pos.2 hz_neg)).false (Quotient.mk''
          (Dynamics.periodicTrajectoryPlanarTwoZoneFlowReflect ⟨q.point, q.period, q.period_pos,
            by simpa using q.apply_period, by simpa using q.exists_apply_ne⟩))
      · exact (isEmpty_closedOrbit_planarTwoZoneFlow_balanced_pos hc0 hc2 hz_pos).false
          (Flow.ClosedOrbit.mk q)
    · have hc_abs := abs_lt.2 ⟨by linarith, hc2⟩; have hnc_abs := (abs_neg c).symm ▸ hc_abs
      set T₀ := Real.pi / Dynamics.focusFreq (-c) + Real.pi / Dynamics.focusFreq c
      have hT₀_pos : 0 < T₀ := add_pos (div_pos Real.pi_pos (Dynamics.focusFreq_pos hnc_abs))
        (div_pos Real.pi_pos (Dynamics.focusFreq_pos hc_abs))
      refine ⟨(μ - ρ) / (Real.exp (c * T₀) + 1), div_pos (by linarith) (by positivity),
        fun w hw hw_norm ↦ ?_⟩
      rw [hconj fun s hs ↦ ?_, sub_self, (Dynamics.planarTwoZoneFlow_zero_center_of_add_eq_zero
        hnc_abs hc_abs (neg_add_cancel c) hw).1]
      rw [sub_self]; rw [uIcc_of_le hT₀_pos.le] at hs
      have h2 : |(Dynamics.planarTwoZoneFlow (-c) c 0 s w).ofLp 0| ≤ Real.exp (c * T₀) * ‖w‖ :=
        (Real.norm_eq_abs _).symm ▸ (PiLp.norm_apply_le _ (0 : Fin 2)).trans
          ((norm_planarTwoZoneFlow_balanced_zero_le hc0 hs.1 w).trans (mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hc0.le)) (norm_nonneg w)))
      exact hP_ball _ (by nlinarith [norm_nonneg w, (lt_div_iff₀ (by positivity)).1 hw_norm])

/-! ### 4. Lemma 5: Bifurcation statements at `z = ρ` and `z = μ` -/

/-- **Lemma 5(a) (`\label{lema:l.hopf}`, lines 516 & 540–547)**: when
`0 < l = threeRegionSlope m k ρ μ` with `ρ < 0 < μ` and `0 < m, k < 2`, a Hopf-like bifurcation
occurs at `z = ρ` in `{x < μ}`:
1. the unique equilibrium `threeRegionFastEq` switches from Lyapunov stable and locally attracting
   for `z ∈ (ρ - (μ - ρ)/2, ρ)` to Lyapunov unstable for `z ∈ (ρ, ρ + (μ - ρ)/2)`;
2. if `0 < l - m` (**subcritical**), no periodic orbit exists in `{x < μ}` for `z ≥ ρ`, and for
   `z ∈ (ρ - δ, ρ)` there exists a unique (in `{x < μ}`), linearly scaling, constant-period,
   orbitally unstable limit cycle;
3. if `l - m < 0` (**supercritical**), no periodic orbit exists in `{x < μ}` for `z ≤ ρ`, and for
   `z ∈ (ρ, ρ + δ)` there exists a unique (in `{x < μ}`), linearly scaling, constant-period,
   orbitally asymptotically stable limit cycle;
4. if `l - m = 0` (`PDTV.tex:547`), `z = ρ` is a local center and no `{x < μ}`-confined cycle
   exists for `z ≠ ρ`. -/
theorem lemma_hopf_like_bifurcation_left {m k ρ μ : ℝ}
    (hρ : ρ < 0) (hμ : 0 < μ) (hm0 : 0 < m) (hm2 : m < 2) (hk0 : 0 < k) (hk2 : k < 2)
    (hl : 0 < threeRegionSlope m k ρ μ) :
    let l := threeRegionSlope m k ρ μ
    let shiftL : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun u ↦ WithLp.toLp 2 ![u.ofLp 0 + ρ, u.ofLp 1 - m * ρ]
    (∀ z ∈ Ioo (ρ - (μ - ρ) / 2) ρ,
      (∀ ε > 0, ∃ δ > 0, ∀ u ∈ Metric.ball (threeRegionFastEq m k ρ μ z) δ,
        ∀ t ≥ 0, (threeRegionFastFlow m k ρ μ z hρ hμ t u).ofLp 0 < μ ∧
          threeRegionFastFlow m k ρ μ z hρ hμ t u ∈
            Metric.ball (threeRegionFastEq m k ρ μ z) ε) ∧
      (∃ δ > 0, ∀ u ∈ Metric.ball (threeRegionFastEq m k ρ μ z) δ,
        (∀ t ≥ 0, (threeRegionFastFlow m k ρ μ z hρ hμ t u).ofLp 0 < μ) ∧
        Tendsto (fun t ↦ threeRegionFastFlow m k ρ μ z hρ hμ t u) atTop
          (𝓝 (threeRegionFastEq m k ρ μ z)))) ∧
    (∀ z ∈ Ioo ρ (ρ + (μ - ρ) / 2),
      (∀ u ∈ Metric.ball (threeRegionFastEq m k ρ μ z) ((z - ρ) / 2),
        u ≠ threeRegionFastEq m k ρ μ z →
        ∃ t > 0, (∀ s ∈ Icc 0 t, (threeRegionFastFlow m k ρ μ z hρ hμ s u).ofLp 0 < μ) ∧
          (z - ρ) / 2 ≤ dist (threeRegionFastFlow m k ρ μ z hρ hμ t u)
            (threeRegionFastEq m k ρ μ z)) ∧
      (∀ δ > 0, ∃ u ∈ Metric.ball (threeRegionFastEq m k ρ μ z) δ,
        ∃ t > 0, (∀ s ∈ Icc 0 t, (threeRegionFastFlow m k ρ μ z hρ hμ s u).ofLp 0 < μ) ∧
          (z - ρ) / 2 ≤ dist (threeRegionFastFlow m k ρ μ z hρ hμ t u)
            (threeRegionFastEq m k ρ μ z))) ∧
    (0 < l - m →
      (∀ z ≥ ρ, ∀ p : Flow.PeriodicTrajectory (threeRegionFastFlow m k ρ μ z hρ hμ),
        ¬ ∀ t : ℝ, (threeRegionFastFlow m k ρ μ z hρ hμ t p.point).ofLp 0 < μ) ∧
      ∃ δ > 0, ∃ ε₀ > 0, ∃ c₁ : Flow.ClosedOrbit (Dynamics.planarTwoZoneFlow (-m) l (-1)),
        c₁.IsPrimitive ∧
        ∀ z ∈ Ioo (ρ - δ) ρ,
          ∃ c : Flow.ClosedOrbit (threeRegionFastFlow m k ρ μ z hρ hμ), c.IsPrimitive ∧
            c.support = shiftL '' ((fun w : EuclideanSpace ℝ (Fin 2) ↦ |z - ρ| • w) '' c₁.support) ∧
            c.minimalPeriod = c₁.minimalPeriod ∧
            (∀ c' : Flow.ClosedOrbit (threeRegionFastFlow m k ρ μ z hρ hμ),
              (∀ u ∈ c'.support, u.ofLp 0 < μ) →
              c'.support = c.support ∧ c'.minimalPeriod = c.minimalPeriod ∧
              (c'.IsPrimitive → c' = c)) ∧
            (∀ η > 0, ∃ u : EuclideanSpace ℝ (Fin 2), Metric.infDist u c.support < η ∧
              ∃ t > 0, (∀ s ∈ Icc 0 t, (threeRegionFastFlow m k ρ μ z hρ hμ s u).ofLp 0 < μ) ∧
                ε₀ ≤ Metric.infDist (threeRegionFastFlow m k ρ μ z hρ hμ t u) c.support)) ∧
    (l - m < 0 →
      (∀ z ≤ ρ, ∀ p : Flow.PeriodicTrajectory (threeRegionFastFlow m k ρ μ z hρ hμ),
        ¬ ∀ t : ℝ, (threeRegionFastFlow m k ρ μ z hρ hμ t p.point).ofLp 0 < μ) ∧
      ∃ δ > 0, ∃ c₁ : Flow.ClosedOrbit (Dynamics.planarTwoZoneFlow (-m) l 1), c₁.IsPrimitive ∧
        ∀ z ∈ Ioo ρ (ρ + δ),
          ∃ c : Flow.ClosedOrbit (threeRegionFastFlow m k ρ μ z hρ hμ), c.IsPrimitive ∧
            c.support = shiftL '' ((fun w : EuclideanSpace ℝ (Fin 2) ↦ |z - ρ| • w) '' c₁.support) ∧
            c.minimalPeriod = c₁.minimalPeriod ∧
            (∀ c' : Flow.ClosedOrbit (threeRegionFastFlow m k ρ μ z hρ hμ),
              (∀ u ∈ c'.support, u.ofLp 0 < μ) →
              c'.support = c.support ∧ c'.minimalPeriod = c.minimalPeriod ∧
              (c'.IsPrimitive → c' = c)) ∧
            (∀ ε > 0, ∃ η > 0, ∀ u : EuclideanSpace ℝ (Fin 2), Metric.infDist u c.support < η →
              ∀ t ≥ 0, (threeRegionFastFlow m k ρ μ z hρ hμ t u).ofLp 0 < μ ∧
                Metric.infDist (threeRegionFastFlow m k ρ μ z hρ hμ t u) c.support < ε) ∧
            (∃ η > 0, ∀ u : EuclideanSpace ℝ (Fin 2), Metric.infDist u c.support < η →
              (∀ t ≥ 0, (threeRegionFastFlow m k ρ μ z hρ hμ t u).ofLp 0 < μ) ∧
              Tendsto (fun t ↦ Metric.infDist (threeRegionFastFlow m k ρ μ z hρ hμ t u) c.support)
                atTop (𝓝 0))) ∧
    (l - m = 0 → (∀ z : ℝ, z ≠ ρ →
      ∀ p : Flow.PeriodicTrajectory (threeRegionFastFlow m k ρ μ z hρ hμ),
        ¬ ∀ t : ℝ, (threeRegionFastFlow m k ρ μ z hρ hμ t p.point).ofLp 0 < μ) ∧
      ∃ δ > 0, ∀ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 → ‖w‖ < δ →
        threeRegionFastFlow m k ρ μ ρ hρ hμ
          (Real.pi / Dynamics.focusFreq (-m) + Real.pi / Dynamics.focusFreq m) (shiftL w) =
            shiftL w) := by
  intro l shiftL; rw [show l - m = -m + l by ring]
  have heq_shift : ∀ z : ℝ, z < μ →
      WithLp.toLp 2 ![(Dynamics.planarTwoZoneEq (-m) l (z - ρ)).ofLp 0 + ρ,
        (Dynamics.planarTwoZoneEq (-m) l (z - ρ)).ofLp 1 + -(m * ρ)] =
        threeRegionFastEq m k ρ μ z := fun z hz ↦ by
    apply euclideanTwo_ext
    · simp
    · change (Dynamics.planarTwoZoneEq (-m) l (z - ρ)).ofLp 1 + -(m * ρ) =
          (threeRegionFastEq m k ρ μ z).ofLp 1
      rw [Dynamics.planarTwoZoneEq_ofLp_one, threeRegionFastEq_ofLp_one]
      rcases le_or_gt z ρ with hzr | hzr
      · rw [Dynamics.planarTwoZoneSlope_of_nonpos (sub_nonpos.2 hzr),
          threeRegionMap_of_le_left (hρ.trans hμ) hzr]; ring
      · rw [Dynamics.planarTwoZoneSlope_of_nonneg (sub_nonneg.2 hzr.le),
          threeRegionMap_of_mem_Icc (hρ.trans hμ) ⟨hzr.le, hz.le⟩]
        dsimp [l]
        linear_combination
          -threeRegionSlope_mul_left_add_intercept (m := m) (k := k) (hρ.trans hμ)
  simpa only [shiftL, sub_eq_add_neg] using hopf_like_bifurcation_branch
    (m := m) (k := k) (tL := -m) (tR := l) (zc := ρ) (yc := -(m * ρ)) (c := m) hρ hμ
    (by linarith) (neg_lt_zero.2 hm0) hl
    ((threeRegionSlope_convex_bounds hm0 hm2 hk0 hk2 hρ hμ).2.2.1.trans hk2) hm0 hm2
    (fun h ↦ ⟨rfl, by linarith⟩) (· < μ) (by simp only [not_lt]; exact isClosed_Ici)
    (fun x hx ↦ by linarith [le_abs_self x])
    (fun {_ _ _} hmem ↦ by
      simpa only [sub_eq_add_neg] using threeRegionFastFlow_conj_left hρ hμ _ hmem)
    heq_shift

/-- **Lemma 5(b) (`\label{lema:l.hopf}`, lines 517 & 549)**: when `l = threeRegionSlope m k ρ μ < 0`
with `ρ < 0 < μ` and `0 < m, k < 2`, a Hopf-like bifurcation occurs at `z = μ` in `{ρ < x}`:
1. the unique equilibrium `threeRegionFastEq` switches from Lyapunov stable and locally attracting
   for `z ∈ (μ - (μ - ρ)/2, μ)` to Lyapunov unstable for `z ∈ (μ, μ + (μ - ρ)/2)`;
2. if `0 < l + k` (**subcritical**), no periodic orbit exists in `{ρ < x}` for `z ≥ μ`, and for
   `z ∈ (μ - δ, μ)` there exists a unique (in `{ρ < x}`), linearly scaling, constant-period,
   orbitally unstable limit cycle;
3. if `l + k < 0` (**supercritical**), no periodic orbit exists in `{ρ < x}` for `z ≤ μ`, and for
   `z ∈ (μ, μ + δ)` there exists a unique (in `{ρ < x}`), linearly scaling, constant-period,
   orbitally asymptotically stable limit cycle;
4. if `l + k = 0` (`PDTV.tex:547`), `z = μ` is a local center and no `{ρ < x}`-confined cycle
   exists for `z ≠ μ`. -/
theorem lemma_hopf_like_bifurcation_right {m k ρ μ : ℝ}
    (hρ : ρ < 0) (hμ : 0 < μ) (hm0 : 0 < m) (hm2 : m < 2) (hk0 : 0 < k) (hk2 : k < 2)
    (hl : threeRegionSlope m k ρ μ < 0) :
    let l := threeRegionSlope m k ρ μ
    let shiftR : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun u ↦ WithLp.toLp 2 ![u.ofLp 0 + μ, u.ofLp 1 + k * μ]
    (∀ z ∈ Ioo (μ - (μ - ρ) / 2) μ,
      (∀ ε > 0, ∃ δ > 0, ∀ u ∈ Metric.ball (threeRegionFastEq m k ρ μ z) δ,
        ∀ t ≥ 0, ρ < (threeRegionFastFlow m k ρ μ z hρ hμ t u).ofLp 0 ∧
          threeRegionFastFlow m k ρ μ z hρ hμ t u ∈
            Metric.ball (threeRegionFastEq m k ρ μ z) ε) ∧
      (∃ δ > 0, ∀ u ∈ Metric.ball (threeRegionFastEq m k ρ μ z) δ,
        (∀ t ≥ 0, ρ < (threeRegionFastFlow m k ρ μ z hρ hμ t u).ofLp 0) ∧
        Tendsto (fun t ↦ threeRegionFastFlow m k ρ μ z hρ hμ t u) atTop
          (𝓝 (threeRegionFastEq m k ρ μ z)))) ∧
    (∀ z ∈ Ioo μ (μ + (μ - ρ) / 2),
      (∀ u ∈ Metric.ball (threeRegionFastEq m k ρ μ z) ((z - μ) / 2),
        u ≠ threeRegionFastEq m k ρ μ z →
        ∃ t > 0, (∀ s ∈ Icc 0 t, ρ < (threeRegionFastFlow m k ρ μ z hρ hμ s u).ofLp 0) ∧
          (z - μ) / 2 ≤ dist (threeRegionFastFlow m k ρ μ z hρ hμ t u)
            (threeRegionFastEq m k ρ μ z)) ∧
      (∀ δ > 0, ∃ u ∈ Metric.ball (threeRegionFastEq m k ρ μ z) δ,
        ∃ t > 0, (∀ s ∈ Icc 0 t, ρ < (threeRegionFastFlow m k ρ μ z hρ hμ s u).ofLp 0) ∧
          (z - μ) / 2 ≤ dist (threeRegionFastFlow m k ρ μ z hρ hμ t u)
            (threeRegionFastEq m k ρ μ z))) ∧
    (0 < l + k →
      (∀ z ≥ μ, ∀ p : Flow.PeriodicTrajectory (threeRegionFastFlow m k ρ μ z hρ hμ),
        ¬ ∀ t : ℝ, ρ < (threeRegionFastFlow m k ρ μ z hρ hμ t p.point).ofLp 0) ∧
      ∃ δ > 0, ∃ ε₀ > 0, ∃ c₁ : Flow.ClosedOrbit (Dynamics.planarTwoZoneFlow l k (-1)),
        c₁.IsPrimitive ∧
        ∀ z ∈ Ioo (μ - δ) μ,
          ∃ c : Flow.ClosedOrbit (threeRegionFastFlow m k ρ μ z hρ hμ), c.IsPrimitive ∧
            c.support = shiftR '' ((fun w : EuclideanSpace ℝ (Fin 2) ↦ |z - μ| • w) '' c₁.support) ∧
            c.minimalPeriod = c₁.minimalPeriod ∧
            (∀ c' : Flow.ClosedOrbit (threeRegionFastFlow m k ρ μ z hρ hμ),
              (∀ u ∈ c'.support, ρ < u.ofLp 0) →
              c'.support = c.support ∧ c'.minimalPeriod = c.minimalPeriod ∧
              (c'.IsPrimitive → c' = c)) ∧
            (∀ η > 0, ∃ u : EuclideanSpace ℝ (Fin 2), Metric.infDist u c.support < η ∧
              ∃ t > 0, (∀ s ∈ Icc 0 t, ρ < (threeRegionFastFlow m k ρ μ z hρ hμ s u).ofLp 0) ∧
                ε₀ ≤ Metric.infDist (threeRegionFastFlow m k ρ μ z hρ hμ t u) c.support)) ∧
    (l + k < 0 →
      (∀ z ≤ μ, ∀ p : Flow.PeriodicTrajectory (threeRegionFastFlow m k ρ μ z hρ hμ),
        ¬ ∀ t : ℝ, ρ < (threeRegionFastFlow m k ρ μ z hρ hμ t p.point).ofLp 0) ∧
      ∃ δ > 0, ∃ c₁ : Flow.ClosedOrbit (Dynamics.planarTwoZoneFlow l k 1), c₁.IsPrimitive ∧
        ∀ z ∈ Ioo μ (μ + δ),
          ∃ c : Flow.ClosedOrbit (threeRegionFastFlow m k ρ μ z hρ hμ), c.IsPrimitive ∧
            c.support = shiftR '' ((fun w : EuclideanSpace ℝ (Fin 2) ↦ |z - μ| • w) '' c₁.support) ∧
            c.minimalPeriod = c₁.minimalPeriod ∧
            (∀ c' : Flow.ClosedOrbit (threeRegionFastFlow m k ρ μ z hρ hμ),
              (∀ u ∈ c'.support, ρ < u.ofLp 0) →
              c'.support = c.support ∧ c'.minimalPeriod = c.minimalPeriod ∧
              (c'.IsPrimitive → c' = c)) ∧
            (∀ ε > 0, ∃ η > 0, ∀ u : EuclideanSpace ℝ (Fin 2), Metric.infDist u c.support < η →
              ∀ t ≥ 0, ρ < (threeRegionFastFlow m k ρ μ z hρ hμ t u).ofLp 0 ∧
                Metric.infDist (threeRegionFastFlow m k ρ μ z hρ hμ t u) c.support < ε) ∧
            (∃ η > 0, ∀ u : EuclideanSpace ℝ (Fin 2), Metric.infDist u c.support < η →
              (∀ t ≥ 0, ρ < (threeRegionFastFlow m k ρ μ z hρ hμ t u).ofLp 0) ∧
              Tendsto (fun t ↦ Metric.infDist (threeRegionFastFlow m k ρ μ z hρ hμ t u) c.support)
                atTop (𝓝 0))) ∧
    (l + k = 0 → (∀ z : ℝ, z ≠ μ →
      ∀ p : Flow.PeriodicTrajectory (threeRegionFastFlow m k ρ μ z hρ hμ),
        ¬ ∀ t : ℝ, ρ < (threeRegionFastFlow m k ρ μ z hρ hμ t p.point).ofLp 0) ∧
      ∃ δ > 0, ∀ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 → ‖w‖ < δ →
        threeRegionFastFlow m k ρ μ μ hρ hμ
          (Real.pi / Dynamics.focusFreq (-k) + Real.pi / Dynamics.focusFreq k) (shiftR w) =
            shiftR w) := by
  intro l shiftR
  have heq_shift : ∀ z : ℝ, ρ < z →
      WithLp.toLp 2 ![(Dynamics.planarTwoZoneEq l k (z - μ)).ofLp 0 + μ,
        (Dynamics.planarTwoZoneEq l k (z - μ)).ofLp 1 + k * μ] =
        threeRegionFastEq m k ρ μ z := fun z hz ↦ by
    apply euclideanTwo_ext
    · simp
    · change (Dynamics.planarTwoZoneEq l k (z - μ)).ofLp 1 + k * μ =
          (threeRegionFastEq m k ρ μ z).ofLp 1
      rw [Dynamics.planarTwoZoneEq_ofLp_one, threeRegionFastEq_ofLp_one]
      rcases le_or_gt z μ with hzm | hzm
      · rw [Dynamics.planarTwoZoneSlope_of_nonpos (sub_nonpos.2 hzm),
          threeRegionMap_of_mem_Icc (hρ.trans hμ) ⟨hz.le, hzm⟩]
        dsimp [l]
        linear_combination
          -threeRegionSlope_mul_right_add_intercept (m := m) (k := k) (hρ.trans hμ)
      · rw [Dynamics.planarTwoZoneSlope_of_nonneg (sub_nonneg.2 hzm.le),
          threeRegionMap_of_ge_right (hρ.trans hμ) hzm.le]; ring
  exact hopf_like_bifurcation_branch (m := m) (k := k) (tL := l) (tR := k)
    (zc := μ) (yc := k * μ) (c := k) hρ hμ
    (by obtain ⟨_, _, _, _⟩ := threeRegionSlope_convex_bounds hm0 hm2 hk0 hk2 hρ hμ; linarith)
    hl hk0 hk2 hk0 hk2 (fun h ↦ ⟨by linarith, rfl⟩)
    (ρ < ·) (by simp only [not_lt]; exact isClosed_Iic) (fun x hx ↦ by linarith [neg_abs_le x])
    (fun {_ _ _} hmem ↦ threeRegionFastFlow_conj_right hρ hμ _ hmem) heq_shift

end Papers.arxiv_2111_12416

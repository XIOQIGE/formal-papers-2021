module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justus Carlisle, Kyle Hammer, Robert
   Hingtgen, Gabriel Martins, "Skateboard Tricks and Topological Flips", arXiv:2108.06307 (v1),
   https://arxiv.org/abs/2108.06307. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06307.Framework
public import Papers.arxiv_2108_06307.Quaternions
public import Papers.arxiv_2108_06307.Homotopies
public import Papers.arxiv_2108_06307.Stabilization

/-!
# Wobbling 360 Shove-it and Axis Stabilization

This module formalizes the second part of Section 9 (``) of *Skateboard
Tricks and Topological Flips* (`arXiv:2108.06307v1`) under standard Lean axioms: the wobbling
360 shove-it with time-varying rotation axis $\mathbf{k}_{a,\omega}(t)$, its avoidance of
$C^\perp_{-\mathbf{k}}$ for $0 \le a < 1$ (and intersection at $a = 1, t = 1/2$), the explicit
stabilization homotopy obtained from `deformRetract OrthoBasis3.wobble`, and the complete homotopy
deforming the wobbling 360 shove-it into the standard 360 shove-it.

## Main declarations

* `Papers.arxiv_2108_06307.wobbleAxis`, `Papers.arxiv_2108_06307.norm_wobbleAxis`,
  `Papers.arxiv_2108_06307.wobbleQuat`, `Papers.arxiv_2108_06307.wobbleShoveIt360`:
  the wobbling rotation axis $\mathbf{k}_{a,\omega}(t)$, its unit quaternion lift, and the
  resulting topological flip $R_{a,\omega}(t)$.
* `Papers.arxiv_2108_06307.wobbleShoveIt360_notMem_perpCircle`,
  `Papers.arxiv_2108_06307.wobbleShoveIt360_one_half_mem_perpCircle`:
  sharp avoidance of $C^\perp_{-\mathbf{k}}$ for $0 \le a < 1$ and intersection at $a = 1$,
  $t = 1/2$.
* `Papers.arxiv_2108_06307.wobble_n_eq`, `Papers.arxiv_2108_06307.retractScale_wobbleQuat`,
  `Papers.arxiv_2108_06307.wobbleStabilizedShoveIt`,
  `Papers.arxiv_2108_06307.wobbleHomotopy`,
  `Papers.arxiv_2108_06307.wobbleHomotopy_eq_deformRetract`:
  the explicit Section 9 stabilization homotopy and its identification with the general
  deformation retraction $\rho \circ F(s, \alpha(t))$.
* `Papers.arxiv_2108_06307.wobbleReparamHomotopy`,
  `Papers.arxiv_2108_06307.wobble_homotopic_shoveIt360`:
  angular-velocity reparametrization and full homotopy from `wobbleShoveIt360` to `shoveIt360`.

## Source correspondence

* Section 9 (``):
  - Wobbling axis $\mathbf{k}_{a,\omega}(t)$ and curve $R(t)$: `wobbleAxis`, `wobbleQuat`,
    `wobbleShoveIt360`.
  - Rescaling factor $n(s, t)$ and explicit homotopy $H(s, t)$: `wobble_n_eq`,
    `retractScale_wobbleQuat`, `wobbleHomotopy`, `wobbleHomotopy_eq_deformRetract`,
    `wobble_homotopic_shoveIt360`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_06307

noncomputable section

open Matrix Real Set Topology
open scoped InnerProductSpace RealInnerProductSpace unitInterval

/-! ### Wobbling 360 Shove-it -/

/-- Wobbling rotation axis
$\mathbf{k}_{a,\omega}(t) = a\cos(2\pi\omega t)\mathbf{i} + a\sin(2\pi\omega t)\mathbf{j} -
\sqrt{1-a^2}\mathbf{k}$. -/
def wobbleAxis (a ω : ℝ) (t : unitInterval) : PureQuat :=
  PureQuat.mk (a * Real.cos (2 * π * ω * t)) (a * Real.sin (2 * π * ω * t))
    (-Real.sqrt (1 - a ^ 2))

@[simp]
theorem coe_wobbleAxis (a ω : ℝ) (t : unitInterval) :
    (wobbleAxis a ω t : Quaternion ℝ) =
      ⟨0, a * Real.cos (2 * π * ω * t), a * Real.sin (2 * π * ω * t),
        -Real.sqrt (1 - a ^ 2)⟩ := rfl

/-- For `0 ≤ a ≤ 1`, the wobbling axis $\mathbf{k}_{a,\omega}(t)$ is a unit imaginary
quaternion. -/
theorem norm_wobbleAxis (a ω : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (t : unitInterval) :
    ‖(wobbleAxis a ω t : Quaternion ℝ)‖ = 1 := by
  have ha_sq : 0 ≤ 1 - a ^ 2 := by nlinarith
  have hnsq : Quaternion.normSq (wobbleAxis a ω t : Quaternion ℝ) = 1 := by
    rw [Quaternion.normSq_def', coe_wobbleAxis]
    simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_add, neg_sq]
    rw [Real.sq_sqrt ha_sq]; linear_combination a ^ 2 * Real.cos_sq_add_sin_sq (2 * π * ω * t)
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, hnsq, Real.sqrt_one]

/-- Unit quaternion lift $\cos(\pi t) + \sin(\pi t)\mathbf{k}_{a,\omega}(t)$ of the wobbling
360 shove-it. -/
def wobbleQuat (a ω : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (t : unitInterval) : Sphere3 :=
  unitQuatAxisAngle (wobbleAxis a ω t) (norm_wobbleAxis a ω ha0 ha1 t) (π * t)

/-- Componentwise formula for `wobbleQuat`. -/
theorem coe_wobbleQuat (a ω : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (t : unitInterval) :
    (wobbleQuat a ω ha0 ha1 t : Quaternion ℝ) =
      ⟨Real.cos (π * t), Real.sin (π * t) * (a * Real.cos (2 * π * ω * t)),
       Real.sin (π * t) * (a * Real.sin (2 * π * ω * t)),
       Real.sin (π * t) * (-Real.sqrt (1 - a ^ 2))⟩ := by
  ext <;> simp [wobbleQuat, coe_unitQuatAxisAngle]

/-- Continuity of `wobbleQuat`. -/
@[continuity, fun_prop]
theorem continuous_wobbleQuat (a ω : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Continuous (wobbleQuat a ω ha0 ha1) := by
  have heq : (fun t ↦ (wobbleQuat a ω ha0 ha1 t : Quaternion ℝ)) = fun t ↦
      ⟨Real.cos (π * t), Real.sin (π * t) * (a * Real.cos (2 * π * ω * t)),
       Real.sin (π * t) * (a * Real.sin (2 * π * ω * t)),
       Real.sin (π * t) * (-Real.sqrt (1 - a ^ 2))⟩ := funext (coe_wobbleQuat a ω ha0 ha1)
  exact Continuous.subtype_mk
    (heq ▸ continuous_quat_mk (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)) _

/-- The wobbling 360 shove-it:
$R_{a,\omega}(t) = \rho(\cos(\pi t) + \sin(\pi t)\mathbf{k}_{a,\omega}(t))$. -/
def wobbleShoveIt360 (a ω : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : TopologicalFlip where
  toContinuousMap := ⟨fun t ↦ rho (wobbleQuat a ω ha0 ha1 t),
    continuous_rho.comp (continuous_wobbleQuat a ω ha0 ha1)⟩
  source' := by
    have hq0 : wobbleQuat a ω ha0 ha1 0 = 1 := by
      apply Subtype.ext; rw [coe_wobbleQuat]; ext <;> simp
    change rho (wobbleQuat a ω ha0 ha1 0) = 1; rw [hq0, map_one]
  target' := by
    left
    have hq1 : wobbleQuat a ω ha0 ha1 1 = -1 := by
      apply Subtype.ext; rw [coe_wobbleQuat]; ext <;> simp
    change rho (wobbleQuat a ω ha0 ha1 1) = 1; rw [hq1, rho_neg, map_one]

@[simp]
theorem wobbleShoveIt360_apply (a ω : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (t : unitInterval) :
    wobbleShoveIt360 a ω ha0 ha1 t = rho (unitQuatAxisAngle (wobbleAxis a ω t)
        (norm_wobbleAxis a ω ha0 ha1 t) (π * t)) := rfl

/-- The wobbling 360 shove-it lands at the identity orientation `1`. -/
theorem wobbleShoveIt360_one (a ω : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    wobbleShoveIt360 a ω ha0 ha1 1 = 1 := by
  have hq1 : wobbleQuat a ω ha0 ha1 1 = -1 := by
    apply Subtype.ext; rw [coe_wobbleQuat]; ext <;> simp
  change rho (wobbleQuat a ω ha0 ha1 1) = 1; rw [hq1, rho_neg, map_one]

/-- Strict positivity of the denominator $1 - a^2 \sin^2(\pi t)$ for $0 \le a < 1$. -/
theorem wobble_denom_pos {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (t : ℝ) :
    0 < 1 - a ^ 2 * Real.sin (π * t) ^ 2 := by
  have ha2 : a ^ 2 < 1 := by nlinarith
  have hs1 : Real.sin (π * t) ^ 2 ≤ 1 := Real.sin_sq_le_one (π * t)
  have hs0 : 0 ≤ Real.sin (π * t) ^ 2 := sq_nonneg _
  nlinarith

/-- For `0 ≤ a < 1`, the wobbling 360 shove-it avoids $C^\perp_{-\mathbf{k}}$. -/
theorem wobbleShoveIt360_notMem_perpCircle (a ω : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (t : unitInterval) : wobbleShoveIt360 a ω ha0 ha1.le t ∉ perpCircleSO3 (-quatK) := by
  rw [wobbleShoveIt360_apply]
  change rho (wobbleQuat a ω ha0 ha1.le t) ∉ perpCircleSO3 (-quatK)
  rw [rho_mem_perpCircleSO3_iff]; rintro ⟨hre, him⟩
  have hre' : Real.cos (π * t) = 0 := by simpa [coe_wobbleQuat] using hre
  have him' : Real.sin (π * t) * Real.sqrt (1 - a ^ 2) = 0 := by
    have h1 : pureQuatCoordEquiv (quatImPure (wobbleQuat a ω ha0 ha1.le t : Quaternion ℝ)) ⬝ᵥ
        pureQuatCoordEquiv (-quatK) = Real.sin (π * t) * Real.sqrt (1 - a ^ 2) := by
      simp [coe_wobbleQuat, dotProduct, Fin.sum_univ_three]
    linarith
  have ha_pos : 0 < Real.sqrt (1 - a ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hsin' : Real.sin (π * t) = 0 := (mul_eq_zero.mp him').resolve_right ha_pos.ne'
  have hcs := Real.cos_sq_add_sin_sq (π * t); rw [hre', hsin'] at hcs; norm_num at hcs

/-- For `0 ≤ a < 1`, the quaternion lift `wobbleQuat` lies in the retraction domain
$D_{-\mathbf{k}}$. -/
theorem wobbleQuat_mem_retractDomain (a ω : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) (t : unitInterval) :
    wobbleQuat a ω ha0 ha1.le t ∈ retractDomainS3 OrthoBasis3.wobble.u := by
  intro hmem
  exact wobbleShoveIt360_notMem_perpCircle a ω ha0 ha1 t
    ((rho_mem_perpCircleSO3_iff (-quatK) (wobbleQuat a ω ha0 ha1.le t)).mpr hmem)

/-- At `a = 1` and `t = 1/2`, the wobbling 360 shove-it meets $C^\perp_{-\mathbf{k}}$. -/
theorem wobbleShoveIt360_one_half_mem_perpCircle (ω : ℝ) :
    wobbleShoveIt360 1 ω zero_le_one le_rfl ⟨1 / 2, by norm_num⟩ ∈ perpCircleSO3 (-quatK) := by
  rw [wobbleShoveIt360_apply]
  change rho (wobbleQuat 1 ω zero_le_one le_rfl ⟨1 / 2, by norm_num⟩) ∈ perpCircleSO3 (-quatK)
  rw [rho_mem_perpCircleSO3_iff]
  refine ⟨?_, ?_⟩
  · have hhalf : π * ((⟨1 / 2, by norm_num⟩ : unitInterval) : ℝ) = π / 2 := by ring
    rw [coe_wobbleQuat]; dsimp only; rw [hhalf, Real.cos_pi_div_two]
  · simp [coe_wobbleQuat, dotProduct, Fin.sum_univ_three]

/-! ### Explicit Stabilization Homotopy and Reparametrization -/

/-- Algebraic identity equating the Section 9 rescaling formula
$1 + \frac{s}{(1/(a\sin(\pi t)))^2 - 1}$ with
$\frac{1 - (1 - s)a^2\sin^2(\pi t)}{1 - a^2\sin^2(\pi t)}$ whenever $a\sin(\pi t) \neq 0$. -/
theorem wobble_n_eq (a s t : ℝ) (has : a * Real.sin (π * t) ≠ 0)
    (hden : 1 - a ^ 2 * Real.sin (π * t) ^ 2 ≠ 0) :
    1 + s / ((1 / (a * Real.sin (π * t))) ^ 2 - 1) =
      (1 - (1 - s) * a ^ 2 * Real.sin (π * t) ^ 2) / (1 - a ^ 2 * Real.sin (π * t) ^ 2) := by
  have ha0 : a ≠ 0 := left_ne_zero_of_mul has
  have hs0 : Real.sin (π * t) ≠ 0 := right_ne_zero_of_mul has
  have hsub : (1 / (a * Real.sin (π * t))) ^ 2 - 1 ≠ 0 := by
    intro h0
    have h1 : (1 - a ^ 2 * Real.sin (π * t) ^ 2) / (a ^ 2 * Real.sin (π * t) ^ 2) = 0 := by
      have heq : (1 / (a * Real.sin (π * t))) ^ 2 - 1 =
          (1 - a ^ 2 * Real.sin (π * t) ^ 2) / (a ^ 2 * Real.sin (π * t) ^ 2) := by field_simp
      rw [← heq]; exact h0
    rcases div_eq_zero_iff.mp h1 with hnum | hden2
    · exact hden hnum
    · exact mul_ne_zero (pow_ne_zero 2 ha0) (pow_ne_zero 2 hs0) hden2
  field_simp; ring

/-- The general rescaling factor `retractScale` evaluated at `OrthoBasis3.wobble` and `wobbleQuat`
equals the explicit Section 9 formula. -/
theorem retractScale_wobbleQuat (a ω : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (s t : unitInterval) :
    retractScale OrthoBasis3.wobble s (wobbleQuat a ω ha0 ha1 t) =
      (1 - (1 - (s : ℝ)) * a ^ 2 * Real.sin (π * t) ^ 2) /
        (1 - a ^ 2 * Real.sin (π * t) ^ 2) := by
  have hx12 : quatAxisCoord OrthoBasis3.wobble (wobbleQuat a ω ha0 ha1 t : Quaternion ℝ) 1 ^ 2 +
      quatAxisCoord OrthoBasis3.wobble (wobbleQuat a ω ha0 ha1 t : Quaternion ℝ) 2 ^ 2 =
      a ^ 2 * Real.sin (π * t) ^ 2 := by
    simp only [quatAxisCoord_apply, OrthoBasis3.wobble_a, OrthoBasis3.wobble_b, coe_wobbleQuat,
      dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, coe_quatI, coe_quatJ, pureQuatCoordEquiv_apply, coe_quatImPure,
      PiLp.toLp_apply]
    linear_combination (a * Real.sin (π * t)) ^ 2 * Real.cos_sq_add_sin_sq (2 * π * ω * t)
  have hx03 : quatAxisCoord OrthoBasis3.wobble (wobbleQuat a ω ha0 ha1 t : Quaternion ℝ) 0 ^ 2 +
      quatAxisCoord OrthoBasis3.wobble (wobbleQuat a ω ha0 ha1 t : Quaternion ℝ) 3 ^ 2 =
      1 - a ^ 2 * Real.sin (π * t) ^ 2 := by
    have hnorm := sphere3_quatAxisCoord_normSq OrthoBasis3.wobble (wobbleQuat a ω ha0 ha1 t)
    linarith
  rw [retractScale_def, hx12, hx03]; ring

/-- Norm-square identity for the stabilized `-k`-axis quaternion curve. -/
theorem wobbleStabilized_normSq (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) (t : unitInterval) :
    (Real.cos (π * t) / Real.sqrt (1 - a ^ 2 * Real.sin (π * t) ^ 2)) ^ 2 + (0 : ℝ) ^ 2 +
      (0 : ℝ) ^ 2 + (-Real.sqrt (1 - a ^ 2) * Real.sin (π * t) /
        Real.sqrt (1 - a ^ 2 * Real.sin (π * t) ^ 2)) ^ 2 = 1 := by
  have hd_pos := wobble_denom_pos ha0 ha1 t; have ha_nonneg : 0 ≤ 1 - a ^ 2 := by nlinarith
  have hd_sq : Real.sqrt (1 - a ^ 2 * Real.sin (π * t) ^ 2) ^ 2 =
      1 - a ^ 2 * Real.sin (π * t) ^ 2 := Real.sq_sqrt hd_pos.le
  calc _ = (Real.cos (π * t) ^ 2 + Real.sqrt (1 - a ^ 2) ^ 2 * Real.sin (π * t) ^ 2) /
          Real.sqrt (1 - a ^ 2 * Real.sin (π * t) ^ 2) ^ 2 := by ring
    _ = (Real.cos (π * t) ^ 2 + (1 - a ^ 2) * Real.sin (π * t) ^ 2) /
          (1 - a ^ 2 * Real.sin (π * t) ^ 2) := by rw [Real.sq_sqrt ha_nonneg, hd_sq]
    _ = (1 - a ^ 2 * Real.sin (π * t) ^ 2) / (1 - a ^ 2 * Real.sin (π * t) ^ 2) := by
          congr 1; linear_combination Real.cos_sq_add_sin_sq (π * t)
    _ = 1 := div_self (ne_of_gt hd_pos)

/-- Stabilized `-k`-axis quaternion curve after projecting out the `i, j` wobble. -/
def quatWobbleStabilized (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) (t : unitInterval) : Sphere3 :=
  mkSphere3 (Real.cos (π * t) / Real.sqrt (1 - a ^ 2 * Real.sin (π * t) ^ 2)) 0 0
    (-Real.sqrt (1 - a ^ 2) * Real.sin (π * t) / Real.sqrt (1 - a ^ 2 * Real.sin (π * t) ^ 2))
    (wobbleStabilized_normSq a ha0 ha1 t)

/-- Stabilized 360 shove-it obtained after projecting the wobbling axis onto `-k`. -/
def wobbleStabilizedShoveIt (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) : TopologicalFlip where
  toContinuousMap := ⟨fun t ↦ rho (quatWobbleStabilized a ha0 ha1 t), by
    refine continuous_rho.comp (continuous_mkSphere3 ?_ continuous_const continuous_const ?_
      (wobbleStabilized_normSq a ha0 ha1))
    · exact Continuous.div (by fun_prop) (Continuous.sqrt (by fun_prop))
        (fun t ↦ ne_of_gt (Real.sqrt_pos.mpr (wobble_denom_pos ha0 ha1 t)))
    · exact Continuous.div (by fun_prop) (Continuous.sqrt (by fun_prop))
        (fun t ↦ ne_of_gt (Real.sqrt_pos.mpr (wobble_denom_pos ha0 ha1 t)))⟩
  source' := by
    have hq : quatWobbleStabilized a ha0 ha1 0 = 1 := mkSphere3_eq_one (by simp) rfl rfl (by simp)
    change rho (quatWobbleStabilized a ha0 ha1 0) = 1; rw [hq, map_one]
  target' := Or.inl (by
    have hq : quatWobbleStabilized a ha0 ha1 1 = -1 :=
      mkSphere3_eq_neg_one (by simp) rfl rfl (by simp)
    change rho (quatWobbleStabilized a ha0 ha1 1) = 1; rw [hq, rho_neg, map_one])

/-- Norm-square identity for the explicit Section 9 stabilization homotopy. -/
theorem wobbleHomotopy_normSq (a ω : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) (s t : unitInterval) :
    (Real.sqrt ((1 - (1 - (s : ℝ)) * a ^ 2 * Real.sin (π * t) ^ 2) /
        (1 - a ^ 2 * Real.sin (π * t) ^ 2)) * Real.cos (π * t)) ^ 2 +
      (Real.sqrt (1 - (s : ℝ)) * (a * Real.sin (π * t) * Real.cos (2 * π * ω * t))) ^ 2 +
      (Real.sqrt (1 - (s : ℝ)) * (a * Real.sin (π * t) * Real.sin (2 * π * ω * t))) ^ 2 +
      (Real.sqrt ((1 - (1 - (s : ℝ)) * a ^ 2 * Real.sin (π * t) ^ 2) /
        (1 - a ^ 2 * Real.sin (π * t) ^ 2)) *
        (-Real.sqrt (1 - a ^ 2) * Real.sin (π * t))) ^ 2 = 1 := by
  have hd_pos := wobble_denom_pos ha0 ha1 t
  have hs0 : (0 : ℝ) ≤ s := s.2.1; have hs1 : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.2.2
  have hnum_pos : 0 < 1 - (1 - (s : ℝ)) * a ^ 2 * Real.sin (π * t) ^ 2 := by
    have ha2 : 0 ≤ a ^ 2 * Real.sin (π * t) ^ 2 := by positivity
    nlinarith
  have hn_nonneg : 0 ≤ (1 - (1 - (s : ℝ)) * a ^ 2 * Real.sin (π * t) ^ 2) /
      (1 - a ^ 2 * Real.sin (π * t) ^ 2) := div_nonneg hnum_pos.le hd_pos.le
  have ha_nonneg : 0 ≤ 1 - a ^ 2 := by nlinarith
  have hcs : Real.cos (π * t) ^ 2 + (1 - a ^ 2) * Real.sin (π * t) ^ 2 =
      1 - a ^ 2 * Real.sin (π * t) ^ 2 := by linear_combination Real.cos_sq_add_sin_sq (π * t)
  calc _ = Real.sqrt ((1 - (1 - (s : ℝ)) * a ^ 2 * Real.sin (π * t) ^ 2) /
          (1 - a ^ 2 * Real.sin (π * t) ^ 2)) ^ 2 *
          (Real.cos (π * t) ^ 2 + Real.sqrt (1 - a ^ 2) ^ 2 * Real.sin (π * t) ^ 2) +
          Real.sqrt (1 - (s : ℝ)) ^ 2 * a ^ 2 * Real.sin (π * t) ^ 2 *
            (Real.cos (2 * π * ω * t) ^ 2 + Real.sin (2 * π * ω * t) ^ 2) := by ring
    _ = ((1 - (1 - (s : ℝ)) * a ^ 2 * Real.sin (π * t) ^ 2) /
          (1 - a ^ 2 * Real.sin (π * t) ^ 2)) * (1 - a ^ 2 * Real.sin (π * t) ^ 2) +
          (1 - (s : ℝ)) * a ^ 2 * Real.sin (π * t) ^ 2 := by
          rw [Real.sq_sqrt hn_nonneg, Real.sq_sqrt ha_nonneg, Real.sq_sqrt hs1,
            Real.cos_sq_add_sin_sq (2 * π * ω * t), mul_one, hcs]
    _ = (1 - (1 - (s : ℝ)) * a ^ 2 * Real.sin (π * t) ^ 2) +
          (1 - (s : ℝ)) * a ^ 2 * Real.sin (π * t) ^ 2 := by
          rw [div_mul_cancel₀ _ (ne_of_gt hd_pos)]
    _ = 1 := by ring

/-- Quaternion lift of the Section 9 stabilization homotopy. -/
def quatWobbleHomotopy (a ω : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) (s t : unitInterval) : Sphere3 :=
  mkSphere3
    (Real.sqrt ((1 - (1 - (s : ℝ)) * a ^ 2 * Real.sin (π * t) ^ 2) /
      (1 - a ^ 2 * Real.sin (π * t) ^ 2)) * Real.cos (π * t))
    (Real.sqrt (1 - (s : ℝ)) * (a * Real.sin (π * t) * Real.cos (2 * π * ω * t)))
    (Real.sqrt (1 - (s : ℝ)) * (a * Real.sin (π * t) * Real.sin (2 * π * ω * t)))
    (Real.sqrt ((1 - (1 - (s : ℝ)) * a ^ 2 * Real.sin (π * t) ^ 2) /
      (1 - a ^ 2 * Real.sin (π * t) ^ 2)) * (-Real.sqrt (1 - a ^ 2) * Real.sin (π * t)))
    (wobbleHomotopy_normSq a ω ha0 ha1 s t)

/-- `quatWobbleHomotopy` coincides with `deformRetract OrthoBasis3.wobble` applied to
`wobbleQuat`. -/
theorem quatWobbleHomotopy_eq_deformRetract (a ω : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (s t : unitInterval) :
    quatWobbleHomotopy a ω ha0 ha1 s t =
      (deformRetract OrthoBasis3.wobble
        (s, ⟨wobbleQuat a ω ha0 ha1.le t, wobbleQuat_mem_retractDomain a ω ha0 ha1 t⟩) :
        Sphere3) := by
  apply Subtype.ext
  apply (quatAxisCoord OrthoBasis3.wobble).injective
  rw [quatAxisCoord_deformRetract, retractScale_wobbleQuat a ω ha0 ha1.le s t]
  ext i
  fin_cases i <;>
    simp only [quatWobbleHomotopy, quatAxisCoord_apply, OrthoBasis3.wobble_a, OrthoBasis3.wobble_b,
      OrthoBasis3.wobble_u, coe_mkSphere3, coe_wobbleQuat, coe_quatImPure, pureQuatCoordEquiv_apply,
      map_neg, Pi.neg_apply, coe_quatI, coe_quatJ, coe_quatK, dotProduct, Fin.sum_univ_three,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, PiLp.toLp_apply] <;>
    ring

/-- Explicit Section 9 stabilization homotopy $H(s, t)$ deforming `wobbleShoveIt360` onto
`wobbleStabilizedShoveIt`. -/
def wobbleHomotopy (a ω : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    TopologicalFlip.Homotopy (wobbleShoveIt360 a ω ha0 ha1.le)
      (wobbleStabilizedShoveIt a ha0 ha1) where
  toContinuousMap := ⟨fun p ↦ rho (quatWobbleHomotopy a ω ha0 ha1 p.1 p.2), by
    have hn : Continuous (fun p : unitInterval × unitInterval ↦
        (1 - (1 - (p.1 : ℝ)) * a ^ 2 * Real.sin (π * p.2) ^ 2) /
          (1 - a ^ 2 * Real.sin (π * p.2) ^ 2)) :=
      Continuous.div (by fun_prop) (by fun_prop)
        (fun p ↦ ne_of_gt (wobble_denom_pos ha0 ha1 p.2))
    exact continuous_rho.comp (continuous_mkSphere3 (hn.sqrt.mul (by fun_prop))
      (by fun_prop) (by fun_prop) (hn.sqrt.mul (by fun_prop))
      (fun p ↦ wobbleHomotopy_normSq a ω ha0 ha1 p.1 p.2))⟩
  map_zero_left' t := by
    have hdiv : (1 - (1 - ((0 : unitInterval) : ℝ)) * a ^ 2 * Real.sin (π * t) ^ 2) /
        (1 - a ^ 2 * Real.sin (π * t) ^ 2) = 1 := by
      simp only [Set.Icc.coe_zero, sub_zero, one_mul]
      exact div_self (ne_of_gt (wobble_denom_pos ha0 ha1 t))
    have hq : quatWobbleHomotopy a ω ha0 ha1 0 t = wobbleQuat a ω ha0 ha1.le t := by
      apply Subtype.ext; rw [coe_wobbleQuat]
      change (⟨_, _, _, _⟩ : Quaternion ℝ) = ⟨_, _, _, _⟩
      rw [hdiv, Real.sqrt_one, one_mul, one_mul]
      ext <;> simp only [Set.Icc.coe_zero, sub_zero, Real.sqrt_one] <;> ring
    rw [wobbleShoveIt360_apply]
    change rho (quatWobbleHomotopy a ω ha0 ha1 0 t) = rho (wobbleQuat a ω ha0 ha1.le t)
    rw [hq]
  map_one_left' t := by
    have hq : quatWobbleHomotopy a ω ha0 ha1 1 t = quatWobbleStabilized a ha0 ha1 t :=
      mkSphere3_eq _ _ (by
        simp only [Set.Icc.coe_one, sub_self, zero_mul, sub_zero, one_div, Real.sqrt_inv]; ring)
        (by simp) (by simp) (by
        simp only [Set.Icc.coe_one, sub_self, zero_mul, sub_zero, one_div, Real.sqrt_inv]; ring)
    change rho (quatWobbleHomotopy a ω ha0 ha1 1 t) = rho (quatWobbleStabilized a ha0 ha1 t)
    rw [hq]
  at_zero' s := by
    have hq : quatWobbleHomotopy a ω ha0 ha1 s 0 = 1 :=
      mkSphere3_eq_one (by simp) (by simp) (by simp) (by simp)
    change rho (quatWobbleHomotopy a ω ha0 ha1 s 0) = 1; rw [hq, map_one]
  at_one' s := Or.inl (by
    have hq : quatWobbleHomotopy a ω ha0 ha1 s 1 = -1 :=
      mkSphere3_eq_neg_one (by simp) (by simp) (by simp) (by simp)
    change rho (quatWobbleHomotopy a ω ha0 ha1 s 1) = 1; rw [hq, rho_neg, map_one])

@[simp]
theorem wobbleHomotopy_apply (a ω : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) (s t : unitInterval) :
    wobbleHomotopy a ω ha0 ha1 (s, t) = rho (quatWobbleHomotopy a ω ha0 ha1 s t) := rfl

/-- `wobbleHomotopy` coincides with $\hat{F}(s, t) = \rho(F(s, \alpha(t)))$ from the general
stabilization deformation retraction. -/
theorem wobbleHomotopy_eq_deformRetract (a ω : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (s t : unitInterval) :
    wobbleHomotopy a ω ha0 ha1 (s, t) =
      rho (deformRetract OrthoBasis3.wobble
        (s, ⟨wobbleQuat a ω ha0 ha1.le t, wobbleQuat_mem_retractDomain a ω ha0 ha1 t⟩) :
        Sphere3) := by
  rw [wobbleHomotopy_apply, quatWobbleHomotopy_eq_deformRetract]

private lemma wobbleReparam_r_pos (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) (s t : unitInterval) :
    let d := Real.sqrt (1 - a ^ 2 * Real.sin (π * t) ^ 2)
    let c₀ := Real.cos (π * t) / d
    let s₀ := Real.sqrt (1 - a ^ 2) * Real.sin (π * t) / d
    0 < ((1 - (s : ℝ)) * c₀ + (s : ℝ) * Real.cos (π * t)) ^ 2 +
      ((1 - (s : ℝ)) * s₀ + (s : ℝ) * Real.sin (π * t)) ^ 2 := by
  intro d c₀ s₀
  have hd_pos := wobble_denom_pos ha0 ha1 t; have hd_sqrt_pos := Real.sqrt_pos.mpr hd_pos
  have ha_nonneg : 0 ≤ 1 - a ^ 2 := by nlinarith
  have hcs₀ : c₀ ^ 2 + s₀ ^ 2 = 1 := by
    have h1 := wobbleStabilized_normSq a ha0 ha1 t
    dsimp only [d, c₀, s₀] at h1 ⊢; linear_combination h1
  have hcs₁ := Real.cos_sq_add_sin_sq (π * t)
  have hdot : 0 ≤ c₀ * Real.cos (π * t) + s₀ * Real.sin (π * t) := by
    have heq : c₀ * Real.cos (π * t) + s₀ * Real.sin (π * t) =
        (Real.cos (π * t) ^ 2 + Real.sqrt (1 - a ^ 2) * Real.sin (π * t) ^ 2) / d := by
      dsimp only [c₀, s₀]; ring
    rw [heq]; positivity
  have hs0 : (0 : ℝ) ≤ s := s.2.1; have hs1 : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.2.2
  have hprod : 0 ≤ 2 * (s : ℝ) * (1 - (s : ℝ)) *
      (c₀ * Real.cos (π * t) + s₀ * Real.sin (π * t)) := by positivity
  have hexp : ((1 - (s : ℝ)) * c₀ + (s : ℝ) * Real.cos (π * t)) ^ 2 +
      ((1 - (s : ℝ)) * s₀ + (s : ℝ) * Real.sin (π * t)) ^ 2 =
      (1 - (s : ℝ)) ^ 2 * (c₀ ^ 2 + s₀ ^ 2) +
        (s : ℝ) ^ 2 * (Real.cos (π * t) ^ 2 + Real.sin (π * t) ^ 2) +
        2 * (s : ℝ) * (1 - (s : ℝ)) * (c₀ * Real.cos (π * t) + s₀ * Real.sin (π * t)) := by ring
  rw [hexp, hcs₀, hcs₁, mul_one, mul_one]; nlinarith [sq_nonneg ((s : ℝ) - 1 / 2)]

/-- First angular-reparametrization coordinate `(1 - s) c₀(t) + s cos(π t)`. -/
def wobbleReparamU (a : ℝ) (s t : unitInterval) : ℝ :=
  (1 - (s : ℝ)) * (Real.cos (π * t) / Real.sqrt (1 - a ^ 2 * Real.sin (π * t) ^ 2)) +
    (s : ℝ) * Real.cos (π * t)

/-- Second angular-reparametrization coordinate `(1 - s) s₀(t) + s sin(π t)`. -/
def wobbleReparamV (a : ℝ) (s t : unitInterval) : ℝ :=
  (1 - (s : ℝ)) * (Real.sqrt (1 - a ^ 2) * Real.sin (π * t) /
    Real.sqrt (1 - a ^ 2 * Real.sin (π * t) ^ 2)) + (s : ℝ) * Real.sin (π * t)

/-- Norm-square identity for the angular-velocity reparametrization homotopy. -/
theorem wobbleReparam_normSq (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) (s t : unitInterval) :
    (wobbleReparamU a s t / Real.sqrt (wobbleReparamU a s t ^ 2 + wobbleReparamV a s t ^ 2)) ^ 2 +
      (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + (-wobbleReparamV a s t /
        Real.sqrt (wobbleReparamU a s t ^ 2 + wobbleReparamV a s t ^ 2)) ^ 2 = 1 := by
  have hr_pos := wobbleReparam_r_pos a ha0 ha1 s t
  have hr_sq : Real.sqrt (wobbleReparamU a s t ^ 2 + wobbleReparamV a s t ^ 2) ^ 2 =
      wobbleReparamU a s t ^ 2 + wobbleReparamV a s t ^ 2 := Real.sq_sqrt hr_pos.le
  calc _ = (wobbleReparamU a s t ^ 2 + wobbleReparamV a s t ^ 2) /
          Real.sqrt (wobbleReparamU a s t ^ 2 + wobbleReparamV a s t ^ 2) ^ 2 := by ring
    _ = (wobbleReparamU a s t ^ 2 + wobbleReparamV a s t ^ 2) /
          (wobbleReparamU a s t ^ 2 + wobbleReparamV a s t ^ 2) := by rw [hr_sq]
    _ = 1 := div_self (ne_of_gt hr_pos)

/-- Quaternion lift of the angular-velocity reparametrization homotopy. -/
def quatWobbleReparam (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) (s t : unitInterval) : Sphere3 :=
  mkSphere3
    (wobbleReparamU a s t / Real.sqrt (wobbleReparamU a s t ^ 2 + wobbleReparamV a s t ^ 2)) 0 0
    (-wobbleReparamV a s t / Real.sqrt (wobbleReparamU a s t ^ 2 + wobbleReparamV a s t ^ 2))
    (wobbleReparam_normSq a ha0 ha1 s t)

/-- Explicit angular-velocity reparametrization homotopy deforming `wobbleStabilizedShoveIt`
into `shoveIt360`. -/
def wobbleReparamHomotopy (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    TopologicalFlip.Homotopy (wobbleStabilizedShoveIt a ha0 ha1) shoveIt360 where
  toContinuousMap := ⟨fun p ↦ rho (quatWobbleReparam a ha0 ha1 p.1 p.2), by
    have hd_ne : ∀ p : unitInterval × unitInterval,
        Real.sqrt (1 - a ^ 2 * Real.sin (π * p.2) ^ 2) ≠ 0 :=
      fun p ↦ ne_of_gt (Real.sqrt_pos.mpr (wobble_denom_pos ha0 ha1 p.2))
    have hu : Continuous (fun p : unitInterval × unitInterval ↦ wobbleReparamU a p.1 p.2) :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (Continuous.div (by fun_prop) (Continuous.sqrt (by fun_prop)) hd_ne)).add (by fun_prop)
    have hv : Continuous (fun p : unitInterval × unitInterval ↦ wobbleReparamV a p.1 p.2) :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (Continuous.div (by fun_prop) (Continuous.sqrt (by fun_prop)) hd_ne)).add (by fun_prop)
    have hr : Continuous (fun p : unitInterval × unitInterval ↦
        Real.sqrt (wobbleReparamU a p.1 p.2 ^ 2 + wobbleReparamV a p.1 p.2 ^ 2)) :=
      Continuous.sqrt ((hu.pow 2).add (hv.pow 2))
    have hr_ne : ∀ p : unitInterval × unitInterval,
        Real.sqrt (wobbleReparamU a p.1 p.2 ^ 2 + wobbleReparamV a p.1 p.2 ^ 2) ≠ 0 :=
      fun p ↦ ne_of_gt (Real.sqrt_pos.mpr (wobbleReparam_r_pos a ha0 ha1 p.1 p.2))
    exact continuous_rho.comp (continuous_mkSphere3 (Continuous.div hu hr hr_ne) continuous_const
      continuous_const (Continuous.div (Continuous.neg hv) hr hr_ne)
      (fun p ↦ wobbleReparam_normSq a ha0 ha1 p.1 p.2))⟩
  map_zero_left' t := by
    have hsum : wobbleReparamU a 0 t ^ 2 + wobbleReparamV a 0 t ^ 2 = 1 := by
      have h1 := wobbleStabilized_normSq a ha0 ha1 t
      simp only [wobbleReparamU, wobbleReparamV, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul,
        add_zero]
      linear_combination h1
    have hq : quatWobbleReparam a ha0 ha1 0 t = quatWobbleStabilized a ha0 ha1 t :=
      mkSphere3_eq _ _ (by rw [hsum, Real.sqrt_one, div_one]; simp [wobbleReparamU]) rfl rfl
        (by rw [hsum, Real.sqrt_one, div_one]; simp [wobbleReparamV]; ring)
    change rho (quatWobbleReparam a ha0 ha1 0 t) = rho (quatWobbleStabilized a ha0 ha1 t)
    rw [hq]
  map_one_left' t := by
    have hsum : wobbleReparamU a 1 t ^ 2 + wobbleReparamV a 1 t ^ 2 = 1 := by
      simp [wobbleReparamU, wobbleReparamV, Real.cos_sq_add_sin_sq]
    have hq : quatWobbleReparam a ha0 ha1 1 t =
        mkSphere3 (Real.cos (π * t)) 0 0 (-Real.sin (π * t)) (by
          linear_combination Real.cos_sq_add_sin_sq (π * t)) :=
      mkSphere3_eq _ _ (by rw [hsum, Real.sqrt_one, div_one]; simp [wobbleReparamU]) rfl rfl
        (by rw [hsum, Real.sqrt_one, div_one]; simp [wobbleReparamV])
    change rho (quatWobbleReparam a ha0 ha1 1 t) = shoveIt360 t
    rw [hq, rho_ZW_halfAngle, shoveIt360_apply]
  at_zero' s := by
    have hq : quatWobbleReparam a ha0 ha1 s 0 = 1 :=
      mkSphere3_eq_one (by simp [wobbleReparamU, wobbleReparamV]) rfl rfl
        (by simp [wobbleReparamU, wobbleReparamV])
    change rho (quatWobbleReparam a ha0 ha1 s 0) = 1; rw [hq, map_one]
  at_one' s := Or.inl (by
    have hu : wobbleReparamU a s 1 = -1 := by simp [wobbleReparamU]; ring
    have hv : wobbleReparamV a s 1 = 0 := by simp [wobbleReparamV]
    have hq : quatWobbleReparam a ha0 ha1 s 1 = -1 :=
      mkSphere3_eq_neg_one (by rw [hu, hv]; norm_num) rfl rfl (by rw [hu, hv]; norm_num)
    change rho (quatWobbleReparam a ha0 ha1 s 1) = 1; rw [hq, rho_neg, map_one])

/-- Every wobbling 360 shove-it with wobble amplitude `0 ≤ a < 1` and arbitrary frequency
`ω ∈ ℝ` is homotopic to the standard 360 shove-it. -/
theorem wobble_homotopic_shoveIt360 (a ω : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    (wobbleShoveIt360 a ω ha0 ha1.le).Homotopic shoveIt360 :=
  ⟨(wobbleHomotopy a ω ha0 ha1).trans (wobbleReparamHomotopy a ha0 ha1)⟩

end

end Papers.arxiv_2108_06307

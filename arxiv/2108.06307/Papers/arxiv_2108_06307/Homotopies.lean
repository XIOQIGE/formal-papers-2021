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

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2108_06307.Framework
public import Papers.arxiv_2108_06307.Quaternions

/-!
# Explicit Homotopies between Skateboard Tricks

This module formalizes Section 8 (``) of *Skateboard Tricks and
Topological Flips* (`arXiv:2108.06307v1`) under standard Lean axioms, together with coordinate
constructors for unit quaternions on $S^3$ used in the explicit deformations of Sections 8–9.

## Main declarations

* Unit-sphere quaternion helpers: `Papers.arxiv_2108_06307.mem_sphere3_of_normSq_eq_one`,
  `Papers.arxiv_2108_06307.mkSphere3`, `Papers.arxiv_2108_06307.continuous_quat_mk`,
  `Papers.arxiv_2108_06307.continuous_mkSphere3`,
  `Papers.arxiv_2108_06307.coe_unitQuatAxisAngle`,
  `Papers.arxiv_2108_06307.continuous_unitQuatAxisAngle`,
  `Papers.arxiv_2108_06307.rho_ZW_halfAngle`.
* Section 8 (``) explicit homotopies:
  `Papers.arxiv_2108_06307.homotopyOllieToDoubleKickflip`,
  `Papers.arxiv_2108_06307.ollie_homotopic_doubleKickflip`,
  `Papers.arxiv_2108_06307.kickflip_rev_eq_heelflip`,
  `Papers.arxiv_2108_06307.homotopyKickflipToHeelflip`,
  `Papers.arxiv_2108_06307.kickflip_homotopic_heelflip`,
  `Papers.arxiv_2108_06307.homotopyKickflipToShoveIt360`,
  `Papers.arxiv_2108_06307.kickflip_homotopic_shoveIt360`,
  `Papers.arxiv_2108_06307.homotopyVarialKickflipToShoveIt540`,
  `Papers.arxiv_2108_06307.varialKickflip_homotopic_shoveIt540`.

## Source correspondence

* Section 8 (``):
  - Upper-hemisphere contraction $H_{O \to K^2}$: `homotopyOllieToDoubleKickflip`,
    `ollie_homotopic_doubleKickflip`.
  - Kickflip reversal $K(1 - t) = K(t)^{-1}$ and rotation homotopy $H_{K \to K^{-1}}$:
    `kickflip_rev_eq_heelflip`, `homotopyKickflipToHeelflip`, `kickflip_homotopic_heelflip`.
  - Axis rotation homotopy $H_{K \to S^2}$: `homotopyKickflipToShoveIt360`,
    `kickflip_homotopic_shoveIt360`.
  - Left-multiplied homotopy $H_{V \to S^3}(s, t) = S(t) H_{K \to S^2}(s, t)$:
    `homotopyVarialKickflipToShoveIt540`, `varialKickflip_homotopic_shoveIt540`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_06307

noncomputable section

open Matrix Real Set Topology
open scoped InnerProductSpace RealInnerProductSpace unitInterval

/-! ### Quaternion and rotation matrix helpers -/

/-- Underlying quaternion formula for `unitQuatAxisAngle`. -/
theorem coe_unitQuatAxisAngle (u : PureQuat) (hu : ‖(u : Quaternion ℝ)‖ = 1) (θ : ℝ) :
    (unitQuatAxisAngle u hu θ : Quaternion ℝ) =
      (Real.cos θ : Quaternion ℝ) + Real.sin θ • (u : Quaternion ℝ) := rfl

/-- Continuity of the axis-angle map `θ ↦ cos θ + sin θ • u` into `Sphere3`. -/
@[continuity, fun_prop]
theorem continuous_unitQuatAxisAngle (u : PureQuat) (hu : ‖(u : Quaternion ℝ)‖ = 1) :
    Continuous (unitQuatAxisAngle u hu) :=
  Continuous.subtype_mk ((Quaternion.continuous_coe.comp Real.continuous_cos).add
    (Real.continuous_sin.smul continuous_const)) _

/-- Membership in `Sphere3` from unit quaternion norm-square. -/
theorem mem_sphere3_of_normSq_eq_one {q : Quaternion ℝ} (hq : Quaternion.normSq q = 1) :
    q ∈ Metric.sphere (0 : Quaternion ℝ) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_eq_sqrt_real_inner, Quaternion.inner_self, hq, Real.sqrt_one]

/-- Construct a unit quaternion in `Sphere3` from four real components with unit norm-square. -/
def mkSphere3 (q₀ q₁ q₂ q₃ : ℝ) (hq : q₀ ^ 2 + q₁ ^ 2 + q₂ ^ 2 + q₃ ^ 2 = 1) : Sphere3 :=
  ⟨⟨q₀, q₁, q₂, q₃⟩, mem_sphere3_of_normSq_eq_one (by rw [Quaternion.normSq_def']; simpa using hq)⟩

@[simp]
theorem coe_mkSphere3 (q₀ q₁ q₂ q₃ : ℝ) (hq : q₀ ^ 2 + q₁ ^ 2 + q₂ ^ 2 + q₃ ^ 2 = 1) :
    (mkSphere3 q₀ q₁ q₂ q₃ hq : Quaternion ℝ) = ⟨q₀, q₁, q₂, q₃⟩ := rfl

/-- Equality criterion showing `mkSphere3 q₀ q₁ q₂ q₃ hq = 1`. -/
theorem mkSphere3_eq_one {q₀ q₁ q₂ q₃ : ℝ} {hq : q₀ ^ 2 + q₁ ^ 2 + q₂ ^ 2 + q₃ ^ 2 = 1}
    (h0 : q₀ = 1) (h1 : q₁ = 0) (h2 : q₂ = 0) (h3 : q₃ = 0) :
    mkSphere3 q₀ q₁ q₂ q₃ hq = 1 := by
  apply Subtype.ext; rw [coe_mkSphere3, h0, h1, h2, h3]; rfl

/-- Equality criterion showing `mkSphere3 q₀ q₁ q₂ q₃ hq = -1`. -/
theorem mkSphere3_eq_neg_one {q₀ q₁ q₂ q₃ : ℝ} {hq : q₀ ^ 2 + q₁ ^ 2 + q₂ ^ 2 + q₃ ^ 2 = 1}
    (h0 : q₀ = -1) (h1 : q₁ = 0) (h2 : q₂ = 0) (h3 : q₃ = 0) :
    mkSphere3 q₀ q₁ q₂ q₃ hq = -1 := by
  apply Subtype.ext; rw [coe_mkSphere3, h0, h1, h2, h3]; ext <;> norm_num

/-- Coordinatewise equality criterion for two elements constructed by `mkSphere3`. -/
theorem mkSphere3_eq {q₀ q₁ q₂ q₃ p₀ p₁ p₂ p₃ : ℝ}
    (hq : q₀ ^ 2 + q₁ ^ 2 + q₂ ^ 2 + q₃ ^ 2 = 1) (hp : p₀ ^ 2 + p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 = 1)
    (h0 : q₀ = p₀) (h1 : q₁ = p₁) (h2 : q₂ = p₂) (h3 : q₃ = p₃) :
    mkSphere3 q₀ q₁ q₂ q₃ hq = mkSphere3 p₀ p₁ p₂ p₃ hp := by
  apply Subtype.ext; change (⟨q₀, q₁, q₂, q₃⟩ : Quaternion ℝ) = ⟨p₀, p₁, p₂, p₃⟩
  rw [h0, h1, h2, h3]

/-- Continuity of constructing a quaternion from four continuous real component functions. -/
theorem continuous_quat_mk {X : Type*} [TopologicalSpace X] {f₀ f₁ f₂ f₃ : X → ℝ}
    (h₀ : Continuous f₀) (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) :
    Continuous fun x ↦ (⟨f₀ x, f₁ x, f₂ x, f₃ x⟩ : Quaternion ℝ) := by
  have hpi : Continuous fun x ↦ (WithLp.toLp 2 ![f₀ x, f₁ x, f₂ x, f₃ x] :
      EuclideanSpace ℝ (Fin 4)) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> assumption
  have heq : (fun x ↦ (⟨f₀ x, f₁ x, f₂ x, f₃ x⟩ : Quaternion ℝ)) = fun x ↦
      Quaternion.linearIsometryEquivTuple.symm (WithLp.toLp 2 ![f₀ x, f₁ x, f₂ x, f₃ x]) := by
    ext x <;> simp
  rw [heq]; exact Quaternion.linearIsometryEquivTuple.symm.continuous.comp hpi

/-- Continuity of `mkSphere3` composed with four continuous real component functions. -/
theorem continuous_mkSphere3 {X : Type*} [TopologicalSpace X] {f₀ f₁ f₂ f₃ : X → ℝ}
    (h₀ : Continuous f₀) (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃)
    (hf : ∀ x, f₀ x ^ 2 + f₁ x ^ 2 + f₂ x ^ 2 + f₃ x ^ 2 = 1) :
    Continuous fun x ↦ mkSphere3 (f₀ x) (f₁ x) (f₂ x) (f₃ x) (hf x) :=
  (continuous_quat_mk h₀ h₁ h₂ h₃).subtype_mk _

private lemma rho_mkSphere3_apply (q₀ q₁ q₂ q₃ : ℝ)
    (hq : q₀ ^ 2 + q₁ ^ 2 + q₂ ^ 2 + q₃ ^ 2 = 1) (i j : Fin 3) :
    rho (mkSphere3 q₀ q₁ q₂ q₃ hq) i j =
      ![![1 - 2 * (q₂ ^ 2 + q₃ ^ 2), 2 * (q₁ * q₂ - q₃ * q₀), 2 * (q₁ * q₃ + q₀ * q₂)],
        ![2 * (q₁ * q₂ + q₃ * q₀), 1 - 2 * (q₁ ^ 2 + q₃ ^ 2), 2 * (q₂ * q₃ - q₁ * q₀)],
        ![2 * (q₁ * q₃ - q₂ * q₀), 2 * (q₂ * q₃ + q₁ * q₀), 1 - 2 * (q₁ ^ 2 + q₂ ^ 2)]] i j := by
  rw [rho_apply_matrix]
  have hmul := quatRotationMatrix_mulVec (mkSphere3 q₀ q₁ q₂ q₃ hq)
    (pureQuatCoordEquiv.symm (Pi.single j 1))
  simp only [pureQuatCoordEquiv.apply_symm_apply, inv_coe_sphere3] at hmul
  have hi := congrFun hmul i
  fin_cases j <;> fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hi ⊢ <;> nlinarith [hq]

private lemma rho_mkSphere3_XZ (q₀ q₂ : ℝ)
    (hq : q₀ ^ 2 + (0 : ℝ) ^ 2 + q₂ ^ 2 + (0 : ℝ) ^ 2 = 1) (θ : ℝ)
    (hc : 1 - 2 * q₂ ^ 2 = Real.cos θ) (hs : -2 * q₀ * q₂ = Real.sin θ) :
    rho (mkSphere3 q₀ 0 q₂ 0 hq) = rotY θ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rho_mkSphere3_apply, ← hc, ← hs] <;> ring

private lemma rho_mkSphere3_ZW (q₀ q₃ : ℝ)
    (hq : q₀ ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + q₃ ^ 2 = 1) (θ : ℝ)
    (hc : 1 - 2 * q₃ ^ 2 = Real.cos θ) (hs : -2 * q₀ * q₃ = Real.sin θ) :
    rho (mkSphere3 q₀ 0 0 q₃ hq) = rotZ θ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rho_mkSphere3_apply, ← hc, ← hs] <;> ring

private lemma rho_XZ_halfAngle (t s : ℝ) (hs : s = 1 ∨ s = -1) :
    rho (mkSphere3 (Real.cos (π * t)) 0 (s * Real.sin (π * t)) 0 (by
      rcases hs with rfl | rfl <;> simp [Real.cos_sq_add_sin_sq])) = rotY (-s * (2 * π * t)) := by
  refine rho_mkSphere3_XZ _ _ _ _ ?_ ?_
  · rcases hs with rfl | rfl <;>
      simp [show (2 : ℝ) * π * t = 2 * (π * t) by ring, Real.cos_two_mul] <;>
      linear_combination -2 * Real.cos_sq_add_sin_sq (π * t)
  · rcases hs with rfl | rfl <;>
      simp [show (2 : ℝ) * π * t = 2 * (π * t) by ring, Real.sin_two_mul] <;> ring

/-- Image of $\cos(\pi t) - \sin(\pi t)\mathbf{k}$ under `rho` is the $z$-rotation
$\mathrm{rotZ}(2\pi t)$. -/
theorem rho_ZW_halfAngle (t : ℝ) :
    rho (mkSphere3 (Real.cos (π * t)) 0 0 (-Real.sin (π * t)) (by
      linear_combination Real.cos_sq_add_sin_sq (π * t))) = rotZ (2 * π * t) := by
  refine rho_mkSphere3_ZW _ _ _ _ ?_ ?_
  · rw [show (2 : ℝ) * π * t = 2 * (π * t) by ring, Real.cos_two_mul]
    linear_combination -2 * Real.cos_sq_add_sin_sq (π * t)
  · rw [show (2 : ℝ) * π * t = 2 * (π * t) by ring, Real.sin_two_mul]; ring

/-! ### Section 8: Explicit Homotopies between Tricks -/

/-- Norm-square identity for the upper-hemisphere contraction `homotopyOllieToDoubleKickflip`. -/
theorem ollieToDoubleKickflip_normSq (s t : unitInterval) :
    (1 + (s : ℝ) * (Real.cos (2 * π * t) - 1)) ^ 2 + (0 : ℝ) ^ 2 +
      (-(s : ℝ) * Real.sin (2 * π * t)) ^ 2 +
      (-Real.sqrt (2 * (s : ℝ) * (1 - s) * (1 - Real.cos (2 * π * t)))) ^ 2 = 1 := by
  have hs0 : (0 : ℝ) ≤ s := s.2.1; have hs1 : (0 : ℝ) ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.2.2
  have hc : 0 ≤ 1 - Real.cos (2 * π * t) := sub_nonneg.mpr (Real.cos_le_one _)
  rw [neg_sq, Real.sq_sqrt (by positivity)]
  linear_combination (s : ℝ) ^ 2 * Real.cos_sq_add_sin_sq (2 * π * t)

/-- Quaternion lift of the upper-hemisphere contraction `homotopyOllieToDoubleKickflip`. -/
def quatOllieToDoubleKickflip (s t : unitInterval) : Sphere3 :=
  mkSphere3 (1 + (s : ℝ) * (Real.cos (2 * π * t) - 1)) 0 (-(s : ℝ) * Real.sin (2 * π * t))
    (-Real.sqrt (2 * (s : ℝ) * (1 - s) * (1 - Real.cos (2 * π * t))))
    (ollieToDoubleKickflip_normSq s t)

/-- Explicit homotopy $H_{O \to K^2}$ contracting the double kickflip to the ollie through the
upper hemisphere of $S^3$. -/
def homotopyOllieToDoubleKickflip : TopologicalFlip.Homotopy ollie doubleKickflip where
  toContinuousMap := ⟨fun p ↦ rho (quatOllieToDoubleKickflip p.1 p.2),
    continuous_rho.comp (continuous_mkSphere3 (by fun_prop) continuous_const (by fun_prop)
      (Continuous.neg (Continuous.sqrt (by fun_prop)))
      (fun (p : unitInterval × unitInterval) ↦ ollieToDoubleKickflip_normSq p.1 p.2))⟩
  map_zero_left' t := by
    have hq : quatOllieToDoubleKickflip 0 t = 1 :=
      mkSphere3_eq_one (by simp) rfl (by simp) (by simp)
    change rho (quatOllieToDoubleKickflip 0 t) = ollie t; rw [hq, map_one, ollie_apply]
  map_one_left' t := by
    have hq : quatOllieToDoubleKickflip 1 t = mkSphere3 (Real.cos (π * (2 * t))) 0
        (-1 * Real.sin (π * (2 * t))) 0 (by simp [Real.cos_sq_add_sin_sq]) :=
      mkSphere3_eq _ _ (by simp [show π * (2 * (t : ℝ)) = 2 * π * t by ring]) rfl
        (by simp [show π * (2 * (t : ℝ)) = 2 * π * t by ring]) (by simp)
    change rho (quatOllieToDoubleKickflip 1 t) = doubleKickflip t
    rw [hq, rho_XZ_halfAngle (2 * t) (-1) (Or.inr rfl), doubleKickflip_apply]; congr 1; ring
  at_zero' s := by
    have hq : quatOllieToDoubleKickflip s 0 = 1 :=
      mkSphere3_eq_one (by simp) rfl (by simp) (by simp)
    change rho (quatOllieToDoubleKickflip s 0) = 1; rw [hq, map_one]
  at_one' s := Or.inl (by
    have hq : quatOllieToDoubleKickflip s 1 = 1 :=
      mkSphere3_eq_one (by simp) rfl (by simp) (by simp)
    change rho (quatOllieToDoubleKickflip s 1) = 1; rw [hq, map_one])

@[simp]
theorem homotopyOllieToDoubleKickflip_apply (s t : unitInterval) :
    homotopyOllieToDoubleKickflip (s, t) =
      rho (mkSphere3 (1 + (s : ℝ) * (Real.cos (2 * π * t) - 1)) 0
        (-(s : ℝ) * Real.sin (2 * π * t))
        (-Real.sqrt (2 * (s : ℝ) * (1 - s) * (1 - Real.cos (2 * π * t))))
        (ollieToDoubleKickflip_normSq s t)) := rfl

/-- The ollie and the double kickflip are homotopic topological flips. -/
theorem ollie_homotopic_doubleKickflip : ollie.Homotopic doubleKickflip :=
  ⟨homotopyOllieToDoubleKickflip⟩

/-- Reversing the kickflip curve in time yields the heelflip: $K(1 - t) = K(t)^{-1}$. -/
theorem kickflip_rev_eq_heelflip (t : unitInterval) :
    kickflip ⟨1 - (t : ℝ), sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩ = heelflip t := by
  rw [kickflip_apply, heelflip_apply]
  have h : 2 * π * (1 - (t : ℝ)) = 2 * π + -(2 * π * t) := by ring
  change rotY (2 * π * (1 - (t : ℝ))) = rotY (-(2 * π * t))
  rw [h, rotY_add, rotY_two_pi, one_mul]

/-- Norm-square identity for the axis-rotating semicircle homotopy in the `(1, j, k)` subspace. -/
theorem kickflipAxisRot_normSq (α t : ℝ) : Real.cos (π * t) ^ 2 + (0 : ℝ) ^ 2 +
      (-Real.sin (π * t) * Real.cos α) ^ 2 + (-Real.sin (π * t) * Real.sin α) ^ 2 = 1 := by
  linear_combination Real.cos_sq_add_sin_sq (π * t) +
    Real.sin (π * t) ^ 2 * Real.cos_sq_add_sin_sq α

/-- Quaternion curve obtained by rotating the kickflip semicircle by angle `α s` around `k`. -/
def quatKickflipAxisRot (α : unitInterval → ℝ) (s t : unitInterval) : Sphere3 :=
  mkSphere3 (Real.cos (π * t)) 0 (-Real.sin (π * t) * Real.cos (α s))
    (-Real.sin (π * t) * Real.sin (α s)) (kickflipAxisRot_normSq (α s) t)

/-- Explicit homotopy $H_{K \to K^{-1}}$ deforming the kickflip into the heelflip by rotating
the quaternionic semicircle about the $\mathbf{k}$-axis. -/
def homotopyKickflipToHeelflip : TopologicalFlip.Homotopy kickflip heelflip where
  toContinuousMap := ⟨fun p ↦ rho (quatKickflipAxisRot (fun s ↦ π * s) p.1 p.2),
    continuous_rho.comp (continuous_mkSphere3 (by fun_prop) continuous_const
      (by fun_prop) (by fun_prop)
      (fun (p : unitInterval × unitInterval) ↦ kickflipAxisRot_normSq (π * p.1) p.2))⟩
  map_zero_left' t := by
    have hq : quatKickflipAxisRot (fun s ↦ π * s) 0 t = mkSphere3 (Real.cos (π * t)) 0
        (-1 * Real.sin (π * t)) 0 (by simp [Real.cos_sq_add_sin_sq]) :=
      mkSphere3_eq _ _ rfl rfl (by simp) (by simp)
    change rho (quatKickflipAxisRot (fun s ↦ π * s) 0 t) = kickflip t
    rw [hq, rho_XZ_halfAngle t (-1) (Or.inr rfl), kickflip_apply]; simp
  map_one_left' t := by
    have hq : quatKickflipAxisRot (fun s ↦ π * s) 1 t = mkSphere3 (Real.cos (π * t)) 0
        (1 * Real.sin (π * t)) 0 (by simp [Real.cos_sq_add_sin_sq]) :=
      mkSphere3_eq _ _ rfl rfl (by simp) (by simp)
    change rho (quatKickflipAxisRot (fun s ↦ π * s) 1 t) = heelflip t
    rw [hq, rho_XZ_halfAngle t 1 (Or.inl rfl), heelflip_apply]; simp
  at_zero' s := by
    have hq : quatKickflipAxisRot (fun s ↦ π * s) s 0 = 1 :=
      mkSphere3_eq_one (by simp) rfl (by simp) (by simp)
    change rho (quatKickflipAxisRot (fun s ↦ π * s) s 0) = 1; rw [hq, map_one]
  at_one' s := Or.inl (by
    have hq : quatKickflipAxisRot (fun s ↦ π * s) s 1 = -1 :=
      mkSphere3_eq_neg_one (by simp) rfl (by simp) (by simp)
    change rho (quatKickflipAxisRot (fun s ↦ π * s) s 1) = 1; rw [hq, rho_neg, map_one])

@[simp]
theorem homotopyKickflipToHeelflip_apply (s t : unitInterval) :
    homotopyKickflipToHeelflip (s, t) =
      rho (mkSphere3 (Real.cos (π * t)) 0 (-Real.sin (π * t) * Real.cos (π * s))
        (-Real.sin (π * t) * Real.sin (π * s)) (kickflipAxisRot_normSq (π * s) t)) := rfl

/-- The kickflip and the heelflip are homotopic topological flips. -/
theorem kickflip_homotopic_heelflip : kickflip.Homotopic heelflip :=
  ⟨homotopyKickflipToHeelflip⟩

/-- Explicit homotopy $H_{K \to S^2}$ deforming the kickflip into the 360 shove-it by rotating
the rotation axis from $-\mathbf{j}$ to $-\mathbf{k}$. -/
def homotopyKickflipToShoveIt360 : TopologicalFlip.Homotopy kickflip shoveIt360 where
  toContinuousMap := ⟨fun p ↦ rho (quatKickflipAxisRot (fun s ↦ π * s / 2) p.1 p.2),
    continuous_rho.comp (continuous_mkSphere3 (by fun_prop) continuous_const
      (by fun_prop) (by fun_prop)
      (fun (p : unitInterval × unitInterval) ↦ kickflipAxisRot_normSq (π * p.1 / 2) p.2))⟩
  map_zero_left' t := by
    have hq : quatKickflipAxisRot (fun s ↦ π * s / 2) 0 t = mkSphere3 (Real.cos (π * t)) 0
        (-1 * Real.sin (π * t)) 0 (by simp [Real.cos_sq_add_sin_sq]) :=
      mkSphere3_eq _ _ rfl rfl (by simp) (by simp)
    change rho (quatKickflipAxisRot (fun s ↦ π * s / 2) 0 t) = kickflip t
    rw [hq, rho_XZ_halfAngle t (-1) (Or.inr rfl), kickflip_apply]; simp
  map_one_left' t := by
    have hq : quatKickflipAxisRot (fun s ↦ π * s / 2) 1 t = mkSphere3 (Real.cos (π * t)) 0 0
        (-Real.sin (π * t)) (by linear_combination Real.cos_sq_add_sin_sq (π * t)) :=
      mkSphere3_eq _ _ rfl rfl (by simp) (by simp)
    change rho (quatKickflipAxisRot (fun s ↦ π * s / 2) 1 t) = shoveIt360 t
    rw [hq, rho_ZW_halfAngle, shoveIt360_apply]
  at_zero' s := by
    have hq : quatKickflipAxisRot (fun s ↦ π * s / 2) s 0 = 1 :=
      mkSphere3_eq_one (by simp) rfl (by simp) (by simp)
    change rho (quatKickflipAxisRot (fun s ↦ π * s / 2) s 0) = 1; rw [hq, map_one]
  at_one' s := Or.inl (by
    have hq : quatKickflipAxisRot (fun s ↦ π * s / 2) s 1 = -1 :=
      mkSphere3_eq_neg_one (by simp) rfl (by simp) (by simp)
    change rho (quatKickflipAxisRot (fun s ↦ π * s / 2) s 1) = 1; rw [hq, rho_neg, map_one])

@[simp]
theorem homotopyKickflipToShoveIt360_apply (s t : unitInterval) :
    homotopyKickflipToShoveIt360 (s, t) =
      rho (mkSphere3 (Real.cos (π * t)) 0 (-Real.sin (π * t) * Real.cos (π * s / 2))
        (-Real.sin (π * t) * Real.sin (π * s / 2)) (kickflipAxisRot_normSq (π * s / 2) t)) := rfl

/-- The kickflip and the 360 shove-it are homotopic topological flips. -/
theorem kickflip_homotopic_shoveIt360 : kickflip.Homotopic shoveIt360 :=
  ⟨homotopyKickflipToShoveIt360⟩

/-- Explicit homotopy $H_{V \to S^3}(s, t) = S(t) H_{K \to S^2}(s, t)$ deforming the varial
kickflip into the 540 shove-it. -/
def homotopyVarialKickflipToShoveIt540 :
    TopologicalFlip.Homotopy varialKickflip (shoveItPow 3) where
  toContinuousMap := ⟨fun p ↦ shoveIt p.2 * homotopyKickflipToShoveIt360 p, by fun_prop⟩
  map_zero_left' t := by simp
  map_one_left' t := by
    simp only [ContinuousMap.coe_mk, TopologicalFlip.Homotopy.map_one_left,
      shoveItPow_apply, shoveIt_apply, shoveIt360_apply, ← rotZ_add]; congr 1; ring
  at_zero' s := by simp
  at_one' s := by
    right; have h1 := homotopyKickflipToShoveIt360.at_one_eq s; rw [kickflip_one] at h1; simp [h1]

@[simp]
theorem homotopyVarialKickflipToShoveIt540_apply (s t : unitInterval) :
    homotopyVarialKickflipToShoveIt540 (s, t) =
      shoveIt t * homotopyKickflipToShoveIt360 (s, t) := rfl

/-- The varial kickflip and the 540 shove-it are homotopic topological flips. -/
theorem varialKickflip_homotopic_shoveIt540 : varialKickflip.Homotopic (shoveItPow 3) :=
  ⟨homotopyVarialKickflipToShoveIt540⟩

end

end Papers.arxiv_2108_06307

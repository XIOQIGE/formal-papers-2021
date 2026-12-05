module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Nunes da Silva, Keti Tenenblat,
   "Self-Similar Solutions to the Curvature Flow and its Inverse on the 2-dimensional Light
   Cone", arXiv:2109.03677, https://arxiv.org/abs/2109.03677, DOI:
   https://doi.org/10.1007/s10231-022-01240-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2109_03677.OdeCorrespondence
public import Papers.arxiv_2109_03677.OdeLimitsAndEnds

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Asymptotic Behavior for Negative Ratio ($c < 0$)

Formalization of the negative-ratio ($c < 0$) ODE and curvature asymptotics from Section 2 of
`Self_similar_cone2021.tex` (`lines 829–899`): Lemma `c4-1l1`, strict decrease of the Lyapunov
function $g = c\alpha + \eta$, Lemma `c4-1l6`, Lemma `c4-1l8l14`, and Corollary `coroc5_6_9`.

## Main declarations

- `negRatioSingularPt`, `tangentH`, `ssVecFieldComplex`, `ssVecFieldComplex_ofReal`:
  singular equilibrium $p = (-1/\sqrt{-2c}, 0, -c/\sqrt{-2c}) \in H$, tangent plane $T_p H$,
  and complexified differential $d\Phi_p^{\mathbb{C}}$.
- `lem_c4_1l1`, `lem_c4_1l1_eigenvalue_im`: equilibrium characterization in $H$, tangent-space
  invariance, real and complex eigenvalue formulas, and real-vs-nonreal classification at
  $a = 4|c|$.
- `strictAntiOn_lyapG_of_nontrivial`: strict decrease of $g(s) = c\alpha(s) + \eta(s)$ along
  nontrivial solutions.
- `lem_c4_1l6`: global right extendability ($\omega_+ = +\infty$) and convergence to $p$ in $H$
  and $0$ in $C$.
- `lem_c4_1l8l14`: left-endpoint ($\omega_-$) and spacelike-region ($S$) endpoint asymptotics.
- `cor_c5_6_9`: curvature limits and unboundedness dichotomies for negative-ratio self-similar
  solutions to the curvature flow on $Q_+^2$.

## Source correspondence & errata

- `Self_similar_cone2021.tex` Section 2 (`\label{c4-1l1}`, `\eqref{pla}`, `\label{c4-1l6}`,
  `\label{c4-1l8l14}`, `\label{coroc5_6_9}`, lines 829–899; `arXiv:2109.03677`).
- Source discrepancies: None.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2109_03677

/-! ### 1. Singular Point $p$, Tangent Space $T_p H$, and Differential (`Lemma c4-1l1`) -/

/-- Unique singular point $p = (-1/\sqrt{-2c}, 0, -c/\sqrt{-2c}) \in H$ of `\eqref{s2}`
when $c < 0$ (`\eqref{pla}`). -/
noncomputable def negRatioSingularPt (c : ℝ) : ℝ × ℝ × ℝ :=
  (-1 / Real.sqrt (-2 * c), 0, -c / Real.sqrt (-2 * c))

lemma negRatioSingularPt_def (c : ℝ) :
    negRatioSingularPt c = (-1 / Real.sqrt (-2 * c), 0, -c / Real.sqrt (-2 * c)) := by
  rfl

@[simp] lemma negRatioSingularPt_fst (c : ℝ) :
    (negRatioSingularPt c).1 = -1 / Real.sqrt (-2 * c) := by rfl

@[simp] lemma negRatioSingularPt_snd_fst (c : ℝ) :
    (negRatioSingularPt c).2.1 = 0 := by rfl

@[simp] lemma negRatioSingularPt_snd_snd (c : ℝ) :
    (negRatioSingularPt c).2.2 = -c / Real.sqrt (-2 * c) := by rfl

/-- Tangent plane $T_p H = \{(w_1, w_2, w_3) \in \mathbb{R}^3 \mid w_3 = -c w_1\}$ at the
singular point $p = (-1/\sqrt{-2c}, 0, -c/\sqrt{-2c}) \in H$ when $c < 0$. -/
def tangentH (c : ℝ) : Submodule ℝ (ℝ × ℝ × ℝ) where
  carrier := {w | w.2.2 = -c * w.1}
  add_mem' := fun {u v} hu hv ↦ by
    change (u + v).2.2 = -c * (u + v).1
    simp only [Prod.snd_add, Prod.fst_add]
    rw [hu, hv]; ring
  zero_mem' := by change (0 : ℝ) = -c * 0; ring
  smul_mem' := fun r {u} hu ↦ by
    change r * u.2.2 = -c * (r * u.1)
    rw [hu]; ring

@[simp] lemma mem_tangentH_iff (c : ℝ) (w : ℝ × ℝ × ℝ) :
    w ∈ tangentH c ↔ w.2.2 = -c * w.1 := Iff.rfl

/-- Complexified differential $d\Phi_p^{\mathbb{C}}$ of `\eqref{s2}` at a singular point
$(\alpha_0, 0, c\alpha_0)$ (`Lemma c4-1l1`). -/
noncomputable def ssVecFieldComplex (a c α₀ : ℝ) :
    (ℂ × ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ × ℂ) where
  toFun w := (w.2.1, (c : ℂ) * w.1 + (a : ℂ) * (α₀ : ℂ) * w.2.1 - w.2.2, -(c : ℂ) * w.2.1)
  map_add' u v := by ext <;> simp <;> ring
  map_smul' r w := by ext <;> simp <;> ring

lemma ssVecFieldComplex_def (a c α₀ : ℝ) (w : ℂ × ℂ × ℂ) :
    ssVecFieldComplex a c α₀ w =
      (w.2.1, (c : ℂ) * w.1 + (a : ℂ) * (α₀ : ℂ) * w.2.1 - w.2.2, -(c : ℂ) * w.2.1) := by
  rfl

@[simp] lemma ssVecFieldComplex_fst (a c α₀ : ℝ) (w : ℂ × ℂ × ℂ) :
    (ssVecFieldComplex a c α₀ w).1 = w.2.1 := by rfl

@[simp] lemma ssVecFieldComplex_snd_fst (a c α₀ : ℝ) (w : ℂ × ℂ × ℂ) :
    (ssVecFieldComplex a c α₀ w).2.1 =
      (c : ℂ) * w.1 + (a : ℂ) * (α₀ : ℂ) * w.2.1 - w.2.2 := by rfl

@[simp] lemma ssVecFieldComplex_snd_snd (a c α₀ : ℝ) (w : ℂ × ℂ × ℂ) :
    (ssVecFieldComplex a c α₀ w).2.2 = -(c : ℂ) * w.2.1 := by rfl

private noncomputable def ssVecFieldDerivAt (a c α₀ : ℝ) :
    (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  let L₁ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let L₂ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let L₃ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  L₂.prod ((c • L₁ + (a * α₀) • L₂ - L₃).prod ((-c) • L₂))

private lemma hasFDerivAt_ssVecField_of_tau_zero {a c : ℝ} {p : ℝ × ℝ × ℝ} (hp : p.2.1 = 0) :
    HasFDerivAt (ssVecField a c) (ssVecFieldDerivAt a c p.1) p := by
  let L₁ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let L₂ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let L₃ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hL₁ : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ x.1) L₁ p := L₁.hasFDerivAt
  have hL₂ : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ x.2.1) L₂ p := L₂.hasFDerivAt
  have hL₃ : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ x.2.2) L₃ p := L₃.hasFDerivAt
  have hg : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ c + a * x.2.1) (a • L₂) p := by
    simpa only [zero_add] using (hasFDerivAt_const c p).fun_add (hL₂.const_mul a)
  have h2 : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ (c + a * x.2.1) * x.1 - x.2.2)
      (c • L₁ + (a * p.1) • L₂ - L₃) p := by
    have hmul := (hg.mul hL₁).sub hL₃
    refine hmul.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp [L₁, L₂, L₃, hp]; ring
  have h3 : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ -(c + a * x.2.1) * x.2.1) ((-c) • L₂) p := by
    have hmul := hg.neg.mul hL₂
    refine hmul.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp [L₂, hp]
  have heq : ssVecField a c =
      fun x ↦ (x.2.1, (c + a * x.2.1) * x.1 - x.2.2, -(c + a * x.2.1) * x.2.1) :=
    funext fun x ↦ ssVecField_def a c x
  rw [heq]
  exact hL₂.prodMk (h2.prodMk h3)

private lemma fderiv_ssVecField_apply_of_tau_zero {a c : ℝ} {p : ℝ × ℝ × ℝ} (hp : p.2.1 = 0)
    (w : ℝ × ℝ × ℝ) :
    fderiv ℝ (ssVecField a c) p w = (w.2.1, c * w.1 + a * p.1 * w.2.1 - w.2.2, -c * w.2.1) := by
  rw [(hasFDerivAt_ssVecField_of_tau_zero hp).fderiv]
  simp [ssVecFieldDerivAt, mul_assoc]

private lemma hasFDerivAt_ssInvariant_of_tau_zero {p : ℝ × ℝ × ℝ} (hp : p.2.1 = 0) :
    HasFDerivAt ssInvariant
      ((2 * p.2.2) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (2 * p.1) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p := by
  let L₁ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let L₂ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let L₃ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hL₁ : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ x.1) L₁ p := L₁.hasFDerivAt
  have hL₂ : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ x.2.1) L₂ p := L₂.hasFDerivAt
  have hL₃ : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ x.2.2) L₃ p := L₃.hasFDerivAt
  have hinv := ((hL₁.const_mul 2).mul hL₃).add (hL₂.mul hL₂)
  have heq : ssInvariant = fun x : ℝ × ℝ × ℝ ↦ 2 * x.1 * x.2.2 + x.2.1 * x.2.1 :=
    funext fun x ↦ by rw [ssInvariant_def, sq]
  rw [heq]
  refine hinv.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp [L₁, L₂, L₃, hp]; ring

/-- For every real vector $w \in \mathbb{R}^3$, applying `ssVecFieldComplex a c p.1` to the
complexification of $w$ agrees with the complexification of `fderiv ℝ (ssVecField a c) p w` at
$p = \mathrm{negRatioSingularPt}(c)$. -/
lemma ssVecFieldComplex_ofReal (a c : ℝ) (w : ℝ × ℝ × ℝ) :
    let p := negRatioSingularPt c
    let d := fderiv ℝ (ssVecField a c) p w
    ssVecFieldComplex a c p.1 ((w.1 : ℂ), (w.2.1 : ℂ), (w.2.2 : ℂ)) =
      ((d.1 : ℂ), (d.2.1 : ℂ), (d.2.2 : ℂ)) := by
  intro p d
  have hd : d = (w.2.1, c * w.1 + a * p.1 * w.2.1 - w.2.2, -c * w.2.1) :=
    fderiv_ssVecField_apply_of_tau_zero (negRatioSingularPt_snd_fst c) w
  rw [hd]
  ext <;> simp [ssVecFieldComplex_def]

/-- **Lemma `c4-1l1`** (`\label{c4-1l1}`, `\eqref{pla}`, lines 831–863): for $a > 0$ and $c < 0$,
$p = (-1/\sqrt{-2c}, 0, -c/\sqrt{-2c})$ is the unique singular point of `\eqref{s2}` in $H$,
$T_p H = \ker d(2\alpha\eta + \tau^2)_p$ is invariant under $d\Phi_p$, and the real and complex
eigenvalues of $d\Phi_p|_{T_p H}$ are $\lambda = (-a \pm \sqrt{a^2 - 16c^2}) / (2\sqrt{-2c})$
(real when $4|c| \le a$, non-real complex conjugates when $4|c| > a$). -/
theorem lem_c4_1l1 {a c : ℝ} (ha : 0 < a) (hc : c < 0) :
    let p := negRatioSingularPt c
    p ∈ setH ∧
    ssVecField a c p = 0 ∧
    (∀ q ∈ setH, ssVecField a c q = 0 ↔ q = p) ∧
    tangentH c = LinearMap.ker (fderiv ℝ ssInvariant p).toLinearMap ∧
    (∀ w ∈ tangentH c, fderiv ℝ (ssVecField a c) p w ∈ tangentH c) ∧
    (∀ μ : ℝ, (∃ w ∈ tangentH c, w ≠ 0 ∧ fderiv ℝ (ssVecField a c) p w = μ • w) ↔
      μ ^ 2 + (a / Real.sqrt (-2 * c)) * μ - 2 * c = 0) ∧
    (4 * |c| ≤ a → ∀ μ : ℝ,
      (∃ w ∈ tangentH c, w ≠ 0 ∧ fderiv ℝ (ssVecField a c) p w = μ • w) ↔
        μ = (-a + Real.sqrt (a ^ 2 - 16 * c ^ 2)) / (2 * Real.sqrt (-2 * c)) ∨
        μ = (-a - Real.sqrt (a ^ 2 - 16 * c ^ 2)) / (2 * Real.sqrt (-2 * c))) ∧
    (∀ μ : ℂ,
      (∃ w : ℂ × ℂ × ℂ,
        w.2.2 = -(c : ℂ) * w.1 ∧ w ≠ 0 ∧ ssVecFieldComplex a c p.1 w = μ • w) ↔
        (if 4 * |c| ≤ a then
          (μ = (((-a + Real.sqrt (a ^ 2 - 16 * c ^ 2)) /
            (2 * Real.sqrt (-2 * c)) : ℝ) : ℂ) ∨
           μ = (((-a - Real.sqrt (a ^ 2 - 16 * c ^ 2)) /
            (2 * Real.sqrt (-2 * c)) : ℝ) : ℂ))
         else
          (μ = ((-a : ℂ) + Complex.I * Real.sqrt (16 * c ^ 2 - a ^ 2)) /
              (2 * Real.sqrt (-2 * c)) ∨
           μ = ((-a : ℂ) - Complex.I * Real.sqrt (16 * c ^ 2 - a ^ 2)) /
              (2 * Real.sqrt (-2 * c))))) := by
  intro p
  let s : ℝ := Real.sqrt (-2 * c)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs2 : s ^ 2 = -2 * c := Real.sq_sqrt (by linarith)
  have hp1 : p.1 = -1 / s := negRatioSingularPt_fst c
  have hp21 : p.2.1 = 0 := negRatioSingularPt_snd_fst c
  have hp22 : p.2.2 = -c / s := negRatioSingularPt_snd_snd c
  have hpH : p ∈ setH := by
    rw [mem_setH_iff, ssInvariant_def, hp1, hp21, hp22]
    refine ⟨?_, div_neg_of_neg_of_pos (by norm_num) hs_pos⟩
    field_simp [hs_ne]
    rw [hs2]
    ring
  have hp0 : ssVecField a c p = 0 := by
    rw [ssVecField_def, hp1, hp21, hp22]
    ext <;> simp; ring
  have huniq : ∀ q ∈ setH, ssVecField a c q = 0 ↔ q = p := by
    intro q hq
    refine ⟨fun hq0 ↦ ?_, fun hqp ↦ hqp ▸ hp0⟩
    rw [ssVecField_def] at hq0
    have hqτ : q.2.1 = 0 := congrArg Prod.fst hq0
    have hqη : (c + a * q.2.1) * q.1 - q.2.2 = 0 := congrArg (fun x ↦ x.2.1) hq0
    rw [hqτ, mul_zero, add_zero] at hqη
    have hη_eq : q.2.2 = c * q.1 := by linarith
    obtain ⟨hinv, hα⟩ := mem_setH_iff.mp hq
    rw [ssInvariant_def, hqτ, hη_eq] at hinv
    have hsq : (s * q.1) ^ 2 = 1 := by
      calc (s * q.1) ^ 2 = s ^ 2 * q.1 ^ 2 := by ring
        _ = -2 * c * q.1 ^ 2 := by rw [hs2]
        _ = 1 := by linarith
    have hsα_neg : s * q.1 < 0 := mul_neg_of_pos_of_neg hs_pos hα
    have hsα : s * q.1 = -1 := (sq_eq_one_iff.mp hsq).resolve_left (by linarith)
    have hq1 : q.1 = -1 / s := eq_div_of_mul_eq hs_ne (by linarith)
    have hq22 : q.2.2 = -c / s := by rw [hη_eq, hq1]; ring
    ext <;> simp [hq1, hqτ, hq22, hp1, hp21, hp22]
  have hker : tangentH c = LinearMap.ker (fderiv ℝ ssInvariant p).toLinearMap := by
    ext w
    rw [mem_tangentH_iff, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      (hasFDerivAt_ssInvariant_of_tau_zero hp21).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    change w.2.2 = -c * w.1 ↔ 2 * p.2.2 * w.1 + 2 * p.1 * w.2.2 = 0
    have hfac : 2 * p.2.2 * w.1 + 2 * p.1 * w.2.2 = (2 * p.1) * (c * w.1 + w.2.2) := by
      rw [hp1, hp22]; ring
    have hp1_ne : 2 * p.1 ≠ 0 := by
      rw [hp1]
      exact mul_ne_zero two_ne_zero (div_ne_zero (by norm_num) hs_ne)
    rw [hfac]
    constructor
    · intro h
      exact mul_eq_zero_of_right _ (by linarith)
    · intro h
      have hcw : c * w.1 + w.2.2 = 0 := (mul_eq_zero.mp h).resolve_left hp1_ne
      linarith
  have hinv_tan : ∀ w ∈ tangentH c, fderiv ℝ (ssVecField a c) p w ∈ tangentH c := fun w _ ↦ by
    rw [mem_tangentH_iff, fderiv_ssVecField_apply_of_tau_zero hp21]
  have heig_real : ∀ μ : ℝ,
      (∃ w ∈ tangentH c, w ≠ 0 ∧ fderiv ℝ (ssVecField a c) p w = μ • w) ↔
        μ ^ 2 + (a / s) * μ - 2 * c = 0 := fun μ ↦ by
    constructor
    · rintro ⟨w, hwT, hw0, hweq⟩
      rw [mem_tangentH_iff] at hwT
      rw [fderiv_ssVecField_apply_of_tau_zero hp21] at hweq
      have h1 : w.2.1 = μ * w.1 := by simpa using congrArg Prod.fst hweq
      have h2 : c * w.1 + a * p.1 * w.2.1 - w.2.2 = μ * w.2.1 := by
        simpa using congrArg (fun x ↦ x.2.1) hweq
      have hw1_ne : w.1 ≠ 0 := fun h0 ↦ hw0 (by ext <;> simp [h0, h1, hwT])
      have hmul : (μ ^ 2 + (a / s) * μ - 2 * c) * w.1 = 0 := by
        rw [hp1] at h2
        calc (μ ^ 2 + (a / s) * μ - 2 * c) * w.1
            = μ * (μ * w.1) - (c * w.1 + a * (-1 / s) * (μ * w.1) - (-c * w.1)) := by ring
          _ = μ * w.2.1 - (c * w.1 + a * (-1 / s) * w.2.1 - w.2.2) := by rw [← h1, ← hwT]
          _ = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_right hw1_ne
    · intro hquad
      refine ⟨(1, μ, -c), ?_, ?_, ?_⟩
      · rw [mem_tangentH_iff]; ring
      · intro h0; have hfst := congrArg Prod.fst h0; norm_num at hfst
      · rw [fderiv_ssVecField_apply_of_tau_zero hp21, hp1]
        ext <;> dsimp
        · ring
        · rw [show a * (-1 / s) * μ = -(a / s * μ) by ring]
          linarith
        · ring
  have hreal_roots : 4 * |c| ≤ a → ∀ μ : ℝ,
      (∃ w ∈ tangentH c, w ≠ 0 ∧ fderiv ℝ (ssVecField a c) p w = μ • w) ↔
        μ = (-a + Real.sqrt (a ^ 2 - 16 * c ^ 2)) / (2 * s) ∨
        μ = (-a - Real.sqrt (a ^ 2 - 16 * c ^ 2)) / (2 * s) := fun h4c μ ↦ by
    rw [heig_real μ]
    have h4c' : -4 * c ≤ a := by
      rw [abs_of_neg hc] at h4c
      linarith
    have hdisc_nn : 0 ≤ a ^ 2 - 16 * c ^ 2 := by nlinarith
    let d : ℝ := Real.sqrt (a ^ 2 - 16 * c ^ 2)
    have hd2 : d ^ 2 = a ^ 2 - 16 * c ^ 2 := Real.sq_sqrt hdisc_nn
    have hfac : 4 * s ^ 2 * (μ ^ 2 + (a / s) * μ - 2 * c) =
        (2 * s * μ + a - d) * (2 * s * μ + a + d) := by
      calc 4 * s ^ 2 * (μ ^ 2 + (a / s) * μ - 2 * c)
          = 4 * s ^ 2 * μ ^ 2 + 4 * a * s * μ - 8 * c * s ^ 2 := by field_simp [hs_ne]; ring
        _ = 4 * s ^ 2 * μ ^ 2 + 4 * a * s * μ + 16 * c ^ 2 := by rw [hs2]; ring
        _ = (2 * s * μ + a) ^ 2 - d ^ 2 := by rw [hd2]; ring
        _ = (2 * s * μ + a - d) * (2 * s * μ + a + d) := by ring
    have hs4_ne : 4 * s ^ 2 ≠ 0 := by positivity
    have h2s_ne : 2 * s ≠ 0 := by positivity
    rw [← mul_eq_zero_iff_left hs4_ne, hfac, mul_eq_zero]
    constructor
    · rintro (h | h)
      · left; exact eq_div_of_mul_eq h2s_ne (by linarith)
      · right; exact eq_div_of_mul_eq h2s_ne (by linarith)
    · rintro (rfl | rfl)
      · left; field_simp [h2s_ne]; ring
      · right; field_simp [h2s_ne]; ring
  have hcx_roots : ∀ μ : ℂ,
      (∃ w : ℂ × ℂ × ℂ,
        w.2.2 = -(c : ℂ) * w.1 ∧ w ≠ 0 ∧ ssVecFieldComplex a c p.1 w = μ • w) ↔
        (if 4 * |c| ≤ a then
          (μ = (((-a + Real.sqrt (a ^ 2 - 16 * c ^ 2)) / (2 * s) : ℝ) : ℂ) ∨
           μ = (((-a - Real.sqrt (a ^ 2 - 16 * c ^ 2)) / (2 * s) : ℝ) : ℂ))
         else
          (μ = ((-a : ℂ) + Complex.I * Real.sqrt (16 * c ^ 2 - a ^ 2)) / (2 * (s : ℂ)) ∨
           μ = ((-a : ℂ) - Complex.I * Real.sqrt (16 * c ^ 2 - a ^ 2)) / (2 * (s : ℂ)))) := by
    intro μ
    have hsc_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_ne
    have h2sc_ne : (2 : ℂ) * (s : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hsc_ne
    have hs4c_ne : (4 : ℂ) * (s : ℂ) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hsc_ne)
    have hs2c : (s : ℂ) ^ 2 = -2 * (c : ℂ) := by exact_mod_cast hs2
    have hquad_cx :
        (∃ w : ℂ × ℂ × ℂ,
          w.2.2 = -(c : ℂ) * w.1 ∧ w ≠ 0 ∧ ssVecFieldComplex a c p.1 w = μ • w) ↔
          μ ^ 2 + ((a : ℂ) / (s : ℂ)) * μ - 2 * (c : ℂ) = 0 := by
      constructor
      · rintro ⟨w, hwT, hw0, hweq⟩
        rw [ssVecFieldComplex_def] at hweq
        have h1 : w.2.1 = μ * w.1 := by simpa using congrArg Prod.fst hweq
        have h2 : (c : ℂ) * w.1 + (a : ℂ) * (p.1 : ℂ) * w.2.1 - w.2.2 = μ * w.2.1 := by
          simpa using congrArg (fun x ↦ x.2.1) hweq
        have hw1_ne : w.1 ≠ 0 := fun h0 ↦ hw0 (by ext <;> simp [h0, h1, hwT])
        have hp1c : (p.1 : ℂ) = -1 / (s : ℂ) := by rw [hp1]; push_cast; ring
        have hmul : (μ ^ 2 + ((a : ℂ) / (s : ℂ)) * μ - 2 * (c : ℂ)) * w.1 = 0 := by
          rw [hp1c] at h2
          calc (μ ^ 2 + ((a : ℂ) / (s : ℂ)) * μ - 2 * (c : ℂ)) * w.1
              = μ * (μ * w.1) - ((c : ℂ) * w.1 + (a : ℂ) * (-1 / (s : ℂ)) * (μ * w.1) -
                  (-(c : ℂ) * w.1)) := by ring
            _ = μ * w.2.1 - ((c : ℂ) * w.1 + (a : ℂ) * (-1 / (s : ℂ)) * w.2.1 - w.2.2) := by
                rw [← h1, ← hwT]
            _ = 0 := by rw [h2, sub_self]
        exact (mul_eq_zero.mp hmul).resolve_right hw1_ne
      · intro hquad
        refine ⟨(1, μ, -(c : ℂ)), by ring, fun h0 ↦ ?_, ?_⟩
        · have hfst := congrArg Prod.fst h0; norm_num at hfst
        · rw [ssVecFieldComplex_def, hp1]
          have hp1c : ((-1 / s : ℝ) : ℂ) = -1 / (s : ℂ) := by push_cast; ring
          rw [hp1c]
          ext <;> dsimp
          · ring
          · calc (c : ℂ) * 1 + (a : ℂ) * (-1 / (s : ℂ)) * μ - -(c : ℂ)
                = μ ^ 2 - (μ ^ 2 + ((a : ℂ) / (s : ℂ)) * μ - 2 * (c : ℂ)) := by ring
              _ = μ * μ := by rw [hquad, sub_zero, sq]
          · ring
    rw [hquad_cx]
    by_cases h4c : 4 * |c| ≤ a
    · rw [ite_eq_left h4c]
      have h4c' : -4 * c ≤ a := by
        rw [abs_of_neg hc] at h4c
        linarith
      let d : ℝ := Real.sqrt (a ^ 2 - 16 * c ^ 2)
      have hd2 : (d : ℂ) ^ 2 = (a : ℂ) ^ 2 - 16 * (c : ℂ) ^ 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by nlinarith)]; push_cast; ring
      have hfac : (4 : ℂ) * (s : ℂ) ^ 2 * (μ ^ 2 + ((a : ℂ) / (s : ℂ)) * μ - 2 * (c : ℂ)) =
          (2 * (s : ℂ) * μ + (a : ℂ) - (d : ℂ)) * (2 * (s : ℂ) * μ + (a : ℂ) + (d : ℂ)) := by
        calc (4 : ℂ) * (s : ℂ) ^ 2 * (μ ^ 2 + ((a : ℂ) / (s : ℂ)) * μ - 2 * (c : ℂ))
            = 4 * (s : ℂ) ^ 2 * μ ^ 2 + 4 * (a : ℂ) * (s : ℂ) * μ -
                8 * (c : ℂ) * (s : ℂ) ^ 2 := by field_simp [hsc_ne]; ring
          _ = 4 * (s : ℂ) ^ 2 * μ ^ 2 + 4 * (a : ℂ) * (s : ℂ) * μ + 16 * (c : ℂ) ^ 2 := by
              rw [hs2c]; ring
          _ = (2 * (s : ℂ) * μ + (a : ℂ)) ^ 2 - (d : ℂ) ^ 2 := by rw [hd2]; ring
          _ = (2 * (s : ℂ) * μ + (a : ℂ) - (d : ℂ)) * (2 * (s : ℂ) * μ + (a : ℂ) + (d : ℂ)) := by
              ring
      rw [← mul_eq_zero_iff_left hs4c_ne, hfac, mul_eq_zero]
      constructor
      · rintro (h | h)
        · left; push_cast; exact eq_div_of_mul_eq h2sc_ne (by linear_combination h)
        · right; push_cast; exact eq_div_of_mul_eq h2sc_ne (by linear_combination h)
      · rintro (rfl | rfl)
        · left; push_cast; field_simp [h2sc_ne]; ring
        · right; push_cast; field_simp [h2sc_ne]; ring
    · rw [ite_eq_right h4c]
      have hlt : a < -4 * c := by
        have := not_le.mp h4c
        rw [abs_of_neg hc] at this
        linarith
      let d : ℝ := Real.sqrt (16 * c ^ 2 - a ^ 2)
      have hd2 : (Complex.I * (d : ℂ)) ^ 2 = (a : ℂ) ^ 2 - 16 * (c : ℂ) ^ 2 := by
        rw [mul_pow, Complex.I_sq, neg_one_mul, ← Complex.ofReal_pow, Real.sq_sqrt (by nlinarith)]
        push_cast; ring
      have hfac : (4 : ℂ) * (s : ℂ) ^ 2 * (μ ^ 2 + ((a : ℂ) / (s : ℂ)) * μ - 2 * (c : ℂ)) =
          (2 * (s : ℂ) * μ + (a : ℂ) - Complex.I * (d : ℂ)) *
            (2 * (s : ℂ) * μ + (a : ℂ) + Complex.I * (d : ℂ)) := by
        calc (4 : ℂ) * (s : ℂ) ^ 2 * (μ ^ 2 + ((a : ℂ) / (s : ℂ)) * μ - 2 * (c : ℂ))
            = 4 * (s : ℂ) ^ 2 * μ ^ 2 + 4 * (a : ℂ) * (s : ℂ) * μ -
                8 * (c : ℂ) * (s : ℂ) ^ 2 := by field_simp [hsc_ne]; ring
          _ = 4 * (s : ℂ) ^ 2 * μ ^ 2 + 4 * (a : ℂ) * (s : ℂ) * μ + 16 * (c : ℂ) ^ 2 := by
              rw [hs2c]; ring
          _ = (2 * (s : ℂ) * μ + (a : ℂ)) ^ 2 - (Complex.I * (d : ℂ)) ^ 2 := by rw [hd2]; ring
          _ = (2 * (s : ℂ) * μ + (a : ℂ) - Complex.I * (d : ℂ)) *
                (2 * (s : ℂ) * μ + (a : ℂ) + Complex.I * (d : ℂ)) := by ring
      rw [← mul_eq_zero_iff_left hs4c_ne, hfac, mul_eq_zero]
      constructor
      · rintro (h | h)
        · left; exact eq_div_of_mul_eq h2sc_ne (by linear_combination h)
        · right; exact eq_div_of_mul_eq h2sc_ne (by linear_combination h)
      · rintro (rfl | rfl)
        · left; field_simp [h2sc_ne]; ring
        · right; field_simp [h2sc_ne]; ring
  exact ⟨hpH, hp0, huniq, hker, hinv_tan, heig_real, hreal_roots, hcx_roots⟩

/-- Real-vs-nonreal classification of the eigenvalues of $d\Phi_p|_{T_p H}$ (`Lemma c4-1l1`):
the eigenvalues are real iff $4|c| \le a$ and strictly nonreal complex conjugates iff
$a < 4|c|$. -/
theorem lem_c4_1l1_eigenvalue_im {a c : ℝ} (ha : 0 < a) (hc : c < 0) {μ : ℂ}
    (hμ : ∃ w : ℂ × ℂ × ℂ,
      w.2.2 = -(c : ℂ) * w.1 ∧ w ≠ 0 ∧
        ssVecFieldComplex a c (negRatioSingularPt c).1 w = μ • w) :
    (μ.im = 0 ↔ 4 * |c| ≤ a) ∧ (μ.im ≠ 0 ↔ a < 4 * |c|) := by
  have hcx := (lem_c4_1l1 ha hc).2.2.2.2.2.2.2 μ |>.mp hμ
  have him_zero_iff : μ.im = 0 ↔ 4 * |c| ≤ a := by
    by_cases h4c : 4 * |c| ≤ a
    · rw [ite_eq_left h4c] at hcx
      refine ⟨fun _ ↦ h4c, fun _ ↦ ?_⟩
      rcases hcx with rfl | rfl <;> exact Complex.ofReal_im _
    · rw [ite_eq_right h4c] at hcx
      have hlt : a < -4 * c := by
        have := not_le.mp h4c
        rw [abs_of_neg hc] at this
        linarith
      have hd_pos : 0 < Real.sqrt (16 * c ^ 2 - a ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
      have hs_pos : 0 < Real.sqrt (-2 * c) := Real.sqrt_pos.mpr (by linarith)
      have hden : (2 : ℂ) * (Real.sqrt (-2 * c) : ℂ) = ((2 * Real.sqrt (-2 * c) : ℝ) : ℂ) := by
        push_cast; rfl
      have hne0 : μ.im ≠ 0 := by
        rcases hcx with rfl | rfl
        · rw [hden, Complex.div_ofReal_im]
          simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_add,
            Complex.mul_im, Complex.I_re, Complex.I_im, one_mul, Complex.ofReal_re, mul_zero]
          exact (div_pos hd_pos (by positivity)).ne'
        · rw [hden, Complex.div_ofReal_im]
          simp only [Complex.sub_im, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_sub,
            Complex.mul_im, Complex.I_re, Complex.I_im, one_mul, Complex.ofReal_re, mul_zero]
          exact (div_neg_of_neg_of_pos (by linarith) (by positivity)).ne
      exact ⟨fun h ↦ absurd h hne0, fun h ↦ absurd h h4c⟩
  exact ⟨him_zero_iff, by simpa only [ne_eq, not_le] using him_zero_iff.not⟩

/-! ### 2. Strict Decrease of $g$ and Global Right Convergence (`Lemma c4-1l6`) -/

/-- For $a > 0$, the Lyapunov function $g(s) = c\alpha(s) + \eta(s)$ is strictly decreasing along
every nontrivial solution $\psi$ of `\eqref{s2}` on $I$. -/
theorem strictAntiOn_lyapG_of_nontrivial {a c : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I) :
    StrictAntiOn (fun s ↦ lyapG c (ψ s)) I := by
  have hsol := hmax.isSsSolOn
  have hanti : AntitoneOn (fun s ↦ lyapG c (ψ s)) I := antitoneOn_lyapG ha hsol
  intro x hx y hy hxy
  refine lt_of_le_of_ne (hanti hx hy hxy.le) fun heq ↦ ?_
  have hτ_zero : ∀ t ∈ Ioo x y, (ψ t).2.1 = 0 := fun t ht ↦ by
    have htI := hsol.ordConnected.out hx hy ⟨ht.1.le, ht.2.le⟩
    have hconst : ∀ u ∈ Ioo x y, lyapG c (ψ u) = lyapG c (ψ x) := fun u hu ↦ by
      have huI := hsol.ordConnected.out hx hy ⟨hu.1.le, hu.2.le⟩
      linarith [hanti hx huI hu.1.le, hanti huI hy hu.2.le]
    have hev : (fun u ↦ lyapG c (ψ u)) =ᶠ[𝓝 t] fun _ ↦ lyapG c (ψ x) :=
      Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) hconst
    have hd := (hasDerivAt_lyapG hsol htI).deriv
    rw [hev.deriv_eq, deriv_const'] at hd
    by_contra hne
    nlinarith [ha, hd, mul_self_pos.mpr hne]
  let m := (x + y) / 2
  have hm_oo : m ∈ Ioo x y := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hev : (fun u ↦ (ψ u).2.1) =ᶠ[𝓝 m] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hm_oo.1 hm_oo.2) hτ_zero
  exact deriv_tau_ne_zero_of_tau_eq_zero hsol hnontriv
    (hsol.ordConnected.out hx hy ⟨hm_oo.1.le, hm_oo.2.le⟩) (hτ_zero m hm_oo)
    (by rw [hev.deriv_eq, deriv_const'])

private lemma tendsto_of_sq_tendsto_same_sign {f : ℝ → ℝ} {L : ℝ} {F : Filter ℝ}
    (hL : L ≠ 0) (hsq : Tendsto (fun s ↦ f s ^ 2) F (𝓝 (L ^ 2)))
    (hsign : ∀ᶠ s in F, 0 ≤ f s * L) : Tendsto f F (𝓝 L) := by
  have hdiff : Tendsto (fun s ↦ |f s ^ 2 - L ^ 2| / |L|) F (𝓝 0) := by
    have h0 := (hsq.sub_const (L ^ 2)).abs
    rw [sub_self, abs_zero] at h0
    simpa only [zero_div] using h0.div_const |L|
  refine tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiff
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hsign] with s hs
  rw [Real.norm_eq_abs]
  have hsum_ge : |L| ≤ |f s + L| := by
    have hsq_le : L ^ 2 ≤ (f s + L) ^ 2 := by nlinarith [sq_nonneg (f s)]
    rw [← sq_abs L, ← sq_abs (f s + L)] at hsq_le
    nlinarith [abs_nonneg L, abs_nonneg (f s + L)]
  have habsL_pos : 0 < |L| := abs_pos.mpr hL
  have hsum_pos : 0 < |f s + L| := lt_of_lt_of_le habsL_pos hsum_ge
  calc |f s - L| = |f s - L| * |f s + L| / |f s + L| := by field_simp [hsum_pos.ne']
    _ = |f s ^ 2 - L ^ 2| / |f s + L| := by rw [← abs_mul, show (f s - L) * (f s + L) =
        f s ^ 2 - L ^ 2 by ring]
    _ ≤ |f s ^ 2 - L ^ 2| / |L| := div_le_div_of_nonneg_left (abs_nonneg _) habsL_pos hsum_ge

private lemma tendsto_of_sq_tendsto_zero {f : ℝ → ℝ} {F : Filter ℝ}
    (hsq : Tendsto (fun s ↦ f s ^ 2) F (𝓝 0)) : Tendsto f F (𝓝 0) := by
  rw [Metric.tendsto_nhds] at hsq ⊢
  intro ε hε
  filter_upwards [hsq (ε ^ 2) (sq_pos_of_pos hε)] with s hs
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg (f s))] at hs
  rw [Real.dist_eq, sub_zero]
  nlinarith [sq_abs (f s), abs_nonneg (f s)]

private lemma tendsto_limit_of_bounded_tau_zero {a c Mα Mη : ℝ} (ha : 0 < a) (hc : c < 0)
    {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} (hsol : IsSsSolOn a c ψ I) {F : Filter ℝ} [NeBot F]
    (hFI : ∀ᶠ s in F, s ∈ I) (hMα : ∀ᶠ s in F, |(ψ s).1| ≤ Mα)
    (hMη : ∀ᶠ s in F, |(ψ s).2.2| ≤ Mη)
    (hτ : Tendsto (fun s ↦ (ψ s).2.1) F (𝓝 0))
    (hτ' : Tendsto (fun s ↦ deriv (fun t ↦ (ψ t).2.1) s) F (𝓝 0)) :
    (ψ 0 ∈ setH → Tendsto ψ F (𝓝 (negRatioSingularPt c))) ∧
    (ψ 0 ∈ setC → Tendsto ψ F (𝓝 0)) := by
  have hMα_nn : 0 ≤ Mα := by
    obtain ⟨s, hs⟩ := hMα.exists
    exact (abs_nonneg _).trans hs
  have hMη_nn : 0 ≤ Mη := by
    obtain ⟨s, hs⟩ := hMη.exists
    exact (abs_nonneg _).trans hs
  have herr_α : Tendsto (fun s ↦ a * (ψ s).2.1 * (ψ s).1 ^ 2 -
      (ψ s).1 * deriv (fun t ↦ (ψ t).2.1) s + (ψ s).2.1 ^ 2 / 2) F (𝓝 0) := by
    have hbd : ∀ᶠ s in F, |a * (ψ s).2.1 * (ψ s).1 ^ 2 -
        (ψ s).1 * deriv (fun t ↦ (ψ t).2.1) s + (ψ s).2.1 ^ 2 / 2| ≤
        a * Mα ^ 2 * |(ψ s).2.1| + Mα * |deriv (fun t ↦ (ψ t).2.1) s| + |(ψ s).2.1| ^ 2 / 2 := by
      filter_upwards [hMα] with s hs
      have hα2 : (ψ s).1 ^ 2 ≤ Mα ^ 2 := by
        rw [← sq_abs (ψ s).1]; nlinarith [abs_nonneg (ψ s).1]
      calc |a * (ψ s).2.1 * (ψ s).1 ^ 2 - (ψ s).1 * deriv (fun t ↦ (ψ t).2.1) s +
              (ψ s).2.1 ^ 2 / 2|
          ≤ |a * (ψ s).2.1 * (ψ s).1 ^ 2 - (ψ s).1 * deriv (fun t ↦ (ψ t).2.1) s| +
              |(ψ s).2.1 ^ 2 / 2| := abs_add_le _ _
        _ ≤ |a * (ψ s).2.1 * (ψ s).1 ^ 2| + |(ψ s).1 * deriv (fun t ↦ (ψ t).2.1) s| +
              |(ψ s).2.1 ^ 2 / 2| := by gcongr; exact abs_sub _ _
        _ = a * |(ψ s).2.1| * (ψ s).1 ^ 2 + |(ψ s).1| * |deriv (fun t ↦ (ψ t).2.1) s| +
              |(ψ s).2.1| ^ 2 / 2 := by
            rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_nonneg (sq_nonneg (ψ s).1), abs_mul,
              abs_div, abs_two, abs_pow]
        _ ≤ a * |(ψ s).2.1| * Mα ^ 2 + Mα * |deriv (fun t ↦ (ψ t).2.1) s| +
              |(ψ s).2.1| ^ 2 / 2 := by gcongr
        _ = _ := by ring
    have h0' : Tendsto (fun s ↦ a * Mα ^ 2 * |(ψ s).2.1| +
        Mα * |deriv (fun t ↦ (ψ t).2.1) s| + |(ψ s).2.1| ^ 2 / 2) F (𝓝 0) := by
      simpa using ((hτ.abs.const_mul (a * Mα ^ 2)).add (hτ'.abs.const_mul Mα)).add
        ((hτ.abs.pow 2).div_const 2)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds h0' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (by simpa only [Real.norm_eq_abs] using hbd))
  have herr_η : Tendsto (fun s ↦ (ψ s).2.2 * deriv (fun t ↦ (ψ t).2.1) s +
      (c + a * (ψ s).2.1) * (ψ s).2.1 ^ 2 / 2 + a * (ψ s).2.1 / 2) F (𝓝 0) := by
    have h1 : Tendsto (fun s ↦ (ψ s).2.2 * deriv (fun t ↦ (ψ t).2.1) s) F (𝓝 0) := by
      have h0' : Tendsto (fun s ↦ Mη * |deriv (fun t ↦ (ψ t).2.1) s|) F (𝓝 0) := by
        simpa using hτ'.abs.const_mul Mη
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds h0' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
      filter_upwards [hMη] with s hs
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
    have h2 : Tendsto (fun s ↦ (c + a * (ψ s).2.1) * (ψ s).2.1 ^ 2 / 2 + a * (ψ s).2.1 / 2)
        F (𝓝 0) := by
      simpa using ((((tendsto_const_nhds.add (hτ.const_mul a)).mul (hτ.pow 2)).div_const 2).add
        ((hτ.const_mul a).div_const 2))
    simpa only [add_zero, add_assoc] using h1.add h2
  refine ⟨fun hH ↦ ?_, fun hC ↦ ?_⟩
  · have hα_sq : Tendsto (fun s ↦ (ψ s).1 ^ 2) F (𝓝 ((-1 / Real.sqrt (-2 * c)) ^ 2)) := by
      have hsub : Tendsto (fun s ↦ -(1 / 2) - (a * (ψ s).2.1 * (ψ s).1 ^ 2 -
          (ψ s).1 * deriv (fun t ↦ (ψ t).2.1) s + (ψ s).2.1 ^ 2 / 2)) F (𝓝 (-(1 / 2))) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub herr_α
      have hc_mul : Tendsto (fun s ↦ c * (ψ s).1 ^ 2) F (𝓝 (-(1 / 2))) := by
        refine hsub.congr' ?_
        filter_upwards [hFI] with s hs
        have hn := (lem_novo_setH hsol hH hs).1
        linarith
      have hdiv : Tendsto (fun s ↦ (c * (ψ s).1 ^ 2) / c) F (𝓝 (-(1 / 2) / c)) :=
        hc_mul.div_const c
      have hsq_eq : -(1 / 2) / c = (-1 / Real.sqrt (-2 * c)) ^ 2 := by
        rw [div_pow, neg_one_sq, Real.sq_sqrt (by linarith)]
        field_simp [hc.ne]
      simpa only [mul_div_cancel_left₀ _ hc.ne, hsq_eq] using hdiv
    have hη_sq : Tendsto (fun s ↦ (ψ s).2.2 ^ 2) F (𝓝 ((-c / Real.sqrt (-2 * c)) ^ 2)) := by
      have hsub : Tendsto (fun s ↦ -c / 2 - ((ψ s).2.2 * deriv (fun t ↦ (ψ t).2.1) s +
          (c + a * (ψ s).2.1) * (ψ s).2.1 ^ 2 / 2 + a * (ψ s).2.1 / 2)) F (𝓝 (-c / 2)) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub herr_η
      have hsq_eq : -c / 2 = (-c / Real.sqrt (-2 * c)) ^ 2 := by
        rw [div_pow, neg_sq, Real.sq_sqrt (by linarith)]
        field_simp [hc.ne]
      refine (hsq_eq ▸ hsub).congr' ?_
      filter_upwards [hFI] with s hs
      have hn := (lem_novo_setH hsol hH hs).2
      linarith
    have hs_pos : 0 < Real.sqrt (-2 * c) := Real.sqrt_pos.mpr (by linarith)
    have hα_lim : Tendsto (fun s ↦ (ψ s).1) F (𝓝 (-1 / Real.sqrt (-2 * c))) := by
      refine tendsto_of_sq_tendsto_same_sign (div_ne_zero (by norm_num) hs_pos.ne') hα_sq ?_
      filter_upwards [hFI] with s hs
      have hneg := (mem_setH_iff.mp (mem_setH_of_isSsSolOn hsol hH hs)).2
      exact mul_nonneg_of_nonpos_of_nonpos hneg.le (div_nonpos_of_nonpos_of_nonneg (by norm_num)
        hs_pos.le)
    have hη_lim : Tendsto (fun s ↦ (ψ s).2.2) F (𝓝 (-c / Real.sqrt (-2 * c))) := by
      refine tendsto_of_sq_tendsto_same_sign (div_ne_zero (by linarith) hs_pos.ne') hη_sq ?_
      filter_upwards [hFI] with s hs
      have hpos := setH_eta_pos (mem_setH_of_isSsSolOn hsol hH hs)
      exact mul_nonneg hpos.le (div_nonneg (by linarith) hs_pos.le)
    rw [negRatioSingularPt_def, nhds_prod_eq, nhds_prod_eq]
    exact hα_lim.prodMk (hτ.prodMk hη_lim)
  · have hα_sq : Tendsto (fun s ↦ (ψ s).1 ^ 2) F (𝓝 0) := by
      have hneg_α : Tendsto (fun s ↦ -(a * (ψ s).2.1 * (ψ s).1 ^ 2 -
          (ψ s).1 * deriv (fun t ↦ (ψ t).2.1) s + (ψ s).2.1 ^ 2 / 2)) F (𝓝 0) := by
        have h := herr_α.neg
        rwa [neg_zero] at h
      have hc_mul : Tendsto (fun s ↦ c * (ψ s).1 ^ 2) F (𝓝 0) := by
        refine hneg_α.congr' ?_
        filter_upwards [hFI] with s hs
        have hn := (lem_novo_setC hsol hC hs).1
        linarith
      simpa only [mul_div_cancel_left₀ _ hc.ne, zero_div] using hc_mul.div_const c
    have hη_sq : Tendsto (fun s ↦ (ψ s).2.2 ^ 2) F (𝓝 0) := by
      have hneg : Tendsto (fun s ↦ -(ψ s).2.2 * deriv (fun t ↦ (ψ t).2.1) s -
          (c + a * (ψ s).2.1) * (ψ s).2.1 ^ 2 / 2) F (𝓝 0) := by
        have h1 : Tendsto (fun s ↦ (ψ s).2.2 * deriv (fun t ↦ (ψ t).2.1) s) F (𝓝 0) := by
          have h0' : Tendsto (fun s ↦ Mη * |deriv (fun t ↦ (ψ t).2.1) s|) F (𝓝 0) := by
            simpa using hτ'.abs.const_mul Mη
          refine tendsto_zero_iff_norm_tendsto_zero.mpr
            (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0'
              (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
          filter_upwards [hMη] with s hs
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
        have h2 : Tendsto (fun s ↦ (c + a * (ψ s).2.1) * (ψ s).2.1 ^ 2 / 2) F (𝓝 0) := by
          simpa using ((tendsto_const_nhds.add (hτ.const_mul a)).mul (hτ.pow 2)).div_const 2
        simpa using h1.neg.sub h2
      refine hneg.congr' ?_
      filter_upwards [hFI] with s hs
      have hn := (lem_novo_setC hsol hC hs).2
      linarith
    rw [show (0 : ℝ × ℝ × ℝ) = (0, 0, 0) by rfl, nhds_prod_eq, nhds_prod_eq]
    exact (tendsto_of_sq_tendsto_zero hα_sq).prodMk (hτ.prodMk (tendsto_of_sq_tendsto_zero hη_sq))

/-- **Lemma `c4-1l6`** (`\label{c4-1l6}`, lines 865–872): for $a > 0$, $c < 0$, and a nontrivial
solution $\psi$ of `\eqref{s2}` with $\psi(0) \in H \cup C$, we have $\omega_+ = +\infty$, with
$\lim_{s \to +\infty} \psi(s) = p$ if $\psi(0) \in H$ and $\lim_{s \to +\infty} \psi(s) = (0,0,0)$
if $\psi(0) \in C$. -/
theorem lem_c4_1l6 {a c : ℝ} (ha : 0 < a) (hc : c < 0) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    (h0 : ψ 0 ∈ setH ∪ setC) :
    Ici 0 ⊆ I ∧ ¬ BddAbove I ∧
    (ψ 0 ∈ setH → Tendsto ψ atTop (𝓝 (negRatioSingularPt c))) ∧
    (ψ 0 ∈ setC → Tendsto ψ atTop (𝓝 0)) := by
  have hsol := hmax.isSsSolOn
  have hsign : ∀ s ∈ I, (ψ s).1 ≤ 0 ∧ 0 ≤ (ψ s).2.2 := fun s hs ↦ h0.elim
    (fun hH ↦ let hm := mem_setH_of_isSsSolOn hsol hH hs
      ⟨(mem_setH_iff.mp hm).2.le, (setH_eta_pos hm).le⟩)
    (fun hC ↦ let hm := mem_setC_iff.mp (mem_setC_of_isSsSolOn hsol hC hs); ⟨hm.2.2.1, hm.2.2.2⟩)
  let Mη := max (lyapG c (ψ 0)) 0
  let Mα := max (lyapG c (ψ 0) / (-c)) 0
  have hbd : ∀ s ∈ I ∩ Ioi 0, |(ψ s).1| ≤ Mα ∧ |(ψ s).2.2| ≤ Mη := fun s hs ↦ by
    have hg := antitoneOn_lyapG ha hsol hsol.zero_mem hs.1 hs.2.le
    simp only [lyapG_def] at hg
    obtain ⟨hα, hη⟩ := hsign s hs.1
    refine ⟨?_, ?_⟩
    · rw [abs_of_nonpos hα]
      exact ((le_div_iff₀ (neg_pos.mpr hc)).mpr (by
        rw [lyapG_def]; nlinarith)).trans (le_max_left _ _)
    · rw [abs_of_nonneg hη]
      exact (show (ψ s).2.2 ≤ lyapG c (ψ 0) by
        rw [lyapG_def]; nlinarith).trans (le_max_left _ _)
  obtain ⟨hIci, hunbdd, hτ, hτ'⟩ := lem_g2_right ha hmax hnontriv (Or.inl h0) hsol.zero_mem
    ⟨Mα, fun s hs ↦ (hbd s hs).1⟩
  have hlim := tendsto_limit_of_bounded_tau_zero ha hc hsol (F := atTop)
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs using hIci hs)
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs using
      (hbd s ⟨hIci hs.le, hs⟩).1)
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs using
      (hbd s ⟨hIci hs.le, hs⟩).2) hτ hτ'
  exact ⟨hIci, hunbdd, hlim.1, hlim.2⟩

/-! ### 3. Left-Endpoint and Spacelike Asymptotics (`Lemma c4-1l8l14`, `Corollary coroc5_6_9`) -/

private lemma unbdd_left_of_tendsto_abs_atTop {I : Set ℝ} (hI : IsOpen I) (h0 : (0 : ℝ) ∈ I)
    {f : ℝ → ℝ} (hf : Tendsto (fun s ↦ |f s|) (leftEnd I) atTop) :
    ¬ ∃ M : ℝ, ∀ s ∈ I ∩ Iio (0 : ℝ), |f s| ≤ M := by
  intro ⟨M, hM⟩
  obtain ⟨u, hu, hfu⟩ := (tendsto_leftEnd_atTop_iff ⟨0, h0⟩).mp hf (M + 1)
  have hmin : min u 0 ∈ I := by
    rcases le_total u 0 with h | h <;> simp [h, hu, h0]
  obtain ⟨s, hsI, hs_lt⟩ := exists_mem_I_inter_Iio hI hmin
  have h1 := hfu s ⟨hsI, hs_lt.trans_le (min_le_left _ _)⟩
  have h2 := hM s ⟨hsI, hs_lt.trans_le (min_le_right _ _)⟩
  linarith

private lemma unbdd_right_of_tendsto_abs_atTop {I : Set ℝ} (hI : IsOpen I) (h0 : (0 : ℝ) ∈ I)
    {f : ℝ → ℝ} (hf : Tendsto (fun s ↦ |f s|) (rightEnd I) atTop) :
    ¬ ∃ M : ℝ, ∀ s ∈ I ∩ Ioi (0 : ℝ), |f s| ≤ M := by
  intro ⟨M, hM⟩
  obtain ⟨u, hu, hfu⟩ := (tendsto_rightEnd_atTop_iff ⟨0, h0⟩).mp hf (M + 1)
  have hmax : max u 0 ∈ I := by
    rcases le_total u 0 with h | h <;> simp [h, hu, h0]
  obtain ⟨s, hsI, hs_gt⟩ := exists_mem_I_inter_Ioi hI hmax
  have h1 := hfu s ⟨hsI, (le_max_left _ _).trans_lt hs_gt⟩
  have h2 := hM s ⟨hsI, (le_max_right _ _).trans_lt hs_gt⟩
  linarith

/-- **Lemma `c4-1l8l14`** (`\label{c4-1l8l14}`, lines 875–889): for $a > 0$, $c < 0$, and a
nontrivial solution $\psi$ of `\eqref{s2}`:
(i) if $\psi(0) \in H \cup C$, then $\alpha \to -\infty$ at $\omega_-$ and either
$(\eta, c + a\tau) \to (+\infty, +\infty)$ at $\omega_-$ or $\omega_- = -\infty$ and
$(\eta, c + a\tau) \to (0, 0)$ as $s \to -\infty$;
(ii) if $\psi(0) \in S$, then at each end $\omega_\pm$ either
$(|\eta|, |c + a\tau|) \to (+\infty, +\infty)$ or the end is infinite and
$(\eta, c + a\tau) \to (0, 0)$. -/
theorem lem_c4_1l8l14 {a c : ℝ} (ha : 0 < a) (hc : c < 0) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I) :
    (ψ 0 ∈ setH ∪ setC →
      Tendsto (fun s ↦ (ψ s).1) (leftEnd I) atBot ∧
      ((Tendsto (fun s ↦ (ψ s).2.2) (leftEnd I) atTop ∧
        Tendsto (fun s ↦ c + a * (ψ s).2.1) (leftEnd I) atTop) ∨
       (Iic 0 ⊆ I ∧ ¬ BddBelow I ∧
        Tendsto (fun s ↦ (ψ s).2.2) atBot (𝓝 0) ∧
        Tendsto (fun s ↦ c + a * (ψ s).2.1) atBot (𝓝 0)))) ∧
    (ψ 0 ∈ setS →
      ((Tendsto (fun s ↦ |(ψ s).2.2|) (leftEnd I) atTop ∧
        Tendsto (fun s ↦ |c + a * (ψ s).2.1|) (leftEnd I) atTop) ∨
       (Iic 0 ⊆ I ∧ ¬ BddBelow I ∧
        Tendsto (fun s ↦ (ψ s).2.2) atBot (𝓝 0) ∧
        Tendsto (fun s ↦ c + a * (ψ s).2.1) atBot (𝓝 0))) ∧
      ((Tendsto (fun s ↦ |(ψ s).2.2|) (rightEnd I) atTop ∧
        Tendsto (fun s ↦ |c + a * (ψ s).2.1|) (rightEnd I) atTop) ∨
       (Ici 0 ⊆ I ∧ ¬ BddAbove I ∧
        Tendsto (fun s ↦ (ψ s).2.2) atTop (𝓝 0) ∧
        Tendsto (fun s ↦ c + a * (ψ s).2.1) atTop (𝓝 0)))) := by
  have hsol := hmax.isSsSolOn
  refine ⟨fun hHC ↦ ?_, fun hS ↦ ?_⟩
  · have hunbdd_l : ¬ ∃ Mα : ℝ, ∀ s ∈ I ∩ Iio (0 : ℝ), |(ψ s).1| ≤ Mα := fun ⟨Mα, hMα⟩ ↦ by
      obtain ⟨hIic, _, hτ_bot, hτ'_bot⟩ :=
        lem_g2_left ha hmax hnontriv (Or.inl hHC) hsol.zero_mem ⟨Mα, hMα⟩
      obtain ⟨_, ⟨Mη, hMη⟩, _⟩ :=
        lem_c41_i_left ha hmax hnontriv (Or.inl hHC) hsol.zero_mem ⟨Mα, hMα⟩
      have hbot_lim := tendsto_limit_of_bounded_tau_zero ha hc hsol (F := atBot)
        (by filter_upwards [eventually_lt_atBot (0 : ℝ)] with s hs using hIic hs.le)
        (by filter_upwards [eventually_lt_atBot (0 : ℝ)] with s hs using
          hMα s ⟨hIic hs.le, hs⟩)
        (by filter_upwards [eventually_lt_atBot (0 : ℝ)] with s hs using
          hMη s ⟨hIic hs.le, hs⟩) hτ_bot hτ'_bot
      obtain ⟨hIci, _, htop_H, htop_C⟩ := lem_c4_1l6 ha hc hmax hnontriv hHC
      have hcont_g : Continuous (fun q : ℝ × ℝ × ℝ ↦ lyapG c q) := by
        have heq : (fun q : ℝ × ℝ × ℝ ↦ lyapG c q) = fun q ↦ c * q.1 + q.2.2 :=
          funext fun q ↦ lyapG_def c q
        rw [heq]
        fun_prop
      have hg_anti := strictAntiOn_lyapG_of_nontrivial ha hmax hnontriv
      have hg01 : lyapG c (ψ 1) < lyapG c (ψ 0) :=
        hg_anti hsol.zero_mem (hIci (by norm_num : (1 : ℝ) ∈ Ici 0)) zero_lt_one
      have hboth : ∀ p₀ : ℝ × ℝ × ℝ,
          Tendsto ψ atBot (𝓝 p₀) → Tendsto ψ atTop (𝓝 p₀) → False := fun p₀ hpb hpt ↦ by
        have hgb : Tendsto (fun s ↦ lyapG c (ψ s)) atBot (𝓝 (lyapG c p₀)) :=
          (hcont_g.tendsto p₀).comp hpb
        have hgt : Tendsto (fun s ↦ lyapG c (ψ s)) atTop (𝓝 (lyapG c p₀)) :=
          (hcont_g.tendsto p₀).comp hpt
        have hle1 : lyapG c (ψ 0) ≤ lyapG c p₀ :=
          ge_of_tendsto hgb (eventually_atBot.mpr ⟨0, fun s hs ↦
            hg_anti.antitoneOn (hIic hs) hsol.zero_mem hs⟩)
        have hle2 : lyapG c p₀ ≤ lyapG c (ψ 1) :=
          le_of_tendsto hgt (eventually_atTop.mpr ⟨1, fun s hs ↦
            hg_anti.antitoneOn (hIci (by norm_num : (1 : ℝ) ∈ Ici 0))
              (hIci (le_trans zero_le_one hs)) hs⟩)
        linarith
      rcases hHC with hH | hC
      · exact hboth (negRatioSingularPt c) (hbot_lim.1 hH) (htop_H hH)
      · exact hboth 0 (hbot_lim.2 hC) (htop_C hC)
    obtain ⟨s₁, hs₁, hm₁, _, _⟩ :=
      ((lem_ln6 ha hmax hnontriv (Or.inl hHC)).2 hc 0 hsol.zero_mem).1 (Or.inl hunbdd_l)
    have hcont_α : ContinuousOn (fun s ↦ (ψ s).1) I :=
      continuous_fst.comp_continuousOn hsol.continuousOn
    have hunbdd_α₁ := tail_unbdd_of_left_unbdd hsol hs₁.1 hsol.zero_mem hcont_α hunbdd_l
    have hsign : ∀ s ∈ I, (ψ s).1 ≤ 0 ∧ 0 ≤ (ψ s).2.2 := fun s hs ↦ hHC.elim
      (fun hH ↦ let hm := mem_setH_of_isSsSolOn hsol hH hs
        ⟨(mem_setH_iff.mp hm).2.le, (setH_eta_pos hm).le⟩)
      (fun hC ↦ let hm := mem_setC_iff.mp (mem_setC_of_isSsSolOn hsol hC hs)
        ⟨hm.2.2.1, hm.2.2.2⟩)
    obtain ⟨hα_mon, hα_bot⟩ : MonotoneOn (fun t ↦ (ψ t).1) (I ∩ Iio s₁) ∧
        Tendsto (fun s ↦ (ψ s).1) (leftEnd I) atBot := by
      rcases exists_forall_le_or_ge_of_mono_unbdd hsol.isOpen hsol.ordConnected hs₁.1 hcont_α hm₁
          hunbdd_α₁ with ⟨hmon, hbot⟩ | ⟨_, htop⟩
      · exact ⟨hmon, (tendsto_leftEnd_atBot_iff ⟨0, hsol.zero_mem⟩).mpr fun B ↦
          let ⟨u, hu, hfu⟩ := hbot B; ⟨u, hu.1, hfu⟩⟩
      · obtain ⟨u, hu, hfu⟩ := htop 1
        obtain ⟨s, hs⟩ := exists_mem_I_inter_Iio hsol.isOpen hu.1
        linarith [(hsign s hs.1).1, hfu s hs]
    refine ⟨hα_bot, ?_⟩
    rcases lem_g3_left ha hmax hnontriv (Or.inl hHC) hsol.zero_mem hunbdd_l with
      ⟨hη_abs, hcab_abs⟩ | hright
    · left
      have hI_ev : ∀ᶠ s in leftEnd I, s ∈ I :=
        (leftEnd_hasBasis ⟨0, hsol.zero_mem⟩).mem_iff.mpr ⟨0, hsol.zero_mem, fun _ h ↦ h.1⟩
      have hs₁_ev : ∀ᶠ s in leftEnd I, s ∈ I ∩ Iio s₁ :=
        (leftEnd_hasBasis ⟨0, hsol.zero_mem⟩).mem_iff.mpr ⟨s₁, hs₁.1, Subset.rfl⟩
      have hη_top : Tendsto (fun s ↦ (ψ s).2.2) (leftEnd I) atTop := by
        refine hη_abs.congr' ?_
        filter_upwards [hI_ev] with s hs
        exact abs_of_nonneg (hsign s hs).2
      have hcab_top : Tendsto (fun s ↦ c + a * (ψ s).2.1) (leftEnd I) atTop := by
        refine hcab_abs.congr' ?_
        filter_upwards [hs₁_ev, hcab_abs.eventually (eventually_ge_atTop (-c + 1))] with s hs hge
        have hτ_nn : 0 ≤ (ψ s).2.1 :=
          deriv_nonneg_of_monotoneOn hsol.isOpen hα_mon (fun t ht ↦ hasDerivAt_alpha hsol ht.1) hs
        have hcab_pos : 0 ≤ c + a * (ψ s).2.1 := by
          by_contra hlt
          have hlt' := not_le.mp hlt
          rw [abs_of_neg hlt'] at hge
          nlinarith
        exact abs_of_nonneg hcab_pos
      exact ⟨hη_top, hcab_top⟩
    · exact Or.inr hright
  · obtain ⟨hl_abs, hr_abs⟩ := (lem_c40l4extra ha hmax hnontriv).2 hc.le hS
    have hunbdd_l := unbdd_left_of_tendsto_abs_atTop hsol.isOpen hsol.zero_mem hl_abs
    have hunbdd_r := unbdd_right_of_tendsto_abs_atTop hsol.isOpen hsol.zero_mem hr_abs
    have hg3 := lem_g3 ha hmax hnontriv (Or.inr hS) hsol.zero_mem
    exact ⟨hg3.1 hunbdd_l, hg3.2 hunbdd_r⟩

/-- **Corollary `coroc5_6_9`** (`\label{coroc5_6_9}`, lines 893–899): for a self-similar
spacelike solution $X : I \to Q_+^2$ to the curvature flow corresponding to a nontrivial solution
$\psi$ of `\eqref{s2}` with $a > 0$, $c < 0$, $\psi(0) \in H \cup C \cup S$, and curvature
$k(s) = c + a\tau(s)$ (generalizing the arc-length-parametrized statement; `curvature` is
parameterization-invariant):
(i) if $\psi(0) \in H \cup C$, then $\omega_+ = +\infty$, $\lim_{s \to +\infty} k(s) = c$, and
either $\lim_{s \to \omega_-} k(s) = +\infty$ or $\omega_- = -\infty$ with
$\lim_{s \to -\infty} k(s) = 0$;
(ii) if $\psi(0) \in S$, then at each end of $X$, $k(s)$ either converges to $0$ or is unbounded
($|k| \to +\infty$). -/
theorem cor_c5_6_9 {a c : ℝ} {X : ℝ → Fin 3 → ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) (ha : 0 < a) (hc : c < 0)
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    (h0 : ψ 0 ∈ setH ∪ setC ∪ setS) (hk : ∀ s ∈ I, curvature X s = c + a * (ψ s).2.1) :
    (ψ 0 ∈ setH ∪ setC →
      Ici 0 ⊆ I ∧ ¬ BddAbove I ∧
      Tendsto (curvature X) atTop (𝓝 c) ∧
      (Tendsto (curvature X) (leftEnd I) atTop ∨
        (Iic 0 ⊆ I ∧ ¬ BddBelow I ∧ Tendsto (curvature X) atBot (𝓝 0)))) ∧
    (ψ 0 ∈ setS →
      (Tendsto (fun s ↦ |curvature X s|) (leftEnd I) atTop ∨
        (Iic 0 ⊆ I ∧ ¬ BddBelow I ∧ Tendsto (curvature X) atBot (𝓝 0))) ∧
      (Tendsto (fun s ↦ |curvature X s|) (rightEnd I) atTop ∨
        (Ici 0 ⊆ I ∧ ¬ BddAbove I ∧ Tendsto (curvature X) atTop (𝓝 0)))) := by
  have ⟨r₀, hr₀⟩ := hX.nonempty
  have hleft_I : ∀ᶠ s in leftEnd I, s ∈ I :=
    (leftEnd_hasBasis hX.nonempty).mem_iff.mpr ⟨r₀, hr₀, fun _ h ↦ h.1⟩
  have hright_I : ∀ᶠ s in rightEnd I, s ∈ I :=
    (rightEnd_hasBasis hX.nonempty).mem_iff.mpr ⟨r₀, hr₀, fun _ h ↦ h.1⟩
  have hk_left : Tendsto (fun s ↦ c + a * (ψ s).2.1) (leftEnd I) atTop →
      Tendsto (curvature X) (leftEnd I) atTop := fun h ↦
    h.congr' (by filter_upwards [hleft_I] with s hs using (hk s hs).symm)
  have hk_abs_left : Tendsto (fun s ↦ |c + a * (ψ s).2.1|) (leftEnd I) atTop →
      Tendsto (fun s ↦ |curvature X s|) (leftEnd I) atTop := fun h ↦
    h.congr' (by filter_upwards [hleft_I] with s hs using by rw [hk s hs])
  have hk_abs_right : Tendsto (fun s ↦ |c + a * (ψ s).2.1|) (rightEnd I) atTop →
      Tendsto (fun s ↦ |curvature X s|) (rightEnd I) atTop := fun h ↦
    h.congr' (by filter_upwards [hright_I] with s hs using by rw [hk s hs])
  have hk_bot : Iic 0 ⊆ I → Tendsto (fun s ↦ c + a * (ψ s).2.1) atBot (𝓝 0) →
      Tendsto (curvature X) atBot (𝓝 0) := fun hIic h ↦
    h.congr' (by filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs using
      (hk s (hIic hs)).symm)
  have hk_top_0 : Ici 0 ⊆ I → Tendsto (fun s ↦ c + a * (ψ s).2.1) atTop (𝓝 0) →
      Tendsto (curvature X) atTop (𝓝 0) := fun hIci h ↦
    h.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs using
      (hk s (hIci hs)).symm)
  rcases h0 with hHC₀ | hS₀
  · refine ⟨fun _ ↦ ?_, fun hS ↦ False.elim (hHC₀.elim
        (fun hH ↦ Set.disjoint_left.mp disjoint_setH_setS hH hS)
        (fun hC ↦ Set.disjoint_left.mp disjoint_setC_setS hC hS))⟩
    obtain ⟨hIci, hunbdd, hlimH, hlimC⟩ := lem_c4_1l6 ha hc hmax hnontriv hHC₀
    have hτ_top : Tendsto (fun s ↦ (ψ s).2.1) atTop (𝓝 0) := by
      have hproj : Continuous (fun q : ℝ × ℝ × ℝ ↦ q.2.1) := continuous_fst.comp continuous_snd
      rcases hHC₀ with hH | hC
      · simpa only [Function.comp_def, negRatioSingularPt_snd_fst] using
          (hproj.tendsto _).comp (hlimH hH)
      · simpa only [Function.comp_def, Prod.fst_zero, Prod.snd_zero] using
          (hproj.tendsto _).comp (hlimC hC)
    have hk_top : Tendsto (curvature X) atTop (𝓝 c) := by
      have hcab : Tendsto (fun s ↦ c + a * (ψ s).2.1) atTop (𝓝 c) := by
        simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hτ_top.const_mul a)
      exact hcab.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs using
        (hk s (hIci hs)).symm)
    have hl := (lem_c4_1l8l14 ha hc hmax hnontriv).1 hHC₀
    refine ⟨hIci, hunbdd, hk_top, ?_⟩
    rcases hl.2 with ⟨_, hcab⟩ | ⟨hIic, hnb, _, hcab⟩
    · exact Or.inl (hk_left hcab)
    · exact Or.inr ⟨hIic, hnb, hk_bot hIic hcab⟩
  · refine ⟨fun hHC ↦ False.elim (hHC.elim
        (fun hH ↦ Set.disjoint_left.mp disjoint_setH_setS hH hS₀)
        (fun hC ↦ Set.disjoint_left.mp disjoint_setC_setS hC hS₀)), fun _ ↦ ?_⟩
    obtain ⟨hl, hr⟩ := (lem_c4_1l8l14 ha hc hmax hnontriv).2 hS₀
    refine ⟨?_, ?_⟩
    · rcases hl with ⟨_, hcab⟩ | ⟨hIic, hnb, _, hcab⟩
      · exact Or.inl (hk_abs_left hcab)
      · exact Or.inr ⟨hIic, hnb, hk_bot hIic hcab⟩
    · rcases hr with ⟨_, hcab⟩ | ⟨hIci, hnb, _, hcab⟩
      · exact Or.inl (hk_abs_right hcab)
      · exact Or.inr ⟨hIci, hnb, hk_top_0 hIci hcab⟩

end Papers.arxiv_2109_03677

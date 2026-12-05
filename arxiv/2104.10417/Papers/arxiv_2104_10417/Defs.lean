module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shodai Kubota, "Subdifferential
   decomposition of 1D-regularized total variation with nonhomogeneous coefficients",
   arXiv:2104.10417, https://arxiv.org/abs/2104.10417. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Convex.Subdifferential
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Sobolev.W1p.Basic

/-!
# Definitions and Standing Assumptions for 1D-Regularized Total Variation

This module introduces the canonical function spaces, coefficient regularity and positivity
assumptions, approximating smooth convex integrands, set-valued sign graph, regularized total
variation functionals, and subdifferential/elliptic operators studied in Shodai Kubota,
*Subdifferential decomposition of 1D-regularized total variation with nonhomogeneous coefficients*
(`arXiv:2104.10417`).

## Main declarations

* `Papers.arxiv_2104_10417.omegaInterval`, `HSpace`, `VSpace`, `V0Space`, `H2Space`, `W11Space`:
  the spatial interval `(-L, L)` and canonical Lebesgue/Sobolev spaces `L²(-L, L)`, `H¹(-L, L)`,
  `H¹₀(-L, L)`, `H²(-L, L)`, and `W^{1,1}(-L, L)`.
* `Papers.arxiv_2104_10417.CoeffHypothesis`: standing nonnegativity `0 ≤ α` and strict positivity
  `0 < β` of the continuous representatives of `α, β ∈ H¹(-L, L)` on `[-L, L]`.
* `Papers.arxiv_2104_10417.fEps`, `fEpsDeriv`, `sgnSet`: the smooth regularizations
  `y ↦ √(ε² + y²)`, their derivatives `y ↦ y / √(ε² + y²)`, and the set-valued sign graph `Sgn`.
* `Papers.arxiv_2104_10417.vTilde`, `vAlpha`, `wBeta`, `phiAlphaBeta`, `phiEps`: the weighted
  `W^{1,1}` seminorm, the generalized total variation `V_α`, the quadratic energy `W_β`, the
  regularized total variation `Φ_{α,β} = V_α + W_β`, and its `ε`-regularizations `Φ_{α,β}^ε`.
* `Papers.arxiv_2104_10417.opAEpsGraph`, `opA0`: the graph relation of the approximating
  operators `𝒜^ε` (`ε > 0`) and the set-valued limiting operator `𝒜^0`.
* `Papers.arxiv_2104_10417.rhoMap`, `rhoInv`: the monotone graph `r ↦ a Sgn(r) + b r` and its
  single-valued Lipschitz inverse `r ↦ ([r - a]⁺ - [r + a]⁻) / b`.

## Source correspondence

* `main.tex`:
  * Section 1 & Section 2 (`\label{ass01}`): `omegaInterval`, `HSpace`, `VSpace`, `V0Space`,
    `H2Space`, `W11Space`, `CoeffHypothesis`.
  * Equations `\eqref{Phi}`–`\eqref{W}` and Remark `\ref{Rem.V_alp}`: `vTilde`, `vAlpha`,
    `wBeta`, `phiAlphaBeta`.
  * Example `\ref{exConvex}` (`\eqref{f_eps}`, `\eqref{Sgn^d}`): `fEps`, `fEpsDeriv`, `sgnSet`.
  * Remark `\ref{Rem.Phi_eps}` (`\eqref{phi.e}`) & Remark `\ref{lem.op.ap}`: `phiEps`,
    `opAEpsGraph`.
  * Equations `\eqref{A.0}`–`\eqref{A.0f}` & `\eqref{claim5-01}`–`\eqref{claim5-02}`: `opA0`,
    `rhoMap`, `rhoInv`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_10417

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

/-! ### Spatial Domain and Canonical Function Spaces -/

section Spaces

/-- The bounded open spatial interval `Ω = (-L, L) ⊂ ℝ`. -/
def omegaInterval (L : ℝ) : Opens ℝ := ⟨Ioo (-L) L, isOpen_Ioo⟩

/-- Definitional unfolding of `omegaInterval`. -/
theorem omegaInterval_def (L : ℝ) : omegaInterval L = ⟨Ioo (-L) L, isOpen_Ioo⟩ := rfl

/-- Coercion of `omegaInterval L` to `Set ℝ` is `Ioo (-L) L`. -/
@[simp]
theorem coe_omegaInterval (L : ℝ) : ((omegaInterval L : Opens ℝ) : Set ℝ) = Ioo (-L) L := rfl

/-- The ambient Hilbert space `H = L²(-L, L)`. -/
abbrev HSpace (L : ℝ) : Type := Lp ℝ 2 (volume.restrict (Ioo (-L) L))

/-- The first-order Sobolev space `V = H¹(-L, L)`. -/
abbrev VSpace (L : ℝ) : Type := TauCeti.W1p volume (omegaInterval L) 2

/-- The zero-trace Sobolev subspace `H¹₀(-L, L) ⊂ V`. -/
abbrev V0Space (L : ℝ) : Submodule ℝ (VSpace L) :=
  (TauCeti.w1p0Submodule volume (omegaInterval L) 2).toSubmodule

/-- The second-order Sobolev space `H²(-L, L)`. -/
abbrev H2Space (L : ℝ) : Type := TauCeti.Wkp volume (omegaInterval L) 2 2

/-- The first-order `L¹`-Sobolev space `W^{1,1}(-L, L)`. -/
abbrev W11Space (L : ℝ) : Type := TauCeti.W1p volume (omegaInterval L) 1

/-- The continuous representative on `[-L, L]` of an element of `VSpace L`. -/
def contRep {L : ℝ} (hL : 0 < L) (u : VSpace L) : C(Icc (-L) L, ℝ) :=
  TauCeti.W1p.intervalRepresentativeL (neg_lt_self hL) u

/-- Definitional unfolding of `contRep`. -/
theorem contRep_def {L : ℝ} (hL : 0 < L) (u : VSpace L) :
    contRep hL u = TauCeti.W1p.intervalRepresentativeL (neg_lt_self hL) u := rfl

/-- Endpoint trace `(u(-L), u(L))` of an element of `VSpace L`. -/
def bdryTrace {L : ℝ} (hL : 0 < L) (u : VSpace L) : ℝ × ℝ :=
  TauCeti.W1p.intervalTraceL (neg_lt_self hL) u

/-- Definitional unfolding of `bdryTrace`. -/
theorem bdryTrace_def {L : ℝ} (hL : 0 < L) (u : VSpace L) :
    bdryTrace hL u = TauCeti.W1p.intervalTraceL (neg_lt_self hL) u := rfl

/-- Characterization of `V0Space L` by vanishing endpoint traces at `-L` and `L`. -/
theorem mem_v0Space_iff_bdryTrace_eq_zero {L : ℝ} (hL : 0 < L) (u : VSpace L) :
    u ∈ V0Space L ↔ bdryTrace hL u = 0 :=
  TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) (neg_lt_self hL) u

end Spaces

/-! ### Coefficient Assumptions (`\eqref{ass01}`) -/

section Coefficients

/-- Standing assumption `\eqref{ass01}` on the nonhomogeneous coefficients `α, β ∈ H¹(-L, L)`:
their continuous representatives on `[-L, L]` satisfy `α ≥ 0` and `β > 0` on `[-L, L]`. -/
structure CoeffHypothesis {L : ℝ} (hL : 0 < L) (α β : VSpace L) : Prop where
  /-- Nonnegativity `α(x) ≥ 0` on `[-L, L]`. -/
  alpha_nonneg : ∀ x : Icc (-L) L, 0 ≤ contRep hL α x
  /-- Strict positivity `β(x) > 0` on `[-L, L]`. -/
  beta_pos : ∀ x : Icc (-L) L, 0 < contRep hL β x

/-- Compactness of `[-L, L]` gives a uniform upper bound on `|contRep hL u x|`. -/
theorem exists_contRep_abs_le {L : ℝ} (hL : 0 < L) (u : VSpace L) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Icc (-L) L, |contRep hL u x| ≤ M := by
  refine ⟨‖contRep hL u‖, norm_nonneg _, fun x ↦ ?_⟩
  simpa [Real.norm_eq_abs] using (contRep hL u).norm_coe_le_norm x

/-- Compactness of `[-L, L]` gives a strictly positive uniform lower bound `βmin > 0` for `β`. -/
theorem CoeffHypothesis.exists_beta_pos_min {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) :
    ∃ βmin : ℝ, 0 < βmin ∧ ∀ x : Icc (-L) L, βmin ≤ contRep hL β x := by
  let g : ℝ → ℝ := fun x ↦ contRep hL β (projIcc (-L) L (by linarith) x)
  have hg_cont : Continuous g := (contRep hL β).continuous.comp continuous_projIcc
  obtain ⟨x₀, hx₀_mem, hx₀⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by linarith : -L ≤ L)) hg_cont.continuousOn
  have hx₀_eq : g x₀ = contRep hL β ⟨x₀, hx₀_mem⟩ := by
    simp only [g, projIcc_of_mem (by linarith : -L ≤ L) hx₀_mem]
  refine ⟨contRep hL β ⟨x₀, hx₀_mem⟩, hcoeff.beta_pos ⟨x₀, hx₀_mem⟩, fun x ↦ ?_⟩
  rw [← hx₀_eq]
  have hle : g x₀ ≤ g x := hx₀ x.2
  simpa only [g, projIcc_of_mem (by linarith : -L ≤ L) x.2] using hle

end Coefficients

/-! ### Elementary Convex Functions and Set-Valued Sign Graph (`Example \ref{exConvex}`) -/

section ScalarConvex

/-- Smooth convex approximation `f^ε(y) = √(ε² + y²)` (`\eqref{f_eps}`). -/
def fEps (ε y : ℝ) : ℝ := Real.sqrt (ε ^ 2 + y ^ 2)

/-- Definitional unfolding of `fEps`. -/
theorem fEps_def (ε y : ℝ) : fEps ε y = Real.sqrt (ε ^ 2 + y ^ 2) := rfl

/-- Derivative `(f^ε)'(y) = y / √(ε² + y²)` for `ε > 0`. -/
def fEpsDeriv (ε y : ℝ) : ℝ := y / Real.sqrt (ε ^ 2 + y ^ 2)

/-- Definitional unfolding of `fEpsDeriv`. -/
theorem fEpsDeriv_def (ε y : ℝ) : fEpsDeriv ε y = y / Real.sqrt (ε ^ 2 + y ^ 2) := rfl

/-- At `ε = 0`, `f^0(y) = |y|`. -/
@[simp]
theorem fEps_zero (y : ℝ) : fEps 0 y = |y| := by
  simp [fEps, Real.sqrt_sq_eq_abs]

/-- Nonnegativity `0 ≤ f^ε(y)`. -/
theorem fEps_nonneg (ε y : ℝ) : 0 ≤ fEps ε y := Real.sqrt_nonneg _

/-- Lower bound `|y| ≤ f^ε(y)`. -/
theorem abs_le_fEps (ε y : ℝ) : |y| ≤ fEps ε y := by
  rw [← fEps_zero]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])

/-- Upper bound `f^ε(y) ≤ |ε| + |y|`. -/
theorem fEps_le_abs_add_abs (ε y : ℝ) : fEps ε y ≤ |ε| + |y| := by
  rw [fEps, Real.sqrt_le_left (by positivity)]
  have h1 : ε ^ 2 = |ε| ^ 2 := (sq_abs ε).symm
  have h2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
  nlinarith [abs_nonneg ε, abs_nonneg y]

/-- Uniform approximation bound `0 ≤ f^ε(y) - |y| ≤ ε` for `ε ≥ 0`. -/
theorem fEps_sub_abs_le {ε : ℝ} (hε : 0 ≤ ε) (y : ℝ) : fEps ε y - |y| ≤ ε := by
  have h1 := fEps_le_abs_add_abs ε y
  rw [abs_of_nonneg hε] at h1
  linarith

/-- Uniform derivative bound `|(f^ε)'(y)| ≤ 1` for all `ε, y ∈ ℝ`. -/
theorem abs_fEpsDeriv_le_one (ε y : ℝ) : |fEpsDeriv ε y| ≤ 1 := by
  rw [fEpsDeriv, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  by_cases hs : Real.sqrt (ε ^ 2 + y ^ 2) = 0
  · simp [hs]
  · rw [div_le_one (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs))]
    exact abs_le_fEps ε y

/-- Pointwise subgradient inequality for `f^ε` when `ε > 0`. -/
theorem fEps_add_deriv_mul_sub_le {ε : ℝ} (hε : 0 < ε) (y z : ℝ) :
    fEps ε y + fEpsDeriv ε y * (z - y) ≤ fEps ε z := by
  have hs_pos : 0 < Real.sqrt (ε ^ 2 + y ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hs_sq : Real.sqrt (ε ^ 2 + y ^ 2) ^ 2 = ε ^ 2 + y ^ 2 :=
    Real.sq_sqrt (by positivity)
  have h1 : fEps ε y + fEpsDeriv ε y * (z - y) =
      (ε ^ 2 + y * z) / Real.sqrt (ε ^ 2 + y ^ 2) := by
    rw [fEps, fEpsDeriv]
    field_simp [hs_pos.ne']
    nlinarith [hs_sq]
  rw [h1, div_le_iff₀ hs_pos, fEps]
  by_cases hnum : ε ^ 2 + y * z ≤ 0
  · exact hnum.trans (mul_nonneg (Real.sqrt_nonneg _) hs_pos.le)
  · push Not at hnum
    have hsq : (ε ^ 2 + y * z) ^ 2 ≤ (ε ^ 2 + z ^ 2) * (ε ^ 2 + y ^ 2) := by
      nlinarith [sq_nonneg (ε * (y - z))]
    have hsqrt : ε ^ 2 + y * z ≤ Real.sqrt ((ε ^ 2 + z ^ 2) * (ε ^ 2 + y ^ 2)) :=
      (Real.le_sqrt (by positivity) (by positivity)).2 hsq
    rwa [Real.sqrt_mul (by positivity)] at hsqrt

/-- The set-valued sign graph `Sgn : ℝ → 2^ℝ` (`\eqref{Sgn^d}`). -/
def sgnSet (ξ : ℝ) : Set ℝ :=
  if ξ ≠ 0 then {ξ / |ξ|} else Icc (-1) 1

/-- Definitional unfolding of `sgnSet`. -/
theorem sgnSet_def (ξ : ℝ) :
    sgnSet ξ = if ξ ≠ 0 then {ξ / |ξ|} else Icc (-1) 1 := rfl

/-- Characterization `s ∈ sgnSet ξ ↔ |s| ≤ 1 ∧ s * ξ = |ξ|`. -/
theorem mem_sgnSet_iff {ξ s : ℝ} : s ∈ sgnSet ξ ↔ |s| ≤ 1 ∧ s * ξ = |ξ| := by
  rw [sgnSet_def]
  split_ifs with hξ
  · simp only [mem_singleton_iff]
    constructor
    · rintro rfl
      refine ⟨?_, ?_⟩
      · rw [abs_div, abs_abs, div_self (abs_ne_zero.2 hξ)]
      · rw [div_mul_eq_mul_div, ← sq, ← sq_abs, sq,
          mul_div_cancel_left₀ _ (abs_ne_zero.2 hξ)]
    · rintro ⟨_, hmul⟩
      have hsq : s * |ξ| = ξ := by
        rcases le_or_gt 0 ξ with hge | hlt
        · rw [abs_of_nonneg hge] at hmul ⊢
          exact hmul
        · rw [abs_of_neg hlt] at hmul ⊢
          linarith
      exact eq_div_of_mul_eq (abs_ne_zero.2 hξ) hsq
  · push Not at hξ
    subst hξ
    simp [abs_le]

/-- At `ξ > 0`, `sgnSet ξ = {1}`. -/
theorem sgnSet_of_pos {ξ : ℝ} (hξ : 0 < ξ) : sgnSet ξ = {1} := by
  rw [sgnSet_def, ite_eq_left_iff.2 fun h ↦ absurd hξ.ne' h, abs_of_pos hξ, div_self hξ.ne']

/-- At `ξ < 0`, `sgnSet ξ = {-1}`. -/
theorem sgnSet_of_neg {ξ : ℝ} (hξ : ξ < 0) : sgnSet ξ = {-1} := by
  rw [sgnSet_def, ite_eq_left_iff.2 fun h ↦ absurd hξ.ne h, abs_of_neg hξ,
    div_neg, div_self hξ.ne]

/-- At `ξ = 0`, `sgnSet 0 = [-1, 1]`. -/
@[simp]
theorem sgnSet_zero : sgnSet 0 = Icc (-1) 1 := by
  simp [sgnSet_def]

/-- Pointwise subgradient inequality for `|·|`: if `s ∈ sgnSet ξ`, then
`|ξ| + s * (η - ξ) ≤ |η|`. -/
theorem abs_add_mul_sub_le_of_mem_sgnSet {ξ s : ℝ} (hs : s ∈ sgnSet ξ) (η : ℝ) :
    |ξ| + s * (η - ξ) ≤ |η| := by
  obtain ⟨hs1, hmul⟩ := mem_sgnSet_iff.1 hs
  have h1 : |ξ| + s * (η - ξ) = s * η := by linarith
  rw [h1]
  calc
    s * η ≤ |s * η| := le_abs_self _
    _ = |s| * |η| := abs_mul s η
    _ ≤ 1 * |η| := mul_le_mul_of_nonneg_right hs1 (abs_nonneg η)
    _ = |η| := one_mul _

/-- Identification of the scalar subdifferential `∂|·|(y) = Sgn(y)` (`Example \ref{exConvex}`). -/
theorem subdifferential_abs_eq_sgnSet (y : ℝ) :
    TauCeti.subdifferential (innerₗ ℝ) (fun z : ℝ ↦ ((|z| : ℝ) : EReal)) y = sgnSet y := by
  ext s
  refine (TauCeti.mem_subdifferential_coe_iff (B := innerₗ ℝ) (f := fun z : ℝ ↦ |z|)
    (x := y) (y := s)).trans ((mem_sgnSet_iff (ξ := y) (s := s)).trans ?_).symm
  simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
  constructor
  · rintro ⟨hs1, hmul⟩ z
    have h := abs_add_mul_sub_le_of_mem_sgnSet (mem_sgnSet_iff.2 ⟨hs1, hmul⟩) z
    linarith [mul_comm s (z - y)]
  · intro h
    have h0 : |y| + s * (0 - y) ≤ |0| := h 0
    have h2 : |y| + s * (2 * y - y) ≤ |2 * y| := h (2 * y)
    have hpos : |y| + s * (y + 1 - y) ≤ |y + 1| := h (y + 1)
    have hneg : |y| + s * (y - 1 - y) ≤ |y - 1| := h (y - 1)
    simp only [zero_sub, mul_neg, abs_zero] at h0
    have hmul : s * y = |y| := by
      rw [show 2 * y - y = y by ring, abs_mul, Nat.abs_ofNat] at h2
      linarith
    have hs_le : s ≤ 1 := by
      rw [show y + 1 - y = 1 by ring, mul_one] at hpos
      linarith [abs_add_le y 1, abs_one (α := ℝ)]
    have hs_ge : -1 ≤ s := by
      rw [show y - 1 - y = -1 by ring, mul_neg_one] at hneg
      have habs : |y - 1| ≤ |y| + 1 := by
        simpa [sub_eq_add_neg] using abs_add_le y (-1)
      linarith
    exact ⟨abs_le.2 ⟨hs_ge, hs_le⟩, hmul⟩

/-- Identification of the scalar subdifferential `∂f^ε(y) = {(f^ε)'(y)}` for `ε > 0`. -/
theorem subdifferential_fEps_eq_singleton {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    TauCeti.subdifferential (innerₗ ℝ) (fun z : ℝ ↦ (fEps ε z : EReal)) y = {fEpsDeriv ε y} := by
  ext s
  refine (TauCeti.mem_subdifferential_coe_iff (B := innerₗ ℝ) (f := fEps ε)
    (x := y) (y := s)).trans (mem_singleton_iff.symm.trans ?_).symm
  simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
  constructor
  · rintro rfl z
    have h := fEps_add_deriv_mul_sub_le hε y z
    linarith [mul_comm (fEpsDeriv ε y) (z - y)]
  · intro h
    have hdiff : HasDerivAt (fEps ε) (fEpsDeriv ε y) y := by
      have hinner : HasDerivAt (fun t : ℝ ↦ ε ^ 2 + t ^ 2) (2 * y) y := by
        simpa using (hasDerivAt_pow 2 y).const_add (ε ^ 2)
      have hpos : ε ^ 2 + y ^ 2 ≠ 0 := by positivity
      have hsq := HasDerivAt.sqrt hinner hpos
      have heq : (2 * y) / (2 * Real.sqrt (ε ^ 2 + y ^ 2)) = fEpsDeriv ε y := by
        rw [fEpsDeriv]
        field_simp [Real.sqrt_ne_zero'.2 (by positivity : 0 < ε ^ 2 + y ^ 2)]
      rwa [heq] at hsq
    have hle : ∀ t : ℝ, s * (t - y) ≤ fEps ε t - fEps ε y := fun t ↦ by linarith [h t]
    have hslope_pos : ∀ δ : ℝ, 0 < δ → s ≤ δ⁻¹ * (fEps ε (y + δ) - fEps ε y) :=
      fun δ hδ ↦ by
        rw [inv_mul_eq_div, le_div_iff₀ hδ]
        have h1 := hle (y + δ)
        linarith
    have hslope_neg : ∀ δ : ℝ, 0 < δ → (-δ)⁻¹ * (fEps ε (y + -δ) - fEps ε y) ≤ s :=
      fun δ hδ ↦ by
        rw [inv_mul_eq_div, div_le_iff_of_neg (neg_lt_zero.2 hδ)]
        have h1 := hle (y + -δ)
        linarith
    have htend0 := hasDerivAt_iff_tendsto_slope_zero.1 hdiff
    have htend_pos : Filter.Tendsto (fun δ : ℝ ↦ δ⁻¹ * (fEps ε (y + δ) - fEps ε y))
        (nhdsWithin 0 (Ioi 0)) (nhds (fEpsDeriv ε y)) := by
      have hsub : nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhdsWithin (0 : ℝ) {0}ᶜ :=
        nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx
      simpa [smul_eq_mul] using htend0.mono_left hsub
    have htend_neg : Filter.Tendsto (fun δ : ℝ ↦ (-δ)⁻¹ * (fEps ε (y + -δ) - fEps ε y))
        (nhdsWithin 0 (Ioi 0)) (nhds (fEpsDeriv ε y)) := by
      have hcomp : Filter.Tendsto (fun δ : ℝ ↦ -δ) (nhdsWithin 0 (Ioi 0))
          (nhdsWithin (0 : ℝ) {0}ᶜ) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with δ hδ
          exact mem_compl_singleton_iff.2 (neg_ne_zero.2 hδ.ne')
      simpa [Function.comp_def, smul_eq_mul] using htend0.comp hcomp
    have hmem_ioi : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioi 0), δ ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    have hle1 : s ≤ fEpsDeriv ε y :=
      ge_of_tendsto htend_pos (hmem_ioi.mono fun δ hδ ↦ hslope_pos δ hδ)
    have hle2 : fEpsDeriv ε y ≤ s :=
      le_of_tendsto htend_neg (hmem_ioi.mono fun δ hδ ↦ hslope_neg δ hδ)
    exact le_antisymm hle1 hle2

end ScalarConvex

/-! ### Functionals and Operators (`\eqref{Phi}`--`\eqref{W}`, `\eqref{phi.e}`, `\eqref{A.0}`) -/

section FunctionalsAndOperators

/-- The weighted `W^{1,1}` seminorm `\widetilde{V}_α(θ) = ∫_Ω α |∂_x θ| dx`
(`Remark \ref{Rem.V_alp}`). -/
def vTilde {L : ℝ} (α : VSpace L) (u : W11Space L) : ℝ :=
  ∫ x in Ioo (-L) L, TauCeti.W1p.value α x * |TauCeti.W1p.gradient u x|

/-- Definitional unfolding of `vTilde`. -/
theorem vTilde_def {L : ℝ} (α : VSpace L) (u : W11Space L) :
    vTilde α u = ∫ x in Ioo (-L) L, TauCeti.W1p.value α x * |TauCeti.W1p.gradient u x| := rfl

/-- Admissible test-function set `{φ ∈ H¹₀(-L, L) | |φ(x)| ≤ α(x) on [-L, L]}` for `V_α`. -/
def admissibleTestSet {L : ℝ} (hL : 0 < L) (α : VSpace L) : Set (VSpace L) :=
  {φ ∈ V0Space L | ∀ x : Icc (-L) L, |contRep hL φ x| ≤ contRep hL α x}

/-- Definitional unfolding of `admissibleTestSet`. -/
theorem admissibleTestSet_def {L : ℝ} (hL : 0 < L) (α : VSpace L) :
    admissibleTestSet hL α =
      {φ ∈ V0Space L | ∀ x : Icc (-L) L, |contRep hL φ x| ≤ contRep hL α x} := rfl

/-- The generalized weighted total variation functional `V_α : H → [0, ∞]` (`\eqref{V}`). -/
def vAlpha {L : ℝ} (hL : 0 < L) (α : VSpace L) (θ : HSpace L) : EReal :=
  sSup {r : EReal | ∃ φ ∈ admissibleTestSet hL α,
    r = ((∫ x in Ioo (-L) L, θ x * TauCeti.W1p.gradient φ x : ℝ) : EReal)}

/-- Definitional unfolding of `vAlpha`. -/
theorem vAlpha_def {L : ℝ} (hL : 0 < L) (α : VSpace L) (θ : HSpace L) :
    vAlpha hL α θ = sSup {r : EReal | ∃ φ ∈ admissibleTestSet hL α,
      r = ((∫ x in Ioo (-L) L, θ x * TauCeti.W1p.gradient φ x : ℝ) : EReal)} := rfl

/-- The weighted quadratic Dirichlet energy `W_β : H → [0, ∞]` (`\eqref{W}`). -/
def wBeta {L : ℝ} (β : VSpace L) (θ : HSpace L) : EReal :=
  by
    classical
    exact if h : ∃ u : VSpace L, TauCeti.W1p.value u = θ then
      (((1 / 2 : ℝ) * ∫ x in Ioo (-L) L,
        TauCeti.W1p.value β x * (TauCeti.W1p.gradient h.choose x) ^ 2 : ℝ) : EReal)
    else ⊤

/-- Definitional unfolding of `wBeta`. -/
theorem wBeta_def {L : ℝ} (β : VSpace L) (θ : HSpace L) :
    wBeta β θ = by
      classical
      exact if h : ∃ u : VSpace L, TauCeti.W1p.value u = θ then
        (((1 / 2 : ℝ) * ∫ x in Ioo (-L) L,
          TauCeti.W1p.value β x * (TauCeti.W1p.gradient h.choose x) ^ 2 : ℝ) : EReal)
      else ⊤ := rfl

/-- The regularized total variation functional `Φ_{α,β}(θ) = V_α(θ) + W_β(θ)` (`\eqref{Phi}`). -/
def phiAlphaBeta {L : ℝ} (hL : 0 < L) (α β : VSpace L) (θ : HSpace L) : EReal :=
  vAlpha hL α θ + wBeta β θ

/-- Definitional unfolding of `phiAlphaBeta`. -/
theorem phiAlphaBeta_def {L : ℝ} (hL : 0 < L) (α β : VSpace L) (θ : HSpace L) :
    phiAlphaBeta hL α β θ = vAlpha hL α θ + wBeta β θ := rfl

/-- The `ε`-regularized functional `Φ_{α,β}^ε : H → [0, ∞]` (`\eqref{phi.e}`). -/
def phiEps {L : ℝ} (α β : VSpace L) (ε : ℝ) (θ : HSpace L) : EReal :=
  by
    classical
    exact if h : ∃ u : VSpace L, TauCeti.W1p.value u = θ then
      (((∫ x in Ioo (-L) L,
          TauCeti.W1p.value α x * fEps ε (TauCeti.W1p.gradient h.choose x)) +
        (1 / 2 : ℝ) * ∫ x in Ioo (-L) L,
          TauCeti.W1p.value β x * (TauCeti.W1p.gradient h.choose x) ^ 2 : ℝ) : EReal)
    else ⊤

/-- Definitional unfolding of `phiEps`. -/
theorem phiEps_def {L : ℝ} (α β : VSpace L) (ε : ℝ) (θ : HSpace L) :
    phiEps α β ε θ = by
      classical
      exact if h : ∃ u : VSpace L, TauCeti.W1p.value u = θ then
        (((∫ x in Ioo (-L) L,
            TauCeti.W1p.value α x * fEps ε (TauCeti.W1p.gradient h.choose x)) +
          (1 / 2 : ℝ) * ∫ x in Ioo (-L) L,
            TauCeti.W1p.value β x * (TauCeti.W1p.gradient h.choose x) ^ 2 : ℝ) : EReal)
      else ⊤ := rfl

/-- The single-valued approximating elliptic operator `𝒜^ε : D(𝒜^ε) ⊂ H → H` for `ε > 0`
(`Remark \ref{lem.op.ap}`), represented by its graph relation `[θ, θ*] ∈ graph(𝒜^ε)`. -/
def opAEpsGraph {L : ℝ} (α β : VSpace L) (ε : ℝ) (θ θStar : HSpace L) : Prop :=
  ∃ (u : VSpace L) (flux : VSpace L),
    TauCeti.W1p.value u = θ ∧
    flux ∈ V0Space L ∧
    (∀ᵐ x ∂volume.restrict (Ioo (-L) L),
      TauCeti.W1p.value flux x =
        TauCeti.W1p.value α x * fEpsDeriv ε (TauCeti.W1p.gradient u x) +
        TauCeti.W1p.value β x * TauCeti.W1p.gradient u x) ∧
    (∀ᵐ x ∂volume.restrict (Ioo (-L) L),
      θStar x = -TauCeti.W1p.gradient flux x)

/-- Definitional unfolding of `opAEpsGraph`. -/
theorem opAEpsGraph_def {L : ℝ} (α β : VSpace L) (ε : ℝ) (θ θStar : HSpace L) :
    opAEpsGraph α β ε θ θStar ↔
      ∃ (u : VSpace L) (flux : VSpace L),
        TauCeti.W1p.value u = θ ∧
        flux ∈ V0Space L ∧
        (∀ᵐ x ∂volume.restrict (Ioo (-L) L),
          TauCeti.W1p.value flux x =
            TauCeti.W1p.value α x * fEpsDeriv ε (TauCeti.W1p.gradient u x) +
            TauCeti.W1p.value β x * TauCeti.W1p.gradient u x) ∧
        (∀ᵐ x ∂volume.restrict (Ioo (-L) L),
          θStar x = -TauCeti.W1p.gradient flux x) := Iff.rfl

/-- The set-valued limiting operator `𝒜^0 : D(𝒜^0) ⊂ H → 2^H` (`\eqref{A.0}`--`\eqref{A.0f}`). -/
def opA0 {L : ℝ} (α β : VSpace L) (θ : HSpace L) : Set (HSpace L) :=
  {θStar : HSpace L |
    ∃ (u : VSpace L) (varpi : ℝ → ℝ) (flux : VSpace L),
      TauCeti.W1p.value u = θ ∧
      AEStronglyMeasurable varpi (volume.restrict (Ioo (-L) L)) ∧
      (∀ᵐ x ∂volume.restrict (Ioo (-L) L), varpi x ∈ sgnSet (TauCeti.W1p.gradient u x)) ∧
      flux ∈ V0Space L ∧
      (∀ᵐ x ∂volume.restrict (Ioo (-L) L),
        TauCeti.W1p.value flux x =
          TauCeti.W1p.value α x * varpi x +
          TauCeti.W1p.value β x * TauCeti.W1p.gradient u x) ∧
      (∀ᵐ x ∂volume.restrict (Ioo (-L) L),
        θStar x = -TauCeti.W1p.gradient flux x)}

/-- Definitional unfolding of `opA0`. -/
theorem opA0_def {L : ℝ} (α β : VSpace L) (θ : HSpace L) :
    opA0 α β θ =
      {θStar : HSpace L |
        ∃ (u : VSpace L) (varpi : ℝ → ℝ) (flux : VSpace L),
          TauCeti.W1p.value u = θ ∧
          AEStronglyMeasurable varpi (volume.restrict (Ioo (-L) L)) ∧
          (∀ᵐ x ∂volume.restrict (Ioo (-L) L), varpi x ∈ sgnSet (TauCeti.W1p.gradient u x)) ∧
          flux ∈ V0Space L ∧
          (∀ᵐ x ∂volume.restrict (Ioo (-L) L),
            TauCeti.W1p.value flux x =
              TauCeti.W1p.value α x * varpi x +
              TauCeti.W1p.value β x * TauCeti.W1p.gradient u x) ∧
          (∀ᵐ x ∂volume.restrict (Ioo (-L) L),
            θStar x = -TauCeti.W1p.gradient flux x)} := rfl

/-- The monotone set-valued graph `ρ_{(a,b)}(r) = a Sgn(r) + b r` (`\eqref{claim5-01}`). -/
def rhoMap (a b r : ℝ) : Set ℝ :=
  {y : ℝ | ∃ s ∈ sgnSet r, y = a * s + b * r}

/-- Definitional unfolding of `rhoMap`. -/
theorem rhoMap_def (a b r : ℝ) :
    rhoMap a b r = {y : ℝ | ∃ s ∈ sgnSet r, y = a * s + b * r} := rfl

/-- The single-valued Lipschitz inverse `ρ_{(a,b)}^*(r) = ([r - a]⁺ - [r + a]⁻) / b`, where
`[r + a]⁻ = max (-(r + a)) 0` (`\eqref{claim5-02}`). -/
def rhoInv (a b r : ℝ) : ℝ :=
  (max (r - a) 0 - max (-(r + a)) 0) / b

/-- Definitional unfolding of `rhoInv`. -/
theorem rhoInv_def (a b r : ℝ) :
    rhoInv a b r = (max (r - a) 0 - max (-(r + a)) 0) / b := rfl

/-- Exact inverse identity: if `0 ≤ a`, `0 < b`, and `y ∈ ρ_{(a,b)}(r)`, then
`ρ_{(a,b)}^*(y) = r`. -/
theorem rhoInv_eq_of_mem_rhoMap {a b r y : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hy : y ∈ rhoMap a b r) :
    rhoInv a b y = r := by
  obtain ⟨s, hs, rfl⟩ := hy
  rw [rhoInv_def]
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · rw [sgnSet_of_neg hr_neg, mem_singleton_iff] at hs
    subst hs
    have h1 : a * -1 + b * r - a ≤ 0 := by nlinarith
    have h2 : 0 ≤ -(a * -1 + b * r + a) := by nlinarith
    rw [max_eq_right h1, max_eq_left h2]
    field_simp [hb.ne']
    ring
  · rw [sgnSet_zero, mem_Icc] at hs
    have h1 : a * s + b * 0 - a ≤ 0 := by nlinarith [hs.2]
    have h2 : -(a * s + b * 0 + a) ≤ 0 := by nlinarith [hs.1]
    rw [max_eq_right h1, max_eq_right h2]
    simp
  · rw [sgnSet_of_pos hr_pos, mem_singleton_iff] at hs
    subst hs
    have h1 : 0 ≤ a * 1 + b * r - a := by nlinarith
    have h2 : -(a * 1 + b * r + a) ≤ 0 := by nlinarith
    rw [max_eq_left h1, max_eq_right h2]
    field_simp [hb.ne']
    ring

/-- Forward membership `y ∈ ρ_{(a,b)}(ρ_{(a,b)}^*(y))` for `0 ≤ a` and `0 < b`. -/
theorem mem_rhoMap_rhoInv {a b y : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    y ∈ rhoMap a b (rhoInv a b y) := by
  rw [rhoMap_def, rhoInv_def, mem_ofPred_eq]
  by_cases hgt : a < y
  · have h1 : 0 < y - a := sub_pos.2 hgt
    have h2 : -(y + a) ≤ 0 := by linarith
    rw [max_eq_left h1.le, max_eq_right h2, sub_zero]
    have hr : 0 < (y - a) / b := div_pos h1 hb
    refine ⟨1, by rw [sgnSet_of_pos hr]; exact mem_singleton 1, ?_⟩
    field_simp [hb.ne']
    ring
  · push Not at hgt
    by_cases hlt : y < -a
    · have h1 : y - a ≤ 0 := by linarith
      have h2 : 0 < -(y + a) := by linarith
      rw [max_eq_right h1, max_eq_left h2.le, zero_sub]
      have hr : -(-(y + a)) / b < 0 := div_neg_of_neg_of_pos (by linarith) hb
      refine ⟨-1, by rw [sgnSet_of_neg hr]; exact mem_singleton (-1), ?_⟩
      field_simp [hb.ne']
      ring
    · push Not at hlt
      have h1 : y - a ≤ 0 := sub_nonpos.2 hgt
      have h2 : -(y + a) ≤ 0 := by linarith
      rw [max_eq_right h1, max_eq_right h2, sub_self, zero_div]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hy0 : y = 0 := by linarith
        subst hy0
        exact ⟨0, by simp, by ring⟩
      · refine ⟨y / a, ?_, ?_⟩
        · rw [sgnSet_zero, mem_Icc, le_div_iff₀ ha_pos, div_le_iff₀ ha_pos]
          constructor <;> linarith
        · field_simp [ha_pos.ne']
          ring

end FunctionalsAndOperators

/-! ### Joint Intended-Domain Non-Vacuity Check -/

section NonVacuity

private lemma memLp_two_of_bdd_Ioo_one {F : Type*} [NormedAddCommGroup F] {f : ℝ → F}
    (hf : Continuous f) (C : ℝ) (hC : ∀ x ∈ Ioo (-1 : ℝ) 1, ‖f x‖ ≤ C) :
    MemLp f 2 (volume.restrict (Ioo (-1 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (-1 : ℝ) 1)) := ⟨by simp⟩
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hC x hx

/-- Intended-domain witness: on `Ω = (-1, 1)`, the nonconstant smooth functions
`α(x) = 1 + x²` and `β(x) = 2 + x` belong to `H¹(-1, 1)` and satisfy `CoeffHypothesis`. -/
theorem exists_nontrivial_coeffHypothesis :
    ∃ (α β : VSpace 1),
      CoeffHypothesis zero_lt_one α β ∧
      (∀ x : Icc (-1 : ℝ) 1, contRep zero_lt_one α x = 1 + (x : ℝ) ^ 2) ∧
      (∀ x : Icc (-1 : ℝ) 1, contRep zero_lt_one β x = 2 + (x : ℝ)) := by
  have hα_0 : MemLp (fun x : ℝ ↦ 1 + x ^ 2) 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    memLp_two_of_bdd_Ioo_one (continuous_const.add (continuous_id.pow 2)) 2 fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by nlinarith [sq_nonneg x])]
      nlinarith [hx.1, hx.2]
  have hα_1 : MemLp (fun x : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ (2 * x))
      2 (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    have heq : (fun x : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ (2 * x)) =
        fun x : ℝ ↦ (2 * x) • ContinuousLinearMap.id ℝ ℝ := by
      ext x; simp [mul_comm]
    rw [heq]
    exact memLp_two_of_bdd_Ioo_one
      ((continuous_const.mul continuous_id).smul continuous_const) 2 fun x hx ↦ by
        rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one,
          abs_mul, Nat.abs_ofNat]
        have hx' := abs_lt.2 hx
        linarith
  have hα_weak : TauCeti.HasWeakFDerivOn volume (omegaInterval 1)
      (fun x : ℝ ↦ 1 + x ^ 2)
      (fun x : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ (2 * x)) := by
    refine TauCeti.hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have hd : TauCeti.HasWeakLineDerivOn volume (omegaInterval 1)
        (fun x : ℝ ↦ 1 + x ^ 2) (fun x : ℝ ↦ 2 * x) 1 :=
      TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
        ((continuous_const.add (continuous_id.pow 2)).continuousOn.locallyIntegrableOn
          measurableSet_Ioo)
        ((continuous_const.mul continuous_id).continuousOn.locallyIntegrableOn
          measurableSet_Ioo) fun x _ ↦ by
          have h := (hasDerivAt_pow 2 x).const_add (1 : ℝ)
          simpa using h.hasFDerivAt.hasLineDerivAt (1 : ℝ)
    have hsmul := hd.smul_direction v
    have heq : (v • fun x : ℝ ↦ 2 * x) =
        fun x : ℝ ↦ (ContinuousLinearMap.toSpanSingleton ℝ (2 * x)) v := by
      ext x; simp [mul_comm]
    rw [heq, smul_eq_mul, mul_one] at hsmul
    exact hsmul
  have hβ_0 : MemLp (fun x : ℝ ↦ 2 + x) 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    memLp_two_of_bdd_Ioo_one (continuous_const.add continuous_id) 3 fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1])]
      linarith [hx.2]
  have hβ_1 : MemLp (fun _ : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ))
      2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    memLp_two_of_bdd_Ioo_one continuous_const 1 fun _ _ ↦ by
      simp [ContinuousLinearMap.norm_toSpanSingleton]
  have hβ_weak : TauCeti.HasWeakFDerivOn volume (omegaInterval 1)
      (fun x : ℝ ↦ 2 + x)
      (fun _ : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) := by
    refine TauCeti.hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have hd : TauCeti.HasWeakLineDerivOn volume (omegaInterval 1)
        (fun x : ℝ ↦ 2 + x) (fun _ : ℝ ↦ (1 : ℝ)) 1 :=
      TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
        ((continuous_const.add continuous_id).continuousOn.locallyIntegrableOn
          measurableSet_Ioo)
        (continuous_const.continuousOn.locallyIntegrableOn measurableSet_Ioo) fun x _ ↦ by
          have h := (hasDerivAt_id x).const_add (2 : ℝ)
          simpa using h.hasFDerivAt.hasLineDerivAt (1 : ℝ)
    have hsmul := hd.smul_direction v
    have heq : (v • fun _ : ℝ ↦ (1 : ℝ)) =
        fun _ : ℝ ↦ (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) v := by
      ext x; simp
    rw [heq, smul_eq_mul, mul_one] at hsmul
    exact hsmul
  obtain ⟨α, hα_val, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (mu := volume) (Omega := omegaInterval 1) (p := 2) hα_0 hα_1 hα_weak
  obtain ⟨β, hβ_val, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (mu := volume) (Omega := omegaInterval 1) (p := 2) hβ_0 hβ_1 hβ_weak
  have hα_rep : contRep zero_lt_one α =
      ⟨fun x : Icc (-1 : ℝ) 1 ↦ 1 + (x : ℝ) ^ 2,
        (continuous_const.add (continuous_id.pow 2)).continuousOn.domRestrict⟩ := by
    rw [contRep_def]
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff _ _ _).2
    filter_upwards [hα_val, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    simp only [projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) (Ioo_subset_Icc_self hmem)]
    exact ht
  have hβ_rep : contRep zero_lt_one β =
      ⟨fun x : Icc (-1 : ℝ) 1 ↦ 2 + (x : ℝ),
        (continuous_const.add continuous_id).continuousOn.domRestrict⟩ := by
    rw [contRep_def]
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff _ _ _).2
    filter_upwards [hβ_val, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    simp only [projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) (Ioo_subset_Icc_self hmem)]
    exact ht
  have hα_eval : ∀ x : Icc (-1 : ℝ) 1, contRep zero_lt_one α x = 1 + (x : ℝ) ^ 2 := fun x ↦ by
    rw [hα_rep]; rfl
  have hβ_eval : ∀ x : Icc (-1 : ℝ) 1, contRep zero_lt_one β x = 2 + (x : ℝ) := fun x ↦ by
    rw [hβ_rep]; rfl
  refine ⟨α, β, ⟨fun x ↦ ?_, fun x ↦ ?_⟩, hα_eval, hβ_eval⟩
  · rw [hα_eval]
    nlinarith [sq_nonneg (x : ℝ)]
  · rw [hβ_eval]
    have hx := x.2.1
    linarith

end NonVacuity

end Papers.arxiv_2104_10417

end

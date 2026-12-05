module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Choon-Lin Ho, "Time-dependent Darboux
   transformation and supersymmetric hierarchy of Fokker-Planck equations", arXiv:2109.03854,
   https://arxiv.org/abs/2109.03854, DOI: https://doi.org/10.1016/j.cjph.2021.12.028. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03854.Correspondence

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Shape Invariance and Supersymmetric Hierarchy of Fokker–Planck Equations

Formalization of stationary and time-dependent shape invariance, the backward and forward
supersymmetric (SUSY) hierarchies of Fokker–Planck equations, and parameter-shifting shape-invariant
models from Sections IV.A, IV.B, V.A, and V.B of Choon-Lin Ho, *Time-dependent Darboux
transformation and supersymmetric hierarchy of Fokker-Planck equations* (`arXiv:2109.03854v2`,
`main.tex`).

## Main declarations

* `Papers.arxiv_2109_03854.IsShapeInvariant`,
  `Papers.arxiv_2109_03854.isShapeInvariant_iff_potential`,
  `Papers.arxiv_2109_03854.IsShapeInvariantChain`,
  `Papers.arxiv_2109_03854.IsShapeInvariant.toChain`:
  stationary shape invariance (`\label{SI}`) and `ℤ`-indexed parameter chains.
* `Papers.arxiv_2109_03854.IsShapeInvariantTD`,
  `Papers.arxiv_2109_03854.IsPrepotentialTimeDerivInvOn`,
  `Papers.arxiv_2109_03854.isPrepotentialTimeDerivInvOn_of_diff_const`,
  `Papers.arxiv_2109_03854.hierarchyShiftInt`,
  `Papers.arxiv_2109_03854.hasDerivAt_hierarchyShiftInt`,
  `Papers.arxiv_2109_03854.contDiffOn_hierarchyShiftInt`: time-dependent shape invariance
  (`\label{SI-t}`), time-derivative invariance (`\label{W0}`), and the explicit
  `intervalIntegral` shift antiderivative.
* `Papers.arxiv_2109_03854.backwardPrepotentialTD`,
  `Papers.arxiv_2109_03854.isGenRiccatiOneOn_backwardPrepotentialTD`,
  `Papers.arxiv_2109_03854.prepotentialDrift_backwardPrepotentialTD`,
  `Papers.arxiv_2109_03854.backwardHierarchySol`,
  `Papers.arxiv_2109_03854.backwardHierarchySol_succ_eq`,
  `Papers.arxiv_2109_03854.contDiffOn_backwardHierarchySol`,
  `Papers.arxiv_2109_03854.isFokkerPlanckSolOn_backwardHierarchySol`,
  `Papers.arxiv_2109_03854.isFokkerPlanckSolOn_backwardHierarchySol_top`: time-dependent backward
  SUSY hierarchy (`\label{P1-2}`), solving `\label{tFPE}` with drift `-2 ∂_x W(x; a_{n-k}(t))`.
* `Papers.arxiv_2109_03854.stationaryBackwardStep`,
  `Papers.arxiv_2109_03854.stationaryBackwardHierarchySol`,
  `Papers.arxiv_2109_03854.backwardHierarchySol_stationary_eq`,
  `Papers.arxiv_2109_03854.isFokkerPlanckSolOn_stationaryBackwardHierarchySol`: stationary backward
  hierarchy (`\label{B}`) and its exact equivalence with the time-dependent backward hierarchy.
* `Papers.arxiv_2109_03854.isGenRiccatiOneOn_separable`,
  `Papers.arxiv_2109_03854.IsSepGenRiccatiTwoOn`,
  `Papers.arxiv_2109_03854.isGenRiccatiTwoOn_separable_iff`,
  `Papers.arxiv_2109_03854.isGenRiccatiTwoOn_separable_shapeInvariant`,
  `Papers.arxiv_2109_03854.stationaryForwardStep`,
  `Papers.arxiv_2109_03854.stationaryForwardStep_eq_darbouxPartnerFPE`,
  `Papers.arxiv_2109_03854.stationaryForwardHierarchySol`,
  `Papers.arxiv_2109_03854.contDiffOn_stationaryForwardHierarchySol`,
  `Papers.arxiv_2109_03854.isFokkerPlanckSolOn_stationaryForwardHierarchySol`: separable generalized
  Riccati equations (`\label{R3}`, `\label{R3-1}`) and stationary forward SUSY hierarchy
  (`\label{F}`).
* `Papers.arxiv_2109_03854.morsePrepotential`, `Papers.arxiv_2109_03854.isShapeInvariant_morse`,
  `Papers.arxiv_2109_03854.isPrepotentialTimeDerivInvOn_morseTD`,
  `Papers.arxiv_2109_03854.morse_forward_nonvacuity_witness`,
  `Papers.arxiv_2109_03854.radialOscPrepotential`,
  `Papers.arxiv_2109_03854.isShapeInvariant_radialOsc`,
  `Papers.arxiv_2109_03854.isPrepotentialTimeDerivInvOn_radialOscTD`: non-degenerate
  parameter-shifting shape-invariant models (Morse potential and 3D radial oscillator) and an
  explicit first-excited forward-hierarchy witness.

## Source correspondence

* `main.tex` (Sections IV.A, IV.B, V.A, V.B, lines 242–310 and
  328–384):
  `\label{SI}` (`IsShapeInvariant`, `isShapeInvariant_iff_potential`, `IsShapeInvariantChain`,
  `IsShapeInvariant.toChain`, `isShapeInvariant_morse`, `isShapeInvariant_radialOsc`),
  `\label{SI-t}` (`IsShapeInvariantTD`, `IsShapeInvariant.toTD`, `IsShapeInvariantChain.toTD`),
  `\label{W0}` (`IsPrepotentialTimeDerivInvOn`, `isPrepotentialTimeDerivInvOn_of_diff_const`,
  `isPrepotentialTimeDerivInvOn_morseTD`, `isPrepotentialTimeDerivInvOn_radialOscTD`),
  `\label{P1-2}` (`hierarchyShiftInt`, `backwardPrepotentialTD`,
  `isGenRiccatiOneOn_backwardPrepotentialTD`, `prepotentialDrift_backwardPrepotentialTD`,
  `backwardHierarchySol`, `backwardHierarchySol_succ_eq`, `contDiffOn_backwardHierarchySol`,
  `isFokkerPlanckSolOn_backwardHierarchySol`),
  `\label{B}` (`stationaryBackwardStep`, `stationaryBackwardHierarchySol`,
  `backwardHierarchySol_stationary_eq`, `isFokkerPlanckSolOn_stationaryBackwardHierarchySol`),
  `\label{R3}`, `\label{R3-1}`, `\label{F}` (`isGenRiccatiOneOn_separable`,
  `IsSepGenRiccatiTwoOn`, `isGenRiccatiTwoOn_separable_iff`,
  `isGenRiccatiTwoOn_separable_shapeInvariant`, `stationaryForwardStep`,
  `stationaryForwardStep_eq_darbouxPartnerFPE`, `stationaryForwardHierarchySol`,
  `contDiffOn_stationaryForwardHierarchySol`,
  `isFokkerPlanckSolOn_stationaryForwardHierarchySol`).
-/

@[expose] public section

open Filter Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2109_03854

/-! ### 1. Private Helpers -/

section PrivateHelpers

private lemma partialFst_comp_fst_add_snd (f g : ℝ → ℝ) (p : ℝ × ℝ) :
    partialFst (fun q ↦ f q.1 + g q.2) p = deriv f p.1 := by
  rw [partialFst_def]; exact deriv_add_const (g p.2)

private lemma partialFst_comp_fst_sub_snd (f g : ℝ → ℝ) (p : ℝ × ℝ) :
    partialFst (fun q ↦ f q.1 - g q.2) p = deriv f p.1 := by
  rw [partialFst_def]; exact deriv_sub_const (g p.2)

private lemma partialFst_partialFst_comp_fst_add_const (f : ℝ → ℝ) (g : ℝ → ℝ) (p : ℝ × ℝ) :
    partialFst (partialFst (fun q ↦ f q.1 + g q.2)) p = deriv (deriv f) p.1 := by
  rw [show partialFst (fun q ↦ f q.1 + g q.2) = fun q ↦ deriv f q.1 from funext fun q ↦
    partialFst_comp_fst_add_snd f g q, partialFst_comp_fst]

private lemma partialFst_partialFst_comp_fst_sub_const (f : ℝ → ℝ) (g : ℝ → ℝ) (p : ℝ × ℝ) :
    partialFst (partialFst (fun q ↦ f q.1 - g q.2)) p = deriv (deriv f) p.1 := by
  rw [show partialFst (fun q ↦ f q.1 - g q.2) = fun q ↦ deriv f q.1 from funext fun q ↦
    partialFst_comp_fst_sub_snd f g q, partialFst_comp_fst]

private lemma partialSnd_comp_fst_add_snd (f g : ℝ → ℝ) (p : ℝ × ℝ) :
    partialSnd (fun q ↦ f q.1 + g q.2) p = deriv g p.2 := by
  rw [partialSnd_def]; exact deriv_const_add (f p.1)

private lemma partialSnd_comp_fst_sub_snd (f g : ℝ → ℝ) (p : ℝ × ℝ) :
    partialSnd (fun q ↦ f q.1 - g q.2) p = -deriv g p.2 := by
  rw [partialSnd_def]; exact deriv_const_sub (f p.1)

private lemma prepotentialPotential_comp_fst (f : ℝ → ℝ) (p : ℝ × ℝ) :
    prepotentialPotential (fun q ↦ f q.1) p = deriv f p.1 ^ 2 - deriv (deriv f) p.1 := by
  rw [prepotentialPotential_def, partialFst_comp_fst,
    show partialFst (fun q ↦ f q.1) = fun q ↦ deriv f q.1 from funext fun q ↦
      partialFst_comp_fst f q,
    partialFst_comp_fst, partialSnd_comp_fst, sub_zero]

private lemma prepotentialPotential_neg_comp_fst (f : ℝ → ℝ) (p : ℝ × ℝ) :
    prepotentialPotential (fun q ↦ -f q.1) p = deriv f p.1 ^ 2 + deriv (deriv f) p.1 := by
  rw [prepotentialPotential_def, show (fun q : ℝ × ℝ ↦ -f q.1) = fun q ↦ -(fun r : ℝ × ℝ ↦ f r.1) q
      from rfl,
    partialFst_neg,
    show partialFst (fun q : ℝ × ℝ ↦ -f q.1) = fun q ↦ -partialFst (fun r ↦ f r.1) q from
      funext fun q ↦ partialFst_neg (fun r ↦ f r.1) q,
    partialFst_neg, partialSnd_neg, partialSnd_comp_fst, partialFst_comp_fst,
    show partialFst (fun q : ℝ × ℝ ↦ f q.1) = fun q ↦ deriv f q.1 from funext fun q ↦
      partialFst_comp_fst f q,
    partialFst_comp_fst]
  ring

private lemma contDiffOn_intervalIntegral_univ {n : ℕ∞} {J : Set ℝ} (hJ : IsOpen J)
    (hJc : Convex ℝ J) {t₀ : ℝ} (ht₀ : t₀ ∈ J) {f : ℝ → ℝ} (hf : ContDiffOn ℝ n f J) :
    ContDiffOn ℝ (n + 1 : ℕ∞) (fun t ↦ ∫ τ in t₀..t, f τ) J := by
  have hderiv : ∀ t ∈ J, HasDerivAt (fun s ↦ ∫ τ in t₀..s, f τ) (f t) t := fun t ht ↦
    intervalIntegral.integral_hasDerivAt_right
      ((hf.continuousOn.mono (hJc.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable)
      (hf.continuousOn.stronglyMeasurableAtFilter hJ t ht)
      (hf.continuousOn.continuousAt (hJ.mem_nhds ht))
  have hfderiv : ∀ t ∈ J, HasFDerivAt (fun s ↦ ∫ τ in t₀..s, f τ)
      (f t • ContinuousLinearMap.id ℝ ℝ) t := fun t ht ↦ by
    convert (hderiv t ht).hasFDerivAt using 1
    ext; simp
  rw [WithTop.coe_add, WithTop.coe_one, contDiffOn_succ_iff_fderiv_of_isOpen hJ]
  refine ⟨fun t ht ↦ (hfderiv t ht).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
  exact (hf.smul contDiffOn_const).congr fun t ht ↦ (hfderiv t ht).fderiv

end PrivateHelpers

/-! ### 2. Stationary Shape Invariance (`\label{SI}`) -/

section StationaryShapeInvariance

/-- Stationary shape invariance condition (`\label{SI}`, line 254):
`W'(x; a)^2 + W''(x; a) = W'(x; next a)^2 - W''(x; next a) + R a` on `U ⊆ ℝ`. -/
def IsShapeInvariant {α : Type*} (U : Set ℝ) (W : α → ℝ → ℝ) (next : α → α)
    (R : α → ℝ) : Prop :=
  ∀ a, ∀ x ∈ U,
    deriv (W a) x ^ 2 + deriv (deriv (W a)) x =
      deriv (W (next a)) x ^ 2 - deriv (deriv (W (next a))) x + R a

/-- Definitional unfolding of `IsShapeInvariant`. -/
theorem isShapeInvariant_def {α : Type*} (U : Set ℝ) (W : α → ℝ → ℝ) (next : α → α)
    (R : α → ℝ) :
    IsShapeInvariant U W next R =
      ∀ a, ∀ x ∈ U,
        deriv (W a) x ^ 2 + deriv (deriv (W a)) x =
          deriv (W (next a)) x ^ 2 - deriv (deriv (W (next a))) x + R a := by rfl

/-- Characterization of `IsShapeInvariant`. -/
@[simp, grind =]
theorem isShapeInvariant_iff {α : Type*} (U : Set ℝ) (W : α → ℝ → ℝ) (next : α → α)
    (R : α → ℝ) :
    IsShapeInvariant U W next R ↔
      ∀ a, ∀ x ∈ U,
        deriv (W a) x ^ 2 + deriv (deriv (W a)) x =
          deriv (W (next a)) x ^ 2 - deriv (deriv (W (next a))) x + R a := by exact Iff.rfl

/-- Domain monotonicity of `IsShapeInvariant`. -/
theorem IsShapeInvariant.mono {α : Type*} {U U' : Set ℝ} {W : α → ℝ → ℝ} {next : α → α}
    {R : α → ℝ} (h : IsShapeInvariant U W next R) (hsub : U' ⊆ U) :
    IsShapeInvariant U' W next R :=
  fun a x hx ↦ h a x (hsub hx)

/-- Potential-level characterization of stationary shape invariance (`\label{SI}`, line 250):
`Ṽ(x; a) = V(x; next a) + R(a)` expressed via `prepotentialPotential`. -/
theorem isShapeInvariant_iff_potential {α : Type*} (U : Set ℝ) (W : α → ℝ → ℝ)
    (next : α → α) (R : α → ℝ) :
    IsShapeInvariant U W next R ↔
      ∀ a, ∀ x ∈ U,
        prepotentialPotential (fun q ↦ -W a q.1) (x, 0) =
          prepotentialPotential (fun q ↦ W (next a) q.1) (x, 0) + R a := by
  simp only [isShapeInvariant_iff, prepotentialPotential_neg_comp_fst,
    prepotentialPotential_comp_fst]

/-- `ℤ`-indexed shape-invariant parameter chain (`\label{SI}` along `m ↦ m + 1`),
supporting both backward (`n - k`) and forward (`n + k`) shifts without `ℕ`-subtraction. -/
def IsShapeInvariantChain {α : Type*} (U : Set ℝ) (W : α → ℝ → ℝ) (a : ℤ → α)
    (R : α → ℝ) : Prop :=
  ∀ (m : ℤ), ∀ x ∈ U,
    deriv (W (a m)) x ^ 2 + deriv (deriv (W (a m))) x =
      deriv (W (a (m + 1))) x ^ 2 - deriv (deriv (W (a (m + 1)))) x + R (a m)

/-- Definitional unfolding of `IsShapeInvariantChain`. -/
theorem isShapeInvariantChain_def {α : Type*} (U : Set ℝ) (W : α → ℝ → ℝ) (a : ℤ → α)
    (R : α → ℝ) :
    IsShapeInvariantChain U W a R =
      ∀ (m : ℤ), ∀ x ∈ U,
        deriv (W (a m)) x ^ 2 + deriv (deriv (W (a m))) x =
          deriv (W (a (m + 1))) x ^ 2 - deriv (deriv (W (a (m + 1)))) x + R (a m) := by rfl

/-- Characterization of `IsShapeInvariantChain`. -/
@[simp, grind =]
theorem isShapeInvariantChain_iff {α : Type*} (U : Set ℝ) (W : α → ℝ → ℝ) (a : ℤ → α)
    (R : α → ℝ) :
    IsShapeInvariantChain U W a R ↔
      ∀ (m : ℤ), ∀ x ∈ U,
        deriv (W (a m)) x ^ 2 + deriv (deriv (W (a m))) x =
          deriv (W (a (m + 1))) x ^ 2 - deriv (deriv (W (a (m + 1)))) x + R (a m) := by
  exact Iff.rfl

/-- Domain monotonicity of `IsShapeInvariantChain`. -/
theorem IsShapeInvariantChain.mono {α : Type*} {U U' : Set ℝ} {W : α → ℝ → ℝ} {a : ℤ → α}
    {R : α → ℝ} (h : IsShapeInvariantChain U W a R) (hsub : U' ⊆ U) :
    IsShapeInvariantChain U' W a R :=
  fun m x hx ↦ h m x (hsub hx)

/-- Every parameter map `next` satisfying `IsShapeInvariant` induces an `IsShapeInvariantChain`
along any sequence `a : ℤ → α` with `next (a m) = a (m + 1)`. -/
theorem IsShapeInvariant.toChain {α : Type*} {U : Set ℝ} {W : α → ℝ → ℝ} {next : α → α}
    {R : α → ℝ} (h : IsShapeInvariant U W next R) {a : ℤ → α}
    (ha : ∀ m : ℤ, next (a m) = a (m + 1)) :
    IsShapeInvariantChain U W a R := fun m x hx ↦ by
  simpa only [ha m] using h (a m) x hx

end StationaryShapeInvariance

/-! ### 3. Time-Dependent Shape Invariance and Backward SUSY Hierarchy (`\label{SI-t}`,
`\label{W0}`, `\label{P1-2}`) -/

section TimeDepBackwardHierarchy

/-- Time-dependent shape invariance condition (`\label{SI-t}`, lines 269–271) on `Ω ⊆ ℝ × ℝ`. -/
def IsShapeInvariantTD {α : Type*} (Ω : Set (ℝ × ℝ)) (W : α → ℝ → ℝ) (a : ℤ → ℝ → α)
    (R : α → ℝ) : Prop :=
  ∀ (m : ℤ), ∀ p ∈ Ω,
    deriv (W (a m p.2)) p.1 ^ 2 + deriv (deriv (W (a m p.2))) p.1 =
      deriv (W (a (m + 1) p.2)) p.1 ^ 2 - deriv (deriv (W (a (m + 1) p.2))) p.1 + R (a m p.2)

/-- Definitional unfolding of `IsShapeInvariantTD`. -/
theorem isShapeInvariantTD_def {α : Type*} (Ω : Set (ℝ × ℝ)) (W : α → ℝ → ℝ) (a : ℤ → ℝ → α)
    (R : α → ℝ) :
    IsShapeInvariantTD Ω W a R =
      ∀ (m : ℤ), ∀ p ∈ Ω,
        deriv (W (a m p.2)) p.1 ^ 2 + deriv (deriv (W (a m p.2))) p.1 =
          deriv (W (a (m + 1) p.2)) p.1 ^ 2 - deriv (deriv (W (a (m + 1) p.2))) p.1 +
            R (a m p.2) := by rfl

/-- Characterization of `IsShapeInvariantTD`. -/
@[simp, grind =]
theorem isShapeInvariantTD_iff {α : Type*} (Ω : Set (ℝ × ℝ)) (W : α → ℝ → ℝ) (a : ℤ → ℝ → α)
    (R : α → ℝ) :
    IsShapeInvariantTD Ω W a R ↔
      ∀ (m : ℤ), ∀ p ∈ Ω,
        deriv (W (a m p.2)) p.1 ^ 2 + deriv (deriv (W (a m p.2))) p.1 =
          deriv (W (a (m + 1) p.2)) p.1 ^ 2 - deriv (deriv (W (a (m + 1) p.2))) p.1 +
            R (a m p.2) := by exact Iff.rfl

/-- Domain monotonicity of `IsShapeInvariantTD`. -/
theorem IsShapeInvariantTD.mono {α : Type*} {Ω Ω' : Set (ℝ × ℝ)} {W : α → ℝ → ℝ}
    {a : ℤ → ℝ → α} {R : α → ℝ} (h : IsShapeInvariantTD Ω W a R) (hsub : Ω' ⊆ Ω) :
    IsShapeInvariantTD Ω' W a R :=
  fun m p hp ↦ h m p (hsub hp)

/-- Stationary shape invariance lifts to time-dependent shape invariance whenever `p.1 ∈ U` and
`a (m + 1) p.2 = next (a m p.2)` on `Ω`. -/
theorem IsShapeInvariant.toTD {α : Type*} {U : Set ℝ} {Ω : Set (ℝ × ℝ)} {W : α → ℝ → ℝ}
    {next : α → α} {R : α → ℝ} (h : IsShapeInvariant U W next R)
    (hΩ : Ω ⊆ {p : ℝ × ℝ | p.1 ∈ U}) {a : ℤ → ℝ → α}
    (ha : ∀ (m : ℤ), ∀ p ∈ Ω, a (m + 1) p.2 = next (a m p.2)) :
    IsShapeInvariantTD Ω W a R := fun m p hp ↦ by
  simpa only [ha m p hp] using h (a m p.2) p.1 (hΩ hp)

/-- A time-independent `IsShapeInvariantChain` lifts to `IsShapeInvariantTD` on any `Ω` whose
first projection lies in `U`. -/
theorem IsShapeInvariantChain.toTD {α : Type*} {U : Set ℝ} {Ω : Set (ℝ × ℝ)} {W : α → ℝ → ℝ}
    {a : ℤ → α} {R : α → ℝ} (h : IsShapeInvariantChain U W a R)
    (hΩ : Ω ⊆ {p : ℝ × ℝ | p.1 ∈ U}) :
    IsShapeInvariantTD Ω W (fun m _ ↦ a m) R :=
  fun m p hp ↦ h m p.1 (hΩ hp)

/-- Prepotential time-derivative invariance along the parameter chain (`\label{W0}`, line 291):
`∂_t W(x; a_{m-1}(t)) = ∂_t W(x; a_m(t))` on `Ω`. -/
def IsPrepotentialTimeDerivInvOn {α : Type*} (Ω : Set (ℝ × ℝ)) (W : α → ℝ → ℝ)
    (a : ℤ → ℝ → α) : Prop :=
  ∀ (m : ℤ), ∀ p ∈ Ω,
    partialSnd (fun q ↦ W (a (m - 1) q.2) q.1) p =
      partialSnd (fun q ↦ W (a m q.2) q.1) p

/-- Definitional unfolding of `IsPrepotentialTimeDerivInvOn`. -/
theorem isPrepotentialTimeDerivInvOn_def {α : Type*} (Ω : Set (ℝ × ℝ)) (W : α → ℝ → ℝ)
    (a : ℤ → ℝ → α) :
    IsPrepotentialTimeDerivInvOn Ω W a =
      ∀ (m : ℤ), ∀ p ∈ Ω,
        partialSnd (fun q ↦ W (a (m - 1) q.2) q.1) p =
          partialSnd (fun q ↦ W (a m q.2) q.1) p := by rfl

/-- Characterization of `IsPrepotentialTimeDerivInvOn`. -/
@[simp, grind =]
theorem isPrepotentialTimeDerivInvOn_iff {α : Type*} (Ω : Set (ℝ × ℝ)) (W : α → ℝ → ℝ)
    (a : ℤ → ℝ → α) :
    IsPrepotentialTimeDerivInvOn Ω W a ↔
      ∀ (m : ℤ), ∀ p ∈ Ω,
        partialSnd (fun q ↦ W (a (m - 1) q.2) q.1) p =
          partialSnd (fun q ↦ W (a m q.2) q.1) p := by exact Iff.rfl

/-- Domain monotonicity of `IsPrepotentialTimeDerivInvOn`. -/
theorem IsPrepotentialTimeDerivInvOn.mono {α : Type*} {Ω Ω' : Set (ℝ × ℝ)} {W : α → ℝ → ℝ}
    {a : ℤ → ℝ → α} (h : IsPrepotentialTimeDerivInvOn Ω W a) (hsub : Ω' ⊆ Ω) :
    IsPrepotentialTimeDerivInvOn Ω' W a :=
  fun m p hp ↦ h m p (hsub hp)

/-- A time-independent parameter chain trivially satisfies `IsPrepotentialTimeDerivInvOn`. -/
theorem isPrepotentialTimeDerivInvOn_const {α : Type*} (Ω : Set (ℝ × ℝ)) (W : α → ℝ → ℝ)
    (a : ℤ → α) :
    IsPrepotentialTimeDerivInvOn Ω W (fun m _ ↦ a m) := fun _ _ _ ↦ by
  rw [partialSnd_comp_fst, partialSnd_comp_fst]

/-- If `W(x; a_m(t)) - W(x; a_{m-1}(t))` is independent of `t` on open `Ω` and each vertical
slice `t ↦ W(x; a_m(t))` is differentiable, then `IsPrepotentialTimeDerivInvOn Ω W a` holds. -/
theorem isPrepotentialTimeDerivInvOn_of_diff_const {α : Type*} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) {W : α → ℝ → ℝ} {a : ℤ → ℝ → α}
    (hWt : ∀ (m : ℤ), ∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ W (a m t) p.1) p.2)
    (hconst : ∀ (m : ℤ) (x t₁ t₂ : ℝ), (x, t₁) ∈ Ω → (x, t₂) ∈ Ω →
      W (a m t₁) x - W (a (m - 1) t₁) x = W (a m t₂) x - W (a (m - 1) t₂) x) :
    IsPrepotentialTimeDerivInvOn Ω W a := by
  intro m p hp
  have hmem : {t : ℝ | (p.1, t) ∈ Ω} ∈ 𝓝 p.2 :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp)
  have hev : (fun t ↦ W (a m t) p.1 - W (a (m - 1) t) p.1) =ᶠ[𝓝 p.2]
      fun _ ↦ W (a m p.2) p.1 - W (a (m - 1) p.2) p.1 :=
    Eventually.mono hmem fun t ht ↦ hconst m p.1 t p.2 ht hp
  have hderiv0 : deriv (fun t ↦ W (a m t) p.1 - W (a (m - 1) t) p.1) p.2 = 0 := by
    rw [hev.deriv_eq, deriv_const]
  have hsub := deriv_fun_sub (hWt m p hp) (hWt (m - 1) p hp)
  rw [hderiv0] at hsub
  rw [partialSnd_def, partialSnd_def]
  exact (sub_eq_zero.mp hsub.symm).symm

/-- Canonical explicit `intervalIntegral` antiderivative `∫ τ in t₀..t, R (a s τ)` for the
time-dependent shape-invariance shift term (`\label{P1-2}`, lines 282 and 306). -/
noncomputable def hierarchyShiftInt {α : Type*} (R : α → ℝ) (a : ℤ → ℝ → α)
    (t₀ : ℝ) (s : ℤ) (t : ℝ) : ℝ :=
  ∫ τ in t₀..t, R (a s τ)

/-- Definitional unfolding of `hierarchyShiftInt`. -/
theorem hierarchyShiftInt_def {α : Type*} (R : α → ℝ) (a : ℤ → ℝ → α)
    (t₀ : ℝ) (s : ℤ) (t : ℝ) :
    hierarchyShiftInt R a t₀ s t = ∫ τ in t₀..t, R (a s τ) := by rfl

/-- Pointwise evaluation formula for `hierarchyShiftInt`. -/
@[simp, grind =]
theorem hierarchyShiftInt_apply {α : Type*} (R : α → ℝ) (a : ℤ → ℝ → α)
    (t₀ : ℝ) (s : ℤ) (t : ℝ) :
    hierarchyShiftInt R a t₀ s t = ∫ τ in t₀..t, R (a s τ) := by rfl

/-- `hierarchyShiftInt` vanishes at its anchor time `t₀`. -/
theorem hierarchyShiftInt_self {α : Type*} (R : α → ℝ) (a : ℤ → ℝ → α)
    (t₀ : ℝ) (s : ℤ) :
    hierarchyShiftInt R a t₀ s t₀ = 0 := by
  rw [hierarchyShiftInt_def, intervalIntegral.integral_same]

/-- On an open convex time interval `J` containing `t₀`, if `t ↦ R (a s t)` is continuous on `J`,
then `hierarchyShiftInt R a t₀ s` is an antiderivative of `t ↦ R (a s t)` on `J`. -/
theorem hasDerivAt_hierarchyShiftInt {α : Type*} {J : Set ℝ} (hJ : IsOpen J)
    (hJc : Convex ℝ J) {R : α → ℝ} {a : ℤ → ℝ → α} {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (s : ℤ) (hcont : ContinuousOn (fun t ↦ R (a s t)) J) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (hierarchyShiftInt R a t₀ s) (R (a s t)) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((hcont.mono (hJc.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable)
    (hcont.stronglyMeasurableAtFilter hJ t ht)
    (hcont.continuousAt (hJ.mem_nhds ht))

/-- Regularity upgrade for `hierarchyShiftInt`: `C^n` on open convex `J` (`t₀ ∈ J`) implies
`C^(n + 1)` on `J`. -/
theorem contDiffOn_hierarchyShiftInt {α : Type*} {n : ℕ∞} {J : Set ℝ} (hJ : IsOpen J)
    (hJc : Convex ℝ J) {R : α → ℝ} {a : ℤ → ℝ → α} {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (s : ℤ) (hR : ContDiffOn ℝ n (fun t ↦ R (a s t)) J) :
    ContDiffOn ℝ (n + 1 : ℕ∞) (hierarchyShiftInt R a t₀ s) J :=
  contDiffOn_intervalIntegral_univ hJ hJc ht₀ hR

/-- `k`-th backward SUSY prepotential `W_k(x, t)` (`\label{P1-2}`, line 306):
`W(x; a_{n-k}(t)) + ∑_{i < k} ρ(n - k + i)(t)`. -/
noncomputable def backwardPrepotentialTD {α : Type*} (W : α → ℝ → ℝ) (a : ℤ → ℝ → α)
    (ρ : ℤ → ℝ → ℝ) (n : ℤ) (k : ℕ) (p : ℝ × ℝ) : ℝ :=
  W (a (n - (k : ℤ)) p.2) p.1 + ∑ i ∈ Finset.range k, ρ (n - (k : ℤ) + (i : ℤ)) p.2

/-- Definitional unfolding of `backwardPrepotentialTD`. -/
theorem backwardPrepotentialTD_def {α : Type*} (W : α → ℝ → ℝ) (a : ℤ → ℝ → α)
    (ρ : ℤ → ℝ → ℝ) (n : ℤ) (k : ℕ) (p : ℝ × ℝ) :
    backwardPrepotentialTD W a ρ n k p =
      W (a (n - (k : ℤ)) p.2) p.1 +
        ∑ i ∈ Finset.range k, ρ (n - (k : ℤ) + (i : ℤ)) p.2 := by rfl

/-- Pointwise evaluation formula for `backwardPrepotentialTD`. -/
@[simp, grind =]
theorem backwardPrepotentialTD_apply {α : Type*} (W : α → ℝ → ℝ) (a : ℤ → ℝ → α)
    (ρ : ℤ → ℝ → ℝ) (n : ℤ) (k : ℕ) (p : ℝ × ℝ) :
    backwardPrepotentialTD W a ρ n k p =
      W (a (n - (k : ℤ)) p.2) p.1 +
        ∑ i ∈ Finset.range k, ρ (n - (k : ℤ) + (i : ℤ)) p.2 := by rfl

/-- At `k = 0`, `backwardPrepotentialTD` reduces to the initial prepotential `W (a n p.2) p.1`. -/
theorem backwardPrepotentialTD_zero {α : Type*} (W : α → ℝ → ℝ) (a : ℤ → ℝ → α)
    (ρ : ℤ → ℝ → ℝ) (n : ℤ) (p : ℝ × ℝ) :
    backwardPrepotentialTD W a ρ n 0 p = W (a n p.2) p.1 := by
  rw [backwardPrepotentialTD_def, Nat.cast_zero, sub_zero, Finset.range_zero, Finset.sum_empty,
    add_zero]

/-- First spatial partial derivative of `backwardPrepotentialTD`. -/
theorem partialFst_backwardPrepotentialTD {α : Type*} (W : α → ℝ → ℝ) (a : ℤ → ℝ → α)
    (ρ : ℤ → ℝ → ℝ) (n : ℤ) (k : ℕ) (p : ℝ × ℝ) :
    partialFst (backwardPrepotentialTD W a ρ n k) p = deriv (W (a (n - (k : ℤ)) p.2)) p.1 := by
  rw [partialFst_def]
  exact deriv_add_const (∑ i ∈ Finset.range k, ρ (n - (k : ℤ) + (i : ℤ)) p.2)

/-- Second spatial partial derivative of `backwardPrepotentialTD`. -/
theorem partialFst_partialFst_backwardPrepotentialTD {α : Type*} (W : α → ℝ → ℝ)
    (a : ℤ → ℝ → α) (ρ : ℤ → ℝ → ℝ) (n : ℤ) (k : ℕ) (p : ℝ × ℝ) :
    partialFst (partialFst (backwardPrepotentialTD W a ρ n k)) p =
      deriv (deriv (W (a (n - (k : ℤ)) p.2))) p.1 := by
  rw [show partialFst (backwardPrepotentialTD W a ρ n k) =
      fun q ↦ deriv (W (a (n - (k : ℤ)) q.2)) q.1 from funext fun q ↦
    partialFst_backwardPrepotentialTD W a ρ n k q, partialFst_def]

/-- Drift induced by `backwardPrepotentialTD` equals `-2 ∂_x W(x; a_{n-k}(t))`. -/
theorem prepotentialDrift_backwardPrepotentialTD {α : Type*} (W : α → ℝ → ℝ)
    (a : ℤ → ℝ → α) (ρ : ℤ → ℝ → ℝ) (n : ℤ) (k : ℕ) :
    prepotentialDrift (backwardPrepotentialTD W a ρ n k) =
      fun q ↦ -2 * deriv (W (a (n - (k : ℤ)) q.2)) q.1 := by
  ext q
  rw [prepotentialDrift_def, partialFst_backwardPrepotentialTD]

/-- Vertical time derivative of `backwardPrepotentialTD` given vertical differentiability of `W`
and derivatives `r i` of the shift antiderivatives `ρ (n - k + i)`. -/
theorem partialSnd_backwardPrepotentialTD {α : Type*} (W : α → ℝ → ℝ) (a : ℤ → ℝ → α)
    (ρ : ℤ → ℝ → ℝ) (n : ℤ) (k : ℕ) {p : ℝ × ℝ} {r : ℕ → ℝ}
    (hWt : DifferentiableAt ℝ (fun t ↦ W (a (n - (k : ℤ)) t) p.1) p.2)
    (hρ : ∀ i ∈ Finset.range k, HasDerivAt (ρ (n - (k : ℤ) + (i : ℤ))) (r i) p.2) :
    partialSnd (backwardPrepotentialTD W a ρ n k) p =
      partialSnd (fun q ↦ W (a (n - (k : ℤ)) q.2) q.1) p + ∑ i ∈ Finset.range k, r i := by
  have hsum : HasDerivAt (fun t ↦ ∑ i ∈ Finset.range k, ρ (n - (k : ℤ) + (i : ℤ)) t)
      (∑ i ∈ Finset.range k, r i) p.2 := HasDerivAt.fun_sum hρ
  have htot := hWt.hasDerivAt.fun_add hsum
  rw [partialSnd_def, show (fun t ↦ backwardPrepotentialTD W a ρ n k (p.1, t)) =
      (fun t ↦ W (a (n - (k : ℤ)) t) p.1 +
        ∑ i ∈ Finset.range k, ρ (n - (k : ℤ) + (i : ℤ)) t) from rfl,
    htot.deriv, partialSnd_def]

/-- Regularity preservation for `backwardPrepotentialTD`. -/
theorem contDiffOn_backwardPrepotentialTD {α : Type*} {m : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)}
    {W : α → ℝ → ℝ} {a : ℤ → ℝ → α} {ρ : ℤ → ℝ → ℝ} (n : ℤ) (k : ℕ)
    (hW : ContDiffOn ℝ m (fun q ↦ W (a (n - (k : ℤ)) q.2) q.1) Ω)
    (hρ : ∀ i ∈ Finset.range k, ContDiffOn ℝ m (fun q ↦ ρ (n - (k : ℤ) + (i : ℤ)) q.2) Ω) :
    ContDiffOn ℝ m (backwardPrepotentialTD W a ρ n k) Ω :=
  hW.add (ContDiffOn.sum fun i hi ↦ hρ i hi)

/-- First generalized Riccati equation `\label{R1}` between `backwardPrepotentialTD W a ρ n k` and
`-backwardPrepotentialTD W a ρ n (k + 1)` under `\label{SI-t}`, `\label{W0}`, and
antiderivative hypotheses for `ρ`. -/
theorem isGenRiccatiOneOn_backwardPrepotentialTD {α : Type*} {Ω : Set (ℝ × ℝ)}
    {W : α → ℝ → ℝ} {a : ℤ → ℝ → α} {R : α → ℝ} {ρ : ℤ → ℝ → ℝ}
    (hSI : IsShapeInvariantTD Ω W a R)
    (hW0 : IsPrepotentialTimeDerivInvOn Ω W a)
    (n : ℤ) (k : ℕ)
    (hWt : ∀ m ∈ Set.Icc (n - (k + 1 : ℤ)) (n - (k : ℤ)),
      ∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ W (a m t) p.1) p.2)
    (hρ : ∀ m ∈ Set.Ico (n - (k + 1 : ℤ)) n,
      ∀ p ∈ Ω, HasDerivAt (ρ m) (R (a m p.2)) p.2) :
    IsGenRiccatiOneOn Ω (backwardPrepotentialTD W a ρ n k)
      (-backwardPrepotentialTD W a ρ n (k + 1)) := by
  rw [isGenRiccatiOneOn_iff]
  intro p hp
  set m : ℤ := n - (k + 1 : ℤ)
  have hm_succ : n - (k : ℤ) = m + 1 := by dsimp only [m]; ring
  have hm_cast : n - ((k + 1 : ℕ) : ℤ) = m := by push_cast; rfl
  have hWt_k : DifferentiableAt ℝ (fun t ↦ W (a (n - (k : ℤ)) t) p.1) p.2 :=
    hWt (n - (k : ℤ)) ⟨by omega, le_rfl⟩ p hp
  have hWt_k1 : DifferentiableAt ℝ (fun t ↦ W (a (n - ((k + 1 : ℕ) : ℤ)) t) p.1) p.2 :=
    hWt (n - ((k + 1 : ℕ) : ℤ)) ⟨by push_cast; omega, by push_cast; omega⟩ p hp
  have hρ_k : ∀ i ∈ Finset.range k,
      HasDerivAt (ρ (n - (k : ℤ) + (i : ℤ))) (R (a (n - (k : ℤ) + (i : ℤ)) p.2)) p.2 :=
    fun i hi ↦ hρ _ ⟨by have := Finset.mem_range.mp hi; omega,
      by have := Finset.mem_range.mp hi; omega⟩ p hp
  have hρ_k1 : ∀ i ∈ Finset.range (k + 1),
      HasDerivAt (ρ (n - ((k + 1 : ℕ) : ℤ) + (i : ℤ)))
        (R (a (n - ((k + 1 : ℕ) : ℤ) + (i : ℤ)) p.2)) p.2 :=
    fun i hi ↦ hρ _ ⟨by have := Finset.mem_range.mp hi; push_cast; omega,
      by have := Finset.mem_range.mp hi; push_cast; omega⟩ p hp
  have hSnd_k := partialSnd_backwardPrepotentialTD W a ρ n k hWt_k hρ_k
  have hSnd_k1 := partialSnd_backwardPrepotentialTD W a ρ n (k + 1) hWt_k1 hρ_k1
  have hsum_split : (∑ i ∈ Finset.range (k + 1), R (a (n - ((k + 1 : ℕ) : ℤ) + (i : ℤ)) p.2)) =
      R (a m p.2) + ∑ i ∈ Finset.range k, R (a (n - (k : ℤ) + (i : ℤ)) p.2) := by
    rw [Finset.sum_range_succ']
    have h0 : n - ((k + 1 : ℕ) : ℤ) + (0 : ℕ) = m := by push_cast; ring
    have hshift : ∀ i : ℕ, n - ((k + 1 : ℕ) : ℤ) + ((i + 1 : ℕ) : ℤ) = n - (k : ℤ) + (i : ℤ) :=
      fun i ↦ by push_cast; ring
    simp only [h0, hshift]
    ring
  have hW0_eq : partialSnd (fun q ↦ W (a m q.2) q.1) p =
      partialSnd (fun q ↦ W (a (m + 1) q.2) q.1) p := by
    simpa only [add_sub_cancel_right] using hW0 (m + 1) p hp
  have hSI_eq := hSI m p hp
  have hFst_neg : partialFst (-backwardPrepotentialTD W a ρ n (k + 1)) p =
      -partialFst (backwardPrepotentialTD W a ρ n (k + 1)) p :=
    partialFst_neg (backwardPrepotentialTD W a ρ n (k + 1)) p
  have hFst2_neg : partialFst (partialFst (-backwardPrepotentialTD W a ρ n (k + 1))) p =
      -partialFst (partialFst (backwardPrepotentialTD W a ρ n (k + 1))) p := by
    rw [show partialFst (-backwardPrepotentialTD W a ρ n (k + 1)) =
        fun q ↦ -partialFst (backwardPrepotentialTD W a ρ n (k + 1)) q from
      funext fun q ↦ partialFst_neg _ q]
    exact partialFst_neg _ p
  have hSnd_neg : partialSnd (-backwardPrepotentialTD W a ρ n (k + 1)) p =
      -partialSnd (backwardPrepotentialTD W a ρ n (k + 1)) p :=
    partialSnd_neg (backwardPrepotentialTD W a ρ n (k + 1)) p
  rw [hFst_neg, hFst2_neg, hSnd_neg,
    partialFst_backwardPrepotentialTD, partialFst_partialFst_backwardPrepotentialTD,
    partialFst_backwardPrepotentialTD, partialFst_partialFst_backwardPrepotentialTD,
    hSnd_k, hSnd_k1, hsum_split, hm_cast, hm_succ, hW0_eq, neg_sq]
  linarith [hSI_eq]

/-- `k`-th member `P_k` of the time-dependent backward SUSY hierarchy starting from `P₀` at
index `n` (`\label{P1-2}`, lines 300–301). -/
noncomputable def backwardHierarchySol {α : Type*} (W : α → ℝ → ℝ) (a : ℤ → ℝ → α)
    (ρ : ℤ → ℝ → ℝ) (n : ℤ) (P₀ : ℝ × ℝ → ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0 => P₀
  | k + 1 =>
    darbouxPartnerFPE (backwardPrepotentialTD W a ρ n k)
      (-backwardPrepotentialTD W a ρ n (k + 1))
      (backwardPrepotentialTD W a ρ n (k + 1))
      (backwardHierarchySol W a ρ n P₀ k)

/-- Base case of `backwardHierarchySol` (`k = 0`). -/
@[simp, grind =]
theorem backwardHierarchySol_zero {α : Type*} (W : α → ℝ → ℝ) (a : ℤ → ℝ → α)
    (ρ : ℤ → ℝ → ℝ) (n : ℤ) (P₀ : ℝ × ℝ → ℝ) :
    backwardHierarchySol W a ρ n P₀ 0 = P₀ := rfl

/-- Step recurrence of `backwardHierarchySol` (`k + 1`). -/
@[simp, grind =]
theorem backwardHierarchySol_succ {α : Type*} (W : α → ℝ → ℝ) (a : ℤ → ℝ → α)
    (ρ : ℤ → ℝ → ℝ) (n : ℤ) (P₀ : ℝ × ℝ → ℝ) (k : ℕ) :
    backwardHierarchySol W a ρ n P₀ (k + 1) =
      darbouxPartnerFPE (backwardPrepotentialTD W a ρ n k)
        (-backwardPrepotentialTD W a ρ n (k + 1))
        (backwardPrepotentialTD W a ρ n (k + 1))
        (backwardHierarchySol W a ρ n P₀ k) := rfl

/-- Explicit `\label{P1-2}` recurrence formula for `backwardHierarchySol W a ρ n P₀ (k + 1)`:
`exp (-W_{k+1}) * (∂_x (exp W_k * P_k) - (∂_x W_{k+1}) * exp W_k * P_k)`. -/
theorem backwardHierarchySol_succ_eq {α : Type*} (W : α → ℝ → ℝ) (a : ℤ → ℝ → α)
    (ρ : ℤ → ℝ → ℝ) (n : ℤ) (P₀ : ℝ × ℝ → ℝ) (k : ℕ) (p : ℝ × ℝ) :
    backwardHierarchySol W a ρ n P₀ (k + 1) p =
      Real.exp (-backwardPrepotentialTD W a ρ n (k + 1) p) *
        (partialFst (fun q ↦
            Real.exp (backwardPrepotentialTD W a ρ n k q) *
              backwardHierarchySol W a ρ n P₀ k q) p -
          partialFst (backwardPrepotentialTD W a ρ n (k + 1)) p *
            (Real.exp (backwardPrepotentialTD W a ρ n k p) *
              backwardHierarchySol W a ρ n P₀ k p)) := by
  rw [backwardHierarchySol_succ]
  exact darbouxPartnerFPE_eq_sub (neg_neg _).symm p

private lemma contDiffOn_backwardPrepotentialTD_of_le {α : Type*} {K : ℕ} {m : WithTop ℕ∞}
    {Ω : Set (ℝ × ℝ)} {W : α → ℝ → ℝ} {a : ℤ → ℝ → α} {ρ : ℤ → ℝ → ℝ} {n : ℤ}
    (hW : ∀ r ∈ Set.Icc (n - (K : ℤ)) n, ContDiffOn ℝ m (fun q ↦ W (a r q.2) q.1) Ω)
    (hρ_cd : ∀ r ∈ Set.Ico (n - (K : ℤ)) n, ContDiffOn ℝ m (fun q ↦ ρ r q.2) Ω)
    {j : ℕ} (hj : j ≤ K) :
    ContDiffOn ℝ m (backwardPrepotentialTD W a ρ n j) Ω :=
  contDiffOn_backwardPrepotentialTD n j (hW (n - (j : ℤ)) ⟨by omega, by omega⟩)
    fun i hi ↦ hρ_cd (n - (j : ℤ) + (i : ℤ))
      ⟨by have := Finset.mem_range.mp hi; omega, by have := Finset.mem_range.mp hi; omega⟩

/-- Regularity preservation for the time-dependent backward SUSY hierarchy up to step `K`:
starting from `C^M` data (`K ≤ M`), step `k ≤ K` has class `C^(M - k)` on `Ω`. -/
theorem contDiffOn_backwardHierarchySol {α : Type*} {K M : ℕ} (hKM : K ≤ M)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {W : α → ℝ → ℝ} {a : ℤ → ℝ → α} {ρ : ℤ → ℝ → ℝ}
    {n : ℤ} {P₀ : ℝ × ℝ → ℝ}
    (hP₀ : ContDiffOn ℝ (M : WithTop ℕ∞) P₀ Ω)
    (hW : ∀ m ∈ Set.Icc (n - (K : ℤ)) n,
      ContDiffOn ℝ (M : WithTop ℕ∞) (fun q ↦ W (a m q.2) q.1) Ω)
    (hρ_cd : ∀ m ∈ Set.Ico (n - (K : ℤ)) n,
      ContDiffOn ℝ (M : WithTop ℕ∞) (fun q ↦ ρ m q.2) Ω)
    {k : ℕ} (hk : k ≤ K) :
    ContDiffOn ℝ (↑(M - k) : WithTop ℕ∞) (backwardHierarchySol W a ρ n P₀ k) Ω := by
  induction k with
  | zero => rw [Nat.sub_zero, backwardHierarchySol_zero]; exact hP₀
  | succ k ih =>
    have hk' : k ≤ K := Nat.le_of_succ_le hk
    have hm1_eq : (↑(M - k) : WithTop ℕ∞) = (↑(M - (k + 1)) : WithTop ℕ∞) + 1 := by
      have hnat : M - k = (M - (k + 1)) + 1 := by omega
      rw [hnat, Nat.cast_add, Nat.cast_one]
    rw [backwardHierarchySol_succ]
    refine contDiffOn_darbouxPartnerFPE hΩ ?_ ?_ ?_ ?_
    · exact (contDiffOn_backwardPrepotentialTD_of_le hW hρ_cd hk').of_le
        (by rw [← hm1_eq]; exact_mod_cast (by omega : M - k ≤ M))
    · exact ((contDiffOn_backwardPrepotentialTD_of_le hW hρ_cd hk).of_le
        (by rw [← hm1_eq]; exact_mod_cast (by omega : M - k ≤ M))).neg
    · exact (contDiffOn_backwardPrepotentialTD_of_le hW hρ_cd hk).of_le
        (by exact_mod_cast (by omega : M - (k + 1) ≤ M))
    · rw [← hm1_eq]; exact ih hk'

/-- **Time-dependent backward SUSY hierarchy theorem** (`\label{P1-2}`): for any target step
`K : ℕ`, if `P₀`, `W(a_m ·)`, and `ρ_m` are `C^(K + 3)` on open `Ω` for `m ∈ [n - K, n]`,
`\label{SI-t}` and `\label{W0}` hold, `ρ_m` differentiates to `R(a_m(t))`, and `P₀` solves
`\label{tFPE}` with drift `-2 ∂_x W(x; a_n(t))`, then every `backwardHierarchySol W a ρ n P₀ k`
(`k ≤ K`) solves `\label{tFPE}` with drift `-2 ∂_x W(x; a_{n-k}(t))` on `Ω`. -/
theorem isFokkerPlanckSolOn_backwardHierarchySol {α : Type*} {K : ℕ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) {W : α → ℝ → ℝ} {a : ℤ → ℝ → α} {R : α → ℝ} {ρ : ℤ → ℝ → ℝ}
    {n : ℤ} {P₀ : ℝ × ℝ → ℝ}
    (hP₀ : ContDiffOn ℝ (↑(K + 3) : WithTop ℕ∞) P₀ Ω)
    (hW : ∀ m ∈ Set.Icc (n - (K : ℤ)) n,
      ContDiffOn ℝ (↑(K + 3) : WithTop ℕ∞) (fun q ↦ W (a m q.2) q.1) Ω)
    (hρ_cd : ∀ m ∈ Set.Ico (n - (K : ℤ)) n,
      ContDiffOn ℝ (↑(K + 3) : WithTop ℕ∞) (fun q ↦ ρ m q.2) Ω)
    (hSI : IsShapeInvariantTD Ω W a R)
    (hW0 : IsPrepotentialTimeDerivInvOn Ω W a)
    (hρ : ∀ m ∈ Set.Ico (n - (K : ℤ)) n, ∀ p ∈ Ω, HasDerivAt (ρ m) (R (a m p.2)) p.2)
    (hP₀_sol : IsFokkerPlanckSolOn Ω (fun q ↦ -2 * deriv (W (a n q.2)) q.1) 1 P₀) :
    ∀ k ≤ K,
      IsFokkerPlanckSolOn Ω (fun q ↦ -2 * deriv (W (a (n - (k : ℤ)) q.2)) q.1) 1
        (backwardHierarchySol W a ρ n P₀ k) := by
  intro k hk
  induction k with
  | zero => rw [Nat.cast_zero, sub_zero, backwardHierarchySol_zero]; exact hP₀_sol
  | succ k ih =>
    have hk' : k ≤ K := Nat.le_of_succ_le hk
    have hWk_3 : ContDiffOn ℝ 3 (backwardPrepotentialTD W a ρ n k) Ω :=
      (contDiffOn_backwardPrepotentialTD_of_le hW hρ_cd hk').of_le
        (by exact_mod_cast (by omega : 3 ≤ K + 3))
    have hWk1_3 : ContDiffOn ℝ 3 (-backwardPrepotentialTD W a ρ n (k + 1)) Ω :=
      ((contDiffOn_backwardPrepotentialTD_of_le hW hρ_cd hk).of_le
        (by exact_mod_cast (by omega : 3 ≤ K + 3))).neg
    have hPk_3 : ContDiffOn ℝ 3 (backwardHierarchySol W a ρ n P₀ k) Ω :=
      (contDiffOn_backwardHierarchySol (by omega) hΩ hP₀ hW hρ_cd hk').of_le
        (by exact_mod_cast (by omega : 3 ≤ K + 3 - k))
    have hWt_diff : ∀ m ∈ Set.Icc (n - (k + 1 : ℤ)) (n - (k : ℤ)),
        ∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ W (a m t) p.1) p.2 := fun m ⟨hm1, hm2⟩ p hp ↦
      (hW m ⟨by omega, by omega⟩).differentiableAt_snd hΩ
        (by exact_mod_cast (by omega : 1 ≤ K + 3)) hp
    have hρ_k : ∀ m ∈ Set.Ico (n - (k + 1 : ℤ)) n,
        ∀ p ∈ Ω, HasDerivAt (ρ m) (R (a m p.2)) p.2 := fun m ⟨hm1, hm2⟩ p hp ↦
      hρ m ⟨by omega, hm2⟩ p hp
    have hR1 := isGenRiccatiOneOn_backwardPrepotentialTD hSI hW0 n k hWt_diff hρ_k
    have hPk_sol' : IsFokkerPlanckSolOn Ω
        (prepotentialDrift (backwardPrepotentialTD W a ρ n k)) 1
        (backwardHierarchySol W a ρ n P₀ k) := by
      have hPrev := ih hk'
      rwa [prepotentialDrift_backwardPrepotentialTD]
    have hPnext_sol := isFokkerPlanckSolOn_darbouxPartnerFPE_neg hΩ hWk_3 hWk1_3 hPk_3 hPk_sol' hR1
    have hneg2 : -(-backwardPrepotentialTD W a ρ n (k + 1)) =
        backwardPrepotentialTD W a ρ n (k + 1) := neg_neg _
    rw [hneg2, prepotentialDrift_backwardPrepotentialTD] at hPnext_sol
    simpa only [backwardHierarchySol_succ] using hPnext_sol

/-- Smooth (`C^∞`) corollary of `isFokkerPlanckSolOn_backwardHierarchySol` holding unconditionally
for all `k : ℕ`. -/
theorem isFokkerPlanckSolOn_backwardHierarchySol_top {α : Type*} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) {W : α → ℝ → ℝ} {a : ℤ → ℝ → α} {R : α → ℝ} {ρ : ℤ → ℝ → ℝ}
    {n : ℤ} {P₀ : ℝ × ℝ → ℝ}
    (hP₀ : ContDiffOn ℝ ⊤ P₀ Ω)
    (hW : ∀ m : ℤ, ContDiffOn ℝ ⊤ (fun q ↦ W (a m q.2) q.1) Ω)
    (hρ_cd : ∀ m : ℤ, ContDiffOn ℝ ⊤ (fun q ↦ ρ m q.2) Ω)
    (hSI : IsShapeInvariantTD Ω W a R)
    (hW0 : IsPrepotentialTimeDerivInvOn Ω W a)
    (hρ : ∀ m : ℤ, ∀ p ∈ Ω, HasDerivAt (ρ m) (R (a m p.2)) p.2)
    (hP₀_sol : IsFokkerPlanckSolOn Ω (fun q ↦ -2 * deriv (W (a n q.2)) q.1) 1 P₀)
    (k : ℕ) :
    IsFokkerPlanckSolOn Ω (fun q ↦ -2 * deriv (W (a (n - (k : ℤ)) q.2)) q.1) 1
      (backwardHierarchySol W a ρ n P₀ k) :=
  isFokkerPlanckSolOn_backwardHierarchySol (K := k) hΩ (hP₀.of_le le_top)
    (fun m _ ↦ (hW m).of_le le_top) (fun m _ ↦ (hρ_cd m).of_le le_top)
    hSI hW0 (fun m _ ↦ hρ m) hP₀_sol k le_rfl

end TimeDepBackwardHierarchy

/-! ### 4. Stationary Backward SUSY Hierarchy (`\label{B}`) -/

section StationaryBackwardHierarchy

/-- Single step of the stationary backward SUSY hierarchy (`\label{B}`, lines 339–340):
`exp (-(W (a m) x + R (a m) * t)) * (∂_x (exp (W (a (m + 1))) * P_prev) - W'(a m) * ...)`. -/
noncomputable def stationaryBackwardStep {α : Type*} (W : α → ℝ → ℝ) (a : ℤ → α)
    (R : α → ℝ) (m : ℤ) (P_prev : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(W (a m) p.1 + R (a m) * p.2)) *
    (partialFst (fun q ↦ Real.exp (W (a (m + 1)) q.1) * P_prev q) p -
      deriv (W (a m)) p.1 * (Real.exp (W (a (m + 1)) p.1) * P_prev p))

/-- Definitional unfolding of `stationaryBackwardStep`. -/
theorem stationaryBackwardStep_def {α : Type*} (W : α → ℝ → ℝ) (a : ℤ → α)
    (R : α → ℝ) (m : ℤ) (P_prev : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    stationaryBackwardStep W a R m P_prev p =
      Real.exp (-(W (a m) p.1 + R (a m) * p.2)) *
        (partialFst (fun q ↦ Real.exp (W (a (m + 1)) q.1) * P_prev q) p -
          deriv (W (a m)) p.1 * (Real.exp (W (a (m + 1)) p.1) * P_prev p)) := by rfl

/-- Pointwise evaluation formula for `stationaryBackwardStep`. -/
@[simp, grind =]
theorem stationaryBackwardStep_apply {α : Type*} (W : α → ℝ → ℝ) (a : ℤ → α)
    (R : α → ℝ) (m : ℤ) (P_prev : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    stationaryBackwardStep W a R m P_prev p =
      Real.exp (-(W (a m) p.1 + R (a m) * p.2)) *
        (partialFst (fun q ↦ Real.exp (W (a (m + 1)) q.1) * P_prev q) p -
          deriv (W (a m)) p.1 * (Real.exp (W (a (m + 1)) p.1) * P_prev p)) := by rfl

/-- Iterated stationary backward SUSY hierarchy (`\label{B}`, lines 339–340). -/
noncomputable def stationaryBackwardHierarchySol {α : Type*} (W : α → ℝ → ℝ) (a : ℤ → α)
    (R : α → ℝ) (n : ℤ) (P₀ : ℝ × ℝ → ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0 => P₀
  | k + 1 =>
    stationaryBackwardStep W a R (n - (k + 1 : ℤ))
      (stationaryBackwardHierarchySol W a R n P₀ k)

/-- Base case of `stationaryBackwardHierarchySol` (`k = 0`). -/
@[simp, grind =]
theorem stationaryBackwardHierarchySol_zero {α : Type*} (W : α → ℝ → ℝ) (a : ℤ → α)
    (R : α → ℝ) (n : ℤ) (P₀ : ℝ × ℝ → ℝ) :
    stationaryBackwardHierarchySol W a R n P₀ 0 = P₀ := rfl

/-- Step recurrence of `stationaryBackwardHierarchySol` (`k + 1`). -/
@[simp, grind =]
theorem stationaryBackwardHierarchySol_succ {α : Type*} (W : α → ℝ → ℝ) (a : ℤ → α)
    (R : α → ℝ) (n : ℤ) (P₀ : ℝ × ℝ → ℝ) (k : ℕ) :
    stationaryBackwardHierarchySol W a R n P₀ (k + 1) =
      stationaryBackwardStep W a R (n - (k + 1 : ℤ))
        (stationaryBackwardHierarchySol W a R n P₀ k) := rfl

/-- Exact equivalence between the time-dependent backward hierarchy specialized to a stationary
parameter chain `a` and `ρ s t = R (a s) * t` and `stationaryBackwardHierarchySol` (`\label{B}`).
-/
theorem backwardHierarchySol_stationary_eq {α : Type*} (W : α → ℝ → ℝ) (a : ℤ → α)
    (R : α → ℝ) (n : ℤ) (P₀ : ℝ × ℝ → ℝ) (k : ℕ) (p : ℝ × ℝ) :
    backwardHierarchySol W (fun m _ ↦ a m) (fun s t ↦ R (a s) * t) n P₀ k p =
      stationaryBackwardHierarchySol W a R n P₀ k p := by
  suffices h : ∀ j : ℕ,
      backwardHierarchySol W (fun m _ ↦ a m) (fun s t ↦ R (a s) * t) n P₀ j =
        stationaryBackwardHierarchySol W a R n P₀ j from congrFun (h k) p
  intro j
  induction j with
  | zero => rfl
  | succ k ih =>
    ext p
    rw [backwardHierarchySol_succ_eq, stationaryBackwardHierarchySol_succ,
      stationaryBackwardStep_def, ih, partialFst_backwardPrepotentialTD]
    set P_k := stationaryBackwardHierarchySol W a R n P₀ k
    set m : ℤ := n - (k + 1 : ℤ)
    set S : ℝ := ∑ i ∈ Finset.range k, R (a (n - (k : ℤ) + (i : ℤ))) * p.2
    have hm_cast : n - ((k + 1 : ℕ) : ℤ) = m := by push_cast; rfl
    have hm_succ : n - (k : ℤ) = m + 1 := by dsimp only [m]; ring
    have hWk1 : backwardPrepotentialTD W (fun m _ ↦ a m) (fun s t ↦ R (a s) * t) n (k + 1) p =
        W (a m) p.1 + R (a m) * p.2 + S := by
      rw [backwardPrepotentialTD_def, hm_cast, Finset.sum_range_succ']
      have h0 : m + ((0 : ℕ) : ℤ) = m := by simp
      have hshift : ∀ i : ℕ, m + ((i + 1 : ℕ) : ℤ) = n - (k : ℤ) + (i : ℤ) :=
        fun i ↦ by dsimp only [m]; push_cast; ring
      simp only [h0, hshift]
      dsimp only [S]
      ring
    have hWk_slice : ∀ x : ℝ,
        Real.exp (backwardPrepotentialTD W (fun m _ ↦ a m) (fun s t ↦ R (a s) * t)
            n k (x, p.2)) * P_k (x, p.2) =
          Real.exp S * (Real.exp (W (a (m + 1)) x) * P_k (x, p.2)) := fun x ↦ by
      rw [backwardPrepotentialTD_def, hm_succ]
      dsimp only [S]
      rw [← hm_succ, Real.exp_add]
      ring
    have hFst : partialFst (fun q ↦ Real.exp (backwardPrepotentialTD W (fun m _ ↦ a m)
          (fun s t ↦ R (a s) * t) n k q) * P_k q) p =
        Real.exp S * partialFst (fun q ↦ Real.exp (W (a (m + 1)) q.1) * P_k q) p := by
      rw [partialFst_def, show (fun x ↦ Real.exp (backwardPrepotentialTD W (fun m _ ↦ a m)
          (fun s t ↦ R (a s) * t) n k (x, p.2)) * P_k (x, p.2)) =
          fun x ↦ Real.exp S * (Real.exp (W (a (m + 1)) x) * P_k (x, p.2)) from
        funext hWk_slice]
      rw [deriv_const_mul_field, partialFst_def]
    have hWk_pt :
        Real.exp (backwardPrepotentialTD W (fun m _ ↦ a m) (fun s t ↦ R (a s) * t)
            n k p) * P_k p =
          Real.exp S * (Real.exp (W (a (m + 1)) p.1) * P_k p) := hWk_slice p.1
    rw [hWk1, hm_cast, hFst, hWk_pt, show Real.exp (-(W (a m) p.1 + R (a m) * p.2 + S)) =
        Real.exp (-(W (a m) p.1 + R (a m) * p.2)) * Real.exp (-S) by
      rw [← Real.exp_add]; ring_nf]
    have hexp_cancel : Real.exp (-S) * Real.exp S = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc Real.exp (-(W (a m) p.1 + R (a m) * p.2)) * Real.exp (-S) *
          (Real.exp S * partialFst (fun q ↦ Real.exp (W (a (m + 1)) q.1) * P_k q) p -
            deriv (W (a m)) p.1 * (Real.exp S * (Real.exp (W (a (m + 1)) p.1) * P_k p)))
        = Real.exp (-(W (a m) p.1 + R (a m) * p.2)) * (Real.exp (-S) * Real.exp S) *
            (partialFst (fun q ↦ Real.exp (W (a (m + 1)) q.1) * P_k q) p -
              deriv (W (a m)) p.1 * (Real.exp (W (a (m + 1)) p.1) * P_k p)) := by ring
      _ = stationaryBackwardStep W a R m P_k p := by
        rw [hexp_cancel, mul_one, stationaryBackwardStep_def]

/-- **Stationary backward SUSY hierarchy theorem** (`\label{B}`): for `P₀` and `W (a m)` of
class `C^(K + 3)` (`m ∈ [n - K, n]`), `stationaryBackwardHierarchySol W a R n P₀ k` (`k ≤ K`)
solves `\label{tFPE}` with stationary drift `-2 ∂_x W(x; a_{n-k})` on open `Ω` whose spatial
projection lies in `U`. -/
theorem isFokkerPlanckSolOn_stationaryBackwardHierarchySol {α : Type*} {K : ℕ}
    {U : Set ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩU : ∀ p ∈ Ω, p.1 ∈ U)
    {W : α → ℝ → ℝ} {a : ℤ → α} {R : α → ℝ} {n : ℤ} {P₀ : ℝ × ℝ → ℝ}
    (hP₀ : ContDiffOn ℝ (↑(K + 3) : WithTop ℕ∞) P₀ Ω)
    (hW : ∀ m ∈ Set.Icc (n - (K : ℤ)) n,
      ContDiffOn ℝ (↑(K + 3) : WithTop ℕ∞) (W (a m)) U)
    (hSI : IsShapeInvariantChain U W a R)
    (hP₀_sol : IsFokkerPlanckSolOn Ω (fun q ↦ -2 * deriv (W (a n)) q.1) 1 P₀) :
    ∀ k ≤ K,
      IsFokkerPlanckSolOn Ω (fun q ↦ -2 * deriv (W (a (n - (k : ℤ)))) q.1) 1
        (stationaryBackwardHierarchySol W a R n P₀ k) := by
  intro k hk
  have hsol := isFokkerPlanckSolOn_backwardHierarchySol (K := K) hΩ hP₀
    (a := fun m _ ↦ a m) (ρ := fun s t ↦ R (a s) * t)
    (fun m hm ↦ (hW m hm).comp contDiffOn_fst fun q hq ↦ hΩU q hq)
    (fun m _ ↦ contDiffOn_const.mul contDiffOn_snd)
    (hSI.toTD fun q hq ↦ hΩU q hq)
    (isPrepotentialTimeDerivInvOn_const Ω W a)
    (fun m _ p _ ↦ by simpa using (hasDerivAt_id' p.2).const_mul (R (a m)))
    hP₀_sol k hk
  exact hsol.congrOn hΩ (fun _ _ ↦ rfl) fun q _ ↦
    backwardHierarchySol_stationary_eq W a R n P₀ k q

/-- Smooth (`C^∞`) corollary of `isFokkerPlanckSolOn_stationaryBackwardHierarchySol` for all
`k : ℕ`. -/
theorem isFokkerPlanckSolOn_stationaryBackwardHierarchySol_top {α : Type*}
    {U : Set ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩU : ∀ p ∈ Ω, p.1 ∈ U)
    {W : α → ℝ → ℝ} {a : ℤ → α} {R : α → ℝ} {n : ℤ} {P₀ : ℝ × ℝ → ℝ}
    (hP₀ : ContDiffOn ℝ ⊤ P₀ Ω)
    (hW : ∀ m : ℤ, ContDiffOn ℝ ⊤ (W (a m)) U)
    (hSI : IsShapeInvariantChain U W a R)
    (hP₀_sol : IsFokkerPlanckSolOn Ω (fun q ↦ -2 * deriv (W (a n)) q.1) 1 P₀)
    (k : ℕ) :
    IsFokkerPlanckSolOn Ω (fun q ↦ -2 * deriv (W (a (n - (k : ℤ)))) q.1) 1
      (stationaryBackwardHierarchySol W a R n P₀ k) :=
  isFokkerPlanckSolOn_stationaryBackwardHierarchySol (K := k) hΩ hΩU (hP₀.of_le le_top)
    (fun m _ ↦ (hW m).of_le le_top) hSI hP₀_sol k le_rfl

end StationaryBackwardHierarchy

/-! ### 5. Separable Prepotentials and Stationary Forward SUSY Hierarchy (`\label{R3}`,
`\label{R3-1}`, `\label{F}`) -/

section SeparableForwardHierarchy

/-- Separable ansatz for `\label{R1}` (line 353): `W₀(x, t) = Wx x + Wt t` and
`Wₜ(x, t) = Wx x - Wt t` satisfy `IsGenRiccatiOneOn Set.univ`. -/
theorem isGenRiccatiOneOn_separable (Wx Wt : ℝ → ℝ) :
    IsGenRiccatiOneOn Set.univ (fun q ↦ Wx q.1 + Wt q.2) (fun q ↦ Wx q.1 - Wt q.2) := by
  rw [isGenRiccatiOneOn_iff]
  intro p _
  rw [partialFst_comp_fst_add_snd, partialFst_comp_fst_sub_snd,
    partialFst_partialFst_comp_fst_add_const, partialFst_partialFst_comp_fst_sub_const,
    partialSnd_comp_fst_add_snd, partialSnd_comp_fst_sub_snd]
  ring

/-- Separable form of the second generalized Riccati equation (`\label{R3}`, lines 354–357):
`Wx₀'(x)^2 + Wx₀''(x) - Wt₀'(t) = Wx₁'(x)^2 - Wx₁''(x) - Wt₁'(t)` on `Ω`. -/
def IsSepGenRiccatiTwoOn (Ω : Set (ℝ × ℝ)) (Wx₀ Wt₀ Wx₁ Wt₁ : ℝ → ℝ) : Prop :=
  ∀ p ∈ Ω,
    deriv Wx₀ p.1 ^ 2 + deriv (deriv Wx₀) p.1 - deriv Wt₀ p.2 =
      deriv Wx₁ p.1 ^ 2 - deriv (deriv Wx₁) p.1 - deriv Wt₁ p.2

/-- Definitional unfolding of `IsSepGenRiccatiTwoOn`. -/
theorem isSepGenRiccatiTwoOn_def (Ω : Set (ℝ × ℝ)) (Wx₀ Wt₀ Wx₁ Wt₁ : ℝ → ℝ) :
    IsSepGenRiccatiTwoOn Ω Wx₀ Wt₀ Wx₁ Wt₁ =
      ∀ p ∈ Ω,
        deriv Wx₀ p.1 ^ 2 + deriv (deriv Wx₀) p.1 - deriv Wt₀ p.2 =
          deriv Wx₁ p.1 ^ 2 - deriv (deriv Wx₁) p.1 - deriv Wt₁ p.2 := by rfl

/-- Characterization of `IsSepGenRiccatiTwoOn`. -/
@[simp, grind =]
theorem isSepGenRiccatiTwoOn_iff (Ω : Set (ℝ × ℝ)) (Wx₀ Wt₀ Wx₁ Wt₁ : ℝ → ℝ) :
    IsSepGenRiccatiTwoOn Ω Wx₀ Wt₀ Wx₁ Wt₁ ↔
      ∀ p ∈ Ω,
        deriv Wx₀ p.1 ^ 2 + deriv (deriv Wx₀) p.1 - deriv Wt₀ p.2 =
          deriv Wx₁ p.1 ^ 2 - deriv (deriv Wx₁) p.1 - deriv Wt₁ p.2 := by exact Iff.rfl

/-- Domain monotonicity of `IsSepGenRiccatiTwoOn`. -/
theorem IsSepGenRiccatiTwoOn.mono {Ω Ω' : Set (ℝ × ℝ)} {Wx₀ Wt₀ Wx₁ Wt₁ : ℝ → ℝ}
    (h : IsSepGenRiccatiTwoOn Ω Wx₀ Wt₀ Wx₁ Wt₁) (hsub : Ω' ⊆ Ω) :
    IsSepGenRiccatiTwoOn Ω' Wx₀ Wt₀ Wx₁ Wt₁ :=
  fun p hp ↦ h p (hsub hp)

/-- Equivalence between `IsGenRiccatiTwoOn` on separable functions
`(Wx₀ x - Wt₀ t, Wx₁ x + Wt₁ t)` and `IsSepGenRiccatiTwoOn` (`\label{R3}`). -/
theorem isGenRiccatiTwoOn_separable_iff (Ω : Set (ℝ × ℝ)) (Wx₀ Wt₀ Wx₁ Wt₁ : ℝ → ℝ) :
    IsGenRiccatiTwoOn Ω (fun q ↦ Wx₀ q.1 - Wt₀ q.2) (fun q ↦ Wx₁ q.1 + Wt₁ q.2) ↔
      IsSepGenRiccatiTwoOn Ω Wx₀ Wt₀ Wx₁ Wt₁ := by
  rw [isGenRiccatiTwoOn_iff, isSepGenRiccatiTwoOn_iff]
  refine forall₂_congr fun p _ ↦ ?_
  rw [partialFst_comp_fst_sub_snd, partialFst_comp_fst_add_snd,
    partialFst_partialFst_comp_fst_sub_const, partialFst_partialFst_comp_fst_add_const,
    partialSnd_comp_fst_sub_snd, partialSnd_comp_fst_add_snd]
  constructor <;> intro h <;> linarith

/-- Shape-invariant solution of the separable second generalized Riccati equation (`\label{R3-1}`,
lines 360–367): choosing `W₁(x, t) = W(a_{m+1})(x) + (Wt(t) - R(a_m) * t)` solves
`IsGenRiccatiTwoOn` on `{p : ℝ × ℝ | p.1 ∈ U}` for any differentiable `Wt`. -/
theorem isGenRiccatiTwoOn_separable_shapeInvariant {α : Type*} {U : Set ℝ}
    {W : α → ℝ → ℝ} {a : ℤ → α} {R : α → ℝ} (hSI : IsShapeInvariantChain U W a R)
    (m : ℤ) {Wt : ℝ → ℝ} (hWt : ∀ t : ℝ, DifferentiableAt ℝ Wt t) :
    IsGenRiccatiTwoOn {p : ℝ × ℝ | p.1 ∈ U}
      (fun q ↦ W (a m) q.1 - Wt q.2)
      (fun q ↦ W (a (m + 1)) q.1 + (Wt q.2 - R (a m) * q.2)) := by
  refine (isGenRiccatiTwoOn_separable_iff {p : ℝ × ℝ | p.1 ∈ U} (W (a m)) Wt
    (W (a (m + 1))) (fun t ↦ Wt t - R (a m) * t)).mpr fun p hp ↦ ?_
  have hderiv : deriv (fun t ↦ Wt t - R (a m) * t) p.2 = deriv Wt p.2 - R (a m) := by
    have hd := (hWt p.2).hasDerivAt.fun_sub ((hasDerivAt_id' p.2).const_mul (R (a m)))
    simpa using hd.deriv
  rw [hderiv, hSI m p.1 hp]
  ring

/-- Single step of the stationary forward SUSY hierarchy (`\label{F}`, lines 378–380):
`exp (-(W (a (m + 1)) x - R (a m) * t)) * (∂_x (exp (W (a m)) * P_prev) + W'(a m) * ...)`. -/
noncomputable def stationaryForwardStep {α : Type*} (W : α → ℝ → ℝ) (a : ℤ → α)
    (R : α → ℝ) (m : ℤ) (P_prev : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(W (a (m + 1)) p.1 - R (a m) * p.2)) *
    (partialFst (fun q ↦ Real.exp (W (a m) q.1) * P_prev q) p +
      deriv (W (a m)) p.1 * (Real.exp (W (a m) p.1) * P_prev p))

/-- Definitional unfolding of `stationaryForwardStep`. -/
theorem stationaryForwardStep_def {α : Type*} (W : α → ℝ → ℝ) (a : ℤ → α)
    (R : α → ℝ) (m : ℤ) (P_prev : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    stationaryForwardStep W a R m P_prev p =
      Real.exp (-(W (a (m + 1)) p.1 - R (a m) * p.2)) *
        (partialFst (fun q ↦ Real.exp (W (a m) q.1) * P_prev q) p +
          deriv (W (a m)) p.1 * (Real.exp (W (a m) p.1) * P_prev p)) := by rfl

/-- Pointwise evaluation formula for `stationaryForwardStep`. -/
@[simp, grind =]
theorem stationaryForwardStep_apply {α : Type*} (W : α → ℝ → ℝ) (a : ℤ → α)
    (R : α → ℝ) (m : ℤ) (P_prev : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    stationaryForwardStep W a R m P_prev p =
      Real.exp (-(W (a (m + 1)) p.1 - R (a m) * p.2)) *
        (partialFst (fun q ↦ Real.exp (W (a m) q.1) * P_prev q) p +
          deriv (W (a m)) p.1 * (Real.exp (W (a m) p.1) * P_prev p)) := by rfl

/-- Exact identification of `stationaryForwardStep` with `darbouxPartnerFPE` at `Wt = 0`
(lines 370–374). -/
theorem stationaryForwardStep_eq_darbouxPartnerFPE {α : Type*} (W : α → ℝ → ℝ)
    (a : ℤ → α) (R : α → ℝ) (m : ℤ) (P_prev : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    stationaryForwardStep W a R m P_prev p =
      darbouxPartnerFPE (fun q ↦ W (a m) q.1) (fun q ↦ W (a m) q.1)
        (fun q ↦ W (a (m + 1)) q.1 - R (a m) * q.2) P_prev p := by
  rw [stationaryForwardStep_def, darbouxPartnerFPE_def, partialFst_comp_fst]

/-- Iterated stationary forward SUSY hierarchy (`\label{F}`, lines 378–380). -/
noncomputable def stationaryForwardHierarchySol {α : Type*} (W : α → ℝ → ℝ) (a : ℤ → α)
    (R : α → ℝ) (n : ℤ) (P₀ : ℝ × ℝ → ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0 => P₀
  | k + 1 =>
    stationaryForwardStep W a R (n + (k : ℤ))
      (stationaryForwardHierarchySol W a R n P₀ k)

/-- Base case of `stationaryForwardHierarchySol` (`k = 0`). -/
@[simp, grind =]
theorem stationaryForwardHierarchySol_zero {α : Type*} (W : α → ℝ → ℝ) (a : ℤ → α)
    (R : α → ℝ) (n : ℤ) (P₀ : ℝ × ℝ → ℝ) :
    stationaryForwardHierarchySol W a R n P₀ 0 = P₀ := rfl

/-- Step recurrence of `stationaryForwardHierarchySol` (`k + 1`). -/
@[simp, grind =]
theorem stationaryForwardHierarchySol_succ {α : Type*} (W : α → ℝ → ℝ) (a : ℤ → α)
    (R : α → ℝ) (n : ℤ) (P₀ : ℝ × ℝ → ℝ) (k : ℕ) :
    stationaryForwardHierarchySol W a R n P₀ (k + 1) =
      stationaryForwardStep W a R (n + (k : ℤ))
        (stationaryForwardHierarchySol W a R n P₀ k) := rfl

/-- Regularity preservation for the stationary forward SUSY hierarchy up to step `K`:
starting from `C^M` data (`K ≤ M`), step `k ≤ K` has class `C^(M - k)` on `Ω`. -/
theorem contDiffOn_stationaryForwardHierarchySol {α : Type*} {K M : ℕ} (hKM : K ≤ M)
    {U : Set ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩU : ∀ p ∈ Ω, p.1 ∈ U)
    {W : α → ℝ → ℝ} {a : ℤ → α} {R : α → ℝ} {n : ℤ} {P₀ : ℝ × ℝ → ℝ}
    (hP₀ : ContDiffOn ℝ (M : WithTop ℕ∞) P₀ Ω)
    (hW : ∀ m ∈ Set.Icc n (n + (K : ℤ)), ContDiffOn ℝ (M : WithTop ℕ∞) (W (a m)) U)
    {k : ℕ} (hk : k ≤ K) :
    ContDiffOn ℝ (↑(M - k) : WithTop ℕ∞) (stationaryForwardHierarchySol W a R n P₀ k) Ω := by
  induction k with
  | zero => rw [Nat.sub_zero, stationaryForwardHierarchySol_zero]; exact hP₀
  | succ k ih =>
    have hk' : k ≤ K := Nat.le_of_succ_le hk
    set m : ℤ := n + (k : ℤ)
    let W₀ : ℝ × ℝ → ℝ := fun q ↦ W (a m) q.1
    let W₁ : ℝ × ℝ → ℝ := fun q ↦ W (a (m + 1)) q.1 - R (a m) * q.2
    have hW₀_cd : ContDiffOn ℝ (M : WithTop ℕ∞) W₀ Ω :=
      (hW m ⟨by omega, by omega⟩).comp contDiffOn_fst fun q hq ↦ hΩU q hq
    have hW₁_cd : ContDiffOn ℝ (M : WithTop ℕ∞) W₁ Ω :=
      ((hW (m + 1) ⟨by omega, by omega⟩).comp contDiffOn_fst fun q hq ↦ hΩU q hq).sub
        (contDiffOn_const.mul contDiffOn_snd)
    have hm1_eq : (↑(M - k) : WithTop ℕ∞) = (↑(M - (k + 1)) : WithTop ℕ∞) + 1 := by
      have hnat : M - k = (M - (k + 1)) + 1 := by omega
      rw [hnat, Nat.cast_add, Nat.cast_one]
    have hstep : darbouxPartnerFPE W₀ W₀ W₁ (stationaryForwardHierarchySol W a R n P₀ k) =
        stationaryForwardHierarchySol W a R n P₀ (k + 1) := funext fun p ↦ by
      rw [stationaryForwardHierarchySol_succ, stationaryForwardStep_eq_darbouxPartnerFPE]
    rw [← hstep]
    refine contDiffOn_darbouxPartnerFPE hΩ ?_ ?_ ?_ ?_
    · exact hW₀_cd.of_le (by rw [← hm1_eq]; exact_mod_cast (by omega : M - k ≤ M))
    · exact hW₀_cd.of_le (by rw [← hm1_eq]; exact_mod_cast (by omega : M - k ≤ M))
    · exact hW₁_cd.of_le (by exact_mod_cast (by omega : M - (k + 1) ≤ M))
    · rw [← hm1_eq]; exact ih hk'

/-- **Stationary forward SUSY hierarchy theorem** (`\label{F}`): for `P₀` and `W (a m)` of class
`C^(K + 3)` (`m ∈ [n, n + K]`), `stationaryForwardHierarchySol W a R n P₀ k` (`k ≤ K`) solves
`\label{tFPE}` with shifted drift `-2 ∂_x W(x; a_{n+k})` on open `Ω` whose spatial projection lies
in `U`. -/
theorem isFokkerPlanckSolOn_stationaryForwardHierarchySol {α : Type*} {K : ℕ} {U : Set ℝ}
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩU : ∀ p ∈ Ω, p.1 ∈ U)
    {W : α → ℝ → ℝ} {a : ℤ → α} {R : α → ℝ} {n : ℤ} {P₀ : ℝ × ℝ → ℝ}
    (hP₀ : ContDiffOn ℝ (↑(K + 3) : WithTop ℕ∞) P₀ Ω)
    (hW : ∀ m ∈ Set.Icc n (n + (K : ℤ)),
      ContDiffOn ℝ (↑(K + 3) : WithTop ℕ∞) (W (a m)) U)
    (hSI : IsShapeInvariantChain U W a R)
    (hP₀_sol : IsFokkerPlanckSolOn Ω (fun q ↦ -2 * deriv (W (a n)) q.1) 1 P₀) :
    ∀ k ≤ K,
      IsFokkerPlanckSolOn Ω (fun q ↦ -2 * deriv (W (a (n + (k : ℤ)))) q.1) 1
        (stationaryForwardHierarchySol W a R n P₀ k) := by
  intro k hk
  induction k with
  | zero => rw [Nat.cast_zero, add_zero, stationaryForwardHierarchySol_zero]; exact hP₀_sol
  | succ k ih =>
    have hk' : k ≤ K := Nat.le_of_succ_le hk
    set m : ℤ := n + (k : ℤ)
    have hm1 : n + ((k + 1 : ℕ) : ℤ) = m + 1 := by dsimp only [m]; push_cast; ring
    let W₀ : ℝ × ℝ → ℝ := fun q ↦ W (a m) q.1
    let W₁ : ℝ × ℝ → ℝ := fun q ↦ W (a (m + 1)) q.1 - R (a m) * q.2
    have h3_K3 : (3 : WithTop ℕ∞) ≤ (↑(K + 3) : WithTop ℕ∞) := by
      exact_mod_cast (by omega : 3 ≤ K + 3)
    have hW₀_3 : ContDiffOn ℝ 3 W₀ Ω :=
      ((hW m ⟨by omega, by omega⟩).comp contDiffOn_fst fun q hq ↦ hΩU q hq).of_le h3_K3
    have hW₁_3 : ContDiffOn ℝ 3 W₁ Ω :=
      (((hW (m + 1) ⟨by omega, by omega⟩).comp contDiffOn_fst fun q hq ↦ hΩU q hq).sub
        (contDiffOn_const.mul contDiffOn_snd)).of_le h3_K3
    have hW₁_3' : ContDiffOn ℝ (2 + 1) W₁ Ω := by convert hW₁_3 using 2; norm_num
    have hPk_3 : ContDiffOn ℝ 3 (stationaryForwardHierarchySol W a R n P₀ k) Ω :=
      (contDiffOn_stationaryForwardHierarchySol (by omega) hΩ hΩU hP₀ hW hk').of_le
        (by exact_mod_cast (by omega : 3 ≤ K + 3 - k))
    have hR1 : IsGenRiccatiOneOn Ω W₀ W₀ := by
      have hsep := (isGenRiccatiOneOn_separable (W (a m)) 0).mono (Set.subset_univ Ω)
      have h0p : (fun q : ℝ × ℝ ↦ W (a m) q.1 + (0 : ℝ → ℝ) q.2) = W₀ :=
        funext fun q ↦ by simp [W₀]
      have h0m : (fun q : ℝ × ℝ ↦ W (a m) q.1 - (0 : ℝ → ℝ) q.2) = W₀ :=
        funext fun q ↦ by simp [W₀]
      rwa [h0p, h0m] at hsep
    have hR2 : IsGenRiccatiTwoOn Ω W₀ W₁ := by
      have hsep := (isGenRiccatiTwoOn_separable_shapeInvariant hSI m
        (fun _ ↦ differentiableAt_const 0)).mono (fun p hp ↦ hΩU p hp)
      have h0m : (fun q : ℝ × ℝ ↦ W (a m) q.1 - (0 : ℝ)) = W₀ :=
        funext fun q ↦ by simp [W₀]
      have h1p : (fun q : ℝ × ℝ ↦ W (a (m + 1)) q.1 + (0 - R (a m) * q.2)) = W₁ :=
        funext fun q ↦ by dsimp only [W₁]; ring
      rwa [h0m, h1p] at hsep
    have hPk_sol' : IsFokkerPlanckSolOn Ω (prepotentialDrift W₀) 1
        (stationaryForwardHierarchySol W a R n P₀ k) :=
      (ih hk').congrOn hΩ (fun q _ ↦ by rw [prepotentialDrift_def, partialFst_comp_fst])
        (fun _ _ ↦ rfl)
    have h13 : (1 : WithTop ℕ∞) ≤ 3 := by norm_num
    have hPnext_sol := isFokkerPlanckSolOn_darbouxPartnerFPE hΩ hW₀_3 hW₀_3 hPk_3
      (fun p hp ↦ hW₁_3.differentiableAt_snd hΩ h13 hp)
      (fun p hp ↦ hW₁_3.differentiableAt_fst hΩ h13 hp)
      (fun p hp ↦ (hW₁_3'.partialFst hΩ).differentiableAt_fst hΩ (by norm_num) hp)
      hPk_sol' hR1 hR2
    have hstep_eq : darbouxPartnerFPE W₀ W₀ W₁ (stationaryForwardHierarchySol W a R n P₀ k) =
        stationaryForwardHierarchySol W a R n P₀ (k + 1) := funext fun p ↦ by
      rw [stationaryForwardHierarchySol_succ, stationaryForwardStep_eq_darbouxPartnerFPE]
    have hdrift : prepotentialDrift W₁ =
        fun q ↦ -2 * deriv (W (a (n + ((k + 1 : ℕ) : ℤ)))) q.1 := by
      ext q
      rw [prepotentialDrift_def, show partialFst W₁ q = deriv (W (a (m + 1))) q.1 from
        partialFst_comp_fst_sub_snd (W (a (m + 1))) (fun t ↦ R (a m) * t) q, hm1]
    rwa [hstep_eq, hdrift] at hPnext_sol

/-- Smooth (`C^∞`) corollary of `isFokkerPlanckSolOn_stationaryForwardHierarchySol` for all
`k : ℕ`. -/
theorem isFokkerPlanckSolOn_stationaryForwardHierarchySol_top {α : Type*} {U : Set ℝ}
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩU : ∀ p ∈ Ω, p.1 ∈ U)
    {W : α → ℝ → ℝ} {a : ℤ → α} {R : α → ℝ} {n : ℤ} {P₀ : ℝ × ℝ → ℝ}
    (hP₀ : ContDiffOn ℝ ⊤ P₀ Ω)
    (hW : ∀ m : ℤ, ContDiffOn ℝ ⊤ (W (a m)) U)
    (hSI : IsShapeInvariantChain U W a R)
    (hP₀_sol : IsFokkerPlanckSolOn Ω (fun q ↦ -2 * deriv (W (a n)) q.1) 1 P₀)
    (k : ℕ) :
    IsFokkerPlanckSolOn Ω (fun q ↦ -2 * deriv (W (a (n + (k : ℤ)))) q.1) 1
      (stationaryForwardHierarchySol W a R n P₀ k) :=
  isFokkerPlanckSolOn_stationaryForwardHierarchySol (K := k) hΩ hΩU (hP₀.of_le le_top)
    (fun m _ ↦ (hW m).of_le le_top) hSI hP₀_sol k le_rfl

end SeparableForwardHierarchy

/-! ### 6. Parameter-Shifting Shape-Invariant Models and Non-Vacuity Witnesses -/

section Witnesses

/-- Morse prepotential `W(x; A) = A x + exp (-x)`. -/
noncomputable def morsePrepotential (A x : ℝ) : ℝ :=
  A * x + Real.exp (-x)

/-- Definitional unfolding of `morsePrepotential`. -/
theorem morsePrepotential_def (A x : ℝ) :
    morsePrepotential A x = A * x + Real.exp (-x) := by rfl

/-- Pointwise evaluation formula for `morsePrepotential`. -/
@[simp, grind =]
theorem morsePrepotential_apply (A x : ℝ) :
    morsePrepotential A x = A * x + Real.exp (-x) := by rfl

private lemma hasDerivAt_morsePrepotential (A x : ℝ) :
    HasDerivAt (morsePrepotential A) (A - Real.exp (-x)) x := by
  have h1 : HasDerivAt (fun y ↦ A * y) A x := by
    simpa using (hasDerivAt_id' x).const_mul A
  have h2 : HasDerivAt (fun y ↦ Real.exp (-y)) (-Real.exp (-x)) x :=
    ((hasDerivAt_id' x).fun_neg.exp).congr_deriv (by ring)
  exact ((h1.fun_add h2).congr_deriv (by ring)).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ morsePrepotential_def A y)

private lemma deriv_morsePrepotential (A x : ℝ) :
    deriv (morsePrepotential A) x = A - Real.exp (-x) :=
  (hasDerivAt_morsePrepotential A x).deriv

private lemma deriv_deriv_morsePrepotential (A x : ℝ) :
    deriv (deriv (morsePrepotential A)) x = Real.exp (-x) := by
  rw [show deriv (morsePrepotential A) = fun y ↦ A - Real.exp (-y) from
    funext (deriv_morsePrepotential A)]
  have h2 : HasDerivAt (fun y ↦ Real.exp (-y)) (-Real.exp (-x)) x :=
    ((hasDerivAt_id' x).fun_neg.exp).congr_deriv (by ring)
  exact (((hasDerivAt_const x A).fun_sub h2).congr_deriv (by ring)).deriv

/-- The Morse prepotential satisfies stationary shape invariance (`\label{SI}`) with
non-degenerate parameter shift `A ↦ A - 1` and remainder `R A = 2 * A - 1`. -/
theorem isShapeInvariant_morse :
    IsShapeInvariant Set.univ morsePrepotential (fun A ↦ A - 1) (fun A ↦ 2 * A - 1) := by
  intro A x _
  rw [deriv_morsePrepotential, deriv_deriv_morsePrepotential, deriv_morsePrepotential,
    deriv_deriv_morsePrepotential]
  ring

/-- Time-dependent Morse prepotential with parameter shift `a m t = a₀ t - m` satisfies both
`\label{W0}` and `\label{SI-t}` on `Set.univ` for any differentiable `a₀ : ℝ → ℝ`. -/
theorem isPrepotentialTimeDerivInvOn_morseTD {a₀ : ℝ → ℝ}
    (ha₀ : ∀ t : ℝ, DifferentiableAt ℝ a₀ t) :
    let a : ℤ → ℝ → ℝ := fun m t ↦ a₀ t - (m : ℝ)
    IsPrepotentialTimeDerivInvOn Set.univ morsePrepotential a ∧
      IsShapeInvariantTD Set.univ morsePrepotential a (fun A ↦ 2 * A - 1) := by
  intro a
  refine ⟨isPrepotentialTimeDerivInvOn_of_diff_const isOpen_univ ?_ ?_, ?_⟩
  · intro m p _
    have h1 := ((ha₀ p.2).sub (differentiableAt_const (m : ℝ))).mul (differentiableAt_const p.1)
    exact h1.add (differentiableAt_const (Real.exp (-p.1)))
  · intro m x t₁ t₂ _ _
    dsimp only [a]
    rw [morsePrepotential_def, morsePrepotential_def, morsePrepotential_def,
      morsePrepotential_def]
    push_cast
    ring
  · exact isShapeInvariant_morse.toTD (fun _ _ ↦ Set.mem_univ _)
      fun m p _ ↦ by dsimp only [a]; push_cast; ring

private lemma hasDerivAt_morseExcitedSpatial (x : ℝ) :
    HasDerivAt (fun y ↦ (3 - 2 * Real.exp (-y)) * Real.exp (-(y + Real.exp (-y))))
      ((-3 + 7 * Real.exp (-x) - 2 * Real.exp (-x) ^ 2) *
        Real.exp (-(x + Real.exp (-x)))) x := by
  have he : HasDerivAt (fun y ↦ Real.exp (-y)) (-Real.exp (-x)) x :=
    ((hasDerivAt_id' x).fun_neg.exp).congr_deriv (by ring)
  have hpoly : HasDerivAt (fun y ↦ 3 - 2 * Real.exp (-y)) (2 * Real.exp (-x)) x :=
    ((hasDerivAt_const x 3).fun_sub (he.const_mul 2)).congr_deriv (by ring)
  have hexp : HasDerivAt (fun y ↦ Real.exp (-(y + Real.exp (-y))))
      (Real.exp (-(x + Real.exp (-x))) * (-1 + Real.exp (-x))) x :=
    (((hasDerivAt_id' x).fun_add he).fun_neg.exp).congr_deriv (by ring)
  exact (hpoly.fun_mul hexp).congr_deriv (by ring)

private lemma hasDerivAt_deriv_morseExcitedSpatial (x : ℝ) :
    HasDerivAt (deriv (fun y ↦ (3 - 2 * Real.exp (-y)) * Real.exp (-(y + Real.exp (-y)))))
      ((3 - 17 * Real.exp (-x) + 13 * Real.exp (-x) ^ 2 - 2 * Real.exp (-x) ^ 3) *
        Real.exp (-(x + Real.exp (-x)))) x := by
  rw [show deriv (fun y ↦ (3 - 2 * Real.exp (-y)) * Real.exp (-(y + Real.exp (-y)))) =
      fun y ↦ (-3 + 7 * Real.exp (-y) - 2 * Real.exp (-y) ^ 2) *
        Real.exp (-(y + Real.exp (-y))) from
    funext fun y ↦ (hasDerivAt_morseExcitedSpatial y).deriv]
  have he : HasDerivAt (fun y ↦ Real.exp (-y)) (-Real.exp (-x)) x :=
    ((hasDerivAt_id' x).fun_neg.exp).congr_deriv (by ring)
  have he2 : HasDerivAt (fun y ↦ Real.exp (-y) ^ 2)
      (2 * Real.exp (-x) * (-Real.exp (-x))) x :=
    (he.fun_pow 2).congr_deriv (by ring)
  have hpoly : HasDerivAt (fun y ↦ -3 + 7 * Real.exp (-y) - 2 * Real.exp (-y) ^ 2)
      (-7 * Real.exp (-x) + 4 * Real.exp (-x) ^ 2) x :=
    ((((hasDerivAt_const x (-3)).fun_add (he.const_mul 7)).fun_sub
      (he2.const_mul 2))).congr_deriv (by ring)
  have hexp : HasDerivAt (fun y ↦ Real.exp (-(y + Real.exp (-y))))
      (Real.exp (-(x + Real.exp (-x))) * (-1 + Real.exp (-x))) x :=
    (((hasDerivAt_id' x).fun_add he).fun_neg.exp).congr_deriv (by ring)
  exact (hpoly.fun_mul hexp).congr_deriv (by ring)

private lemma morse_firstExcited_isFokkerPlanckSolOn :
    let P₀ : ℝ × ℝ → ℝ := fun p ↦
      Real.exp (-3 * p.2) * (3 - 2 * Real.exp (-p.1)) *
        Real.exp (-(3 * p.1 + 2 * Real.exp (-p.1)))
    IsFokkerPlanckSolOn Set.univ (fun q ↦ -2 * deriv (morsePrepotential 2) q.1) 1 P₀ ∧
      ContDiffOn ℝ ⊤ P₀ Set.univ := by
  intro P₀
  let u : ℝ → ℝ := fun x ↦ (3 - 2 * Real.exp (-x)) * Real.exp (-(x + Real.exp (-x)))
  let W₂ : ℝ × ℝ → ℝ := fun q ↦ morsePrepotential 2 q.1
  let ψ₀ : ℝ × ℝ → ℝ := fun q ↦ Real.exp (-3 * q.2) * u q.1
  have hψ₀_fst : ∀ q : ℝ × ℝ, partialFst ψ₀ q = Real.exp (-3 * q.2) * deriv u q.1 := fun q ↦ by
    rw [partialFst_def, show (fun x ↦ ψ₀ (x, q.2)) = fun x ↦ Real.exp (-3 * q.2) * u x from rfl,
      deriv_const_mul_field]
  have hψ₀_snd : ∀ q : ℝ × ℝ, partialSnd ψ₀ q = -3 * ψ₀ q := fun q ↦ by
    have ht : HasDerivAt (fun t ↦ Real.exp (-3 * t) * u q.1)
        (Real.exp (-3 * q.2) * (-3) * u q.1) q.2 := by
      have he : HasDerivAt (fun t ↦ Real.exp (-3 * t)) (Real.exp (-3 * q.2) * (-3)) q.2 := by
        simpa using ((hasDerivAt_id' q.2).const_mul (-3)).exp
      exact he.mul_const (u q.1)
    rw [partialSnd_def, ht.deriv]
    dsimp only [ψ₀]
    ring
  have hW₂_cd : ContDiffOn ℝ ⊤ W₂ Set.univ :=
    ((contDiff_const.mul contDiff_fst).add (contDiff_fst.neg.exp)).contDiffOn
  have hW₂_3 : ContDiffOn ℝ (2 + 1) W₂ Set.univ := hW₂_cd.of_le le_top
  have hu_cd : ContDiff ℝ ⊤ u :=
    (contDiff_const.sub (contDiff_const.mul contDiff_id.neg.exp)).mul
      (contDiff_id.add contDiff_id.neg.exp).neg.exp
  have hψ₀_cd : ContDiffOn ℝ ⊤ ψ₀ Set.univ :=
    ((contDiff_const.mul contDiff_snd).exp.mul (hu_cd.comp contDiff_fst)).contDiffOn
  have h1top : (1 : WithTop ℕ∞) ≤ ⊤ := le_top
  have hψ₀_sol : IsTimeDepSchrodingerSolOn Set.univ (-1 : ℝ) (prepotentialPotential W₂) ψ₀ := by
    rw [isTimeDepSchrodingerSolOn_iff]
    refine ⟨fun p hp ↦ hψ₀_cd.differentiableAt_snd isOpen_univ h1top hp,
      fun p hp ↦ hψ₀_cd.differentiableAt_fst isOpen_univ h1top hp,
      fun p _ ↦ ?_, fun p _ ↦ ?_⟩
    · rw [show (fun x ↦ partialFst ψ₀ (x, p.2)) = fun x ↦ Real.exp (-3 * p.2) * deriv u x from
        funext fun x ↦ hψ₀_fst (x, p.2)]
      exact (hasDerivAt_deriv_morseExcitedSpatial p.1).differentiableAt.const_mul
        (Real.exp (-3 * p.2))
    · have hxx : partialFst (partialFst ψ₀) p = Real.exp (-3 * p.2) * deriv (deriv u) p.1 := by
        rw [show partialFst ψ₀ = fun q ↦ Real.exp (-3 * q.2) * deriv u q.1 from
          funext hψ₀_fst, partialFst_def]
        exact deriv_const_mul_field (Real.exp (-3 * p.2))
      have hV : prepotentialPotential W₂ p =
          (2 - Real.exp (-p.1)) ^ 2 - Real.exp (-p.1) := by
        rw [prepotentialPotential_comp_fst, deriv_morsePrepotential, deriv_deriv_morsePrepotential]
      rw [hψ₀_snd, timeDepSchrodingerOp_def, hxx, hV,
        (hasDerivAt_deriv_morseExcitedSpatial p.1).deriv]
      dsimp only [ψ₀, u]
      ring
  have hP₀_eq : P₀ = fun q ↦ Real.exp (-W₂ q) * ψ₀ q := by
    ext q
    dsimp only [P₀, W₂, ψ₀, u]
    rw [morsePrepotential_def]
    have hsplit : Real.exp (-(2 * q.1 + Real.exp (-q.1))) * (Real.exp (-3 * q.2) *
          ((3 - 2 * Real.exp (-q.1)) * Real.exp (-(q.1 + Real.exp (-q.1))))) =
        Real.exp (-3 * q.2) * (3 - 2 * Real.exp (-q.1)) *
          (Real.exp (-(2 * q.1 + Real.exp (-q.1))) * Real.exp (-(q.1 + Real.exp (-q.1)))) := by
      ring
    rw [hsplit, ← Real.exp_add]
    ring_nf
  have hW₂_cd_x : ∀ (p : ℝ × ℝ), p ∈ Set.univ →
      DifferentiableAt ℝ (fun x ↦ partialFst W₂ (x, p.2)) p.1 :=
    fun p hp ↦ (hW₂_3.partialFst isOpen_univ).differentiableAt_fst isOpen_univ (by norm_num) hp
  have hP₀_sol :
      IsFokkerPlanckSolOn Set.univ (fun q ↦ -2 * deriv (morsePrepotential 2) q.1) 1 P₀ := by
    have hFPE := (isFokkerPlanckSolOn_prepotentialDrift_iff isOpen_univ
      (fun p hp ↦ hW₂_cd.differentiableAt_snd isOpen_univ h1top hp)
      (fun p hp ↦ hW₂_cd.differentiableAt_fst isOpen_univ h1top hp) hW₂_cd_x).mpr hψ₀_sol
    rw [← hP₀_eq] at hFPE
    exact hFPE.congrOn isOpen_univ
      (fun q _ ↦ by rw [prepotentialDrift_def, partialFst_comp_fst]) (fun _ _ ↦ rfl)
  refine ⟨hP₀_sol, ?_⟩
  rw [hP₀_eq]
  exact hW₂_cd.neg.exp.mul hψ₀_cd

/-- Jointly inhabited non-degenerate (`A₀ = 2 ↦ A₁ = 1 ≠ 2`) forward SUSY hierarchy witness for
the Morse FPE: starting from the non-stationary first-excited solution `P₀`, one forward step
`\label{F}` yields the strictly positive stationary ground state `3 * exp (-2 * W(x; 1))` of the
partner FPE with shifted drift `-2 * ∂_x W(x; 1)`. -/
theorem morse_forward_nonvacuity_witness :
    let a : ℤ → ℝ := fun m ↦ 2 - (m : ℝ)
    let R : ℝ → ℝ := fun A ↦ 2 * A - 1
    let P₀ : ℝ × ℝ → ℝ := fun p ↦
      Real.exp (-3 * p.2) * (3 - 2 * Real.exp (-p.1)) *
        Real.exp (-(3 * p.1 + 2 * Real.exp (-p.1)))
    IsFokkerPlanckSolOn Set.univ (fun q ↦ -2 * deriv (morsePrepotential 2) q.1) 1 P₀ ∧
      (∀ x t : ℝ,
        stationaryForwardHierarchySol morsePrepotential a R 0 P₀ 1 (x, t) =
          3 * Real.exp (-2 * morsePrepotential 1 x)) ∧
      (∀ p : ℝ × ℝ, 0 < stationaryForwardHierarchySol morsePrepotential a R 0 P₀ 1 p) ∧
      IsFokkerPlanckSolOn Set.univ (fun q ↦ -2 * deriv (morsePrepotential 1) q.1) 1
        (stationaryForwardHierarchySol morsePrepotential a R 0 P₀ 1) := by
  intro a R P₀
  obtain ⟨hP₀_sol, hP₀_cd⟩ := morse_firstExcited_isFokkerPlanckSolOn
  let u : ℝ → ℝ := fun x ↦ (3 - 2 * Real.exp (-x)) * Real.exp (-(x + Real.exp (-x)))
  let ψ₀ : ℝ × ℝ → ℝ := fun q ↦ Real.exp (-3 * q.2) * u q.1
  have hstep1 : ∀ x t : ℝ,
      stationaryForwardHierarchySol morsePrepotential a R 0 P₀ 1 (x, t) =
        3 * Real.exp (-2 * morsePrepotential 1 x) := by
    intro x t
    rw [stationaryForwardHierarchySol_succ, stationaryForwardHierarchySol_zero,
      stationaryForwardStep_def]
    have ha0 : a 0 = 2 := by dsimp only [a]; norm_num
    have ha1 : a (0 + 1) = 1 := by dsimp only [a]; norm_num
    have hR0 : R 2 = 3 := by dsimp only [R]; norm_num
    have hmul : (fun q : ℝ × ℝ ↦ Real.exp (morsePrepotential 2 q.1) * P₀ q) = ψ₀ := by
      ext q
      dsimp only [P₀, ψ₀, u]
      rw [morsePrepotential_def]
      have hcomb : Real.exp (2 * q.1 + Real.exp (-q.1)) *
            (Real.exp (-3 * q.2) * (3 - 2 * Real.exp (-q.1)) *
              Real.exp (-(3 * q.1 + 2 * Real.exp (-q.1)))) =
          Real.exp (-3 * q.2) * (3 - 2 * Real.exp (-q.1)) *
            (Real.exp (2 * q.1 + Real.exp (-q.1)) * Real.exp (-(3 * q.1 + 2 * Real.exp (-q.1)))) :=
        by ring
      rw [hcomb, ← Real.exp_add]
      ring_nf
    have hfst : partialFst ψ₀ (x, t) = Real.exp (-3 * t) * deriv u x := by
      rw [partialFst_def, show (fun y ↦ ψ₀ (y, t)) = fun y ↦ Real.exp (-3 * t) * u y from rfl,
        deriv_const_mul_field]
    have hmul_pt : Real.exp (morsePrepotential 2 x) * P₀ (x, t) = ψ₀ (x, t) :=
      congrFun hmul (x, t)
    rw [Nat.cast_zero, add_zero, ha1, ha0, hR0, hmul, hfst, hmul_pt,
      (hasDerivAt_morseExcitedSpatial x).deriv, deriv_morsePrepotential]
    dsimp only [ψ₀, u]
    have halg : (-3 + 7 * Real.exp (-x) - 2 * Real.exp (-x) ^ 2) *
          Real.exp (-(x + Real.exp (-x))) +
        (2 - Real.exp (-x)) * ((3 - 2 * Real.exp (-x)) * Real.exp (-(x + Real.exp (-x)))) =
        3 * Real.exp (-(1 * x + Real.exp (-x))) := by
      rw [one_mul]; ring
    calc Real.exp (-(1 * x + Real.exp (-x) - 3 * t)) *
          (Real.exp (-3 * t) * ((-3 + 7 * Real.exp (-x) - 2 * Real.exp (-x) ^ 2) *
            Real.exp (-(x + Real.exp (-x)))) +
            (2 - Real.exp (-x)) * (Real.exp (-3 * t) * ((3 - 2 * Real.exp (-x)) *
              Real.exp (-(x + Real.exp (-x))))))
        = Real.exp (-(1 * x + Real.exp (-x) - 3 * t)) * Real.exp (-3 * t) *
            (((-3 + 7 * Real.exp (-x) - 2 * Real.exp (-x) ^ 2) *
              Real.exp (-(x + Real.exp (-x)))) +
              (2 - Real.exp (-x)) * ((3 - 2 * Real.exp (-x)) *
                Real.exp (-(x + Real.exp (-x))))) := by ring
      _ = Real.exp (-(1 * x + Real.exp (-x) - 3 * t)) * Real.exp (-3 * t) *
            (3 * Real.exp (-(1 * x + Real.exp (-x)))) := by rw [halg]
      _ = 3 * (Real.exp (-(1 * x + Real.exp (-x) - 3 * t)) * Real.exp (-3 * t) *
            Real.exp (-(1 * x + Real.exp (-x)))) := by ring
      _ = 3 * Real.exp (-2 * (1 * x + Real.exp (-x))) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have hpos : ∀ p : ℝ × ℝ, 0 < stationaryForwardHierarchySol morsePrepotential a R 0 P₀ 1 p := by
    intro p
    rw [hstep1 p.1 p.2]
    positivity
  have hW_cd : ∀ m : ℤ, ContDiffOn ℝ ⊤ (morsePrepotential (a m)) Set.univ := fun m ↦
    ((contDiff_const.mul contDiff_id).add contDiff_id.neg.exp).contDiffOn
  have hSI : IsShapeInvariantChain Set.univ morsePrepotential a R :=
    isShapeInvariant_morse.toChain fun m ↦ by dsimp only [a]; push_cast; ring
  have hP₀_sol' : IsFokkerPlanckSolOn Set.univ
      (fun q ↦ -2 * deriv (morsePrepotential (a 0)) q.1) 1 P₀ := by
    rwa [show a 0 = 2 from by dsimp only [a]; norm_num]
  have hP₁_sol := isFokkerPlanckSolOn_stationaryForwardHierarchySol_top isOpen_univ
    (fun _ _ ↦ Set.mem_univ _) hP₀_cd hW_cd hSI hP₀_sol' 1
  have ha1' : a (0 + ((1 : ℕ) : ℤ)) = 1 := by dsimp only [a]; norm_num
  rw [ha1'] at hP₁_sol
  exact ⟨hP₀_sol, hstep1, hpos, hP₁_sol⟩

/-- 3D radial oscillator prepotential `W(x; w, ℓ) = (1 / 2) * w * x^2 - (ℓ + 1) * log x` on
`x > 0`. -/
noncomputable def radialOscPrepotential (w ℓ x : ℝ) : ℝ :=
  1 / 2 * w * x ^ 2 - (ℓ + 1) * Real.log x

/-- Definitional unfolding of `radialOscPrepotential`. -/
theorem radialOscPrepotential_def (w ℓ x : ℝ) :
    radialOscPrepotential w ℓ x = 1 / 2 * w * x ^ 2 - (ℓ + 1) * Real.log x := by rfl

/-- Pointwise evaluation formula for `radialOscPrepotential`. -/
@[simp, grind =]
theorem radialOscPrepotential_apply (w ℓ x : ℝ) :
    radialOscPrepotential w ℓ x = 1 / 2 * w * x ^ 2 - (ℓ + 1) * Real.log x := by rfl

private lemma hasDerivAt_radialOscPrepotential (w ℓ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (radialOscPrepotential w ℓ) (w * x - (ℓ + 1) / x) x := by
  have h1 : HasDerivAt (fun y ↦ 1 / 2 * w * y ^ 2) (w * x) x :=
    (((hasDerivAt_pow 2 x).const_mul (1 / 2 * w)).congr_deriv (by ring))
  have h2 : HasDerivAt (fun y ↦ (ℓ + 1) * Real.log y) ((ℓ + 1) / x) x :=
    ((Real.hasDerivAt_log hx).const_mul (ℓ + 1)).congr_deriv (by ring)
  exact ((h1.fun_sub h2).congr_deriv (by ring)).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ radialOscPrepotential_def w ℓ y)

private lemma deriv_radialOscPrepotential (w ℓ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    deriv (radialOscPrepotential w ℓ) x = w * x - (ℓ + 1) / x :=
  (hasDerivAt_radialOscPrepotential w ℓ hx).deriv

private lemma deriv_deriv_radialOscPrepotential (w ℓ : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (deriv (radialOscPrepotential w ℓ)) x = w + (ℓ + 1) / x ^ 2 := by
  have hev : deriv (radialOscPrepotential w ℓ) =ᶠ[𝓝 x] fun y ↦ w * y - (ℓ + 1) / y :=
    Eventually.mono (isOpen_Ioi.mem_nhds hx) fun y hy ↦
      deriv_radialOscPrepotential w ℓ (ne_of_gt hy)
  rw [hev.deriv_eq]
  have h1 : HasDerivAt (fun y ↦ w * y) w x := by
    simpa using (hasDerivAt_id' x).const_mul w
  have h2 : HasDerivAt (fun y ↦ (ℓ + 1) / y) (-((ℓ + 1) / x ^ 2)) x := by
    have hinv : HasDerivAt (fun y ↦ (ℓ + 1) * y⁻¹) ((ℓ + 1) * (-(x ^ 2)⁻¹)) x :=
      (hasDerivAt_inv hx.ne').const_mul (ℓ + 1)
    exact (hinv.congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (div_eq_mul_inv (ℓ + 1) y).symm)
  exact ((h1.fun_sub h2).congr_deriv (by ring)).deriv

/-- The 3D radial oscillator prepotential satisfies stationary shape invariance (`\label{SI}`) on
`Set.Ioi 0` with non-degenerate angular-momentum shift `ℓ ↦ ℓ + 1` and remainder `4 * w`. -/
theorem isShapeInvariant_radialOsc (w : ℝ) :
    IsShapeInvariant (Set.Ioi 0) (radialOscPrepotential w) (fun ℓ ↦ ℓ + 1) (fun _ ↦ 4 * w) := by
  intro ℓ x hx
  have hx0 : x ≠ 0 := ne_of_gt hx
  rw [deriv_radialOscPrepotential w ℓ hx0, deriv_deriv_radialOscPrepotential w ℓ hx,
    deriv_radialOscPrepotential w (ℓ + 1) hx0, deriv_deriv_radialOscPrepotential w (ℓ + 1) hx]
  field_simp
  ring

/-- Time-dependent 3D radial oscillator with differentiable frequency `w : ℝ → ℝ` and constant
integer angular-momentum shifts `ℓ m t := (w t, ℓ₀ + m)` satisfies both `\label{W0}` and
`\label{SI-t}` on `Set.Ioi 0 ×ˢ Set.univ`. -/
theorem isPrepotentialTimeDerivInvOn_radialOscTD {w : ℝ → ℝ}
    (hw : ∀ t : ℝ, DifferentiableAt ℝ w t) (ℓ₀ : ℝ) :
    let ℓ : ℤ → ℝ → ℝ × ℝ := fun m t ↦ (w t, ℓ₀ + (m : ℝ))
    IsPrepotentialTimeDerivInvOn (Set.Ioi 0 ×ˢ Set.univ)
        (fun p : ℝ × ℝ ↦ radialOscPrepotential p.1 p.2) ℓ ∧
      IsShapeInvariantTD (Set.Ioi 0 ×ˢ Set.univ)
        (fun p : ℝ × ℝ ↦ radialOscPrepotential p.1 p.2) ℓ (fun p ↦ 4 * p.1) := by
  intro ℓ
  have hSI : IsShapeInvariant (Set.Ioi 0)
      (fun p : ℝ × ℝ ↦ radialOscPrepotential p.1 p.2)
      (fun p : ℝ × ℝ ↦ (p.1, p.2 + 1)) (fun p : ℝ × ℝ ↦ 4 * p.1) := fun p x hx ↦
    isShapeInvariant_radialOsc p.1 p.2 x hx
  have htd : IsShapeInvariantTD (Set.Ioi 0 ×ˢ Set.univ)
      (fun p : ℝ × ℝ ↦ radialOscPrepotential p.1 p.2) ℓ (fun p ↦ 4 * p.1) :=
    hSI.toTD (Ω := Set.Ioi 0 ×ˢ Set.univ) (fun p hp ↦ hp.1)
      fun m p _ ↦ by dsimp only [ℓ]; ext <;> [rfl; (push_cast; ring)]
  refine ⟨isPrepotentialTimeDerivInvOn_of_diff_const (isOpen_Ioi.prod isOpen_univ) ?_ ?_, htd⟩
  · intro m p _
    have h1 := ((differentiableAt_const (1 / 2 : ℝ)).mul (hw p.2)).mul
      (differentiableAt_const (p.1 ^ 2))
    exact h1.sub (differentiableAt_const (((ℓ₀ + (m : ℝ)) + 1) * Real.log p.1))
  · intro m x t₁ t₂ _ _
    dsimp only [ℓ]
    rw [radialOscPrepotential_def, radialOscPrepotential_def,
      radialOscPrepotential_def, radialOscPrepotential_def]
    push_cast
    ring

end Witnesses

end Papers.arxiv_2109_03854

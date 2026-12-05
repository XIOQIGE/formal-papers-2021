module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Cieliebak, Urs Frauenfelder, Martin
   Schwingenheuer, "On Langmuir's periodic orbit", arXiv:2108.13762,
   https://arxiv.org/abs/2108.13762, DOI: https://doi.org/10.1007/s00013-022-01709-1. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_13762.Symmetry
public import TauCeti.Geometry.Manifold.Flow.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Dynamics, Maximal Flow, Symmetries, and Horizontal Stopping for the Langmuir Problem

Formalization of Subsections 2.2--2.5 and 3.2 (STEP 1, well-definedness of `t_h`) of
Cieliebak--Frauenfelder--Schwingenheuer, *On Langmuir's periodic orbit* (`arXiv:2108.13762`).

## Main declarations

* `Langmuir.langmuirInit`, `Langmuir.langmuirInit_mem_domain`, `Langmuir.hamiltonian_langmuirInit`,
  `Langmuir.contDiffAt_langmuirInit`, `Langmuir.contDiffOn_langmuirInit_neg_one`,
  `Langmuir.IsLangmuirSolOn`, `Langmuir.hamiltonian_const_of_isLangmuirSolOn`,
  `Langmuir.mem_hillRegion_of_isLangmuirSolOn`, `Langmuir.IsLangmuirSolOn.heliumLift`,
  `Langmuir.IsLangmuirOrbit`
* `Langmuir.reversePhase`, `Langmuir.IsLangmuirSolOn.reverse`, `Langmuir.reflectXPhase`,
  `Langmuir.IsLangmuirSolOn.reflectX`, `Langmuir.scaleSol`, `Langmuir.IsLangmuirSolOn.scale`,
  `Langmuir.IsLangmuirOrbit.scale`
* `Langmuir.domainOpen`, `Langmuir.domainField`, `Langmuir.contMDiff_domainField`,
  `Langmuir.flowInterval`, `Langmuir.flowDomain`, `Langmuir.langmuirFlow`,
  `Langmuir.isOpen_flowDomain`, `Langmuir.contMDiffOn_langmuirFlow`,
  `Langmuir.contDiffOn_langmuirFlow`, `Langmuir.isLangmuirSolOn_langmuirFlow`,
  `Langmuir.flowInterval_isOpen`, `Langmuir.flowInterval_ordConnected`, `Langmuir.langmuirFlow_add`,
  `Langmuir.eqOn_langmuirFlow_Ioo`, `Langmuir.eqOn_langmuirFlow_Ico`,
  `Langmuir.eqOn_langmuirFlow_Icc`, `Langmuir.eqOn_langmuirFlow_Ici`,
  `Langmuir.eventually_langmuirFlow_notMem_nhdsLT`,
  `Langmuir.Ici_subset_flowInterval_of_isCompact_of_mapsTo`,
  `Langmuir.flowInterval_eq_univ_of_isCompact_of_mapsTo`,
  `Langmuir.langmuirFlow_neg_reversePhase_reflectX`, `Langmuir.bddAbove_flowInterval_yAxis`,
  `Langmuir.momY_langmuirFlow_yAxis_neg`, `Langmuir.tendsto_posY_langmuirFlow_yAxis_nhdsLT`
* `Langmuir.wronskian_zero_of_accel_le`, `Langmuir.gammaNegOne`, `Langmuir.tMaxNegOne`,
  `Langmuir.exists_first_zero_dotX_neg_one`

## Source correspondence

* Section 2, Subsection 2.2 (lines 439--440): `Langmuir.bddAbove_flowInterval_yAxis`,
  `Langmuir.momY_langmuirFlow_yAxis_neg`, `Langmuir.tendsto_posY_langmuirFlow_yAxis_nhdsLT`
* Section 2, Subsection 2.3 (Scaling invariance): `Langmuir.scaleSol`,
  `Langmuir.IsLangmuirSolOn.scale`, `Langmuir.IsLangmuirOrbit.scale`
* Section 2, Subsection 2.5 (Langmuir orbits, lines 486--523): `Langmuir.langmuirInit`,
  `Langmuir.IsLangmuirSolOn`, `Langmuir.IsLangmuirOrbit`, `Langmuir.reversePhase`,
  `Langmuir.reflectXPhase`, `Langmuir.langmuirFlow_neg_reversePhase_reflectX`
* Section 3, Subsection 3.2 (lines 759--783): `Langmuir.wronskian_zero_of_accel_le`,
  `Langmuir.gammaNegOne`, `Langmuir.tMaxNegOne`, `Langmuir.exists_first_zero_dotX_neg_one`

## Formalization notes

None.
-/

@[expose] public section

open Filter Manifold Set Topology
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2108_13762

namespace Langmuir

/-! ### 1. Initial Data, Solutions, and Langmuir Orbits -/

private theorem posX_eq_fst_zero (z : Phase) : posX z = z.1 0 := rfl
private theorem posY_eq_fst_one (z : Phase) : posY z = z.1 1 := rfl
private theorem momX_eq_snd_zero (z : Phase) : momX z = z.2 0 := rfl
private theorem momY_eq_snd_one (z : Phase) : momY z = z.2 1 := rfl

private theorem contDiffAt_mkPlane {f g : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ ∞ f t)
    (hg : ContDiffAt ℝ ∞ g t) : ContDiffAt ℝ ∞ (fun r ↦ mkPlane (f r) (g r)) t := by
  have heq : (fun r ↦ mkPlane (f r) (g r)) = fun r ↦ f r • mkPlane 1 0 + g r • mkPlane 0 1 := by
    funext r; apply plane_ext <;> simp [mkPlane_apply_zero, mkPlane_apply_one]
  rw [heq]; exact (hf.smul contDiffAt_const).add (hg.smul contDiffAt_const)

/-- Initial state `(0, h, √(7/(2h) + E), 0)` for the Langmuir problem at energy `E` and height
`h`. -/
noncomputable def langmuirInit (E h : ℝ) : Phase := mkPhase 0 h √(7 / (2 * h) + E) 0

theorem langmuirInit_def (E h : ℝ) : langmuirInit E h = mkPhase 0 h √(7 / (2 * h) + E) 0 := rfl
@[simp] theorem posX_langmuirInit (E h : ℝ) : posX (langmuirInit E h) = 0 := rfl
@[simp] theorem posY_langmuirInit (E h : ℝ) : posY (langmuirInit E h) = h := rfl
@[simp] theorem momX_langmuirInit (E h : ℝ) : momX (langmuirInit E h) = √(7 / (2 * h) + E) := rfl
@[simp] theorem momY_langmuirInit (E h : ℝ) : momY (langmuirInit E h) = 0 := rfl

/-- At `E = -1` and `h = 7/2`, `langmuirInit (-1) (7/2) = mkPhase 0 (7/2) 0 0`. -/
theorem langmuirInit_neg_one_seven_halves :
    langmuirInit (-1) (7 / 2) = mkPhase 0 (7 / 2) 0 0 := by apply phase_ext <;> simp; norm_num

/-- For `h > 0`, `langmuirInit E h` lies in `{y > 0}`. -/
theorem langmuirInit_mem_domain {E h : ℝ} (hh : 0 < h) : langmuirInit E h ∈ domain :=
  mem_domain_iff.mpr (by simpa using hh)

/-- The Langmuir Hamiltonian evaluates to `E` at `langmuirInit E h` (`h > 0`, `7/(2h) + E ≥ 0`). -/
theorem hamiltonian_langmuirInit {E h : ℝ} (hh : 0 < h) (hE : 0 ≤ 7 / (2 * h) + E) :
    hamiltonian (langmuirInit E h) = E := by
  rw [hamiltonian_def, potential_def, langmuirInit_def,
    show (mkPhase 0 h √(7 / (2 * h) + E) 0).1 = mkPlane 0 h from rfl,
    show (mkPhase 0 h √(7 / (2 * h) + E) 0).2 = mkPlane √(7 / (2 * h) + E) 0 from rfl,
    plane_norm_sq, plane_norm_eq]
  simp only [mkPlane_apply_zero, mkPlane_apply_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, zero_add, Real.sq_sqrt hE, Real.sqrt_sq hh.le]
  field_simp [hh.ne']; ring

/-- `h ↦ langmuirInit E h` is `C^∞` at any `h > 0` with `7 / (2h) + E > 0`. -/
theorem contDiffAt_langmuirInit {E h : ℝ} (hh : 0 < h) (hE : 0 < 7 / (2 * h) + E) :
    ContDiffAt ℝ ∞ (langmuirInit E) h :=
  (contDiffAt_mkPlane contDiffAt_const contDiffAt_id).prodMk (contDiffAt_mkPlane
    (((contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id) (by positivity)).add
      contDiffAt_const).sqrt hE.ne') contDiffAt_const)

/-- At `E = -1`, `h ↦ langmuirInit (-1) h` is `C^∞` on `(0, 7/2)`. -/
theorem contDiffOn_langmuirInit_neg_one : ContDiffOn ℝ ∞ (langmuirInit (-1)) (Ioo 0 (7 / 2)) :=
  fun h hh ↦ (contDiffAt_langmuirInit hh.1 (by
    have h1 : 1 < 7 / (2 * h) := by rw [lt_div_iff₀ (by linarith [hh.1])]; linarith [hh.2]
    linarith)).contDiffWithinAt

/-- A curve `γ : ℝ → Phase` is a Langmuir solution on `s` if it stays in `domain = {y > 0}` on
`s` and satisfies `γ'(t) = vectorField (γ t)` within `s` at every `t ∈ s`. -/
def IsLangmuirSolOn (s : Set ℝ) (γ : ℝ → Phase) : Prop :=
  ∀ t ∈ s, γ t ∈ domain ∧ HasDerivWithinAt γ (vectorField (γ t)) s t

theorem isLangmuirSolOn_iff {s : Set ℝ} {γ : ℝ → Phase} : IsLangmuirSolOn s γ ↔
    ∀ t ∈ s, γ t ∈ domain ∧ HasDerivWithinAt γ (vectorField (γ t)) s t := Iff.rfl

namespace IsLangmuirSolOn

theorem mem_domain {s : Set ℝ} {γ : ℝ → Phase} (hγ : IsLangmuirSolOn s γ) {t : ℝ} (ht : t ∈ s) :
    γ t ∈ domain := (hγ t ht).1
theorem posY_pos {s : Set ℝ} {γ : ℝ → Phase} (hγ : IsLangmuirSolOn s γ) {t : ℝ} (ht : t ∈ s) :
    0 < posY (γ t) := mem_domain_iff.mp (hγ.mem_domain ht)
theorem hasDerivWithinAt {s : Set ℝ} {γ : ℝ → Phase} (hγ : IsLangmuirSolOn s γ) {t : ℝ}
    (ht : t ∈ s) : HasDerivWithinAt γ (vectorField (γ t)) s t := (hγ t ht).2
theorem continuousOn {s : Set ℝ} {γ : ℝ → Phase} (hγ : IsLangmuirSolOn s γ) : ContinuousOn γ s :=
  fun _ ht ↦ (hγ.hasDerivWithinAt ht).continuousWithinAt
theorem mono {s u : Set ℝ} {γ : ℝ → Phase} (hγ : IsLangmuirSolOn s γ) (hus : u ⊆ s) :
    IsLangmuirSolOn u γ :=
  fun _ ht ↦ ⟨hγ.mem_domain (hus ht), (hγ.hasDerivWithinAt (hus ht)).mono hus⟩
theorem congr {s : Set ℝ} {γ δ : ℝ → Phase} (hγ : IsLangmuirSolOn s γ) (h : EqOn δ γ s) :
    IsLangmuirSolOn s δ := fun t ht ↦ ⟨(h ht).symm ▸ hγ.mem_domain ht,
  by rw [h ht]; exact (hγ.hasDerivWithinAt ht).congr h (h ht)⟩
theorem comp_add {s : Set ℝ} {γ : ℝ → Phase} (hγ : IsLangmuirSolOn s γ) (c : ℝ) :
    IsLangmuirSolOn ((· + c) ⁻¹' s) (γ ∘ (· + c)) := fun t ht ↦ ⟨hγ.mem_domain ht, by
  simpa only [Function.comp_apply, one_smul] using (hγ.hasDerivWithinAt ht).scomp t
    ((hasDerivAt_id' t).add_const c).hasDerivWithinAt (mapsTo_preimage _ _)⟩

/-- Position `x`-derivative along a Langmuir solution: `x'(t) = 2 pₓ(t)`. -/
theorem hasDerivWithinAt_posX {s : Set ℝ} {γ : ℝ → Phase} (hγ : IsLangmuirSolOn s γ) {t : ℝ}
    (ht : t ∈ s) : HasDerivWithinAt (fun r ↦ posX (γ r)) (2 * momX (γ t)) s t := by
  simpa only [Function.comp_def, posXCLM_apply, posX_vectorField] using
    posXCLM.hasFDerivAt.comp_hasDerivWithinAt t (hγ.hasDerivWithinAt ht)
/-- Position `y`-derivative along a Langmuir solution: `y'(t) = 2 p_y(t)`. -/
theorem hasDerivWithinAt_posY {s : Set ℝ} {γ : ℝ → Phase} (hγ : IsLangmuirSolOn s γ) {t : ℝ}
    (ht : t ∈ s) : HasDerivWithinAt (fun r ↦ posY (γ r)) (2 * momY (γ t)) s t := by
  simpa only [Function.comp_def, posYCLM_apply, posY_vectorField] using
    posYCLM.hasFDerivAt.comp_hasDerivWithinAt t (hγ.hasDerivWithinAt ht)
/-- Momentum `x`-derivative along a Langmuir solution: `pₓ'(t) = -4x(t) / ‖q(t)‖³`. -/
theorem hasDerivWithinAt_momX {s : Set ℝ} {γ : ℝ → Phase} (hγ : IsLangmuirSolOn s γ) {t : ℝ}
    (ht : t ∈ s) : HasDerivWithinAt (fun r ↦ momX (γ r)) (-(4 * posX (γ t)) / ‖(γ t).1‖ ^ 3)
      s t := by
  simpa only [Function.comp_def, momXCLM_apply, momX_vectorField] using
    momXCLM.hasFDerivAt.comp_hasDerivWithinAt t (hγ.hasDerivWithinAt ht)
/-- Momentum `y`-derivative along a Langmuir solution:
`p_y'(t) = -4y(t) / ‖q(t)‖³ + 1 / (2 y(t)²)`. -/
theorem hasDerivWithinAt_momY {s : Set ℝ} {γ : ℝ → Phase} (hγ : IsLangmuirSolOn s γ) {t : ℝ}
    (ht : t ∈ s) : HasDerivWithinAt (fun r ↦ momY (γ r))
      (-(4 * posY (γ t)) / ‖(γ t).1‖ ^ 3 + 1 / (2 * posY (γ t) ^ 2)) s t := by
  simpa only [Function.comp_def, momYCLM_apply, momY_vectorField] using
    momYCLM.hasFDerivAt.comp_hasDerivWithinAt t (hγ.hasDerivWithinAt ht)
/-- Unrestricted derivative when `s ∈ 𝓝 t`. -/
theorem hasDerivAt_of_mem_nhds {s : Set ℝ} {γ : ℝ → Phase} (hγ : IsLangmuirSolOn s γ) {t : ℝ}
    (hs : s ∈ 𝓝 t) : HasDerivAt γ (vectorField (γ t)) t :=
  (hγ.hasDerivWithinAt (mem_of_mem_nhds hs)).hasDerivAt hs
/-- Unrestricted derivative on an open parameter set. -/
theorem hasDerivAt_of_isOpen {s : Set ℝ} {γ : ℝ → Phase} (hγ : IsLangmuirSolOn s γ)
    (hs : IsOpen s) {t : ℝ} (ht : t ∈ s) : HasDerivAt γ (vectorField (γ t)) t :=
  hγ.hasDerivAt_of_mem_nhds (hs.mem_nhds ht)
/-- Second-order `x`-equation along a Langmuir solution: `(2 pₓ)'(t) = accelX (q(t))`. -/
theorem hasDerivWithinAt_two_mul_momX {s : Set ℝ} {γ : ℝ → Phase} (hγ : IsLangmuirSolOn s γ)
    {t : ℝ} (ht : t ∈ s) : HasDerivWithinAt (fun r ↦ 2 * momX (γ r)) (accelX (γ t).1) s t := by
  simpa only [← momX_vectorField, two_mul_momX_vectorField] using
    (hγ.hasDerivWithinAt_momX ht).const_mul 2
/-- Second-order `y`-equation along a Langmuir solution: `(2 p_y)'(t) = accelY (q(t))`. -/
theorem hasDerivWithinAt_two_mul_momY {s : Set ℝ} {γ : ℝ → Phase} (hγ : IsLangmuirSolOn s γ)
    {t : ℝ} (ht : t ∈ s) : HasDerivWithinAt (fun r ↦ 2 * momY (γ r)) (accelY (γ t).1) s t := by
  simpa only [← momY_vectorField, two_mul_momY_vectorField] using
    (hγ.hasDerivWithinAt_momY ht).const_mul 2
/-- Second-order `x`-equation written via `derivWithin` on a `UniqueDiffOn` parameter set. -/
theorem hasDerivWithinAt_derivWithin_posX {s : Set ℝ} {γ : ℝ → Phase} (hγ : IsLangmuirSolOn s γ)
    (hs : UniqueDiffOn ℝ s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (derivWithin (fun r ↦ posX (γ r)) s) (accelX (γ t).1) s t :=
  (hγ.hasDerivWithinAt_two_mul_momX ht).congr (fun _ hr ↦ (hγ.hasDerivWithinAt_posX hr).derivWithin
    (hs _ hr)) ((hγ.hasDerivWithinAt_posX ht).derivWithin (hs _ ht))
/-- Second-order `y`-equation written via `derivWithin` on a `UniqueDiffOn` parameter set. -/
theorem hasDerivWithinAt_derivWithin_posY {s : Set ℝ} {γ : ℝ → Phase} (hγ : IsLangmuirSolOn s γ)
    (hs : UniqueDiffOn ℝ s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (derivWithin (fun r ↦ posY (γ r)) s) (accelY (γ t).1) s t :=
  (hγ.hasDerivWithinAt_two_mul_momY ht).congr (fun _ hr ↦ (hγ.hasDerivWithinAt_posY hr).derivWithin
    (hs _ hr)) ((hγ.hasDerivWithinAt_posY ht).derivWithin (hs _ ht))
/-- Unrestricted second-order `x`-equation when `s ∈ 𝓝 t`. -/
theorem hasDerivAt_two_mul_momX {s : Set ℝ} {γ : ℝ → Phase} (hγ : IsLangmuirSolOn s γ) {t : ℝ}
    (hs : s ∈ 𝓝 t) : HasDerivAt (fun r ↦ 2 * momX (γ r)) (accelX (γ t).1) t :=
  (hγ.hasDerivWithinAt_two_mul_momX (mem_of_mem_nhds hs)).hasDerivAt hs
/-- Unrestricted second-order `y`-equation when `s ∈ 𝓝 t`. -/
theorem hasDerivAt_two_mul_momY {s : Set ℝ} {γ : ℝ → Phase} (hγ : IsLangmuirSolOn s γ) {t : ℝ}
    (hs : s ∈ 𝓝 t) : HasDerivAt (fun r ↦ 2 * momY (γ r)) (accelY (γ t).1) t :=
  (hγ.hasDerivWithinAt_two_mul_momY (mem_of_mem_nhds hs)).hasDerivAt hs

end IsLangmuirSolOn

/-- Energy is conserved along any Langmuir solution defined on a convex set of times. -/
theorem hamiltonian_eq_of_isLangmuirSolOn {s : Set ℝ} {γ : ℝ → Phase} (hγ : IsLangmuirSolOn s γ)
    (hs : Convex ℝ s) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    hamiltonian (γ t) = hamiltonian (γ t₀) := by
  have hderiv : ∀ u ∈ s, HasDerivWithinAt (fun r ↦ hamiltonian (γ r)) 0 s u := fun u hu ↦ by
    have hfd := hasFDerivAt_hamiltonian (hγ.mem_domain hu)
    have hsym := langmuirSymplectic_vectorField (hγ.mem_domain hu) (vectorField (γ u))
    rw [langmuirSymplectic_apply, real_inner_comm, sub_self] at hsym
    simpa only [Function.comp_def, ← DFunLike.congr_fun hfd.fderiv (vectorField (γ u)),
      show fderiv ℝ hamiltonian (γ u) (vectorField (γ u)) = 0 by linarith] using
      hfd.comp_hasDerivWithinAt u (hγ.hasDerivWithinAt hu)
  simpa [sub_eq_zero] using hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ ↦ (0 : ℝ)) (C := 0) hderiv (fun _ _ ↦ by simp) ht₀ ht

/-- Energy along a Langmuir solution on a convex set containing `0` equals its value at `0`. -/
theorem hamiltonian_const_of_isLangmuirSolOn {s : Set ℝ} {γ : ℝ → Phase}
    (hγ : IsLangmuirSolOn s γ) (hs : Convex ℝ s) (h0 : 0 ∈ s) {t : ℝ} (ht : t ∈ s) :
    hamiltonian (γ t) = hamiltonian (γ 0) := hamiltonian_eq_of_isLangmuirSolOn hγ hs h0 ht

/-- Any point in `domain` with `hamiltonian z ≤ E` projects into Hill's region `hillRegion E`. -/
theorem mem_hillRegion_of_hamiltonian_le {E : ℝ} {z : Phase} (hz : z ∈ domain)
    (hE : hamiltonian z ≤ E) : z.1 ∈ hillRegion E := by
  rw [mem_hillRegion_iff, hamiltonian_def] at *; exact ⟨hz, by linarith [sq_nonneg ‖z.2‖]⟩

/-- Along a Langmuir solution on a convex set containing `0` with initial energy `E`, the
configuration projection stays in Hill's region `hillRegion E`. -/
theorem mem_hillRegion_of_isLangmuirSolOn {s : Set ℝ} {γ : ℝ → Phase} {E : ℝ}
    (hγ : IsLangmuirSolOn s γ) (hs : Convex ℝ s) (h0 : 0 ∈ s) (hE : hamiltonian (γ 0) = E)
    {t : ℝ} (ht : t ∈ s) : (γ t).1 ∈ hillRegion E :=
  mem_hillRegion_of_hamiltonian_le (hγ.mem_domain ht)
    ((hamiltonian_const_of_isLangmuirSolOn hγ hs h0 ht).trans hE).le

/-- Lifting a reduced Langmuir solution `γ` via `t ↦ embedPhase (γ (t / 2))` solves the
8-dimensional helium Hamiltonian ODE inside `heliumDomain ∩ Fix(τ)`. -/
theorem IsLangmuirSolOn.heliumLift {s u : Set ℝ} {γ : ℝ → Phase} (hγ : IsLangmuirSolOn s γ)
    (hu : MapsTo (fun r : ℝ ↦ r / 2) u s) {t : ℝ} (ht : t ∈ u) :
    embedPhase (γ (t / 2)) ∈ heliumDomain ∧ embedPhase (γ (t / 2)) ∈ tauFixedSubspace ∧
      HasDerivWithinAt (fun r ↦ embedPhase (γ (r / 2)))
        (heliumVectorField (embedPhase (γ (t / 2)))) u t := by
  refine ⟨embedPhase_mem_heliumDomain_iff.mpr (hγ.posY_pos (hu ht)).ne',
    embedPhase_mem_tauFixedSubspace _, ?_⟩
  have hhalf : HasDerivWithinAt (fun r : ℝ ↦ r / 2) (1 / 2) u t := by
    simpa only [one_div] using ((hasDerivAt_id' t).div_const 2).hasDerivWithinAt
  have hlin := embedPhase.hasFDerivAt.comp_hasDerivWithinAt t
    ((hγ.hasDerivWithinAt (hu ht)).scomp t hhalf hu)
  rwa [map_smul, ← heliumX_H_embedPhase (hγ.mem_domain (hu ht))] at hlin

/-- A Langmuir orbit of energy `E ≤ 0` is a Langmuir solution on `[0, T]` (`T > 0`) starting at
`langmuirInit E h` whose momentum vanishes at time `T`. -/
def IsLangmuirOrbit (E : ℝ) (γ : ℝ → Phase) : Prop :=
  E ≤ 0 ∧ ∃ h > 0, 0 ≤ 7 / (2 * h) + E ∧ ∃ T > 0,
    IsLangmuirSolOn (Icc 0 T) γ ∧ γ 0 = langmuirInit E h ∧ (γ T).2 = 0

theorem isLangmuirOrbit_iff {E : ℝ} {γ : ℝ → Phase} : IsLangmuirOrbit E γ ↔
    E ≤ 0 ∧ ∃ h > 0, 0 ≤ 7 / (2 * h) + E ∧ ∃ T > 0,
      IsLangmuirSolOn (Icc 0 T) γ ∧ γ 0 = langmuirInit E h ∧ (γ T).2 = 0 := Iff.rfl

/-! ### 2. Discrete and Scaling Symmetries -/

/-- Time-reversal involution `(q, p) ↦ (q, -p)` on reduced Langmuir phase space. -/
noncomputable def reversePhase : Phase ≃ₗ[ℝ] Phase where
  toFun z := (z.1, -z.2)
  invFun z := (z.1, -z.2)
  left_inv _ := by simp
  right_inv _ := by simp
  map_add' _ _ := by apply Prod.ext <;> simp [add_comm]
  map_smul' _ _ := by apply Prod.ext <;> simp

theorem reversePhase_apply (z : Phase) : reversePhase z = (z.1, -z.2) := rfl
@[simp] theorem reversePhase_symm : reversePhase.symm = reversePhase := rfl
@[simp] theorem reversePhase_reversePhase (z : Phase) : reversePhase (reversePhase z) = z := by
  simp [reversePhase_apply]
@[simp] theorem posX_reversePhase (z : Phase) : posX (reversePhase z) = posX z := rfl
@[simp] theorem posY_reversePhase (z : Phase) : posY (reversePhase z) = posY z := rfl
@[simp] theorem momX_reversePhase (z : Phase) : momX (reversePhase z) = -momX z := rfl
@[simp] theorem momY_reversePhase (z : Phase) : momY (reversePhase z) = -momY z := rfl
theorem reversePhase_mem_domain_iff {z : Phase} : reversePhase z ∈ domain ↔ z ∈ domain := by
  simp [mem_domain_iff]
@[simp] theorem hamiltonian_reversePhase (z : Phase) :
    hamiltonian (reversePhase z) = hamiltonian z := by simp [hamiltonian_def, reversePhase_apply]

/-- Time reversal anti-commutes with `vectorField`:
`X_H(reversePhase z) = -reversePhase (X_H(z))`. -/
theorem vectorField_reversePhase (z : Phase) :
    vectorField (reversePhase z) = -reversePhase (vectorField z) := by
  have hfst : (reversePhase z).1 = z.1 := by rw [reversePhase_apply]
  apply phase_ext
  · rw [posX_vectorField, momX_reversePhase, ← posXCLM_apply, map_neg, posXCLM_apply,
      posX_reversePhase, posX_vectorField]; ring
  · rw [posY_vectorField, momY_reversePhase, ← posYCLM_apply, map_neg, posYCLM_apply,
      posY_reversePhase, posY_vectorField]; ring
  · rw [momX_vectorField, posX_reversePhase, hfst, ← momXCLM_apply, map_neg, momXCLM_apply,
      momX_reversePhase, momX_vectorField, neg_neg]
  · rw [momY_vectorField, posY_reversePhase, hfst, ← momYCLM_apply, map_neg, momYCLM_apply,
      momY_reversePhase, momY_vectorField, neg_neg]

/-- Time reversal carries a Langmuir solution `γ` on `s` to `t ↦ reversePhase (γ (t₀ - t))`. -/
theorem IsLangmuirSolOn.reverse {s : Set ℝ} {γ : ℝ → Phase} (hγ : IsLangmuirSolOn s γ)
    (t₀ : ℝ) :
    IsLangmuirSolOn ((fun t : ℝ ↦ t₀ - t) ⁻¹' s) (fun t ↦ reversePhase (γ (t₀ - t))) := fun t ht ↦
  ⟨reversePhase_mem_domain_iff.mpr (hγ.mem_domain ht), by
    simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe,
      map_smul, neg_one_smul, map_neg, ← vectorField_reversePhase] using
      reversePhase.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
        ((hγ.hasDerivWithinAt ht).scomp t ((hasDerivAt_id' t).const_sub t₀).hasDerivWithinAt
          (mapsTo_preimage _ _))⟩

/-- Horizontal reflection `(x, y, px, py) ↦ (-x, y, -px, py)` on reduced Langmuir phase space. -/
noncomputable def reflectXPhase : Phase ≃ₗ[ℝ] Phase where
  toFun z := mkPhase (-posX z) (posY z) (-momX z) (momY z)
  invFun z := mkPhase (-posX z) (posY z) (-momX z) (momY z)
  left_inv _ := by apply phase_ext <;> simp
  right_inv _ := by apply phase_ext <;> simp
  map_add' _ _ := by
    apply phase_ext
    · rw [posX_mkPhase]; simp_rw [← posXCLM_apply, map_add, posXCLM_apply, posX_mkPhase]; ring
    · rw [posY_mkPhase]; simp_rw [← posYCLM_apply, map_add, posYCLM_apply, posY_mkPhase]
    · rw [momX_mkPhase]; simp_rw [← momXCLM_apply, map_add, momXCLM_apply, momX_mkPhase]; ring
    · rw [momY_mkPhase]; simp_rw [← momYCLM_apply, map_add, momYCLM_apply, momY_mkPhase]
  map_smul' _ _ := by
    apply phase_ext
    · simp only [posX_mkPhase, RingHom.id_apply]
      simp_rw [← posXCLM_apply, map_smul, posXCLM_apply, posX_mkPhase, smul_eq_mul]; ring
    · rw [posY_mkPhase]; simp_rw [← posYCLM_apply, map_smul, posYCLM_apply, posY_mkPhase]; rfl
    · simp only [momX_mkPhase, RingHom.id_apply]
      simp_rw [← momXCLM_apply, map_smul, momXCLM_apply, momX_mkPhase, smul_eq_mul]; ring
    · rw [momY_mkPhase]; simp_rw [← momYCLM_apply, map_smul, momYCLM_apply, momY_mkPhase]; rfl

theorem reflectXPhase_apply (z : Phase) :
    reflectXPhase z = mkPhase (-posX z) (posY z) (-momX z) (momY z) := rfl
@[simp] theorem reflectXPhase_symm : reflectXPhase.symm = reflectXPhase := rfl
@[simp] theorem reflectXPhase_reflectXPhase (z : Phase) :
    reflectXPhase (reflectXPhase z) = z := by apply phase_ext <;> simp [reflectXPhase_apply]
@[simp] theorem posX_reflectXPhase (z : Phase) : posX (reflectXPhase z) = -posX z := rfl
@[simp] theorem posY_reflectXPhase (z : Phase) : posY (reflectXPhase z) = posY z := rfl
@[simp] theorem momX_reflectXPhase (z : Phase) : momX (reflectXPhase z) = -momX z := rfl
@[simp] theorem momY_reflectXPhase (z : Phase) : momY (reflectXPhase z) = momY z := rfl
theorem reflectXPhase_mem_domain_iff {z : Phase} : reflectXPhase z ∈ domain ↔ z ∈ domain := by
  simp [mem_domain_iff]

private theorem norm_fst_reflectXPhase (z : Phase) : ‖(reflectXPhase z).1‖ = ‖z.1‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), plane_norm_sq, plane_norm_sq, ← posX_eq_fst_zero,
    ← posY_eq_fst_one, ← posX_eq_fst_zero, ← posY_eq_fst_one]; simp

private theorem norm_snd_reflectXPhase (z : Phase) : ‖(reflectXPhase z).2‖ = ‖z.2‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), plane_norm_sq, plane_norm_sq, ← momX_eq_snd_zero,
    ← momY_eq_snd_one, ← momX_eq_snd_zero, ← momY_eq_snd_one]; simp
@[simp] theorem hamiltonian_reflectXPhase (z : Phase) :
    hamiltonian (reflectXPhase z) = hamiltonian z := by
  rw [hamiltonian_def, hamiltonian_def, potential_def, potential_def, norm_snd_reflectXPhase,
    norm_fst_reflectXPhase, ← posY_eq_fst_one, ← posY_eq_fst_one, posY_reflectXPhase]

/-- The Langmuir vector field is equivariant under horizontal reflection `reflectXPhase`. -/
theorem vectorField_reflectXPhase (z : Phase) :
    vectorField (reflectXPhase z) = reflectXPhase (vectorField z) := by
  apply phase_ext <;> simp [posX_vectorField, posY_vectorField, momX_vectorField,
    momY_vectorField, norm_fst_reflectXPhase, neg_div]
theorem reversePhase_reflectXPhase (z : Phase) :
    reversePhase (reflectXPhase z) = reflectXPhase (reversePhase z) := by apply phase_ext <;> simp
@[simp] theorem reflectXPhase_langmuirInit (E h : ℝ) :
    reflectXPhase (langmuirInit E h) = reversePhase (langmuirInit E h) := by
  apply phase_ext <;> simp

/-- Horizontal reflection preserves Langmuir solutions. -/
theorem IsLangmuirSolOn.reflectX {s : Set ℝ} {γ : ℝ → Phase} (hγ : IsLangmuirSolOn s γ) :
    IsLangmuirSolOn s (fun t ↦ reflectXPhase (γ t)) := fun t ht ↦
  ⟨reflectXPhase_mem_domain_iff.mpr (hγ.mem_domain ht), by
    simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe,
      ← vectorField_reflectXPhase] using
      reflectXPhase.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
        (hγ.hasDerivWithinAt ht)⟩

/-- Conformal time-phase rescaling `t ↦ scaleEquiv a ha (γ ((a * √a)⁻¹ * t))` for `a > 0`. -/
noncomputable def scaleSol (a : ℝ) (ha : 0 < a) (γ : ℝ → Phase) (t : ℝ) : Phase :=
  scaleEquiv a ha (γ ((a * √a)⁻¹ * t))
theorem scaleSol_def (a : ℝ) (ha : 0 < a) (γ : ℝ → Phase) (t : ℝ) :
    scaleSol a ha γ t = scaleEquiv a ha (γ ((a * √a)⁻¹ * t)) := rfl
theorem hamiltonian_scaleSol (a : ℝ) (ha : 0 < a) (γ : ℝ → Phase) (t : ℝ) :
    hamiltonian (scaleSol a ha γ t) = a⁻¹ * hamiltonian (γ ((a * √a)⁻¹ * t)) :=
  hamiltonian_scaleEquiv ha _
theorem scaleEquiv_langmuirInit {a : ℝ} (ha : 0 < a) (E h : ℝ) :
    scaleEquiv a ha (langmuirInit E h) = langmuirInit (a⁻¹ * E) (a * h) := by
  apply phase_ext <;> simp only [posX_scaleEquiv, posY_scaleEquiv, momX_scaleEquiv, momY_scaleEquiv,
    posX_langmuirInit, posY_langmuirInit, momX_langmuirInit, momY_langmuirInit, mul_zero]
  rw [← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.mpr ha.le)]; congr 1; field_simp [ha.ne']

/-- Rescaling a Langmuir solution `γ` by `a > 0` yields a Langmuir solution `scaleSol a ha γ`. -/
theorem IsLangmuirSolOn.scale {s : Set ℝ} {γ : ℝ → Phase} (hγ : IsLangmuirSolOn s γ) (a : ℝ)
    (ha : 0 < a) :
    IsLangmuirSolOn ((fun t : ℝ ↦ (a * √a)⁻¹ * t) ⁻¹' s) (scaleSol a ha γ) := fun t ht ↦ by
  refine ⟨(scaleEquiv_mem_domain_iff ha).mpr (hγ.mem_domain ht), ?_⟩
  have hmul : HasDerivWithinAt (fun r : ℝ ↦ (a * √a)⁻¹ * r) (a * √a)⁻¹
      ((fun r : ℝ ↦ (a * √a)⁻¹ * r) ⁻¹' s) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (a * √a)⁻¹).hasDerivWithinAt
  rw [show scaleSol a ha γ = fun r ↦ scaleEquiv a ha (γ ((a * √a)⁻¹ * r)) from rfl]
  simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe,
    map_smul, ← vectorField_scaleEquiv ha] using
    (scaleEquiv a ha).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
      ((hγ.hasDerivWithinAt ht).scomp t hmul (mapsTo_preimage _ _))

/-- Rescaling a Langmuir orbit of energy `E` by `a > 0` gives energy `a⁻¹ * E`. -/
theorem IsLangmuirOrbit.scale {E : ℝ} {γ : ℝ → Phase} (hγ : IsLangmuirOrbit E γ) (a : ℝ)
    (ha : 0 < a) : IsLangmuirOrbit (a⁻¹ * E) (scaleSol a ha γ) := by
  rcases hγ with ⟨hE, h, hh, hEh, T, hT, hsol, h0, hT2⟩
  have hc : 0 < a * √a := mul_pos ha (Real.sqrt_pos.mpr ha)
  refine ⟨mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ha.le) hE, a * h, mul_pos ha hh,
    by rw [show 7 / (2 * (a * h)) + a⁻¹ * E = a⁻¹ * (7 / (2 * h) + E) by field_simp [ha.ne']]
       exact mul_nonneg (inv_nonneg.mpr ha.le) hEh,
    a * √a * T, mul_pos hc hT, (hsol.scale a ha).mono fun t ht ↦
      ⟨mul_nonneg (inv_nonneg.mpr hc.le) ht.1, (mul_le_mul_of_nonneg_left ht.2
        (inv_nonneg.mpr hc.le)).trans_eq (by field_simp [hc.ne'])⟩,
    by rw [scaleSol_def, mul_zero, h0, scaleEquiv_langmuirInit ha],
    by rw [scaleSol_def, show (a * √a)⁻¹ * (a * √a * T) = T by field_simp [hc.ne'],
        scaleEquiv_apply, hT2, smul_zero]⟩

/-- Any negative-energy Langmuir orbit arises by rescaling an energy `-1` Langmuir orbit. -/
theorem IsLangmuirOrbit.of_neg_one {E : ℝ} (hE : E < 0) {γ : ℝ → Phase}
    (hγ : IsLangmuirOrbit (-1) γ) :
    IsLangmuirOrbit E (scaleSol (-E)⁻¹ (inv_pos.mpr (neg_pos.mpr hE)) γ) := by
  have hs := hγ.scale (-E)⁻¹ (inv_pos.mpr (neg_pos.mpr hE))
  rwa [inv_inv, mul_neg_one, neg_neg] at hs

/-! ### 3. Maximal Flow on `domain` and `y`-Axis Collision -/

/-- The collision-free Langmuir domain `{y > 0}` as an open submanifold of `Phase`. -/
def domainOpen : TopologicalSpace.Opens Phase := ⟨domain, isOpen_domain⟩

/-- Restriction of `vectorField` to `domainOpen`. -/
noncomputable def domainField (x : domainOpen) : TangentSpace 𝓘(ℝ, Phase) x := vectorField x.1

theorem domainField_def (x : domainOpen) : domainField x = vectorField x.1 := rfl

/-- The vector field `domainField` on `domainOpen` is `C^∞`. -/
theorem contMDiff_domainField :
    ContMDiff 𝓘(ℝ, Phase) 𝓘(ℝ, Phase).tangent ∞
      (fun x : domainOpen ↦ (⟨x, domainField x⟩ : TangentBundle 𝓘(ℝ, Phase) domainOpen)) := by
  intro x₀
  rw [show (fun x : domainOpen ↦ (⟨x, domainField x⟩ : TangentBundle 𝓘(ℝ, Phase) domainOpen)) =
      fun x : domainOpen ↦ Bundle.TotalSpace.mk' Phase x (domainField x) from rfl,
    Bundle.contMDiffAt_section_iff x₀]
  refine (contMDiffAt_subtype_iff.mpr ((contDiffOn_vectorField.contDiffAt
    (isOpen_domain.mem_nhds x₀.2)).contMDiffAt)).congr_of_eventuallyEq ?_
  let e := trivializationAt Phase (TangentSpace 𝓘(ℝ, Phase) : domainOpen → Type _) x₀
  filter_upwards [e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀),
    TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
      (I := 𝓘(ℝ, Phase)) x₀] with y hy hsymm
  have h1 := hsymm (vectorField y.1)
  rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply, TangentBundle.symmL_model_space] at h1
  rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hy]
  exact (congrArg (e.continuousLinearMapAt ℝ y) h1.symm).trans
    (e.continuousLinearMapAt_symmL hy (vectorField y.1))

/-- Maximal interval of existence of the Langmuir flow starting at `z` (empty outside `domain`). -/
noncomputable def flowInterval (z : Phase) : Set ℝ :=
  { t : ℝ | ∃ hz : z ∈ domain, (t, (⟨z, hz⟩ : domainOpen)) ∈ TauCeti.flowDomain domainField }

/-- Joint open domain `{(t, z) | t ∈ flowInterval z}` of the maximal Langmuir flow. -/
def flowDomain : Set (ℝ × Phase) := { p | p.1 ∈ flowInterval p.2 }

/-- Maximal Langmuir flow `φ_t(z)` on `domain` (`z` outside `domain` or `flowInterval z`). -/
noncomputable def langmuirFlow (t : ℝ) (z : Phase) : Phase := by
  classical exact if hz : z ∈ domain then (TauCeti.flowOf domainField t ⟨z, hz⟩).1 else z

@[simp] theorem mem_flowDomain_iff {p : ℝ × Phase} : p ∈ flowDomain ↔ p.1 ∈ flowInterval p.2 :=
  Iff.rfl
theorem mem_domain_of_mem_flowInterval {z : Phase} {t : ℝ} (ht : t ∈ flowInterval z) : z ∈ domain :=
  ht.1
theorem flowInterval_of_notMem {z : Phase} (hz : z ∉ domain) : flowInterval z = ∅ :=
  eq_empty_of_forall_notMem fun _ ht ↦ hz ht.1
private theorem mem_flowInterval_iff_of_mem {z : Phase} (hz : z ∈ domain) {t : ℝ} :
    t ∈ flowInterval z ↔ (t, (⟨z, hz⟩ : domainOpen)) ∈ TauCeti.flowDomain domainField :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨hz, h⟩⟩
private theorem langmuirFlow_of_mem {z : Phase} (hz : z ∈ domain) (t : ℝ) :
    langmuirFlow t z = (TauCeti.flowOf domainField t ⟨z, hz⟩).1 := by
  rw [langmuirFlow]; exact dite_eq_left hz
private theorem langmuirFlow_eq_self_of_notMem {z : Phase} {t : ℝ} (ht : t ∉ flowInterval z) :
    langmuirFlow t z = z := by
  by_cases hz : z ∈ domain
  · rw [langmuirFlow_of_mem hz, TauCeti.flowOf_apply]
    exact congrArg Subtype.val (maximalIntegralCurve_eq_of_not_mem fun hm ↦
      ht ((mem_flowInterval_iff_of_mem hz).mpr (TauCeti.mem_flowDomain.mpr hm)))
  · rw [langmuirFlow]; exact dite_eq_right hz
@[simp] theorem langmuirFlow_zero (z : Phase) : langmuirFlow 0 z = z := by
  by_cases hz : z ∈ domain
  · rw [langmuirFlow_of_mem hz, TauCeti.flowOf_zero]
  · rw [langmuirFlow]; exact dite_eq_right hz
theorem zero_mem_flowInterval {z : Phase} (hz : z ∈ domain) : 0 ∈ flowInterval z :=
  ⟨hz, TauCeti.mem_flowDomain_zero (contMDiff_domainField.of_le (by simp)) ⟨z, hz⟩⟩
theorem mem_flowDomain_zero {z : Phase} (hz : z ∈ domain) : ((0 : ℝ), z) ∈ flowDomain :=
  zero_mem_flowInterval hz
theorem langmuirFlow_mem_domain {t : ℝ} {z : Phase} (hz : z ∈ domain) : langmuirFlow t z ∈ domain :=
  by rw [langmuirFlow_of_mem hz]; exact (TauCeti.flowOf domainField t ⟨z, hz⟩).2
theorem posY_langmuirFlow_pos {t : ℝ} {z : Phase} (hz : z ∈ domain) :
    0 < posY (langmuirFlow t z) := mem_domain_iff.mp (langmuirFlow_mem_domain hz)
private theorem domainOpen_langmuirFlow_eq {z : Phase} (hz : z ∈ domain) (s : ℝ) :
    (⟨langmuirFlow s z, langmuirFlow_mem_domain hz⟩ : domainOpen) =
      TauCeti.flowOf domainField s ⟨z, hz⟩ := Subtype.ext (langmuirFlow_of_mem hz s)

private noncomputable def liftDomain (z₀ : Phase) (hz₀ : z₀ ∈ domain) (z : Phase) : domainOpen := by
  classical exact if hz : z ∈ domain then ⟨z, hz⟩ else ⟨z₀, hz₀⟩

private theorem contMDiffAt_liftDomain {z₀ : Phase} (hz₀ : z₀ ∈ domain) :
    ContMDiffAt 𝓘(ℝ, Phase) 𝓘(ℝ, Phase) ∞ (liftDomain z₀ hz₀) z₀ := by
  rw [← ContMDiffAt.subtypeVal_comp_iff (I := 𝓘(ℝ, Phase)) (I' := 𝓘(ℝ, Phase)) domainOpen
    (liftDomain z₀ hz₀) z₀]
  refine contMDiffAt_id.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_domain.mem_nhds hz₀] with z hz
  exact congrArg Subtype.val (dite_eq_left (by exact hz) : liftDomain z₀ hz₀ z = ⟨z, hz⟩)

/-- The maximal flow domain `flowDomain` is open in `ℝ × Phase`. -/
theorem isOpen_flowDomain : IsOpen flowDomain := by
  rw [isOpen_iff_mem_nhds]; rintro ⟨t₀, z₀⟩ hp
  have hz₀ := mem_domain_of_mem_flowInterval hp
  have hmem : (t₀, liftDomain z₀ hz₀ z₀) ∈ TauCeti.flowDomain domainField := by
    simpa only [liftDomain, dite_eq_left hz₀] using (mem_flowInterval_iff_of_mem hz₀).mp hp
  filter_upwards [(continuousAt_fst.prodMk
      ((contMDiffAt_liftDomain hz₀).continuousAt.comp continuousAt_snd)).preimage_mem_nhds
      ((TauCeti.isOpen_flowDomain (I := 𝓘(ℝ, Phase))
        (contMDiff_domainField.of_le (by simp))).mem_nhds hmem),
    continuousAt_snd.preimage_mem_nhds (isOpen_domain.mem_nhds hz₀)] with p hfp hpdom
  have hpdom' : p.2 ∈ domain := hpdom
  simp only [mem_preimage, Function.comp_apply, liftDomain, dite_eq_left hpdom'] at hfp
  exact (mem_flowInterval_iff_of_mem hpdom').mpr hfp

/-- Joint manifold smoothness (`C^∞`) of the maximal Langmuir flow on `flowDomain`. -/
theorem contMDiffOn_langmuirFlow :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Phase)) 𝓘(ℝ, Phase) ∞
      (fun p : ℝ × Phase ↦ langmuirFlow p.1 p.2) flowDomain := by
  intro ⟨t₀, z₀⟩ hp
  have hz₀ := mem_domain_of_mem_flowInterval hp
  have hflow := (TauCeti.contMDiffOn_flowOf (n := (⊤ : ℕ∞)) le_top
    contMDiff_domainField).contMDiffAt ((TauCeti.isOpen_flowDomain (I := 𝓘(ℝ, Phase))
      (contMDiff_domainField.of_le (by simp))).mem_nhds ((mem_flowInterval_iff_of_mem hz₀).mp hp))
  refine ((contMDiff_subtype_val.contMDiffAt.comp (t₀, z₀) (hflow.comp_of_eq
    (contMDiffAt_fst.prodMk ((contMDiffAt_liftDomain hz₀).comp (t₀, z₀) contMDiffAt_snd))
    (by dsimp only [Function.comp_apply, liftDomain]; rw [dite_eq_left hz₀]))).congr_of_eventuallyEq
    ?_).contMDiffWithinAt
  filter_upwards [continuousAt_snd.preimage_mem_nhds (isOpen_domain.mem_nhds hz₀)] with p hpdom
  have hpdom' : p.2 ∈ domain := hpdom
  dsimp only [Function.comp_apply, liftDomain]; rw [langmuirFlow_of_mem hpdom', dite_eq_left hpdom']

/-- Joint Euclidean smoothness (`C^∞`) of the maximal Langmuir flow on `flowDomain`. -/
theorem contDiffOn_langmuirFlow :
    ContDiffOn ℝ ∞ (fun p : ℝ × Phase ↦ langmuirFlow p.1 p.2) flowDomain := fun p hp ↦
  (contMDiffAt_iff_contDiffAt.mp
    (((contMDiffOn_langmuirFlow p hp).contMDiffAt (isOpen_flowDomain.mem_nhds hp)).comp p
      (contDiffAt_fst.contMDiffAt.prodMk contDiffAt_snd.contMDiffAt))).contDiffWithinAt

theorem continuousOn_langmuirFlow :
    ContinuousOn (fun p : ℝ × Phase ↦ langmuirFlow p.1 p.2) flowDomain :=
  contDiffOn_langmuirFlow.continuousOn
theorem continuousAt_langmuirFlow {p : ℝ × Phase} (hp : p ∈ flowDomain) :
    ContinuousAt (fun q : ℝ × Phase ↦ langmuirFlow q.1 q.2) p :=
  continuousOn_langmuirFlow.continuousAt (isOpen_flowDomain.mem_nhds hp)

/-- For every `z ∈ domain`, `t ↦ langmuirFlow t z` is a Langmuir solution on `flowInterval z`. -/
theorem isLangmuirSolOn_langmuirFlow (z : Phase) (hz : z ∈ domain) :
    IsLangmuirSolOn (flowInterval z) (fun t ↦ langmuirFlow t z) := by
  have hmc := TauCeti.isMIntegralCurveOn_flowOf (contMDiff_domainField.of_le (by simp)) ⟨z, hz⟩
  rw [show {t | (t, (⟨z, hz⟩ : domainOpen)) ∈ TauCeti.flowDomain domainField} = flowInterval z by
    ext t; exact (mem_flowInterval_iff_of_mem hz).symm] at hmc
  have hmap := hmc.map_of_mfderiv_eq (f := (Subtype.val : domainOpen → Phase)) (W := vectorField)
    (fun _ _ ↦ contMDiff_subtype_val.mdifferentiableAt one_ne_zero)
    (fun x _ ↦ by rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
      TauCeti.Manifold.tangentSpaceOpenEquiv_apply, domainField_def])
  exact fun t ht ↦ ⟨langmuirFlow_mem_domain hz, TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.mp
    (hmap.congr fun r _ ↦ langmuirFlow_of_mem hz r) t ht⟩

theorem flowInterval_isOpen (z : Phase) : IsOpen (flowInterval z) := by
  by_cases hz : z ∈ domain
  · exact isOpen_flowDomain.preimage (continuous_id.prodMk (continuous_const (y := z)))
  · rw [flowInterval_of_notMem hz]; exact isOpen_empty
theorem flowInterval_ordConnected (z : Phase) : (flowInterval z).OrdConnected := by
  by_cases hz : z ∈ domain
  · exact ⟨fun p hp q hq u hu ↦ (mem_flowInterval_iff_of_mem hz).mpr (TauCeti.mem_flowDomain.mpr
      (ordConnected_maximalIntegralCurveInterval.out (TauCeti.mem_flowDomain.mp
        ((mem_flowInterval_iff_of_mem hz).mp hp)) (TauCeti.mem_flowDomain.mp
        ((mem_flowInterval_iff_of_mem hz).mp hq)) hu))⟩
  · rw [flowInterval_of_notMem hz]; exact Set.ordConnected_empty
theorem Icc_subset_flowInterval_of_mem {z : Phase} (hz : z ∈ domain) {t : ℝ}
    (ht : t ∈ flowInterval z) : Icc 0 t ⊆ flowInterval z :=
  (flowInterval_ordConnected z).out (zero_mem_flowInterval hz) ht
private theorem sSup_pos_of_isLUB_flowInterval {z : Phase} (hz : z ∈ domain) {b : ℝ}
    (hb : IsLUB (flowInterval z) b) : 0 < b := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (flowInterval_isOpen z) 0 (zero_mem_flowInterval hz)
  exact lt_of_lt_of_le (half_pos hε) (hb.1 (hball (Metric.mem_ball.mpr
    (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; exact half_lt_self hε))))
private theorem Ico_subset_flowInterval_of_isLUB {z : Phase} (hz : z ∈ domain) {b : ℝ}
    (hb : IsLUB (flowInterval z) b) : Ico 0 b ⊆ flowInterval z := fun _ hr ↦ by
  obtain ⟨s, hs, hrs, -⟩ := hb.exists_between hr.2
  exact (flowInterval_ordConnected z).out (zero_mem_flowInterval hz) hs ⟨hr.1, hrs.le⟩
theorem mem_flowInterval_langmuirFlow_iff {s t : ℝ} {z : Phase} (hs : s ∈ flowInterval z) :
    t ∈ flowInterval (langmuirFlow s z) ↔ s + t ∈ flowInterval z := by
  have hz := mem_domain_of_mem_flowInterval hs
  rw [mem_flowInterval_iff_of_mem (langmuirFlow_mem_domain hz), mem_flowInterval_iff_of_mem hz,
    TauCeti.mem_flowDomain, TauCeti.mem_flowDomain, domainOpen_langmuirFlow_eq hz s,
    TauCeti.flowOf_apply]
  exact TauCeti.mem_maximalIntegralCurveInterval_maximalIntegralCurve_iff
    (contMDiff_domainField.of_le (by simp))
    (TauCeti.mem_flowDomain.mp ((mem_flowInterval_iff_of_mem hz).mp hs))

/-- Group law for the maximal Langmuir flow. -/
theorem langmuirFlow_add {s t : ℝ} {z : Phase} (hs : s ∈ flowInterval z)
    (ht : t ∈ flowInterval (langmuirFlow s z)) :
    s + t ∈ flowInterval z ∧ langmuirFlow t (langmuirFlow s z) = langmuirFlow (s + t) z := by
  have hz := mem_domain_of_mem_flowInterval hs
  have hsz := langmuirFlow_mem_domain hz (t := s)
  have ht' := (mem_flowInterval_iff_of_mem hsz).mp ht
  rw [domainOpen_langmuirFlow_eq hz s] at ht'
  obtain ⟨hst, heq⟩ := TauCeti.flowOf_add (contMDiff_domainField.of_le (by simp))
    ((mem_flowInterval_iff_of_mem hz).mp hs) ht'
  refine ⟨(mem_flowInterval_iff_of_mem hz).mpr hst, ?_⟩
  rw [langmuirFlow_of_mem hsz, langmuirFlow_of_mem hz (s + t)]
  exact (congrArg (fun x : domainOpen ↦ (TauCeti.flowOf domainField t x).1)
    (domainOpen_langmuirFlow_eq hz s)).trans (congrArg Subtype.val heq)

private theorem hasDerivWithinAt_to_hasMFDerivWithinAt_opens {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : TopologicalSpace.Opens E}
    {δ : ℝ → U} {s : Set ℝ} {t : ℝ} {v : E} (h : HasDerivWithinAt (Subtype.val ∘ δ) v s t) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) δ s t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v : TangentSpace 𝓘(ℝ, E) (δ t))) := by
  refine ⟨Topology.IsInducing.subtypeVal.continuousWithinAt_iff.mpr h.continuousWithinAt, ?_⟩
  have hfun : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) t δ = Subtype.val ∘ δ := by
    funext r; simp [writtenInExtChartAt, extChartAt, TopologicalSpace.Opens.chartAt_eq,
      OpenPartialHomeomorph.subtypeRestr_coe]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    preimage_id_eq, id_eq, modelWithCornersSelf_coe, range_id, inter_univ, hfun]
  exact h.hasFDerivWithinAt

private theorem exists_lift_isMIntegralCurveOn {s : Set ℝ} {γ : ℝ → Phase}
    (hγ : IsLangmuirSolOn s γ) :
    ∃ δ : ℝ → domainOpen, (∀ t ∈ s, (δ t).1 = γ t) ∧ IsMIntegralCurveOn δ domainField s := by
  let δ : ℝ → domainOpen := fun t ↦ liftDomain (mkPhase 0 1 0 0) (by simp [mem_domain_iff]) (γ t)
  have hcoe : ∀ t ∈ s, (δ t).1 = γ t := fun t ht ↦
    congrArg Subtype.val (dite_eq_left (hγ.mem_domain ht) : δ t = ⟨γ t, hγ.mem_domain ht⟩)
  refine ⟨δ, hcoe, fun t ht ↦ hasDerivWithinAt_to_hasMFDerivWithinAt_opens ?_⟩
  rw [domainField_def, hcoe t ht]; exact (hγ.hasDerivWithinAt ht).congr hcoe (hcoe t ht)

/-- A Langmuir solution on an open interval around `0` agrees with `langmuirFlow`. -/
theorem eqOn_langmuirFlow_Ioo {a b : ℝ} {γ : ℝ → Phase} (hγ : IsLangmuirSolOn (Ioo a b) γ)
    (h0 : (0 : ℝ) ∈ Ioo a b) :
    Ioo a b ⊆ flowInterval (γ 0) ∧ EqOn γ (fun t ↦ langmuirFlow t (γ 0)) (Ioo a b) := by
  have hz := hγ.mem_domain h0; obtain ⟨δ, hcoe, hmc⟩ := exists_lift_isMIntegralCurveOn hγ
  have hγ0 : δ 0 = ⟨γ 0, hz⟩ := Subtype.ext (hcoe 0 h0)
  refine ⟨fun _ ht ↦ (mem_flowInterval_iff_of_mem hz).mpr (TauCeti.mem_flowDomain.mpr
    (hmc.subset_maximalIntegralCurveInterval h0 hγ0 ht)), fun t ht ↦ ?_⟩
  dsimp only; rw [langmuirFlow_of_mem hz, TauCeti.flowOf_apply, ← hcoe t ht]
  exact congrArg Subtype.val
    (hmc.eqOn_maximalIntegralCurve (contMDiff_domainField.of_le (by simp)) h0 hγ0 ht).symm

/-- A Langmuir solution on `[0, T]` (`0 ≤ T`) stays inside `flowInterval (γ 0)` and agrees with
`langmuirFlow · (γ 0)` on `[0, T]`. -/
theorem eqOn_langmuirFlow_Icc {T : ℝ} {γ : ℝ → Phase} (hγ : IsLangmuirSolOn (Icc 0 T) γ)
    (hT : 0 ≤ T) :
    Icc 0 T ⊆ flowInterval (γ 0) ∧ EqOn γ (fun t ↦ langmuirFlow t (γ 0)) (Icc 0 T) := by
  have hz := hγ.mem_domain (left_mem_Icc.mpr hT)
  rcases eq_or_lt_of_le hT with rfl | _
  · exact ⟨fun _ ht ↦ (le_antisymm ht.2 ht.1) ▸ zero_mem_flowInterval hz,
      fun _ ht ↦ by rw [le_antisymm ht.2 ht.1]; simp only [langmuirFlow_zero]⟩
  obtain ⟨δ, hcoe, hmc⟩ := exists_lift_isMIntegralCurveOn hγ
  let x₀ : domainOpen := ⟨γ 0, hz⟩
  have hγ0 : δ 0 = x₀ := Subtype.ext (hcoe 0 (left_mem_Icc.mpr hT))
  have hv := contMDiff_domainField.of_le (by simp : (1 : ℕ∞) ≤ ∞)
  have heq_of : ∀ {u : Set ℝ}, u ⊆ Icc 0 T → u ⊆ flowInterval (γ 0) → IsPreconnected u → 0 ∈ u →
      EqOn (maximalIntegralCurve domainField x₀) δ u := fun hus huf hu h0u ↦
    ((isMIntegralCurveOn_maximalIntegralCurve hv).mono fun _ hs ↦ TauCeti.mem_flowDomain.mp
      ((mem_flowInterval_iff_of_mem hz).mp (huf hs))).eqOn_of_isPreconnected (hmc.mono hus) hu h0u
      (fun _ _ ↦ BoundarylessManifold.isInteriorPoint) (fun _ _ ↦ hv.contMDiffAt)
      (by rw [maximalIntegralCurve_zero, hγ0])
  have hTmem : T ∈ flowInterval (γ 0) := by
    by_contra hTnot
    have hup : ∀ s ∈ flowInterval (γ 0), s ≤ T := fun s hs ↦ not_lt.mp fun hlt ↦
      hTnot ((flowInterval_ordConnected (γ 0)).out (zero_mem_flowInterval hz) hs ⟨hT, hlt.le⟩)
    have hlub := isLUB_csSup ⟨0, zero_mem_flowInterval hz⟩ ⟨T, hup⟩
    set b := sSup (flowInterval (γ 0))
    have hbpos := sSup_pos_of_isLUB_flowInterval hz hlub
    have hb_le_T : b ≤ T := csSup_le ⟨0, zero_mem_flowInterval hz⟩ hup
    have heq_b := heq_of (Ico_subset_Ico_right hb_le_T |>.trans Ico_subset_Icc_self)
      (Ico_subset_flowInterval_of_isLUB hz hlub) isPreconnected_Ico ⟨le_rfl, hbpos⟩
    have htend : Tendsto (maximalIntegralCurve domainField x₀) (𝓝[<] b) (𝓝 (δ b)) := by
      refine ((hmc.continuousWithinAt ⟨hbpos.le, hb_le_T⟩).mono_left (nhdsWithin_le_iff.mpr
        (mem_of_superset (Ioo_mem_nhdsLT hbpos) fun _ hs ↦
          ⟨hs.1.le, hs.2.le.trans hb_le_T⟩))).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hbpos] with s hs; exact (heq_b ⟨hs.1.le, hs.2⟩).symm
    have hbLUB : IsLUB (maximalIntegralCurveInterval domainField x₀) b :=
      ⟨fun _ hs ↦ hlub.1 ((mem_flowInterval_iff_of_mem hz).mpr (TauCeti.mem_flowDomain.mpr hs)),
       fun _ hc ↦ hlub.2 fun _ hs ↦
         hc (TauCeti.mem_flowDomain.mp ((mem_flowInterval_iff_of_mem hz).mp hs))⟩
    exact not_mapClusterPt_nhdsLT_maximalIntegralCurve hv hbLUB (δ b) htend.mapClusterPt
  have hsubIcc := Icc_subset_flowInterval_of_mem hz hTmem
  have heqIcc := heq_of Subset.rfl hsubIcc isPreconnected_Icc (left_mem_Icc.mpr hT)
  refine ⟨hsubIcc, fun t ht ↦ ?_⟩
  dsimp only; rw [langmuirFlow_of_mem hz, TauCeti.flowOf_apply, ← hcoe t ht]
  exact congrArg Subtype.val (heqIcc ht).symm

/-- A Langmuir solution on `[0, T)` agrees with `langmuirFlow · (γ 0)` on `[0, T)`. -/
theorem eqOn_langmuirFlow_Ico {T : ℝ} {γ : ℝ → Phase} (hγ : IsLangmuirSolOn (Ico 0 T) γ) :
    Ico 0 T ⊆ flowInterval (γ 0) ∧ EqOn γ (fun t ↦ langmuirFlow t (γ 0)) (Ico 0 T) :=
  ⟨fun _ ht ↦ (eqOn_langmuirFlow_Icc (hγ.mono (Icc_subset_Ico_right ht.2)) ht.1).1
      (right_mem_Icc.mpr ht.1), fun _ ht ↦
    (eqOn_langmuirFlow_Icc (hγ.mono (Icc_subset_Ico_right ht.2)) ht.1).2 (right_mem_Icc.mpr ht.1)⟩

/-- A Langmuir solution on `[0, ∞)` agrees with `langmuirFlow · (γ 0)` on `[0, ∞)`. -/
theorem eqOn_langmuirFlow_Ici {γ : ℝ → Phase} (hγ : IsLangmuirSolOn (Ici 0) γ) :
    Ici 0 ⊆ flowInterval (γ 0) ∧ EqOn γ (fun t ↦ langmuirFlow t (γ 0)) (Ici 0) :=
  ⟨fun _ ht ↦ (eqOn_langmuirFlow_Icc (hγ.mono Icc_subset_Ici_self) ht).1 (right_mem_Icc.mpr ht),
    fun _ ht ↦ (eqOn_langmuirFlow_Icc (hγ.mono Icc_subset_Ici_self) ht).2 (right_mem_Icc.mpr ht)⟩

private theorem isCompact_preimage_domainOpen {K : Set Phase} (hK : IsCompact K)
    (hKdom : K ⊆ domain) : IsCompact ((Subtype.val : domainOpen → Phase) ⁻¹' K) := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]; convert hK
  exact Set.image_preimage_eq_iff.mpr fun x hx ↦ ⟨⟨x, hKdom hx⟩, rfl⟩

/-- Compact escape at a finite right endpoint `b` of `flowInterval z`. -/
theorem eventually_langmuirFlow_notMem_nhdsLT_of_isLUB {z : Phase} (hz : z ∈ domain) {b : ℝ}
    (hb : IsLUB (flowInterval z) b) {K : Set Phase} (hK : IsCompact K) (hKdom : K ⊆ domain) :
    ∀ᶠ t in 𝓝[<] b, langmuirFlow t z ∉ K := by
  have hb' : IsLUB {t | (t, (⟨z, hz⟩ : domainOpen)) ∈ TauCeti.flowDomain domainField} b := by
    convert hb using 1; ext t; exact (mem_flowInterval_iff_of_mem hz).symm
  filter_upwards [TauCeti.eventually_flowOf_notMem (contMDiff_domainField.of_le (by simp)) hb'
    (isCompact_preimage_domainOpen hK hKdom)] with t ht; simpa [langmuirFlow_of_mem hz] using ht

/-- Compact escape at `sSup (flowInterval z)` when `BddAbove (flowInterval z)`. -/
theorem eventually_langmuirFlow_notMem_nhdsLT {z : Phase} (hz : z ∈ domain)
    (hb : BddAbove (flowInterval z)) {K : Set Phase} (hK : IsCompact K) (hKdom : K ⊆ domain) :
    ∀ᶠ t in 𝓝[<] sSup (flowInterval z), langmuirFlow t z ∉ K :=
  eventually_langmuirFlow_notMem_nhdsLT_of_isLUB hz (isLUB_csSup ⟨0, zero_mem_flowInterval hz⟩ hb)
    hK hKdom

/-- A forward flow trajectory trapped inside a compact subset of `domain` exists for all `t ≥ 0`. -/
theorem Ici_subset_flowInterval_of_isCompact_of_mapsTo {z : Phase} (hz : z ∈ domain)
    {K : Set Phase} (hK : IsCompact K) (hKdom : K ⊆ domain)
    (hmem : MapsTo (fun t ↦ langmuirFlow t z) (flowInterval z ∩ Ici 0) K) :
    Ici 0 ⊆ flowInterval z := fun _ ht ↦
  (mem_flowInterval_iff_of_mem hz).mpr (TauCeti.mem_flowDomain.mpr
    (Ici_subset_maximalIntegralCurveInterval_of_isCompact_of_mapsTo
      (contMDiff_domainField.of_le (by simp)) (x := ⟨z, hz⟩)
      (isCompact_preimage_domainOpen hK hKdom) (fun _ hr ↦ by
        simpa only [mem_preimage, ← TauCeti.flowOf_apply, ← langmuirFlow_of_mem hz] using
          hmem ⟨(mem_flowInterval_iff_of_mem hz).mpr (TauCeti.mem_flowDomain.mpr hr.1), hr.2⟩) ht))

/-- A full flow trajectory trapped inside a compact subset of `domain` exists for all time. -/
theorem flowInterval_eq_univ_of_isCompact_of_mapsTo {z : Phase} (hz : z ∈ domain)
    {K : Set Phase} (hK : IsCompact K) (hKdom : K ⊆ domain)
    (hmem : MapsTo (fun t ↦ langmuirFlow t z) (flowInterval z) K) : flowInterval z = univ := by
  have huniv := maximalIntegralCurveInterval_eq_univ_of_isCompact_of_mapsTo
    (contMDiff_domainField.of_le (by simp)) (x := ⟨z, hz⟩) (isCompact_preimage_domainOpen hK hKdom)
    (fun _ ht ↦ by
      simpa only [mem_preimage, ← TauCeti.flowOf_apply, ← langmuirFlow_of_mem hz] using
        hmem ((mem_flowInterval_iff_of_mem hz).mpr (TauCeti.mem_flowDomain.mpr ht)))
  ext t; simp [mem_flowInterval_iff_of_mem hz, huniv]

private theorem flowInterval_symm_aux {dom : Set ℝ} {γ : ℝ → Phase} (w' : Phase) (t' : ℝ)
    (hopen : IsOpen dom) (hord : dom.OrdConnected) (h0 : 0 ∈ dom) (ht' : t' ∈ dom)
    (hsol : IsLangmuirSolOn dom γ) (hγ0 : γ 0 = w') :
    t' ∈ flowInterval w' ∧ langmuirFlow t' w' = γ t' := by
  have hmin : min 0 t' ∈ dom := (min_cases 0 t').elim (fun h ↦ by rwa [h.1]) fun h ↦ by rwa [h.1]
  have hmax : max 0 t' ∈ dom := (max_cases 0 t').elim (fun h ↦ by rwa [h.1]) fun h ↦ by rwa [h.1]
  obtain ⟨ε₁, _, hball₁⟩ := Metric.isOpen_iff.mp hopen (min 0 t') hmin
  obtain ⟨ε₂, _, hball₂⟩ := Metric.isOpen_iff.mp hopen (max 0 t') hmax
  have hsub : Ioo (min 0 t' - ε₁ / 2) (max 0 t' + ε₂ / 2) ⊆ dom := fun r hr ↦ by
    rcases lt_or_ge r (min 0 t') with hr1 | hr1
    · exact hball₁ (Metric.mem_ball.mpr
        (by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [hr.1]))
    · rcases le_or_gt r (max 0 t') with hr2 | hr2
      · exact hord.out hmin hmax ⟨hr1, hr2⟩
      · exact hball₂ (Metric.mem_ball.mpr
          (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [hr.2]))
  obtain ⟨hmem, heq⟩ := eqOn_langmuirFlow_Ioo (hsol.mono hsub)
    ⟨by linarith [min_le_left 0 t'], by linarith [le_max_left 0 t']⟩
  rw [hγ0] at hmem heq
  have htab : t' ∈ Ioo (min 0 t' - ε₁ / 2) (max 0 t' + ε₂ / 2) :=
    ⟨by linarith [min_le_right 0 t'], by linarith [le_max_right 0 t']⟩
  exact ⟨hmem htab, (heq htab).symm⟩

private theorem langmuirFlow_equiv_of_symm {z w' : Phase} {t s : ℝ} {g : Phase → Phase}
    (hg : g z = w') (hiff : s ∈ flowInterval w' ↔ t ∈ flowInterval z)
    (hfwd : t ∈ flowInterval z → langmuirFlow s w' = g (langmuirFlow t z)) :
    (s ∈ flowInterval w' ↔ t ∈ flowInterval z) ∧ langmuirFlow s w' = g (langmuirFlow t z) := by
  refine ⟨hiff, ?_⟩
  by_cases ht : t ∈ flowInterval z
  · exact hfwd ht
  · rw [langmuirFlow_eq_self_of_notMem (fun hm ↦ ht (hiff.mp hm)),
      langmuirFlow_eq_self_of_notMem ht, hg]

/-- Horizontal reflection commutes with the maximal flow and preserves its interval of existence. -/
theorem langmuirFlow_reflectXPhase (t : ℝ) (z : Phase) :
    (t ∈ flowInterval (reflectXPhase z) ↔ t ∈ flowInterval z) ∧
      langmuirFlow t (reflectXPhase z) = reflectXPhase (langmuirFlow t z) := by
  have h : ∀ w s, s ∈ flowInterval w → s ∈ flowInterval (reflectXPhase w) ∧
      langmuirFlow s (reflectXPhase w) = reflectXPhase (langmuirFlow s w) := fun w s hs ↦ by
    have hw := mem_domain_of_mem_flowInterval hs
    exact flowInterval_symm_aux (reflectXPhase w) s (flowInterval_isOpen w)
      (flowInterval_ordConnected w) (zero_mem_flowInterval hw) hs
      (isLangmuirSolOn_langmuirFlow w hw).reflectX (by simp only [langmuirFlow_zero])
  exact langmuirFlow_equiv_of_symm rfl
    ⟨fun ht ↦ by have h1 := (h (reflectXPhase z) t ht).1; rwa [reflectXPhase_reflectXPhase] at h1,
     fun ht ↦ (h z t ht).1⟩ fun ht ↦ (h z t ht).2

/-- Time reversal negates the maximal flow interval and conjugates `langmuirFlow`. -/
theorem langmuirFlow_reversePhase (t : ℝ) (z : Phase) :
    (-t ∈ flowInterval (reversePhase z) ↔ t ∈ flowInterval z) ∧
      langmuirFlow (-t) (reversePhase z) = reversePhase (langmuirFlow t z) := by
  have h : ∀ w s, s ∈ flowInterval w → -s ∈ flowInterval (reversePhase w) ∧
      langmuirFlow (-s) (reversePhase w) = reversePhase (langmuirFlow s w) := fun w s hs ↦ by
    have hw := mem_domain_of_mem_flowInterval hs
    have hord : ((fun r : ℝ ↦ 0 - r) ⁻¹' flowInterval w).OrdConnected := ⟨fun p hp q hq u hu ↦ by
      simp only [mem_preimage, zero_sub] at hp hq ⊢
      exact (flowInterval_ordConnected w).out hq hp ⟨neg_le_neg hu.2, neg_le_neg hu.1⟩⟩
    simpa only [zero_sub, neg_neg] using flowInterval_symm_aux (reversePhase w) (-s)
      ((flowInterval_isOpen w).preimage (continuous_const.sub continuous_id)) hord
      (show 0 - 0 ∈ flowInterval w by rw [sub_zero]; exact zero_mem_flowInterval hw)
      (show 0 - (-s) ∈ flowInterval w by rwa [zero_sub, neg_neg])
      ((isLangmuirSolOn_langmuirFlow w hw).reverse 0) (by simp only [sub_zero, langmuirFlow_zero])
  exact langmuirFlow_equiv_of_symm rfl ⟨fun ht ↦ by
      have h1 := (h (reversePhase z) (-t) ht).1; rwa [neg_neg, reversePhase_reversePhase] at h1,
    fun ht ↦ (h z t ht).1⟩ fun ht ↦ (h z t ht).2

/-- The maximal existence interval of `langmuirInit E h` is symmetric around `0`. -/
theorem neg_mem_flowInterval_langmuirInit_iff (E h t : ℝ) :
    -t ∈ flowInterval (langmuirInit E h) ↔ t ∈ flowInterval (langmuirInit E h) := by
  have h1 := (langmuirFlow_reversePhase t (langmuirInit E h)).1
  rwa [← reflectXPhase_langmuirInit E h,
    (langmuirFlow_reflectXPhase (-t) (langmuirInit E h)).1] at h1

/-- Symmetry of trajectories starting on the `y`-axis with horizontal velocity:
`φ_{-t}(langmuirInit E h) = reversePhase (reflectXPhase (φ_t(langmuirInit E h)))`. -/
theorem langmuirFlow_neg_reversePhase_reflectX (E h t : ℝ) :
    langmuirFlow (-t) (langmuirInit E h) =
      reversePhase (reflectXPhase (langmuirFlow t (langmuirInit E h))) := by
  have h1 := (langmuirFlow_reversePhase t (langmuirInit E h)).2
  rw [← reflectXPhase_langmuirInit E h,
    (langmuirFlow_reflectXPhase (-t) (langmuirInit E h)).2] at h1
  simpa [reflectXPhase_reflectXPhase, reversePhase_reflectXPhase] using congrArg reflectXPhase h1

/-- Scaling equivariance for the maximal Langmuir flow. -/
theorem langmuirFlow_scaleEquiv {a : ℝ} (ha : 0 < a) (t : ℝ) (z : Phase) :
    (t ∈ flowInterval (scaleEquiv a ha z) ↔ (a * √a)⁻¹ * t ∈ flowInterval z) ∧
      langmuirFlow t (scaleEquiv a ha z) = scaleEquiv a ha (langmuirFlow ((a * √a)⁻¹ * t) z) := by
  have hc : 0 < a * √a := mul_pos ha (Real.sqrt_pos.mpr ha)
  have h : ∀ (b : ℝ) (hb : 0 < b) w s, s ∈ flowInterval w →
      b * √b * s ∈ flowInterval (scaleEquiv b hb w) ∧
        langmuirFlow (b * √b * s) (scaleEquiv b hb w) = scaleEquiv b hb (langmuirFlow s w) := by
    intro b hb w s hs
    have hw := mem_domain_of_mem_flowInterval hs
    have hbc : 0 < b * √b := mul_pos hb (Real.sqrt_pos.mpr hb)
    have hord : ((fun r : ℝ ↦ (b * √b)⁻¹ * r) ⁻¹' flowInterval w).OrdConnected :=
      ⟨fun _ hp _ hq _ hu ↦ (flowInterval_ordConnected w).out hp hq
        ⟨mul_le_mul_of_nonneg_left hu.1 (inv_nonneg.mpr hbc.le),
         mul_le_mul_of_nonneg_left hu.2 (inv_nonneg.mpr hbc.le)⟩⟩
    have res := flowInterval_symm_aux (scaleEquiv b hb w) (b * √b * s)
      ((flowInterval_isOpen w).preimage (continuous_const.mul continuous_id)) hord
      (show (b * √b)⁻¹ * 0 ∈ flowInterval w by simpa using zero_mem_flowInterval hw)
      (show (b * √b)⁻¹ * (b * √b * s) ∈ flowInterval w by rwa [inv_mul_cancel_left₀ hbc.ne'])
      ((isLangmuirSolOn_langmuirFlow w hw).scale b hb) (by simp [scaleSol_def])
    rwa [scaleSol_def, inv_mul_cancel_left₀ hbc.ne'] at res
  refine langmuirFlow_equiv_of_symm rfl ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩ fun ht ↦ ?_
  · have hb := (h a⁻¹ (inv_pos.mpr ha) (scaleEquiv a ha z) t ht).1
    have hscale : scaleEquiv a⁻¹ (inv_pos.mpr ha) (scaleEquiv a ha z) = z := by
      apply phase_ext <;> simp [Real.sqrt_inv] <;> field_simp [ha.ne']
    rwa [hscale, show a⁻¹ * √a⁻¹ * t = (a * √a)⁻¹ * t by rw [Real.sqrt_inv, mul_inv]] at hb
  · simpa only [mul_inv_cancel_left₀ hc.ne'] using (h a ha z ((a * √a)⁻¹ * t) ht).1
  · simpa only [mul_inv_cancel_left₀ hc.ne'] using (h a ha z ((a * √a)⁻¹ * t) ht).2

/-! #### Finite-Time `y`-Axis Collision for Zero Initial Velocity -/

private theorem langmuirFlow_yAxis_reflectX {h : ℝ} (t : ℝ) :
    reflectXPhase (langmuirFlow t (mkPhase 0 h 0 0)) = langmuirFlow t (mkPhase 0 h 0 0) := by
  have hfix : reflectXPhase (mkPhase 0 h 0 0) = mkPhase 0 h 0 0 := by apply phase_ext <;> simp
  have hsym := (langmuirFlow_reflectXPhase t (mkPhase 0 h 0 0)).2; rwa [hfix, eq_comm] at hsym

theorem posX_langmuirFlow_yAxis {h : ℝ} (t : ℝ) : posX (langmuirFlow t (mkPhase 0 h 0 0)) = 0 := by
  have hx := congrArg posX (langmuirFlow_yAxis_reflectX (h := h) t)
  rw [posX_reflectXPhase] at hx; linarith
theorem momX_langmuirFlow_yAxis {h : ℝ} (t : ℝ) : momX (langmuirFlow t (mkPhase 0 h 0 0)) = 0 := by
  have hpx := congrArg momX (langmuirFlow_yAxis_reflectX (h := h) t)
  rw [momX_reflectXPhase] at hpx; linarith

private theorem accelY_yAxis_eq {z : Phase} (hx : posX z = 0) (hy : 0 < posY z) :
    accelY z.1 = -7 / posY z ^ 2 := by
  have hnorm : ‖z.1‖ = posY z := by
    rw [plane_norm_eq, ← posX_eq_fst_zero, ← posY_eq_fst_one, hx]; simp [Real.sqrt_sq hy.le]
  rw [accelY_eq, ← posY_eq_fst_one, hnorm]; field_simp [hy.ne']; ring

private theorem isCompact_phase_box {yMin yMax xMax pSqMax : ℝ} (hyMin : 0 < yMin) :
    let K : Set Phase :=
      { w | yMin ≤ posY w ∧ posY w ≤ yMax ∧ |posX w| ≤ xMax ∧ ‖w.2‖ ^ 2 ≤ pSqMax }
    IsCompact K ∧ K ⊆ domain := by
  intro K
  have hK_closed : IsClosed K := (isClosed_Ici.preimage posYCLM.continuous).inter
    ((isClosed_Iic.preimage posYCLM.continuous).inter
      ((isClosed_Iic.preimage (continuous_abs.comp posXCLM.continuous)).inter
        (isClosed_Iic.preimage ((continuous_norm.comp continuous_snd).pow 2))))
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Phase)]
    refine ⟨max √(xMax ^ 2 + yMax ^ 2) √(max 0 pSqMax), fun w hw ↦ ?_⟩
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    refine max_le (le_trans ?_ (le_max_left _ _)) (le_trans ?_ (le_max_right _ _))
    · rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), plane_norm_sq, ← posX_eq_fst_zero,
        ← posY_eq_fst_one, Real.sq_sqrt (by positivity)]
      nlinarith [sq_abs (posX w), abs_nonneg (posX w), hw.1, hw.2.1, hw.2.2.1, hyMin]
    · rw [← Real.sqrt_sq (norm_nonneg w.2)]
      exact Real.sqrt_le_sqrt (hw.2.2.2.trans (le_max_right _ _))
  exact ⟨Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd,
    fun _ hw ↦ mem_domain_iff.mpr (lt_of_lt_of_le hyMin hw.1)⟩

private theorem antitoneOn_Ici_zero {f f' : ℝ → ℝ} (hc : ContinuousOn f (Ici 0))
    (hd : ∀ t ∈ Ici 0, HasDerivWithinAt f (f' t) (Ici 0) t) (hnn : ∀ t ∈ Ici 0, f' t ≤ 0) :
    AntitoneOn f (Ici 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hc
    (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset)
    (fun t ht ↦ hnn t (interior_subset ht))

/-- A solution starting on the `y`-axis at height `h > 0` with zero velocity collides in finite
positive time: `BddAbove (flowInterval (mkPhase 0 h 0 0))`. -/
theorem bddAbove_flowInterval_yAxis {h : ℝ} (hh : 0 < h) :
    BddAbove (flowInterval (mkPhase 0 h 0 0)) := by
  let z₀ := mkPhase 0 h 0 0
  have hz₀ : z₀ ∈ domain := mem_domain_iff.mpr (by simpa [z₀] using hh)
  let γ : ℝ → Phase := fun t ↦ langmuirFlow t z₀
  by_contra hbdd
  have hIci : Ici 0 ⊆ flowInterval z₀ := fun t ht ↦ by
    obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hbdd t
    exact (flowInterval_ordConnected z₀).out (zero_mem_flowInterval hz₀) hs ⟨ht, hts.le⟩
  have hsol := (isLangmuirSolOn_langmuirFlow z₀ hz₀).mono hIci
  have hc_momY : ContinuousOn (fun t ↦ 2 * momY (γ t)) (Ici 0) :=
    continuousOn_const.mul (momYCLM.continuous.comp_continuousOn hsol.continuousOn)
  have hc_posY : ContinuousOn (fun t ↦ posY (γ t)) (Ici 0) :=
    posYCLM.continuous.comp_continuousOn hsol.continuousOn
  have hmomY_anti : AntitoneOn (fun t ↦ 2 * momY (γ t)) (Ici 0) := antitoneOn_Ici_zero hc_momY
    (fun t ht ↦ hsol.hasDerivWithinAt_two_mul_momY ht) fun t ht ↦ by
      rw [accelY_yAxis_eq (posX_langmuirFlow_yAxis t) (hsol.posY_pos ht)]
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
  have hy_anti : AntitoneOn (fun t ↦ posY (γ t)) (Ici 0) := antitoneOn_Ici_zero hc_posY
    (fun t ht ↦ hsol.hasDerivWithinAt_posY ht) fun t ht ↦ by
      have h0 := hmomY_anti (mem_Ici.mpr le_rfl) ht ht
      simp only [γ, z₀, langmuirFlow_zero, momY_mkPhase, mul_zero] at h0; linarith
  let c : ℝ := 7 / h ^ 2
  have hg₁_anti : AntitoneOn (fun t ↦ 2 * momY (γ t) + c * t) (Ici 0) := antitoneOn_Ici_zero
    (hc_momY.add (continuousOn_const.mul continuousOn_id))
    (fun t ht ↦ (hsol.hasDerivWithinAt_two_mul_momY ht).fun_add
      (by simpa only [mul_one] using ((hasDerivAt_id' t).const_mul c).hasDerivWithinAt))
    fun t ht ↦ by
      have hy_pos := hsol.posY_pos ht
      have hy_le : posY (γ t) ≤ h := by simpa [γ, z₀] using hy_anti (mem_Ici.mpr le_rfl) ht ht
      rw [accelY_yAxis_eq (posX_langmuirFlow_yAxis t) hy_pos]
      have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 7) (sq_pos_of_pos hy_pos)
        (sq_le_sq' (by linarith) hy_le)
      linarith [show -7 / posY (γ t) ^ 2 = -(7 / posY (γ t) ^ 2) by ring]
  have hg₂_anti : AntitoneOn (fun t ↦ posY (γ t) + (c / 2) * t ^ 2) (Ici 0) :=
    antitoneOn_Ici_zero (hc_posY.add (continuousOn_const.mul (continuousOn_pow 2)))
      (fun t ht ↦ (hsol.hasDerivWithinAt_posY ht).fun_add
        (by convert ((hasDerivAt_pow 2 t).const_mul (c / 2)).hasDerivWithinAt using 1))
      fun t ht ↦ by
        have h0 := hg₁_anti (mem_Ici.mpr le_rfl) ht ht
        simp only [γ, z₀, langmuirFlow_zero, momY_mkPhase, mul_zero, add_zero] at h0; linarith
  let T : ℝ := √(2 * h / c) + 1
  have hT0 : 0 ≤ T := by positivity
  have hqT := hg₂_anti (mem_Ici.mpr le_rfl) hT0 hT0
  simp only [γ, z₀, langmuirFlow_zero, posY_mkPhase, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero] at hqT
  have h1 : 2 * h / c < T ^ 2 := by
    nlinarith [Real.sqrt_nonneg (2 * h / c), Real.sq_sqrt (by positivity : 0 ≤ 2 * h / c)]
  have hTsq : h < (c / 2) * T ^ 2 := by
    rw [← div_lt_iff₀' (by positivity : 0 < c / 2)]; linarith [show h / (c / 2) = 2 * h / c by ring]
  linarith [hsol.posY_pos hT0]

/-- Along the zero-velocity `y`-axis solution, `momY < 0` on `(0, sSup (flowInterval ...))`. -/
theorem momY_langmuirFlow_yAxis_neg {h : ℝ} (hh : 0 < h) {t : ℝ}
    (ht : t ∈ Ioo 0 (sSup (flowInterval (mkPhase 0 h 0 0)))) :
    momY (langmuirFlow t (mkPhase 0 h 0 0)) < 0 := by
  let z₀ := mkPhase 0 h 0 0
  have hz₀ : z₀ ∈ domain := mem_domain_iff.mpr (by simpa [z₀] using hh)
  have hsol := (isLangmuirSolOn_langmuirFlow z₀ hz₀).mono (Ico_subset_flowInterval_of_isLUB hz₀
    (isLUB_csSup ⟨0, zero_mem_flowInterval hz₀⟩ (bddAbove_flowInterval_yAxis hh)))
  have hcont : ContinuousOn (fun r ↦ 2 * momY (langmuirFlow r z₀)) (Icc 0 t) :=
    continuousOn_const.mul
      (momYCLM.continuous.comp_continuousOn (hsol.mono (Icc_subset_Ico_right ht.2)).continuousOn)
  have hstrict : StrictAntiOn (fun r ↦ 2 * momY (langmuirFlow r z₀)) (Icc 0 t) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 t) hcont
    intro r hr; rw [interior_Icc] at hr
    have hd := (hsol.hasDerivAt_two_mul_momY (mem_of_superset (isOpen_Ioo.mem_nhds hr)
      (Ioo_subset_Ioo_right ht.2.le |>.trans Ioo_subset_Ico_self))).deriv
    rw [hd, accelY_yAxis_eq (posX_langmuirFlow_yAxis r) (hsol.posY_pos ⟨hr.1.le, hr.2.trans ht.2⟩)]
    exact div_neg_of_neg_of_pos (by norm_num)
      (sq_pos_of_pos (hsol.posY_pos ⟨hr.1.le, hr.2.trans ht.2⟩))
  have hlt := hstrict (left_mem_Icc.mpr ht.1.le) (right_mem_Icc.mpr ht.1.le) ht.1
  have h0 : momY (langmuirFlow 0 z₀) = 0 := by simp [z₀]
  linarith

/-- Along the zero-velocity `y`-axis solution, `y(t) → 0` as `t` approaches the finite collision
time `sSup (flowInterval (mkPhase 0 h 0 0))` from below. -/
theorem tendsto_posY_langmuirFlow_yAxis_nhdsLT {h : ℝ} (hh : 0 < h) :
    Tendsto (fun t ↦ posY (langmuirFlow t (mkPhase 0 h 0 0)))
      (𝓝[<] sSup (flowInterval (mkPhase 0 h 0 0))) (𝓝 0) := by
  let z₀ := mkPhase 0 h 0 0
  have hz₀ : z₀ ∈ domain := mem_domain_iff.mpr (by simpa [z₀] using hh)
  have hbdd := bddAbove_flowInterval_yAxis hh
  set b := sSup (flowInterval z₀)
  have hlub := isLUB_csSup ⟨0, zero_mem_flowInterval hz₀⟩ hbdd
  have hbpos := sSup_pos_of_isLUB_flowInterval hz₀ hlub
  have hsol :=
    (isLangmuirSolOn_langmuirFlow z₀ hz₀).mono (Ico_subset_flowInterval_of_isLUB hz₀ hlub)
  let y : ℝ → ℝ := fun t ↦ posY (langmuirFlow t z₀)
  have hy_anti : AntitoneOn y (Ico 0 b) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 b)
    (posYCLM.continuous.comp_continuousOn hsol.continuousOn)
    (fun t ht ↦ (hsol.hasDerivWithinAt_posY (interior_subset ht)).mono interior_subset)
    fun t ht ↦ by linarith [momY_langmuirFlow_yAxis_neg hh (by simpa only [interior_Ico] using ht)]
  let L := sInf (y '' Ico 0 b)
  have hne : (y '' Ico 0 b).Nonempty := ⟨y 0, 0, ⟨le_rfl, hbpos⟩, rfl⟩
  have hL_nn : 0 ≤ L := le_csInf hne (by rintro _ ⟨t, ht, rfl⟩; exact (hsol.posY_pos ht).le)
  have hL_le : ∀ t ∈ Ico 0 b, L ≤ y t := fun t ht ↦
    csInf_le ⟨0, by rintro _ ⟨r, hr, rfl⟩; exact (hsol.posY_pos hr).le⟩ ⟨t, ht, rfl⟩
  have hL_zero : L = 0 := by
    by_contra hL0
    have hLpos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL0)
    obtain ⟨hK_comp, hK_dom⟩ := isCompact_phase_box (yMax := h) (xMax := 0)
      (pSqMax := hamiltonian z₀ + 7 / (2 * L)) hLpos
    obtain ⟨t, ht_notK, ht_nhds⟩ := ((eventually_langmuirFlow_notMem_nhdsLT hz₀ hbdd hK_comp
      hK_dom).and (Ioo_mem_nhdsLT hbpos)).exists
    have ht_Ico : t ∈ Ico 0 b := ⟨ht_nhds.1.le, ht_nhds.2⟩
    apply ht_notK ⟨hL_le t ht_Ico,
      by simpa [y, z₀] using hy_anti ⟨le_rfl, hbpos⟩ ht_Ico ht_nhds.1.le,
      by simpa [z₀] using posX_langmuirFlow_yAxis t, ?_⟩
    have hH := hamiltonian_const_of_isLangmuirSolOn hsol (convex_Ico 0 b) ⟨le_rfl, hbpos⟩ ht_Ico
    have hy_pos := hsol.posY_pos ht_Ico
    have hnorm : ‖(langmuirFlow t z₀).1‖ = posY (langmuirFlow t z₀) := by
      rw [plane_norm_eq, ← posX_eq_fst_zero, ← posY_eq_fst_one, posX_langmuirFlow_yAxis t]
      simp [Real.sqrt_sq hy_pos.le]
    rw [langmuirFlow_zero, hamiltonian_def, potential_def, hnorm, ← posY_eq_fst_one] at hH
    have hdiv : 7 / (2 * y t) ≤ 7 / (2 * L) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith [hL_le t ht_Ico])
    have hpot : -4 / posY (langmuirFlow t z₀) + 1 / (2 * posY (langmuirFlow t z₀)) =
        -(7 / (2 * posY (langmuirFlow t z₀))) := by field_simp [hy_pos.ne']; ring
    rw [hpot] at hH; change ‖(langmuirFlow t z₀).2‖ ^ 2 + -(7 / (2 * y t)) = hamiltonian z₀ at hH
    linarith
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hy₀⟩ := exists_lt_of_csInf_lt hne (by linarith [hL_zero])
  refine ⟨b - t₀, sub_pos.mpr ht₀.2, fun t ht_mem ht_dist ↦ ?_⟩
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_mem)] at ht_dist
  have ht_Ico : t ∈ Ico 0 b := ⟨by linarith [ht₀.1], ht_mem⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (hsol.posY_pos ht_Ico)]
  linarith [hy_anti ht₀ ht_Ico (by linarith)]

/-! ### 4. Wronskian Comparison and `x`-Velocity Stopping Theorem -/

private theorem exists_first_zero_of_exists_zero {f : ℝ → ℝ} {t' : ℝ} (ht' : 0 < t')
    (hf : ContinuousOn f (Icc 0 t')) (hf0 : 0 < f 0) (hft' : f t' = 0) :
    ∃ t₁ ∈ Ioc 0 t', f t₁ = 0 ∧ ∀ t ∈ Ico 0 t₁, 0 < f t := by
  let S : Set ℝ := Icc 0 t' ∩ f ⁻¹' {0}
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  let t₁ := sInf S
  have ht₁ : t₁ ∈ S := (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).csInf_mem
    ⟨t', ⟨ht'.le, le_rfl⟩, hft'⟩ hS_bdd
  refine ⟨t₁, ⟨lt_of_le_of_ne ht₁.1.1 fun h0 ↦ hf0.ne' (h0 ▸ ht₁.2), ht₁.1.2⟩, ht₁.2,
    fun t ht ↦ not_le.mp fun hle ↦ ?_⟩
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' ht.1
    (hf.mono (Icc_subset_Icc_right (ht.2.le.trans ht₁.1.2))) ⟨hle, hf0.le⟩
  exact (not_le.mpr (hs.2.trans_lt ht.2))
    (csInf_le hS_bdd ⟨⟨hs.1, hs.2.trans (ht.2.le.trans ht₁.1.2)⟩, hfs⟩)

/-- Wronskian stopping lemma: if `q(0) = 0`, `q'(0) > 0`, and `q'' ≤ -w² q` whenever `q ≥ 0` on
`[0, π/(2w)]`, then `q'` has a first positive zero `t₁ ∈ (0, π/(2w)]`. -/
theorem wronskian_zero_of_accel_le {q q' q'' : ℝ → ℝ} {w : ℝ} (hw : 0 < w)
    (hq0 : q 0 = 0) (hq'0 : 0 < q' 0)
    (hq : ∀ t ∈ Icc 0 (Real.pi / (2 * w)),
      HasDerivWithinAt q (q' t) (Icc 0 (Real.pi / (2 * w))) t)
    (hq' : ∀ t ∈ Icc 0 (Real.pi / (2 * w)),
      HasDerivWithinAt q' (q'' t) (Icc 0 (Real.pi / (2 * w))) t)
    (hacc : ∀ t ∈ Icc 0 (Real.pi / (2 * w)), 0 ≤ q t → q'' t ≤ -(w ^ 2) * q t) :
    ∃ t₁ ∈ Ioc 0 (Real.pi / (2 * w)), q' t₁ = 0 ∧ ∀ t ∈ Ico 0 t₁, 0 < q' t := by
  let T := Real.pi / (2 * w); have hT_pos : 0 < T := div_pos Real.pi_pos (by linarith)
  have hcont_q : ContinuousOn q (Icc 0 T) := fun t ht ↦ (hq t ht).continuousWithinAt
  have hcont_q' : ContinuousOn q' (Icc 0 T) := fun t ht ↦ (hq' t ht).continuousWithinAt
  have hex_zero : ∃ t ∈ Ioc 0 T, q' t = 0 := by
    by_contra hno; push Not at hno
    have hq'_pos : ∀ t ∈ Icc 0 T, 0 < q' t := fun t ht ↦ not_le.mp fun hle ↦ by
      obtain ⟨s, hs, hsq⟩ :=
        intermediate_value_Icc' ht.1 (hcont_q'.mono (Icc_subset_Icc_right ht.2)) ⟨hle, hq'0.le⟩
      exact hno s ⟨lt_of_le_of_ne hs.1 fun h0 ↦ hq'0.ne' (h0 ▸ hsq), hs.2.trans ht.2⟩ hsq
    have hq_mono : MonotoneOn q (Icc 0 T) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      hcont_q (fun t ht ↦ (hq t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ (hq'_pos t (interior_subset ht)).le)
    let W : ℝ → ℝ := fun t ↦ q' t * Real.sin (w * t) - w * q t * Real.cos (w * t)
    have hW_cont : ContinuousOn W (Icc 0 T) := (hcont_q'.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id)).continuousOn).sub ((continuousOn_const.mul
      hcont_q).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn)
    have hW_anti : AntitoneOn W (Icc 0 T) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      hW_cont (fun t ht ↦ by
        have ht' : t ∈ Icc 0 T := interior_subset ht
        have hW' : HasDerivWithinAt W ((q'' t + w ^ 2 * q t) * Real.sin (w * t)) (Icc 0 T) t := by
          convert ((hq' t ht').mul (by
            convert (((hasDerivAt_id' t).const_mul w).sin).hasDerivWithinAt using 1)).sub
              (((hq t ht').const_mul w).mul (by
                convert (((hasDerivAt_id' t).const_mul w).cos).hasDerivWithinAt using 1)) using 1
          ring
        exact hW'.mono interior_subset) fun t ht ↦ by
          have ht' : t ∈ Icc 0 T := interior_subset ht
          have hq_nn : 0 ≤ q t := by
            simpa [hq0] using hq_mono (left_mem_Icc.mpr hT_pos.le) ht' ht'.1
          have hwt_le : w * t ≤ Real.pi / 2 :=
            (mul_le_mul_of_nonneg_left ht'.2 hw.le).trans_eq (by simp [T]; field_simp [hw.ne'])
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hacc t ht' hq_nn])
            (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hw.le ht'.1)
              (hwt_le.trans (by linarith [Real.pi_pos])))
    have hWT := hW_anti (left_mem_Icc.mpr hT_pos.le) (right_mem_Icc.mpr hT_pos.le) hT_pos.le
    rw [show W 0 = 0 by simp [W, hq0], show W T = q' T by
      simp [W, show w * T = Real.pi / 2 by simp [T]; field_simp [hw.ne']]] at hWT
    exact (hq'_pos T (right_mem_Icc.mpr hT_pos.le)).not_ge hWT
  obtain ⟨t', ht', hqt'⟩ := hex_zero
  obtain ⟨t₁, ht₁, hqt₁, hpos⟩ :=
    exists_first_zero_of_exists_zero ht'.1 (hcont_q'.mono (Icc_subset_Icc_right ht'.2)) hq'0 hqt'
  exact ⟨t₁, ⟨ht₁.1, ht₁.2.trans ht'.2⟩, hqt₁, hpos⟩

/-- Uniform lower bound `γ = (49/4 + 49/4)^{-3/2} = ((49/2) √(49/2))⁻¹` on `1 / ‖q‖³` inside
`hillRegion (-1)`. -/
noncomputable def gammaNegOne : ℝ := 1 / ((49 / 2 : ℝ) * √(49 / 2))

/-- Uniform upper bound `t_max = π / (2 √(8 γ))` on the first `x`-velocity stopping time at energy
`E = -1`. -/
noncomputable def tMaxNegOne : ℝ := Real.pi / (2 * √(8 * gammaNegOne))

theorem gammaNegOne_pos : 0 < gammaNegOne := by unfold gammaNegOne; positivity
theorem tMaxNegOne_pos : 0 < tMaxNegOne := by
  unfold tMaxNegOne; have hγ := gammaNegOne_pos; positivity

private theorem accelX_le_neg_eight_gammaNegOne {q : Plane} (hq : q ∈ hillRegion (-1))
    (hx : 0 ≤ q 0) : accelX q ≤ -(8 * gammaNegOne) * q 0 := by
  have hsq : ‖q‖ ^ 2 ≤ 49 / 2 := mem_hillRegion_neg_one_norm_sq hq
  have hnorm_pos : 0 < ‖q‖ := norm_pos_of_posY hq.1
  have hcube : ‖q‖ ^ 3 ≤ (49 / 2 : ℝ) * √(49 / 2) :=
    (show ‖q‖ ^ 3 = ‖q‖ ^ 2 * ‖q‖ by ring) ▸ mul_le_mul hsq
      ((Real.sqrt_sq hnorm_pos.le).symm ▸ Real.sqrt_le_sqrt hsq) hnorm_pos.le (by positivity)
  have h8 : 8 * gammaNegOne ≤ 8 / ‖q‖ ^ 3 := by
    rw [gammaNegOne, mul_one_div]
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hnorm_pos 3) hcube
  rw [accelX_eq, neg_div]
  have hmul := mul_le_mul_of_nonneg_right h8 hx; rw [div_mul_eq_mul_div] at hmul; linarith

/-- For every initial height `h ∈ (0, 7/2)` at energy `E = -1`, `momX` vanishes for the first
positive time at some `t₁ ∈ (0, tMaxNegOne]` within the maximal interval of existence. -/
theorem exists_first_zero_dotX_neg_one {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) (7 / 2)) :
    ∃ t₁ ∈ Ioc 0 tMaxNegOne, t₁ ∈ flowInterval (langmuirInit (-1) h) ∧
      momX (langmuirFlow t₁ (langmuirInit (-1) h)) = 0 ∧
      ∀ t ∈ Ico 0 t₁, 0 < momX (langmuirFlow t (langmuirInit (-1) h)) := by
  let z₀ := langmuirInit (-1) h
  have hz₀ : z₀ ∈ domain := langmuirInit_mem_domain hh.1
  have h1 : 1 < 7 / (2 * h) := by rw [lt_div_iff₀ (by linarith [hh.1])]; linarith [hh.2]
  have hH0 : hamiltonian z₀ = -1 := hamiltonian_langmuirInit hh.1 (by linarith)
  have hmom0 : 0 < momX (langmuirFlow 0 z₀) := by
    rw [langmuirFlow_zero, momX_langmuirInit]; exact Real.sqrt_pos.mpr (by linarith)
  by_cases htMax : tMaxNegOne ∈ flowInterval z₀
  · have hIcc := Icc_subset_flowInterval_of_mem hz₀ htMax
    have hsol := (isLangmuirSolOn_langmuirFlow z₀ hz₀).mono hIcc
    let w : ℝ := √(8 * gammaNegOne)
    have hw : 0 < w := Real.sqrt_pos.mpr (mul_pos (by norm_num) gammaNegOne_pos)
    have hwsq : w ^ 2 = 8 * gammaNegOne :=
      Real.sq_sqrt (mul_nonneg (by norm_num) gammaNegOne_pos.le)
    obtain ⟨t₁, ht₁, hzero, hpos⟩ := wronskian_zero_of_accel_le hw (by simp [z₀]) (by linarith)
      (fun t ht ↦ hsol.hasDerivWithinAt_posX ht) (fun t ht ↦ hsol.hasDerivWithinAt_two_mul_momX ht)
      (fun t ht hq ↦ hwsq ▸ accelX_le_neg_eight_gammaNegOne (mem_hillRegion_of_isLangmuirSolOn
        hsol (convex_Icc 0 tMaxNegOne) (left_mem_Icc.mpr tMaxNegOne_pos.le)
        (by simpa [langmuirFlow_zero] using hH0) ht) hq)
    exact ⟨t₁, ht₁, hIcc ⟨ht₁.1.le, ht₁.2⟩, by linarith, fun t ht ↦ by linarith [hpos t ht]⟩
  · have hup : ∀ s ∈ flowInterval z₀, s ≤ tMaxNegOne := fun s hs ↦ not_lt.mp fun hlt ↦
      htMax ((flowInterval_ordConnected z₀).out (zero_mem_flowInterval hz₀) hs
        ⟨tMaxNegOne_pos.le, hlt.le⟩)
    have hbdd : BddAbove (flowInterval z₀) := ⟨tMaxNegOne, hup⟩
    have hlub := isLUB_csSup ⟨0, zero_mem_flowInterval hz₀⟩ hbdd
    set b := sSup (flowInterval z₀)
    have hbpos := sSup_pos_of_isLUB_flowInterval hz₀ hlub
    have hb_le : b ≤ tMaxNegOne := csSup_le ⟨0, zero_mem_flowInterval hz₀⟩ hup
    have hIco := Ico_subset_flowInterval_of_isLUB hz₀ hlub
    have hsol := (isLangmuirSolOn_langmuirFlow z₀ hz₀).mono hIco
    have hex_zero : ∃ t' ∈ Ioo 0 b, momX (langmuirFlow t' z₀) = 0 := by
      by_contra hno; push Not at hno
      have hmom_pos : ∀ t ∈ Ico 0 b, 0 < momX (langmuirFlow t z₀) := fun t ht ↦ not_le.mp fun hle ↦
        by obtain ⟨s, hs, hms⟩ := intermediate_value_Icc' ht.1
             (momXCLM.continuous.comp_continuousOn
               (hsol.mono (Icc_subset_Ico_right ht.2)).continuousOn) ⟨hle, hmom0.le⟩
           exact hno s ⟨lt_of_le_of_ne hs.1 fun h0 ↦ hmom0.ne' (h0 ▸ hms), hs.2.trans_lt ht.2⟩ hms
      have hcont_x : ContinuousOn (fun t ↦ posX (langmuirFlow t z₀)) (Ico 0 b) :=
        posXCLM.continuous.comp_continuousOn hsol.continuousOn
      have hx_strict : StrictMonoOn (fun t ↦ posX (langmuirFlow t z₀)) (Ico 0 b) := by
        apply strictMonoOn_of_deriv_pos (convex_Ico 0 b) hcont_x
        intro r hr; rw [interior_Ico] at hr
        have hdx := (posXCLM.hasFDerivAt.comp_hasDerivAt r (hsol.hasDerivAt_of_mem_nhds
          (mem_of_superset (isOpen_Ioo.mem_nhds hr) Ioo_subset_Ico_self))).deriv
        simp only [Function.comp_def, posXCLM_apply, posX_vectorField] at hdx
        rw [hdx]; linarith [hmom_pos r (Ioo_subset_Ico_self hr)]
      let t₀ := b / 2; have ht₀ : t₀ ∈ Ico 0 b := ⟨by positivity, half_lt_self hbpos⟩
      let x₀ := posX (langmuirFlow t₀ z₀)
      have hx₀_pos : 0 < x₀ := by simpa [z₀] using hx_strict ⟨le_rfl, hbpos⟩ ht₀ (half_pos hbpos)
      obtain ⟨hK_comp, hK_dom⟩ := isCompact_phase_box (yMin := x₀ / 8) (yMax := 7 / 2)
        (xMax := 7 / 2) (pSqMax := 4 / x₀) (by positivity)
      obtain ⟨t, ht_notK, ht_nhds⟩ := ((eventually_langmuirFlow_notMem_nhdsLT hz₀ hbdd hK_comp
        hK_dom).and (Ioo_mem_nhdsLT (half_lt_self hbpos))).exists
      have ht_Ico : t ∈ Ico 0 b := ⟨ht₀.1.trans ht_nhds.1.le, ht_nhds.2⟩
      apply ht_notK
      obtain ⟨_, hy_le, hx_le, _⟩ := mem_hillRegion_bounds (by norm_num : (-1 : ℝ) < 0)
        (mem_hillRegion_of_isLangmuirSolOn hsol (convex_Ico 0 b) ⟨le_rfl, hbpos⟩
          (by simpa [langmuirFlow_zero] using hH0) ht_Ico)
      rw [show (-(-1 : ℝ)) = 1 by norm_num, mul_one] at hy_le hx_le
      have hnorm_ge : x₀ ≤ ‖(langmuirFlow t z₀).1‖ :=
        (hx_strict.monotoneOn ht₀ ht_Ico ht_nhds.1.le).trans
          ((le_abs_self _).trans (PiLp.norm_apply_le (langmuirFlow t z₀).1 (0 : Fin 2)))
      have hH := hamiltonian_const_of_isLangmuirSolOn hsol (convex_Ico 0 b) ⟨le_rfl, hbpos⟩ ht_Ico
      rw [langmuirFlow_zero, hH0, hamiltonian_def, potential_def, ← posY_eq_fst_one, neg_div] at hH
      have h4 : 4 / ‖(langmuirFlow t z₀).1‖ ≤ 4 / x₀ :=
        div_le_div_of_nonneg_left (by norm_num) hx₀_pos hnorm_ge
      have hy_pos := posY_langmuirFlow_pos hz₀ (t := t)
      have hy_ge : x₀ / 8 ≤ posY (langmuirFlow t z₀) := by
        have hinv : 1 / (2 * posY (langmuirFlow t z₀)) ≤ 4 / x₀ := by
          linarith [sq_nonneg ‖(langmuirFlow t z₀).2‖]
        rw [div_le_div_iff₀ (by positivity) hx₀_pos] at hinv; linarith
      exact ⟨hy_ge, hy_le, hx_le, by
        linarith [show 0 < 1 / (2 * posY (langmuirFlow t z₀)) by positivity]⟩
    obtain ⟨t', ht', hzero'⟩ := hex_zero
    have hIcc' : Icc 0 t' ⊆ flowInterval z₀ := fun _ hr ↦ hIco ⟨hr.1, hr.2.trans_lt ht'.2⟩
    obtain ⟨t₁, ht₁, hzero, hpos⟩ := exists_first_zero_of_exists_zero ht'.1
      (momXCLM.continuous.comp_continuousOn
        ((isLangmuirSolOn_langmuirFlow z₀ hz₀).mono hIcc').continuousOn) hmom0 hzero'
    exact ⟨t₁, ⟨ht₁.1, ht₁.2.trans (ht'.2.le.trans hb_le)⟩, hIcc' ⟨ht₁.1.le, ht₁.2⟩, hzero, hpos⟩

end Langmuir

end Papers.arxiv_2108_13762

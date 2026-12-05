module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naomichi Hatano, "What is the resonant
   state in open quantum systems?", arXiv:2106.15068 (v1), https://arxiv.org/abs/2106.15068,
   DOI: https://doi.org/10.1088/1742-6596/2038/1/012013. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2106_15068.SiegertSpectrum

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Papers.arxiv_2106_15068.TimeReversalSymmetry

/-!
# Boundary Momentum Flux, Integration by Parts, and `L → ∞` Asymptotics

Formalization of Section 2.4 of Naomichi Hatano, "What is the resonant state in open quantum
systems?" (`arXiv:2106.15068v1`): piecewise integration by parts on `[-L, L]` (Eqs. `(15)`–`(17)`),
1D boundary momentum flux and Eq. `(18)` erratum, 3D box divergence identity and Eq. `(21)`
erratum, bound-state `L → ∞` convergence, scattering-state boundary flux vs. divergence erratum,
and Siegert eigenstate `L → ∞` asymptotics.

## Main declarations

- `truncatedKineticMatrixElem`, `momentumOp1D`, `ibp_piecewise_of_hasDerivAt_off_finite`,
  `truncatedKineticMatrixElem_ibp`, `truncatedKineticMatrixElem_ibp_two_points`,
  `im_truncatedKineticMatrixElem_eq`, `momentumFlux_re_eq_hbar_mul_probCurrent_diff`,
  `erratum_eq170_missing_hbar`.
- `pt3`, `partialDeriv3D`, `laplacian3D`, `gradNormSq3D`, `box3DBoundaryFlux`,
  `box3DMomentumFlux`, `box3D_laplacian_ibp`, `im_box3D_laplacian_eq`,
  `erratum_eq200_missing_psi_conj`.
- `boundState_ibp_tendsto`, `scatteringState_boundary_eq`, `scatteringState_flux_eq_zero`,
  `scatteringState_boundaryFlux_and_integral_diverge`,
  `erratum_scattering_boundary_and_integral_diverge`, `siegertState_boundaryFlux_formula`,
  `siegertState_momentumFlux_re_formula`, `resonantState_boundaryFlux_tendsto_atTop`,
  `antiResonantState_boundaryFlux_tendsto_atBot`, `imagAxisSiegert_boundaryFlux_eq_zero`.

## Source correspondence

Formalizes Section 2.4, Eqs. `(15)`–`(21)` (``–``), of Naomichi Hatano,
*"What is the resonant state in open quantum systems?"*, `arXiv:2106.15068v1`
(`hatano_updated.tex`).

## Formalization Notes

- Eq. `(18)` (``): omits factor `ℏ` in `Re([ψ* p̂ ψ]_{-L}^L) = ℏ Im([ψ* ψ']_{-L}^L)`
  (`erratum_eq170_missing_hbar`); repaired by `momentumFlux_re_eq_hbar_mul_probCurrent_diff`.
- Eq. `(21)` (``): omits factor `ψ*` in the 3D surface integral
  (`erratum_eq200_missing_psi_conj`); repaired by `box3D_laplacian_ibp` and `im_box3D_laplacian_eq`.
- `L → ∞` scattering asymptotics: complex boundary flux oscillates without tending to `0` and
  `Re ⟨d²/dx²⟩_L → -∞` (`erratum_scattering_boundary_and_integral_diverge`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_15068

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace Topology

/-! ## Piecewise calculus helpers -/

private def pw3 (ℓ : ℝ) (fL fM fR : ℝ → ℂ) (x : ℝ) : ℂ :=
  if x < -ℓ then fL x else if x ≤ ℓ then fM x else fR x

private lemma pw3_left {ℓ : ℝ} {fL fM fR : ℝ → ℂ} (hℓ : 0 < ℓ) (h1 : fL (-ℓ) = fM (-ℓ))
    {x : ℝ} (hx : x ≤ -ℓ) : pw3 ℓ fL fM fR x = fL x := by
  rcases lt_or_eq_of_le hx with h | rfl <;> simp [pw3, *, show -ℓ ≤ ℓ by linarith]

private lemma pw3_mid {ℓ : ℝ} {fL fM fR : ℝ → ℂ} {x : ℝ} (hx : x ∈ Icc (-ℓ) ℓ) :
    pw3 ℓ fL fM fR x = fM x := by simp [pw3, not_lt.mpr hx.1, hx.2]

private lemma pw3_right {ℓ : ℝ} {fL fM fR : ℝ → ℂ} (hℓ : 0 < ℓ) (h2 : fM ℓ = fR ℓ)
    {x : ℝ} (hx : ℓ ≤ x) : pw3 ℓ fL fM fR x = fR x := by
  rcases lt_or_eq_of_le hx with h | rfl
  · simp [pw3, show ¬ x < -ℓ by linarith, show ¬ x ≤ ℓ by linarith]
  · simp [pw3, show ¬ ℓ < -ℓ by linarith, h2]

private lemma union_Iic_Icc_Ici (a : ℝ) : Iic (-a) ∪ (Icc (-a) a ∪ Ici a) = univ := by
  ext x; simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
  exact (le_total x (-a)).elim Or.inl fun h ↦
    (le_total x a).elim (fun h' ↦ Or.inr (Or.inl ⟨h, h'⟩)) (Or.inr ∘ Or.inr)

private lemma pw3_continuous {ℓ : ℝ} {fL fM fR : ℝ → ℂ} (hℓ : 0 < ℓ)
    (hL : Continuous fL) (hM : Continuous fM) (hR : Continuous fR)
    (h1 : fL (-ℓ) = fM (-ℓ)) (h2 : fM ℓ = fR ℓ) : Continuous (pw3 ℓ fL fM fR) := by
  have hU := (hL.continuousOn.congr fun _ hx ↦ pw3_left hℓ h1 hx).union_of_isClosed
    ((hM.continuousOn.congr fun _ hx ↦ pw3_mid hx).union_of_isClosed
      (hR.continuousOn.congr fun _ hx ↦ pw3_right hℓ h2 hx) isClosed_Icc isClosed_Ici)
    isClosed_Iic (isClosed_Icc.union isClosed_Ici)
  rw [union_Iic_Icc_Ici] at hU; exact continuousOn_univ.mp hU

private lemma pw3_hasDerivAt_off {ℓ : ℝ} {fL fM fR gL gM gR : ℝ → ℂ} (hℓ : 0 < ℓ)
    (hL : ∀ x, HasDerivAt fL (gL x) x) (hM : ∀ x, HasDerivAt fM (gM x) x)
    (hR : ∀ x, HasDerivAt fR (gR x) x) (hv1 : fL (-ℓ) = fM (-ℓ)) (hv2 : fM ℓ = fR ℓ) :
    ∀ x ∈ ({-ℓ, ℓ}ᶜ : Set ℝ), HasDerivAt (pw3 ℓ fL fM fR) (pw3 ℓ gL gM gR x) x := fun x hx ↦ by
  have hx_ne : x ≠ -ℓ ∧ x ≠ ℓ := by simpa using hx
  rcases lt_or_gt_of_ne hx_ne.1 with hx1 | hx2
  · exact ((hL x).congr_of_eventuallyEq (eventually_of_mem (isOpen_Iio.mem_nhds hx1)
      fun _ hy ↦ pw3_left hℓ hv1 hy.le)).congr_deriv (by simp [pw3, hx1])
  · rcases lt_or_gt_of_ne hx_ne.2 with hx3 | hx4
    · exact ((hM x).congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hx2, hx3⟩)
        fun _ hy ↦ pw3_mid ⟨hy.1.le, hy.2.le⟩)).congr_deriv
        (by simp [pw3, not_lt.mpr hx2.le, hx3.le])
    · exact ((hR x).congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioi.mem_nhds hx4)
        fun _ hy ↦ pw3_right hℓ hv2 hy.le)).congr_deriv
        (by simp [pw3, show ¬ x < -ℓ by linarith, show ¬ x ≤ ℓ by linarith])

private lemma pw3_hasDerivAt {ℓ : ℝ} {fL fM fR gL gM gR : ℝ → ℂ} (hℓ : 0 < ℓ)
    (hL : ∀ x, HasDerivAt fL (gL x) x) (hM : ∀ x, HasDerivAt fM (gM x) x)
    (hR : ∀ x, HasDerivAt fR (gR x) x) (hv1 : fL (-ℓ) = fM (-ℓ)) (hv2 : fM ℓ = fR ℓ)
    (hd1 : gL (-ℓ) = gM (-ℓ)) (hd2 : gM ℓ = gR ℓ) :
    ∀ x, HasDerivAt (pw3 ℓ fL fM fR) (pw3 ℓ gL gM gR x) x := fun x ↦ by
  by_cases hx : x ∈ ({-ℓ, ℓ}ᶜ : Set ℝ)
  · exact pw3_hasDerivAt_off hℓ hL hM hR hv1 hv2 x hx
  · have hglue : ∀ {p : ℝ} {d : ℂ}, HasDerivWithinAt (pw3 ℓ fL fM fR) d (Iic p) p →
        HasDerivWithinAt (pw3 ℓ fL fM fR) d (Ici p) p → HasDerivAt (pw3 ℓ fL fM fR) d p :=
      fun h1 h2 ↦ hasDerivWithinAt_univ.mp (by simpa [Set.Iic_union_Ici] using h1.union h2)
    have hx_eq : x = -ℓ ∨ x = ℓ := by
      by_contra h
      exact hx (by simp_all [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff])
    rcases hx_eq with hxl | hxl
    · rw [hxl]
      refine hglue ?_ ?_
      · rw [pw3_left hℓ hd1 le_rfl]
        exact (hL (-ℓ)).hasDerivWithinAt.congr (fun _ hy ↦ pw3_left hℓ hv1 hy)
          (pw3_left hℓ hv1 le_rfl)
      · rw [pw3_mid ⟨le_rfl, by linarith⟩]
        refine (hM (-ℓ)).hasDerivWithinAt.congr_of_eventuallyEq ?_ (pw3_mid ⟨le_rfl, by linarith⟩)
        filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by linarith : -ℓ < ℓ)),
          self_mem_nhdsWithin] with y hy1 hy2; exact pw3_mid ⟨hy2, hy1.le⟩
    · rw [hxl]
      refine hglue ?_ ?_
      · rw [pw3_mid ⟨by linarith, le_rfl⟩]
        refine (hM ℓ).hasDerivWithinAt.congr_of_eventuallyEq ?_ (pw3_mid ⟨by linarith, le_rfl⟩)
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by linarith : -ℓ < ℓ)),
          self_mem_nhdsWithin] with y hy1 hy2; exact pw3_mid ⟨hy1.le, hy2⟩
      · rw [pw3_right hℓ hd2 le_rfl]
        exact (hR ℓ).hasDerivWithinAt.congr (fun _ hy ↦ pw3_right hℓ hv2 hy)
          (pw3_right hℓ hv2 le_rfl)

private lemma hasDerivAt_cexp_const_ofReal (a : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (a * (y : ℂ))) (a * Complex.exp (a * (x : ℂ))) x := by
  simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul a).cexp

/-! ## Section 2.4: Integration by parts, boundary momentum flux, and `L → ∞` errata -/

section IntegrationByPartsAndFlux

/-- Truncated second-derivative matrix element `∫_{-L}^L ψ(x)* ψ''(x) dx`. -/
def truncatedKineticMatrixElem (ψ ψ'' : ℝ → ℂ) (L : ℝ) : ℂ :=
  ∫ x in (-L)..L, star (ψ x) * ψ'' x

/-- Defining equation for `truncatedKineticMatrixElem`. -/
theorem truncatedKineticMatrixElem_def (ψ ψ'' : ℝ → ℂ) :
    truncatedKineticMatrixElem ψ ψ'' = fun L ↦ ∫ x in (-L)..L, star (ψ x) * ψ'' x := by
  ext L; rw [truncatedKineticMatrixElem]

/-- Pointwise evaluation of `truncatedKineticMatrixElem`. -/
@[simp] theorem truncatedKineticMatrixElem_apply (ψ ψ'' : ℝ → ℂ) (L : ℝ) :
    truncatedKineticMatrixElem ψ ψ'' L = ∫ x in (-L)..L, star (ψ x) * ψ'' x := by
  rw [truncatedKineticMatrixElem]

/-- 1D quantum momentum operator `(p̂ ψ')(x) = (ℏ / i) ψ'(x)`. -/
def momentumOp1D (ℏ : ℝ) (ψ' : ℝ → ℂ) (x : ℝ) : ℂ := ((ℏ : ℂ) / Complex.I) * ψ' x

/-- Defining equation for `momentumOp1D`. -/
theorem momentumOp1D_def (ℏ : ℝ) (ψ' : ℝ → ℂ) :
    momentumOp1D ℏ ψ' = fun x ↦ ((ℏ : ℂ) / Complex.I) * ψ' x := by ext x; rw [momentumOp1D]

/-- Pointwise evaluation of `momentumOp1D`. -/
@[simp] theorem momentumOp1D_apply (ℏ : ℝ) (ψ' : ℝ → ℂ) (x : ℝ) :
    momentumOp1D ℏ ψ' x = ((ℏ : ℂ) / Complex.I) * ψ' x := by rw [momentumOp1D]

/-- Piecewise integration by parts on `[a, b]` (`a ≤ b`) allowing `HasDerivAt` to fail at
a finite set `S : Finset ℝ`. -/
theorem ibp_piecewise_of_hasDerivAt_off_finite
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {u v u' v' : ℝ → A} {a b : ℝ} (hab : a ≤ b) (S : Finset ℝ)
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (huu' : ∀ x ∈ Ioo a b \ (S : Set ℝ), HasDerivAt u (u' x) x)
    (hvv' : ∀ x ∈ Ioo a b \ (S : Set ℝ), HasDerivAt v (v' x) x)
    (hu' : IntervalIntegrable u' volume a b) (hv' : IntervalIntegrable v' volume a b) :
    ∫ x in a..b, u x * v' x = u b * v b - u a * v a - ∫ x in a..b, u' x * v x := by
  classical
  have hmain : ∀ n : ℕ, ∀ a b : ℝ, a ≤ b → (S.filter (· ∈ Ioo a b)).card = n →
      ContinuousOn u (Icc a b) → ContinuousOn v (Icc a b) →
      (∀ x ∈ Ioo a b \ (S : Set ℝ), HasDerivAt u (u' x) x) →
      (∀ x ∈ Ioo a b \ (S : Set ℝ), HasDerivAt v (v' x) x) →
      IntervalIntegrable u' volume a b → IntervalIntegrable v' volume a b →
      ∫ x in a..b, u x * v' x = u b * v b - u a * v a - ∫ x in a..b, u' x * v x := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b hab hcard hu hv huu' hvv' hu' hv'
      by_cases hempty : (S.filter (· ∈ Ioo a b)).card = 0
      · have hsub : Ioo a b \ (S : Set ℝ) = Ioo a b := by
          ext x; refine ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, fun hS ↦ ?_⟩⟩
          exact (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hS, hx⟩⟩).ne' hempty
        rw [hsub] at huu' hvv'; rw [← uIcc_of_le hab] at hu hv
        exact intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu hv
          (by simpa [min_eq_left hab, max_eq_right hab] using huu')
          (by simpa [min_eq_left hab, max_eq_right hab] using hvv') hu' hv'
      · obtain ⟨c, hc⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hempty)
        obtain ⟨_, hac, hcb⟩ := Finset.mem_filter.mp hc
        have hlt : ∀ {a' b' : ℝ}, Ioo a' b' ⊆ Ioo a b → c ∉ Ioo a' b' →
            (S.filter (· ∈ Ioo a' b')).card < n := fun hsub hc' ↦ hcard ▸ Finset.card_lt_card
          ((Finset.ssubset_iff_of_subset fun _ hy ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hy).1, hsub (Finset.mem_filter.mp hy).2⟩).mpr
            ⟨c, hc, fun h ↦ hc' (Finset.mem_filter.mp h).2⟩)
        have hIccL : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hcb.le
        have hIccR : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hac.le
        have hseg : ∀ {p q : ℝ} (hpq : p ≤ q) (hsub : Icc p q ⊆ Icc a b),
            IntervalIntegrable u' volume p q ∧ IntervalIntegrable v' volume p q := by
          intro p q hpq hsub
          have hs : uIcc p q ⊆ uIcc a b := by rw [uIcc_of_le hpq, uIcc_of_le hab]; exact hsub
          exact ⟨hu'.mono_set hs, hv'.mono_set hs⟩
        obtain ⟨hu'L, hv'L⟩ := hseg hac.le hIccL; obtain ⟨hu'R, hv'R⟩ := hseg hcb.le hIccR
        have hL := ih _ (hlt (Ioo_subset_Ioo_right hcb.le) fun h ↦ lt_irrefl c h.2) a c hac.le rfl
          (hu.mono hIccL) (hv.mono hIccL) (fun x hx ↦ huu' x ⟨Ioo_subset_Ioo_right hcb.le hx.1,
            hx.2⟩) (fun x hx ↦ hvv' x ⟨Ioo_subset_Ioo_right hcb.le hx.1, hx.2⟩) hu'L hv'L
        have hR := ih _ (hlt (Ioo_subset_Ioo_left hac.le) fun h ↦ lt_irrefl c h.1) c b hcb.le rfl
          (hu.mono hIccR) (hv.mono hIccR) (fun x hx ↦ huu' x ⟨Ioo_subset_Ioo_left hac.le hx.1,
            hx.2⟩) (fun x hx ↦ hvv' x ⟨Ioo_subset_Ioo_left hac.le hx.1, hx.2⟩) hu'R hv'R
        rw [← intervalIntegral.integral_add_adjacent_intervals
            (hv'L.continuousOn_mul (by rw [uIcc_of_le hac.le]; exact hu.mono hIccL))
            (hv'R.continuousOn_mul (by rw [uIcc_of_le hcb.le]; exact hu.mono hIccR)),
          hL, hR, ← intervalIntegral.integral_add_adjacent_intervals
            (hu'L.mul_continuousOn (by rw [uIcc_of_le hac.le]; exact hv.mono hIccL))
            (hu'R.mul_continuousOn (by rw [uIcc_of_le hcb.le]; exact hv.mono hIccR))]
        abel
  exact hmain _ a b hab rfl hu hv huu' hvv' hu' hv'

/-- Integration by parts for `truncatedKineticMatrixElem` off a finite set `S`. -/
theorem truncatedKineticMatrixElem_ibp {ψ ψ' ψ'' : ℝ → ℂ} {L : ℝ} (hL : 0 ≤ L) (S : Finset ℝ)
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) (hcont' : Continuous ψ')
    (hψ' : ∀ x ∈ Ioo (-L) L \ (S : Set ℝ), HasDerivAt ψ' (ψ'' x) x)
    (hint : IntervalIntegrable ψ'' volume (-L) L) :
    truncatedKineticMatrixElem ψ ψ'' L =
      (star (ψ L) * ψ' L - star (ψ (-L)) * ψ' (-L)) -
        ∫ x in (-L)..L, ((‖ψ' x‖ ^ 2 : ℝ) : ℂ) := by
  have hcont_ψ : Continuous ψ := continuous_iff_continuousAt.mpr fun x ↦ (hψ x).continuousAt
  rw [truncatedKineticMatrixElem_apply, ibp_piecewise_of_hasDerivAt_off_finite
    (u := fun x ↦ star (ψ x)) (v := ψ') (u' := fun x ↦ star (ψ' x)) (v' := ψ'')
    (by linarith : -L ≤ L) S hcont_ψ.star.continuousOn hcont'.continuousOn
    (fun x _ ↦ (hψ x).star) hψ'
    (hcont'.star.continuousOn.intervalIntegrable_of_Icc (by linarith)) hint]
  congr 1; refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]

/-- Specialization of `truncatedKineticMatrixElem_ibp` to exception set `{-ℓ, ℓ}`. -/
theorem truncatedKineticMatrixElem_ibp_two_points {ψ ψ' ψ'' : ℝ → ℂ} {ℓ L : ℝ} (hL : 0 ≤ L)
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) (hcont' : Continuous ψ')
    (hψ' : ∀ x ∈ Ioo (-L) L \ ({-ℓ, ℓ} : Set ℝ), HasDerivAt ψ' (ψ'' x) x)
    (hint : IntervalIntegrable ψ'' volume (-L) L) :
    truncatedKineticMatrixElem ψ ψ'' L =
      (star (ψ L) * ψ' L - star (ψ (-L)) * ψ' (-L)) -
        ∫ x in (-L)..L, ((‖ψ' x‖ ^ 2 : ℝ) : ℂ) :=
  truncatedKineticMatrixElem_ibp hL ({-ℓ, ℓ} : Finset ℝ) hψ hcont'
    (by simpa [Finset.coe_insert, Finset.coe_singleton] using hψ') hint

/-- Imaginary part of `⟨d²/dx²⟩_L` equals the imaginary part of the boundary Wronskian term. -/
theorem im_truncatedKineticMatrixElem_eq {ψ ψ' ψ'' : ℝ → ℂ} {L : ℝ} (hL : 0 ≤ L)
    (S : Finset ℝ) (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) (hcont' : Continuous ψ')
    (hψ' : ∀ x ∈ Ioo (-L) L \ (S : Set ℝ), HasDerivAt ψ' (ψ'' x) x)
    (hint : IntervalIntegrable ψ'' volume (-L) L) :
    (truncatedKineticMatrixElem ψ ψ'' L).im =
      (star (ψ L) * ψ' L - star (ψ (-L)) * ψ' (-L)).im := by
  rw [truncatedKineticMatrixElem_ibp hL S hψ hcont' hψ' hint, Complex.sub_im,
    intervalIntegral.integral_ofReal, Complex.ofReal_im, sub_zero]

/-- Real part of the boundary momentum flux equals `ℏ` times the probability current difference
and `ℏ` times `(star (ψ L) * ψ' L - star (ψ (-L)) * ψ' (-L)).im`. -/
theorem momentumFlux_re_eq_hbar_mul_probCurrent_diff (ℏ : ℝ) (ψ ψ' : ℝ → ℂ) (L : ℝ) :
    (star (ψ L) * momentumOp1D ℏ ψ' L - star (ψ (-L)) * momentumOp1D ℏ ψ' (-L)).re =
      ℏ * (probCurrent ψ ψ' L - probCurrent ψ ψ' (-L)) ∧
    ℏ * (probCurrent ψ ψ' L - probCurrent ψ ψ' (-L)) =
      ℏ * (star (ψ L) * ψ' L - star (ψ (-L)) * ψ' (-L)).im := by
  have hterm : ∀ x : ℝ, (star (ψ x) * momentumOp1D ℏ ψ' x).re = ℏ * probCurrent ψ ψ' x :=
    fun x ↦ by
      rw [momentumOp1D_apply, probCurrent_apply, show star (ψ x) * (((ℏ : ℂ) / Complex.I) * ψ' x)
        = (-Complex.I * (ℏ : ℂ)) * (star (ψ x) * ψ' x) by
        field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring]
      simp [Complex.mul_re]
  exact ⟨by rw [Complex.sub_re, hterm L, hterm (-L), mul_sub],
    by simp only [probCurrent_apply, Complex.sub_im]⟩

/-- Counterexample showing that omitting `ℏ` in the relation between `Im [ψ* ψ']_{-L}^L`
and `Re [ψ* p̂ ψ]_{-L}^L` fails in general: for `ℏ = 2` and a smooth outgoing wave
(`HasSiegertBC ψ 1 1 1 1`) at `L = 1`, `2 ≠ 4`. -/
theorem erratum_eq170_missing_hbar :
    ∃ (ψ ψ' : ℝ → ℂ), (∀ x, HasDerivAt ψ (ψ' x) x) ∧ Continuous ψ' ∧
      HasSiegertBC ψ 1 1 1 1 ∧
      (star (ψ 1) * ψ' 1 - star (ψ (-1)) * ψ' (-1)).im ≠
        (star (ψ 1) * momentumOp1D 2 ψ' 1 - star (ψ (-1)) * momentumOp1D 2 ψ' (-1)).re := by
  let fL : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * (x : ℂ))
  let fM : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (((x : ℂ) ^ 2 + 1) / 2))
  let fR : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (x : ℂ))
  let gL : ℝ → ℂ := fun x ↦ -Complex.I * Complex.exp (-Complex.I * (x : ℂ))
  let gM : ℝ → ℂ := fun x ↦ Complex.I * (x : ℂ) * Complex.exp (Complex.I * (((x : ℂ) ^ 2 + 1) / 2))
  let gR : ℝ → ℂ := fun x ↦ Complex.I * Complex.exp (Complex.I * (x : ℂ))
  have hv1 : fL (-1) = fM (-1) := by dsimp only [fL, fM]; congr 1; push_cast; ring
  have hv2 : fM 1 = fR 1 := by dsimp only [fM, fR]; congr 1; push_cast; ring
  have hd1 : gL (-1) = gM (-1) := by dsimp only [gL, gM]; push_cast; ring_nf
  have hd2 : gM 1 = gR 1 := by dsimp only [gM, gR]; push_cast; ring_nf
  have hfM : ∀ x, HasDerivAt fM (gM x) x := fun x ↦
    ((((Complex.ofRealCLM.hasDerivAt (x := x)).pow 2).add_const (1 : ℂ)).div_const
      2 |>.const_mul Complex.I).cexp.congr_deriv (by simp [gM, Complex.ofRealCLM_apply]; ring)
  let ψ := pw3 1 fL fM fR; let ψ' := pw3 1 gL gM gR
  have hbc : HasSiegertBC ψ 1 1 1 1 := (hasSiegertBC_iff _ _ _ _ _).mpr
    ⟨fun x hx ↦ by dsimp only [ψ]; rw [pw3_left one_pos hv1 hx]; simp [fL],
     fun x hx ↦ by dsimp only [ψ]; rw [pw3_right one_pos hv2 hx]; simp [fR]⟩
  refine ⟨ψ, ψ', pw3_hasDerivAt one_pos (hasDerivAt_cexp_const_ofReal _) hfM
      (hasDerivAt_cexp_const_ofReal _) hv1 hv2 hd1 hd2,
    pw3_continuous one_pos (by fun_prop) (by fun_prop) (by fun_prop) hd1 hd2, hbc, ?_⟩
  have hstar : star (Complex.exp Complex.I) * Complex.exp Complex.I = 1 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      show ‖Complex.exp Complex.I‖ = 1 by simpa using Complex.norm_exp_ofReal_mul_I 1]; simp
  have h1 : ψ 1 = Complex.exp Complex.I := by
    dsimp only [ψ]; rw [pw3_right one_pos hv2 le_rfl]; simp [fR]
  have h2 : ψ (-1) = Complex.exp Complex.I := by
    dsimp only [ψ]; rw [pw3_left one_pos hv1 le_rfl]; simp [fL]
  have h3 : ψ' 1 = Complex.I * Complex.exp Complex.I := by
    dsimp only [ψ']; rw [pw3_right one_pos hd2 le_rfl]; simp [gR]
  have h4 : ψ' (-1) = -Complex.I * Complex.exp Complex.I := by
    dsimp only [ψ']; rw [pw3_left one_pos hd1 le_rfl]; simp [gL]
  have hIm : (star (ψ 1) * ψ' 1 - star (ψ (-1)) * ψ' (-1)).im = 2 := by
    rw [h1, h2, h3, h4, show star (Complex.exp Complex.I) * (Complex.I * Complex.exp Complex.I) -
      star (Complex.exp Complex.I) * (-Complex.I * Complex.exp Complex.I) =
      2 * Complex.I * (star (Complex.exp Complex.I) * Complex.exp Complex.I) by ring, hstar]
    norm_num
  rw [(momentumFlux_re_eq_hbar_mul_probCurrent_diff 2 ψ ψ' 1).1.trans
    (momentumFlux_re_eq_hbar_mul_probCurrent_diff 2 ψ ψ' 1).2, hIm]; norm_num

/-! ### 3D box divergence identity (`eq200`) -/

/-- Point `(x, y, z)` in `EuclideanSpace ℝ (Fin 3)`. -/
def pt3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  x • EuclideanSpace.single (0 : Fin 3) 1 + y • EuclideanSpace.single (1 : Fin 3) 1 +
    z • EuclideanSpace.single (2 : Fin 3) 1

/-- Defining equation for `pt3`. -/
theorem pt3_def :
    pt3 = fun x y z ↦ x • EuclideanSpace.single (0 : Fin 3) 1 +
      y • EuclideanSpace.single (1 : Fin 3) 1 + z • EuclideanSpace.single (2 : Fin 3) 1 := by
  ext x y z i; rw [pt3]

/-- Evaluation of `pt3` on standard coordinates. -/
@[simp]
theorem pt3_apply (x y z : ℝ) (i : Fin 3) :
    pt3 x y z i = if i = 0 then x else if i = 1 then y else z := by
  rw [pt3_def]; fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply]

/-- `i`-th partial derivative of `ψ : EuclideanSpace ℝ (Fin 3) → ℂ`. -/
def partialDeriv3D (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (i : Fin 3)
    (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  fderiv ℝ ψ p (EuclideanSpace.single i 1)

/-- Defining equation for `partialDeriv3D`. -/
theorem partialDeriv3D_def (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (i : Fin 3) :
    partialDeriv3D ψ i = fun p ↦ fderiv ℝ ψ p (EuclideanSpace.single i 1) := by
  ext p; rw [partialDeriv3D]

/-- Pointwise evaluation of `partialDeriv3D`. -/
@[simp]
theorem partialDeriv3D_apply (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (i : Fin 3)
    (p : EuclideanSpace ℝ (Fin 3)) :
    partialDeriv3D ψ i p = fderiv ℝ ψ p (EuclideanSpace.single i 1) := by
  rw [partialDeriv3D]

/-- 3D Laplacian `∇² ψ = ∂₀² ψ + ∂₁² ψ + ∂₂² ψ`. -/
def laplacian3D (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∑ i : Fin 3, partialDeriv3D (partialDeriv3D ψ i) i p

/-- Defining equation for `laplacian3D`. -/
theorem laplacian3D_def (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) :
    laplacian3D ψ = fun p ↦ ∑ i : Fin 3, partialDeriv3D (partialDeriv3D ψ i) i p := by
  ext p; rw [laplacian3D]

/-- Pointwise evaluation of `laplacian3D`. -/
@[simp]
theorem laplacian3D_apply (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (p : EuclideanSpace ℝ (Fin 3)) :
    laplacian3D ψ p = ∑ i : Fin 3, partialDeriv3D (partialDeriv3D ψ i) i p := by
  rw [laplacian3D]

/-- Squared Euclidean norm `‖∇ψ‖^2 = ∑ i, ‖∂ᵢ ψ‖^2`. -/
def gradNormSq3D (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 3, ‖partialDeriv3D ψ i p‖ ^ 2

/-- Defining equation for `gradNormSq3D`. -/
theorem gradNormSq3D_def (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) :
    gradNormSq3D ψ = fun p ↦ ∑ i : Fin 3, ‖partialDeriv3D ψ i p‖ ^ 2 := by
  ext p; rw [gradNormSq3D]

/-- Pointwise evaluation of `gradNormSq3D`. -/
@[simp]
theorem gradNormSq3D_apply (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (p : EuclideanSpace ℝ (Fin 3)) :
    gradNormSq3D ψ p = ∑ i : Fin 3, ‖partialDeriv3D ψ i p‖ ^ 2 := by
  rw [gradNormSq3D]

/-- Outward surface flux `∫_{∂([-L,L]^3)} ψ* (∇ψ · n⃗) dS` on the 6 faces of `[-L, L]^3`. -/
def box3DBoundaryFlux (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (L : ℝ) : ℂ :=
  (∫ y in (-L)..L, ∫ z in (-L)..L, star (ψ (pt3 L y z)) * partialDeriv3D ψ 0 (pt3 L y z) -
    star (ψ (pt3 (-L) y z)) * partialDeriv3D ψ 0 (pt3 (-L) y z)) +
  (∫ x in (-L)..L, ∫ z in (-L)..L, star (ψ (pt3 x L z)) * partialDeriv3D ψ 1 (pt3 x L z) -
    star (ψ (pt3 x (-L) z)) * partialDeriv3D ψ 1 (pt3 x (-L) z)) +
  (∫ x in (-L)..L, ∫ y in (-L)..L, star (ψ (pt3 x y L)) * partialDeriv3D ψ 2 (pt3 x y L) -
    star (ψ (pt3 x y (-L))) * partialDeriv3D ψ 2 (pt3 x y (-L)))

/-- Defining equation for `box3DBoundaryFlux`. -/
theorem box3DBoundaryFlux_def (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) :
    box3DBoundaryFlux ψ = fun L ↦
      (∫ y in (-L)..L, ∫ z in (-L)..L, star (ψ (pt3 L y z)) * partialDeriv3D ψ 0 (pt3 L y z) -
        star (ψ (pt3 (-L) y z)) * partialDeriv3D ψ 0 (pt3 (-L) y z)) +
      (∫ x in (-L)..L, ∫ z in (-L)..L, star (ψ (pt3 x L z)) * partialDeriv3D ψ 1 (pt3 x L z) -
        star (ψ (pt3 x (-L) z)) * partialDeriv3D ψ 1 (pt3 x (-L) z)) +
      (∫ x in (-L)..L, ∫ y in (-L)..L, star (ψ (pt3 x y L)) * partialDeriv3D ψ 2 (pt3 x y L) -
        star (ψ (pt3 x y (-L))) * partialDeriv3D ψ 2 (pt3 x y (-L))) := by
  ext L; rw [box3DBoundaryFlux]

/-- Pointwise evaluation of `box3DBoundaryFlux`. -/
@[simp]
theorem box3DBoundaryFlux_apply (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (L : ℝ) :
    box3DBoundaryFlux ψ L =
      (∫ y in (-L)..L, ∫ z in (-L)..L, star (ψ (pt3 L y z)) * partialDeriv3D ψ 0 (pt3 L y z) -
        star (ψ (pt3 (-L) y z)) * partialDeriv3D ψ 0 (pt3 (-L) y z)) +
      (∫ x in (-L)..L, ∫ z in (-L)..L, star (ψ (pt3 x L z)) * partialDeriv3D ψ 1 (pt3 x L z) -
        star (ψ (pt3 x (-L) z)) * partialDeriv3D ψ 1 (pt3 x (-L) z)) +
      (∫ x in (-L)..L, ∫ y in (-L)..L, star (ψ (pt3 x y L)) * partialDeriv3D ψ 2 (pt3 x y L) -
        star (ψ (pt3 x y (-L))) * partialDeriv3D ψ 2 (pt3 x y (-L))) := by
  rw [box3DBoundaryFlux]

/-- 3D surface momentum flux `((ℏ : ℂ) / I) * box3DBoundaryFlux ψ L` on the faces of `[-L, L]^3`. -/
def box3DMomentumFlux (ℏ : ℝ) (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (L : ℝ) : ℂ :=
  ((ℏ : ℂ) / Complex.I) * box3DBoundaryFlux ψ L

/-- Defining equation for `box3DMomentumFlux`. -/
theorem box3DMomentumFlux_def (ℏ : ℝ) (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) :
    box3DMomentumFlux ℏ ψ = fun L ↦ ((ℏ : ℂ) / Complex.I) * box3DBoundaryFlux ψ L := by
  ext L; rw [box3DMomentumFlux]

/-- Pointwise evaluation of `box3DMomentumFlux`. -/
@[simp]
theorem box3DMomentumFlux_apply (ℏ : ℝ) (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (L : ℝ) :
    box3DMomentumFlux ℏ ψ L = ((ℏ : ℂ) / Complex.I) * box3DBoundaryFlux ψ L := by
  rw [box3DMomentumFlux]

private lemma continuous_pt3 : Continuous (fun p : ℝ × ℝ × ℝ ↦ pt3 p.1 p.2.1 p.2.2) := by
  simp_rw [pt3_def]
  exact ((continuous_fst.smul continuous_const).add
    ((continuous_fst.comp continuous_snd).smul continuous_const)).add
    ((continuous_snd.comp continuous_snd).smul continuous_const)

private lemma contDiff_partialDeriv3D {ψ : EuclideanSpace ℝ (Fin 3) → ℂ} (hψ : ContDiff ℝ 2 ψ)
    (i : Fin 3) : ContDiff ℝ 1 (partialDeriv3D ψ i) := by
  rw [partialDeriv3D_def]
  exact (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp
    (hψ.fderiv_right (by norm_num))

private lemma hasDerivAt_pt3_axis (i : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ v + s • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) t := by
  simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add v

private lemma box3D_axis_ibp {ψ : EuclideanSpace ℝ (Fin 3) → ℂ} (hψ : ContDiff ℝ 2 ψ) (L : ℝ)
    (i : Fin 3) (Φ : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (hΦ : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ Φ q.1.1 q.1.2 q.2))
    (hΦL : ∀ c : ℝ, Continuous (fun q : ℝ × ℝ ↦ Φ q.1 q.2 c))
    (hdΦ : ∀ u v t, HasDerivAt (fun s ↦ Φ u v s) (EuclideanSpace.single i 1) t) :
    (∫ u in (-L)..L, ∫ v in (-L)..L, ∫ t in (-L)..L,
      star (ψ (Φ u v t)) * partialDeriv3D (partialDeriv3D ψ i) i (Φ u v t)) =
    (∫ u in (-L)..L, ∫ v in (-L)..L,
      star (ψ (Φ u v L)) * partialDeriv3D ψ i (Φ u v L) -
      star (ψ (Φ u v (-L))) * partialDeriv3D ψ i (Φ u v (-L))) -
    (∫ u in (-L)..L, ∫ v in (-L)..L, ∫ t in (-L)..L,
      ((‖partialDeriv3D ψ i (Φ u v t)‖ ^ 2 : ℝ) : ℂ)) := by
  have hψc : Continuous ψ := (hψ.differentiable (by decide)).continuous
  have hdc : Continuous (partialDeriv3D ψ i) := (contDiff_partialDeriv3D hψ i).continuous
  have hd2c : Continuous (partialDeriv3D (partialDeriv3D ψ i) i) := by
    rw [partialDeriv3D_def]
    exact (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i (1 : ℝ))).continuous.comp
      ((contDiff_partialDeriv3D hψ i).continuous_fderiv (by decide))
  have hin : ∀ u v : ℝ, (∫ t in (-L)..L,
      star (ψ (Φ u v t)) * partialDeriv3D (partialDeriv3D ψ i) i (Φ u v t)) =
      (star (ψ (Φ u v L)) * partialDeriv3D ψ i (Φ u v L) -
        star (ψ (Φ u v (-L))) * partialDeriv3D ψ i (Φ u v (-L))) -
      ∫ t in (-L)..L, ((‖partialDeriv3D ψ i (Φ u v t)‖ ^ 2 : ℝ) : ℂ) := fun u v ↦ by
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) := Φ u v
    have hγ : Continuous γ := hΦ.comp
      ((continuous_const : Continuous (fun _ : ℝ ↦ (u, v))).prodMk continuous_id)
    have hder1 : ∀ t ∈ uIoo (-L) L,
        HasDerivAt (fun s ↦ star (ψ (Φ u v s))) (star (partialDeriv3D ψ i (Φ u v t))) t :=
      fun t _ ↦ by
        have hd : HasDerivAt (fun s ↦ ψ (Φ u v s)) (partialDeriv3D ψ i (Φ u v t)) t := by
          simpa only [Function.comp_def, partialDeriv3D_apply] using
            ((hψ.differentiable (by decide) (Φ u v t)).hasFDerivAt.comp_hasDerivAt t
              (hdΦ u v t))
        exact hd.star
    have hder2 : ∀ t ∈ uIoo (-L) L,
        HasDerivAt (fun s ↦ partialDeriv3D ψ i (Φ u v s))
          (partialDeriv3D (partialDeriv3D ψ i) i (Φ u v t)) t :=
      fun t _ ↦ by
        simpa only [Function.comp_def, partialDeriv3D_apply] using
          ((contDiff_partialDeriv3D hψ i).differentiable (by decide)
            (Φ u v t)).hasFDerivAt.comp_hasDerivAt t (hdΦ u v t)
    have hib := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := -L) (b := L)
      (hψc.comp hγ).star.continuousOn (hdc.comp hγ).continuousOn hder1 hder2
      (hdc.comp hγ).star.continuousOn.intervalIntegrable
      (hd2c.comp hγ).continuousOn.intervalIntegrable
    dsimp only [Function.comp_def, γ] at hib
    simp only [Pi.star_apply] at hib
    rw [hib]; congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  simp_rw [hin]
  have hB : Continuous (fun q : ℝ × ℝ ↦
      star (ψ (Φ q.1 q.2 L)) * partialDeriv3D ψ i (Φ q.1 q.2 L) -
      star (ψ (Φ q.1 q.2 (-L))) * partialDeriv3D ψ i (Φ q.1 q.2 (-L))) :=
    ((hψc.star.mul hdc).comp (hΦL L)).sub ((hψc.star.mul hdc).comp (hΦL (-L)))
  have hG : Continuous (fun q : ℝ × ℝ ↦
      ∫ t in (-L)..L, ((‖partialDeriv3D ψ i (Φ q.1 q.2 t)‖ ^ 2 : ℝ) : ℂ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : ℝ × ℝ) t ↦ ((‖partialDeriv3D ψ i (Φ q.1 q.2 t)‖ ^ 2 : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp ((hdc.comp hΦ).norm.pow 2)) (-L) L
  calc (∫ u in (-L)..L, ∫ v in (-L)..L,
        (star (ψ (Φ u v L)) * partialDeriv3D ψ i (Φ u v L) -
          star (ψ (Φ u v (-L))) * partialDeriv3D ψ i (Φ u v (-L))) -
        ∫ t in (-L)..L, ((‖partialDeriv3D ψ i (Φ u v t)‖ ^ 2 : ℝ) : ℂ))
      = ∫ u in (-L)..L,
          (∫ v in (-L)..L, star (ψ (Φ u v L)) * partialDeriv3D ψ i (Φ u v L) -
            star (ψ (Φ u v (-L))) * partialDeriv3D ψ i (Φ u v (-L))) -
          (∫ v in (-L)..L, ∫ t in (-L)..L, ((‖partialDeriv3D ψ i (Φ u v t)‖ ^ 2 : ℝ) : ℂ)) :=
        intervalIntegral.integral_congr fun u _ ↦ intervalIntegral.integral_sub
          ((hB.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-L) L)
          ((hG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-L) L)
    _ = _ := intervalIntegral.integral_sub
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hB (-L)
          L).intervalIntegrable (-L) L)
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG (-L)
          L).intervalIntegrable (-L) L)

private lemma box3D_int3_add {F G : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hF : Continuous F) (hG : Continuous G) (L : ℝ) :
    (∫ x in (-L)..L, ∫ y in (-L)..L, ∫ z in (-L)..L, F (pt3 x y z) + G (pt3 x y z)) =
      (∫ x in (-L)..L, ∫ y in (-L)..L, ∫ z in (-L)..L, F (pt3 x y z)) +
        (∫ x in (-L)..L, ∫ y in (-L)..L, ∫ z in (-L)..L, G (pt3 x y z)) := by
  have hc2 : ∀ H : EuclideanSpace ℝ (Fin 3) → ℂ, Continuous H →
      Continuous (fun q : ℝ × ℝ ↦ ∫ z in (-L)..L, H (pt3 q.1 q.2 z)) := fun H hH ↦
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : ℝ × ℝ) z ↦ H (pt3 q.1 q.2 z))
      (hH.comp (continuous_pt3.comp (continuous_fst.fst.prodMk
        (continuous_fst.snd.prodMk continuous_snd)))) (-L) L
  have hc3 : ∀ H : EuclideanSpace ℝ (Fin 3) → ℂ, Continuous H → ∀ x y : ℝ,
      IntervalIntegrable (fun z ↦ H (pt3 x y z)) volume (-L) L := fun H hH x y ↦
    ((hH.comp continuous_pt3).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable (-L) L
  calc (∫ x in (-L)..L, ∫ y in (-L)..L, ∫ z in (-L)..L, F (pt3 x y z) + G (pt3 x y z))
      = ∫ x in (-L)..L, ∫ y in (-L)..L,
          (∫ z in (-L)..L, F (pt3 x y z)) + (∫ z in (-L)..L, G (pt3 x y z)) :=
        intervalIntegral.integral_congr fun x _ ↦ intervalIntegral.integral_congr fun y _ ↦
          intervalIntegral.integral_add (hc3 F hF x y) (hc3 G hG x y)
    _ = ∫ x in (-L)..L, (∫ y in (-L)..L, ∫ z in (-L)..L, F (pt3 x y z)) +
          (∫ y in (-L)..L, ∫ z in (-L)..L, G (pt3 x y z)) :=
        intervalIntegral.integral_congr fun x _ ↦ intervalIntegral.integral_add
          (((hc2 F hF).comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-L) L)
          (((hc2 G hG).comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-L) L)
    _ = _ := intervalIntegral.integral_add
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hc2 F hF) (-L)
          L).intervalIntegrable (-L) L)
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hc2 G hG) (-L)
          L).intervalIntegrable (-L) L)

private lemma cont_uIoc_prod {g : ℝ × ℝ → ℂ} (hg : Continuous g) (a b : ℝ) :
    IntegrableOn g (uIoc a b ×ˢ uIoc a b) :=
  (hg.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

/-- 3D box divergence identity on `[-L, L]^3` for `C^2` functions `ψ`. -/
theorem box3D_laplacian_ibp (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (hψ : ContDiff ℝ 2 ψ) (L : ℝ) :
    (∫ x in (-L)..L, ∫ y in (-L)..L, ∫ z in (-L)..L,
      star (ψ (pt3 x y z)) * laplacian3D ψ (pt3 x y z)) =
    box3DBoundaryFlux ψ L -
      (∫ x in (-L)..L, ∫ y in (-L)..L, ∫ z in (-L)..L,
        ((gradNormSq3D ψ (pt3 x y z) : ℝ) : ℂ)) := by
  have hF : ∀ i, Continuous (fun p ↦ star (ψ p) * partialDeriv3D (partialDeriv3D ψ i) i p) :=
    fun i ↦ (hψ.differentiable (by decide)).continuous.star.mul <| by
      rw [partialDeriv3D_def]
      exact (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i (1 : ℝ))).continuous.comp
        ((contDiff_partialDeriv3D hψ i).continuous_fderiv (by decide))
  have hG : ∀ i, Continuous (fun p ↦ ((‖partialDeriv3D ψ i p‖ ^ 2 : ℝ) : ℂ)) := fun i ↦
    Complex.continuous_ofReal.comp ((contDiff_partialDeriv3D hψ i).continuous.norm.pow 2)
  have c_xy : ∀ c : ℝ, Continuous (fun p : ℝ × ℝ ↦ pt3 p.1 p.2 c) := fun c ↦
    continuous_pt3.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have c_xz : ∀ c : ℝ, Continuous (fun p : ℝ × ℝ ↦ pt3 p.1 c p.2) := fun c ↦
    continuous_pt3.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have c_yz : ∀ c : ℝ, Continuous (fun p : ℝ × ℝ ↦ pt3 c p.1 p.2) := fun c ↦
    continuous_pt3.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
  have c_xyz : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ pt3 p.1.1 p.1.2 p.2) :=
    continuous_pt3.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have c_xzy : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ pt3 p.1.1 p.2 p.1.2) :=
    continuous_pt3.comp (continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd))
  have c_zxy : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ pt3 p.2 p.1.1 p.1.2) :=
    continuous_pt3.comp (continuous_snd.prodMk (continuous_fst.fst.prodMk continuous_fst.snd))
  have sw_yz : ∀ {H : EuclideanSpace ℝ (Fin 3) → ℂ}, Continuous H → ∀ x,
      (∫ y in (-L)..L, ∫ z in (-L)..L, H (pt3 x y z)) =
        ∫ z in (-L)..L, ∫ y in (-L)..L, H (pt3 x y z) := fun hH x ↦
    MeasureTheory.intervalIntegral_intervalIntegral_swap (cont_uIoc_prod (hH.comp (c_yz x)) (-L) L)
  have sw_xz : ∀ {H : EuclideanSpace ℝ (Fin 3) → ℂ}, Continuous H → ∀ y,
      (∫ x in (-L)..L, ∫ z in (-L)..L, H (pt3 x y z)) =
        ∫ z in (-L)..L, ∫ x in (-L)..L, H (pt3 x y z) := fun hH y ↦
    MeasureTheory.intervalIntegral_intervalIntegral_swap (cont_uIoc_prod (hH.comp (c_xz y)) (-L) L)
  have sw_xy : ∀ {H : EuclideanSpace ℝ (Fin 3) → ℂ}, Continuous H →
      (∫ x in (-L)..L, ∫ y in (-L)..L, ∫ z in (-L)..L, H (pt3 x y z)) =
        ∫ y in (-L)..L, ∫ x in (-L)..L, ∫ z in (-L)..L, H (pt3 x y z) := fun {H} hH ↦
    MeasureTheory.intervalIntegral_intervalIntegral_swap (cont_uIoc_prod
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (q : ℝ × ℝ) z ↦ H (pt3 q.1 q.2 z)) (hH.comp c_xyz) (-L) L) (-L) L)
  have hibp2 := box3D_axis_ibp hψ L 2 pt3 c_xyz c_xy fun x y t ↦ by
    rw [show (fun s ↦ pt3 x y s) = fun s ↦ pt3 x y 0 + s • EuclideanSpace.single 2 1 by
      ext s i; fin_cases i <;> simp]
    exact hasDerivAt_pt3_axis 2 (pt3 x y 0) t
  have hibp1 := by
    have h := box3D_axis_ibp hψ L 1 (fun x z y ↦ pt3 x y z) c_xzy c_xz fun x z t ↦ by
      rw [show (fun s ↦ pt3 x s z) = fun s ↦ pt3 x 0 z + s • EuclideanSpace.single 1 1 by
        ext s i; fin_cases i <;> simp]
      exact hasDerivAt_pt3_axis 1 (pt3 x 0 z) t
    rwa [← intervalIntegral.integral_congr fun x _ ↦ sw_yz (hF 1) x,
      ← intervalIntegral.integral_congr fun x _ ↦ sw_yz (hG 1) x] at h
  have hibp0 := by
    have h := box3D_axis_ibp hψ L 0 (fun y z x ↦ pt3 x y z) c_zxy c_yz fun y z t ↦ by
      rw [show (fun s ↦ pt3 s y z) = fun s ↦ pt3 0 y z + s • EuclideanSpace.single 0 1 by
        ext s i; fin_cases i <;> simp]
      exact hasDerivAt_pt3_axis 0 (pt3 0 y z) t
    rwa [← intervalIntegral.integral_congr fun y _ ↦ sw_xz (hF 0) y, ← sw_xy (hF 0),
      ← intervalIntegral.integral_congr fun y _ ↦ sw_xz (hG 0) y, ← sw_xy (hG 0)] at h
  have hF01 : Continuous (fun p ↦ star (ψ p) * partialDeriv3D (partialDeriv3D ψ 0) 0 p +
      star (ψ p) * partialDeriv3D (partialDeriv3D ψ 1) 1 p) := (hF 0).add (hF 1)
  have hG01 : Continuous (fun p ↦ ((‖partialDeriv3D ψ 0 p‖ ^ 2 : ℝ) : ℂ) +
      ((‖partialDeriv3D ψ 1 p‖ ^ 2 : ℝ) : ℂ)) := (hG 0).add (hG 1)
  simp_rw [fun p ↦ show star (ψ p) * laplacian3D ψ p =
      (star (ψ p) * partialDeriv3D (partialDeriv3D ψ 0) 0 p +
        star (ψ p) * partialDeriv3D (partialDeriv3D ψ 1) 1 p) +
        star (ψ p) * partialDeriv3D (partialDeriv3D ψ 2) 2 p by
      simp [laplacian3D_apply, Fin.sum_univ_three, mul_add, add_assoc],
    fun p ↦ show ((gradNormSq3D ψ p : ℝ) : ℂ) =
      (((‖partialDeriv3D ψ 0 p‖ ^ 2 : ℝ) : ℂ) + ((‖partialDeriv3D ψ 1 p‖ ^ 2 : ℝ) : ℂ)) +
        ((‖partialDeriv3D ψ 2 p‖ ^ 2 : ℝ) : ℂ) by
      simp [gradNormSq3D_apply, Fin.sum_univ_three, Complex.ofReal_add, add_assoc]]
  rw [box3D_int3_add hF01 (hF 2), box3D_int3_add (hF 0) (hF 1),
    box3D_int3_add hG01 (hG 2), box3D_int3_add (hG 0) (hG 1),
    hibp0, hibp1, hibp2, box3DBoundaryFlux_apply]
  ring

/-- Imaginary part of the 3D volume matrix element equals the imaginary part of
`box3DBoundaryFlux`, and `Re (box3DMomentumFlux ℏ ψ L) = ℏ * Im (box3DBoundaryFlux ψ L)`. -/
theorem im_box3D_laplacian_eq (ℏ : ℝ) (ψ : EuclideanSpace ℝ (Fin 3) → ℂ)
    (hψ : ContDiff ℝ 2 ψ) (L : ℝ) :
    (∫ x in (-L)..L, ∫ y in (-L)..L, ∫ z in (-L)..L,
      star (ψ (pt3 x y z)) * laplacian3D ψ (pt3 x y z)).im = (box3DBoundaryFlux ψ L).im ∧
    (box3DMomentumFlux ℏ ψ L).re = ℏ * (box3DBoundaryFlux ψ L).im := by
  have hre : (∫ x in (-L)..L, ∫ y in (-L)..L, ∫ z in (-L)..L,
      ((gradNormSq3D ψ (pt3 x y z) : ℝ) : ℂ)).im = 0 := by
    simp_rw [intervalIntegral.integral_ofReal, Complex.ofReal_im]
  refine ⟨by rw [box3D_laplacian_ibp ψ hψ L, Complex.sub_im, hre, sub_zero], ?_⟩
  rw [box3DMomentumFlux_apply, show ((ℏ : ℂ) / Complex.I) * box3DBoundaryFlux ψ L =
    (-Complex.I * (ℏ : ℂ)) * box3DBoundaryFlux ψ L by
    field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring]
  simp [Complex.mul_re]

private lemma partialDeriv3D_eq_deriv_axis {ψ : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hψ : ContDiff ℝ 2 ψ) (i : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) (d : ℂ)
    (hd : HasDerivAt (fun t : ℝ ↦ ψ (p + t • EuclideanSpace.single i (1 : ℝ))) d 0) :
    partialDeriv3D ψ i p = d := by
  have hf : HasFDerivAt ψ (fderiv ℝ ψ p) (p + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
    simpa using (hψ.differentiable (by decide) p).hasFDerivAt
  exact (hf.comp_hasDerivAt 0 (hasDerivAt_pt3_axis i p 0)).unique hd

/-- Counterexample showing that omitting `ψ(x⃗)*` in the 3D surface integral fails: on
`ψ(x,y,z) = 2 + i x^2` over `[-1, 1]^3` (`ℏ = 1`), the true momentum flux has real part `32`,
whereas omitting `ψ*` yields `16 ≠ 32`. -/
theorem erratum_eq200_missing_psi_conj :
    let ψ : EuclideanSpace ℝ (Fin 3) → ℂ := fun p ↦ (2 : ℂ) + Complex.I * (p 0 : ℂ) ^ 2
    ContDiff ℝ 2 ψ ∧
      (box3DMomentumFlux 1 ψ 1).re = 32 ∧
      (∫ y in (-1 : ℝ)..1, ∫ z in (-1 : ℝ)..1,
        ((1 : ℂ) / Complex.I) * (partialDeriv3D ψ 0 (pt3 1 y z) -
          partialDeriv3D ψ 0 (pt3 (-1) y z))).re = 16 ∧
      (box3DMomentumFlux 1 ψ 1).re ≠
        (∫ y in (-1 : ℝ)..1, ∫ z in (-1 : ℝ)..1,
          ((1 : ℂ) / Complex.I) * (partialDeriv3D ψ 0 (pt3 1 y z) -
            partialDeriv3D ψ 0 (pt3 (-1) y z))).re := by
  let ψ : EuclideanSpace ℝ (Fin 3) → ℂ := fun p ↦ (2 : ℂ) + Complex.I * (p 0 : ℂ) ^ 2
  have hψ : ContDiff ℝ 2 ψ := contDiff_const.add (contDiff_const.mul
    ((Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).pow 2))
  have hpd0 : ∀ p, partialDeriv3D ψ 0 p = 2 * Complex.I * (p 0 : ℂ) := fun p ↦ by
    refine partialDeriv3D_eq_deriv_axis hψ 0 p _ ?_
    rw [show (fun t : ℝ ↦ ψ (p + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) =
        fun t : ℝ ↦ (2 : ℂ) + Complex.I * ((p 0 : ℂ) + (t : ℂ)) ^ 2 by
      ext t; simp [ψ, PiLp.add_apply, PiLp.smul_apply]]
    have hd : HasDerivAt (fun t : ℝ ↦ (p 0 : ℂ) + (t : ℂ)) 1 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add (p 0 : ℂ)
    exact ((hd.pow 2).const_mul Complex.I).const_add (2 : ℂ) |>.congr_deriv (by simp; ring)
  have hpd_const : ∀ i : Fin 3, i ≠ 0 → ∀ p, partialDeriv3D ψ i p = 0 := fun i hi p ↦ by
    refine partialDeriv3D_eq_deriv_axis hψ i p 0 ?_
    rw [show (fun t : ℝ ↦ ψ (p + t • EuclideanSpace.single i (1 : ℝ))) = fun _ ↦ ψ p by
      ext t; simp [ψ, PiLp.add_apply, PiLp.smul_apply, hi.symm]]
    exact hasDerivAt_const (0 : ℝ) (ψ p)
  have h0 : ∀ y z : ℝ, star (ψ (pt3 1 y z)) * partialDeriv3D ψ 0 (pt3 1 y z) -
      star (ψ (pt3 (-1) y z)) * partialDeriv3D ψ 0 (pt3 (-1) y z) = 4 + 8 * Complex.I :=
    fun y z ↦ by
      rw [hpd0, hpd0, pt3_apply, pt3_apply]; simp [ψ, pt3_apply]
      linear_combination -4 * Complex.I_sq
  have hmom : (box3DMomentumFlux 1 ψ 1).re = 32 := by
    have hf : box3DBoundaryFlux ψ 1 = 16 + 32 * Complex.I := by
      rw [box3DBoundaryFlux_apply]
      simp only [hpd_const 1 (by decide), hpd_const 2 (by decide), mul_zero, sub_zero,
        intervalIntegral.integral_zero, add_zero, h0, intervalIntegral.integral_const,
        Complex.real_smul]
      norm_num; ring
    rw [box3DMomentumFlux_apply, hf, div_eq_mul_inv, Complex.inv_I]; simp
  have hno_conj : (∫ y in (-1 : ℝ)..1, ∫ z in (-1 : ℝ)..1,
      ((1 : ℂ) / Complex.I) * (partialDeriv3D ψ 0 (pt3 1 y z) -
        partialDeriv3D ψ 0 (pt3 (-1) y z))).re = 16 := by
    have hc : ∀ y z : ℝ, ((1 : ℂ) / Complex.I) * (partialDeriv3D ψ 0 (pt3 1 y z) -
        partialDeriv3D ψ 0 (pt3 (-1) y z)) = 4 := fun y z ↦ by
      rw [hpd0, hpd0, pt3_apply, pt3_apply]; simp [div_eq_mul_inv, Complex.inv_I]
      linear_combination -4 * Complex.I_sq
    simp_rw [hc, intervalIntegral.integral_const, Complex.real_smul]; norm_num
  exact ⟨hψ, hmom, hno_conj, by rw [hmom, hno_conj]; norm_num⟩

/-! ### Bound-state convergence, scattering flux vs. divergence erratum, and Siegert asymptotics -/

private lemma boundState_deriv_sq_integrable {ψ ψ' : ℝ → ℂ} {ℓ κ : ℝ} {B C : ℂ}
    (hκ : 0 < κ) (hsieg : HasSiegertBC ψ ℓ (Complex.I * κ) B C)
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) (hcont' : Continuous ψ') :
    Integrable (fun x : ℝ ↦ ‖ψ' x‖ ^ 2) := by
  let M : ℝ := max ℓ 0
  have hII : Complex.I * (Complex.I * (κ : ℂ)) = -(κ : ℂ) := by
    rw [← mul_assoc, Complex.I_mul_I]; ring
  have hR : IntegrableOn (fun x : ℝ ↦ ‖ψ' x‖ ^ 2) (Ioi M) := by
    refine IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (by linarith : -2 * κ < 0)
      M).const_mul (κ ^ 2 * ‖C‖ ^ 2)) (fun x hx ↦ ?_) measurableSet_Ioi
    rw [hasSiegertBC_deriv_eq_right hsieg hψ ((le_max_left ℓ 0).trans (mem_Ioi.mp hx).le), hII,
      show C * -(κ : ℂ) * Complex.exp (-(κ : ℂ) * (x : ℂ)) =
        -((κ : ℂ) * C * Complex.exp (((-(κ * x) : ℝ) : ℂ))) by push_cast; rw [neg_mul]; ring,
      norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ,
      Complex.norm_exp_ofReal, mul_pow, mul_pow, ← Real.exp_nat_mul]
    ring_nf
  have hL : IntegrableOn (fun x : ℝ ↦ ‖ψ' x‖ ^ 2) (Iic (-M)) := by
    refine IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic (by linarith : 0 < 2 * κ)
      (-M)).const_mul (κ ^ 2 * ‖B‖ ^ 2)) (fun x hx ↦ ?_) measurableSet_Iic
    have hL_eq : -B * -(κ : ℂ) * Complex.exp (-Complex.I * (Complex.I * (κ : ℂ)) * (x : ℂ)) =
        (κ : ℂ) * B * Complex.exp (((κ * x : ℝ) : ℂ)) := by
      rw [show -Complex.I * (Complex.I * (κ : ℂ)) * (x : ℂ) = ((κ * x : ℝ) : ℂ) by
        rw [neg_mul, hII, neg_neg]; push_cast; ring]; ring
    rw [hasSiegertBC_deriv_eq_left hsieg hψ ((mem_Iic.mp hx).trans (neg_le_neg (le_max_left ℓ 0))),
      hII, hL_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ,
      Complex.norm_exp_ofReal, mul_pow, mul_pow, ← Real.exp_nat_mul]
    ring_nf
  rw [← integrableOn_univ, show (univ : Set ℝ) = Iic (-M) ∪ (Icc (-M) M ∪ Ioi M) by
    ext x; simp only [mem_univ, mem_union, mem_Iic, mem_Icc, mem_Ioi, true_iff]
    exact (le_total x (-M)).elim Or.inl fun h1 ↦
      (le_or_gt x M).elim (fun h2 ↦ Or.inr (Or.inl ⟨h1, h2⟩)) (Or.inr ∘ Or.inr)]
  exact hL.union ((hcont'.norm.pow 2).continuousOn.integrableOn_Icc.union hR)

/-- Bound-state `L → ∞` convergence: for `k = i κ` (`κ > 0`), both `[ψ* ψ']_{-L}^L` and
`[ψ* p̂ ψ]_{-L}^L` tend to `0`, `∫_{-L}^L ‖ψ'‖^2` converges, and `truncatedKineticMatrixElem`
converges to the nonpositive real limit `-(∫ |ψ'|^2)`. -/
theorem boundState_ibp_tendsto {ℏ m ℓ κ : ℝ} {V : ℝ → ℝ} {B C : ℂ}
    {ψ ψ' ψ'' : ℝ → ℂ} (hκ : 0 < κ)
    (hsieg : HasSiegertBC ψ ℓ (Complex.I * κ) B C)
    (hsol : IsSchrodingerSolOn ℏ m V (dispersionEnergy ℏ m (Complex.I * κ)) ψ ψ' ψ'' ({-ℓ, ℓ}ᶜ))
    (hcont' : Continuous ψ')
    (hint : ∀ L : ℝ, 0 ≤ L → IntervalIntegrable ψ'' volume (-L) L) :
    Tendsto (fun L ↦ star (ψ L) * ψ' L - star (ψ (-L)) * ψ' (-L)) atTop (𝓝 0) ∧
    Tendsto (fun L ↦ star (ψ L) * momentumOp1D ℏ ψ' L -
      star (ψ (-L)) * momentumOp1D ℏ ψ' (-L)) atTop (𝓝 0) ∧
    Integrable (fun x : ℝ ↦ ‖ψ' x‖ ^ 2) ∧
    Tendsto (fun L ↦ truncatedKineticMatrixElem ψ ψ'' L) atTop
      (𝓝 (-(((∫ x : ℝ, ‖ψ' x‖ ^ 2 : ℝ) : ℂ)))) ∧
    (-(((∫ x : ℝ, ‖ψ' x‖ ^ 2 : ℝ) : ℂ))).re ≤ 0 := by
  have hII : Complex.I * (Complex.I * (κ : ℂ)) = -(κ : ℂ) := by
    rw [← mul_assoc, Complex.I_mul_I]; ring
  have hbd_ev : (fun L ↦ star (ψ L) * ψ' L - star (ψ (-L)) * ψ' (-L)) =ᶠ[atTop]
      fun L ↦ ((-(κ * (‖B‖ ^ 2 + ‖C‖ ^ 2) * Real.exp (-2 * κ * L)) : ℝ) : ℂ) := by
    filter_upwards [eventually_ge_atTop (max ℓ 0)] with L hL
    have hLℓ : ℓ ≤ L := (le_max_left ℓ 0).trans hL
    have hexpR : Complex.exp (Complex.I * (Complex.I * (κ : ℂ)) * (L : ℂ)) =
        ((Real.exp (-κ * L) : ℝ) : ℂ) := by
      rw [hII, show -(κ : ℂ) * (L : ℂ) = (((-κ * L : ℝ) : ℂ)) by push_cast; ring,
        Complex.ofReal_exp]
    have hexpL : Complex.exp (-Complex.I * (Complex.I * (κ : ℂ)) * ((-L : ℝ) : ℂ)) =
        ((Real.exp (-κ * L) : ℝ) : ℂ) := by
      rw [neg_mul, hII, show -(-(κ : ℂ)) * ((-L : ℝ) : ℂ) = (((-κ * L : ℝ) : ℂ)) by
        push_cast; ring, Complex.ofReal_exp]
    have hterm : ∀ Z : ℂ, ((Real.exp (-κ * L) : ℝ) : ℂ) * starRingEnd ℂ Z *
        (Z * (κ : ℂ) * ((Real.exp (-κ * L) : ℝ) : ℂ)) =
        ((κ * ‖Z‖ ^ 2 * Real.exp (-2 * κ * L) : ℝ) : ℂ) := fun Z ↦ by
      calc _ = (κ : ℂ) * (starRingEnd ℂ Z * Z) *
            ((Real.exp (-κ * L) * Real.exp (-κ * L) : ℝ) : ℂ) := by push_cast; ring
        _ = _ := by
            rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Real.exp_add,
              show -κ * L + -κ * L = -2 * κ * L by ring]; push_cast; ring
    rw [hasSiegertBC_right hsieg hLℓ, hasSiegertBC_deriv_eq_right hsieg hsol.hasDerivAt hLℓ,
      hasSiegertBC_left hsieg (by linarith),
      hasSiegertBC_deriv_eq_left hsieg hsol.hasDerivAt (by linarith),
      hexpR, hexpL, hII, star_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
    have hR0 := hterm C; have hL0 := hterm B; push_cast at hR0 hL0 ⊢; linear_combination -hR0 - hL0
  have hexp0 : Tendsto (fun L ↦ Real.exp (-2 * κ * L)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith : -2 * κ < 0)
      tendsto_id)
  have hexp : Tendsto (fun L ↦ -(κ * (‖B‖ ^ 2 + ‖C‖ ^ 2) * Real.exp (-2 * κ * L)))
      atTop (𝓝 0) := by
    have h := (hexp0.const_mul (κ * (‖B‖ ^ 2 + ‖C‖ ^ 2))).neg; rwa [mul_zero, neg_zero] at h
  have hbd_lim : Tendsto (fun L ↦ star (ψ L) * ψ' L - star (ψ (-L)) * ψ' (-L)) atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.comp hexp
    rw [Complex.ofReal_zero] at h; exact h.congr' hbd_ev.symm
  have hmom_lim : Tendsto (fun L ↦ star (ψ L) * momentumOp1D ℏ ψ' L -
      star (ψ (-L)) * momentumOp1D ℏ ψ' (-L)) atTop (𝓝 0) := by
    have h := hbd_lim.const_mul ((ℏ : ℂ) / Complex.I); rw [mul_zero] at h
    exact h.congr fun L ↦ by simp [momentumOp1D_apply]; ring
  have hint_sq := boundState_deriv_sq_integrable hκ hsieg hsol.hasDerivAt hcont'
  have hkin_ev : (fun L ↦ truncatedKineticMatrixElem ψ ψ'' L) =ᶠ[atTop]
      fun L ↦ (star (ψ L) * ψ' L - star (ψ (-L)) * ψ' (-L)) -
        (((∫ x in (-L)..L, ‖ψ' x‖ ^ 2 : ℝ) : ℂ)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
    have hib := truncatedKineticMatrixElem_ibp_two_points hL hsol.hasDerivAt hcont'
      (fun x hx ↦ hsol.hasDerivAt_deriv hx.2) (hint L hL)
    rwa [intervalIntegral.integral_ofReal] at hib
  have hsub := hbd_lim.sub (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (intervalIntegral_tendsto_integral hint_sq tendsto_neg_atTop_atBot tendsto_id))
  rw [zero_sub] at hsub
  exact ⟨hbd_lim, hmom_lim, hint_sq, hsub.congr' hkin_ev.symm,
    by simpa using integral_nonneg (Pi.le_def.mpr fun _ ↦ sq_nonneg _)⟩

/-- Exact boundary formula for a scattering state at `L ≥ ℓ`. -/
theorem scatteringState_boundary_eq {ψ ψ' : ℝ → ℂ} {ℓ k : ℝ} {A B C : ℂ}
    (hbc : HasScatteringBC ψ ℓ (k : ℂ) A B C) (hψ : ∀ x, HasDerivAt ψ (ψ' x) x)
    (hflux : ‖A‖ ^ 2 = ‖B‖ ^ 2 + ‖C‖ ^ 2) {L : ℝ} (hLℓ : ℓ ≤ L) :
    star (ψ L) * ψ' L - star (ψ (-L)) * ψ' (-L) =
      (((2 * k * (star B * A * Complex.exp (-2 * Complex.I * (k : ℂ) * (L : ℂ))).im : ℝ) : ℂ)) := by
  have hnorm1 := Complex.norm_exp_ofReal_mul_I
  have hR : star (ψ L) * ψ' L = ((k * ‖C‖ ^ 2 : ℝ) : ℂ) * Complex.I := by
    rw [hasScatteringBC_right hbc hLℓ, hasScatteringBC_deriv_eq_right hbc hψ hLℓ]
    set w := C * Complex.exp (Complex.I * (k : ℂ) * (L : ℂ))
    have hnw : ‖w‖ = ‖C‖ := by
      rw [show w = C * Complex.exp (((k * L : ℝ) : ℂ) * Complex.I) by
        simp only [w]; congr 2; push_cast; ring, norm_mul, hnorm1, mul_one]
    calc star w * (C * (Complex.I * (k : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (L : ℂ)))
        = Complex.I * (k : ℂ) * (star w * w) := by simp only [w]; ring
      _ = _ := by
          rw [Complex.star_def, Complex.conj_mul', hnw, ← Complex.ofReal_pow]; push_cast; ring
  have hL : star (ψ (-L)) * ψ' (-L) =
      -(((2 * k * (star B * A * Complex.exp (-2 * Complex.I * (k : ℂ) * (L : ℂ))).im : ℝ) : ℂ)) +
        ((k * (‖A‖ ^ 2 - ‖B‖ ^ 2) : ℝ) : ℂ) * Complex.I := by
    rw [hasScatteringBC_left hbc (by linarith), hasScatteringBC_deriv_eq_left hbc hψ (by linarith)]
    set u := A * Complex.exp (Complex.I * (k : ℂ) * ((-L : ℝ) : ℂ))
    set v := B * Complex.exp (-Complex.I * (k : ℂ) * ((-L : ℝ) : ℂ))
    have hu2 : star u * u = ((‖A‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', show u = A * Complex.exp (((-(k * L) : ℝ) : ℂ) *
        Complex.I) by simp only [u]; congr 2; push_cast; ring, norm_mul, hnorm1, mul_one,
        ← Complex.ofReal_pow]
    have hv2 : star v * v = ((‖B‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', show v = B * Complex.exp (((k * L : ℝ) : ℂ) *
        Complex.I) by simp only [v]; congr 2; push_cast; ring, norm_mul, hnorm1, mul_one,
        ← Complex.ofReal_pow]
    have hvu : star v * u = star B * A * Complex.exp (-2 * Complex.I * (k : ℂ) * (L : ℂ)) := by
      simp only [u, v, star_mul, Complex.star_def, ← Complex.exp_conj]
      rw [show conj (-Complex.I * (k : ℂ) * ((-L : ℝ) : ℂ)) =
          -Complex.I * (k : ℂ) * (L : ℂ) by simp [Complex.conj_ofReal],
        show Complex.exp (-Complex.I * (k : ℂ) * (L : ℂ)) * starRingEnd ℂ B *
            (A * Complex.exp (Complex.I * (k : ℂ) * ((-L : ℝ) : ℂ))) =
          starRingEnd ℂ B * A * (Complex.exp (-Complex.I * (k : ℂ) * (L : ℂ)) *
            Complex.exp (Complex.I * (k : ℂ) * ((-L : ℝ) : ℂ))) by ring, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hcross : star v * u - star u * v = (((2 * (star v * u).im : ℝ) : ℂ) * Complex.I) := by
      rw [show star u * v = conj (star v * u) by simp [mul_comm], Complex.sub_conj]
    calc star (u + v) * (A * (Complex.I * (k : ℂ)) *
            Complex.exp (Complex.I * (k : ℂ) * ((-L : ℝ) : ℂ)) -
          B * (Complex.I * (k : ℂ)) * Complex.exp (-Complex.I * (k : ℂ) * ((-L : ℝ) : ℂ)))
        = Complex.I * (k : ℂ) * ((star u * u - star v * v) + (star v * u - star u * v)) := by
          simp only [u, v, star_add]; ring
      _ = _ := by
          rw [hu2, hv2, hcross, hvu]; push_cast
          linear_combination (2 * (k : ℂ) *
            ((star B * A * Complex.exp (-2 * Complex.I * (k : ℂ) * (L : ℂ))).im : ℂ)) *
            Complex.I_sq
  rw [hR, hL, show ‖A‖ ^ 2 - ‖B‖ ^ 2 = ‖C‖ ^ 2 by linarith]; ring

/-- For any scattering state conserving flux `‖A‖ ^ 2 = ‖B‖ ^ 2 + ‖C‖ ^ 2`, the real boundary
momentum flux `Re([ψ* p̂ ψ]_{-L}^L)` and `Im ⟨d²/dx²⟩_L` vanish identically for all `L ≥ ℓ`. -/
theorem scatteringState_flux_eq_zero {ℏ m ℓ k : ℝ} {V : ℝ → ℝ} {A B C : ℂ}
    {ψ ψ' ψ'' : ℝ → ℂ} (hℏ : 0 < ℏ) (hm : 0 < m) (hℓ : 0 < ℓ) (hk : k ≠ 0)
    (hsol : IsSchrodingerSolOn ℏ m V (dispersionEnergy ℏ m (k : ℂ)) ψ ψ' ψ'' ({-ℓ, ℓ}ᶜ))
    (hcont' : Continuous ψ') (hbc : HasScatteringBC ψ ℓ (k : ℂ) A B C)
    {L : ℝ} (hLℓ : ℓ ≤ L) (hint : IntervalIntegrable ψ'' volume (-L) L) :
    (star (ψ L) * momentumOp1D ℏ ψ' L - star (ψ (-L)) * momentumOp1D ℏ ψ' (-L)).re = 0 ∧
    (truncatedKineticMatrixElem ψ ψ'' L).im = 0 := by
  have hflux := scattering_flux_conservation hℏ hm hℓ hk hsol hcont'.continuousOn hbc
  have him : (star (ψ L) * ψ' L - star (ψ (-L)) * ψ' (-L)).im = 0 := by
    rw [scatteringState_boundary_eq hbc hsol.hasDerivAt hflux hLℓ, Complex.ofReal_im]
  exact ⟨by rw [(momentumFlux_re_eq_hbar_mul_probCurrent_diff ℏ ψ ψ' L).1.trans
      (momentumFlux_re_eq_hbar_mul_probCurrent_diff ℏ ψ ψ' L).2, him, mul_zero],
    by rw [im_truncatedKineticMatrixElem_eq (hℓ.le.trans hLℓ) ({-ℓ, ℓ} : Finset ℝ)
      hsol.hasDerivAt hcont' (fun x hx ↦ hsol.hasDerivAt_deriv (by simpa using hx.2)) hint, him]⟩

private lemma intervalIntegrable_of_isSchrodingerSolOn_squareWell {ℏ m ℓ V₀ : ℝ} {E : ℂ}
    {ψ ψ' ψ'' : ℝ → ℂ} (hℏ : 0 < ℏ) (hm : 0 < m)
    (hsol : IsSchrodingerSolOn ℏ m (squareWellPotential V₀ ℓ) E ψ ψ' ψ'' ({-ℓ, ℓ}ᶜ))
    (L : ℝ) : IntervalIntegrable ψ'' volume (-L) L := by
  have hℏc : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ.ne'
  have hmc : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  let c : ℂ := -((2 * (m : ℂ)) / (ℏ : ℂ) ^ 2)
  let g : ℝ → ℂ := fun x ↦ c * (E - (squareWellPotential V₀ ℓ x : ℂ)) * ψ x
  have hmeasV : Measurable (squareWellPotential V₀ ℓ) := by
    rw [squareWellPotential_def]
    exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const measurable_const
  obtain ⟨M, hM⟩ :=
    (isCompact_uIcc (a := -L) (b := L)).exists_bound_of_continuousOn hsol.continuous.continuousOn
  have hg_int : IntervalIntegrable g volume (-L) L := by
    rw [intervalIntegrable_iff]
    refine (Measure.integrableOn_of_bounded (M := ‖c‖ * (‖E‖ + |V₀|) * M)
      (isCompact_uIcc (a := -L) (b := L)).measure_lt_top.ne
      (((measurable_const.mul (measurable_const.sub (Complex.continuous_ofReal.measurable.comp
        hmeasV))).mul hsol.continuous.measurable).aestronglyMeasurable) ?_).mono_set
      uIoc_subset_uIcc
    filter_upwards [ae_restrict_mem measurableSet_uIcc] with x hx
    have hV_bd : ‖(squareWellPotential V₀ ℓ x : ℂ)‖ ≤ |V₀| := by
      rw [squareWellPotential_apply]; split_ifs <;> simp [Complex.norm_real, Real.norm_eq_abs]
    change ‖c * (E - (squareWellPotential V₀ ℓ x : ℂ)) * ψ x‖ ≤ _
    rw [norm_mul]; refine mul_le_mul ?_ (hM x hx) (norm_nonneg _) (by positivity)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add le_rfl hV_bd))
      (norm_nonneg _)
  refine hg_int.congr_ae ?_
  have hnull : (({-ℓ, ℓ} : Set ℝ))ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]; exact (Set.toFinite {-ℓ, ℓ}).measure_zero volume
  filter_upwards [ae_restrict_of_ae hnull] with x hx
  have hc_mul : c * (-(((ℏ : ℂ) ^ 2) / (2 * (m : ℂ)))) = 1 := by
    dsimp only [c]; field_simp [hℏc, hmc]
  calc g x = c * (E * ψ x - (squareWellPotential V₀ ℓ x : ℂ) * ψ x) := by dsimp only [g]; ring
    _ = c * (-(((ℏ : ℂ) ^ 2) / (2 * (m : ℂ))) * ψ'' x) := by
        congr 1; linear_combination -(hsol.schrodinger_eq hx)
    _ = ψ'' x := by rw [← mul_assoc, hc_mul, one_mul]

/-- General scattering-state non-convergence: if `A ≠ 0` and `B ≠ 0`, `[ψ* p̂ ψ]_{-L}^L`
oscillates without tending to `0`; if `C ≠ 0`, `Re ⟨d²/dx²⟩_L → -∞`, so `⟨d²/dx²⟩_L` has no
finite limit as `L → ∞`. -/
theorem scatteringState_boundaryFlux_and_integral_diverge {ℏ m ℓ k : ℝ} {V : ℝ → ℝ}
    {A B C : ℂ} {ψ ψ' ψ'' : ℝ → ℂ} (hℏ : 0 < ℏ) (hm : 0 < m) (hℓ : 0 < ℓ) (hk : 0 < k)
    (hsol : IsSchrodingerSolOn ℏ m V (dispersionEnergy ℏ m (k : ℂ)) ψ ψ' ψ'' ({-ℓ, ℓ}ᶜ))
    (hcont' : Continuous ψ') (hbc : HasScatteringBC ψ ℓ (k : ℂ) A B C)
    (hint : ∀ L : ℝ, 0 ≤ L → IntervalIntegrable ψ'' volume (-L) L)
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) :
    ¬ Tendsto (fun L ↦ star (ψ L) * momentumOp1D ℏ ψ' L -
        star (ψ (-L)) * momentumOp1D ℏ ψ' (-L)) atTop (𝓝 0) ∧
    Tendsto (fun L ↦ (truncatedKineticMatrixElem ψ ψ'' L).re) atTop atBot ∧
    ¬ ∃ z : ℂ, Tendsto (fun L ↦ truncatedKineticMatrixElem ψ ψ'' L) atTop (𝓝 z) := by
  have hflux := scattering_flux_conservation hℏ hm hℓ hk.ne' hsol hcont'.continuousOn hbc
  have hnot0 : ¬ Tendsto (fun L ↦ star (ψ L) * momentumOp1D ℏ ψ' L -
      star (ψ (-L)) * momentumOp1D ℏ ψ' (-L)) atTop (𝓝 0) := by
    intro htend; set w : ℂ := star B * A
    have hL_fn : ∀ L : ℝ, ℓ ≤ L →
        star (ψ L) * momentumOp1D ℏ ψ' L - star (ψ (-L)) * momentumOp1D ℏ ψ' (-L) =
          -Complex.I * (((2 * ℏ * k *
            (w * Complex.exp (-2 * Complex.I * (k : ℂ) * (L : ℂ))).im : ℝ) : ℂ)) :=
      fun L hLℓ ↦ by
        rw [show star (ψ L) * momentumOp1D ℏ ψ' L - star (ψ (-L)) * momentumOp1D ℏ ψ' (-L) =
            ((ℏ : ℂ) / Complex.I) * (star (ψ L) * ψ' L - star (ψ (-L)) * ψ' (-L)) by
            simp [momentumOp1D_apply]; ring,
          scatteringState_boundary_eq hbc hsol.hasDerivAt hflux hLℓ]
        dsimp only [w]; push_cast; field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
    have hseq1 : Tendsto (fun n : ℕ ↦ ℓ + (n : ℝ) * (Real.pi / k)) atTop atTop :=
      tendsto_atTop_add_const_left _ ℓ
        ((tendsto_natCast_atTop_atTop).atTop_mul_const (div_pos Real.pi_pos hk))
    have hper : ∀ n : ℕ, Complex.exp ((n : ℂ) * (-2 * Real.pi * Complex.I)) = 1 := fun n ↦ by
      rw [Complex.exp_nat_mul, show (-2 * Real.pi * Complex.I : ℂ) = -(2 * Real.pi * Complex.I) by
        ring, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, one_pow]
    have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    have hshift : ∀ (θ : ℝ), 0 ≤ θ →
        (w * Complex.exp (-2 * Complex.I * (k : ℂ) * (ℓ : ℂ)) *
          Complex.exp (-((θ : ℂ) * Complex.I))).im = 0 := fun θ hθ ↦ by
      have hr : Tendsto (fun _ : ℕ ↦ -Complex.I * (((2 * ℏ * k *
          (w * Complex.exp (-2 * Complex.I * (k : ℂ) * (ℓ : ℂ)) *
            Complex.exp (-((θ : ℂ) * Complex.I))).im : ℝ) : ℂ))) atTop (𝓝 0) := by
        refine (htend.comp (tendsto_atTop_add_const_right _ (θ / (2 * k)) hseq1)).congr fun n ↦ ?_
        have hL' : ℓ ≤ ℓ + (n : ℝ) * (Real.pi / k) + θ / (2 * k) := by
          have := mul_nonneg (Nat.cast_nonneg n) (div_pos Real.pi_pos hk).le
          have := div_nonneg hθ (by positivity : 0 ≤ 2 * k); linarith
        have hexp' : Complex.exp (-2 * Complex.I * (k : ℂ) *
            ((ℓ + (n : ℝ) * (Real.pi / k) + θ / (2 * k) : ℝ) : ℂ)) =
            Complex.exp (-((θ : ℂ) * Complex.I)) *
              Complex.exp (-2 * Complex.I * (k : ℂ) * (ℓ : ℂ)) := by
          rw [show -2 * Complex.I * (k : ℂ) *
              ((ℓ + (n : ℝ) * (Real.pi / k) + θ / (2 * k) : ℝ) : ℂ) =
              (-((θ : ℂ) * Complex.I)) + (-2 * Complex.I * (k : ℂ) * (ℓ : ℂ)) +
                (n : ℂ) * (-2 * Real.pi * Complex.I) by push_cast; field_simp [hkc]; ring,
            Complex.exp_add, Complex.exp_add, hper, mul_one]
        dsimp only [Function.comp_apply]
        rw [hL_fn _ hL', hexp', show w * (Complex.exp (-((θ : ℂ) * Complex.I)) *
            Complex.exp (-2 * Complex.I * (k : ℂ) * (ℓ : ℂ))) =
            w * Complex.exp (-2 * Complex.I * (k : ℂ) * (ℓ : ℂ)) *
              Complex.exp (-((θ : ℂ) * Complex.I)) by ring]
      have hz := (mul_eq_zero.mp (tendsto_const_nhds_iff.mp hr)).resolve_left
        (neg_ne_zero.mpr Complex.I_ne_zero)
      exact (mul_eq_zero.mp (by exact_mod_cast hz : 2 * ℏ * k * _ = 0)).resolve_left (by positivity)
    have hw1 : (w * Complex.exp (-2 * Complex.I * (k : ℂ) * (ℓ : ℂ))).im = 0 := by
      simpa using hshift 0 le_rfl
    have hw2 : (w * Complex.exp (-2 * Complex.I * (k : ℂ) * (ℓ : ℂ))).re = 0 := by
      have h := hshift (Real.pi / 2) (by positivity)
      rw [show -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
          (-((Real.pi / 2 : ℝ) : ℂ)) * Complex.I by ring, Complex.exp_mul_I,
        Complex.cos_neg, Complex.sin_neg, Complex.ofReal_div, Complex.ofReal_ofNat,
        Complex.cos_pi_div_two, Complex.sin_pi_div_two, zero_add, neg_one_mul,
        Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] at h
      linarith
    exact absurd ((mul_eq_zero.mp (Complex.ext hw2 hw1)).resolve_right (Complex.exp_ne_zero _))
      (mul_ne_zero (star_ne_zero.mpr hB) hA)
  have hbot : Tendsto (fun L ↦ (truncatedKineticMatrixElem ψ ψ'' L).re) atTop atBot := by
    have hbound : ∀ L : ℝ, ℓ ≤ L → (truncatedKineticMatrixElem ψ ψ'' L).re ≤
        2 * k * ‖B‖ * ‖A‖ - k ^ 2 * ‖C‖ ^ 2 * (L - ℓ) := fun L hLℓ ↦ by
      have hib := truncatedKineticMatrixElem_ibp_two_points (hℓ.le.trans hLℓ) hsol.hasDerivAt
        hcont' (fun x hx ↦ hsol.hasDerivAt_deriv hx.2) (hint L (hℓ.le.trans hLℓ))
      rw [intervalIntegral.integral_ofReal] at hib
      have hre := congr_arg Complex.re hib
      rw [Complex.sub_re, Complex.ofReal_re,
        scatteringState_boundary_eq hbc hsol.hasDerivAt hflux hLℓ, Complex.ofReal_re] at hre
      have hbd_re : 2 * k * (star B * A * Complex.exp (-2 * Complex.I * (k : ℂ) * (L : ℂ))).im ≤
          2 * k * ‖B‖ * ‖A‖ := by
        have him_le : (star B * A * Complex.exp (-2 * Complex.I * (k : ℂ) * (L : ℂ))).im ≤
            ‖B‖ * ‖A‖ := (Complex.im_le_norm _).trans_eq <| by
          rw [norm_mul, norm_mul, norm_star, show -2 * Complex.I * (k : ℂ) * (L : ℂ) =
            ((-(2 * k * L) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        nlinarith
      have hint_sq : IntervalIntegrable (fun x ↦ ‖ψ' x‖ ^ 2) volume (-L) L :=
        (hcont'.norm.pow 2).continuousOn.intervalIntegrable
      have hR_val : ∫ x in ℓ..L, ‖ψ' x‖ ^ 2 = k ^ 2 * ‖C‖ ^ 2 * (L - ℓ) := by
        have hcon : ∀ x ∈ Icc ℓ L, ‖ψ' x‖ ^ 2 = k ^ 2 * ‖C‖ ^ 2 := fun x hx ↦ by
          rw [hasScatteringBC_deriv_eq_right hbc hsol.hasDerivAt hx.1,
            show Complex.I * (k : ℂ) * (x : ℂ) = ((k * x : ℝ) : ℂ) * Complex.I by
              push_cast; ring]
          simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_I,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, mul_pow]; ring
        rw [intervalIntegral.integral_congr (by rwa [uIcc_of_le hLℓ]),
          intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := -L) (b := ℓ) (c := L)
        (hint_sq.mono_set (by
          rw [uIcc_of_le (by linarith : -L ≤ ℓ), uIcc_of_le (by linarith : -L ≤ L)]
          exact Icc_subset_Icc_right hLℓ))
        (hint_sq.mono_set (by
          rw [uIcc_of_le hLℓ, uIcc_of_le (by linarith : -L ≤ L)]
          exact Icc_subset_Icc_left (by linarith : -L ≤ ℓ)))
      have hnonneg : 0 ≤ ∫ x in (-L)..ℓ, ‖ψ' x‖ ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
      linarith
    rw [tendsto_atBot]; intro M
    have hslope : 0 < k ^ 2 * ‖C‖ ^ 2 :=
      mul_pos (sq_pos_of_pos hk) (sq_pos_of_pos (norm_pos_iff.mpr hC))
    refine (eventually_ge_atTop
      (max ℓ (ℓ + (2 * k * ‖B‖ * ‖A‖ - M) / (k ^ 2 * ‖C‖ ^ 2)))).mono fun L hL ↦ ?_
    have hm : 2 * k * ‖B‖ * ‖A‖ - M ≤ k ^ 2 * ‖C‖ ^ 2 * (L - ℓ) := (div_le_iff₀' hslope).mp
      (by linarith [le_max_right ℓ (ℓ + (2 * k * ‖B‖ * ‖A‖ - M) / (k ^ 2 * ‖C‖ ^ 2))])
    linarith [hbound L ((le_max_left _ _).trans hL)]
  have hno_lim : ¬ ∃ z : ℂ, Tendsto (fun L ↦ truncatedKineticMatrixElem ψ ψ'' L) atTop (𝓝 z) := by
    rintro ⟨z, hz⟩
    obtain ⟨L, hL1, hL2⟩ := (((Complex.continuous_re.continuousAt.tendsto.comp hz).eventually
      (eventually_gt_nhds (sub_one_lt z.re))).and
      (hbot.eventually (eventually_lt_atBot (z.re - 1)))).exists
    dsimp only [Function.comp_apply] at hL1; linarith
  exact ⟨hnot0, hbot, hno_lim⟩

/-- Square-well scattering counterexample (`V₀ = 1, ℓ = 1, ℏ = 1, m = 1/2, k = 1`, where
`k' = √2` so `sin(2√2) ≠ 0` and `A, B, C ≠ 0`): neither `[ψ* p̂ ψ]_{-L}^L → 0` nor
`lim_{L → ∞} truncatedKineticMatrixElem ψ ψ'' L` exists. -/
theorem erratum_scattering_boundary_and_integral_diverge :
    ∃ (A B C : ℂ) (ψ ψ' ψ'' : ℝ → ℂ),
      A ≠ 0 ∧ B ≠ 0 ∧ C = 1 ∧
      HasScatteringBC ψ 1 (1 : ℂ) A B C ∧
      IsSchrodingerSolOn 1 (1 / 2 : ℝ) (squareWellPotential 1 1)
        (dispersionEnergy 1 (1 / 2 : ℝ) (1 : ℂ)) ψ ψ' ψ'' ({-1, 1}ᶜ) ∧
      ¬ Tendsto (fun L ↦ star (ψ L) * momentumOp1D 1 ψ' L -
          star (ψ (-L)) * momentumOp1D 1 ψ' (-L)) atTop (𝓝 0) ∧
      Tendsto (fun L ↦ (truncatedKineticMatrixElem ψ ψ'' L).re) atTop atBot ∧
      ¬ ∃ z : ℂ, Tendsto (fun L ↦ truncatedKineticMatrixElem ψ ψ'' L) atTop (𝓝 z) := by
  obtain ⟨A, B, C, ψ, ψ', ψ'', hA, hC, hB_imp, hcont', hbc, hsol⟩ :=
    squareWell_exists_scatteringState one_pos (by norm_num : (0 : ℝ) < 1 / 2)
      one_pos one_pos one_pos
  have hlt_pi : 2 * Real.sqrt 2 < Real.pi :=
    (lt_of_pow_lt_pow_left₀ 2 (by positivity) (by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num : (2 * Real.sqrt 2) ^ 2 < 3 ^ 2)).trans
      Real.pi_gt_three
  have hB : B ≠ 0 := hB_imp <| by
    rw [show 2 * Real.sqrt (1 ^ 2 + 2 * (1 / 2 : ℝ) * 1 / 1 ^ 2) * 1 = 2 * Real.sqrt 2 by norm_num]
    exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos two_pos (Real.sqrt_pos.mpr two_pos)) hlt_pi).ne'
  have hdiv := scatteringState_boundaryFlux_and_integral_diverge one_pos
    (by norm_num : (0 : ℝ) < 1 / 2) one_pos one_pos hsol hcont' hbc
    (fun L _ ↦ intervalIntegrable_of_isSchrodingerSolOn_squareWell one_pos
      (by norm_num : (0 : ℝ) < 1 / 2) hsol L) hA hB (hC ▸ one_ne_zero)
  exact ⟨A, B, C, ψ, ψ', ψ'', hA, hB, hC, hbc, hsol, hdiv.1, hdiv.2.1, hdiv.2.2⟩

/-- Exact boundary flux formula for a Siegert eigenstate (`L ≥ ℓ`):
`(star (ψ L) * ψ' L - star (ψ (-L)) * ψ' (-L)).im = k.re * (‖B‖^2 + ‖C‖^2) * exp(-2 k.im L)`. -/
theorem siegertState_boundaryFlux_formula {ψ ψ' : ℝ → ℂ} {ℓ : ℝ} {k B C : ℂ}
    (hsieg : HasSiegertBC ψ ℓ k B C) (hψ : ∀ x, HasDerivAt ψ (ψ' x) x)
    {L : ℝ} (hLℓ : ℓ ≤ L) :
    (star (ψ L) * ψ' L - star (ψ (-L)) * ψ' (-L)).im =
      k.re * (‖B‖ ^ 2 + ‖C‖ ^ 2) * Real.exp (-2 * k.im * L) := by
  have hR := probCurrent_siegert_right hsieg hψ hLℓ
  have hL := probCurrent_siegert_left hsieg hψ (by linarith : -L ≤ -ℓ)
  simp only [probCurrent_apply] at hR hL
  rw [Complex.sub_im, hR, hL, show 2 * k.im * (-L) = -2 * k.im * L by ring]; ring

/-- Exact momentum boundary flux formula for a Siegert eigenstate (`L ≥ ℓ`). -/
theorem siegertState_momentumFlux_re_formula (ℏ : ℝ) {ψ ψ' : ℝ → ℂ} {ℓ : ℝ} {k B C : ℂ}
    (hsieg : HasSiegertBC ψ ℓ k B C) (hψ : ∀ x, HasDerivAt ψ (ψ' x) x)
    {L : ℝ} (hLℓ : ℓ ≤ L) :
    (star (ψ L) * momentumOp1D ℏ ψ' L - star (ψ (-L)) * momentumOp1D ℏ ψ' (-L)).re =
      ℏ * k.re * (‖B‖ ^ 2 + ‖C‖ ^ 2) * Real.exp (-2 * k.im * L) := by
  rw [(momentumFlux_re_eq_hbar_mul_probCurrent_diff ℏ ψ ψ' L).1.trans
    (momentumFlux_re_eq_hbar_mul_probCurrent_diff ℏ ψ ψ' L).2,
    siegertState_boundaryFlux_formula hsieg hψ hLℓ]; ring

private lemma siegert_norm_sq_pos {B C : ℂ} (hne : B ≠ 0 ∨ C ≠ 0) : 0 < ‖B‖ ^ 2 + ‖C‖ ^ 2 :=
  hne.elim (fun hB ↦ add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hB)) (sq_nonneg _))
    (fun hC ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hC)))

/-- Resonant states (`0 < k.re`, `k.im < 0`, nontrivial `B, C`) have boundary flux diverging to
`+∞` as `L → ∞`. -/
theorem resonantState_boundaryFlux_tendsto_atTop {ψ ψ' : ℝ → ℂ} {ℓ : ℝ} {k B C : ℂ}
    (hsieg : HasSiegertBC ψ ℓ k B C) (hψ : ∀ x, HasDerivAt ψ (ψ' x) x)
    (hre : 0 < k.re) (him : k.im < 0) (hne : B ≠ 0 ∨ C ≠ 0) :
    Tendsto (fun L ↦ (star (ψ L) * ψ' L - star (ψ (-L)) * ψ' (-L)).im) atTop atTop :=
  Tendsto.congr' ((eventually_ge_atTop ℓ).mono fun _ hL ↦
    (siegertState_boundaryFlux_formula hsieg hψ hL).symm)
    ((Real.tendsto_exp_atTop.comp
      (Tendsto.const_mul_atTop (by linarith : 0 < -2 * k.im) tendsto_id)).const_mul_atTop
      (mul_pos hre (siegert_norm_sq_pos hne)))

/-- Anti-resonant states (`k.re < 0`, `k.im < 0`, nontrivial `B, C`) have outward boundary flux
diverging to `-∞` as `L → ∞` (representing incoming flux). -/
theorem antiResonantState_boundaryFlux_tendsto_atBot {ψ ψ' : ℝ → ℂ} {ℓ : ℝ} {k B C : ℂ}
    (hsieg : HasSiegertBC ψ ℓ k B C) (hψ : ∀ x, HasDerivAt ψ (ψ' x) x)
    (hre : k.re < 0) (him : k.im < 0) (hne : B ≠ 0 ∨ C ≠ 0) :
    Tendsto (fun L ↦ (star (ψ L) * ψ' L - star (ψ (-L)) * ψ' (-L)).im) atTop atBot :=
  Tendsto.congr' ((eventually_ge_atTop ℓ).mono fun _ hL ↦
    (siegertState_boundaryFlux_formula hsieg hψ hL).symm)
    ((Real.tendsto_exp_atTop.comp
      (Tendsto.const_mul_atTop (by linarith : 0 < -2 * k.im) tendsto_id)).const_mul_atTop_of_neg
      (mul_neg_of_neg_of_pos hre (siegert_norm_sq_pos hne)))

/-- Purely imaginary `k` (`k.re = 0`, covering both bound and anti-bound states) has identically
zero boundary flux for all `L ≥ ℓ`. -/
theorem imagAxisSiegert_boundaryFlux_eq_zero {ψ ψ' : ℝ → ℂ} {ℓ : ℝ} {k B C : ℂ}
    (hsieg : HasSiegertBC ψ ℓ k B C) (hψ : ∀ x, HasDerivAt ψ (ψ' x) x)
    (hre : k.re = 0) {L : ℝ} (hLℓ : ℓ ≤ L) :
    (star (ψ L) * ψ' L - star (ψ (-L)) * ψ' (-L)).im = 0 := by
  rw [siegertState_boundaryFlux_formula hsieg hψ hLℓ, hre, zero_mul, zero_mul]

end IntegrationByPartsAndFlux

end Papers.arxiv_2106_15068

end

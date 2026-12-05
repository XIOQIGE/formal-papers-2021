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

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Papers.arxiv_2106_15068.SiegertSpectrum

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Continuum Scattering, Conjugate Symmetry, and Antilinear Time-Reversal Breaking

Formalization of Sections 2.2 (continuum scattering witness, conjugate symmetry, survival
probability time-reversal symmetry `fig3`) and 2.3 (antilinear time-reversal symmetry breaking,
Eq. `(14)`) of Naomichi Hatano, "What is the resonant state in open quantum systems?"
(`arXiv:2106.15068v1`).

## Main declarations

- §2.2: `squareWell_exists_scatteringState`, `isSchrodingerSolOn_conj`, `hasScatteringBC_conj`,
  `hasSiegertBC_conj`, `neg_star_re`, `neg_star_im`, `neg_star_involutive`,
  `neg_star_mem_fourthQuad_iff`, `neg_star_mem_thirdQuad_iff`, `neg_star_imagAxis`,
  `dispersionEnergy_neg_star`, `survivalAmplitude_neg_time_eq_star`,
  `survivalProb_timeReversal_symm`, `survivalProbSq_timeReversal_symm`.
- §2.3: `antilinear_eq120`, `antilinear_comm_eigenstate`, `antilinear_comm_eigenstate_clm`,
  `antilinear_nondegenerate_real_eigenvalue_collinear`,
  `antilinear_complex_eigenvalue_symmetry_breaking`, `IsAntiunitary`, `linear_comm_eigenstate`,
  `complexConj_not_linear_and_fails_linear_pullout`, `coordConj2`, `rotSkewHam2`,
  `antilinear_symmetry_breaking_witness`.

## Source correspondence

Formalizes Sections 2.2–2.3, Eq. `(14)` (``) and Figs. `fig2`–`fig3`, of Naomichi
Hatano, *"What is the resonant state in open quantum systems?"*, `arXiv:2106.15068v1`
(`hatano_updated.tex`).

## Formalization Notes

None.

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

private lemma hasDerivAt_expCombo (A B c : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ A * Complex.exp (c * y) + B * Complex.exp ((-c) * y))
      (c * (A * Complex.exp (c * x) - B * Complex.exp ((-c) * x))) x ∧
    HasDerivAt (fun y : ℝ ↦ c * (A * Complex.exp (c * y) - B * Complex.exp ((-c) * y)))
      (c ^ 2 * (A * Complex.exp (c * x) + B * Complex.exp ((-c) * x))) x := by
  have h1 : ∀ a b : ℂ, HasDerivAt (fun y : ℝ ↦ a * Complex.exp (b * y))
      (a * b * Complex.exp (b * x)) x := fun a b ↦
    ((hasDerivAt_cexp_const_ofReal b x).const_mul a).congr_deriv (by ring)
  exact ⟨((h1 A c).add (h1 B (-c))).congr_deriv (by ring),
    (((h1 A c).sub (h1 B (-c))).const_mul c).congr_deriv (by ring)⟩

/-! ## Section 2.2: Square-well continuum scattering and time-reversal symmetries -/

section SquareWellScatteringAndConjugate

/-- Explicit continuum scattering eigenstate of the square-well potential for every `k > 0`. -/
theorem squareWell_exists_scatteringState {ℏ m ℓ V₀ k : ℝ}
    (hℏ : 0 < ℏ) (hm : 0 < m) (hℓ : 0 < ℓ) (hV₀ : 0 < V₀) (hk : 0 < k) :
    ∃ (A B C : ℂ) (ψ ψ' ψ'' : ℝ → ℂ),
      A ≠ 0 ∧ C = 1 ∧
      (Real.sin (2 * Real.sqrt (k ^ 2 + 2 * m * V₀ / ℏ ^ 2) * ℓ) ≠ 0 → B ≠ 0) ∧
      Continuous ψ' ∧
      HasScatteringBC ψ ℓ (k : ℂ) A B C ∧
      IsSchrodingerSolOn ℏ m (squareWellPotential V₀ ℓ) (dispersionEnergy ℏ m (k : ℂ))
        ψ ψ' ψ'' ({-ℓ, ℓ}ᶜ) := by
  let k' : ℝ := Real.sqrt (k ^ 2 + 2 * m * V₀ / ℏ ^ 2)
  have hk'_sq : k' ^ 2 = k ^ 2 + 2 * m * V₀ / ℏ ^ 2 := Real.sq_sqrt (by positivity)
  have hk'_pos : 0 < k' := Real.sqrt_pos.mpr (by positivity)
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hk'c : (k' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk'_pos.ne'
  let kc : ℂ := Complex.I * k; let kc' : ℂ := Complex.I * k'; let C : ℂ := 1
  let F : ℂ := (((k' + k) / (2 * k') : ℝ) : ℂ) *
    Complex.exp (Complex.I * (((k - k') * ℓ : ℝ) : ℂ))
  let G : ℂ := (((k' - k) / (2 * k') : ℝ) : ℂ) *
    Complex.exp (Complex.I * (((k + k') * ℓ : ℝ) : ℂ))
  let θ : ℂ := 2 * ((k' * ℓ : ℝ) : ℂ)
  let A : ℂ := Complex.exp (2 * kc * ℓ) * (Complex.cos (2 * (k' : ℂ) * ℓ) -
    Complex.I * (((k ^ 2 + k' ^ 2) / (2 * k * k') : ℝ) : ℂ) * Complex.sin (2 * (k' : ℂ) * ℓ))
  let B : ℂ := Complex.I * (((k' ^ 2 - k ^ 2) / (2 * k * k') : ℝ) : ℂ) *
    (Real.sin (2 * k' * ℓ) : ℂ)
  have hFp : F * Complex.exp (kc' * ℓ) =
      (((k' + k) / (2 * k') : ℝ) : ℂ) * Complex.exp (kc * ℓ) := by
    dsimp only [F, kc, kc']; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hGm : G * Complex.exp (-kc' * ℓ) =
      (((k' - k) / (2 * k') : ℝ) : ℂ) * Complex.exp (kc * ℓ) := by
    dsimp only [G, kc, kc']; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hRV : F * Complex.exp (kc' * ℓ) + G * Complex.exp (-kc' * ℓ) =
      C * Complex.exp (kc * ℓ) := by
    rw [hFp, hGm]; dsimp only [C]; push_cast; field_simp [hk'c]; ring
  have hRD : kc' * (F * Complex.exp (kc' * ℓ) - G * Complex.exp (-kc' * ℓ)) =
      kc * C * Complex.exp (kc * ℓ) := by
    rw [hFp, hGm]; dsimp only [C, kc, kc']; push_cast; field_simp [hk'c]; ring
  have hFeM : F * Complex.exp (-kc' * ℓ) = (((k' + k) / (2 * k') : ℝ) : ℂ) *
      Complex.exp (kc * ℓ) * Complex.exp ((-θ) * Complex.I) := by
    dsimp only [F, kc, kc', θ]; simp only [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hGeP : G * Complex.exp (kc' * ℓ) = (((k' - k) / (2 * k') : ℝ) : ℂ) *
      Complex.exp (kc * ℓ) * Complex.exp (θ * Complex.I) := by
    dsimp only [G, kc, kc', θ]; simp only [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hAeM : A * Complex.exp (-kc * ℓ) = Complex.exp (kc * ℓ) * (Complex.cos θ -
      Complex.I * (((k ^ 2 + k' ^ 2) / (2 * k * k') : ℝ) : ℂ) * Complex.sin θ) := by
    have hθ : (2 : ℂ) * (k' : ℂ) * (ℓ : ℂ) = θ := by dsimp only [θ]; push_cast; ring
    dsimp only [A, kc]; rw [mul_right_comm, ← Complex.exp_add,
      show 2 * (Complex.I * k) * ℓ + -(Complex.I * k) * ℓ = Complex.I * k * ℓ by ring, hθ]
  have hBeP : B * Complex.exp (kc * ℓ) = Complex.exp (kc * ℓ) * (Complex.I *
      (((k' ^ 2 - k ^ 2) / (2 * k * k') : ℝ) : ℂ) * Complex.sin θ) := by
    dsimp only [B, kc, θ]; rw [Complex.ofReal_sin, mul_comm _ (Complex.exp _),
      show ((2 * k' * ℓ : ℝ) : ℂ) = 2 * ((k' * ℓ : ℝ) : ℂ) by push_cast; ring]
  have hLV : A * Complex.exp (-kc * ℓ) + B * Complex.exp (kc * ℓ) =
      F * Complex.exp (-kc' * ℓ) + G * Complex.exp (kc' * ℓ) := by
    rw [hAeM, hBeP, hFeM, hGeP]
    simp only [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    push_cast; field_simp [hkc, hk'c]; ring
  have hLD : kc * (A * Complex.exp (-kc * ℓ) - B * Complex.exp (kc * ℓ)) =
      kc' * (F * Complex.exp (-kc' * ℓ) - G * Complex.exp (kc' * ℓ)) := by
    rw [hAeM, hBeP, hFeM, hGeP]
    simp only [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    dsimp only [kc, kc']; push_cast; field_simp [hkc, hk'c]; ring
  let fL : ℝ → ℂ := fun x ↦ A * Complex.exp (kc * x) + B * Complex.exp ((-kc) * x)
  let fM : ℝ → ℂ := fun x ↦ F * Complex.exp (kc' * x) + G * Complex.exp ((-kc') * x)
  let fR : ℝ → ℂ := fun x ↦ C * Complex.exp (kc * x)
  let gL : ℝ → ℂ := fun x ↦ kc * (A * Complex.exp (kc * x) - B * Complex.exp ((-kc) * x))
  let gM : ℝ → ℂ := fun x ↦ kc' * (F * Complex.exp (kc' * x) - G * Complex.exp ((-kc') * x))
  let gR : ℝ → ℂ := fun x ↦ kc * C * Complex.exp (kc * x)
  let hL2 : ℝ → ℂ := fun x ↦ -((k : ℂ) ^ 2) * fL x
  let hM2 : ℝ → ℂ := fun x ↦ -((k' : ℂ) ^ 2) * fM x
  let hR2' : ℝ → ℂ := fun x ↦ -((k : ℂ) ^ 2) * fR x
  have hv1 : fL (-ℓ) = fM (-ℓ) := by simpa [fL, fM, mul_neg, neg_mul] using hLV
  have hv2 : fM ℓ = fR ℓ := by simpa [fM, fR, neg_mul] using hRV
  have hd1 : gL (-ℓ) = gM (-ℓ) := by simpa [gL, gM, mul_neg, neg_mul] using hLD
  have hd2 : gM ℓ = gR ℓ := by simpa [gM, gR, neg_mul] using hRD
  have hgL : ∀ x, HasDerivAt gL (hL2 x) x := fun x ↦ (hasDerivAt_expCombo A B kc x).2.congr_deriv
    (by dsimp only [hL2, fL, kc]; rw [mul_pow, Complex.I_sq]; ring)
  have hgM : ∀ x, HasDerivAt gM (hM2 x) x := fun x ↦ (hasDerivAt_expCombo F G kc' x).2.congr_deriv
    (by dsimp only [hM2, fM, kc']; rw [mul_pow, Complex.I_sq]; ring)
  have hgR : ∀ x, HasDerivAt gR (hR2' x) x := fun x ↦
    ((hasDerivAt_cexp_const_ofReal kc x).const_mul (kc * C)).congr_deriv (by
      dsimp only [hR2', fR, kc]; linear_combination
        C * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * (k : ℂ) ^ 2 * Complex.I_sq)
  let ψ := pw3 ℓ fL fM fR; let ψ' := pw3 ℓ gL gM gR; let ψ'' := pw3 ℓ hL2 hM2 hR2'
  have hψ'_cont : Continuous ψ' :=
    pw3_continuous hℓ (by fun_prop) (by fun_prop) (by fun_prop) hd1 hd2
  have hschr : ∀ x ∈ ({-ℓ, ℓ}ᶜ : Set ℝ),
      -(((ℏ : ℂ) ^ 2) / (2 * (m : ℂ))) * ψ'' x + (squareWellPotential V₀ ℓ x : ℂ) * ψ x =
        dispersionEnergy ℏ m (k : ℂ) * ψ x := fun x hx ↦ by
    have hx_ne : x ≠ -ℓ ∧ x ≠ ℓ := by simpa using hx
    have hℏc : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ.ne'
    have hmc : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
    rw [dispersionEnergy_ofReal]
    rcases lt_or_gt_of_ne hx_ne.1 with hx1 | hx2
    · have hV0 := squareWellPotential_of_lt_abs (V₀ := V₀) (ℓ := ℓ)
        (lt_abs.mpr (Or.inr (by linarith)))
      rw [hV0]; simp [ψ, ψ'', pw3, hL2, hx1]; ring
    · rcases lt_or_gt_of_ne hx_ne.2 with hx3 | hx4
      · have hV0 := squareWellPotential_of_abs_le (V₀ := V₀) (ℓ := ℓ)
          (abs_le.mpr ⟨hx2.le, hx3.le⟩)
        rw [hV0]
        simp only [neg_mul, pw3, not_lt.mpr hx2.le, ↓reduceIte, hx3.le, mul_neg, neg_neg,
          ofReal_neg, ofReal_div, ofReal_mul, ofReal_pow, ofReal_ofNat, ψ'', hM2, ψ]
        rw [show (k' : ℂ) ^ 2 = (k : ℂ) ^ 2 + 2 * (m : ℂ) * (V₀ : ℂ) / (ℏ : ℂ) ^ 2 by
          exact_mod_cast hk'_sq]
        field_simp [hℏc, hmc]; ring
      · have hV0 := squareWellPotential_of_lt_abs (V₀ := V₀) (ℓ := ℓ) (lt_abs.mpr (Or.inl hx4))
        rw [hV0]
        simp [ψ, ψ'', pw3, hR2', show ¬ x < -ℓ by linarith, show ¬ x ≤ ℓ by linarith]; ring
  have hsol : IsSchrodingerSolOn ℏ m (squareWellPotential V₀ ℓ)
      (dispersionEnergy ℏ m (k : ℂ)) ψ ψ' ψ'' ({-ℓ, ℓ}ᶜ) :=
    (isSchrodingerSolOn_iff _ _ _ _ _ _ _ _).mpr ⟨pw3_hasDerivAt hℓ
      (fun x ↦ (hasDerivAt_expCombo A B kc x).1) (fun x ↦ (hasDerivAt_expCombo F G kc' x).1)
      (fun x ↦ ((hasDerivAt_cexp_const_ofReal kc x).const_mul C).congr_deriv
        (by dsimp only [gR]; ring)) hv1 hv2 hd1 hd2,
      pw3_hasDerivAt_off hℓ hgL hgM hgR hd1 hd2, hschr⟩
  have hbc : HasScatteringBC ψ ℓ (k : ℂ) A B C := (hasScatteringBC_iff ψ ℓ (k : ℂ) A B C).mpr
    ⟨fun _ hx ↦ by dsimp only [ψ]; rw [pw3_left hℓ hv1 hx]; simp [fL, kc, neg_mul],
     fun _ hx ↦ by dsimp only [ψ]; rw [pw3_right hℓ hv2 hx]⟩
  have hA_ne : A ≠ 0 := fun hA0 ↦ one_ne_zero
    ((no_nontrivial_real_siegert_eigenstate hℏ hm hℓ hk.ne' hsol hψ'_cont.continuousOn
      ((hasSiegertBC_def ψ ℓ (k : ℂ) B C).mpr (hA0 ▸ hbc))).2)
  have hB_ne : Real.sin (2 * k' * ℓ) ≠ 0 → B ≠ 0 := fun hsin ↦ by
    have hpos : 0 < 2 * m * V₀ / ℏ ^ 2 := by positivity
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr
      (div_ne_zero (by rw [hk'_sq]; linarith) (by positivity)))) (Complex.ofReal_ne_zero.mpr hsin)
  exact ⟨A, B, C, ψ, ψ', ψ'', hA_ne, rfl, hB_ne, hψ'_cont, hbc, hsol⟩

/-- Complex conjugation maps any 1D Schrödinger solution `(ψ, ψ', ψ'')` at energy `E` to a
solution `(star ∘ ψ, star ∘ ψ', star ∘ ψ'')` at conjugate energy `star E`. -/
theorem isSchrodingerSolOn_conj {ℏ m : ℝ} {V : ℝ → ℝ} {E : ℂ}
    {ψ ψ' ψ'' : ℝ → ℂ} {S : Set ℝ} (h : IsSchrodingerSolOn ℏ m V E ψ ψ' ψ'' S) :
    IsSchrodingerSolOn ℏ m V (star E) (star ∘ ψ) (star ∘ ψ') (star ∘ ψ'') S := by
  rw [isSchrodingerSolOn_iff]
  refine ⟨fun x ↦ (h.hasDerivAt x).star, fun x hx ↦ (h.hasDerivAt_deriv hx).star, fun x hx ↦ ?_⟩
  simpa [Complex.star_def, Function.comp_apply] using congr_arg star (h.schrodinger_eq hx)

/-- Complex conjugation preserves scattering boundary conditions under `k ↦ -star k`. -/
theorem hasScatteringBC_conj (ψ : ℝ → ℂ) (ℓ : ℝ) (k A B C : ℂ) :
    HasScatteringBC ψ ℓ k A B C ↔
      HasScatteringBC (star ∘ ψ) ℓ (-star k) (star A) (star B) (star C) := by
  have hfwd : ∀ {φ : ℝ → ℂ} {κ a b c : ℂ}, HasScatteringBC φ ℓ κ a b c →
      HasScatteringBC (star ∘ φ) ℓ (-star κ) (star a) (star b) (star c) := fun h ↦ by
    rw [hasScatteringBC_iff]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [Function.comp_apply, hasScatteringBC_left h hx, Complex.star_def,
        map_add, map_mul, ← Complex.exp_conj]
      congr 2 <;> simp [mul_assoc, Complex.conj_ofReal]
    · simp only [Function.comp_apply, hasScatteringBC_right h hx, Complex.star_def,
        map_mul, ← Complex.exp_conj]
      congr 2; simp [mul_assoc, Complex.conj_ofReal]
  exact ⟨hfwd, fun h ↦ by simpa [Function.comp_def] using hfwd h⟩

/-- Complex conjugation preserves the Siegert boundary condition under `k ↦ -star k`. -/
theorem hasSiegertBC_conj (ψ : ℝ → ℂ) (ℓ : ℝ) (k B C : ℂ) :
    HasSiegertBC ψ ℓ k B C ↔ HasSiegertBC (star ∘ ψ) ℓ (-star k) (star B) (star C) := by
  simpa [hasSiegertBC_def, star_zero] using hasScatteringBC_conj ψ ℓ k 0 B C

/-- Real part of the conjugate-reflection map `k ↦ -star k`. -/
@[simp] theorem neg_star_re (k : ℂ) : (-star k).re = -k.re := by simp

/-- Imaginary part of the conjugate-reflection map `k ↦ -star k`. -/
theorem neg_star_im (k : ℂ) : (-star k).im = k.im := by simp

/-- Involution property of `k ↦ -star k`. -/
theorem neg_star_involutive (k : ℂ) : -star (-star k) = k := by simp

/-- `k ↦ -star k` sends the third quadrant (anti-resonant) to the fourth quadrant (resonant). -/
theorem neg_star_mem_fourthQuad_iff (k : ℂ) :
    (0 < (-star k).re ∧ (-star k).im < 0) ↔ (k.re < 0 ∧ k.im < 0) := by simp

/-- `k ↦ -star k` sends the fourth quadrant (resonant) to the third quadrant (anti-resonant). -/
theorem neg_star_mem_thirdQuad_iff (k : ℂ) :
    ((-star k).re < 0 ∧ (-star k).im < 0) ↔ (0 < k.re ∧ k.im < 0) := by simp

/-- `k ↦ -star k` fixes every point on the imaginary axis (bound and anti-bound states). -/
theorem neg_star_imagAxis (κ : ℝ) : -star (Complex.I * (κ : ℂ)) = Complex.I * (κ : ℂ) := by simp

/-- Dispersion energy under `k ↦ -star k` equals the complex conjugate energy. -/
theorem dispersionEnergy_neg_star (ℏ m : ℝ) (k : ℂ) :
    dispersionEnergy ℏ m (-star k) = star (dispersionEnergy ℏ m k) := by
  rw [dispersionEnergy_neg, dispersionEnergy_star]

/-- Time-reversed survival amplitude equals the complex conjugate of the forward amplitude. -/
theorem survivalAmplitude_neg_time_eq_star {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    (ℏ t : ℝ) (ψ₀ : E) :
    ⟪ψ₀, NormedSpace.exp ((-(Complex.I * ((-t : ℝ) : ℂ) / (ℏ : ℂ))) • H) ψ₀⟫_ℂ =
      star ⟪ψ₀, NormedSpace.exp ((-(Complex.I * (t : ℂ) / (ℏ : ℂ))) • H) ψ₀⟫_ℂ := by
  have hexp : star (NormedSpace.exp ((-(Complex.I * (t : ℂ) / (ℏ : ℂ))) • H)) =
      NormedSpace.exp ((-(Complex.I * ((-t : ℝ) : ℂ) / (ℏ : ℂ))) • H) := by
    rw [NormedSpace.star_exp, star_smul, hH.star_eq]; congr 2; simp
  rw [← hexp, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact (inner_conj_symm _ _).symm

/-- Time-reversal symmetry `t ↔ -t` of survival amplitude modulus. -/
theorem survivalProb_timeReversal_symm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    (ℏ t : ℝ) (ψ₀ : E) :
    ‖⟪ψ₀, NormedSpace.exp ((-(Complex.I * (t : ℂ) / (ℏ : ℂ))) • H) ψ₀⟫_ℂ‖ =
      ‖⟪ψ₀, NormedSpace.exp ((-(Complex.I * ((-t : ℝ) : ℂ) / (ℏ : ℂ))) • H) ψ₀⟫_ℂ‖ := by
  rw [survivalAmplitude_neg_time_eq_star hH ℏ t ψ₀, norm_star]

/-- Squared survival probability is even in time `t` for any self-adjoint `H`. -/
theorem survivalProbSq_timeReversal_symm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    (ℏ t : ℝ) (ψ₀ : E) :
    ‖⟪ψ₀, NormedSpace.exp ((-(Complex.I * (t : ℂ) / (ℏ : ℂ))) • H) ψ₀⟫_ℂ‖ ^ 2 =
      ‖⟪ψ₀, NormedSpace.exp ((-(Complex.I * ((-t : ℝ) : ℂ) / (ℏ : ℂ))) • H) ψ₀⟫_ℂ‖ ^ 2 := by
  rw [survivalProb_timeReversal_symm hH ℏ t ψ₀]

end SquareWellScatteringAndConjugate

/-! ## Section 2.3: Antilinear time-reversal symmetry breaking -/

section AntilinearTimeReversal

/-- When `[H, T] = 0` and `H ψ = E • ψ` with antilinear `T`, `T (E • ψ) = H (T ψ)` and
`H (T ψ) = star E • T ψ`. -/
theorem antilinear_eq120 {V : Type*} [AddCommGroup V] [Module ℂ V]
    (H : V →ₗ[ℂ] V) (T : V →ₛₗ[starRingEnd ℂ] V) (hcomm : ∀ x, H (T x) = T (H x))
    {E : ℂ} {ψ : V} (hψ : H ψ = E • ψ) :
    T (E • ψ) = H (T ψ) ∧ H (T ψ) = star E • T ψ := by
  have h1 : T (E • ψ) = H (T ψ) := by rw [← hψ, hcomm]
  exact ⟨h1, by rw [← h1, map_smulₛₗ, Complex.star_def]⟩

/-- If `[H, T] = 0` with antilinear `T`, then `T ψ` is an `H`-eigenstate with eigenvalue
`star E`. -/
theorem antilinear_comm_eigenstate {V : Type*} [AddCommGroup V] [Module ℂ V]
    (H : V →ₗ[ℂ] V) (T : V →ₛₗ[starRingEnd ℂ] V) (hcomm : ∀ x, H (T x) = T (H x))
    {E : ℂ} {ψ : V} (hψ : H ψ = E • ψ) : H (T ψ) = star E • T ψ :=
  (antilinear_eq120 H T hcomm hψ).2

/-- Continuous-linear / continuous-antilinear version of `antilinear_comm_eigenstate`. -/
theorem antilinear_comm_eigenstate_clm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (H : V →L[ℂ] V) (T : V →L⋆[ℂ] V) (hcomm : ∀ x, H (T x) = T (H x))
    {E : ℂ} {ψ : V} (hψ : H ψ = E • ψ) : H (T ψ) = star E • T ψ :=
  antilinear_comm_eigenstate H.toLinearMap T.toLinearMap hcomm hψ

/-- For a nondegenerate real eigenvalue `E` (`E.im = 0`), `T ψ` is collinear with `ψ`. -/
theorem antilinear_nondegenerate_real_eigenvalue_collinear {V : Type*} [AddCommGroup V]
    [Module ℂ V] (H : V →ₗ[ℂ] V) (T : V →ₛₗ[starRingEnd ℂ] V)
    (hcomm : ∀ x, H (T x) = T (H x)) {E : ℂ} {ψ : V} (hψ : H ψ = E • ψ)
    (hE : E.im = 0) (hnondeg : ∀ φ, H φ = E • φ → ∃ c : ℂ, φ = c • ψ) :
    ∃ c : ℂ, T ψ = c • ψ :=
  hnondeg _ <| by
    rw [antilinear_comm_eigenstate H T hcomm hψ, Complex.star_def, Complex.conj_eq_iff_im.mpr hE]

/-- For a complex eigenvalue (`E.im ≠ 0`) with `T ψ ≠ 0`, `ψ` and `T ψ` have distinct
eigenvalues `E ≠ star E`, are linearly independent, and break `T`-collinearity. -/
theorem antilinear_complex_eigenvalue_symmetry_breaking {V : Type*} [AddCommGroup V]
    [Module ℂ V] (H : V →ₗ[ℂ] V) (T : V →ₛₗ[starRingEnd ℂ] V)
    (hcomm : ∀ x, H (T x) = T (H x)) {E : ℂ} {ψ : V} (hψ : H ψ = E • ψ)
    (hE : E.im ≠ 0) (hTψ : T ψ ≠ 0) :
    star E ≠ E ∧ LinearIndependent ℂ ![ψ, T ψ] ∧ ¬ ∃ c : ℂ, T ψ = c • ψ := by
  have hstar : star E ≠ E := fun h ↦ hE (Complex.conj_eq_iff_im.mp h)
  have hT_eig : H (T ψ) = star E • T ψ := antilinear_comm_eigenstate H T hcomm hψ
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ hTψ (by rw [h0, map_zero])
  have hli : LinearIndependent ℂ ![ψ, T ψ] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have hg' : g 0 • ψ + g 1 • T ψ = 0 := by simpa [Fin.sum_univ_two] using hg
    have hH : H (g 0 • ψ + g 1 • T ψ) = 0 := by rw [hg', map_zero]
    rw [map_add, map_smul, map_smul, hψ, hT_eig] at hH
    have hcomb : (g 1 * (star E - E)) • T ψ = 0 := by
      calc (g 1 * (star E - E)) • T ψ
          = g 0 • (E • ψ) + g 1 • (star E • T ψ) - E • (g 0 • ψ + g 1 • T ψ) := by
            simp only [smul_add, smul_smul]; module
        _ = 0 := by rw [hH, hg', smul_zero, sub_zero]
    have hg1 : g 1 = 0 :=
      (mul_eq_zero.mp ((smul_eq_zero.mp hcomb).resolve_right hTψ)).resolve_right
        (sub_ne_zero.mpr hstar)
    have hg0 : g 0 = 0 := (smul_eq_zero.mp (by simpa [hg1] using hg')).resolve_right hψ_ne
    fin_cases i <;> assumption
  refine ⟨hstar, hli, ?_⟩; rintro ⟨c, hc⟩
  exact one_ne_zero (Fintype.linearIndependent_iff.mp hli ![-c, 1]
    (by simp [Fin.sum_univ_two, hc]) 1)

/-- An antilinear operator on a complex inner product space is antiunitary if it is surjective
and conjugates all inner products. -/
def IsAntiunitary {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (T : V →L⋆[ℂ] V) : Prop :=
  Function.Surjective T ∧ ∀ x y : V, ⟪T x, T y⟫_ℂ = star ⟪x, y⟫_ℂ

/-- Defining characterization of `IsAntiunitary`. -/
theorem isAntiunitary_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (T : V →L⋆[ℂ] V) :
    IsAntiunitary T ↔ Function.Surjective T ∧ ∀ x y : V, ⟪T x, T y⟫_ℂ = star ⟪x, y⟫_ℂ := by
  rw [IsAntiunitary]

/-- Simp characterization of `IsAntiunitary`. -/
@[simp]
theorem isAntiunitary_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (T : V →L⋆[ℂ] V) :
    IsAntiunitary T ↔ Function.Surjective T ∧ ∀ x y : V, ⟪T x, T y⟫_ℂ = star ⟪x, y⟫_ℂ := by
  rw [IsAntiunitary]

/-- An antiunitary operator preserves norms. -/
theorem IsAntiunitary.norm_map {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {T : V →L⋆[ℂ] V} (hT : IsAntiunitary T) (x : V) : ‖T x‖ = ‖x‖ := by
  have h1 := congr_arg Complex.re (hT.2 x x)
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.star_def,
    Complex.conj_re, Complex.ofReal_re] at h1
  nlinarith [norm_nonneg (T x), norm_nonneg x]

/-- An antiunitary operator is injective. -/
theorem IsAntiunitary.injective {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {T : V →L⋆[ℂ] V} (hT : IsAntiunitary T) : Function.Injective T := fun x y hxy ↦
  sub_eq_zero.mp (norm_eq_zero.mp
    (by rw [← hT.norm_map (x - y), map_sub, hxy, sub_self, norm_zero]))

/-- Complex conjugation on `ℂ` is antiunitary. -/
theorem isAntiunitary_complexConj :
    IsAntiunitary ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap) :=
  ⟨(starL ℂ : ℂ ≃L⋆[ℂ] ℂ).surjective, fun x y ↦ by simp [starL_apply, mul_comm]⟩

/-- Symmetry-breaking corollary for injective antilinear `T` and nonzero eigenstate `ψ`. -/
theorem antilinear_complex_eigenvalue_symmetry_breaking_of_injective {V : Type*}
    [AddCommGroup V] [Module ℂ V] (H : V →ₗ[ℂ] V) (T : V →ₛₗ[starRingEnd ℂ] V)
    (hT : Function.Injective T) (hcomm : ∀ x, H (T x) = T (H x))
    {E : ℂ} {ψ : V} (hψ : H ψ = E • ψ) (hE : E.im ≠ 0) (hψ_ne : ψ ≠ 0) :
    star E ≠ E ∧ LinearIndependent ℂ ![ψ, T ψ] ∧ ¬ ∃ c : ℂ, T ψ = c • ψ :=
  antilinear_complex_eigenvalue_symmetry_breaking H T hcomm hψ hE
    fun h0 ↦ hψ_ne (hT (h0.trans (map_zero T).symm))

/-- Symmetry-breaking corollary for antiunitary `T` and nonzero eigenstate `ψ`. -/
theorem antilinear_complex_eigenvalue_symmetry_breaking_of_isAntiunitary {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (H : V →L[ℂ] V) (T : V →L⋆[ℂ] V)
    (hT : IsAntiunitary T) (hcomm : ∀ x, H (T x) = T (H x))
    {E : ℂ} {ψ : V} (hψ : H ψ = E • ψ) (hE : E.im ≠ 0) (hψ_ne : ψ ≠ 0) :
    star E ≠ E ∧ LinearIndependent ℂ ![ψ, T ψ] ∧ ¬ ∃ c : ℂ, T ψ = c • ψ :=
  antilinear_complex_eigenvalue_symmetry_breaking_of_injective H.toLinearMap T.toLinearMap
    hT.injective hcomm hψ hE hψ_ne

/-- By contrast, if `T` were `ℂ`-linear and `[H, T] = 0`, `T ψ` would keep the same eigenvalue
`E`. -/
theorem linear_comm_eigenstate {V : Type*} [AddCommGroup V] [Module ℂ V]
    (H T : V →ₗ[ℂ] V) (hcomm : ∀ x, H (T x) = T (H x)) {E : ℂ} {ψ : V} (hψ : H ψ = E • ψ) :
    H (T ψ) = E • T ψ := by rw [hcomm, hψ, map_smul]

/-- Contrast example showing why antilinearity matters: `Complex.conjCLE` is not `ℂ`-linear,
and for `H = Complex.I • 1` on `ℂ` with eigenstate `ψ = 1` (`H ψ = I • ψ`),
`T (I • 1) = -I ≠ I = I • T 1`, confirming why the linear-`T` step `T (E • ψ) = E • T ψ` fails. -/
theorem complexConj_not_linear_and_fails_linear_pullout :
    let H : ℂ →L[ℂ] ℂ := Complex.I • (1 : ℂ →L[ℂ] ℂ)
    let T : ℂ →L⋆[ℂ] ℂ := (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap
    H (1 : ℂ) = Complex.I • (1 : ℂ) ∧
      T (H (1 : ℂ)) ≠ Complex.I • T (1 : ℂ) ∧
      ¬ ∃ L : ℂ →ₗ[ℂ] ℂ, ∀ x : ℂ, L x = Complex.conjCLE x := by
  refine ⟨by simp, ?_, ?_⟩
  · simp only [smul_apply, one_apply_eq_self, smul_eq_mul, mul_one,
      ContinuousLinearEquiv.coe_coe, starL_apply, star_one, Complex.star_def, Complex.conj_I]
    exact fun h ↦ Complex.I_ne_zero (by linear_combination -h / 2)
  · rintro ⟨L, hL⟩; have hI := hL Complex.I
    rw [show Complex.I = Complex.I • (1 : ℂ) by simp, map_smul, hL 1] at hI
    simp only [Complex.conjCLE_apply, map_one, smul_eq_mul, mul_one, Complex.conj_I] at hI
    exact Complex.I_ne_zero (by linear_combination hI / 2)

/-- Coordinatewise complex conjugation on `EuclideanSpace ℂ (Fin 2)`. -/
def coordConj2 : EuclideanSpace ℂ (Fin 2) →L⋆[ℂ] EuclideanSpace ℂ (Fin 2) :=
  { toFun := fun v ↦ (EuclideanSpace.equiv (Fin 2) ℂ).symm fun i ↦ star (v i)
    map_add' := fun u v ↦ by ext i; simp [star_add]
    map_smul' := fun c v ↦ by ext i; simp [star_mul, mul_comm]
    cont := (EuclideanSpace.equiv (Fin 2) ℂ).symm.continuous.comp <| continuous_pi fun i ↦
      Complex.continuous_conj.comp ((continuous_apply i).comp
        (EuclideanSpace.equiv (Fin 2) ℂ).continuous) }

/-- Defining equation for `coordConj2`. -/
theorem coordConj2_def :
    coordConj2 =
      { toFun := fun v ↦ (EuclideanSpace.equiv (Fin 2) ℂ).symm fun i ↦ star (v i)
        map_add' := fun u v ↦ by ext i; simp [star_add]
        map_smul' := fun c v ↦ by ext i; simp [star_mul, mul_comm]
        cont := (EuclideanSpace.equiv (Fin 2) ℂ).symm.continuous.comp <| continuous_pi fun i ↦
          Complex.continuous_conj.comp ((continuous_apply i).comp
            (EuclideanSpace.equiv (Fin 2) ℂ).continuous) } := by rw [coordConj2]

/-- Coordinatewise action of `coordConj2`. -/
@[simp] theorem coordConj2_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    coordConj2 v i = star (v i) := by rw [coordConj2_def]; rfl

/-- `coordConj2` is antiunitary on `EuclideanSpace ℂ (Fin 2)`. -/
theorem isAntiunitary_coordConj2 : IsAntiunitary coordConj2 :=
  ⟨fun y ↦ ⟨coordConj2 y, by ext i; simp⟩, fun x y ↦ by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]⟩

/-- Real `2 × 2` skew-symmetric matrix operator `[[0, -1], [1, 0]]` on
`EuclideanSpace ℂ (Fin 2)`. -/
def rotSkewHam2 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (Matrix.toEuclideanLin (Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 1 then (-1 : ℂ)
    else if i = 1 ∧ j = 0 then 1 else 0)).toContinuousLinearMap

/-- Defining equation for `rotSkewHam2`. -/
theorem rotSkewHam2_def :
    rotSkewHam2 =
      (Matrix.toEuclideanLin (Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 1 then (-1 : ℂ)
        else if i = 1 ∧ j = 0 then 1 else 0)).toContinuousLinearMap := by
  rw [rotSkewHam2]

/-- Coordinatewise action of `rotSkewHam2`. -/
@[simp] theorem rotSkewHam2_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    rotSkewHam2 v i = if i = 0 then -v 1 else v 0 := by
  rw [rotSkewHam2_def]
  change (Matrix.toLpLin 2 2 (Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 1 then (-1 : ℂ) else if i = 1 ∧ j = 0 then 1 else 0) v) i = _
  fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- Genuine `2 × 2` symmetry-breaking witness: `[rotSkewHam2, coordConj2] = 0` and
`E = Complex.I` is nondegenerate, yet the eigenstate `ψ = (1, -I)` is not `coordConj2`-invariant
and `LinearIndependent ℂ ![ψ, coordConj2 ψ]`. -/
theorem antilinear_symmetry_breaking_witness :
    let ψ : EuclideanSpace ℂ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℂ).symm ![1, -Complex.I]
    IsAntiunitary coordConj2 ∧
      (∀ x, rotSkewHam2 (coordConj2 x) = coordConj2 (rotSkewHam2 x)) ∧
      rotSkewHam2 ψ = Complex.I • ψ ∧
      (∀ φ, rotSkewHam2 φ = Complex.I • φ → ∃ c : ℂ, φ = c • ψ) ∧
      LinearIndependent ℂ ![ψ, coordConj2 ψ] ∧
      ¬ ∃ c : ℂ, coordConj2 ψ = c • ψ := by
  let ψ : EuclideanSpace ℂ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℂ).symm ![1, -Complex.I]
  have hcomm : ∀ x, rotSkewHam2 (coordConj2 x) = coordConj2 (rotSkewHam2 x) := fun x ↦ by
    ext i; fin_cases i <;> simp [star_neg]
  have heig : rotSkewHam2 ψ = Complex.I • ψ := by ext i; fin_cases i <;> simp [ψ]
  have hnondeg : ∀ φ, rotSkewHam2 φ = Complex.I • φ → ∃ c : ℂ, φ = c • ψ := fun φ hφ ↦ by
    refine ⟨φ 0, ?_⟩
    have h0 := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v (0 : Fin 2)) hφ
    simp only [rotSkewHam2_apply, Fin.isValue, ↓reduceIte, PiLp.smul_apply, smul_eq_mul] at h0
    ext i; fin_cases i <;> simp [ψ]; linear_combination -h0
  have hψ_ne : ψ ≠ 0 := fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0)
    (by simpa [ψ] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v (0 : Fin 2)) h)
  obtain ⟨_, hli, hncol⟩ := antilinear_complex_eigenvalue_symmetry_breaking_of_isAntiunitary
    rotSkewHam2 coordConj2 isAntiunitary_coordConj2 hcomm heig (by simp) hψ_ne
  exact ⟨isAntiunitary_coordConj2, hcomm, heig, hnondeg, hli, hncol⟩

end AntilinearTimeReversal

end Papers.arxiv_2106_15068

end

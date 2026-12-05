module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augusto Del Zotto, "Enhanced Dissipation
   and Transition Threshold for the Poiseuille Flow in a Periodic Strip", arXiv:2108.11602,
   https://arxiv.org/abs/2108.11602, DOI: https://doi.org/10.1137/21m1444011. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11602.StripSemigroup

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Strip Hypocoercivity Functional, Repaired Theorem 2.1, and Linear Enhanced Dissipation

Global strip hypocoercivity core and time-dependent functional on `StripL2`, orbit derivative
identities, repaired global coercivity and dissipation inequalities, single-band and non-shear
linear enhanced dissipation, and Biot–Savart velocity decay under standard Lean axioms
(`arXiv:2108.11602`).

## Main declarations

- Strip hypocoercivity core and functional:
  `MemStripHypoCore`, `memStripHypoCore_iff`, `memStripHypoCore_realOperator`,
  `exists_nontrivial_memStripHypoCore`, `stripHypoFunctional`, `stripHypoFunctional_def`,
  `stripWeightDxNormSq`, `stripStreamGradDxNormSq`, `stripCrossInner`, `stripLaplacianNormSq`,
  `stripStreamDxyNormSq`, `stripInnerLaplacianWeightDxy`, `stripWeightGradDxNormSq`
- Orbit derivative identities (Proposition 2.3):
  `proposition_2_3_energy`, `proposition_2_3_grad`, `proposition_2_3_cross`,
  `proposition_2_3_weight_stream`
- Repaired Theorem 2.1:
  `theorem_2_1_coercivity`, `theorem_2_1_deriv_repaired`, `theorem_2_1_repaired`
- Linear enhanced dissipation and velocity decay (Theorem 2.2 & Theorem 1.1):
  `norm_poiseuilleSemigroup_projModeL2_le_enhanced_exp`,
  `norm_poiseuilleSemigroup_projNonzeroL2_le_enhanced_exp`,
  `mul_norm_stripPartialX_streamGrad_poiseuilleSemigroup_sq_le`,
  `norm_stripVelNonzero_projModeL2_poiseuilleSemigroup_sq_le`,
  `theorem_2_2`, `theorem_1_1`

## Source correspondence

- Hypocoercivity functional `\eqref{functional}` (ll. 188–190): `stripHypoFunctional`
- Proposition 2.3 `\label{derivat}` `(271)`–`(280)` (ll. 268–282):
  `proposition_2_3_energy`, `proposition_2_3_grad`, `proposition_2_3_cross`,
  `proposition_2_3_weight_stream`
- Repaired Theorem 2.1 `\label{thm hypo}` `(196)`, `(200)`, repaired `(204)` (ll. 193–207):
  `theorem_2_1_coercivity`, `theorem_2_1_deriv_repaired`, `theorem_2_1_repaired`
- Theorem 2.2 `(212)`, `\eqref{enhanced diss}`, `\eqref{stima psi}`, `\eqref{stima velocità}`
  (ll. 209–227, 261): `norm_poiseuilleSemigroup_projModeL2_le_enhanced_exp`,
  `norm_poiseuilleSemigroup_projNonzeroL2_le_enhanced_exp`,
  `mul_norm_stripPartialX_streamGrad_poiseuilleSemigroup_sq_le`,
  `norm_stripVelNonzero_projModeL2_poiseuilleSemigroup_sq_le`, `theorem_2_2`
- Theorem 1.1 `\label{thm hypo intro}` `\eqref{linear enhanced dissipation}` (ll. 100–108):
  `theorem_1_1`

## Formalization Notes

- Equation `(204)` omits a factor of $\nu$ relative to `(234)` and `(311)`;
  `theorem_2_1_deriv_repaired` and `theorem_2_1_repaired` establish the sharp bound with $\nu^2$.
-/

public noncomputable section

namespace Papers.arxiv_2108_11602

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

/-! ### 1. Strip Hypocoercivity Core and Functional -/

/-- Finite-mode classical core for the strip hypocoercivity functional: finitely many nonzero
horizontal Fourier modes, each lying in the second graph-power domain of `modePoiseuillePMap`. -/
def MemStripHypoCore (ν : ℝ) (g : StripL2) : Prop :=
  (∃ N : ℕ, ∀ j : ℤ, N < j.natAbs → stripModeCLM j g = 0) ∧
    (∀ j : ℤ, stripModeCLM j g ∈ (modePoiseuillePMap ν j).domainPow 2)

/-- Characterization of `MemStripHypoCore`. -/
@[simp, grind =] lemma memStripHypoCore_iff (ν : ℝ) (g : StripL2) :
    MemStripHypoCore ν g ↔
      (∃ N : ℕ, ∀ j : ℤ, N < j.natAbs → stripModeCLM j g = 0) ∧
        (∀ j : ℤ, stripModeCLM j g ∈ (modePoiseuillePMap ν j).domainPow 2) := by rfl

/-- Forward invariance of `MemStripHypoCore` under `poiseuilleSemigroup`. -/
theorem memStripHypoCore_realOperator (ν : ℝ) (hν : 0 < ν) (t : ℝ) {g : StripL2}
    (hg : MemStripHypoCore ν g) :
    MemStripHypoCore ν
      ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g) := by
  obtain ⟨⟨N, hN⟩, hdom⟩ := (memStripHypoCore_iff ν g).mp hg
  refine ⟨⟨N, fun j hj ↦ ?_⟩, fun j ↦ ?_⟩
  · rw [stripModeCLM_poiseuilleSemigroup, hN j hj, map_zero]
  · rw [stripModeCLM_poiseuilleSemigroup]
    exact mem_modePoiseuillePMap_domainPow_two_realOperator ν hν j t (hdom j)

private lemma mem_domainPow_two_modeConj {ν : ℝ} {j : ℤ} {w : ModeL2}
    (hw : w ∈ (modePoiseuillePMap ν j).domainPow 2) :
    modeConj w ∈ (modePoiseuillePMap ν (-j)).domainPow 2 := by
  obtain ⟨hw1, hw2⟩ := (mem_modePoiseuillePMap_domainPow_two_iff ν j).mp hw
  refine (mem_modePoiseuillePMap_domainPow_two_iff ν (-j)).mpr
    ⟨memModePoiseuilleDomain_modeConj hw1, ?_⟩
  have hneg : MemModePoiseuilleDomain (-(-j)) w := by simpa using hw1
  rw [modePoiseuilleApply_modeConj ν hneg]
  simpa using memModePoiseuilleDomain_modeConj hw2

/-- Non-vacuity witness: for every $\nu > 0$, `MemStripHypoCore ν` contains a nonzero state in
`StripL2`. -/
theorem exists_nontrivial_memStripHypoCore {ν : ℝ} (hν : 0 < ν) :
    ∃ g : StripL2, g ≠ 0 ∧ MemStripHypoCore ν g := by
  obtain ⟨w₀, hw₀_ne, hw₀_dom⟩ := exists_ne_zero_mem_modePoiseuillePMap_domainPow_two hν 1
  have hpos1 : stripModeCLM (1 : ℤ) (embedModePosCLM 1 w₀) = w₀ := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, stripModeCLM_embedModePosCLM_pos one_ne_zero]
  refine ⟨embedModePosCLM 1 w₀, fun h0 ↦ hw₀_ne ?_, ⟨⟨1, fun j hj ↦ ?_⟩, fun j ↦ ?_⟩⟩
  · have := congrArg (stripModeCLM (1 : ℤ)) h0
    simpa [hpos1] using this
  · exact stripModeCLM_embedModePosCLM_other one_ne_zero (by omega) w₀
  · by_cases h1 : j = 1
    · subst h1; rwa [hpos1]
    · by_cases hm1 : j = -1
      · subst hm1
        rw [stripModeCLM_neg_eq_modeConj, hpos1]
        exact mem_domainPow_two_modeConj hw₀_dom
      · rw [stripModeCLM_embedModePosCLM_other one_ne_zero (by omega) w₀]
        exact Submodule.zero_mem _

/-- Global time-weighted hypocoercivity functional $\Phi(t)$ on `StripL2`. -/
def stripHypoFunctional (α β γ ν t : ℝ) (f : StripL2) : ℝ :=
  2 * Real.pi * ∑' j : ℤ, modeHypoFunctional α β γ ν t j (stripModeCLM j f)

/-- Definitional formula for `stripHypoFunctional`. -/
lemma stripHypoFunctional_def (α β γ ν t : ℝ) (f : StripL2) :
    stripHypoFunctional α β γ ν t f =
      2 * Real.pi * ∑' j : ℤ, modeHypoFunctional α β γ ν t j (stripModeCLM j f) := by rfl

/-- Squared $L^2$ norm $\|y \partial_x f\|_{L^2}^2$ via Parseval over horizontal modes. -/
def stripWeightDxNormSq (f : StripL2) : ℝ :=
  2 * Real.pi * ∑' j : ℤ, (j : ℝ) ^ 2 * ‖modeMulY (stripModeCLM j f)‖ ^ 2

/-- Definitional formula for `stripWeightDxNormSq`. -/
lemma stripWeightDxNormSq_def (f : StripL2) :
    stripWeightDxNormSq f =
      2 * Real.pi * ∑' j : ℤ, (j : ℝ) ^ 2 * ‖modeMulY (stripModeCLM j f)‖ ^ 2 := by rfl

/-- Squared $L^2$ norm $\|\nabla \partial_x \psi\|_{L^2}^2$ via Parseval over horizontal modes. -/
def stripStreamGradDxNormSq (f : StripL2) : ℝ :=
  2 * Real.pi * ∑' j : ℤ, modeStreamGradDxNormSq j (stripModeCLM j f)

/-- Definitional formula for `stripStreamGradDxNormSq`. -/
lemma stripStreamGradDxNormSq_def (f : StripL2) :
    stripStreamGradDxNormSq f =
      2 * Real.pi * ∑' j : ℤ, modeStreamGradDxNormSq j (stripModeCLM j f) := by rfl

/-- Global cross inner product $\langle \partial_y f, y \partial_x f \rangle_{L^2}$ via Parseval
over horizontal modes. -/
def stripCrossInner (f : StripL2) : ℝ :=
  2 * Real.pi * ∑' j : ℤ, modeCrossInner j (stripModeCLM j f)

/-- Definitional formula for `stripCrossInner`. -/
lemma stripCrossInner_def (f : StripL2) :
    stripCrossInner f = 2 * Real.pi * ∑' j : ℤ, modeCrossInner j (stripModeCLM j f) := by rfl

/-- Squared $L^2$ norm $\|\Delta f\|_{L^2}^2$ via Parseval over horizontal modes. -/
def stripLaplacianNormSq (f : StripL2) : ℝ :=
  2 * Real.pi * ∑' j : ℤ, ‖modeLaplacian j (stripModeCLM j f)‖ ^ 2

/-- Definitional formula for `stripLaplacianNormSq`. -/
lemma stripLaplacianNormSq_def (f : StripL2) :
    stripLaplacianNormSq f =
      2 * Real.pi * ∑' j : ℤ, ‖modeLaplacian j (stripModeCLM j f)‖ ^ 2 := by rfl

/-- Squared $L^2$ norm $\|\partial_{xy} \psi\|_{L^2}^2$ via Parseval over horizontal modes. -/
def stripStreamDxyNormSq (f : StripL2) : ℝ :=
  2 * Real.pi * ∑' j : ℤ, (j : ℝ) ^ 2 * ‖modeStreamDy j (stripModeCLM j f)‖ ^ 2

/-- Definitional formula for `stripStreamDxyNormSq`. -/
lemma stripStreamDxyNormSq_def (f : StripL2) :
    stripStreamDxyNormSq f =
      2 * Real.pi * ∑' j : ℤ, (j : ℝ) ^ 2 * ‖modeStreamDy j (stripModeCLM j f)‖ ^ 2 := by rfl

/-- Global inner product $\langle \Delta f, y \partial_{xy} f \rangle_{L^2}$ via Parseval over
horizontal modes. -/
def stripInnerLaplacianWeightDxy (f : StripL2) : ℝ :=
  2 * Real.pi * ∑' j : ℤ,
    (⟪modeLaplacian j (stripModeCLM j f),
      (Complex.I * (j : ℂ)) • modeMulY (modeDerivY (stripModeCLM j f))⟫_ℂ).re

/-- Definitional formula for `stripInnerLaplacianWeightDxy`. -/
lemma stripInnerLaplacianWeightDxy_def (f : StripL2) :
    stripInnerLaplacianWeightDxy f =
      2 * Real.pi * ∑' j : ℤ,
        (⟪modeLaplacian j (stripModeCLM j f),
          (Complex.I * (j : ℂ)) • modeMulY (modeDerivY (stripModeCLM j f))⟫_ℂ).re := by rfl

/-- Squared $L^2$ norm $\|y \partial_x \nabla f\|_{L^2}^2$ via Parseval over horizontal modes. -/
def stripWeightGradDxNormSq (f : StripL2) : ℝ :=
  2 * Real.pi * ∑' j : ℤ,
    (j : ℝ) ^ 2 *
      ((j : ℝ) ^ 2 * ‖modeMulY (stripModeCLM j f)‖ ^ 2 +
        ‖modeMulY (modeDerivY (stripModeCLM j f))‖ ^ 2)

/-- Definitional formula for `stripWeightGradDxNormSq`. -/
lemma stripWeightGradDxNormSq_def (f : StripL2) :
    stripWeightGradDxNormSq f =
      2 * Real.pi * ∑' j : ℤ,
        (j : ℝ) ^ 2 *
          ((j : ℝ) ^ 2 * ‖modeMulY (stripModeCLM j f)‖ ^ 2 +
            ‖modeMulY (modeDerivY (stripModeCLM j f))‖ ^ 2) := by rfl

private lemma tsum_eq_Icc_of_finite_modes {N : ℕ} {f : StripL2}
    (hN : ∀ j : ℤ, N < j.natAbs → stripModeCLM j f = 0)
    (F : ℤ → ModeL2 → ℝ) (hF0 : ∀ j : ℤ, F j 0 = 0) :
    ∑' j : ℤ, F j (stripModeCLM j f) =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), F j (stripModeCLM j f) := by
  refine tsum_eq_sum fun j hj ↦ ?_
  have hgt : N < j.natAbs := by rw [Finset.mem_Icc] at hj; omega
  rw [hN j hgt, hF0 j]

private lemma memStripH1_of_memStripHypoCore {ν : ℝ} {g : StripL2} (hg : MemStripHypoCore ν g) :
    MemStripH1 g := by
  obtain ⟨⟨N, hN⟩, hdom⟩ := (memStripHypoCore_iff ν g).mp hg
  refine memStripH1_iff.mpr ⟨fun j ↦ memModeH1_of_memModeH2
      ((mem_modePoiseuillePMap_domainPow_two_iff ν j).mp (hdom j)).1.1, ?_⟩
  refine summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) fun j hj ↦ ?_
  have hgt : N < j.natAbs := by rw [Finset.mem_Icc] at hj; omega
  simp [hN j hgt]

/-- Identification of `stripStreamGradDxNormSq f` with
$\|\partial_x \partial_x \Delta^{-1} \mathbb{P}_{\neq} f\|^2 +
\|\partial_x \partial_y \Delta^{-1} \mathbb{P}_{\neq} f\|^2$ for every $f \in \mathrm{StripL2}$. -/
theorem stripStreamGradDxNormSq_eq_partialX_streamGrad (f : StripL2) :
    stripStreamGradDxNormSq f =
      ‖stripPartialX (stripStreamDx f)‖ ^ 2 + ‖stripPartialX (stripStreamDy f)‖ ^ 2 := by
  have hx := memStripH1x_stripStreamDx f
  have hy := memStripH1x_stripStreamDy f
  rw [norm_stripPartialX_sq hx, norm_stripPartialX_sq hy, ← mul_add,
    ← (memStripH1x_iff.mp hx).tsum_add (memStripH1x_iff.mp hy), stripStreamGradDxNormSq_def]
  congr 1
  refine tsum_congr fun j ↦ ?_
  rw [stripModeCLM_stripStreamDx, stripModeCLM_stripStreamDy, modeStreamGradDxNormSq_def, mul_add]

/-! ### 2. Orbit Derivative Identities on `StripL2` (Proposition 2.3) -/

private lemma hasDerivWithinAt_norm_sq_modeL2 {f : ℝ → ModeL2} {f' : ModeL2} {t : ℝ}
    (hf : HasDerivWithinAt f f' (Set.Ici 0) t) :
    HasDerivWithinAt (fun s : ℝ ↦ ‖f s‖ ^ 2) (2 * (⟪f', f t⟫_ℂ).re) (Set.Ici 0) t := by
  have hfn : (fun s : ℝ ↦ ‖f s‖ ^ 2) = fun s : ℝ ↦ ⟪f s, f s⟫_ℝ :=
    funext fun _ ↦ (real_inner_self_eq_norm_sq _).symm
  rw [hfn]
  convert hf.inner ℝ hf using 1
  rw [real_inner_comm f' (f t), L2.real_inner_eq_re_inner]; ring

private lemma hasDerivWithinAt_re_inner_modeL2 {f g : ℝ → ModeL2} {f' g' : ModeL2} {t : ℝ}
    (hf : HasDerivWithinAt f f' (Set.Ici 0) t) (hg : HasDerivWithinAt g g' (Set.Ici 0) t) :
    HasDerivWithinAt (fun s : ℝ ↦ (⟪f s, g s⟫_ℂ).re)
      ((⟪f', g t⟫_ℂ).re + (⟪f t, g'⟫_ℂ).re) (Set.Ici 0) t := by
  have hfn : (fun s : ℝ ↦ (⟪f s, g s⟫_ℂ).re) = fun s : ℝ ↦ ⟪f s, g s⟫_ℝ :=
    funext fun _ ↦ (L2.real_inner_eq_re_inner _ _).symm
  rw [hfn]
  convert hf.inner ℝ hg using 1
  rw [L2.real_inner_eq_re_inner, L2.real_inner_eq_re_inner, add_comm]

private lemma hasDerivWithinAt_modeGradNormSq_orbit (ν : ℝ) (hν : 0 < ν) (j : ℤ)
    {w₀ : ModeL2} (hw₀ : w₀ ∈ (modePoiseuillePMap ν j).domainPow 2) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s : ℝ ↦ (1 / 2 : ℝ) * modeGradNormSq j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀))
      (-ν * ‖modeLaplacian j
          ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀)‖ ^ 2 -
        2 * modeCrossInner j
          ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀))
      (Set.Ici 0) t := by
  obtain ⟨hwt, hdotwt⟩ := (mem_modePoiseuillePMap_domainPow_two_iff ν j).mp
    (mem_modePoiseuillePMap_domainPow_two_realOperator ν hν j t hw₀)
  have hd1 := hasDerivWithinAt_norm_sq_modeL2
    (hasDerivWithinAt_modePoiseuilleSemigroup ν hν j hw₀ ht)
  have hd2 := hasDerivWithinAt_norm_sq_modeL2
    (hasDerivWithinAt_modeDerivY_modePoiseuilleSemigroup ν hν j hw₀ ht)
  have hfn : (fun s : ℝ ↦ (1 / 2 : ℝ) * modeGradNormSq j
      ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀)) =
      fun s : ℝ ↦ (1 / 2 : ℝ) * ((j : ℝ) ^ 2 *
        ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀‖ ^ 2 +
        ‖modeDerivY
          ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator
            s w₀)‖ ^ 2) :=
    funext fun _ ↦ by rw [modeGradNormSq_def]
  rw [hfn, ← static_deriv_grad_sq ν hwt hdotwt]
  convert ((hd1.const_mul ((j : ℝ) ^ 2)).add hd2).const_mul (1 / 2 : ℝ) using 1
  ring

private lemma hasDerivWithinAt_modeCrossInner_orbit (ν : ℝ) (hν : 0 < ν) (j : ℤ)
    {w₀ : ModeL2} (hw₀ : w₀ ∈ (modePoiseuillePMap ν j).domainPow 2) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s : ℝ ↦ modeCrossInner j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀))
      (-2 * ((j : ℝ) ^ 2 * ‖modeMulY
          ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀)‖ ^ 2) -
        4 * ((j : ℝ) ^ 2 * ‖modeStreamDy j
          ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀)‖ ^ 2) -
        2 * ν * (⟪modeLaplacian j
            ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀),
          (Complex.I * (j : ℂ)) • modeMulY (modeDerivY
            ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator
              t w₀))⟫_ℂ).re)
      (Set.Ici 0) t := by
  by_cases hj : j = 0
  · subst hj
    simp only [modeCrossInner_zero_mode, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul, mul_zero, sub_zero, zero_smul, inner_zero_right,
      Complex.zero_re]
    exact hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)
  · obtain ⟨hwt, hdotwt⟩ := (mem_modePoiseuillePMap_domainPow_two_iff ν j).mp
      (mem_modePoiseuillePMap_domainPow_two_realOperator ν hν j t hw₀)
    have hdy := hasDerivWithinAt_modeDerivY_modePoiseuilleSemigroup ν hν j hw₀ ht
    have hmy := (hasDerivWithinAt_modeMulY_modePoiseuilleSemigroup ν hν j hj hw₀ ht).const_smul
      (Complex.I * (j : ℂ))
    have hfn : (fun s : ℝ ↦ modeCrossInner j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀)) =
        fun s : ℝ ↦ (⟪modeDerivY
          ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀),
          (Complex.I * (j : ℂ)) • modeMulY
            ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator
              s w₀)⟫_ℂ).re :=
      funext fun _ ↦ modeCrossInner_def j _
    rw [hfn]
    convert hasDerivWithinAt_re_inner_modeL2 hdy hmy using 1
    dsimp only [Pi.smul_apply]
    rw [static_deriv_cross ν hwt hdotwt]; ring

private lemma hasDerivWithinAt_modeWeightStream_orbit (ν : ℝ) (hν : 0 < ν) (j : ℤ)
    {w₀ : ModeL2} (hw₀ : w₀ ∈ (modePoiseuillePMap ν j).domainPow 2) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s : ℝ ↦ (1 / 2 : ℝ) *
        ((j : ℝ) ^ 2 * ‖modeMulY
            ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator
              s w₀)‖ ^ 2 +
          2 * modeStreamGradDxNormSq j
            ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀)))
      (-ν * ((j : ℝ) ^ 2 *
          ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀‖ ^ 2) -
        ν * ((j : ℝ) ^ 2 *
          ((j : ℝ) ^ 2 * ‖modeMulY
              ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator
                t w₀)‖ ^ 2 +
            ‖modeMulY (modeDerivY
              ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator
                t w₀))‖ ^ 2)))
      (Set.Ici 0) t := by
  by_cases hj : j = 0
  · subst hj
    simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      modeStreamGradDxNormSq_zero_mode, mul_zero, add_zero, sub_zero]
    exact hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)
  · obtain ⟨hwt, hdotwt⟩ := (mem_modePoiseuillePMap_domainPow_two_iff ν j).mp
      (mem_modePoiseuillePMap_domainPow_two_realOperator ν hν j t hw₀)
    have hmy := hasDerivWithinAt_norm_sq_modeL2
      (hasDerivWithinAt_modeMulY_modePoiseuilleSemigroup ν hν j hj hw₀ ht)
    have hdx := hasDerivWithinAt_norm_sq_modeL2
      (hasDerivWithinAt_modeStreamDx_modePoiseuilleSemigroup ν hν j hw₀ ht)
    have hdy := hasDerivWithinAt_norm_sq_modeL2
      (hasDerivWithinAt_modeStreamDy_modePoiseuilleSemigroup ν hν j hw₀ ht)
    have hfn : (fun s : ℝ ↦ (1 / 2 : ℝ) *
        ((j : ℝ) ^ 2 * ‖modeMulY
            ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator
              s w₀)‖ ^ 2 +
          2 * modeStreamGradDxNormSq j
            ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀))) =
        fun s : ℝ ↦ (1 / 2 : ℝ) * ((j : ℝ) ^ 2 * ‖modeMulY
            ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator
              s w₀)‖ ^ 2 +
          (2 * (j : ℝ) ^ 2) *
            (‖modeStreamDx j
                ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator
                  s w₀)‖ ^ 2 +
              ‖modeStreamDy j
                ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator
                  s w₀)‖ ^ 2)) := by
      ext s; rw [modeStreamGradDxNormSq_def]; ring
    rw [hfn]
    convert (((hmy.const_mul ((j : ℝ) ^ 2)).add
      ((hdx.add hdy).const_mul (2 * (j : ℝ) ^ 2))).const_mul (1 / 2 : ℝ)) using 1
    linear_combination -(static_deriv_weight_stream ν hwt hdotwt)

/-- First orbit derivative identity on `MemStripHypoCore`:
$\frac{1}{2} \frac{d}{dt} \|\omega(t)\|_{L^2}^2 = -\nu \|\nabla \omega(t)\|_{L^2}^2$. -/
theorem proposition_2_3_energy (ν : ℝ) (hν : 0 < ν) {g : StripL2} (hg : MemStripHypoCore ν g)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s : ℝ ↦ (1 / 2 : ℝ) *
        ‖(poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator s g‖ ^ 2)
      (-ν * stripGradNormSq
        ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g))
      (Set.Ici 0) t := by
  let S := (poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup
  obtain ⟨⟨N, hN⟩, hdom⟩ := (memStripHypoCore_iff ν g).mp hg
  have hNs : ∀ s : ℝ, ∀ j : ℤ, N < j.natAbs → stripModeCLM j (S.realOperator s g) = 0 :=
    fun s j hj ↦ by rw [stripModeCLM_poiseuilleSemigroup, hN j hj, map_zero]
  have hfn : (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖S.realOperator s g‖ ^ 2) =
      fun s : ℝ ↦ (Real.pi) * ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s
          (stripModeCLM j g)‖ ^ 2 := by
    ext s
    rw [norm_stripL2_sq_eq_tsum (S.realOperator s g),
      tsum_eq_Icc_of_finite_modes (hNs s) (fun _ w ↦ ‖w‖ ^ 2) (fun _ ↦ by simp)]
    simp only [S, stripModeCLM_poiseuilleSemigroup]; ring
  have hderiv : HasDerivWithinAt
      (fun s : ℝ ↦ Real.pi * ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s
          (stripModeCLM j g)‖ ^ 2)
      (Real.pi * ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (-2 * ν * ((j : ℝ) ^ 2 *
            ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t
              (stripModeCLM j g)‖ ^ 2 +
          ‖modeDerivY
            ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t
              (stripModeCLM j g))‖ ^ 2)))
      (Set.Ici 0) t :=
    (HasDerivWithinAt.fun_sum fun j _ ↦
      hasDerivWithinAt_norm_modePoiseuilleSemigroup_sq ν hν j
        (by rw [← modePoiseuillePMap_domain ν j]
            exact LinearPMap.domainPow_succ_le_domain _ 1 (hdom j)) ht).const_mul Real.pi
  change HasDerivWithinAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖S.realOperator s g‖ ^ 2)
    (-ν * stripGradNormSq (S.realOperator t g)) (Set.Ici 0) t
  rw [hfn]
  convert hderiv using 1
  rw [stripGradNormSq_eq_tsum
      (memStripH1_of_memStripHypoCore (memStripHypoCore_realOperator ν hν t hg)),
    tsum_eq_Icc_of_finite_modes (hNs t)
      (fun j w ↦ (j : ℝ) ^ 2 * ‖w‖ ^ 2 + ‖modeDerivY w‖ ^ 2) (fun _ ↦ by simp)]
  simp only [S, stripModeCLM_poiseuilleSemigroup, ← Finset.mul_sum]
  ring

/-- Second orbit derivative identity on `MemStripHypoCore`:
$\frac{1}{2} \frac{d}{dt} \|\nabla \omega(t)\|_{L^2}^2 =
-\nu \|\Delta \omega(t)\|_{L^2}^2 -
2 \langle \partial_y \omega(t), y \partial_x \omega(t) \rangle$. -/
theorem proposition_2_3_grad (ν : ℝ) (hν : 0 < ν) {g : StripL2} (hg : MemStripHypoCore ν g)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s : ℝ ↦ (1 / 2 : ℝ) * stripGradNormSq
        ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator s g))
      (-ν * stripLaplacianNormSq
          ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g) -
        2 * stripCrossInner
          ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g))
      (Set.Ici 0) t := by
  let S := (poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup
  obtain ⟨⟨N, hN⟩, hdom⟩ := (memStripHypoCore_iff ν g).mp hg
  have hNs : ∀ s : ℝ, ∀ j : ℤ, N < j.natAbs → stripModeCLM j (S.realOperator s g) = 0 :=
    fun s j hj ↦ by rw [stripModeCLM_poiseuilleSemigroup, hN j hj, map_zero]
  have hfn : (fun s : ℝ ↦ (1 / 2 : ℝ) * stripGradNormSq (S.realOperator s g)) =
      fun s : ℝ ↦ 2 * Real.pi * ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (1 / 2 : ℝ) * modeGradNormSq j
          ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s
            (stripModeCLM j g)) := by
    ext s
    rw [stripGradNormSq_eq_tsum (memStripH1_of_memStripHypoCore
        (memStripHypoCore_realOperator ν hν s hg)),
      tsum_eq_Icc_of_finite_modes (hNs s)
        (fun j w ↦ (j : ℝ) ^ 2 * ‖w‖ ^ 2 + ‖modeDerivY w‖ ^ 2) (fun _ ↦ by simp)]
    simp only [S, ← Finset.mul_sum, modeGradNormSq_def, stripModeCLM_poiseuilleSemigroup]; ring
  have hderiv := (HasDerivWithinAt.fun_sum fun j (_ : j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) ↦
    hasDerivWithinAt_modeGradNormSq_orbit ν hν j (hdom j) ht).const_mul (2 * Real.pi)
  change HasDerivWithinAt (fun s : ℝ ↦ (1 / 2 : ℝ) * stripGradNormSq (S.realOperator s g))
    (-ν * stripLaplacianNormSq (S.realOperator t g) - 2 * stripCrossInner (S.realOperator t g))
    (Set.Ici 0) t
  rw [hfn]
  convert hderiv using 1
  rw [stripLaplacianNormSq_def, stripCrossInner_def,
    tsum_eq_Icc_of_finite_modes (hNs t) (fun j w ↦ ‖modeLaplacian j w‖ ^ 2) (fun _ ↦ by simp),
    tsum_eq_Icc_of_finite_modes (hNs t) modeCrossInner modeCrossInner_zero]
  simp only [S, stripModeCLM_poiseuilleSemigroup, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

/-- Third orbit derivative identity on `MemStripHypoCore`:
$\frac{d}{dt} \langle \partial_y \omega(t), y \partial_x \omega(t) \rangle =
-2 \|y \partial_x \omega(t)\|^2 - 4 \|\partial_{xy} \psi(t)\|^2 -
2 \nu \langle \Delta \omega(t), y \partial_{xy} \omega(t) \rangle$. -/
theorem proposition_2_3_cross (ν : ℝ) (hν : 0 < ν) {g : StripL2} (hg : MemStripHypoCore ν g)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s : ℝ ↦ stripCrossInner
        ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator s g))
      (-2 * stripWeightDxNormSq
          ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g) -
        4 * stripStreamDxyNormSq
          ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g) -
        2 * ν * stripInnerLaplacianWeightDxy
          ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g))
      (Set.Ici 0) t := by
  let S := (poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup
  obtain ⟨⟨N, hN⟩, hdom⟩ := (memStripHypoCore_iff ν g).mp hg
  have hNs : ∀ s : ℝ, ∀ j : ℤ, N < j.natAbs → stripModeCLM j (S.realOperator s g) = 0 :=
    fun s j hj ↦ by rw [stripModeCLM_poiseuilleSemigroup, hN j hj, map_zero]
  have hfn : (fun s : ℝ ↦ stripCrossInner (S.realOperator s g)) =
      fun s : ℝ ↦ 2 * Real.pi * ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        modeCrossInner j
          ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s
            (stripModeCLM j g)) := by
    ext s
    rw [stripCrossInner_def,
      tsum_eq_Icc_of_finite_modes (hNs s) modeCrossInner modeCrossInner_zero]
    simp only [S, stripModeCLM_poiseuilleSemigroup]
  have hderiv := (HasDerivWithinAt.fun_sum fun j (_ : j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) ↦
    hasDerivWithinAt_modeCrossInner_orbit ν hν j (hdom j) ht).const_mul (2 * Real.pi)
  change HasDerivWithinAt (fun s : ℝ ↦ stripCrossInner (S.realOperator s g))
    (-2 * stripWeightDxNormSq (S.realOperator t g) -
      4 * stripStreamDxyNormSq (S.realOperator t g) -
      2 * ν * stripInnerLaplacianWeightDxy (S.realOperator t g)) (Set.Ici 0) t
  rw [hfn]
  convert hderiv using 1
  rw [stripWeightDxNormSq_def, stripStreamDxyNormSq_def, stripInnerLaplacianWeightDxy_def,
    tsum_eq_Icc_of_finite_modes (hNs t) (fun j w ↦ (j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2)
      (fun _ ↦ by simp),
    tsum_eq_Icc_of_finite_modes (hNs t) (fun j w ↦ (j : ℝ) ^ 2 * ‖modeStreamDy j w‖ ^ 2)
      (fun _ ↦ by simp),
    tsum_eq_Icc_of_finite_modes (hNs t)
      (fun j w ↦ (⟪modeLaplacian j w, (Complex.I * (j : ℂ)) • modeMulY (modeDerivY w)⟫_ℂ).re)
      (fun _ ↦ by simp)]
  simp only [S, stripModeCLM_poiseuilleSemigroup, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

/-- Fourth orbit derivative identity on `MemStripHypoCore`:
$\frac{1}{2} \frac{d}{dt} [\|y \partial_x \omega(t)\|^2 + 2 \|\nabla \partial_x \psi(t)\|^2] =
-\nu \|\partial_x \omega(t)\|^2 - \nu \|y \partial_x \nabla \omega(t)\|^2$. -/
theorem proposition_2_3_weight_stream (ν : ℝ) (hν : 0 < ν) {g : StripL2}
    (hg : MemStripHypoCore ν g) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s : ℝ ↦ (1 / 2 : ℝ) *
        (stripWeightDxNormSq
            ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator s g) +
          2 * stripStreamGradDxNormSq
            ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator s g)))
      (-ν * ‖stripPartialX
          ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g)‖ ^ 2 -
        ν * stripWeightGradDxNormSq
          ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g))
      (Set.Ici 0) t := by
  let S := (poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup
  obtain ⟨⟨N, hN⟩, hdom⟩ := (memStripHypoCore_iff ν g).mp hg
  have hNs : ∀ s : ℝ, ∀ j : ℤ, N < j.natAbs → stripModeCLM j (S.realOperator s g) = 0 :=
    fun s j hj ↦ by rw [stripModeCLM_poiseuilleSemigroup, hN j hj, map_zero]
  have hfn : (fun s : ℝ ↦ (1 / 2 : ℝ) *
      (stripWeightDxNormSq (S.realOperator s g) +
        2 * stripStreamGradDxNormSq (S.realOperator s g))) =
      fun s : ℝ ↦ 2 * Real.pi * ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (1 / 2 : ℝ) *
          ((j : ℝ) ^ 2 * ‖modeMulY
              ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s
                (stripModeCLM j g))‖ ^ 2 +
            2 * modeStreamGradDxNormSq j
              ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s
                (stripModeCLM j g))) := by
    ext s
    rw [stripWeightDxNormSq_def, stripStreamGradDxNormSq_def,
      tsum_eq_Icc_of_finite_modes (hNs s) (fun j w ↦ (j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2)
        (fun _ ↦ by simp),
      tsum_eq_Icc_of_finite_modes (hNs s) modeStreamGradDxNormSq modeStreamGradDxNormSq_zero]
    simp only [S, stripModeCLM_poiseuilleSemigroup, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hderiv := (HasDerivWithinAt.fun_sum fun j (_ : j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) ↦
    hasDerivWithinAt_modeWeightStream_orbit ν hν j (hdom j) ht).const_mul (2 * Real.pi)
  change HasDerivWithinAt
    (fun s : ℝ ↦ (1 / 2 : ℝ) *
      (stripWeightDxNormSq (S.realOperator s g) +
        2 * stripStreamGradDxNormSq (S.realOperator s g)))
    (-ν * ‖stripPartialX (S.realOperator t g)‖ ^ 2 -
      ν * stripWeightGradDxNormSq (S.realOperator t g)) (Set.Ici 0) t
  rw [hfn]
  convert hderiv using 1
  rw [norm_stripPartialX_sq (memStripH1x_of_memStripH1
      (memStripH1_of_memStripHypoCore (memStripHypoCore_realOperator ν hν t hg))),
    stripWeightGradDxNormSq_def,
    tsum_eq_Icc_of_finite_modes (hNs t) (fun j w ↦ (j : ℝ) ^ 2 * ‖w‖ ^ 2) (fun _ ↦ by simp),
    tsum_eq_Icc_of_finite_modes (hNs t)
      (fun j w ↦ (j : ℝ) ^ 2 * ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2 + ‖modeMulY (modeDerivY w)‖ ^ 2))
      (fun _ ↦ by simp)]
  simp only [S, stripModeCLM_poiseuilleSemigroup, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

/-! ### 3. Repaired Theorem 2.1 on `StripL2` -/

/-- Coercivity lower bound for `stripHypoFunctional` along a `MemStripHypoCore` orbit. -/
theorem theorem_2_1_coercivity {ε ν t : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 36)
    (hν : 0 < ν) (ht : 0 ≤ t) {g : StripL2} (hg : MemStripHypoCore ν g) :
    stripHypoFunctional (hypoAlpha ε) (hypoBeta ε) (hypoGamma ε) ν t
        ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g) ≥
      (1 / 2) *
          ‖(poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g‖ ^ 2 +
        (1 / 4) * hypoAlpha ε * ν * t *
          stripGradNormSq
            ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g) +
        (1 / 4) * hypoGamma ε * ν * t ^ 3 *
          (stripWeightDxNormSq
              ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g) +
            2 * stripStreamGradDxNormSq
              ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g)) := by
  set ω := (poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g
  have hω : MemStripHypoCore ν ω := memStripHypoCore_realOperator ν hν t hg
  obtain ⟨⟨N, hN⟩, _⟩ := (memStripHypoCore_iff ν ω).mp hω
  have hcond := satisfiesHypoParamConds_of_lt hε0 hε
  have hsum_le : ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      ((1 / 2) * ‖stripModeCLM j ω‖ ^ 2 +
        (1 / 4) * hypoAlpha ε * ν * t * modeGradNormSq j (stripModeCLM j ω) +
        (1 / 4) * hypoGamma ε * ν * t ^ 3 *
          ((j : ℝ) ^ 2 * ‖modeMulY (stripModeCLM j ω)‖ ^ 2 +
            2 * modeStreamGradDxNormSq j (stripModeCLM j ω))) ≤
      ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        modeHypoFunctional (hypoAlpha ε) (hypoBeta ε) (hypoGamma ε) ν t j (stripModeCLM j ω) :=
    Finset.sum_le_sum fun j _ ↦
      modeHypoFunctional_ge_coercive hcond hν.le ht j (stripModeCLM j ω)
  have hscaled := mul_le_mul_of_nonneg_left hsum_le Real.two_pi_pos.le
  rw [stripHypoFunctional_def,
    tsum_eq_Icc_of_finite_modes hN
      (modeHypoFunctional (hypoAlpha ε) (hypoBeta ε) (hypoGamma ε) ν t)
      (modeHypoFunctional_zero _ _ _ _ _),
    norm_stripL2_sq_eq_tsum ω,
    stripGradNormSq_eq_tsum (memStripH1_of_memStripHypoCore hω),
    stripWeightDxNormSq_def, stripStreamGradDxNormSq_def,
    tsum_eq_Icc_of_finite_modes hN (fun _ w ↦ ‖w‖ ^ 2) (fun _ ↦ by simp),
    tsum_eq_Icc_of_finite_modes hN (fun j w ↦ (j : ℝ) ^ 2 * ‖w‖ ^ 2 + ‖modeDerivY w‖ ^ 2)
      (fun _ ↦ by simp),
    tsum_eq_Icc_of_finite_modes hN (fun j w ↦ (j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2) (fun _ ↦ by simp),
    tsum_eq_Icc_of_finite_modes hN modeStreamGradDxNormSq modeStreamGradDxNormSq_zero]
  simp only [modeGradNormSq_def, Finset.sum_add_distrib, ← Finset.mul_sum] at hscaled ⊢
  linarith

/-- Repaired time-derivative dissipation inequality for `stripHypoFunctional` along a
`MemStripHypoCore` orbit, with the sharp factor $\nu^2$. -/
theorem theorem_2_1_deriv_repaired {ε ν t : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 36)
    (hν : 0 < ν) (ht : 0 ≤ t) {g : StripL2} (hg : MemStripHypoCore ν g) :
    ∃ Φ' : ℝ,
      HasDerivWithinAt
        (fun s : ℝ ↦ stripHypoFunctional (hypoAlpha ε) (hypoBeta ε) (hypoGamma ε) ν s
          ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator s g))
        Φ' (Set.Ici 0) t ∧
      Φ' ≤ -hypoGamma ε * ν ^ 2 * t ^ 3 *
        ‖stripPartialX
          ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g)‖ ^ 2 := by
  let S := (poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup
  obtain ⟨⟨N, hN⟩, hdom⟩ := (memStripHypoCore_iff ν g).mp hg
  have hNs : ∀ s : ℝ, ∀ j : ℤ, N < j.natAbs → stripModeCLM j (S.realOperator s g) = 0 :=
    fun s j hj ↦ by rw [stripModeCLM_poiseuilleSemigroup, hN j hj, map_zero]
  have hcond := satisfiesHypoParamConds_of_lt hε0 hε
  refine ⟨2 * Real.pi * ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      modeHypoDerivRHS (hypoAlpha ε) (hypoBeta ε) (hypoGamma ε) ν t j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t
          (stripModeCLM j g)), ?_, ?_⟩
  · have hfn : (fun s : ℝ ↦ stripHypoFunctional (hypoAlpha ε) (hypoBeta ε) (hypoGamma ε) ν s
        (S.realOperator s g)) =
        fun s : ℝ ↦ 2 * Real.pi * ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          modeHypoFunctional (hypoAlpha ε) (hypoBeta ε) (hypoGamma ε) ν s j
            ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s
              (stripModeCLM j g)) := by
      ext s
      rw [stripHypoFunctional_def,
        tsum_eq_Icc_of_finite_modes (hNs s)
          (modeHypoFunctional (hypoAlpha ε) (hypoBeta ε) (hypoGamma ε) ν s)
          (modeHypoFunctional_zero _ _ _ _ _)]
      simp only [S, stripModeCLM_poiseuilleSemigroup]
    change HasDerivWithinAt
      (fun s : ℝ ↦ stripHypoFunctional (hypoAlpha ε) (hypoBeta ε) (hypoGamma ε) ν s
        (S.realOperator s g)) _ (Set.Ici 0) t
    rw [hfn]
    exact (HasDerivWithinAt.fun_sum fun j _ ↦
      hasDerivWithinAt_modeHypoFunctional (hypoAlpha ε) (hypoBeta ε) (hypoGamma ε) ν hν j
        (hdom j) ht).const_mul (2 * Real.pi)
  · have hsum_le : ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        modeHypoDerivRHS (hypoAlpha ε) (hypoBeta ε) (hypoGamma ε) ν t j
          ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t
            (stripModeCLM j g)) ≤
        ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          -hypoGamma ε * ν ^ 2 * t ^ 3 * ((j : ℝ) ^ 2 *
            ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t
              (stripModeCLM j g)‖ ^ 2) :=
      Finset.sum_le_sum fun j _ ↦
        modeHypoDerivRHS_le hcond hν.le ht
          ((mem_modePoiseuillePMap_domainPow_two_iff ν j).mp
            (mem_modePoiseuillePMap_domainPow_two_realOperator ν hν j t (hdom j))).1
    have hscaled := mul_le_mul_of_nonneg_left hsum_le Real.two_pi_pos.le
    rw [norm_stripPartialX_sq (memStripH1x_of_memStripH1
        (memStripH1_of_memStripHypoCore (memStripHypoCore_realOperator ν hν t hg))),
      tsum_eq_Icc_of_finite_modes (hNs t) (fun j w ↦ (j : ℝ) ^ 2 * ‖w‖ ^ 2) (fun _ ↦ by simp)]
    simp only [S, stripModeCLM_poiseuilleSemigroup, ← Finset.mul_sum] at hscaled ⊢
    linarith

/-- Bundled repaired Theorem 2.1: parameter admissibility, coercivity of `stripHypoFunctional`,
and the sharp $\nu^2$ dissipation inequality along every `MemStripHypoCore` orbit. -/
theorem theorem_2_1_repaired {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 36) :
    SatisfiesHypoParamConds (hypoAlpha ε) (hypoBeta ε) (hypoGamma ε) ∧
    ∀ {ν : ℝ} (hν : 0 < ν) {g : StripL2}, MemStripHypoCore ν g → ∀ {t : ℝ}, 0 ≤ t →
      (stripHypoFunctional (hypoAlpha ε) (hypoBeta ε) (hypoGamma ε) ν t
          ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g) ≥
        (1 / 2) *
            ‖(poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g‖ ^ 2 +
          (1 / 4) * hypoAlpha ε * ν * t *
            stripGradNormSq
              ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g) +
          (1 / 4) * hypoGamma ε * ν * t ^ 3 *
            (stripWeightDxNormSq
                ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g) +
              2 * stripStreamGradDxNormSq
                ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g))) ∧
      (∃ Φ' : ℝ,
        HasDerivWithinAt
          (fun s : ℝ ↦ stripHypoFunctional (hypoAlpha ε) (hypoBeta ε) (hypoGamma ε) ν s
            ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator s g))
          Φ' (Set.Ici 0) t ∧
        Φ' ≤ -hypoGamma ε * ν ^ 2 * t ^ 3 *
          ‖stripPartialX
            ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g)‖ ^ 2) :=
  ⟨satisfiesHypoParamConds_of_lt hε0 hε, fun {_} hν {_} hg {_} ht ↦
    ⟨theorem_2_1_coercivity hε0 hε hν ht hg, theorem_2_1_deriv_repaired hε0 hε hν ht hg⟩⟩

/-! ### 4. Linear Enhanced Dissipation and Velocity Decay (Theorem 2.2 & Theorem 1.1) -/

/-- Single-band linear enhanced dissipation on `StripL2` for all $g \in L^2$, $\nu > 0$,
$k \in \mathbb{N}$, and $t \ge 0$. -/
theorem norm_poiseuilleSemigroup_projModeL2_le_enhanced_exp (ν : ℝ) (hν : 0 < ν) (k : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (g : StripL2) :
    ‖(poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t (projModeL2 k g)‖ ≤
      modeHypoConstC0 *
        Real.exp (-modeHypoConstc0 * Real.sqrt ν * Real.sqrt (k : ℝ) * t) * ‖projModeL2 k g‖ := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, zero_mul, Real.exp_zero, mul_one]
    have h1 : (1 : ℝ) ≤ modeHypoConstC0 := by
      rw [modeHypoConstC0_def]; exact Real.one_le_sqrt.mpr one_le_two
    calc ‖(poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t
            (projModeL2 0 g)‖
        ≤ ‖projModeL2 0 g‖ := norm_poiseuilleSemigroup_le ν hν t _
      _ = 1 * ‖projModeL2 0 g‖ := (one_mul _).symm
      _ ≤ modeHypoConstC0 * ‖projModeL2 0 g‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  · have hC0 : 0 < modeHypoConstC0 := modeHypoConstC0_pos
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [poiseuilleSemigroup_projModeL2, norm_projModeL2_sq hk, mul_pow, norm_projModeL2_sq hk,
      stripModeCLM_poiseuilleSemigroup]
    have hmode := norm_modePoiseuilleSemigroup_le_enhanced_exp_const ν hν (k : ℤ) ht
      (stripModeCLM (k : ℤ) g)
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k)] at hmode
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hmode 2
    rw [mul_pow] at hsq
    calc 4 * Real.pi *
          ‖(modePoiseuilleSemigroup ν hν (k : ℤ)).toStronglyContinuousSemigroup.realOperator t
              (stripModeCLM (k : ℤ) g)‖ ^ 2
        ≤ 4 * Real.pi *
            ((modeHypoConstC0 *
                Real.exp (-modeHypoConstc0 * Real.sqrt ν * Real.sqrt (k : ℝ) * t)) ^ 2 *
              ‖stripModeCLM (k : ℤ) g‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (modeHypoConstC0 *
            Real.exp (-modeHypoConstc0 * Real.sqrt ν * Real.sqrt (k : ℝ) * t)) ^ 2 *
            (4 * Real.pi * ‖stripModeCLM (k : ℤ) g‖ ^ 2) := by ring

/-- Non-shear linear enhanced dissipation on `StripL2` for all $g \in L^2$, $\nu > 0$,
and $t \ge 0$. -/
theorem norm_poiseuilleSemigroup_projNonzeroL2_le_enhanced_exp (ν : ℝ) (hν : 0 < ν)
    {t : ℝ} (ht : 0 ≤ t) (g : StripL2) :
    ‖(poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t (projNonzeroL2 g)‖ ≤
      modeHypoConstC0 * Real.exp (-modeHypoConstc0 * Real.sqrt ν * t) * ‖projNonzeroL2 g‖ := by
  have hC0 : 0 < modeHypoConstC0 := modeHypoConstC0_pos
  have hc0 : 0 < modeHypoConstc0 := modeHypoConstc0_pos
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [poiseuilleSemigroup_projNonzeroL2, norm_projNonzeroL2_sq_eq_tsum_projModeL2_succ,
    mul_pow, norm_projNonzeroL2_sq_eq_tsum_projModeL2_succ, ← tsum_mul_left]
  have hs1 : Summable (fun k : ℕ ↦ ‖projModeL2 (k + 1)
      ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g)‖ ^ 2) :=
    (summable_norm_projModeL2_sq _).comp_injective (add_left_injective 1)
  have hs2 : Summable (fun k : ℕ ↦
      (modeHypoConstC0 * Real.exp (-modeHypoConstc0 * Real.sqrt ν * t)) ^ 2 *
        ‖projModeL2 (k + 1) g‖ ^ 2) :=
    ((summable_norm_projModeL2_sq g).comp_injective (add_left_injective 1)).mul_left _
  refine hs1.tsum_le_tsum (fun k ↦ ?_) hs2
  rw [← poiseuilleSemigroup_projModeL2]
  have hk1 : (1 : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_pos k)
  have hexp : Real.exp (-modeHypoConstc0 * Real.sqrt ν * Real.sqrt ((k + 1 : ℕ) : ℝ) * t) ≤
      Real.exp (-modeHypoConstc0 * Real.sqrt ν * t) := by
    refine Real.exp_le_exp.mpr ?_
    have hcoeff : 0 ≤ modeHypoConstc0 * Real.sqrt ν * t := by positivity
    nlinarith
  have hbd : ‖(poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t
        (projModeL2 (k + 1) g)‖ ≤
      modeHypoConstC0 * Real.exp (-modeHypoConstc0 * Real.sqrt ν * t) * ‖projModeL2 (k + 1) g‖ :=
    (norm_poiseuilleSemigroup_projModeL2_le_enhanced_exp ν hν (k + 1) ht g).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hC0.le) (norm_nonneg _))
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hbd 2

/-- Global stream-gradient decay estimate for all $g \in L^2$ and $t \ge 0$:
$\frac{1}{2} \gamma \nu t^3 (\|\partial_x^2 \Delta^{-1} \mathbb{P}_{\neq} \omega(t)\|^2 +
\|\partial_x \partial_y \Delta^{-1} \mathbb{P}_{\neq} \omega(t)\|^2) \le
\|\mathbb{P}_{\neq} g\|^2$. -/
theorem mul_norm_stripPartialX_streamGrad_poiseuilleSemigroup_sq_le {ε ν t : ℝ}
    (hε0 : 0 < ε) (hε : ε < 1 / 36) (hν : 0 < ν) (ht : 0 ≤ t) (g : StripL2) :
    (1 / 2) * hypoGamma ε * ν * t ^ 3 *
        (‖stripPartialX (stripStreamDx
            ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g))‖ ^ 2 +
          ‖stripPartialX (stripStreamDy
            ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g))‖ ^ 2) ≤
      ‖projNonzeroL2 g‖ ^ 2 := by
  have hcond := satisfiesHypoParamConds_of_lt hε0 hε
  have hγ : 0 < hypoGamma ε := (satisfiesHypoParamConds_iff _ _ _).mp hcond |>.2.2.1
  rw [← stripStreamGradDxNormSq_eq_partialX_streamGrad, stripStreamGradDxNormSq_def,
    norm_stripL2_sq_eq_tsum (projNonzeroL2 g)]
  have hsum_str : Summable (fun j : ℤ ↦
      modeStreamGradDxNormSq j (stripModeCLM j
        ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g))) :=
    (summable_norm_stripModeCLM_sq _).of_nonneg_of_le
      (fun j ↦ modeStreamGradDxNormSq_nonneg j _)
      (fun j ↦ modeStreamGradDxNormSq_le_norm_sq j _)
  have htsum_le : (1 / 2) * hypoGamma ε * ν * t ^ 3 *
      (∑' j : ℤ, modeStreamGradDxNormSq j (stripModeCLM j
        ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g))) ≤
      ∑' j : ℤ, ‖stripModeCLM j (projNonzeroL2 g)‖ ^ 2 := by
    rw [← tsum_mul_left]
    refine (hsum_str.mul_left _).tsum_le_tsum (fun j ↦ ?_) (summable_norm_stripModeCLM_sq _)
    rw [stripModeCLM_poiseuilleSemigroup, stripModeCLM_projNonzeroL2]
    split_ifs with hj
    · subst hj; simp
    · have hbd := modeStreamGradDxNormSq_modePoiseuilleSemigroup_le hcond hν j ht
        (stripModeCLM j g)
      linarith [sq_nonneg ‖stripModeCLM j g‖]
  calc (1 / 2) * hypoGamma ε * ν * t ^ 3 * (2 * Real.pi * ∑' j : ℤ,
          modeStreamGradDxNormSq j (stripModeCLM j
            ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g)))
      = 2 * Real.pi * ((1 / 2) * hypoGamma ε * ν * t ^ 3 * ∑' j : ℤ,
          modeStreamGradDxNormSq j (stripModeCLM j
            ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g))) := by
        ring
    _ ≤ 2 * Real.pi * ∑' j : ℤ, ‖stripModeCLM j (projNonzeroL2 g)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left htsum_le Real.two_pi_pos.le

/-- Single-band Biot–Savart velocity decay for every nonzero mode $k \neq 0$, $t > 0$, and
$g \in L^2$. -/
theorem norm_stripVelNonzero_projModeL2_poiseuilleSemigroup_sq_le {ε ν t : ℝ}
    (hε0 : 0 < ε) (hε : ε < 1 / 36) (hν : 0 < ν) {k : ℕ} (hk : k ≠ 0) (ht : 0 < t)
    (g : StripL2) :
    ‖stripVelNonzeroX
        ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t
          (projModeL2 k g))‖ ^ 2 +
      ‖stripVelNonzeroY
        ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t
          (projModeL2 k g))‖ ^ 2 ≤
      (2 / (hypoGamma ε * ν * (k : ℝ) ^ 2 * t ^ 3)) * ‖projModeL2 k g‖ ^ 2 := by
  have hcond := satisfiesHypoParamConds_of_lt hε0 hε
  rw [norm_stripVelNonzero_sq_eq_streamGrad_sq, poiseuilleSemigroup_projModeL2,
    norm_stripStreamGrad_projModeL2_sq hk, stripModeCLM_poiseuilleSemigroup,
    norm_projModeL2_sq hk]
  have hmode := norm_modeStreamGrad_sq_modePoiseuilleSemigroup_le hcond hν
    (Int.natCast_ne_zero.mpr hk) ht (stripModeCLM (k : ℤ) g)
  rw [Int.cast_natCast] at hmode
  calc 4 * Real.pi *
        (‖modeStreamDx (k : ℤ)
            ((modePoiseuilleSemigroup ν hν (k : ℤ)).toStronglyContinuousSemigroup.realOperator t
              (stripModeCLM (k : ℤ) g))‖ ^ 2 +
          ‖modeStreamDy (k : ℤ)
            ((modePoiseuilleSemigroup ν hν (k : ℤ)).toStronglyContinuousSemigroup.realOperator t
              (stripModeCLM (k : ℤ) g))‖ ^ 2)
      ≤ 4 * Real.pi *
          ((2 / (hypoGamma ε * ν * (k : ℝ) ^ 2 * t ^ 3)) * ‖stripModeCLM (k : ℤ) g‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hmode (by positivity)
    _ = (2 / (hypoGamma ε * ν * (k : ℝ) ^ 2 * t ^ 3)) *
          (4 * Real.pi * ‖stripModeCLM (k : ℤ) g‖ ^ 2) := by ring

/-- Theorem 2.2: single-band and non-shear linear enhanced dissipation together with single-band
velocity decay for all $0 < \nu < 1$ and $g \in L^2$. -/
theorem theorem_2_2 :
    ∃ C₀ c₀ : ℝ, 0 < C₀ ∧ 0 < c₀ ∧
      ∀ (ν : ℝ) (hν : 0 < ν), ν < 1 → ∀ (g : StripL2),
        (∀ (k : ℕ) {t : ℝ}, 0 ≤ t →
          ‖(poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t
              (projModeL2 k g)‖ ≤
            C₀ * Real.exp (-c₀ * Real.sqrt ν * Real.sqrt (k : ℝ) * t) * ‖projModeL2 k g‖) ∧
        (∀ {t : ℝ}, 0 ≤ t →
          ‖(poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t
              (projNonzeroL2 g)‖ ≤
            C₀ * Real.exp (-c₀ * Real.sqrt ν * t) * ‖projNonzeroL2 g‖) ∧
        (∀ {ε : ℝ}, 0 < ε → ε < 1 / 36 → ∀ {k : ℕ}, k ≠ 0 → ∀ {t : ℝ}, 0 < t →
          ‖stripVelNonzeroX
              ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t
                (projModeL2 k g))‖ ^ 2 +
            ‖stripVelNonzeroY
              ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t
                (projModeL2 k g))‖ ^ 2 ≤
            (2 / (hypoGamma ε * ν * (k : ℝ) ^ 2 * t ^ 3)) * ‖projModeL2 k g‖ ^ 2) :=
  ⟨modeHypoConstC0, modeHypoConstc0, modeHypoConstC0_pos, modeHypoConstc0_pos,
    fun ν hν _ g ↦
      ⟨fun k {_} ht ↦ norm_poiseuilleSemigroup_projModeL2_le_enhanced_exp ν hν k ht g,
        fun {_} ht ↦ norm_poiseuilleSemigroup_projNonzeroL2_le_enhanced_exp ν hν ht g,
        fun {_} hε0 hε {_} hk {_} ht ↦
          norm_stripVelNonzero_projModeL2_poiseuilleSemigroup_sq_le hε0 hε hν hk ht g⟩⟩

/-- Theorem 1.1: linear enhanced dissipation for the linearized Poiseuille semigroup on the
non-shear subspace of $L^2(\mathbb{T} \times \mathbb{R})$ with constants independent of $\nu$. -/
theorem theorem_1_1 :
    ∃ C₀ c₀ : ℝ, 0 < C₀ ∧ 0 < c₀ ∧
      ∀ (ν : ℝ) (hν : 0 < ν), ν < 1 → ∀ (g : StripL2) {t : ℝ}, 0 ≤ t →
        ‖(poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t
            (projNonzeroL2 g)‖ ≤
          C₀ * Real.exp (-c₀ * Real.sqrt ν * t) * ‖projNonzeroL2 g‖ :=
  let ⟨C₀, c₀, hC₀, hc₀, h⟩ := theorem_2_2
  ⟨C₀, c₀, hC₀, hc₀, fun ν hν hν1 g _ ht ↦ (h ν hν hν1 g).2.1 ht⟩

end Papers.arxiv_2108_11602

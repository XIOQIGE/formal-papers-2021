module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vo Anh Khoa, "Convergence of a spectral
   regularization of a time-reversed reaction-diffusion problem with high-order Sobolev-Gevrey
   smoothness", arXiv:2109.02870, https://arxiv.org/abs/2109.02870, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126666. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.PeriodicBox.PowerSeries

import PaperLib.Analysis.Sobolev.PeriodicBox.Parabolic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Forward Semilinear Reaction-Diffusion Problem (`arXiv:2109.02870`)

Formalization of Section 1.1–1.2 of Vo Anh Khoa, *Convergence of a spectral regularization of a
time-reversed reaction-diffusion problem with high-order Sobolev-Gevrey smoothness*
(`arXiv:2109.02870`, `prob4.tex`), on $\Omega = (0, \ell)^d$:

1. **Cube domain & weak PDE predicates**: `cubeA`, `cubeB`, `cubeHab`, `IsForwardHeatWeak` for
   $u_t + (I - \Delta) u = F(u)$, and `IsForwardHeatWeakLiteralSign` (`prob4.tex:171`).
2. **Erratum disproof**: `thm_forward_erratum_disproof` refutes `IsForwardHeatWeakLiteralSign` on
   $(0, 2\pi)$ ($d = 1, p = 1, F \equiv 1, g_0 = 0$) for every $T > 0$ via
   $u(t) = (1 - e^{-t}) \mathbf{1}$.
3. **Repaired forward well-posedness (`thm:forward`)**: `thm_forward_repaired` proves under
   standard Lean axioms that for $d \ge 1$, integer $p > d/2$, entire $F$, and
   $g_0 \in H_\#^p(\Omega)$, there exist $T^* > 0$ and a unique mild solution
   $u \in C([0, T^*]; H_\#^p) \cap L^2(0, T^*; H^2)$ with $u_t \in L^2(0, T^*; L^2)$,
   `IsForwardHeatWeak`, and $u(t) \in G_t^{p/2}$ ($t \in [0, T^*)$).

## Main declarations

* `Papers.arxiv_2109_02870.cubeA`, `cubeB`, `cubeHab`.
* `Papers.arxiv_2109_02870.IsForwardHeatWeak`, `IsForwardHeatWeakLiteralSign`,
  `isForwardHeatWeak_def`, `isForwardHeatWeak_iff`, `isForwardHeatWeakLiteralSign_def`,
  `isForwardHeatWeakLiteralSign_iff`.
* `Papers.arxiv_2109_02870.thm_forward_erratum_disproof`, `thm_forward_repaired`.

## Source correspondence & errata

* `prob4.tex` Sections 1.1–1.2.
* **Sign error (`prob4.tex:171`)**: `\label{thm:forward}` prints $+\langle F(u), v\rangle = 0$
  instead of $=\langle F(u), v\rangle$; refuted by `thm_forward_erratum_disproof`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2109_02870

/-! ### 1. Cube Domain and Weak Solution Predicates -/

section CubeAndWeakPredicates

/-- Left endpoint `0` of the periodic cube `(0, ℓ)^d`. -/
def cubeA (d : ℕ) : Fin d → ℝ := fun _ ↦ 0

/-- Right endpoint `ℓ` of the periodic cube `(0, ℓ)^d`. -/
def cubeB (d : ℕ) (ℓ : ℝ) : Fin d → ℝ := fun _ ↦ ℓ

theorem cubeA_def (d : ℕ) : cubeA d = fun _ ↦ 0 := by rfl
theorem cubeB_def (d : ℕ) (ℓ : ℝ) : cubeB d ℓ = fun _ ↦ ℓ := by rfl
@[simp] theorem cubeA_apply (d : ℕ) (j : Fin d) : cubeA d j = 0 := by rfl
@[simp] theorem cubeB_apply (d : ℕ) (ℓ : ℝ) (j : Fin d) : cubeB d ℓ j = ℓ := by rfl

/-- Positivity of cube side lengths `0 < ℓ` on `(0, ℓ)^d`. -/
theorem cubeHab {d : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) : ∀ j : Fin d, cubeA d j < cubeB d ℓ j :=
  fun _ ↦ hℓ

theorem cubeB_sub_cubeA (d : ℕ) (ℓ : ℝ) :
    (fun j : Fin d ↦ cubeB d ℓ j - cubeA d j) = fun _ ↦ ℓ := by ext j; simp

/-- Weak/strong solution on `[0, T]` (`0 < T`) of `u_t + (I - Δ) u = F(u)` on `(0, ℓ)^d`
(`s > d / 2`): `u ∈ C([0, T]; H^s) ∩ L^2(0, T; H^2)`, `u_t ∈ L^2(0, T; L^2)`, and
`⟪u_t, v⟫_{L^2} + ⟪u, v⟫_{H^1} = ⟪F(u), v⟫_{L^2}` for all `v ∈ H^1` and a.e. `t ∈ (0, T)`. -/
def IsForwardHeatWeak (d : ℕ) (ℓ : ℝ) (hℓ : 0 < ℓ) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (F : ℝ → ℝ) (hFc : Continuous F) (T : ℝ)
    (u : ℝ → PeriodicBox.realSubmodule (fun j ↦ cubeB d ℓ j - cubeA d j) s) : Prop :=
  let L : Fin d → ℝ := fun j ↦ cubeB d ℓ j - cubeA d j
  let hs0 : 0 ≤ s := PeriodicBox.nonneg_of_div_two_lt hs
  0 < T ∧ ContinuousOn u (Set.Icc 0 T) ∧
    ∃ u₂ : ℝ → PeriodicBox.realSubmodule L 2, ∃ u' : ℝ → PeriodicBox.realSubmodule L 0,
      ((∀ t ∈ Set.Ioo 0 T, PeriodicBox.inclusionReal L (by norm_num : (0 : ℝ) ≤ 2) (u₂ t) =
          PeriodicBox.inclusionReal L hs0 (u t)) ∧
        IntegrableOn (fun t ↦ ‖u₂ t‖ ^ 2) (Set.Ioo 0 T) volume) ∧
      ((∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun τ ↦ PeriodicBox.inclusionReal L hs0 (u τ)) (u' t) t) ∧
        IntegrableOn (fun t ↦ ‖u' t‖ ^ 2) (Set.Ioo 0 T) volume) ∧
      (∀ v : PeriodicBox.realSubmodule L 1, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        ⟪u' t, PeriodicBox.inclusionReal L (by norm_num : (0 : ℝ) ≤ 1) v⟫_ℝ +
          ⟪PeriodicBox.inclusionReal L (by norm_num : (1 : ℝ) ≤ 2) (u₂ t), v⟫_ℝ =
        ⟪PeriodicBox.realComposeReal (cubeA d) (cubeB d ℓ) (cubeHab hℓ) hs F hFc (u t),
          PeriodicBox.inclusionReal L (by norm_num : (0 : ℝ) ≤ 1) v⟫_ℝ)

theorem isForwardHeatWeak_def (d : ℕ) (ℓ : ℝ) (hℓ : 0 < ℓ) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (F : ℝ → ℝ) (hFc : Continuous F) (T : ℝ)
    (u : ℝ → PeriodicBox.realSubmodule (fun j ↦ cubeB d ℓ j - cubeA d j) s) :
    IsForwardHeatWeak d ℓ hℓ hs F hFc T u =
      (let L : Fin d → ℝ := fun j ↦ cubeB d ℓ j - cubeA d j
       let hs0 : 0 ≤ s := PeriodicBox.nonneg_of_div_two_lt hs
       0 < T ∧ ContinuousOn u (Set.Icc 0 T) ∧
         ∃ u₂ : ℝ → PeriodicBox.realSubmodule L 2, ∃ u' : ℝ → PeriodicBox.realSubmodule L 0,
           ((∀ t ∈ Set.Ioo 0 T, PeriodicBox.inclusionReal L (by norm_num : (0 : ℝ) ≤ 2) (u₂ t) =
               PeriodicBox.inclusionReal L hs0 (u t)) ∧
             IntegrableOn (fun t ↦ ‖u₂ t‖ ^ 2) (Set.Ioo 0 T) volume) ∧
           ((∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun τ ↦ PeriodicBox.inclusionReal L hs0 (u τ))
               (u' t) t) ∧ IntegrableOn (fun t ↦ ‖u' t‖ ^ 2) (Set.Ioo 0 T) volume) ∧
           (∀ v : PeriodicBox.realSubmodule L 1, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
             ⟪u' t, PeriodicBox.inclusionReal L (by norm_num : (0 : ℝ) ≤ 1) v⟫_ℝ +
               ⟪PeriodicBox.inclusionReal L (by norm_num : (1 : ℝ) ≤ 2) (u₂ t), v⟫_ℝ =
             ⟪PeriodicBox.realComposeReal (cubeA d) (cubeB d ℓ) (cubeHab hℓ) hs F hFc (u t),
               PeriodicBox.inclusionReal L (by norm_num : (0 : ℝ) ≤ 1) v⟫_ℝ)) := rfl

@[simp, grind =]
theorem isForwardHeatWeak_iff (d : ℕ) (ℓ : ℝ) (hℓ : 0 < ℓ) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (F : ℝ → ℝ) (hFc : Continuous F) (T : ℝ)
    (u : ℝ → PeriodicBox.realSubmodule (fun j ↦ cubeB d ℓ j - cubeA d j) s) :
    IsForwardHeatWeak d ℓ hℓ hs F hFc T u ↔
      let L : Fin d → ℝ := fun j ↦ cubeB d ℓ j - cubeA d j
      let hs0 : 0 ≤ s := PeriodicBox.nonneg_of_div_two_lt hs
      0 < T ∧ ContinuousOn u (Set.Icc 0 T) ∧
        ∃ u₂ : ℝ → PeriodicBox.realSubmodule L 2, ∃ u' : ℝ → PeriodicBox.realSubmodule L 0,
          ((∀ t ∈ Set.Ioo 0 T, PeriodicBox.inclusionReal L (by norm_num : (0 : ℝ) ≤ 2) (u₂ t) =
              PeriodicBox.inclusionReal L hs0 (u t)) ∧
            IntegrableOn (fun t ↦ ‖u₂ t‖ ^ 2) (Set.Ioo 0 T) volume) ∧
          ((∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun τ ↦ PeriodicBox.inclusionReal L hs0 (u τ))
              (u' t) t) ∧ IntegrableOn (fun t ↦ ‖u' t‖ ^ 2) (Set.Ioo 0 T) volume) ∧
          (∀ v : PeriodicBox.realSubmodule L 1, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
            ⟪u' t, PeriodicBox.inclusionReal L (by norm_num : (0 : ℝ) ≤ 1) v⟫_ℝ +
              ⟪PeriodicBox.inclusionReal L (by norm_num : (1 : ℝ) ≤ 2) (u₂ t), v⟫_ℝ =
            ⟪PeriodicBox.realComposeReal (cubeA d) (cubeB d ℓ) (cubeHab hℓ) hs F hFc (u t),
              PeriodicBox.inclusionReal L (by norm_num : (0 : ℝ) ≤ 1) v⟫_ℝ) := Iff.rfl

/-- Literal-sign weak formulation from `prob4.tex:171` (`+ ⟪F(u), v⟫ = 0`). -/
def IsForwardHeatWeakLiteralSign (d : ℕ) (ℓ : ℝ) (hℓ : 0 < ℓ) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (F : ℝ → ℝ) (hFc : Continuous F) (T : ℝ)
    (u : ℝ → PeriodicBox.realSubmodule (fun j ↦ cubeB d ℓ j - cubeA d j) s) : Prop :=
  let L : Fin d → ℝ := fun j ↦ cubeB d ℓ j - cubeA d j
  let hs0 : 0 ≤ s := PeriodicBox.nonneg_of_div_two_lt hs
  0 < T ∧ ContinuousOn u (Set.Icc 0 T) ∧
    ∃ u₂ : ℝ → PeriodicBox.realSubmodule L 2, ∃ u' : ℝ → PeriodicBox.realSubmodule L 0,
      ((∀ t ∈ Set.Ioo 0 T, PeriodicBox.inclusionReal L (by norm_num : (0 : ℝ) ≤ 2) (u₂ t) =
          PeriodicBox.inclusionReal L hs0 (u t)) ∧
        IntegrableOn (fun t ↦ ‖u₂ t‖ ^ 2) (Set.Ioo 0 T) volume) ∧
      ((∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun τ ↦ PeriodicBox.inclusionReal L hs0 (u τ)) (u' t) t) ∧
        IntegrableOn (fun t ↦ ‖u' t‖ ^ 2) (Set.Ioo 0 T) volume) ∧
      (∀ v : PeriodicBox.realSubmodule L 1, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        ⟪u' t, PeriodicBox.inclusionReal L (by norm_num : (0 : ℝ) ≤ 1) v⟫_ℝ +
          ⟪PeriodicBox.inclusionReal L (by norm_num : (1 : ℝ) ≤ 2) (u₂ t), v⟫_ℝ +
          ⟪PeriodicBox.realComposeReal (cubeA d) (cubeB d ℓ) (cubeHab hℓ) hs F hFc (u t),
            PeriodicBox.inclusionReal L (by norm_num : (0 : ℝ) ≤ 1) v⟫_ℝ = 0)

theorem isForwardHeatWeakLiteralSign_def (d : ℕ) (ℓ : ℝ) (hℓ : 0 < ℓ) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (F : ℝ → ℝ) (hFc : Continuous F) (T : ℝ)
    (u : ℝ → PeriodicBox.realSubmodule (fun j ↦ cubeB d ℓ j - cubeA d j) s) :
    IsForwardHeatWeakLiteralSign d ℓ hℓ hs F hFc T u =
      (let L : Fin d → ℝ := fun j ↦ cubeB d ℓ j - cubeA d j
       let hs0 : 0 ≤ s := PeriodicBox.nonneg_of_div_two_lt hs
       0 < T ∧ ContinuousOn u (Set.Icc 0 T) ∧
         ∃ u₂ : ℝ → PeriodicBox.realSubmodule L 2, ∃ u' : ℝ → PeriodicBox.realSubmodule L 0,
           ((∀ t ∈ Set.Ioo 0 T, PeriodicBox.inclusionReal L (by norm_num : (0 : ℝ) ≤ 2) (u₂ t) =
               PeriodicBox.inclusionReal L hs0 (u t)) ∧
             IntegrableOn (fun t ↦ ‖u₂ t‖ ^ 2) (Set.Ioo 0 T) volume) ∧
           ((∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun τ ↦ PeriodicBox.inclusionReal L hs0 (u τ))
               (u' t) t) ∧ IntegrableOn (fun t ↦ ‖u' t‖ ^ 2) (Set.Ioo 0 T) volume) ∧
           (∀ v : PeriodicBox.realSubmodule L 1, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
             ⟪u' t, PeriodicBox.inclusionReal L (by norm_num : (0 : ℝ) ≤ 1) v⟫_ℝ +
               ⟪PeriodicBox.inclusionReal L (by norm_num : (1 : ℝ) ≤ 2) (u₂ t), v⟫_ℝ +
               ⟪PeriodicBox.realComposeReal (cubeA d) (cubeB d ℓ) (cubeHab hℓ) hs F hFc (u t),
                 PeriodicBox.inclusionReal L (by norm_num : (0 : ℝ) ≤ 1) v⟫_ℝ = 0)) := rfl

@[simp, grind =]
theorem isForwardHeatWeakLiteralSign_iff (d : ℕ) (ℓ : ℝ) (hℓ : 0 < ℓ) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (F : ℝ → ℝ) (hFc : Continuous F) (T : ℝ)
    (u : ℝ → PeriodicBox.realSubmodule (fun j ↦ cubeB d ℓ j - cubeA d j) s) :
    IsForwardHeatWeakLiteralSign d ℓ hℓ hs F hFc T u ↔
      let L : Fin d → ℝ := fun j ↦ cubeB d ℓ j - cubeA d j
      let hs0 : 0 ≤ s := PeriodicBox.nonneg_of_div_two_lt hs
      0 < T ∧ ContinuousOn u (Set.Icc 0 T) ∧
        ∃ u₂ : ℝ → PeriodicBox.realSubmodule L 2, ∃ u' : ℝ → PeriodicBox.realSubmodule L 0,
          ((∀ t ∈ Set.Ioo 0 T, PeriodicBox.inclusionReal L (by norm_num : (0 : ℝ) ≤ 2) (u₂ t) =
              PeriodicBox.inclusionReal L hs0 (u t)) ∧
            IntegrableOn (fun t ↦ ‖u₂ t‖ ^ 2) (Set.Ioo 0 T) volume) ∧
          ((∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun τ ↦ PeriodicBox.inclusionReal L hs0 (u τ))
              (u' t) t) ∧ IntegrableOn (fun t ↦ ‖u' t‖ ^ 2) (Set.Ioo 0 T) volume) ∧
          (∀ v : PeriodicBox.realSubmodule L 1, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
            ⟪u' t, PeriodicBox.inclusionReal L (by norm_num : (0 : ℝ) ≤ 1) v⟫_ℝ +
              ⟪PeriodicBox.inclusionReal L (by norm_num : (1 : ℝ) ≤ 2) (u₂ t), v⟫_ℝ +
              ⟪PeriodicBox.realComposeReal (cubeA d) (cubeB d ℓ) (cubeHab hℓ) hs F hFc (u t),
                PeriodicBox.inclusionReal L (by norm_num : (0 : ℝ) ≤ 1) v⟫_ℝ = 0) := Iff.rfl

end CubeAndWeakPredicates

/-! ### 2. Sign Erratum Disproof (`prob4.tex:171`) -/

section ErratumDisproof

/-- **Disproof of the literal weak-form sign in `prob4.tex:171`**:
on $(0, 2\pi)$ ($d = 1, p = 1$) with $F \equiv 1$ and $g_0 = 0$, for every $T > 0$, the unique
forward mild solution $u(t) = (1 - e^{-t}) \mathbf{1}$ fails `IsForwardHeatWeakLiteralSign`,
since testing with $v = \mathbf{1}$ gives $4\pi \ne 0$. -/
theorem thm_forward_erratum_disproof (T : ℝ) (hT : 0 < T)
    (u : ℝ → PeriodicBox.realSubmodule
      (fun j : Fin 1 ↦ cubeB 1 (2 * Real.pi) j - cubeA 1 j) 1)
    (hu_mild : PeriodicBox.IsForwardHeatMild (cubeA 1) (cubeB 1 (2 * Real.pi))
      (cubeHab (by positivity : 0 < 2 * Real.pi)) (by norm_num : ((1 : ℕ) : ℝ) / 2 < (1 : ℝ))
      (fun _ : ℝ ↦ (1 : ℝ)) continuous_const 0 T u)
    (hu0 : u 0 = 0) :
    ¬ IsForwardHeatWeakLiteralSign 1 (2 * Real.pi) (by positivity : 0 < 2 * Real.pi)
      (by norm_num : ((1 : ℕ) : ℝ) / 2 < (1 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) continuous_const T u := by
  let L : Fin 1 → ℝ := fun j ↦ cubeB 1 (2 * Real.pi) j - cubeA 1 j
  have hℓ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hp : ((1 : ℕ) : ℝ) / 2 < (1 : ℝ) := by norm_num
  have hs0 : (0 : ℝ) ≤ 1 := by norm_num
  let w : ℝ → PeriodicBox.realSubmodule L 1 := fun t ↦
    (1 - Real.exp (-t)) • PeriodicBox.unitReal L 1
  have hbox : PeriodicBox.boxVol L = 2 * Real.pi := by
    rw [PeriodicBox.boxVol_def, Fin.prod_univ_one, PeriodicBox.safeLen_of_pos] <;> simp [L, hℓ]
  have hcomp_one : ∀ v : PeriodicBox.realSubmodule L 1,
      PeriodicBox.realComposeReal (cubeA 1) (cubeB 1 (2 * Real.pi)) (cubeHab hℓ) hp
        (fun _ : ℝ ↦ (1 : ℝ)) continuous_const v = PeriodicBox.unitReal L 0 := fun v ↦ by
    apply Subtype.ext
    apply (PeriodicBox.toL2 (cubeA 1) (cubeB 1 (2 * Real.pi)) (cubeHab hℓ)).injective
    apply MeasureTheory.Lp.ext
    filter_upwards [PeriodicBox.toL2_realCompose_ae_eq (cubeA 1) (cubeB 1 (2 * Real.pi))
        (cubeHab hℓ) hp (fun _ : ℝ ↦ (1 : ℝ)) continuous_const v.1,
      PeriodicBox.toL2_single (cubeA 1) (cubeB 1 (2 * Real.pi)) (cubeHab hℓ) 0 1] with x hx1 hx2
    rw [PeriodicBox.coe_realComposeReal, hx1, PeriodicBox.coe_unitReal, hx2,
      PeriodicBox.boxChar_zero, mul_one, Complex.ofReal_one]
  have hheat_unit : ∀ s ≥ 0, PeriodicBox.heatSemigroupReal L 0 s (PeriodicBox.unitReal L 0) =
      Real.exp (-s) • PeriodicBox.unitReal L 0 := fun s hs_nn ↦ by
    apply Subtype.ext; ext k
    rw [PeriodicBox.coe_heatSemigroupReal, PeriodicBox.heatSemigroup_coeff hs_nn,
      SetLike.val_smul, PeriodicBox.real_smul_coeff, PeriodicBox.coe_unitReal,
      PeriodicBox.single_coeff]
    split_ifs with hk <;> [subst hk; skip] <;> simp
  have hinc_unit : ∀ (r : ℝ) (hr : 0 ≤ r),
      PeriodicBox.inclusionReal L hr (PeriodicBox.unitReal L r) =
        PeriodicBox.unitReal L 0 := fun r hr ↦ by apply Subtype.ext; ext k; simp
  have hw_mild : PeriodicBox.IsForwardHeatMild (cubeA 1) (cubeB 1 (2 * Real.pi))
      (cubeHab hℓ) hp (fun _ : ℝ ↦ (1 : ℝ)) continuous_const 0 T w := by
    rw [PeriodicBox.isForwardHeatMild_def]
    refine ⟨((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).smul
        continuous_const).continuousOn, fun t₁ t₂ ht₁ ht₂ ht₁₂ ↦ ?_⟩
    simp_rw [hcomp_one]
    have h1 : PeriodicBox.inclusionReal L hs0 (w t₂) =
        (1 - Real.exp (-t₂)) • PeriodicBox.unitReal L 0 := by
      dsimp only [w]; rw [map_smul, hinc_unit 1 hs0]
    have h2 : PeriodicBox.heatSemigroupReal L 0 (t₂ - t₁) (PeriodicBox.inclusionReal L hs0 (w t₁)) =
        ((1 - Real.exp (-t₁)) * Real.exp (-(t₂ - t₁))) • PeriodicBox.unitReal L 0 := by
      dsimp only [w]
      rw [map_smul, hinc_unit 1 hs0, map_smul, hheat_unit (t₂ - t₁) (sub_nonneg.2 ht₁₂), smul_smul]
    have h3 : (∫ τ in t₁..t₂, PeriodicBox.heatSemigroupReal L 0 (t₂ - τ)
        (PeriodicBox.unitReal L 0)) =
        (1 - Real.exp (-(t₂ - t₁))) • PeriodicBox.unitReal L 0 := by
      have hcongr : (∫ τ in t₁..t₂, PeriodicBox.heatSemigroupReal L 0 (t₂ - τ)
          (PeriodicBox.unitReal L 0)) =
          ∫ τ in t₁..t₂, Real.exp (-(t₂ - τ)) • PeriodicBox.unitReal L 0 :=
        intervalIntegral.integral_congr fun τ hτ ↦ by
          rw [uIcc_of_le ht₁₂] at hτ; exact hheat_unit (t₂ - τ) (sub_nonneg.2 hτ.2)
      rw [hcongr, intervalIntegral.integral_smul_const]; congr 1
      have heq_f : (fun x : ℝ ↦ Real.exp (-(t₂ - x))) = fun x : ℝ ↦ Real.exp (x - t₂) :=
        funext fun x ↦ by ring_nf
      have hder : ∀ τ ∈ uIcc t₁ t₂,
          HasDerivAt (fun x : ℝ ↦ Real.exp (-(t₂ - x))) (Real.exp (-(t₂ - τ))) τ := fun τ _ ↦ by
        rw [heq_f]; simpa [heq_f] using ((hasDerivAt_id τ).sub_const t₂).exp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        ((by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (-(t₂ - τ))).intervalIntegrable _ _)]
      simp
    rw [h1, h2, h3, ← add_smul]; congr 1
    rw [show -t₂ = -t₁ + -(t₂ - t₁) by ring, Real.exp_add]; ring
  have hu_eq : EqOn u w (Icc 0 T) :=
    PeriodicBox.eqOn_of_isForwardHeatMild (hs := hp)
      (fun _ _ ↦ ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩) hu_mild hw_mild (hu0.trans (by simp [w]))
  intro hlit; rw [isForwardHeatWeakLiteralSign_iff] at hlit
  rcases hlit with ⟨_, _, u₂, u', ⟨hu₂_eq, _⟩, ⟨hu'_der, _⟩, hvar⟩
  have hmeas_pos : volume.restrict (Ioo (0 : ℝ) T) ≠ 0 := fun hzero ↦ by
    have hv := congrArg (fun μ : Measure ℝ ↦ μ univ) hzero
    simp only [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, FunLike.coe_zero,
      Pi.zero_apply] at hv
    exact (ENNReal.ofReal_pos.2 hT).ne' hv
  have : (ae (volume.restrict (Ioo (0 : ℝ) T))).NeBot := MeasureTheory.ae_neBot.2 hmeas_pos
  obtain ⟨t, ht_mem, ht_eq⟩ :=
    ((ae_restrict_mem measurableSet_Ioo).and (hvar (PeriodicBox.unitReal L 1))).exists
  have hu_ev : (fun τ ↦ PeriodicBox.inclusionReal L hs0 (u τ)) =ᶠ[𝓝 t]
      fun τ ↦ (1 - Real.exp (-τ)) • PeriodicBox.unitReal L 0 := by
    filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with τ hτ
    rw [hu_eq ⟨hτ.1.le, hτ.2.le⟩]; dsimp only [w]; rw [map_smul, hinc_unit 1 hs0]
  have hw_der : HasDerivAt (fun τ : ℝ ↦ (1 - Real.exp (-τ)) • PeriodicBox.unitReal L 0)
      (Real.exp (-t) • PeriodicBox.unitReal L 0) t := by
    have hscalar : HasDerivAt (fun τ : ℝ ↦ 1 - Real.exp (-τ)) (Real.exp (-t)) t := by
      simpa using ((hasDerivAt_neg t).exp).const_sub (1 : ℝ)
    simpa using hscalar.smul_const (PeriodicBox.unitReal L 0)
  have hu'_t : u' t = Real.exp (-t) • PeriodicBox.unitReal L 0 :=
    (hu'_der t ht_mem).unique (hw_der.congr_of_eventuallyEq hu_ev)
  have hu₂_t : PeriodicBox.inclusionReal L (by norm_num : (1 : ℝ) ≤ 2) (u₂ t) =
      (1 - Real.exp (-t)) • PeriodicBox.unitReal L 1 := by
    apply PeriodicBox.inclusionReal_injective (L := L) (by norm_num : (0 : ℝ) ≤ 1)
    rw [PeriodicBox.inclusionReal_comp, hu₂_eq t ht_mem, hu_eq ⟨ht_mem.1.le, ht_mem.2.le⟩]
  have hnorm0 : ⟪PeriodicBox.unitReal L 0, PeriodicBox.unitReal L 0⟫_ℝ = 2 * Real.pi := by
    rw [real_inner_self_eq_norm_sq, PeriodicBox.norm_unitReal, hbox, Real.sq_sqrt (by positivity)]
  have hnorm1 : ⟪PeriodicBox.unitReal L 1, PeriodicBox.unitReal L 1⟫_ℝ = 2 * Real.pi := by
    rw [real_inner_self_eq_norm_sq, PeriodicBox.norm_unitReal, hbox, Real.sq_sqrt (by positivity)]
  rw [hu'_t, hu₂_t, hcomp_one (u t), hinc_unit 1 (by norm_num), real_inner_smul_left,
    real_inner_smul_left, hnorm0, hnorm1] at ht_eq
  linarith [Real.pi_pos]

end ErratumDisproof

/-! ### 3. Repaired Forward Local Existence, Regularity, and Uniqueness (`thm:forward`) -/

section ForwardTheorem

private def negLaplacianReal0 {d : ℕ} (L : Fin d → ℝ) :
    PeriodicBox.realSubmodule L 2 →L[ℝ] PeriodicBox.realSubmodule L 0 :=
  (PeriodicBox.negLaplacianReal L 0).comp
    (PeriodicBox.inclusionReal L (by norm_num : (0 : ℝ) + 2 ≤ 2))

@[simp] private lemma negLaplacianReal0_coeff {d : ℕ} (L : Fin d → ℝ)
    (w : PeriodicBox.realSubmodule L 2) (k : Fin d → ℤ) :
    (negLaplacianReal0 L w).1.coeff k = (PeriodicBox.freqSq L k : ℂ) * w.1.coeff k := by
  rw [negLaplacianReal0, ContinuousLinearMap.comp_apply, PeriodicBox.coe_negLaplacianReal,
    PeriodicBox.negLaplacian_coeff, PeriodicBox.coe_inclusionReal, PeriodicBox.inclusion_coeff]

private lemma norm_negLaplacianReal0_le {d : ℕ} (L : Fin d → ℝ)
    (w : PeriodicBox.realSubmodule L 2) : ‖negLaplacianReal0 L w‖ ≤ ‖w‖ := by
  rw [negLaplacianReal0, ContinuousLinearMap.comp_apply]
  change ‖((PeriodicBox.negLaplacianReal L 0
    (PeriodicBox.inclusionReal L (by norm_num : (0 : ℝ) + 2 ≤ 2) w) :
      PeriodicBox.realSubmodule L 0) : PeriodicBox.PeriodicBoxSobolev L 0)‖ ≤ ‖w‖
  rw [PeriodicBox.coe_negLaplacianReal]
  exact (PeriodicBox.norm_negLaplacian_le L 0 _).trans (PeriodicBox.norm_inclusionReal_le _ _)

private lemma inner_inclusionReal_one_two_eq {d : ℕ} (L : Fin d → ℝ)
    (u₂ : PeriodicBox.realSubmodule L 2) (v : PeriodicBox.realSubmodule L 1) :
    ⟪PeriodicBox.inclusionReal L (by norm_num : (1 : ℝ) ≤ 2) u₂, v⟫_ℝ =
      ⟪PeriodicBox.inclusionReal L (by norm_num : (0 : ℝ) ≤ 2) u₂ + negLaplacianReal0 L u₂,
        PeriodicBox.inclusionReal L (by norm_num : (0 : ℝ) ≤ 1) v⟫_ℝ := by
  rw [PeriodicBox.real_inner_eq_re, PeriodicBox.real_inner_eq_re]; congr 1
  refine (PeriodicBox.hasSum_inner _ _).unique ?_
  convert PeriodicBox.hasSum_inner
    ((PeriodicBox.inclusionReal L (by norm_num : (0 : ℝ) ≤ 2) u₂ +
      negLaplacianReal0 L u₂ : PeriodicBox.realSubmodule L 0) :
        PeriodicBox.PeriodicBoxSobolev L 0)
    ((PeriodicBox.inclusionReal L (by norm_num : (0 : ℝ) ≤ 1) v : PeriodicBox.realSubmodule L 0) :
        PeriodicBox.PeriodicBoxSobolev L 0) using 2 with k
  simp only [PeriodicBox.coe_inclusionReal, PeriodicBox.inclusion_coeff, Submodule.coe_add,
    PeriodicBox.add_coeff, negLaplacianReal0_coeff, Real.rpow_one, Real.rpow_zero, mul_one,
    map_add, map_mul, Complex.conj_ofReal]
  push_cast; ring

private lemma continuousOn_coeff {d : ℕ} {L : Fin d → ℝ} {r : ℝ} {s : Set ℝ}
    {v : ℝ → PeriodicBox.realSubmodule L r} (hv : ContinuousOn v s) (k : Fin d → ℤ) :
    ContinuousOn (fun t ↦ (v t).1.coeff k) s := by
  let Φ : PeriodicBox.realSubmodule L r →L[ℝ] ℂ :=
    (PeriodicBox.coeffCLM L r k).restrictScalars ℝ |>.comp (Submodule.subtypeL _)
  simpa [Φ, Function.comp_def] using Φ.continuous.comp_continuousOn hv

private lemma aestronglyMeasurable_norm_sq_of_coeff {d : ℕ} {L : Fin d → ℝ} {r T : ℝ}
    {v : ℝ → PeriodicBox.realSubmodule L r}
    (hcoeff : ∀ k : Fin d → ℤ, ∃ g : ℝ → ℂ, ContinuousOn g (Set.Ioo 0 T) ∧
      ∀ t ∈ Set.Ioo 0 T, (v t).1.coeff k = g t) :
    AEStronglyMeasurable (fun t ↦ ‖v t‖ ^ 2) (volume.restrict (Set.Ioo 0 T)) := by
  let μ := volume.restrict (Set.Ioo 0 T)
  let φ : (Fin d → ℤ) → ℝ → ℝ≥0∞ := fun k t ↦ ENNReal.ofReal
    (PeriodicBox.boxVol L * (1 + PeriodicBox.freqSq L k) ^ r * ‖(hcoeff k).choose t‖ ^ 2)
  have hφ_meas : ∀ k, AEMeasurable (φ k) μ := fun k ↦
    (ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_const.mul
      ((continuous_pow 2).comp_continuousOn
        (continuous_norm.comp_continuousOn (hcoeff k).choose_spec.1)))).aemeasurable
      measurableSet_Ioo
  have hts : AEMeasurable (fun t ↦ ∑' k : Fin d → ℤ, φ k t) μ := by
    simp_rw [tsum_eq_iSup_sum]
    exact AEMeasurable.iSup fun s ↦ Finset.aemeasurable_fun_sum s fun k _ ↦ hφ_meas k
  refine hts.ennreal_toReal.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hhas := PeriodicBox.hasSum_norm_sq (v t).1
  have heq_fn : (fun k ↦ PeriodicBox.boxVol L * (1 + PeriodicBox.freqSq L k) ^ r *
      ‖(v t).1.coeff k‖ ^ 2) = fun k ↦ PeriodicBox.boxVol L * (1 + PeriodicBox.freqSq L k) ^ r *
      ‖(hcoeff k).choose t‖ ^ 2 := funext fun k ↦ by rw [(hcoeff k).choose_spec.2 t ht]
  rw [heq_fn] at hhas
  have hnn : ∀ k, 0 ≤ PeriodicBox.boxVol L * (1 + PeriodicBox.freqSq L k) ^ r *
      ‖(hcoeff k).choose t‖ ^ 2 := fun k ↦ mul_nonneg (mul_nonneg (PeriodicBox.boxVol_pos L).le
    (Real.rpow_nonneg (zero_lt_one.trans_le (le_add_of_nonneg_right
      (PeriodicBox.freqSq_nonneg L k))).le _)) (sq_nonneg _)
  change (∑' k : Fin d → ℤ, φ k t).toReal = ‖(v t).1‖ ^ 2
  rw [← hhas.tsum_eq, ← ENNReal.ofReal_tsum_of_nonneg hnn hhas.summable,
    ENNReal.toReal_ofReal (tsum_nonneg hnn)]

private lemma lift_memGevrey_add_four {d : ℕ} {L : Fin d → ℝ} {s t : ℝ} (ht : 0 < t)
    {w : PeriodicBox.realSubmodule L s} (hw : PeriodicBox.MemGevrey L s t (1 / 2) w.1) :
    ∃ w_hi : PeriodicBox.realSubmodule L (s + 4),
      PeriodicBox.inclusionReal L (by norm_num : s ≤ s + 4) w_hi = w ∧
      ‖w_hi‖ ≤ Real.sqrt ((Nat.factorial 8 : ℝ) / (2 * t) ^ 8) *
        PeriodicBox.gevreyNorm L s t (1 / 2) w.1 := by
  let C : ℝ := (Nat.factorial 8 : ℝ) / (2 * t) ^ 8
  have hpt : ∀ k : Fin d → ℤ,
      PeriodicBox.boxVol L * (1 + PeriodicBox.freqSq L k) ^ (s + 4) * ‖w.1.coeff k‖ ^ 2 ≤
        C * (PeriodicBox.boxVol L * PeriodicBox.gevreyWeight L s t (1 / 2) k ^ 2 *
          ‖w.1.coeff k‖ ^ 2) := fun k ↦ by
    have hfk_pos : 0 < 1 + PeriodicBox.freqSq L k :=
      zero_lt_one.trans_le (le_add_of_nonneg_right (PeriodicBox.freqSq_nonneg L k))
    let y : ℝ := (1 + PeriodicBox.freqSq L k) ^ (1 / 2 : ℝ)
    have hy8 : (1 + PeriodicBox.freqSq L k) ^ (4 : ℝ) = y ^ 8 := by
      dsimp only [y]; rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul hfk_pos.le]; congr 1; norm_num
    have hy8_le : (1 + PeriodicBox.freqSq L k) ^ (4 : ℝ) ≤ C * Real.exp (t * y) ^ 2 := by
      have hexp_sq : Real.exp (t * y) ^ 2 = Real.exp (2 * t * y) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [hy8, hexp_sq]; dsimp only [C]; rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have hmul : (2 * t) ^ 8 * y ^ 8 ≤ (Nat.factorial 8 : ℝ) * Real.exp (2 * t * y) := by
        rw [← mul_pow]
        exact (div_le_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos 8))).1
          (Real.pow_div_factorial_le_exp (2 * t * y) (by positivity) 8) |>.trans_eq (by ring)
      linarith
    have hgev_sq : PeriodicBox.gevreyWeight L s t (1 / 2) k ^ 2 =
        (1 + PeriodicBox.freqSq L k) ^ s * Real.exp (t * y) ^ 2 := by
      rw [PeriodicBox.gevreyWeight_def, mul_pow, PeriodicBox.sobolevWeight_sq]
    have hV : 0 ≤ PeriodicBox.boxVol L := (PeriodicBox.boxVol_pos L).le
    have hfs : 0 ≤ (1 + PeriodicBox.freqSq L k) ^ s := Real.rpow_nonneg hfk_pos.le s
    rw [hgev_sq, Real.rpow_add hfk_pos s 4]
    calc PeriodicBox.boxVol L * ((1 + PeriodicBox.freqSq L k) ^ s *
            (1 + PeriodicBox.freqSq L k) ^ (4 : ℝ)) * ‖w.1.coeff k‖ ^ 2 =
          (PeriodicBox.boxVol L * (1 + PeriodicBox.freqSq L k) ^ s * ‖w.1.coeff k‖ ^ 2) *
            (1 + PeriodicBox.freqSq L k) ^ (4 : ℝ) := by ring
      _ ≤ (PeriodicBox.boxVol L * (1 + PeriodicBox.freqSq L k) ^ s * ‖w.1.coeff k‖ ^ 2) *
            (C * Real.exp (t * y) ^ 2) := mul_le_mul_of_nonneg_left hy8_le (by positivity)
      _ = _ := by ring
  have hsum : Summable fun k ↦
      PeriodicBox.boxVol L * (1 + PeriodicBox.freqSq L k) ^ (s + 4) * ‖w.1.coeff k‖ ^ 2 :=
    ((PeriodicBox.memGevrey_def L s t (1 / 2) w.1).1 hw |>.mul_left C).of_nonneg_of_le
      (fun _ ↦ mul_nonneg (mul_nonneg (PeriodicBox.boxVol_pos L).le (Real.rpow_nonneg
        (zero_lt_one.trans_le (le_add_of_nonneg_right (PeriodicBox.freqSq_nonneg L _))).le _))
        (sq_nonneg _)) hpt
  have hmem : Memℓp (fun k ↦ PeriodicBox.normWeight L (s + 4) k • w.1.coeff k) 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    refine hsum.congr fun k ↦ ?_
    rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul,
      Real.norm_of_nonneg (PeriodicBox.normWeight_nonneg L (s + 4) k), mul_pow,
      PeriodicBox.normWeight_sq]
  let w_hi : PeriodicBox.realSubmodule L (s + 4) :=
    ⟨⟨w.1.coeff, hmem⟩, by
      rw [PeriodicBox.mem_realSubmodule]; ext k; rw [PeriodicBox.conj_coeff]
      have hc := congrArg (fun z : PeriodicBox.PeriodicBoxSobolev L s ↦ z.coeff k)
        (PeriodicBox.mem_realSubmodule.1 w.2)
      rwa [PeriodicBox.conj_coeff] at hc⟩
  refine ⟨w_hi, Subtype.ext (by ext k; simp [w_hi]), ?_⟩
  have hsq : ‖w_hi‖ ^ 2 ≤ (Real.sqrt C * PeriodicBox.gevreyNorm L s t (1 / 2) w.1) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hasSum_le hpt (PeriodicBox.hasSum_norm_sq w_hi.1)
      ((PeriodicBox.hasSum_gevreyNormSq hw).mul_left C)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
    (PeriodicBox.gevreyNorm_nonneg _ _ _ _ _)) two_ne_zero).1 hsq

private lemma norm_powerSeriesReal_le {d : ℕ} {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {c : ℕ → ℝ} (hc : PeriodicBox.IsEntireRealSeries c) (w : PeriodicBox.realSubmodule L s) :
    ‖PeriodicBox.powerSeriesReal hs c w‖ ≤
      |c 0| * ‖PeriodicBox.unitReal L s‖ +
        ∑' n : ℕ, |c (n + 1)| * (max (PeriodicBox.algConst L s * ‖w‖) 1) ^ (n + 1) * ‖w‖ := by
  let r : ℝ := max (PeriodicBox.algConst L s * ‖w‖) 1
  have hsum : Summable fun n : ℕ ↦ |c (n + 1)| * r ^ (n + 1) * ‖w‖ :=
    (((PeriodicBox.isEntireRealSeries_iff.mp hc) r (by positivity)).comp_injective
      Nat.succ_injective).mul_right ‖w‖
  have hterm (n : ℕ) :
      ‖c (n + 1) • PeriodicBox.powRealSucc hs w n‖ ≤ |c (n + 1)| * r ^ (n + 1) * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hp : (PeriodicBox.algConst L s * ‖w‖) ^ n * ‖w‖ ≤ r ^ (n + 1) * ‖w‖ :=
      mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (mul_nonneg (PeriodicBox.algConst_nonneg L s)
        (norm_nonneg w)) (le_max_left _ _) n).trans
        (by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) (le_max_right _ _)))
        (norm_nonneg w)
    exact (mul_le_mul_of_nonneg_left ((PeriodicBox.norm_powRealSucc_le hs w n).trans hp)
      (abs_nonneg _)).trans_eq (by ring)
  have hsn : Summable fun n ↦ ‖c (n + 1) • PeriodicBox.powRealSucc hs w n‖ :=
    hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  rw [PeriodicBox.powerSeriesReal_def]
  exact (norm_add_le _ _).trans (add_le_add (by rw [norm_smul, Real.norm_eq_abs])
    ((norm_tsum_le_tsum_norm hsn).trans (Summable.tsum_le_tsum hterm hsn hsum)))

private lemma coeff_eq_mild_formula {d : ℕ} (ℓ : ℝ) (hℓ : 0 < ℓ) {p : ℕ}
    (hp : (d : ℝ) / 2 < (p : ℝ)) (F : ℝ → ℝ) (hFc : Continuous F) {T : ℝ}
    {u : ℝ → PeriodicBox.realSubmodule (fun j : Fin d ↦ cubeB d ℓ j - cubeA d j) (p : ℝ)}
    (hu_mild : PeriodicBox.IsForwardHeatMild (cubeA d) (cubeB d ℓ) (cubeHab hℓ) hp F hFc 0 T u)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) (ht₁₂ : t₁ ≤ t₂)
    (k : Fin d → ℤ) :
    let L : Fin d → ℝ := fun j ↦ cubeB d ℓ j - cubeA d j
    let lam : ℝ := 1 + PeriodicBox.freqSq L k
    let f : ℝ → PeriodicBox.realSubmodule L 0 :=
      fun τ ↦ PeriodicBox.realComposeReal (cubeA d) (cubeB d ℓ) (cubeHab hℓ) hp F hFc (u τ)
    (u t₂).1.coeff k = (Real.exp (-(t₂ - t₁) * lam) : ℂ) * (u t₁).1.coeff k +
      ∫ τ in t₁..t₂, (Real.exp (-(t₂ - τ) * lam) : ℂ) * (f τ).1.coeff k := by
  let L : Fin d → ℝ := fun j ↦ cubeB d ℓ j - cubeA d j
  let lam : ℝ := 1 + PeriodicBox.freqSq L k
  rw [PeriodicBox.isForwardHeatMild_def] at hu_mild
  have hduh := hu_mild.2 t₁ t₂ ht₁ ht₂ ht₁₂
  let Φ : PeriodicBox.realSubmodule L 0 →L[ℝ] ℂ :=
    (PeriodicBox.coeffCLM L 0 k).restrictScalars ℝ |>.comp (Submodule.subtypeL _)
  have hint := PeriodicBox.intervalIntegrable_heatSemigroupReal_realCompose (hab := cubeHab hℓ)
    hp hFc ht₁ ht₂ ht₁₂ hu_mild.1
  have hmap := congrArg Φ hduh
  rw [map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm Φ hint] at hmap
  have hmap0 : Φ (PeriodicBox.inclusionReal L (PeriodicBox.nonneg_of_div_two_lt hp) (u t₂)) =
      (u t₂).1.coeff k := by simp [Φ]
  have hmap1 : Φ (PeriodicBox.heatSemigroupReal L 0 (t₂ - t₁)
      (PeriodicBox.inclusionReal L (PeriodicBox.nonneg_of_div_two_lt hp) (u t₁))) =
      (Real.exp (-(t₂ - t₁) * lam) : ℂ) * (u t₁).1.coeff k := by
    simp [Φ, PeriodicBox.heatSemigroup_coeff (sub_nonneg.2 ht₁₂), lam]
  rw [hmap0, hmap1] at hmap
  rw [hmap]; congr 1; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le ht₁₂] at hτ; simp [Φ, PeriodicBox.heatSemigroup_coeff (sub_nonneg.2 hτ.2)]

private lemma normWeight_zero_mul_coeff_le {d : ℕ} {L : Fin d → ℝ} {p : ℕ}
    (k : Fin d → ℤ) (e : ℝ) (w : PeriodicBox.realSubmodule L ((p : ℝ) + 4)) (z : ℂ)
    (hz : w.1.coeff k = z) {K : ℝ} (hw : ‖w‖ ≤ K) :
    PeriodicBox.normWeight L 0 k * (1 + PeriodicBox.freqSq L k) ^ e * ‖z‖ ≤
      K * (1 + PeriodicBox.freqSq L k) ^ (e - ((p : ℝ) + 4) / 2) := by
  have hfk_pos : 0 < 1 + PeriodicBox.freqSq L k :=
    zero_lt_one.trans_le (le_add_of_nonneg_right (PeriodicBox.freqSq_nonneg L k))
  have hc_le : PeriodicBox.normWeight L 0 k * (1 + PeriodicBox.freqSq L k) ^ (((p : ℝ) + 4) / 2) *
      ‖z‖ ≤ K := by
    have h0 := (PeriodicBox.norm_coeff_le w.1 k).trans hw
    rw [hz, PeriodicBox.normWeight_def, PeriodicBox.sobolevWeight_def] at h0
    simpa only [PeriodicBox.normWeight_def, PeriodicBox.sobolevWeight_zero_left, mul_one] using h0
  have hrpow : (1 + PeriodicBox.freqSq L k) ^ e =
      (1 + PeriodicBox.freqSq L k) ^ (((p : ℝ) + 4) / 2) *
        (1 + PeriodicBox.freqSq L k) ^ (e - ((p : ℝ) + 4) / 2) := by
    rw [← Real.rpow_add hfk_pos]; ring_nf
  calc PeriodicBox.normWeight L 0 k * (1 + PeriodicBox.freqSq L k) ^ e * ‖z‖ =
        (PeriodicBox.normWeight L 0 k * (1 + PeriodicBox.freqSq L k) ^ (((p : ℝ) + 4) / 2) *
          ‖z‖) * (1 + PeriodicBox.freqSq L k) ^ (e - ((p : ℝ) + 4) / 2) := by rw [hrpow]; ring
    _ ≤ K * (1 + PeriodicBox.freqSq L k) ^ (e - ((p : ℝ) + 4) / 2) :=
        mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg hfk_pos.le _)

private lemma mild_halfGevrey_coeff_bound {d : ℕ} (ℓ : ℝ) (hℓ : 0 < ℓ) {p : ℕ}
    (hp : (d : ℝ) / 2 < (p : ℝ)) (c : ℕ → ℝ) (hc : PeriodicBox.IsEntireRealSeries c)
    {t₀ T_star M : ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T_star)
    {u : ℝ → PeriodicBox.realSubmodule (fun j : Fin d ↦ cubeB d ℓ j - cubeA d j) (p : ℝ)}
    (hu_gev : ∀ t ∈ Set.Icc 0 T_star,
      PeriodicBox.MemGevrey (fun j : Fin d ↦ cubeB d ℓ j - cubeA d j) (p : ℝ) t (1 / 2) (u t).1 ∧
      PeriodicBox.gevreyNorm (fun j : Fin d ↦ cubeB d ℓ j - cubeA d j) (p : ℝ) t (1 / 2)
        (u t).1 ≤ M) :
    let L : Fin d → ℝ := fun j ↦ cubeB d ℓ j - cubeA d j
    let f : ℝ → PeriodicBox.realSubmodule L 0 :=
      fun τ ↦ PeriodicBox.realComposeReal (cubeA d) (cubeB d ℓ) (cubeHab hℓ) hp
        (PeriodicBox.entireEval c) (PeriodicBox.continuous_entireEval c hc) (u τ)
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : Fin d → ℤ, ∀ τ ∈ Set.Icc t₀ T_star,
      PeriodicBox.normWeight L 0 k *
          ‖(f τ).1.coeff k - ((1 + PeriodicBox.freqSq L k : ℝ) : ℂ) * (u τ).1.coeff k‖ ≤
        B * (1 + PeriodicBox.freqSq L k) ^ (-((p : ℝ) + 2) / 2) := by
  let L : Fin d → ℝ := fun j ↦ cubeB d ℓ j - cubeA d j
  let F := PeriodicBox.entireEval c; let hFc := PeriodicBox.continuous_entireEval c hc
  let f : ℝ → PeriodicBox.realSubmodule L 0 :=
    fun τ ↦ PeriodicBox.realComposeReal (cubeA d) (cubeB d ℓ) (cubeHab hℓ) hp F hFc (u τ)
  let s' : ℝ := (p : ℝ) + 4; have hp' : (d : ℝ) / 2 < s' := by linarith
  have hp_le_s' : (p : ℝ) ≤ s' := by linarith
  have hu_t0 : ∀ τ ∈ Set.Icc t₀ T_star,
      PeriodicBox.MemGevrey L (p : ℝ) t₀ (1 / 2) (u τ).1 ∧
        PeriodicBox.gevreyNorm L (p : ℝ) t₀ (1 / 2) (u τ).1 ≤ M := fun τ hτ ↦ by
    have hinc : PeriodicBox.inclusion (le_rfl : (p : ℝ) ≤ (p : ℝ)) (u τ).1 = (u τ).1 :=
      PeriodicBox.inclusion_refl _
    refine ⟨?_, le_trans ?_ (hu_gev τ ⟨ht₀.le.trans hτ.1, hτ.2⟩).2⟩
    · simpa only [hinc] using PeriodicBox.memGevrey_of_le le_rfl ht₀.le hτ.1 le_rfl
        (hu_gev τ ⟨ht₀.le.trans hτ.1, hτ.2⟩).1
    · simpa only [hinc] using PeriodicBox.gevreyNorm_le_of_le le_rfl ht₀.le hτ.1 le_rfl
        (hu_gev τ ⟨ht₀.le.trans hτ.1, hτ.2⟩).1
  let K_hi : ℝ := Real.sqrt ((Nat.factorial 8 : ℝ) / (2 * t₀) ^ 8) * M
  have hK_hi_nn : 0 ≤ K_hi := mul_nonneg (Real.sqrt_nonneg _)
    ((PeriodicBox.gevreyNorm_nonneg L (p : ℝ) t₀ (1 / 2) (u t₀).1).trans
      (hu_t0 t₀ ⟨le_rfl, ht₀T⟩).2)
  have h_ex : ∀ τ : ℝ, ∃ w_hi : PeriodicBox.realSubmodule L s', τ ∈ Set.Icc t₀ T_star →
      PeriodicBox.inclusionReal L hp_le_s' w_hi = u τ ∧ ‖w_hi‖ ≤ K_hi := fun τ ↦ by
    by_cases hτ : τ ∈ Set.Icc t₀ T_star
    · obtain ⟨w_hi, hw_inc, hw_bd⟩ := lift_memGevrey_add_four ht₀ (hu_t0 τ hτ).1
      exact ⟨w_hi, fun _ ↦ ⟨hw_inc, hw_bd.trans (mul_le_mul_of_nonneg_left (hu_t0 τ hτ).2
        (Real.sqrt_nonneg _))⟩⟩
    · exact ⟨0, fun h ↦ absurd h hτ⟩
  let u_hi : ℝ → PeriodicBox.realSubmodule L s' := fun τ ↦ Classical.choose (h_ex τ)
  have hu_hi_spec : ∀ τ ∈ Set.Icc t₀ T_star,
      PeriodicBox.inclusionReal L hp_le_s' (u_hi τ) = u τ ∧ ‖u_hi τ‖ ≤ K_hi :=
    fun τ hτ ↦ Classical.choose_spec (h_ex τ) hτ
  let g_hi : ℝ → PeriodicBox.realSubmodule L s' :=
    fun τ ↦ PeriodicBox.powerSeriesReal hp' c (u_hi τ)
  let r_bd : ℝ := max (PeriodicBox.algConst L s' * K_hi) 1
  let K_g : ℝ := |c 0| * ‖PeriodicBox.unitReal L s'‖ +
    ∑' n : ℕ, |c (n + 1)| * r_bd ^ (n + 1) * K_hi
  have hK_g_nn : 0 ≤ K_g := add_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)
  have hg_hi_bd : ∀ τ ∈ Set.Icc t₀ T_star, ‖g_hi τ‖ ≤ K_g := fun τ hτ ↦ by
    have hr_le : max (PeriodicBox.algConst L s' * ‖u_hi τ‖) 1 ≤ r_bd :=
      max_le_max (mul_le_mul_of_nonneg_left (hu_hi_spec τ hτ).2
        (PeriodicBox.algConst_nonneg L s')) le_rfl
    refine (norm_powerSeriesReal_le hp' hc (u_hi τ)).trans
      (add_le_add le_rfl (Summable.tsum_le_tsum (fun n ↦ ?_)
        ((((PeriodicBox.isEntireRealSeries_iff.mp hc) _ (by positivity)).comp_injective
          Nat.succ_injective).mul_right _)
        ((((PeriodicBox.isEntireRealSeries_iff.mp hc) r_bd (by positivity)).comp_injective
          Nat.succ_injective).mul_right K_hi)))
    have := (hu_hi_spec τ hτ).2; gcongr
  have hg_hi_eq : ∀ τ ∈ Set.Icc t₀ T_star,
      PeriodicBox.inclusionReal L (by linarith [Nat.cast_nonneg (α := ℝ) p] : (0 : ℝ) ≤ s')
        (g_hi τ) = f τ := fun τ hτ ↦ by
    dsimp only [g_hi, f]
    rw [PeriodicBox.inclusionReal_powerSeriesReal (cubeA d) (cubeB d ℓ) (cubeHab hℓ) hp' c hc]
    apply Subtype.ext; apply (PeriodicBox.toL2 (cubeA d) (cubeB d ℓ) (cubeHab hℓ)).injective
    apply MeasureTheory.Lp.ext
    filter_upwards [PeriodicBox.toL2_realCompose_ae_eq (cubeA d) (cubeB d ℓ) (cubeHab hℓ)
        hp' F hFc (u_hi τ).1,
      PeriodicBox.toL2_realCompose_ae_eq (cubeA d) (cubeB d ℓ) (cubeHab hℓ) hp F hFc (u τ).1]
      with x hx1 hx2
    rw [PeriodicBox.coe_realComposeReal, PeriodicBox.coe_realComposeReal, hx1, hx2,
      ← (hu_hi_spec τ hτ).1, PeriodicBox.coe_inclusionReal, PeriodicBox.eval_inclusion]
  refine ⟨K_hi + K_g, add_nonneg hK_hi_nn hK_g_nn, fun k τ hτ ↦ ?_⟩
  have hfk1 : 1 ≤ 1 + PeriodicBox.freqSq L k :=
    le_add_of_nonneg_right (PeriodicBox.freqSq_nonneg L k)
  have h_u := normWeight_zero_mul_coeff_le k 1 (u_hi τ) ((u τ).1.coeff k) (by
    simpa using congrArg (fun z : PeriodicBox.realSubmodule L (p : ℝ) ↦ z.1.coeff k)
      (hu_hi_spec τ hτ).1) (hu_hi_spec τ hτ).2
  have h_f := normWeight_zero_mul_coeff_le k 0 (g_hi τ) ((f τ).1.coeff k) (by
    simpa using congrArg (fun z : PeriodicBox.realSubmodule L 0 ↦ z.1.coeff k) (hg_hi_eq τ hτ))
    (hg_hi_bd τ hτ)
  rw [Real.rpow_one] at h_u; rw [Real.rpow_zero, mul_one, zero_sub] at h_f
  have hadd := add_le_add (h_f.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hfk1
      (show -(((p : ℝ) + 4) / 2) ≤ -((p : ℝ) + 2) / 2 by linarith)) hK_g_nn))
    (by simpa only [mul_assoc, show (1 : ℝ) - ((p : ℝ) + 4) / 2 = -((p : ℝ) + 2) / 2 by ring]
      using h_u)
  rw [← add_mul] at hadd
  have htri : ‖(f τ).1.coeff k - ((1 + PeriodicBox.freqSq L k : ℝ) : ℂ) * (u τ).1.coeff k‖ ≤
      ‖(f τ).1.coeff k‖ + (1 + PeriodicBox.freqSq L k) * ‖(u τ).1.coeff k‖ :=
    (norm_sub_le _ _).trans_eq
      (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hfk1)])
  refine (mul_le_mul_of_nonneg_left htri (PeriodicBox.normWeight_nonneg L 0 k)).trans ?_
  rw [mul_add]; exact hadd.trans_eq (by ring)

private lemma hasDerivAt_coeff_of_mild {d : ℕ} (ℓ : ℝ) (hℓ : 0 < ℓ) {p : ℕ}
    (hp : (d : ℝ) / 2 < (p : ℝ)) (F : ℝ → ℝ) (hFc : Continuous F) {t₀ T_star : ℝ} (ht₀ : 0 < t₀)
    (ht₀T : t₀ ≤ T_star)
    {u : ℝ → PeriodicBox.realSubmodule (fun j : Fin d ↦ cubeB d ℓ j - cubeA d j) (p : ℝ)}
    (hu_mild : PeriodicBox.IsForwardHeatMild (cubeA d) (cubeB d ℓ) (cubeHab hℓ) hp F hFc 0 T_star u)
    (k : Fin d → ℤ) {τ : ℝ} (hτ : τ ∈ Set.Ioo t₀ T_star) :
    let L : Fin d → ℝ := fun j ↦ cubeB d ℓ j - cubeA d j
    let f : ℝ → PeriodicBox.realSubmodule L 0 :=
      fun σ ↦ PeriodicBox.realComposeReal (cubeA d) (cubeB d ℓ) (cubeHab hℓ) hp F hFc (u σ)
    HasDerivAt (fun x ↦ (u x).1.coeff k)
      ((f τ).1.coeff k - ((1 + PeriodicBox.freqSq L k : ℝ) : ℂ) * (u τ).1.coeff k) τ := by
  let L : Fin d → ℝ := fun j ↦ cubeB d ℓ j - cubeA d j
  let lam : ℝ := 1 + PeriodicBox.freqSq L k
  let f : ℝ → PeriodicBox.realSubmodule L 0 :=
    fun σ ↦ PeriodicBox.realComposeReal (cubeA d) (cubeB d ℓ) (cubeHab hℓ) hp F hFc (u σ)
  have hu_cont := ((PeriodicBox.isForwardHeatMild_def (cubeA d) (cubeB d ℓ) (cubeHab hℓ) hp F hFc
    0 T_star u).1 hu_mild).1
  let φ : ℝ → ℂ := fun σ ↦ (Real.exp (σ * lam) : ℂ) * (f σ).1.coeff k
  have hφ_cont : ContinuousOn φ (Set.Icc t₀ T_star) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_id.mul continuous_const))).continuousOn.mul
      (continuousOn_coeff ((PeriodicBox.continuousOn_realComposeReal hp hFc hu_cont).mono
        (Set.Icc_subset_Icc_left ht₀.le)) k)
  have h_eq : (fun x ↦ (u x).1.coeff k) =ᶠ[𝓝 τ]
      fun x ↦ (Real.exp (-x * lam) : ℂ) * ((Real.exp (t₀ * lam) : ℂ) * (u t₀).1.coeff k +
        ∫ σ in t₀..x, φ σ) := by
    filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with x hx
    have hc_eq := coeff_eq_mild_formula ℓ hℓ hp F hFc hu_mild ⟨ht₀.le, ht₀T⟩
      ⟨(ht₀.trans hx.1).le, hx.2.le⟩ hx.1.le k
    dsimp only at hc_eq; rw [hc_eq]
    have hint_x : IntervalIntegrable φ volume t₀ x := (hφ_cont.mono (by
      rw [uIcc_of_le hx.1.le]; exact Set.Icc_subset_Icc_right hx.2.le)).intervalIntegrable
    conv_rhs => rw [mul_add]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, ← intervalIntegral.integral_const_mul]
    congr 1
    · congr 2; congr 1; dsimp only [lam, L]; ring
    · exact intervalIntegral.integral_congr fun σ _ ↦ by
        dsimp only [φ, lam, L]; rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
        congr 2; congr 1; ring
  have h_int_der : HasDerivAt
      (fun x ↦ (Real.exp (t₀ * lam) : ℂ) * (u t₀).1.coeff k + ∫ σ in t₀..x, φ σ) (φ τ) τ := by
    have hnhds : Set.Icc t₀ T_star ∈ 𝓝 τ := Icc_mem_nhds hτ.1 hτ.2
    have hmeas : StronglyMeasurableAtFilter φ (𝓝 τ) volume := by
      have hs := hφ_cont.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc τ
      rwa [nhdsWithin_eq_nhds.2 hnhds] at hs
    exact (intervalIntegral.integral_hasDerivAt_right ((hφ_cont.mono (by
      rw [uIcc_of_le hτ.1.le]; exact Set.Icc_subset_Icc_right hτ.2.le)).intervalIntegrable)
      hmeas (hφ_cont.continuousAt hnhds)).const_add _
  have hexp_der : HasDerivAt (fun x : ℝ ↦ (Real.exp (-x * lam) : ℂ))
      (((-lam : ℝ) : ℂ) * (Real.exp (-τ * lam) : ℂ)) τ := by
    simpa [Function.comp_def, mul_comm] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ
      (by simpa using (hasDerivAt_neg τ).mul_const lam : HasDerivAt (fun x ↦ -x * lam) (-lam) τ).exp
  refine (hexp_der.mul h_int_der).congr_of_eventuallyEq h_eq |>.congr_deriv ?_
  rw [h_eq.eq_of_nhds]; dsimp only [φ]
  calc (((-lam : ℝ) : ℂ) * (Real.exp (-τ * lam) : ℂ)) *
          ((Real.exp (t₀ * lam) : ℂ) * (u t₀).1.coeff k + ∫ σ in t₀..τ, φ σ) +
        (Real.exp (-τ * lam) : ℂ) * ((Real.exp (τ * lam) : ℂ) * (f τ).1.coeff k) =
      (f τ).1.coeff k * ((Real.exp (-τ * lam) : ℂ) * (Real.exp (τ * lam) : ℂ)) -
        (lam : ℂ) * ((Real.exp (-τ * lam) : ℂ) *
          ((Real.exp (t₀ * lam) : ℂ) * (u t₀).1.coeff k + ∫ σ in t₀..τ, φ σ)) := by
        push_cast; ring
    _ = (f τ).1.coeff k - (lam : ℂ) * _ := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
          Complex.ofReal_one, mul_one]

private lemma hasDerivAt_L2_of_mild_halfGevrey {d : ℕ} (ℓ : ℝ) (hℓ : 0 < ℓ) {p : ℕ}
    (hp : (d : ℝ) / 2 < (p : ℝ)) (c : ℕ → ℝ) (hc : PeriodicBox.IsEntireRealSeries c)
    {T_star M : ℝ}
    {u : ℝ → PeriodicBox.realSubmodule (fun j : Fin d ↦ cubeB d ℓ j - cubeA d j) (p : ℝ)}
    {u₂ : ℝ → PeriodicBox.realSubmodule (fun j : Fin d ↦ cubeB d ℓ j - cubeA d j) 2}
    (hu_mild : PeriodicBox.IsForwardHeatMild (cubeA d) (cubeB d ℓ) (cubeHab hℓ) hp
      (PeriodicBox.entireEval c) (PeriodicBox.continuous_entireEval c hc) 0 T_star u)
    (hu_gev : ∀ t ∈ Set.Icc 0 T_star,
      PeriodicBox.MemGevrey (fun j : Fin d ↦ cubeB d ℓ j - cubeA d j) (p : ℝ) t (1 / 2) (u t).1 ∧
      PeriodicBox.gevreyNorm (fun j : Fin d ↦ cubeB d ℓ j - cubeA d j) (p : ℝ) t (1 / 2)
        (u t).1 ≤ M)
    (hu₂_eq : ∀ t ∈ Set.Ioo 0 T_star,
      PeriodicBox.inclusionReal (fun j : Fin d ↦ cubeB d ℓ j - cubeA d j)
          (by norm_num : (0 : ℝ) ≤ 2) (u₂ t) =
        PeriodicBox.inclusionReal (fun j : Fin d ↦ cubeB d ℓ j - cubeA d j)
          (Nat.cast_nonneg p) (u t))
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T_star) :
    let L : Fin d → ℝ := fun j ↦ cubeB d ℓ j - cubeA d j
    let f : ℝ → PeriodicBox.realSubmodule L 0 :=
      fun τ ↦ PeriodicBox.realComposeReal (cubeA d) (cubeB d ℓ) (cubeHab hℓ) hp
        (PeriodicBox.entireEval c) (PeriodicBox.continuous_entireEval c hc) (u τ)
    let ι20 := PeriodicBox.inclusionReal L (by norm_num : (0 : ℝ) ≤ 2)
    HasDerivAt (fun τ ↦ PeriodicBox.inclusionReal L (Nat.cast_nonneg p) (u τ))
      (f t - (ι20 (u₂ t) + negLaplacianReal0 L (u₂ t))) t := by
  let L : Fin d → ℝ := fun j ↦ cubeB d ℓ j - cubeA d j
  let F := PeriodicBox.entireEval c; let hFc := PeriodicBox.continuous_entireEval c hc
  let f : ℝ → PeriodicBox.realSubmodule L 0 :=
    fun τ ↦ PeriodicBox.realComposeReal (cubeA d) (cubeB d ℓ) (cubeHab hℓ) hp F hFc (u τ)
  let ι20 := PeriodicBox.inclusionReal L (by norm_num : (0 : ℝ) ≤ 2)
  let u't : PeriodicBox.realSubmodule L 0 := f t - (ι20 (u₂ t) + negLaplacianReal0 L (u₂ t))
  let t₀ : ℝ := t / 2; have ht₀ : 0 < t₀ := half_pos ht.1
  have ht₀_lt : t₀ < t := half_lt_self ht.1; have ht₀T : t₀ ≤ T_star := (ht₀_lt.trans ht.2).le
  obtain ⟨B, _, hpt_bd⟩ := mild_halfGevrey_coeff_bound ℓ hℓ hp c hc ht₀ ht₀T hu_gev
  let bound : (Fin d → ℤ) → ℝ := fun k ↦
    4 * B ^ 2 * (1 + PeriodicBox.freqSq L k) ^ (-((p : ℝ) + 2))
  have hbound : Summable bound :=
    (PeriodicBox.summable_inv_one_add_freqSq_rpow L
      (by linarith : (d : ℝ) / 2 < (p : ℝ) + 2)).mul_left (4 * B ^ 2)
  have hu't_coeff : ∀ k : Fin d → ℤ, (u't).1.coeff k =
      (f t).1.coeff k - ((1 + PeriodicBox.freqSq L k : ℝ) : ℂ) * (u t).1.coeff k := fun k ↦ by
    have hu2k : (u₂ t).1.coeff k = (u t).1.coeff k := by
      simpa using congrArg (fun z : PeriodicBox.realSubmodule L 0 ↦ z.1.coeff k) (hu₂_eq t ht)
    dsimp only [u't, ι20]
    simp only [Submodule.coe_sub, Submodule.coe_add, PeriodicBox.sub_coeff, PeriodicBox.add_coeff,
      PeriodicBox.coe_inclusionReal, PeriodicBox.inclusion_coeff, negLaplacianReal0_coeff, hu2k]
    push_cast; ring
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_subtype_rng]
  refine PeriodicBox.tendsto_of_tendsto_coeff hbound (fun k ↦ ?_) ?_
  · rw [hu't_coeff k]
    refine (hasDerivAt_iff_tendsto_slope_zero.1
      (hasDerivAt_coeff_of_mild ℓ hℓ hp F hFc ht₀ ht₀T hu_mild k ⟨ht₀_lt, ht.2⟩)).congr fun h ↦ ?_
    rw [SetLike.val_smul, PeriodicBox.real_smul_coeff, Submodule.coe_sub, PeriodicBox.sub_coeff,
      PeriodicBox.coe_inclusionReal, PeriodicBox.coe_inclusionReal,
      PeriodicBox.inclusion_coeff, PeriodicBox.inclusion_coeff, Complex.real_smul]
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ)
        (lt_min (sub_pos.2 ht₀_lt) (sub_pos.2 ht.2)))] with h hh0 hball k
    have hhδ : |h| < min (t - t₀) (T_star - t) := by simpa [Real.dist_eq] using hball
    have h_sub : Set.uIcc t (t + h) ⊆ Set.Ioo t₀ T_star := fun τ hτ ↦ by
      rcases Set.mem_uIcc.1 hτ with ⟨_, _⟩ | ⟨_, _⟩ <;>
        exact ⟨by linarith [ht₀_lt, (abs_lt.1 hhδ).1, min_le_left (t - t₀) (T_star - t)],
          by linarith [ht.2, (abs_lt.1 hhδ).2, min_le_right (t - t₀) (T_star - t)]⟩
    have hmvt := (convex_uIcc t (t + h)).norm_image_sub_le_of_norm_deriv_le
      (fun τ hτ ↦ (hasDerivAt_coeff_of_mild ℓ hℓ hp F hFc ht₀ ht₀T hu_mild k
        (h_sub hτ)).differentiableAt)
      (fun τ hτ ↦ by
        rw [(hasDerivAt_coeff_of_mild ℓ hℓ hp F hFc ht₀ ht₀T hu_mild k (h_sub hτ)).deriv]
        have hb := hpt_bd k τ ⟨(h_sub hτ).1.le, (h_sub hτ).2.le⟩
        rwa [← le_div_iff₀' (PeriodicBox.normWeight_pos L 0 k)] at hb)
      Set.left_mem_uIcc Set.right_mem_uIcc
    rw [add_sub_cancel_left] at hmvt
    have h1 : PeriodicBox.normWeight L 0 k *
        ‖(h⁻¹ • (PeriodicBox.inclusionReal L (Nat.cast_nonneg p) (u (t + h)) -
            PeriodicBox.inclusionReal L (Nat.cast_nonneg p) (u t))).1.coeff k‖ ≤
        B * (1 + PeriodicBox.freqSq L k) ^ (-((p : ℝ) + 2) / 2) := by
      simp only [SetLike.val_smul, PeriodicBox.real_smul_coeff, Submodule.coe_sub,
        PeriodicBox.sub_coeff, PeriodicBox.coe_inclusionReal, PeriodicBox.inclusion_coeff,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
      calc PeriodicBox.normWeight L 0 k * (|h|⁻¹ * ‖(u (t + h)).1.coeff k - (u t).1.coeff k‖) ≤
            PeriodicBox.normWeight L 0 k * (|h|⁻¹ * ((B *
              (1 + PeriodicBox.freqSq L k) ^ (-((p : ℝ) + 2) / 2) /
              PeriodicBox.normWeight L 0 k) * |h|)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmvt (inv_nonneg.2 (abs_nonneg h)))
              (PeriodicBox.normWeight_nonneg L 0 k)
        _ = _ := by field_simp [abs_ne_zero.mpr hh0, (PeriodicBox.normWeight_pos L 0 k).ne']
    have hdiff : PeriodicBox.normWeight L 0 k *
        ‖((h⁻¹ • (PeriodicBox.inclusionReal L (Nat.cast_nonneg p) (u (t + h)) -
            PeriodicBox.inclusionReal L (Nat.cast_nonneg p) (u t)) :
            PeriodicBox.realSubmodule L 0) : PeriodicBox.PeriodicBoxSobolev L 0).coeff k -
          (u't : PeriodicBox.PeriodicBoxSobolev L 0).coeff k‖ ≤
        2 * B * (1 + PeriodicBox.freqSq L k) ^ (-((p : ℝ) + 2) / 2) :=
      (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (PeriodicBox.normWeight_nonneg L 0 k)).trans
        (by have h2 := hpt_bd k t ⟨ht₀_lt.le, ht.2.le⟩; rw [← hu't_coeff k] at h2
            rw [mul_add]; linarith)
    refine (pow_le_pow_left₀ (mul_nonneg (PeriodicBox.normWeight_nonneg L 0 k) (norm_nonneg _))
      hdiff 2).trans_eq ?_
    have hfk_nn : 0 ≤ 1 + PeriodicBox.freqSq L k :=
      zero_le_one.trans (le_add_of_nonneg_right (PeriodicBox.freqSq_nonneg L k))
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((1 + PeriodicBox.freqSq L k) ^ _) 2,
      ← Real.rpow_mul hfk_nn]
    congr 1
    · ring
    · congr 2; ring

private lemma intervalIntegral_sq_mul_le {a b : ℝ} (hab : a ≤ b) {φ ψ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc a b)) (hψ : ContinuousOn ψ (Set.Icc a b)) :
    (∫ τ in a..b, φ τ * ψ τ) ^ 2 ≤ (∫ τ in a..b, φ τ ^ 2) * (∫ τ in a..b, ψ τ ^ 2) := by
  let A : ℝ := ∫ τ in a..b, φ τ ^ 2; let B : ℝ := ∫ τ in a..b, φ τ * ψ τ
  let C : ℝ := ∫ τ in a..b, ψ τ ^ 2
  have hI_φ2 : IntervalIntegrable (fun τ ↦ φ τ ^ 2) volume a b :=
    (((continuous_pow 2).comp_continuousOn hφ).mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hI_φψ : IntervalIntegrable (fun τ ↦ φ τ * ψ τ) volume a b :=
    ((hφ.mul hψ).mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hI_ψ2 : IntervalIntegrable (fun τ ↦ ψ τ ^ 2) volume a b :=
    (((continuous_pow 2).comp_continuousOn hψ).mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hquad (r : ℝ) : 0 ≤ r ^ 2 * A - 2 * r * B + C := by
    have hnonneg : 0 ≤ ∫ τ in a..b, (r * φ τ - ψ τ) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun τ _ ↦ sq_nonneg _
    rw [show (fun τ ↦ (r * φ τ - ψ τ) ^ 2) = fun τ ↦ r ^ 2 * (φ τ ^ 2) - 2 * r * (φ τ * ψ τ) +
          ψ τ ^ 2 from funext fun τ ↦ by ring,
        intervalIntegral.integral_add ((hI_φ2.const_mul _).sub (hI_φψ.const_mul _)) hI_ψ2,
        intervalIntegral.integral_sub (hI_φ2.const_mul _) (hI_φψ.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnonneg
    exact hnonneg
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab fun τ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA with hA0 | hA_pos
  · have hB0 : B = 0 := by
      by_contra hB; have hq := hquad ((C + 1) / (2 * B))
      rw [← hA0, mul_zero, zero_sub] at hq
      have hsimp : -(2 * ((C + 1) / (2 * B)) * B) + C = -1 := by field_simp [hB]; ring
      linarith
    dsimp only [A, B] at hA0 hB0; rw [hB0, ← hA0]; norm_num
  · have hq := hquad (B / A)
    have hsimp : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
      field_simp [hA_pos.ne']; ring
    rw [hsimp, sub_nonneg, div_le_iff₀ hA_pos] at hq; linarith

private lemma intervalIntegral_exp_neg_mul_le {c a b : ℝ} (hc : 0 < c) :
    ∫ t in a..b, Real.exp (-c * (t - a)) ≤ c⁻¹ := by
  have hder : ∀ t ∈ uIcc a b,
      HasDerivAt (fun x : ℝ ↦ -c⁻¹ * Real.exp (-c * (x - a))) (Real.exp (-c * (t - a))) t :=
    fun t _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ -c * (x - a)) (-c) t := by
        simpa using ((hasDerivAt_id t).sub_const a).const_mul (-c)
      refine (hlin.exp.const_mul (-c⁻¹)).congr_deriv ?_; field_simp [hc.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-c * (t - a))).intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_neg_eq_add]
  linarith [mul_pos (inv_pos.2 hc) (Real.exp_pos (-c * (b - a)))]

private lemma intervalIntegral_exp_conv_sq_le {T lam : ℝ} (hT : 0 ≤ T) (hlam : 0 < lam)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 T)) :
    let K : ℝ → ℝ → ℝ := fun t τ ↦ if τ ≤ t then lam * Real.exp (-lam * (t - τ)) * h τ ^ 2 else 0
    IntervalIntegrable (fun t ↦ ∫ τ in (0 : ℝ)..T, K t τ) volume 0 T ∧
      (∀ t ∈ Set.Icc 0 T,
        ∫ τ in (0 : ℝ)..T, K t τ = lam * ∫ τ in (0 : ℝ)..t, Real.exp (-lam * (t - τ)) * h τ ^ 2) ∧
      ∫ t in (0 : ℝ)..T, (lam * ∫ τ in (0 : ℝ)..t, Real.exp (-lam * (t - τ)) * h τ ^ 2) ≤
        ∫ τ in (0 : ℝ)..T, h τ ^ 2 := by
  let K : ℝ → ℝ → ℝ := fun t τ ↦ if τ ≤ t then lam * Real.exp (-lam * (t - τ)) * h τ ^ 2 else 0
  have hh2 : ContinuousOn (fun τ ↦ h τ ^ 2) (Set.Icc 0 T) :=
    (continuous_pow 2).comp_continuousOn hh
  have hK_int : IntegrableOn K.uncurry (uIoc 0 T ×ˢ uIoc 0 T) volume := by
    rw [uIoc_of_le hT]; obtain ⟨C_h, hC_h⟩ := isCompact_Icc.exists_bound_of_continuousOn hh2
    have hK_meas : AEStronglyMeasurable K.uncurry (volume.restrict (Ioc 0 T ×ˢ Ioc 0 T)) := by
      have hcont_on : ContinuousOn (fun p : ℝ × ℝ ↦
          lam * Real.exp (-lam * (p.1 - p.2)) * h p.2 ^ 2) (Ioc 0 T ×ˢ Ioc 0 T) :=
        ((continuousOn_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_fst.sub continuous_snd))).continuousOn).mul
          (hh2.comp continuous_snd.continuousOn fun p hp ↦ Ioc_subset_Icc_self hp.2))
      have h_eq : K.uncurry = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator
          (fun p : ℝ × ℝ ↦ lam * Real.exp (-lam * (p.1 - p.2)) * h p.2 ^ 2) := by
        ext p; dsimp only [Function.uncurry]; simp [K, Set.indicator]
      rw [h_eq]
      exact (hcont_on.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc)).indicator
        (isClosed_le continuous_snd continuous_fst).measurableSet
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T ×ˢ Ioc (0 : ℝ) T)) := ⟨by
      rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc,
        sub_zero]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound hK_meas (lam * max C_h 0 + 1) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    dsimp only [Function.uncurry, K]; split_ifs with hp21
    · have hexp : Real.exp (-lam * (p.1 - p.2)) ≤ 1 := Real.exp_le_one_iff.2
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hlam.le) (sub_nonneg.2 hp21))
      have hh_bd : h p.2 ^ 2 ≤ max C_h 0 :=
        le_trans (le_abs_self _) ((hC_h p.2 (Ioc_subset_Icc_self hp.2)).trans (le_max_left _ _))
      rw [Real.norm_of_nonneg (by positivity)]
      calc lam * Real.exp (-lam * (p.1 - p.2)) * h p.2 ^ 2 ≤ lam * 1 * max C_h 0 := by gcongr
        _ ≤ lam * max C_h 0 + 1 := by linarith
    · rw [norm_zero]; positivity
  have hK_left : ∀ t ∈ Set.Icc 0 T,
      ∫ τ in (0 : ℝ)..T, K t τ = lam * ∫ τ in (0 : ℝ)..t, Real.exp (-lam * (t - τ)) * h τ ^ 2 :=
    fun t ht ↦ by
      rw [intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le ht.1, show K t = (Set.Iic t).indicator
          (fun τ ↦ lam * Real.exp (-lam * (t - τ)) * h τ ^ 2) from by
            ext τ; simp [K, Set.indicator],
        setIntegral_indicator measurableSet_Iic,
        show Set.Ioc 0 T ∩ Set.Iic t = Set.Ioc 0 t from by
          ext τ; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
          exact ⟨fun ⟨⟨h0, _⟩, ht'⟩ ↦ ⟨h0, ht'⟩, fun ⟨h0, ht'⟩ ↦ ⟨⟨h0, ht'.trans ht.2⟩, ht'⟩⟩]
      exact setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ by ring
  have hK_right : ∀ τ ∈ Set.Icc 0 T, ∫ t in (0 : ℝ)..T, K t τ ≤ h τ ^ 2 := fun τ hτ ↦ by
    rw [intervalIntegral.integral_of_le hT, show (fun t ↦ K t τ) = (Set.Ici τ).indicator
        (fun t ↦ lam * Real.exp (-lam * (t - τ)) * h τ ^ 2) from by
          ext t; simp [K, Set.indicator],
      setIntegral_indicator measurableSet_Ici]
    have hae : (Set.Ioc 0 T ∩ Set.Ici τ : Set ℝ) =ᵐ[volume] Set.Ioc τ T := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨measure_mono_null (fun t ⟨⟨⟨_, h2⟩, h3⟩, h4⟩ ↦ ?_) (measure_singleton τ),
        measure_mono_null (fun t ⟨h1, h2⟩ ↦ False.elim (h2 ⟨⟨hτ.1.trans_lt h1.1, h1.2⟩, h1.1.le⟩))
          measure_empty⟩
      by_contra hne; exact h4 ⟨lt_of_le_of_ne h3 (Ne.symm hne), h2⟩
    rw [setIntegral_congr_set hae, ← intervalIntegral.integral_of_le hτ.2,
      show ∫ t in τ..T, lam * Real.exp (-lam * (t - τ)) * h τ ^ 2 =
        (lam * h τ ^ 2) * ∫ t in τ..T, Real.exp (-lam * (t - τ)) from by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring]
    calc (lam * h τ ^ 2) * ∫ t in τ..T, Real.exp (-lam * (t - τ)) ≤ (lam * h τ ^ 2) * lam⁻¹ :=
          mul_le_mul_of_nonneg_left (intervalIntegral_exp_neg_mul_le hlam) (by positivity)
      _ = h τ ^ 2 := by field_simp [hlam.ne']
  have hK_prod : Integrable K.uncurry
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod, ← IntegrableOn, ← uIoc_of_le hT]
  have hint_K_left : IntervalIntegrable (fun t ↦ ∫ τ in (0 : ℝ)..T, K t τ) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT,
      show (fun t ↦ ∫ τ in (0 : ℝ)..T, K t τ) = fun t ↦ ∫ τ in Ioc 0 T, K t τ from
        funext fun t ↦ intervalIntegral.integral_of_le hT]
    exact hK_prod.integral_prod_left
  have hint_K_right : IntervalIntegrable (fun τ ↦ ∫ t in (0 : ℝ)..T, K t τ) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT,
      show (fun τ ↦ ∫ t in (0 : ℝ)..T, K t τ) = fun τ ↦ ∫ t in Ioc 0 T, K t τ from
        funext fun τ ↦ intervalIntegral.integral_of_le hT]
    exact hK_prod.integral_prod_right
  refine ⟨hint_K_left, hK_left, ?_⟩
  rw [show ∫ t in (0 : ℝ)..T, lam * ∫ τ in (0 : ℝ)..t, Real.exp (-lam * (t - τ)) * h τ ^ 2 =
        ∫ t in (0 : ℝ)..T, ∫ τ in (0 : ℝ)..T, K t τ from
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hT] at ht; exact (hK_left t ht).symm,
    intervalIntegral_intervalIntegral_swap hK_int]
  exact intervalIntegral.integral_mono_on hT hint_K_right
    ((hh2.mono (by rw [uIcc_of_le hT])).intervalIntegrable) hK_right

private lemma fourierMode_L2_H2_bound {d : ℕ} (ℓ : ℝ) (hℓ : 0 < ℓ) {p : ℕ}
    (hp : (d : ℝ) / 2 < (p : ℝ)) (F : ℝ → ℝ) (hFc : Continuous F) {T : ℝ} (hT : 0 ≤ T)
    (g₀ : PeriodicBox.realSubmodule (fun j : Fin d ↦ cubeB d ℓ j - cubeA d j) (p : ℝ))
    {u : ℝ → PeriodicBox.realSubmodule (fun j : Fin d ↦ cubeB d ℓ j - cubeA d j) (p : ℝ)}
    (hu0 : u 0 = g₀)
    (hu_mild : PeriodicBox.IsForwardHeatMild (cubeA d) (cubeB d ℓ) (cubeHab hℓ) hp F hFc 0 T u)
    (k : Fin d → ℤ) :
    let L : Fin d → ℝ := fun j ↦ cubeB d ℓ j - cubeA d j
    let lam : ℝ := 1 + PeriodicBox.freqSq L k
    let f : ℝ → PeriodicBox.realSubmodule L 0 :=
      fun τ ↦ PeriodicBox.realComposeReal (cubeA d) (cubeB d ℓ) (cubeHab hℓ) hp F hFc (u τ)
    ∫ t in (0 : ℝ)..T, PeriodicBox.boxVol L * lam ^ 2 * ‖(u t).1.coeff k‖ ^ 2 ≤
      PeriodicBox.boxVol L * lam * ‖g₀.1.coeff k‖ ^ 2 +
        2 * ∫ τ in (0 : ℝ)..T, PeriodicBox.boxVol L * ‖(f τ).1.coeff k‖ ^ 2 := by
  let L : Fin d → ℝ := fun j ↦ cubeB d ℓ j - cubeA d j
  let lam : ℝ := 1 + PeriodicBox.freqSq L k
  have hlam_pos : 0 < lam :=
    zero_lt_one.trans_le (le_add_of_nonneg_right (PeriodicBox.freqSq_nonneg L k))
  let f : ℝ → PeriodicBox.realSubmodule L 0 :=
    fun τ ↦ PeriodicBox.realComposeReal (cubeA d) (cubeB d ℓ) (cubeHab hℓ) hp F hFc (u τ)
  have hu_cont := ((PeriodicBox.isForwardHeatMild_def (cubeA d) (cubeB d ℓ) (cubeHab hℓ) hp F hFc
    0 T u).1 hu_mild).1
  have hfk_norm : ContinuousOn (fun τ ↦ ‖(f τ).1.coeff k‖) (Set.Icc 0 T) :=
    continuous_norm.comp_continuousOn
      (continuousOn_coeff (PeriodicBox.continuousOn_realComposeReal hp hFc hu_cont) k)
  have hpt_le : ∀ t ∈ Set.Icc 0 T, lam ^ 2 * ‖(u t).1.coeff k‖ ^ 2 ≤
      2 * (lam ^ 2 * Real.exp (-2 * lam * t) * ‖g₀.1.coeff k‖ ^ 2) +
        2 * (lam * ∫ τ in (0 : ℝ)..t, Real.exp (-lam * (t - τ)) * ‖(f τ).1.coeff k‖ ^ 2) :=
    fun t ht ↦ by
      have hc := coeff_eq_mild_formula ℓ hℓ hp F hFc hu_mild ⟨le_rfl, hT⟩ ht ht.1 k
      dsimp only at hc; rw [sub_zero, hu0] at hc; rw [hc]
      let a₀ := (Real.exp (-t * lam) : ℂ) * g₀.1.coeff k
      let b₀ := ∫ τ in (0 : ℝ)..t, (Real.exp (-(t - τ) * lam) : ℂ) * (f τ).1.coeff k
      have hsq2 : ‖a₀ + b₀‖ ^ 2 ≤ 2 * ‖a₀‖ ^ 2 + 2 * ‖b₀‖ ^ 2 := by
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a₀ b₀) 2, sq_nonneg (‖a₀‖ - ‖b₀‖)]
      have hterm1 : ‖a₀‖ ^ 2 = Real.exp (-2 * lam * t) * ‖g₀.1.coeff k‖ ^ 2 := by
        dsimp only [a₀]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
          ← Real.exp_nat_mul]; congr 1; ring_nf
      have hcs : lam ^ 2 * ‖b₀‖ ^ 2 ≤
          lam * ∫ τ in (0 : ℝ)..t, Real.exp (-lam * (t - τ)) * ‖(f τ).1.coeff k‖ ^ 2 := by
        have hnorm_int : ‖b₀‖ ≤
            ∫ τ in (0 : ℝ)..t, Real.exp (-lam * (t - τ)) * ‖(f τ).1.coeff k‖ :=
          (intervalIntegral.norm_integral_le_integral_norm ht.1).trans_eq
            (intervalIntegral.integral_congr fun τ _ ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; ring_nf)
        let φ : ℝ → ℝ := fun τ ↦ Real.exp (-lam * (t - τ) / 2)
        let ψ : ℝ → ℝ := fun τ ↦ Real.exp (-lam * (t - τ) / 2) * ‖(f τ).1.coeff k‖
        have hcs_ab : (∫ τ in (0 : ℝ)..t, φ τ * ψ τ) ^ 2 ≤
            (∫ τ in (0 : ℝ)..t, φ τ ^ 2) * (∫ τ in (0 : ℝ)..t, ψ τ ^ 2) :=
          intervalIntegral_sq_mul_le ht.1 (by fun_prop : Continuous φ).continuousOn
            ((by fun_prop : Continuous fun τ ↦ Real.exp (-lam * (t - τ) / 2)).continuousOn.mul
              (hfk_norm.mono (Set.Icc_subset_Icc_right ht.2)))
        rw [show (fun τ ↦ φ τ * ψ τ) = fun τ ↦ Real.exp (-lam * (t - τ)) * ‖(f τ).1.coeff k‖
              from funext fun τ ↦ by dsimp [φ, ψ]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring,
          show (fun τ ↦ φ τ ^ 2) = fun τ ↦ Real.exp (-lam * (t - τ)) from funext fun τ ↦ by
            dsimp [φ]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring,
          show (fun τ ↦ ψ τ ^ 2) = fun τ ↦ Real.exp (-lam * (t - τ)) * ‖(f τ).1.coeff k‖ ^ 2
            from funext fun τ ↦ by
              dsimp [ψ]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring]
          at hcs_ab
        have hker_le : ∫ τ in (0 : ℝ)..t, Real.exp (-lam * (t - τ)) ≤ lam⁻¹ := by
          have hcov := intervalIntegral.integral_comp_sub_left
            (f := fun s : ℝ ↦ Real.exp (-lam * s)) (a := (0 : ℝ)) (b := t) t
          simp only [sub_self, sub_zero] at hcov; rw [hcov]
          simpa only [sub_zero] using intervalIntegral_exp_neg_mul_le (a := 0) (b := t) hlam_pos
        have hrhs_nn : 0 ≤ ∫ τ in (0 : ℝ)..t, Real.exp (-lam * (t - τ)) * ‖(f τ).1.coeff k‖ ^ 2 :=
          intervalIntegral.integral_nonneg ht.1 fun τ _ ↦ by positivity
        calc lam ^ 2 * ‖b₀‖ ^ 2 ≤ lam ^ 2 * ((∫ τ in (0 : ℝ)..t, Real.exp (-lam * (t - τ))) *
                ∫ τ in (0 : ℝ)..t, Real.exp (-lam * (t - τ)) * ‖(f τ).1.coeff k‖ ^ 2) :=
              mul_le_mul_of_nonneg_left
                ((pow_le_pow_left₀ (norm_nonneg _) hnorm_int 2).trans hcs_ab) (sq_nonneg _)
          _ ≤ lam ^ 2 * (lam⁻¹ *
                ∫ τ in (0 : ℝ)..t, Real.exp (-lam * (t - τ)) * ‖(f τ).1.coeff k‖ ^ 2) := by gcongr
          _ = _ := by field_simp [hlam_pos.ne']
      calc lam ^ 2 * ‖a₀ + b₀‖ ^ 2 ≤
            lam ^ 2 * (2 * (Real.exp (-2 * lam * t) * ‖g₀.1.coeff k‖ ^ 2) + 2 * ‖b₀‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hterm1 ▸ hsq2) (sq_nonneg _)
        _ = 2 * (lam ^ 2 * Real.exp (-2 * lam * t) * ‖g₀.1.coeff k‖ ^ 2) +
              2 * (lam ^ 2 * ‖b₀‖ ^ 2) := by ring
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hcs (by positivity))
  have hhom_le : ∫ t in (0 : ℝ)..T, 2 * (lam ^ 2 * Real.exp (-2 * lam * t) * ‖g₀.1.coeff k‖ ^ 2) ≤
      lam * ‖g₀.1.coeff k‖ ^ 2 := by
    rw [show (fun t : ℝ ↦ 2 * (lam ^ 2 * Real.exp (-2 * lam * t) * ‖g₀.1.coeff k‖ ^ 2)) =
        fun t : ℝ ↦ (2 * lam ^ 2 * ‖g₀.1.coeff k‖ ^ 2) * Real.exp (-(2 * lam) * (t - 0)) from
        funext fun t ↦ by rw [show -(2 * lam) * (t - 0) = -2 * lam * t by ring]; ring,
      intervalIntegral.integral_const_mul]
    calc (2 * lam ^ 2 * ‖g₀.1.coeff k‖ ^ 2) * ∫ t in (0 : ℝ)..T, Real.exp (-(2 * lam) * (t - 0)) ≤
          (2 * lam ^ 2 * ‖g₀.1.coeff k‖ ^ 2) * (2 * lam)⁻¹ :=
        mul_le_mul_of_nonneg_left (intervalIntegral_exp_neg_mul_le (mul_pos two_pos hlam_pos))
          (by positivity)
      _ = lam * ‖g₀.1.coeff k‖ ^ 2 := by field_simp [hlam_pos.ne']
  obtain ⟨hint_K, hK_eq, hK_le⟩ := intervalIntegral_exp_conv_sq_le hT hlam_pos hfk_norm
  have hmain : ∫ t in (0 : ℝ)..T, lam ^ 2 * ‖(u t).1.coeff k‖ ^ 2 ≤
      lam * ‖g₀.1.coeff k‖ ^ 2 + 2 * ∫ τ in (0 : ℝ)..T, ‖(f τ).1.coeff k‖ ^ 2 := by
    have hmono := intervalIntegral.integral_mono_on hT
      (((continuousOn_const.mul ((continuous_pow 2).comp_continuousOn
        (continuous_norm.comp_continuousOn (continuousOn_coeff hu_cont k)))).mono
        (by rw [uIcc_of_le hT])).intervalIntegrable)
      ((by fun_prop : Continuous _).intervalIntegrable 0 T |>.add
        ((hint_K.const_mul 2).congr fun t ht ↦ by
          rw [uIoc_of_le hT] at ht; simp only [hK_eq t ⟨ht.1.le, ht.2⟩])) hpt_le
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 T)
      ((hint_K.const_mul 2).congr fun t ht ↦ by
        rw [uIoc_of_le hT] at ht; simp only [hK_eq t ⟨ht.1.le, ht.2⟩])] at hmono
    have h2 : ∫ t in (0 : ℝ)..T, 2 * (lam * ∫ τ in (0 : ℝ)..t,
        Real.exp (-lam * (t - τ)) * ‖(f τ).1.coeff k‖ ^ 2) ≤
        2 * ∫ τ in (0 : ℝ)..T, ‖(f τ).1.coeff k‖ ^ 2 := by
      rw [intervalIntegral.integral_const_mul]; exact mul_le_mul_of_nonneg_left hK_le zero_le_two
    exact hmono.trans (add_le_add hhom_le h2)
  have hmul_V := mul_le_mul_of_nonneg_left hmain (PeriodicBox.boxVol_pos L).le
  have hL : ∫ t in (0 : ℝ)..T, PeriodicBox.boxVol L * lam ^ 2 * ‖(u t).1.coeff k‖ ^ 2 =
      PeriodicBox.boxVol L * ∫ t in (0 : ℝ)..T, lam ^ 2 * ‖(u t).1.coeff k‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
  have hR : PeriodicBox.boxVol L * (lam * ‖g₀.1.coeff k‖ ^ 2 +
        2 * ∫ τ in (0 : ℝ)..T, ‖(f τ).1.coeff k‖ ^ 2) =
      PeriodicBox.boxVol L * lam * ‖g₀.1.coeff k‖ ^ 2 +
        2 * ∫ τ in (0 : ℝ)..T, PeriodicBox.boxVol L * ‖(f τ).1.coeff k‖ ^ 2 := by
    rw [mul_add, mul_left_comm (PeriodicBox.boxVol L) 2, intervalIntegral.integral_const_mul]; ring
  dsimp only [L, lam, f] at hL hR hmul_V ⊢; rw [← hL, hR] at hmul_V; exact hmul_V

private lemma integrableOn_H2_of_mild {d : ℕ} (hd : 1 ≤ d) (ℓ : ℝ) (hℓ : 0 < ℓ) {p : ℕ}
    (hp : (d : ℝ) / 2 < (p : ℝ)) (F : ℝ → ℝ) (hFc : Continuous F) {T : ℝ} (hT : 0 < T)
    (g₀ : PeriodicBox.realSubmodule (fun j : Fin d ↦ cubeB d ℓ j - cubeA d j) (p : ℝ))
    {u : ℝ → PeriodicBox.realSubmodule (fun j : Fin d ↦ cubeB d ℓ j - cubeA d j) (p : ℝ)}
    {u₂ : ℝ → PeriodicBox.realSubmodule (fun j : Fin d ↦ cubeB d ℓ j - cubeA d j) 2}
    (hu0 : u 0 = g₀)
    (hu_mild : PeriodicBox.IsForwardHeatMild (cubeA d) (cubeB d ℓ) (cubeHab hℓ) hp F hFc 0 T u)
    (hu₂_eq : ∀ t ∈ Set.Ioo 0 T,
      PeriodicBox.inclusionReal (fun j : Fin d ↦ cubeB d ℓ j - cubeA d j)
          (by norm_num : (0 : ℝ) ≤ 2) (u₂ t) =
        PeriodicBox.inclusionReal (fun j : Fin d ↦ cubeB d ℓ j - cubeA d j)
          (Nat.cast_nonneg p) (u t)) :
    IntegrableOn (fun t ↦ ‖u₂ t‖ ^ 2) (Set.Ioo 0 T) volume := by
  let L : Fin d → ℝ := fun j ↦ cubeB d ℓ j - cubeA d j
  have hp_ge_one : (1 : ℝ) ≤ (p : ℝ) := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
    have hp_gt : (1 : ℝ) / 2 < (p : ℝ) := lt_of_le_of_lt (by linarith) hp
    have hp_nat : 1 ≤ p := by
      by_contra h0; have hpn : p = 0 := Nat.eq_zero_of_not_pos (by omega)
      subst hpn; norm_num at hp_gt
    exact Nat.one_le_cast.2 hp_nat
  have hu_cont := ((PeriodicBox.isForwardHeatMild_def (cubeA d) (cubeB d ℓ) (cubeHab hℓ) hp F hFc
    0 T u).1 hu_mild).1
  let f : ℝ → PeriodicBox.realSubmodule L 0 :=
    fun τ ↦ PeriodicBox.realComposeReal (cubeA d) (cubeB d ℓ) (cubeHab hℓ) hp F hFc (u τ)
  have hf_cont : ContinuousOn f (Set.Icc 0 T) :=
    PeriodicBox.continuousOn_realComposeReal hp hFc hu_cont
  let μ : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  let φ : (Fin d → ℤ) → ℝ → ℝ≥0∞ := fun k t ↦
    ENNReal.ofReal (PeriodicBox.boxVol L * (1 + PeriodicBox.freqSq L k) ^ 2 * ‖(u t).1.coeff k‖ ^ 2)
  have hφ_meas : ∀ k : Fin d → ℤ, AEMeasurable (φ k) μ := fun k ↦
    (ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_const.mul
      ((continuous_pow 2).comp_continuousOn (continuous_norm.comp_continuousOn
        (continuousOn_coeff (hu_cont.mono Set.Ioo_subset_Icc_self) k))))).aemeasurable
      measurableSet_Ioo
  have hφ_sum : ∀ t ∈ Set.Ioo 0 T,
      ENNReal.ofReal (‖u₂ t‖ ^ 2) = ∑' k : Fin d → ℤ, φ k t := fun t ht ↦ by
    have hhas := PeriodicBox.hasSum_norm_sq (u₂ t).1
    rw [show (fun k ↦ PeriodicBox.boxVol L * (1 + PeriodicBox.freqSq L k) ^ (2 : ℝ) *
          ‖(u₂ t).1.coeff k‖ ^ 2) =
        fun k ↦ PeriodicBox.boxVol L * (1 + PeriodicBox.freqSq L k) ^ 2 * ‖(u t).1.coeff k‖ ^ 2
        from funext fun k ↦ by
          have hc : (u₂ t).1.coeff k = (u t).1.coeff k := by
            simpa using congrArg (fun z : PeriodicBox.realSubmodule L 0 ↦ z.1.coeff k) (hu₂_eq t ht)
          rw [hc]; norm_cast] at hhas
    change ENNReal.ofReal (‖(u₂ t).1‖ ^ 2) = _
    rw [← hhas.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg
      (mul_nonneg (PeriodicBox.boxVol_pos L).le (sq_nonneg _)) (sq_nonneg _)) hhas.summable]
  have hnorm_meas : AEStronglyMeasurable (fun t ↦ ‖u₂ t‖ ^ 2) μ :=
    aestronglyMeasurable_norm_sq_of_coeff fun k ↦ ⟨fun t ↦ (u t).1.coeff k,
      continuousOn_coeff (hu_cont.mono Set.Ioo_subset_Icc_self) k, fun t ht ↦ by
        simpa using congrArg (fun z : PeriodicBox.realSubmodule L 0 ↦ z.1.coeff k) (hu₂_eq t ht)⟩
  obtain ⟨C_f, hC_f⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  let M_f : ℝ := max C_f 0
  have hsum_bd : ∀ F_fin : Finset (Fin d → ℤ),
      ∑ k ∈ F_fin, ∫⁻ t, φ k t ∂μ ≤ ENNReal.ofReal (‖g₀‖ ^ 2 + 2 * T * M_f ^ 2) := fun F_fin ↦ by
    have hterm_eq : ∀ k : Fin d → ℤ, ∫⁻ t, φ k t ∂μ = ENNReal.ofReal (∫ t in (0 : ℝ)..T,
        PeriodicBox.boxVol L * (1 + PeriodicBox.freqSq L k) ^ 2 * ‖(u t).1.coeff k‖ ^ 2) :=
      fun k ↦ by
        have hg_int : IntegrableOn (fun t ↦ PeriodicBox.boxVol L *
            (1 + PeriodicBox.freqSq L k) ^ 2 * ‖(u t).1.coeff k‖ ^ 2) (Set.Ioo 0 T) volume :=
          (continuousOn_const.mul ((continuous_pow 2).comp_continuousOn
            (continuous_norm.comp_continuousOn
              (continuousOn_coeff hu_cont k)))).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
        rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ fun _ ↦ mul_nonneg
          (mul_nonneg (PeriodicBox.boxVol_pos L).le (sq_nonneg _)) (sq_nonneg _)),
          restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hT.le]
    simp_rw [hterm_eq]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ intervalIntegral.integral_nonneg hT.le
      fun _ _ ↦ mul_nonneg (mul_nonneg (PeriodicBox.boxVol_pos L).le (sq_nonneg _)) (sq_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hg_bound : ∑ k ∈ F_fin, PeriodicBox.boxVol L * (1 + PeriodicBox.freqSq L k) *
        ‖g₀.1.coeff k‖ ^ 2 ≤ ‖g₀‖ ^ 2 := by
      refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (sum_le_hasSum F_fin (fun _ _ ↦
        mul_nonneg (mul_nonneg (PeriodicBox.boxVol_pos L).le (Real.rpow_nonneg
          (zero_lt_one.trans_le (le_add_of_nonneg_right (PeriodicBox.freqSq_nonneg L _))).le _))
          (sq_nonneg _)) (PeriodicBox.hasSum_norm_sq g₀.1))
      have hp1 : 1 + PeriodicBox.freqSq L k ≤ (1 + PeriodicBox.freqSq L k) ^ (p : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (le_add_of_nonneg_right (PeriodicBox.freqSq_nonneg L k)) hp_ge_one
      have hV := (PeriodicBox.boxVol_pos L).le; gcongr
    have hf_int_k : ∀ k : Fin d → ℤ, IntervalIntegrable
        (fun τ ↦ PeriodicBox.boxVol L * ‖(f τ).1.coeff k‖ ^ 2) volume 0 T := fun k ↦
      ((continuousOn_const.mul ((continuous_pow 2).comp_continuousOn
        (continuous_norm.comp_continuousOn (continuousOn_coeff hf_cont k)))).mono
        (by rw [uIcc_of_le hT.le])).intervalIntegrable
    have hf_bound : ∑ k ∈ F_fin, ∫ τ in (0 : ℝ)..T,
        PeriodicBox.boxVol L * ‖(f τ).1.coeff k‖ ^ 2 ≤ T * M_f ^ 2 := by
      rw [← intervalIntegral.integral_finsetSum fun k _ ↦ hf_int_k k]
      have hsum_int : IntervalIntegrable
          (fun τ ↦ ∑ k ∈ F_fin, PeriodicBox.boxVol L * ‖(f τ).1.coeff k‖ ^ 2) volume 0 T := by
        convert IntervalIntegrable.sum F_fin fun k _ ↦ hf_int_k k using 1; ext τ; simp
      refine (intervalIntegral.integral_mono_on hT.le hsum_int intervalIntegrable_const
        fun τ hτ ↦ ?_).trans_eq (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul])
      have hsum_f := PeriodicBox.hasSum_norm_sq (f τ).1
      simp only [Real.rpow_zero, mul_one] at hsum_f
      exact (sum_le_hasSum F_fin (fun _ _ ↦ mul_nonneg (PeriodicBox.boxVol_pos L).le
        (sq_nonneg _)) hsum_f).trans
        (pow_le_pow_left₀ (norm_nonneg _) ((hC_f τ hτ).trans (le_max_left _ _)) 2)
    have hsum_modes : ∑ k ∈ F_fin, ∫ t in (0 : ℝ)..T,
          PeriodicBox.boxVol L * (1 + PeriodicBox.freqSq L k) ^ 2 * ‖(u t).1.coeff k‖ ^ 2 ≤
        ∑ k ∈ F_fin, PeriodicBox.boxVol L * (1 + PeriodicBox.freqSq L k) * ‖g₀.1.coeff k‖ ^ 2 +
          2 * ∑ k ∈ F_fin, ∫ τ in (0 : ℝ)..T, PeriodicBox.boxVol L * ‖(f τ).1.coeff k‖ ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ ↦ fourierMode_L2_H2_bound ℓ hℓ hp F hFc hT.le g₀ hu0
        hu_mild k
    linarith
  have hlint_lt : ∫⁻ t, ‖‖u₂ t‖ ^ 2‖ₑ ∂μ < ⊤ := by
    rw [show ∫⁻ t, ‖‖u₂ t‖ ^ 2‖ₑ ∂μ = ∫⁻ t, ∑' k : Fin d → ℤ, φ k t ∂μ from
        lintegral_congr_ae <| (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
          dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _), hφ_sum t ht],
      lintegral_tsum hφ_meas, tsum_eq_iSup_sum]
    exact (iSup_le hsum_bd).trans_lt ENNReal.ofReal_lt_top
  exact ⟨hnorm_meas, hlint_lt⟩

/-- **Repaired forward well-posedness theorem (`thm:forward`, `prob4.tex:162-176`)**:
for $d \ge 1$, integer $p > d / 2$, entire $F = F_c$, and $g_0 \in H_\#^p(\Omega)$ on
$\Omega = (0, \ell)^d$, there exist $T^* > 0$ and a unique forward mild solution
$u \in C([0, T^*]; H_\#^p)$ with $u(0) = g_0$, satisfying `IsForwardHeatWeak` and
$u(\cdot, t) \in G_t^{p/2}(\Omega)$ for all $t \in [0, T^*)$. -/
theorem thm_forward_repaired (d : ℕ) (hd : 1 ≤ d) (ℓ : ℝ) (hℓ : 0 < ℓ) (p : ℕ)
    (hp : (d : ℝ) / 2 < (p : ℝ)) (c : ℕ → ℝ) (hc : PeriodicBox.IsEntireRealSeries c)
    (g₀ : PeriodicBox.realSubmodule (fun j : Fin d ↦ cubeB d ℓ j - cubeA d j) (p : ℝ)) :
    let L : Fin d → ℝ := fun j ↦ cubeB d ℓ j - cubeA d j
    let F : ℝ → ℝ := PeriodicBox.entireEval c
    let hFc : Continuous F := PeriodicBox.continuous_entireEval c hc
    ∃ T_star > 0, ∃ u : ℝ → PeriodicBox.realSubmodule L (p : ℝ),
      u 0 = g₀ ∧
      PeriodicBox.IsForwardHeatMild (cubeA d) (cubeB d ℓ) (cubeHab hℓ) hp F hFc 0 T_star u ∧
      IsForwardHeatWeak d ℓ hℓ hp F hFc T_star u ∧
      (∀ t ∈ Set.Ico 0 T_star, PeriodicBox.MemGevrey L (p : ℝ) t (1 / 2) (u t).1) ∧
      (∀ v : ℝ → PeriodicBox.realSubmodule L (p : ℝ),
        PeriodicBox.IsForwardHeatMild (cubeA d) (cubeB d ℓ) (cubeHab hℓ) hp F hFc 0 T_star v →
        v 0 = g₀ → ∀ t ∈ Set.Icc 0 T_star, v t = u t) := by
  let L : Fin d → ℝ := fun j ↦ cubeB d ℓ j - cubeA d j
  let F : ℝ → ℝ := PeriodicBox.entireEval c
  let hFc : Continuous F := PeriodicBox.continuous_entireEval c hc
  have hs0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  obtain ⟨T_star, hT_pos, u, hu0, hu_mild, hu_gev, hu_uniq⟩ :=
    PeriodicBox.exists_local_halfGevrey_forwardHeatMild (cubeHab hℓ) hp c hc g₀
  refine ⟨T_star, hT_pos, u, hu0, hu_mild, ?_, fun t ht ↦ (hu_gev t ⟨ht.1, ht.2.le⟩).1, hu_uniq⟩
  have hu_cont := ((PeriodicBox.isForwardHeatMild_def (cubeA d) (cubeB d ℓ) (cubeHab hℓ) hp
    F hFc 0 T_star u).1 hu_mild).1
  let f : ℝ → PeriodicBox.realSubmodule L 0 :=
    fun τ ↦ PeriodicBox.realComposeReal (cubeA d) (cubeB d ℓ) (cubeHab hℓ) hp F hFc (u τ)
  have hf_cont : ContinuousOn f (Set.Icc 0 T_star) :=
    PeriodicBox.continuousOn_realComposeReal hp hFc hu_cont
  have hu_hi_ex : ∀ t : ℝ, ∃ w₂ : PeriodicBox.realSubmodule L 2,
      t ∈ Set.Ioo 0 T_star →
        PeriodicBox.inclusionReal L (by norm_num : (0 : ℝ) ≤ 2) w₂ =
          PeriodicBox.inclusionReal L hs0 (u t) := fun t ↦ by
    by_cases ht : t ∈ Set.Ioo 0 T_star
    · obtain ⟨w_hi, hw_inc, _⟩ := lift_memGevrey_add_four ht.1 (hu_gev t ⟨ht.1.le, ht.2.le⟩).1
      refine ⟨PeriodicBox.inclusionReal L (by linarith : (2 : ℝ) ≤ (p : ℝ) + 4) w_hi, fun _ ↦ ?_⟩
      rw [PeriodicBox.inclusionReal_comp,
        ← PeriodicBox.inclusionReal_comp hs0 (by linarith : (p : ℝ) ≤ (p : ℝ) + 4), hw_inc]
    · exact ⟨0, fun h ↦ absurd h ht⟩
  let u₂ : ℝ → PeriodicBox.realSubmodule L 2 := fun t ↦ Classical.choose (hu_hi_ex t)
  have hu₂_eq : ∀ t ∈ Set.Ioo 0 T_star,
      PeriodicBox.inclusionReal L (by norm_num : (0 : ℝ) ≤ 2) (u₂ t) =
        PeriodicBox.inclusionReal L hs0 (u t) :=
    fun t ht ↦ Classical.choose_spec (hu_hi_ex t) ht
  let ι20 := PeriodicBox.inclusionReal L (by norm_num : (0 : ℝ) ≤ 2)
  let u' : ℝ → PeriodicBox.realSubmodule L 0 :=
    fun t ↦ f t - (ι20 (u₂ t) + negLaplacianReal0 L (u₂ t))
  have hu'_der : ∀ t ∈ Set.Ioo 0 T_star,
      HasDerivAt (fun τ ↦ PeriodicBox.inclusionReal L hs0 (u τ)) (u' t) t :=
    fun t ht ↦ hasDerivAt_L2_of_mild_halfGevrey ℓ hℓ hp c hc hu_mild hu_gev hu₂_eq ht
  have hu₂_int : IntegrableOn (fun t ↦ ‖u₂ t‖ ^ 2) (Set.Ioo 0 T_star) volume :=
    integrableOn_H2_of_mild hd ℓ hℓ hp F hFc hT_pos g₀ hu0 hu_mild hu₂_eq
  have hu'_int : IntegrableOn (fun t ↦ ‖u' t‖ ^ 2) (Set.Ioo 0 T_star) volume := by
    have hf2_int : IntegrableOn (fun t ↦ ‖f t‖ ^ 2) (Set.Ioo 0 T_star) volume :=
      ((continuous_pow 2).comp_continuousOn
        (continuous_norm.comp_continuousOn hf_cont)).integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    have h_meas_u' : AEStronglyMeasurable (fun t ↦ ‖u' t‖ ^ 2)
        (volume.restrict (Set.Ioo 0 T_star)) :=
      aestronglyMeasurable_norm_sq_of_coeff fun k ↦
        ⟨fun t ↦ (f t).1.coeff k - ((1 + PeriodicBox.freqSq L k : ℝ) : ℂ) * (u t).1.coeff k,
          (continuousOn_coeff (hf_cont.mono Set.Ioo_subset_Icc_self) k).sub
            (continuousOn_const.mul (continuousOn_coeff (hu_cont.mono Set.Ioo_subset_Icc_self) k)),
          fun t ht ↦ by
            have h2k : (u₂ t).1.coeff k = (u t).1.coeff k := by
              simpa using congrArg (fun z : PeriodicBox.realSubmodule L 0 ↦ z.1.coeff k)
                (hu₂_eq t ht)
            dsimp only [u', ι20]
            simp only [Submodule.coe_sub, Submodule.coe_add, PeriodicBox.sub_coeff,
              PeriodicBox.add_coeff, PeriodicBox.coe_inclusionReal, PeriodicBox.inclusion_coeff,
              negLaplacianReal0_coeff, h2k]
            push_cast; ring⟩
    refine ((hf2_int.const_mul 2).add (hu₂_int.const_mul 8)).mono' h_meas_u' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
    have hsum_bd : ‖ι20 (u₂ t) + negLaplacianReal0 L (u₂ t)‖ ≤ 2 * ‖u₂ t‖ :=
      (norm_add_le _ _).trans (by
        have := add_le_add (PeriodicBox.norm_inclusionReal_le (L := L)
          (by norm_num : (0 : ℝ) ≤ 2) (u₂ t)) (norm_negLaplacianReal0_le L (u₂ t))
        linarith)
    have hnorm_u' : ‖u' t‖ ≤ ‖f t‖ + 2 * ‖u₂ t‖ :=
      (norm_sub_le (f t) _).trans (add_le_add le_rfl hsum_bd)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (‖f t‖ - 2 * ‖u₂ t‖), pow_le_pow_left₀ (norm_nonneg _) hnorm_u' 2]
  rw [isForwardHeatWeak_iff]
  refine ⟨hT_pos, hu_cont, u₂, u', ⟨hu₂_eq, hu₂_int⟩, ⟨hu'_der, hu'_int⟩, fun v ↦ ?_⟩
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun t _ ↦ ?_
  dsimp only [u', ι20]; rw [inner_sub_left, ← inner_inclusionReal_one_two_eq L (u₂ t) v]; ring

end ForwardTheorem

end Papers.arxiv_2109_02870


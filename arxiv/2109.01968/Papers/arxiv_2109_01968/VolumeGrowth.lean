module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Nicolas Garcia, Christoph Kawan, and Serdar Yüksel,
"Ergodicity of Controlled Stochastic Nonlinear Systems under Information Constraints:
Refined Bounds via Splitting", arXiv:2109.01968 (v1), https://arxiv.org/abs/2109.01968.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2109_01968.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Slice Flow Regularity, Jacobian Volume Expansion, and Spanning Volume Growth

Deterministic slice-flow regularity, one-step Lebesgue Jacobian volume expansion, Fubini--Tonelli
spanning-set volume inequalities, and asymptotic logarithmic partition bounds on projected
subspaces $\mathbb{R}^{|p|}$ for additive-control nonlinear stochastic systems, formalizing the
volume-growth engine in Section IV-B of Nicolas Garcia, Christoph Kawan, and Serdar Yüksel,
*Ergodicity of Controlled Stochastic Nonlinear Systems under Information Constraints: Refined
Bounds via Splitting* (`arXiv:2109.01968v1`).

## Main declarations

- **Slice flow and uncoupled complement trajectories**:
  - `sliceFlow`, `complTrajectory`: projected open-loop flow
    $\varphi_{t, u, w}(x) = \pi_p(\phi(t, (x, \hat{y}), u, w))$ and complementary reference
    trajectory $y_t = \pi_{p^c}(\phi(t, (0, \hat{y}), u, w))$.
  - `coordProj_compl_openLoopState_eq_complTrajectory`,
    `openLoopState_eq_coordSplitEquiv_symm_sliceFlow`, `sliceFlow_zero`, `sliceFlow_succ`:
    complement invariance and autonomous partial-map recursion under `IsComplementUncoupled`.
  - `contDiff_sliceFlow`, `injective_sliceFlow`: $C^1$ regularity and global injectivity of
    `sliceFlow`.
- **One-step Lebesgue Jacobian volume expansion**:
  - `measurableSet_image_partialMap_add`, `mul_volume_le_volume_image_partialMap_add`: Borel
    measurability and Jacobian determinant volume lower bound for translated injective $C^1$ maps
    on `Fin m → ℝ`.
- **Cell Jacobian infima, visit-time sets, finite-horizon volume growth, and logarithmic bound**:
  - `cellInfDet`, `le_cellInfDet`, `cellInfDet_pos`, `cellInfDet_le_abs_det_partialMap`: infimum
    $c_{j, k, l}$ of $|\det D f_w^p|$ over a state--noise product cell $D_j \times E_k \times F_l$
    and its pointwise lower-bound interface.
  - `cellVisitTimes`, `mem_cellVisitTimes_iff`, `card_cellVisitTimes_eq_sum_indicator`: finite set
    of discrete visit times to a state--noise product cell over horizon `T` and its indicator-sum
    representation.
  - `spanning_finset_card_volume_bound`: finite-horizon spanning cardinality and Lebesgue volume
    growth inequality.
  - `partition_sum_le_of_card_bound`: asymptotic logarithmic lower-sum bound deduced from
    exponential spanning-set cardinality bounds.

## Source correspondence

Corresponds to `GKYJournal2021.tex` (`arXiv:2109.01968v1`):
- Section IV-B, Proof of main theorem, Eqs. `\label{eq_nc1}`--
  `\label{eq_nc4}` and volume-growth recursion (lines 432--512): `sliceFlow`, `complTrajectory`,
  `coordProj_compl_openLoopState_eq_complTrajectory`, `sliceFlow_succ`, `contDiff_sliceFlow`,
  `injective_sliceFlow`, `mul_volume_le_volume_image_partialMap_add`, `cellInfDet`,
  `cellVisitTimes`, `spanning_finset_card_volume_bound`.
- Section IV-B, logarithmic $T \to \infty$ limit step (lines 513--516):
  `partition_sum_le_of_card_bound`.

## Formalization Notes

In Section IV-B (lines 464--505) of `arXiv:2109.01968v1`, the slice map
$\varphi_{t, u, w}(x) = \pi_p(\phi(t, (x, \hat{y}), u, w))$ is iterated via injective partial maps
$f_{w_t}^p(\cdot, y_t)$ along a complement trajectory $y_t$ independent of $x$. As noted in
`Papers/arxiv_2109_01968/Defs.lean`, this independence holds under `IsComplementUncoupled`, which
is assumed explicitly in `coordProj_compl_openLoopState_eq_complTrajectory`, `sliceFlow_succ`,
`injective_sliceFlow`, `spanning_finset_card_volume_bound`, and `partition_sum_le_of_card_bound`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset NNReal Topology

namespace Papers.arxiv_2109_01968

/-! ### Slice flow regularity, injectivity, and one-step Lebesgue volume expansion -/

section SliceFlow

/-- Slice flow $\varphi_{t, u, w}(x) = \pi_p(\phi(t, (x, \hat{y}), u, w))$ on $\mathbb{R}^{|p|}$
obtained by fixing the initial complementary state `ŷ : Fin #(pᶜ) → ℝ`, open-loop control `u`,
and noise sequence `w`, and projecting the time-`t` open-loop state onto `p`. -/
noncomputable def sliceFlow {N N' : ℕ} {W : Type*} (f : (Fin N → ℝ) × W → (Fin N → ℝ))
    (B : Matrix (Fin N) (Fin N') ℝ) (p : Finset (Fin N)) (ŷ : Fin #(pᶜ) → ℝ)
    (u : ℕ → Fin N' → ℝ) (w : ℕ → W) (t : ℕ) (x : Fin #p → ℝ) : Fin #p → ℝ :=
  coordProj p (openLoopState f B ((coordSplitEquiv p).symm (x, ŷ)) u w t)

lemma sliceFlow_def {N N' : ℕ} {W : Type*} (f : (Fin N → ℝ) × W → (Fin N → ℝ))
    (B : Matrix (Fin N) (Fin N') ℝ) (p : Finset (Fin N)) (ŷ : Fin #(pᶜ) → ℝ)
    (u : ℕ → Fin N' → ℝ) (w : ℕ → W) (t : ℕ) (x : Fin #p → ℝ) :
    sliceFlow f B p ŷ u w t x =
      coordProj p (openLoopState f B ((coordSplitEquiv p).symm (x, ŷ)) u w t) := rfl

/-- Complementary reference trajectory $y_t = \pi_{p^c}(\phi(t, (0, \hat{y}), u, w))$ on
$\mathbb{R}^{|p^c|}$ initialized with `0` on `p` and `ŷ` on `pᶜ`. -/
noncomputable def complTrajectory {N N' : ℕ} {W : Type*} (f : (Fin N → ℝ) × W → (Fin N → ℝ))
    (B : Matrix (Fin N) (Fin N') ℝ) (p : Finset (Fin N)) (ŷ : Fin #(pᶜ) → ℝ)
    (u : ℕ → Fin N' → ℝ) (w : ℕ → W) (t : ℕ) : Fin #(pᶜ) → ℝ :=
  coordProj pᶜ (openLoopState f B ((coordSplitEquiv p).symm (0, ŷ)) u w t)

lemma complTrajectory_def {N N' : ℕ} {W : Type*} (f : (Fin N → ℝ) × W → (Fin N → ℝ))
    (B : Matrix (Fin N) (Fin N') ℝ) (p : Finset (Fin N)) (ŷ : Fin #(pᶜ) → ℝ)
    (u : ℕ → Fin N' → ℝ) (w : ℕ → W) (t : ℕ) :
    complTrajectory f B p ŷ u w t =
      coordProj pᶜ (openLoopState f B ((coordSplitEquiv p).symm (0, ŷ)) u w t) := rfl

@[simp, grind =]
theorem complTrajectory_zero {N N' : ℕ} {W : Type*} (f : (Fin N → ℝ) × W → (Fin N → ℝ))
    (B : Matrix (Fin N) (Fin N') ℝ) (p : Finset (Fin N)) (ŷ : Fin #(pᶜ) → ℝ)
    (u : ℕ → Fin N' → ℝ) (w : ℕ → W) :
    complTrajectory f B p ŷ u w 0 = ŷ := by
  rw [complTrajectory_def, openLoopState_zero, coordProj_compl_coordSplitEquiv_symm_snd]

/-- Under `IsComplementUncoupled`, for every initial `p`-coordinate vector `x : Fin #p → ℝ`, the
complementary projection of `openLoopState` at time `t` equals `complTrajectory`. -/
theorem coordProj_compl_openLoopState_eq_complTrajectory {N N' : ℕ} {W : Type*}
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} {B : Matrix (Fin N) (Fin N') ℝ} {p : Finset (Fin N)}
    (hunc : ∀ w : W, IsComplementUncoupled p (fun z ↦ f (z, w)))
    (ŷ : Fin #(pᶜ) → ℝ) (u : ℕ → Fin N' → ℝ) (w : ℕ → W) (t : ℕ) (x : Fin #p → ℝ) :
    coordProj pᶜ (openLoopState f B ((coordSplitEquiv p).symm (x, ŷ)) u w t) =
      complTrajectory f B p ŷ u w t := by
  rw [complTrajectory_def]
  exact coordProj_compl_openLoopState_eq_of_isComplementUncoupled hunc B u w x 0 ŷ t

/-- Under `IsComplementUncoupled`, the full open-loop state starting from `(x, ŷ)` splits at time
`t` into `(sliceFlow f B p ŷ u w t x, complTrajectory f B p ŷ u w t)`. -/
theorem openLoopState_eq_coordSplitEquiv_symm_sliceFlow {N N' : ℕ} {W : Type*}
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} {B : Matrix (Fin N) (Fin N') ℝ} {p : Finset (Fin N)}
    (hunc : ∀ w : W, IsComplementUncoupled p (fun z ↦ f (z, w)))
    (ŷ : Fin #(pᶜ) → ℝ) (u : ℕ → Fin N' → ℝ) (w : ℕ → W) (t : ℕ) (x : Fin #p → ℝ) :
    openLoopState f B ((coordSplitEquiv p).symm (x, ŷ)) u w t =
      (coordSplitEquiv p).symm (sliceFlow f B p ŷ u w t x, complTrajectory f B p ŷ u w t) := by
  let zt := openLoopState f B ((coordSplitEquiv p).symm (x, ŷ)) u w t
  have hsplit : coordSplitEquiv p zt =
      (sliceFlow f B p ŷ u w t x, complTrajectory f B p ŷ u w t) := by
    rw [coordSplitEquiv_apply, sliceFlow_def,
      coordProj_compl_openLoopState_eq_complTrajectory hunc ŷ u w t x]
  exact (coordSplitEquiv p).injective (hsplit.trans ((coordSplitEquiv p).apply_symm_apply _).symm)

/-- At time `0`, `sliceFlow` is the identity on `Fin #p → ℝ`. -/
@[simp, grind =]
theorem sliceFlow_zero {N N' : ℕ} {W : Type*} (f : (Fin N → ℝ) × W → (Fin N → ℝ))
    (B : Matrix (Fin N) (Fin N') ℝ) (p : Finset (Fin N)) (ŷ : Fin #(pᶜ) → ℝ)
    (u : ℕ → Fin N' → ℝ) (w : ℕ → W) (x : Fin #p → ℝ) :
    sliceFlow f B p ŷ u w 0 x = x := by
  rw [sliceFlow_def, openLoopState_zero, coordProj_coordSplitEquiv_symm_fst]

/-- Under `IsComplementUncoupled`, `sliceFlow` evolves at step `t + 1` via `partialMap` along
`complTrajectory` plus the projected control input `coordProj p (B.mulVec (u t))`. -/
theorem sliceFlow_succ {N N' : ℕ} {W : Type*} {f : (Fin N → ℝ) × W → (Fin N → ℝ)}
    {B : Matrix (Fin N) (Fin N') ℝ} {p : Finset (Fin N)}
    (hunc : ∀ w : W, IsComplementUncoupled p (fun z ↦ f (z, w)))
    (ŷ : Fin #(pᶜ) → ℝ) (u : ℕ → Fin N' → ℝ) (w : ℕ → W) (t : ℕ) (x : Fin #p → ℝ) :
    sliceFlow f B p ŷ u w (t + 1) x =
      partialMap p (fun z ↦ f (z, w t)) (complTrajectory f B p ŷ u w t)
        (sliceFlow f B p ŷ u w t x) + coordProj p (B.mulVec (u t)) := by
  rw [sliceFlow_def, openLoopState_succ, coordProj_add,
    openLoopState_eq_coordSplitEquiv_symm_sliceFlow hunc ŷ u w t x, partialMap_apply]

private lemma contDiff_openLoopState_slice {N N' : ℕ} {W : Type*}
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} (B : Matrix (Fin N) (Fin N') ℝ) (p : Finset (Fin N))
    (hC1 : ∀ w : W, ContDiff ℝ 1 (fun z ↦ f (z, w)))
    (ŷ : Fin #(pᶜ) → ℝ) (u : ℕ → Fin N' → ℝ) (w : ℕ → W) (t : ℕ) :
    ContDiff ℝ 1
      (fun x : Fin #p → ℝ ↦ openLoopState f B ((coordSplitEquiv p).symm (x, ŷ)) u w t) := by
  induction t with
  | zero =>
    have h0 : (fun x : Fin #p → ℝ ↦
        openLoopState f B ((coordSplitEquiv p).symm (x, ŷ)) u w 0) =
        fun x ↦ (coordSplitEquiv p).symm (x, ŷ) :=
      funext fun x ↦ openLoopState_zero f B ((coordSplitEquiv p).symm (x, ŷ)) u w
    rw [h0]
    exact ((coordSplitEquiv p).symm.contDiff (n := 1)).comp (contDiff_id.prodMk contDiff_const)
  | succ t ih =>
    have hstep_eq : (fun x : Fin #p → ℝ ↦
        openLoopState f B ((coordSplitEquiv p).symm (x, ŷ)) u w (t + 1)) =
        fun x ↦ f (openLoopState f B ((coordSplitEquiv p).symm (x, ŷ)) u w t, w t) +
          B.mulVec (u t) :=
      funext fun x ↦ openLoopState_succ f B ((coordSplitEquiv p).symm (x, ŷ)) u w t
    rw [hstep_eq]
    exact ((hC1 (w t)).comp ih).add contDiff_const

/-- If `z ↦ f (z, w)` is $C^1$ for every `w : W`, then `sliceFlow f B p ŷ u w t` is $C^1$ on
`Fin #p → ℝ` at every time `t`. -/
theorem contDiff_sliceFlow {N N' : ℕ} {W : Type*} {f : (Fin N → ℝ) × W → (Fin N → ℝ)}
    (B : Matrix (Fin N) (Fin N') ℝ) (p : Finset (Fin N))
    (hC1 : ∀ w : W, ContDiff ℝ 1 (fun z ↦ f (z, w)))
    (ŷ : Fin #(pᶜ) → ℝ) (u : ℕ → Fin N' → ℝ) (w : ℕ → W) (t : ℕ) :
    ContDiff ℝ 1 (sliceFlow f B p ŷ u w t) := by
  let πL : (Fin N → ℝ) →L[ℝ] (Fin #p → ℝ) :=
    (ContinuousLinearMap.fst ℝ (Fin #p → ℝ) (Fin #(pᶜ) → ℝ)).comp
      (coordSplitEquiv p).toContinuousLinearMap
  have hproj : ContDiff ℝ 1 (coordProj p) := πL.contDiff
  have heq : sliceFlow f B p ŷ u w t =
      coordProj p ∘ fun x ↦ openLoopState f B ((coordSplitEquiv p).symm (x, ŷ)) u w t := by
    ext x i
    rw [sliceFlow_def, Function.comp_apply]
  rw [heq]
  exact hproj.comp (contDiff_openLoopState_slice B p hC1 ŷ u w t)

/-- If `z ↦ f (z, w)` is globally injective and complement-uncoupled on `p` for every `w : W`,
then `sliceFlow f B p ŷ u w t` is globally injective at every time `t`. -/
theorem injective_sliceFlow {N N' : ℕ} {W : Type*} {f : (Fin N → ℝ) × W → (Fin N → ℝ)}
    (B : Matrix (Fin N) (Fin N') ℝ) (p : Finset (Fin N))
    (hinj : ∀ w : W, Function.Injective (fun z ↦ f (z, w)))
    (hunc : ∀ w : W, IsComplementUncoupled p (fun z ↦ f (z, w)))
    (ŷ : Fin #(pᶜ) → ℝ) (u : ℕ → Fin N' → ℝ) (w : ℕ → W) (t : ℕ) :
    Function.Injective (sliceFlow f B p ŷ u w t) := by
  induction t with
  | zero =>
    intro x₁ x₂ h
    simpa only [sliceFlow_zero] using h
  | succ t ih =>
    intro x₁ x₂ h
    rw [sliceFlow_succ hunc, sliceFlow_succ hunc] at h
    have hpart := add_right_cancel h
    have hinj_part := injective_partialMap_of_isComplementUncoupled
      (hinj (w t)) (hunc (w t)) (complTrajectory f B p ŷ u w t)
    exact ih (hinj_part hpart)

/-- The image of a Borel measurable set `s` under a translated injective $C^1$ map
`x ↦ g x + v` on `Fin m → ℝ` is Borel measurable. -/
theorem measurableSet_image_partialMap_add {m : ℕ} {g : (Fin m → ℝ) → (Fin m → ℝ)}
    (hg : ContDiff ℝ 1 g) (hinj : Function.Injective g) (v : Fin m → ℝ)
    {s : Set (Fin m → ℝ)} (hs : MeasurableSet s) :
    MeasurableSet ((fun x ↦ g x + v) '' s) := by
  have hdiff : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hf' : ∀ x ∈ s, HasFDerivWithinAt (fun y ↦ g y + v) (fderiv ℝ g x) s x := fun x _ ↦ by
    simpa using ((hdiff x).hasFDerivAt.add (hasFDerivAt_const v x)).hasFDerivWithinAt
  have hinj_gv : Function.Injective (fun y ↦ g y + v) := fun _ _ h ↦ hinj (add_right_cancel h)
  exact measurable_image_of_fderivWithin hs hf' hinj_gv.injOn

/-- **One-step Jacobian volume expansion**: if `g : (Fin m → ℝ) → (Fin m → ℝ)` is $C^1$ and
injective, `s` is Borel measurable, and `c₀ ≤ |(fderiv ℝ g x).det|` for all `x ∈ s`, then
`(fun x ↦ g x + v) '' s` is Borel measurable and has Lebesgue volume at least
`ENNReal.ofReal c₀ * volume s`. -/
theorem mul_volume_le_volume_image_partialMap_add {m : ℕ} {g : (Fin m → ℝ) → (Fin m → ℝ)}
    (hg : ContDiff ℝ 1 g) (hinj : Function.Injective g) (v : Fin m → ℝ)
    {s : Set (Fin m → ℝ)} (hs : MeasurableSet s) {c₀ : ℝ}
    (hdet : ∀ x ∈ s, c₀ ≤ |(fderiv ℝ g x).det|) :
    MeasurableSet ((fun x ↦ g x + v) '' s) ∧
      ENNReal.ofReal c₀ * volume s ≤ volume ((fun x ↦ g x + v) '' s) := by
  have hdiff : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hf' : ∀ x ∈ s, HasFDerivWithinAt (fun y ↦ g y + v) (fderiv ℝ g x) s x := fun x _ ↦ by
    simpa using ((hdiff x).hasFDerivAt.add (hasFDerivAt_const v x)).hasFDerivWithinAt
  have hinj_gv : Function.Injective (fun y ↦ g y + v) := fun _ _ h ↦ hinj (add_right_cancel h)
  refine ⟨measurable_image_of_fderivWithin hs hf' hinj_gv.injOn, ?_⟩
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hs hf' hinj_gv.injOn,
    ← setLIntegral_const]
  exact setLIntegral_mono' hs fun x hx ↦ ENNReal.ofReal_le_ofReal (hdet x hx)

end SliceFlow

/-! ### Cell Jacobian infima, visit times, spanning volume bound, and logarithmic bound -/

section VolumeGrowth

/-- Infimum $c_{j, k, l} = \inf_{(x, y, w) \in D_j \times E_k \times F_l} |\det D f_w^p(x, y)|$
over the state--noise product cell `((coordSplitEquiv p) ⁻¹' (Dj ×ˢ Ek)) ×ˢ Fl`. -/
noncomputable def cellInfDet {N : ℕ} {W : Type*} (p : Finset (Fin N))
    (f : (Fin N → ℝ) × W → (Fin N → ℝ)) (Dj : Set (Fin #p → ℝ))
    (Ek : Set (Fin #(pᶜ) → ℝ)) (Fl : Set W) : ℝ :=
  sInf ((fun zw : (Fin N → ℝ) × W ↦ |partialJacobianDet p (fun z' ↦ f (z', zw.2)) zw.1|) ''
    (((coordSplitEquiv p) ⁻¹' (Dj ×ˢ Ek)) ×ˢ Fl))

lemma cellInfDet_def {N : ℕ} {W : Type*} (p : Finset (Fin N))
    (f : (Fin N → ℝ) × W → (Fin N → ℝ)) (Dj : Set (Fin #p → ℝ))
    (Ek : Set (Fin #(pᶜ) → ℝ)) (Fl : Set W) :
    cellInfDet p f Dj Ek Fl =
      sInf ((fun zw : (Fin N → ℝ) × W ↦ |partialJacobianDet p (fun z' ↦ f (z', zw.2)) zw.1|) ''
        (((coordSplitEquiv p) ⁻¹' (Dj ×ˢ Ek)) ×ˢ Fl)) := rfl

/-- If `Dj`, `Ek`, and `Fl` are nonempty and `c` bounds `|partialJacobianDet p|` from below
globally, then `c ≤ cellInfDet p f Dj Ek Fl`. -/
theorem le_cellInfDet {N : ℕ} {W : Type*} {p : Finset (Fin N)}
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} {Dj : Set (Fin #p → ℝ)}
    {Ek : Set (Fin #(pᶜ) → ℝ)} {Fl : Set W}
    (hD : Dj.Nonempty) (hE : Ek.Nonempty) (hF : Fl.Nonempty) {c : ℝ}
    (hc_det : ∀ (z : Fin N → ℝ) (w : W), c ≤ |partialJacobianDet p (fun z' ↦ f (z', w)) z|) :
    c ≤ cellInfDet p f Dj Ek Fl := by
  rcases hD with ⟨x₀, hx₀⟩
  rcases hE with ⟨y₀, hy₀⟩
  rcases hF with ⟨w₀, hw₀⟩
  rw [cellInfDet_def]
  refine le_csInf ?_ ?_
  · refine ⟨_, ⟨((coordSplitEquiv p).symm (x₀, y₀), w₀), ?_, rfl⟩⟩
    exact ⟨by simpa using Set.mk_mem_prod hx₀ hy₀, hw₀⟩
  · rintro _ ⟨zw, _, rfl⟩
    exact hc_det zw.1 zw.2

/-- Strict positivity of `cellInfDet` on nonempty cells under a positive global Jacobian lower
bound `0 < c`. -/
theorem cellInfDet_pos {N : ℕ} {W : Type*} {p : Finset (Fin N)}
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} {Dj : Set (Fin #p → ℝ)}
    {Ek : Set (Fin #(pᶜ) → ℝ)} {Fl : Set W}
    (hD : Dj.Nonempty) (hE : Ek.Nonempty) (hF : Fl.Nonempty) {c : ℝ} (hc0 : 0 < c)
    (hc_det : ∀ (z : Fin N → ℝ) (w : W), c < |partialJacobianDet p (fun z' ↦ f (z', w)) z|) :
    0 < cellInfDet p f Dj Ek Fl :=
  hc0.trans_le (le_cellInfDet hD hE hF fun z w ↦ (hc_det z w).le)

/-- For every `x ∈ Dj`, `y ∈ Ek`, and `w ∈ Fl`, `cellInfDet p f Dj Ek Fl` bounds the absolute
determinant `|(fderiv ℝ (partialMap p (fun z' ↦ f (z', w)) y) x).det|` from below. -/
theorem cellInfDet_le_abs_det_partialMap {N : ℕ} {W : Type*} (p : Finset (Fin N))
    (f : (Fin N → ℝ) × W → (Fin N → ℝ)) {Dj : Set (Fin #p → ℝ)}
    {Ek : Set (Fin #(pᶜ) → ℝ)} {Fl : Set W} {x : Fin #p → ℝ} {y : Fin #(pᶜ) → ℝ} {w : W}
    (hx : x ∈ Dj) (hy : y ∈ Ek) (hw : w ∈ Fl) :
    cellInfDet p f Dj Ek Fl ≤ |(fderiv ℝ (partialMap p (fun z' ↦ f (z', w)) y) x).det| := by
  rw [cellInfDet_def]
  let z := (coordSplitEquiv p).symm (x, y)
  have hmem : (z, w) ∈ (((coordSplitEquiv p) ⁻¹' (Dj ×ˢ Ek)) ×ˢ Fl) :=
    ⟨by simpa [z] using Set.mk_mem_prod hx hy, hw⟩
  have hbdd : BddBelow
      ((fun zw : (Fin N → ℝ) × W ↦ |partialJacobianDet p (fun z' ↦ f (z', zw.2)) zw.1|) ''
        (((coordSplitEquiv p) ⁻¹' (Dj ×ˢ Ek)) ×ˢ Fl)) :=
    ⟨0, by rintro _ ⟨zw, _, rfl⟩; exact abs_nonneg _⟩
  have hle := csInf_le hbdd ⟨(z, w), hmem, rfl⟩
  simpa only [partialJacobianDet_def, z, coordProj_coordSplitEquiv_symm_fst,
    coordProj_compl_coordSplitEquiv_symm_snd] using hle

/-- Finite set of discrete times `t : Fin T` at which the open-loop state--noise pair
`(openLoopState f B x₀ u w t, w t)` visits the cell `Dj × Ek × Fl` with respect to the
coordinate split `(coordProj p, coordProj pᶜ)`. -/
noncomputable def cellVisitTimes {N N' : ℕ} {W : Type*}
    (f : (Fin N → ℝ) × W → (Fin N → ℝ)) (B : Matrix (Fin N) (Fin N') ℝ)
    (p : Finset (Fin N)) (Dj : Set (Fin #p → ℝ)) (Ek : Set (Fin #(pᶜ) → ℝ)) (Fl : Set W)
    (x₀ : Fin N → ℝ) (u : ℕ → Fin N' → ℝ) (w : ℕ → W) (T : ℕ) : Finset (Fin T) :=
  @Finset.filter (Fin T)
    (fun t : Fin T ↦
      let xt := openLoopState f B x₀ u w t
      coordProj p xt ∈ Dj ∧ coordProj pᶜ xt ∈ Ek ∧ w t ∈ Fl)
    (Classical.decPred _) Finset.univ

lemma cellVisitTimes_def {N N' : ℕ} {W : Type*}
    (f : (Fin N → ℝ) × W → (Fin N → ℝ)) (B : Matrix (Fin N) (Fin N') ℝ)
    (p : Finset (Fin N)) (Dj : Set (Fin #p → ℝ)) (Ek : Set (Fin #(pᶜ) → ℝ)) (Fl : Set W)
    (x₀ : Fin N → ℝ) (u : ℕ → Fin N' → ℝ) (w : ℕ → W) (T : ℕ) :
    cellVisitTimes f B p Dj Ek Fl x₀ u w T =
      @Finset.filter (Fin T)
        (fun t : Fin T ↦
          let xt := openLoopState f B x₀ u w t
          coordProj p xt ∈ Dj ∧ coordProj pᶜ xt ∈ Ek ∧ w t ∈ Fl)
        (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
theorem mem_cellVisitTimes_iff {N N' : ℕ} {W : Type*}
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} {B : Matrix (Fin N) (Fin N') ℝ}
    {p : Finset (Fin N)} {Dj : Set (Fin #p → ℝ)} {Ek : Set (Fin #(pᶜ) → ℝ)} {Fl : Set W}
    {x₀ : Fin N → ℝ} {u : ℕ → Fin N' → ℝ} {w : ℕ → W} {T : ℕ} {t : Fin T} :
    t ∈ cellVisitTimes f B p Dj Ek Fl x₀ u w T ↔
      coordProj p (openLoopState f B x₀ u w t) ∈ Dj ∧
        coordProj pᶜ (openLoopState f B x₀ u w t) ∈ Ek ∧ w t ∈ Fl := by
  simp [cellVisitTimes]

/-- The cardinality of `cellVisitTimes` over `Fin T` equals the finite-horizon sum of joint
state--noise indicator products over `Finset.range T`. -/
theorem card_cellVisitTimes_eq_sum_indicator {N N' : ℕ} {W : Type*}
    (f : (Fin N → ℝ) × W → (Fin N → ℝ)) (B : Matrix (Fin N) (Fin N') ℝ)
    (p : Finset (Fin N)) (Dj : Set (Fin #p → ℝ)) (Ek : Set (Fin #(pᶜ) → ℝ)) (Fl : Set W)
    (x₀ : Fin N → ℝ) (u : ℕ → Fin N' → ℝ) (w : ℕ → W) (T : ℕ) :
    ((cellVisitTimes f B p Dj Ek Fl x₀ u w T).card : ℝ) =
      ∑ t ∈ Finset.range T,
        ((coordSplitEquiv p ⁻¹' (Dj ×ˢ Ek)).indicator (1 : (Fin N → ℝ) → ℝ)
          (openLoopState f B x₀ u w t) *
          Fl.indicator (1 : W → ℝ) (w t)) := by
  classical
  have hfin : ((cellVisitTimes f B p Dj Ek Fl x₀ u w T).card : ℝ) =
      ∑ t : Fin T,
        ((coordSplitEquiv p ⁻¹' (Dj ×ˢ Ek)).indicator (1 : (Fin N → ℝ) → ℝ)
          (openLoopState f B x₀ u w t) *
          Fl.indicator (1 : W → ℝ) (w t)) := by
    have hcard : ((cellVisitTimes f B p Dj Ek Fl x₀ u w T).card : ℝ) =
        ∑ _t ∈ cellVisitTimes f B p Dj Ek Fl x₀ u w T, (1 : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hcard]
    have hfilt : cellVisitTimes f B p Dj Ek Fl x₀ u w T =
        Finset.univ.filter (fun t : Fin T ↦
          coordProj p (openLoopState f B x₀ u w t) ∈ Dj ∧
            coordProj pᶜ (openLoopState f B x₀ u w t) ∈ Ek ∧ w t ∈ Fl) := by
      ext t
      simp
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases h12 : openLoopState f B x₀ u w t ∈ coordSplitEquiv p ⁻¹' (Dj ×ˢ Ek) <;>
      by_cases h3 : w t ∈ Fl
    · have hp : coordProj p (openLoopState f B x₀ u w t) ∈ Dj ∧
          coordProj pᶜ (openLoopState f B x₀ u w t) ∈ Ek := by
        simpa [coordSplitEquiv_apply] using h12
      simp [h12, h3, hp.1, hp.2]
    · simp [h12, h3]
    · have hnot : ¬ (coordProj p (openLoopState f B x₀ u w t) ∈ Dj ∧
          coordProj pᶜ (openLoopState f B x₀ u w t) ∈ Ek) := by
        simpa [coordSplitEquiv_apply] using h12
      by_cases hp1 : coordProj p (openLoopState f B x₀ u w t) ∈ Dj
      · have hp2 : coordProj pᶜ (openLoopState f B x₀ u w t) ∉ Ek := fun hp2 ↦ hnot ⟨hp1, hp2⟩
        simp [h12, hp1, hp2]
      · simp [h12, hp1]
    · simp [h12, h3]
  rw [hfin, ← Fin.sum_univ_eq_sum_range
    (fun t : ℕ ↦ (coordSplitEquiv p ⁻¹' (Dj ×ˢ Ek)).indicator (1 : (Fin N → ℝ) → ℝ)
      (openLoopState f B x₀ u w t) * Fl.indicator (1 : W → ℝ) (w t)) T]

private lemma abs_det_partialMap_ge_of_global {N : ℕ} {W : Type*} {p : Finset (Fin N)}
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} {c : ℝ}
    (hc_det : ∀ (z : Fin N → ℝ) (w : W), c < |partialJacobianDet p (fun z' ↦ f (z', w)) z|)
    (y : Fin #(pᶜ) → ℝ) (w : W) (x : Fin #p → ℝ) :
    c ≤ |(fderiv ℝ (partialMap p (fun z' ↦ f (z', w)) y) x).det| := by
  have h := (hc_det ((coordSplitEquiv p).symm (x, y)) w).le
  simpa only [partialJacobianDet_def, coordProj_coordSplitEquiv_symm_fst,
    coordProj_compl_coordSplitEquiv_symm_snd] using h

private lemma measurable_openLoopState_prod {N N' : ℕ} {W : Type*} [MeasurableSpace W]
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} (hf : Measurable f)
    (B : Matrix (Fin N) (Fin N') ℝ) (p : Finset (Fin N)) (ŷ : Fin #(pᶜ) → ℝ)
    (u : ℕ → Fin N' → ℝ) (t : ℕ) :
    Measurable (fun wx : (ℕ → W) × (Fin #p → ℝ) ↦
      openLoopState f B ((coordSplitEquiv p).symm (wx.2, ŷ)) u wx.1 t) := by
  induction t with
  | zero =>
    have h0_eq : (fun wx : (ℕ → W) × (Fin #p → ℝ) ↦
        openLoopState f B ((coordSplitEquiv p).symm (wx.2, ŷ)) u wx.1 0) =
        (fun x : Fin #p → ℝ ↦ (coordSplitEquiv p).symm (x, ŷ)) ∘ Prod.snd :=
      funext fun wx ↦ openLoopState_zero f B ((coordSplitEquiv p).symm (wx.2, ŷ)) u wx.1
    rw [h0_eq]
    have h0 : Continuous (fun x : Fin #p → ℝ ↦ (coordSplitEquiv p).symm (x, ŷ)) :=
      (coordSplitEquiv p).symm.continuous.comp (continuous_id.prodMk continuous_const)
    exact h0.measurable.comp measurable_snd
  | succ t ih =>
    have hwt : Measurable (fun wx : (ℕ → W) × (Fin #p → ℝ) ↦ wx.1 t) :=
      (measurable_pi_apply t).comp measurable_fst
    have hf_step : Measurable (fun wx : (ℕ → W) × (Fin #p → ℝ) ↦
        f (openLoopState f B ((coordSplitEquiv p).symm (wx.2, ŷ)) u wx.1 t, wx.1 t)) :=
      hf.comp (ih.prodMk hwt)
    have hsucc_eq : (fun wx : (ℕ → W) × (Fin #p → ℝ) ↦
        openLoopState f B ((coordSplitEquiv p).symm (wx.2, ŷ)) u wx.1 (t + 1)) =
        fun wx ↦ f (openLoopState f B ((coordSplitEquiv p).symm (wx.2, ŷ)) u wx.1 t, wx.1 t) +
          B.mulVec (u t) :=
      funext fun wx ↦ openLoopState_succ f B ((coordSplitEquiv p).symm (wx.2, ŷ)) u wx.1 t
    rw [hsucc_eq]
    exact Measurable.of_eval fun i : Fin N ↦
      ((measurable_pi_apply i).comp hf_step).add measurable_const

private lemma measurableSet_spanning_prod {N N' d e f_card T : ℕ} {W : Type*} [MeasurableSpace W]
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} (hf : Measurable f)
    (B : Matrix (Fin N) (Fin N') ℝ) (p : Finset (Fin N)) (ŷ : Fin #(pᶜ) → ℝ)
    {D : Fin d → Set (Fin #p → ℝ)} {E : Fin e → Set (Fin #(pᶜ) → ℝ)}
    {F : Fin f_card → Set W}
    (hD_meas : ∀ j, MeasurableSet (D j))
    (hE_meas : ∀ k, MeasurableSet (E k))
    (hF_meas : ∀ l, MeasurableSet (F l))
    (R : Fin d → Fin e → Fin f_card → ℝ) (u : Fin T → Fin N' → ℝ) :
    MeasurableSet {wx : (ℕ → W) × (Fin #p → ℝ) | ∀ j k l,
      1 - R j k l ≤ (T : ℝ)⁻¹ *
        ((cellVisitTimes f B p (D j) (E k) (F l)
          ((coordSplitEquiv p).symm (wx.2, ŷ)) (extendControl u) wx.1 T).card : ℝ)} := by
  classical
  have hp1 : Measurable (coordProj p) :=
    (continuous_pi fun _ ↦ continuous_apply _).measurable
  have hp2 : Measurable (coordProj pᶜ) :=
    (continuous_pi fun _ ↦ continuous_apply _).measurable
  have hvisit : ∀ (j : Fin d) (k : Fin e) (l : Fin f_card) (t : Fin T),
      MeasurableSet {wx : (ℕ → W) × (Fin #p → ℝ) |
        let xt := openLoopState f B ((coordSplitEquiv p).symm (wx.2, ŷ))
          (extendControl u) wx.1 t
        coordProj p xt ∈ D j ∧ coordProj pᶜ xt ∈ E k ∧ wx.1 t ∈ F l} := by
    intro j k l t
    have hxt := measurable_openLoopState_prod hf B p ŷ (extendControl u) t
    have h1 : MeasurableSet ((coordProj p ∘ fun wx : (ℕ → W) × (Fin #p → ℝ) ↦
        openLoopState f B ((coordSplitEquiv p).symm (wx.2, ŷ)) (extendControl u) wx.1 t) ⁻¹'
        D j) := (hD_meas j).preimage (hp1.comp hxt)
    have h2 : MeasurableSet ((coordProj pᶜ ∘ fun wx : (ℕ → W) × (Fin #p → ℝ) ↦
        openLoopState f B ((coordSplitEquiv p).symm (wx.2, ŷ)) (extendControl u) wx.1 t) ⁻¹'
        E k) := (hE_meas k).preimage (hp2.comp hxt)
    have h3 : MeasurableSet ((fun wx : (ℕ → W) × (Fin #p → ℝ) ↦ wx.1 t) ⁻¹' F l) :=
      (hF_meas l).preimage ((measurable_pi_apply (t : ℕ)).comp measurable_fst)
    exact h1.inter (h2.inter h3)
  have heq : {wx : (ℕ → W) × (Fin #p → ℝ) | ∀ j k l,
      1 - R j k l ≤ (T : ℝ)⁻¹ *
        ((cellVisitTimes f B p (D j) (E k) (F l)
          ((coordSplitEquiv p).symm (wx.2, ŷ)) (extendControl u) wx.1 T).card : ℝ)} =
      ⋂ (j : Fin d) (k : Fin e) (l : Fin f_card),
        (fun wx : (ℕ → W) × (Fin #p → ℝ) ↦
          (T : ℝ)⁻¹ * ∑ t : Fin T,
            ({wx' : (ℕ → W) × (Fin #p → ℝ) |
              let xt := openLoopState f B ((coordSplitEquiv p).symm (wx'.2, ŷ))
                (extendControl u) wx'.1 t
              coordProj p xt ∈ D j ∧ coordProj pᶜ xt ∈ E k ∧ wx'.1 t ∈ F l}).indicator
              (fun _ ↦ (1 : ℝ)) wx) ⁻¹' Set.Ici (1 - R j k l) := by
    ext wx
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq,
      Set.indicator_apply]
    refine forall₃_congr fun j k l ↦ ?_
    have hfilt : cellVisitTimes f B p (D j) (E k) (F l)
        ((coordSplitEquiv p).symm (wx.2, ŷ)) (extendControl u) wx.1 T =
        Finset.univ.filter (fun t : Fin T ↦
          let xt := openLoopState f B ((coordSplitEquiv p).symm (wx.2, ŷ))
            (extendControl u) wx.1 t
          coordProj p xt ∈ D j ∧ coordProj pᶜ xt ∈ E k ∧ wx.1 t ∈ F l) := by
      ext t
      simp
    rw [hfilt, ← Finset.sum_filter]
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [heq]
  refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun l ↦ ?_
  have hsum : Measurable (fun wx : (ℕ → W) × (Fin #p → ℝ) ↦
      ∑ t : Fin T,
        ({wx' : (ℕ → W) × (Fin #p → ℝ) |
          let xt := openLoopState f B ((coordSplitEquiv p).symm (wx'.2, ŷ))
            (extendControl u) wx'.1 t
          coordProj p xt ∈ D j ∧ coordProj pᶜ xt ∈ E k ∧ wx'.1 t ∈ F l}).indicator
          (fun _ ↦ (1 : ℝ)) wx) :=
    Finset.measurable_sum Finset.univ fun t _ ↦ measurable_const.indicator (hvisit j k l t)
  exact measurableSet_Ici.preimage (measurable_const.mul hsum)

private lemma triple_sum_eq_prod_sum {d e f_card : ℕ} (g : Fin d → Fin e → Fin f_card → ℝ) :
    (∑ j : Fin d, ∑ k : Fin e, ∑ l : Fin f_card, g j k l) =
      ∑ q : Fin d × Fin e × Fin f_card, g q.1 q.2.1 q.2.2 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_prod_type]

private lemma triple_prod_eq_prod_prod {d e f_card : ℕ} (g : Fin d → Fin e → Fin f_card → ℝ) :
    (∏ j : Fin d, ∏ k : Fin e, ∏ l : Fin f_card, g j k l) =
      ∏ q : Fin d × Fin e × Fin f_card, g q.1 q.2.1 q.2.2 := by
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fintype.prod_prod_type]

private lemma card_le_card_erase_add_one {α : Type*} [DecidableEq α] (s : Finset α) (a : α) :
    s.card ≤ (s.erase a).card + 1 := by
  by_cases ha : a ∈ s
  · exact (Finset.card_erase_add_one ha).ge
  · rw [Finset.erase_eq_of_notMem ha]
    exact Nat.le_succ _

private lemma finset_prod_rpow {ι : Type*} {b : ℝ} (hb : 0 < b) (s : Finset ι) (g : ι → ℝ) :
    (∏ q ∈ s, b ^ g q) = b ^ (∑ q ∈ s, g q) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons q s hqs ih =>
    rw [Finset.prod_cons, Finset.sum_cons, Real.rpow_add hb, ih]

private lemma rpow_bound_of_step_counts {ι : Type*} [Fintype ι]
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {cCell a : ι → ℝ}
    (hc_le : ∀ q, c ≤ cCell q) {T k_out : ℕ} {N' : ι → ℕ}
    (hN_le : ∀ q, a q * (T : ℝ) ≤ ((N' q + 1 : ℕ) : ℝ))
    (hsum_le : k_out + ∑ q : ι, N' q ≤ T) :
    c ^ ((1 - ∑ q : ι, a q) * (T : ℝ) + (Fintype.card ι : ℝ)) *
        (∏ q : ι, (cCell q) ^ (a q * (T : ℝ))) ≤
      (∏ q : ι, cCell q) * ((∏ q : ι, (cCell q) ^ (N' q)) * c ^ k_out) := by
  have hc_pos_all : ∀ q, 0 < cCell q := fun q ↦ hc0.trans_le (hc_le q)
  have hcombine :
      (∏ q : ι, cCell q) * ((∏ q : ι, (cCell q) ^ (N' q)) * c ^ k_out) =
        (∏ q : ι, (cCell q) ^ ((N' q + 1 : ℕ) : ℝ)) * c ^ (k_out : ℝ) := by
    rw [← mul_assoc, ← Finset.prod_mul_distrib, Real.rpow_natCast]
    congr 1
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [Real.rpow_natCast, pow_succ']
  rw [hcombine]
  have hterm_ge : ∀ q : ι,
      (cCell q / c) ^ (a q * (T : ℝ)) * c ^ ((N' q + 1 : ℕ) : ℝ) ≤
        (cCell q) ^ ((N' q + 1 : ℕ) : ℝ) := by
    intro q
    have hdiv_ge1 : 1 ≤ cCell q / c := (one_le_div hc0).mpr (hc_le q)
    have hrpow_le :
        (cCell q / c) ^ (a q * (T : ℝ)) ≤ (cCell q / c) ^ ((N' q + 1 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hdiv_ge1 (hN_le q)
    have hsplit :
        (cCell q / c) ^ ((N' q + 1 : ℕ) : ℝ) * c ^ ((N' q + 1 : ℕ) : ℝ) =
          (cCell q) ^ ((N' q + 1 : ℕ) : ℝ) := by
      rw [← Real.mul_rpow (div_nonneg (hc_pos_all q).le hc0.le) hc0.le,
        div_mul_cancel₀ _ hc0.ne']
    rw [← hsplit]
    exact mul_le_mul_of_nonneg_right hrpow_le (Real.rpow_nonneg hc0.le _)
  have hprod_ge :
      (∏ q : ι, ((cCell q / c) ^ (a q * (T : ℝ)) * c ^ ((N' q + 1 : ℕ) : ℝ))) ≤
        ∏ q : ι, (cCell q) ^ ((N' q + 1 : ℕ) : ℝ) := by
    classical
    induction (Finset.univ : Finset ι) using Finset.cons_induction with
    | empty => simp
    | cons q s hqs ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      exact mul_le_mul (hterm_ge q) ih
        (Finset.prod_nonneg fun i _ ↦ mul_nonneg
          (Real.rpow_nonneg (div_nonneg (hc_pos_all i).le hc0.le) _) (Real.rpow_nonneg hc0.le _))
        (Real.rpow_nonneg (hc_pos_all q).le _)
  have hexp_sum_le :
      (∑ q : ι, ((N' q + 1 : ℕ) : ℝ)) + (k_out : ℝ) ≤ (T : ℝ) + (Fintype.card ι : ℝ) := by
    have hnat : (∑ q : ι, (N' q + 1)) + k_out ≤ T + Fintype.card ι := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      omega
    exact_mod_cast hnat
  have hc_pow_ge :
      c ^ ((T : ℝ) + (Fintype.card ι : ℝ)) ≤
        (∏ q : ι, c ^ ((N' q + 1 : ℕ) : ℝ)) * c ^ (k_out : ℝ) := by
    rw [finset_prod_rpow hc0, ← Real.rpow_add hc0]
    exact Real.rpow_le_rpow_of_exponent_ge hc0 hc1.le hexp_sum_le
  have hdiv_prod :
      (∏ q : ι, (cCell q / c) ^ (a q * (T : ℝ))) =
        (∏ q : ι, (cCell q) ^ (a q * (T : ℝ))) * c ^ (-(∑ q : ι, a q * (T : ℝ))) := by
    have h1 : ∀ q : ι,
        (cCell q / c) ^ (a q * (T : ℝ)) =
          (cCell q) ^ (a q * (T : ℝ)) * c ^ (-(a q * (T : ℝ))) := by
      intro q
      rw [Real.div_rpow (hc_pos_all q).le hc0.le, div_eq_mul_inv, Real.rpow_neg hc0.le]
    simp_rw [h1, Finset.prod_mul_distrib, finset_prod_rpow hc0, Finset.sum_neg_distrib]
  calc
    c ^ ((1 - ∑ q : ι, a q) * (T : ℝ) + (Fintype.card ι : ℝ)) *
        (∏ q : ι, (cCell q) ^ (a q * (T : ℝ)))
      = (∏ q : ι, (cCell q) ^ (a q * (T : ℝ))) *
          (c ^ (-(∑ q : ι, a q * (T : ℝ))) * c ^ ((T : ℝ) + (Fintype.card ι : ℝ))) := by
        have hexp_eq :
            (1 - ∑ q : ι, a q) * (T : ℝ) + (Fintype.card ι : ℝ) =
              -(∑ q : ι, a q * (T : ℝ)) + ((T : ℝ) + (Fintype.card ι : ℝ)) := by
          rw [← Finset.sum_mul]
          ring
        rw [hexp_eq, Real.rpow_add hc0]
        ring
    _ = (∏ q : ι, (cCell q / c) ^ (a q * (T : ℝ))) *
          c ^ ((T : ℝ) + (Fintype.card ι : ℝ)) := by
        rw [hdiv_prod, mul_assoc]
    _ ≤ (∏ q : ι, (cCell q / c) ^ (a q * (T : ℝ))) *
          ((∏ q : ι, c ^ ((N' q + 1 : ℕ) : ℝ)) * c ^ (k_out : ℝ)) :=
        mul_le_mul_of_nonneg_left hc_pow_ge
          (Finset.prod_nonneg fun q _ ↦
            Real.rpow_nonneg (div_nonneg (hc_pos_all q).le hc0.le) _)
    _ = (∏ q : ι, ((cCell q / c) ^ (a q * (T : ℝ)) * c ^ ((N' q + 1 : ℕ) : ℝ))) *
          c ^ (k_out : ℝ) := by
        rw [Finset.prod_mul_distrib, mul_assoc]
    _ ≤ (∏ q : ι, (cCell q) ^ ((N' q + 1 : ℕ) : ℝ)) * c ^ (k_out : ℝ) :=
        mul_le_mul_of_nonneg_right hprod_ge (Real.rpow_nonneg hc0.le _)

private lemma prod_stepMulFin_eq_and_sum_counts {ι : Type*} [Fintype ι] {T : ℕ}
    {Λ : ι → Finset (Fin T)} (hΛ_disj : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint Λ)
    (hU_ne : (Finset.univ.biUnion Λ).Nonempty) (c : ℝ) (cCell : ι → ℝ) :
    let U_Λ := Finset.univ.biUnion Λ
    let t_star := U_Λ.max' hU_ne
    let S_lt := Finset.univ.filter (fun tn : Fin T ↦ (tn : ℕ) < (t_star : ℕ))
    let S_out := S_lt.filter (· ∉ U_Λ)
    let N' : ι → ℕ := fun q ↦ ((Λ q).erase t_star).card
    (∏ tn ∈ S_lt, (if tn ∈ U_Λ then ∏ q : ι, (if tn ∈ Λ q then cCell q else 1) else c)) =
        (∏ q : ι, (cCell q) ^ (N' q)) * c ^ S_out.card ∧
      S_out.card + ∑ q : ι, N' q ≤ T := by
  classical
  intro U_Λ t_star S_lt S_out N'
  let S_in := S_lt.filter (· ∈ U_Λ)
  let stepMulFin : Fin T → ℝ := fun tn ↦
    if tn ∈ U_Λ then ∏ q : ι, (if tn ∈ Λ q then cCell q else 1) else c
  have hS_in_eq : S_in = U_Λ.erase t_star := by
    ext tn
    simp only [S_in, S_lt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨hlt, hmem⟩
      exact ⟨fun heq ↦ lt_irrefl _ (heq ▸ hlt), hmem⟩
    · rintro ⟨hne, hmem⟩
      have hle : tn ≤ t_star := Finset.le_max' U_Λ tn hmem
      exact ⟨Fin.lt_def.mp (lt_of_le_of_ne hle hne), hmem⟩
  have hS_in_filter : ∀ q : ι, S_in.filter (· ∈ Λ q) = (Λ q).erase t_star := by
    intro q
    ext tn
    rw [hS_in_eq]
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨hne, _⟩, hq⟩ ↦ ⟨hne, hq⟩,
      fun ⟨hne, hq⟩ ↦ ⟨⟨hne, Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, hq⟩⟩, hq⟩⟩
  refine ⟨?_, ?_⟩
  · change (∏ tn ∈ S_lt, stepMulFin tn) = _
    rw [← Finset.prod_filter_mul_prod_filter_not S_lt (· ∈ U_Λ)]
    congr 1
    · have hin_step : (∏ tn ∈ S_in, stepMulFin tn) =
          ∏ tn ∈ S_in, ∏ q : ι, (if tn ∈ Λ q then cCell q else 1) := by
        refine Finset.prod_congr rfl fun tn htn ↦ ?_
        simp [stepMulFin, (Finset.mem_filter.mp htn).2]
      rw [hin_step, Finset.prod_comm]
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      rw [← Finset.prod_filter_mul_prod_filter_not S_in (· ∈ Λ q)]
      have h1 : (∏ x ∈ S_in.filter (· ∈ Λ q), (if x ∈ Λ q then cCell q else 1)) =
          (cCell q) ^ (N' q) := by
        rw [hS_in_filter q]
        have hc_eq : (∏ x ∈ (Λ q).erase t_star, (if x ∈ Λ q then cCell q else 1)) =
            ∏ _x ∈ (Λ q).erase t_star, cCell q :=
          Finset.prod_congr rfl fun x hx ↦ by simp [Finset.mem_of_mem_erase hx]
        rw [hc_eq, Finset.prod_const]
      have h2 : (∏ x ∈ S_in.filter (fun x ↦ x ∉ Λ q), (if x ∈ Λ q then cCell q else 1)) = 1 :=
        Finset.prod_eq_one fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
      rw [h1, h2, mul_one]
    · have hout_step : (∏ tn ∈ S_out, stepMulFin tn) = ∏ _tn ∈ S_out, c :=
        Finset.prod_congr rfl fun tn htn ↦ by simp [stepMulFin, (Finset.mem_filter.mp htn).2]
      rw [hout_step, Finset.prod_const]
  · have hcard_in : S_in.card = ∑ q : ι, N' q := by
      rw [hS_in_eq]
      have herase_biUnion : U_Λ.erase t_star =
          Finset.univ.biUnion (fun q : ι ↦ (Λ q).erase t_star) := by
        ext tn
        simp only [U_Λ, Finset.mem_erase, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hne, q, hq⟩ ↦ ⟨q, hne, hq⟩, fun ⟨q, hne, hq⟩ ↦ ⟨hne, q, hq⟩⟩
      rw [herase_biUnion, Finset.card_biUnion]
      intro q₁ hq₁ q₂ hq₂ hne
      exact (hΛ_disj hq₁ hq₂ hne).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
    have htot : S_in.card + S_out.card = S_lt.card :=
      Finset.card_filter_add_card_filter_not (· ∈ U_Λ)
    have hS_lt_le : S_lt.card ≤ T := (Finset.card_le_univ S_lt).trans (by simp)
    omega

private lemma volume_piece_le_of_adm {N N' d e f_card T : ℕ} {W : Type*}
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} (B : Matrix (Fin N) (Fin N') ℝ) (p : Finset (Fin N))
    (hC1 : ∀ w : W, ContDiff ℝ 1 (fun z ↦ f (z, w)))
    (hinj : ∀ w : W, Function.Injective (fun z ↦ f (z, w)))
    (hunc : ∀ w : W, IsComplementUncoupled p (fun z ↦ f (z, w)))
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hc_det : ∀ (z : Fin N → ℝ) (w : W), c < |partialJacobianDet p (fun z' ↦ f (z', w)) z|)
    {D : Fin d → Set (Fin #p → ℝ)} {E : Fin e → Set (Fin #(pᶜ) → ℝ)}
    {F : Fin f_card → Set W}
    (hD_ne : ∀ j, (D j).Nonempty)
    (hE_ne : ∀ k, (E k).Nonempty)
    (hF_ne : ∀ l, (F l).Nonempty)
    {R : Fin d → Fin e → Fin f_card → ℝ} (ŷ : Fin #(pᶜ) → ℝ)
    (uExt : ℕ → Fin N' → ℝ) (w : ℕ → W)
    {Λ : Fin d × Fin e × Fin f_card → Finset (Fin T)}
    (hΛ_disj : (↑(Finset.univ : Finset (Fin d × Fin e × Fin f_card)) : Set _).PairwiseDisjoint Λ)
    (hΛ_card : ∀ q : Fin d × Fin e × Fin f_card,
      (1 - R q.1 q.2.1 q.2.2) * (T : ℝ) ≤ ((Λ q).card : ℝ))
    (hU_ne : (Finset.univ.biUnion Λ).Nonempty)
    {pieceΛ : Set (Fin #p → ℝ)} (hpiece_meas : MeasurableSet pieceΛ)
    (hpiece_eq : ∀ x ∈ pieceΛ, ∀ (q : Fin d × Fin e × Fin f_card) (t : Fin T),
      t ∈ Λ q →
        sliceFlow f B p ŷ uExt w t x ∈ D q.1 ∧
          complTrajectory f B p ŷ uExt w t ∈ E q.2.1 ∧ w t ∈ F q.2.2) :
    let Idx := Fin d × Fin e × Fin f_card
    let cCell : Idx → ℝ := fun q ↦ cellInfDet p f (D q.1) (E q.2.1) (F q.2.2)
    let a : Idx → ℝ := fun q ↦ 1 - R q.1 q.2.1 q.2.2
    let r := 1 - ∑ q : Idx, a q
    let K := ∏ q : Idx, cCell q
    let P_pos := c ^ (r * (T : ℝ) + (Fintype.card Idx : ℝ)) *
      ∏ q : Idx, (cCell q) ^ (a q * (T : ℝ))
    let t_star := (Finset.univ.biUnion Λ).max' hU_ne
    MeasurableSet (sliceFlow f B p ŷ uExt w (t_star : ℕ) '' pieceΛ) ∧
      sliceFlow f B p ŷ uExt w (t_star : ℕ) '' pieceΛ ⊆ ⋃ j, D j ∧
      volume pieceΛ ≤
        ENNReal.ofReal (K * P_pos⁻¹) *
          volume (sliceFlow f B p ŷ uExt w (t_star : ℕ) '' pieceΛ) := by
  classical
  intro Idx cCell a r K P_pos t_star
  let φ := sliceFlow f B p ŷ uExt w
  let yTraj := complTrajectory f B p ŷ uExt w
  let U_Λ := Finset.univ.biUnion Λ
  have hc_le : ∀ q : Idx, c ≤ cCell q := fun q ↦
    le_cellInfDet (hD_ne q.1) (hE_ne q.2.1) (hF_ne q.2.2) fun z w' ↦ (hc_det z w').le
  have hc_pos_all : ∀ q : Idx, 0 < cCell q := fun q ↦ hc0.trans_le (hc_le q)
  have hP_pos : 0 < P_pos :=
    mul_pos (Real.rpow_pos_of_pos hc0 _)
      (Finset.prod_pos fun q _ ↦ Real.rpow_pos_of_pos (hc_pos_all q) _)
  have ht_mem : t_star ∈ U_Λ := Finset.max'_mem U_Λ hU_ne
  obtain ⟨q_star, -, hq_star⟩ := Finset.mem_biUnion.mp ht_mem
  have hsub_D : φ (t_star : ℕ) '' pieceΛ ⊆ ⋃ j, D j := by
    rintro _ ⟨x, hx, rfl⟩
    exact Set.mem_iUnion.mpr ⟨q_star.1, (hpiece_eq x hx q_star t_star hq_star).1⟩
  let stepMulFin : Fin T → ℝ := fun tn ↦
    if tn ∈ U_Λ then ∏ q : Idx, (if tn ∈ Λ q then cCell q else 1) else c
  have hstep_pos : ∀ tn, 0 < stepMulFin tn := by
    intro tn
    dsimp only [stepMulFin]
    split_ifs
    · refine Finset.prod_pos fun q _ ↦ ?_
      split_ifs
      · exact hc_pos_all q
      · exact zero_lt_one
    · exact hc0
  have hind : ∀ m : ℕ, m ≤ T →
      MeasurableSet (φ m '' pieceΛ) ∧
        ENNReal.ofReal (∏ tn ∈ Finset.univ.filter (fun tn : Fin T ↦ (tn : ℕ) < m),
          stepMulFin tn) * volume pieceΛ ≤ volume (φ m '' pieceΛ) := by
    intro m hm
    induction m with
    | zero =>
      have hφ0 : φ 0 = id := funext (sliceFlow_zero f B p ŷ uExt w)
      simp [hφ0, hpiece_meas]
    | succ m ih =>
      have hm_lt : m < T := Nat.lt_of_succ_le hm
      obtain ⟨hmeas_m, hvol_m⟩ := ih hm_lt.le
      let tm : Fin T := ⟨m, hm_lt⟩
      have himg_succ : φ (m + 1) '' pieceΛ =
          (fun z ↦ partialMap p (fun z' ↦ f (z', w m)) (yTraj m) z +
            coordProj p (B.mulVec (uExt m))) '' (φ m '' pieceΛ) := by
        rw [Set.image_image]
        exact Set.image_congr fun x _ ↦ sliceFlow_succ hunc ŷ uExt w m x
      have hg_cd := contDiff_partialMap p (yTraj m) (hC1 (w m))
      have hg_inj := injective_partialMap_of_isComplementUncoupled
        (hinj (w m)) (hunc (w m)) (yTraj m)
      have hone_step : MeasurableSet (φ (m + 1) '' pieceΛ) ∧
          ENNReal.ofReal (stepMulFin tm) * volume (φ m '' pieceΛ) ≤
            volume (φ (m + 1) '' pieceΛ) := by
        rw [himg_succ]
        rcases pieceΛ.eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
        · refine ⟨measurableSet_image_partialMap_add hg_cd hg_inj _ hmeas_m, ?_⟩
          simp [hemp]
        · by_cases htm : tm ∈ U_Λ
          · obtain ⟨q₀, -, hq₀⟩ := Finset.mem_biUnion.mp htm
            have hprod_eq : stepMulFin tm = cCell q₀ := by
              simp only [stepMulFin, htm, ↓reduceIte]
              rw [Finset.prod_eq_single q₀]
              · simp [hq₀]
              · intro q _ hne
                have hnot : tm ∉ Λ q :=
                  Finset.disjoint_left.mp
                    (hΛ_disj (Finset.mem_coe.mpr (Finset.mem_univ q₀))
                      (Finset.mem_coe.mpr (Finset.mem_univ q)) hne.symm) hq₀
                simp [hnot]
              · intro habs
                exact absurd (Finset.mem_univ q₀) habs
            have hx₀_q₀ := hpiece_eq x₀ hx₀ q₀ tm hq₀
            rw [hprod_eq]
            refine mul_volume_le_volume_image_partialMap_add hg_cd hg_inj _ hmeas_m ?_
            rintro _ ⟨x, hx, rfl⟩
            have hx_q₀ := hpiece_eq x hx q₀ tm hq₀
            exact cellInfDet_le_abs_det_partialMap p f hx_q₀.1 hx₀_q₀.2.1 hx₀_q₀.2.2
          · have hprod_eq : stepMulFin tm = c := by simp [stepMulFin, htm]
            rw [hprod_eq]
            refine mul_volume_le_volume_image_partialMap_add hg_cd hg_inj _ hmeas_m ?_
            intro z _
            exact abs_det_partialMap_ge_of_global hc_det (yTraj m) (w m) z
      refine ⟨hone_step.1, ?_⟩
      have hfilt_eq : Finset.univ.filter (fun tn : Fin T ↦ (tn : ℕ) < m + 1) =
          insert tm (Finset.univ.filter (fun tn : Fin T ↦ (tn : ℕ) < m)) := by
        ext tn
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hlt
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
          · exact Or.inr h1
          · exact Or.inl (Fin.ext h2)
        · rintro (rfl | h1)
          · exact Nat.lt_succ_self m
          · exact Nat.lt_succ_of_lt h1
      have hnot_mem : tm ∉ Finset.univ.filter (fun tn : Fin T ↦ (tn : ℕ) < m) := by simp [tm]
      rw [hfilt_eq, Finset.prod_insert hnot_mem, ENNReal.ofReal_mul (hstep_pos tm).le, mul_assoc]
      exact (by gcongr : ENNReal.ofReal (stepMulFin tm) * _ ≤ _).trans hone_step.2
  obtain ⟨hmeas_star, hvol_star⟩ := hind (t_star : ℕ) t_star.2.le
  refine ⟨hmeas_star, hsub_D, ?_⟩
  let S_lt := Finset.univ.filter (fun tn : Fin T ↦ (tn : ℕ) < (t_star : ℕ))
  obtain ⟨hprod_eval, hsum_counts⟩ := prod_stepMulFin_eq_and_sum_counts hΛ_disj hU_ne c cCell
  have hN_le : ∀ q : Idx, a q * (T : ℝ) ≤ ((((Λ q).erase t_star).card + 1 : ℕ) : ℝ) := fun q ↦
    (hΛ_card q).trans (by exact_mod_cast card_le_card_erase_add_one (Λ q) t_star)
  have hrpow_bound : P_pos ≤ K * (∏ tn ∈ S_lt, stepMulFin tn) := by
    rw [hprod_eval]
    exact rpow_bound_of_step_counts hc0 hc1 hc_le hN_le hsum_counts
  have hK_nonneg : 0 ≤ K := Finset.prod_nonneg fun q _ ↦ (hc_pos_all q).le
  have hmul_P : ENNReal.ofReal P_pos * volume pieceΛ ≤
      ENNReal.ofReal K * volume (φ (t_star : ℕ) '' pieceΛ) := by
    calc
      ENNReal.ofReal P_pos * volume pieceΛ
          ≤ ENNReal.ofReal (K * ∏ tn ∈ S_lt, stepMulFin tn) * volume pieceΛ := by
            have hle_of := ENNReal.ofReal_le_ofReal hrpow_bound
            gcongr
      _ = ENNReal.ofReal K * (ENNReal.ofReal (∏ tn ∈ S_lt, stepMulFin tn) * volume pieceΛ) := by
            rw [ENNReal.ofReal_mul hK_nonneg, mul_assoc]
      _ ≤ ENNReal.ofReal K * volume (φ (t_star : ℕ) '' pieceΛ) := by gcongr
  calc
    volume pieceΛ
        = ENNReal.ofReal (P_pos⁻¹ * P_pos) * volume pieceΛ := by
          rw [inv_mul_cancel₀ hP_pos.ne', ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal P_pos⁻¹ * (ENNReal.ofReal P_pos * volume pieceΛ) := by
          rw [ENNReal.ofReal_mul (inv_nonneg.mpr hP_pos.le), mul_assoc]
    _ ≤ ENNReal.ofReal P_pos⁻¹ * (ENNReal.ofReal K * volume (φ (t_star : ℕ) '' pieceΛ)) := by
          gcongr
    _ = ENNReal.ofReal (K * P_pos⁻¹) * volume (φ (t_star : ℕ) '' pieceΛ) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hP_pos.le), mul_comm P_pos⁻¹ K]

private lemma volume_spanning_slice_le {N N' d e f_card T : ℕ} {W : Type*}
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} (B : Matrix (Fin N) (Fin N') ℝ) (p : Finset (Fin N))
    (hC1 : ∀ w : W, ContDiff ℝ 1 (fun z ↦ f (z, w)))
    (hinj : ∀ w : W, Function.Injective (fun z ↦ f (z, w)))
    (hunc : ∀ w : W, IsComplementUncoupled p (fun z ↦ f (z, w)))
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hc_det : ∀ (z : Fin N → ℝ) (w : W), c < |partialJacobianDet p (fun z' ↦ f (z', w)) z|)
    {D : Fin d → Set (Fin #p → ℝ)} {E : Fin e → Set (Fin #(pᶜ) → ℝ)}
    {F : Fin f_card → Set W}
    (hD_meas : ∀ j, MeasurableSet (D j))
    (hD_disj : Pairwise fun j₁ j₂ ↦ Disjoint (D j₁) (D j₂))
    (hE_disj : Pairwise fun k₁ k₂ ↦ Disjoint (E k₁) (E k₂))
    (hF_disj : Pairwise fun l₁ l₂ ↦ Disjoint (F l₁) (F l₂))
    (hD_ne : ∀ j, (D j).Nonempty)
    (hE_ne : ∀ k, (E k).Nonempty)
    (hF_ne : ∀ l, (F l).Nonempty)
    {R : Fin d → Fin e → Fin f_card → ℝ} (ŷ : Fin #(pᶜ) → ℝ)
    (hT : 1 ≤ (∑ j, ∑ k, ∑ l, (1 - R j k l)) * (T : ℝ))
    (u : Fin T → Fin N' → ℝ) (w : ℕ → W) :
    let Idx := Fin d × Fin e × Fin f_card
    let cCell : Idx → ℝ := fun q ↦ cellInfDet p f (D q.1) (E q.2.1) (F q.2.2)
    let a : Idx → ℝ := fun q ↦ 1 - R q.1 q.2.1 q.2.2
    let r := 1 - ∑ q : Idx, a q
    let K := ∏ q : Idx, cCell q
    let P_pos := c ^ (r * (T : ℝ) + (Fintype.card Idx : ℝ)) *
      ∏ q : Idx, (cCell q) ^ (a q * (T : ℝ))
    volume {x : Fin #p → ℝ | ∀ j k l,
      1 - R j k l ≤ (T : ℝ)⁻¹ *
        ((cellVisitTimes f B p (D j) (E k) (F l)
          ((coordSplitEquiv p).symm (x, ŷ)) (extendControl u) w T).card : ℝ)} ≤
      ENNReal.ofReal (K * P_pos⁻¹) * ((T : ℝ≥0∞) * volume (⋃ j, D j)) := by
  classical
  intro Idx cCell a r K P_pos
  have hT_pos : 0 < (T : ℝ) := by
    by_contra hle
    have hT0 : T = 0 := by
      have : (T : ℝ) ≤ 0 := not_lt.mp hle
      exact_mod_cast le_antisymm this (Nat.cast_nonneg T)
    rw [hT0, Nat.cast_zero, mul_zero] at hT
    linarith
  let uExt := extendControl u
  let φ : ℕ → (Fin #p → ℝ) → (Fin #p → ℝ) := sliceFlow f B p ŷ uExt w
  let yTraj : ℕ → (Fin #(pᶜ) → ℝ) := complTrajectory f B p ŷ uExt w
  let Λ_of : (Fin #p → ℝ) → Idx → Finset (Fin T) := fun x q ↦
    Finset.univ.filter fun t : Fin T ↦
      φ t x ∈ D q.1 ∧ yTraj t ∈ E q.2.1 ∧ w t ∈ F q.2.2
  have hΛ_disj : ∀ x, (↑(Finset.univ : Finset Idx) : Set Idx).PairwiseDisjoint (Λ_of x) := by
    intro x q₁ _ q₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht₁ ht₂
    simp only [Λ_of, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    apply hne
    have hj : q₁.1 = q₂.1 := by
      by_contra h1
      exact Set.disjoint_left.mp (hD_disj h1) ht₁.1 ht₂.1
    have hk : q₁.2.1 = q₂.2.1 := by
      by_contra h2
      exact Set.disjoint_left.mp (hE_disj h2) ht₁.2.1 ht₂.2.1
    have hl : q₁.2.2 = q₂.2.2 := by
      by_contra h3
      exact Set.disjoint_left.mp (hF_disj h3) ht₁.2.2 ht₂.2.2
    exact Prod.ext hj (Prod.ext hk hl)
  let adm : Finset (Idx → Finset (Fin T)) :=
    Finset.univ.filter fun Λ : Idx → Finset (Fin T) ↦
      (↑(Finset.univ : Finset Idx) : Set Idx).PairwiseDisjoint Λ ∧
        ∀ q : Idx, a q * (T : ℝ) ≤ ((Λ q).card : ℝ)
  let piece : (Idx → Finset (Fin T)) → Set (Fin #p → ℝ) := fun Λ ↦ {x | Λ_of x = Λ}
  have hpiece_meas : ∀ Λ, MeasurableSet (piece Λ) := by
    intro Λ
    have heq : piece Λ = ⋂ (q : Idx) (t : Fin T),
        if t ∈ Λ q then
          {x | φ t x ∈ D q.1 ∧ yTraj t ∈ E q.2.1 ∧ w t ∈ F q.2.2}
        else
          {x | φ t x ∈ D q.1 ∧ yTraj t ∈ E q.2.1 ∧ w t ∈ F q.2.2}ᶜ := by
      ext x
      simp only [piece, Set.mem_ofPred_eq, funext_iff, Finset.ext_iff, Λ_of, Finset.mem_filter,
        Finset.mem_univ, true_and, Set.mem_iInter]
      refine forall₂_congr fun q t ↦ ?_
      by_cases ht : t ∈ Λ q <;> simp [ht]
    rw [heq]
    refine MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun t ↦ ?_
    have hφ_meas : Measurable (φ t) := (contDiff_sliceFlow B p hC1 ŷ uExt w t).continuous.measurable
    have hhit : MeasurableSet {x | φ t x ∈ D q.1 ∧ yTraj t ∈ E q.2.1 ∧ w t ∈ F q.2.2} :=
      ((hD_meas q.1).preimage hφ_meas).inter (MeasurableSet.const _)
    by_cases ht : t ∈ Λ q <;> simp [ht, hhit, hhit.compl]
  have hpiece_disj : Pairwise fun Λ₁ Λ₂ ↦ Disjoint (piece Λ₁) (piece Λ₂) := by
    intro Λ₁ Λ₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)
  have hcover : {x : Fin #p → ℝ | ∀ j k l,
      1 - R j k l ≤ (T : ℝ)⁻¹ *
        ((cellVisitTimes f B p (D j) (E k) (F l)
          ((coordSplitEquiv p).symm (x, ŷ)) uExt w T).card : ℝ)} ⊆
      ⋃ Λ ∈ adm, piece Λ := by
    intro x hx
    refine Set.mem_iUnion₂.mpr ⟨Λ_of x, ?_, rfl⟩
    simp only [adm, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hΛ_disj x, fun q ↦ ?_⟩
    have hxq := hx q.1 q.2.1 q.2.2
    have hcard_eq :
        cellVisitTimes f B p (D q.1) (E q.2.1) (F q.2.2)
          ((coordSplitEquiv p).symm (x, ŷ)) uExt w T = Λ_of x q := by
      ext t
      rw [mem_cellVisitTimes_iff]
      dsimp only [Λ_of]
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, φ, yTraj, sliceFlow_def,
        coordProj_compl_openLoopState_eq_complTrajectory hunc ŷ uExt w t x]
    rw [hcard_eq] at hxq
    have hmul := mul_le_mul_of_nonneg_left hxq hT_pos.le
    rw [mul_inv_cancel_left₀ hT_pos.ne'] at hmul
    simpa only [mul_comm] using hmul
  have hU_ne : ∀ Λ ∈ adm, (Finset.univ.biUnion Λ).Nonempty := by
    intro Λ hΛ
    have hΛ' : (↑(Finset.univ : Finset Idx) : Set Idx).PairwiseDisjoint Λ ∧
        ∀ q : Idx, a q * (T : ℝ) ≤ ((Λ q).card : ℝ) :=
      (Finset.mem_filter.mp hΛ).2
    have hcard_ge : 1 ≤ ((Finset.univ.biUnion Λ).card : ℝ) := by
      rw [Finset.card_biUnion hΛ'.1, Nat.cast_sum]
      calc
        (1 : ℝ) ≤ (∑ j, ∑ k, ∑ l, (1 - R j k l)) * (T : ℝ) := hT
        _ = (∑ q : Idx, a q) * (T : ℝ) := by rw [triple_sum_eq_prod_sum]
        _ = ∑ q : Idx, a q * (T : ℝ) := Finset.sum_mul _ _ _
        _ ≤ ∑ q : Idx, ((Λ q).card : ℝ) := Finset.sum_le_sum fun q _ ↦ hΛ'.2 q
    exact Finset.card_pos.mp (by exact_mod_cast hcard_ge)
  let tStar : (Λ : Idx → Finset (Fin T)) → Λ ∈ adm → Fin T :=
    fun Λ hΛ ↦ (Finset.univ.biUnion Λ).max' (hU_ne Λ hΛ)
  have hpiece_bound : ∀ (Λ : Idx → Finset (Fin T)) (hΛ : Λ ∈ adm),
      MeasurableSet (φ (tStar Λ hΛ : ℕ) '' piece Λ) ∧
        φ (tStar Λ hΛ : ℕ) '' piece Λ ⊆ ⋃ j, D j ∧
        volume (piece Λ) ≤
          ENNReal.ofReal (K * P_pos⁻¹) * volume (φ (tStar Λ hΛ : ℕ) '' piece Λ) := by
    intro Λ hΛ
    have hΛ' := (Finset.mem_filter.mp hΛ).2
    refine volume_piece_le_of_adm B p hC1 hinj hunc hc0 hc1 hc_det
      hD_ne hE_ne hF_ne ŷ uExt w hΛ'.1 hΛ'.2 (hU_ne Λ hΛ) (hpiece_meas Λ) ?_
    intro x hx q t ht
    have hx_mem : t ∈ Λ_of x q := by rwa [hx]
    simpa only [Λ_of, Finset.mem_filter, Finset.mem_univ, true_and] using hx_mem
  calc
    volume {x : Fin #p → ℝ | ∀ j k l,
        1 - R j k l ≤ (T : ℝ)⁻¹ *
          ((cellVisitTimes f B p (D j) (E k) (F l)
            ((coordSplitEquiv p).symm (x, ŷ)) uExt w T).card : ℝ)}
        ≤ volume (⋃ Λ ∈ adm, piece Λ) := measure_mono hcover
    _ ≤ ∑ Λ ∈ adm, volume (piece Λ) := measure_biUnion_finset_le adm piece
    _ = ∑ Λ ∈ adm.attach, volume (piece Λ.1) :=
        (Finset.sum_attach adm fun Λ ↦ volume (piece Λ)).symm
    _ ≤ ∑ Λ ∈ adm.attach,
          ENNReal.ofReal (K * P_pos⁻¹) * volume (φ (tStar Λ.1 Λ.2 : ℕ) '' piece Λ.1) :=
        Finset.sum_le_sum fun Λ _ ↦ (hpiece_bound Λ.1 Λ.2).2.2
    _ = ENNReal.ofReal (K * P_pos⁻¹) *
          ∑ Λ ∈ adm.attach, volume (φ (tStar Λ.1 Λ.2 : ℕ) '' piece Λ.1) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal (K * P_pos⁻¹) * ((T : ℝ≥0∞) * volume (⋃ j, D j)) := by
        gcongr
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun Λ : {Λ // Λ ∈ adm} ↦ tStar Λ.1 Λ.2)
          (t := (Finset.univ : Finset (Fin T))) (fun _ _ ↦ Finset.mem_univ _)]
        calc
          (∑ t₀ ∈ (Finset.univ : Finset (Fin T)),
              ∑ Λ ∈ adm.attach.filter (fun Λ ↦ tStar Λ.1 Λ.2 = t₀),
                volume (φ (tStar Λ.1 Λ.2 : ℕ) '' piece Λ.1))
              ≤ ∑ _t₀ ∈ (Finset.univ : Finset (Fin T)), volume (⋃ j, D j) := by
                refine Finset.sum_le_sum fun t₀ _ ↦ ?_
                let fib := adm.attach.filter (fun Λ ↦ tStar Λ.1 Λ.2 = t₀)
                have hfib_eq :
                    (∑ Λ ∈ fib, volume (φ (tStar Λ.1 Λ.2 : ℕ) '' piece Λ.1)) =
                      ∑ Λ ∈ fib, volume (φ (t₀ : ℕ) '' piece Λ.1) := by
                  refine Finset.sum_congr rfl fun Λ hΛ ↦ ?_
                  rw [(Finset.mem_filter.mp hΛ).2]
                rw [hfib_eq, ← measure_biUnion_finset]
                · refine measure_mono (Set.iUnion₂_subset fun Λ hΛ ↦ ?_)
                  have hsub := (hpiece_bound Λ.1 Λ.2).2.1
                  rwa [(Finset.mem_filter.mp hΛ).2] at hsub
                · intro Λ₁ _ Λ₂ _ hne
                  have hne1 : Λ₁.1 ≠ Λ₂.1 := fun h ↦ hne (Subtype.ext h)
                  have hinj_φ := injective_sliceFlow B p hinj hunc ŷ uExt w (t₀ : ℕ)
                  rw [Function.onFun, Set.disjoint_left]
                  rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
                  exact Set.disjoint_left.mp (hpiece_disj hne1) hx₁ (hinj_φ heq ▸ hx₂)
                · intro Λ hΛ
                  have hm := (hpiece_bound Λ.1 Λ.2).1
                  rwa [(Finset.mem_filter.mp hΛ).2] at hm
          _ = (T : ℝ≥0∞) * volume (⋃ j, D j) := by
                simp

/-- **Finite-horizon spanning cardinality and volume growth bound**: if a measurable event
`A_event ⊆ (ℕ → W) × (Fin #p → ℝ)` has `(ν_seq.prod π₀_p).real A_event ≥ 1 - ρ` under a marginal
`π₀_p ≤ ENNReal.ofReal M • volume` and is covered up to horizon `T` by a finite control codebook
`S_T` achieving empirical cell-visit frequencies `≥ 1 - R j k l`, then `(1 - ρ) / M` is bounded
above by the spanning-set volume expansion product. -/
theorem spanning_finset_card_volume_bound {N N' d e f_card : ℕ} {W : Type*}
    [MeasurableSpace W] {f : (Fin N → ℝ) × W → (Fin N → ℝ)}
    (B : Matrix (Fin N) (Fin N') ℝ) (p : Finset (Fin N))
    (ν_seq : Measure (ℕ → W)) [IsProbabilityMeasure ν_seq]
    (π₀_p : Measure (Fin #p → ℝ)) {M : ℝ} (hM : 0 < M)
    (hπ₀_le : π₀_p ≤ ENNReal.ofReal M • volume)
    (hf : Measurable f)
    (hC1 : ∀ w : W, ContDiff ℝ 1 (fun z ↦ f (z, w)))
    (hinj : ∀ w : W, Function.Injective (fun z ↦ f (z, w)))
    (hunc : ∀ w : W, IsComplementUncoupled p (fun z ↦ f (z, w)))
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hc_det : ∀ (z : Fin N → ℝ) (w : W),
      c < |partialJacobianDet p (fun z' ↦ f (z', w)) z|)
    {D : Fin d → Set (Fin #p → ℝ)} {E : Fin e → Set (Fin #(pᶜ) → ℝ)}
    {F : Fin f_card → Set W}
    (hD_meas : ∀ j, MeasurableSet (D j))
    (hE_meas : ∀ k, MeasurableSet (E k))
    (hF_meas : ∀ l, MeasurableSet (F l))
    (hD_disj : Pairwise fun j₁ j₂ ↦ Disjoint (D j₁) (D j₂))
    (hE_disj : Pairwise fun k₁ k₂ ↦ Disjoint (E k₁) (E k₂))
    (hF_disj : Pairwise fun l₁ l₂ ↦ Disjoint (F l₁) (F l₂))
    (hD_ne : ∀ j, (D j).Nonempty)
    (hE_ne : ∀ k, (E k).Nonempty)
    (hF_ne : ∀ l, (F l).Nonempty)
    (hD_vol : volume (⋃ j, D j) < ⊤)
    {R : Fin d → Fin e → Fin f_card → ℝ}
    (ŷ : Fin #(pᶜ) → ℝ) {T : ℕ}
    (hT : 1 ≤ (∑ j, ∑ k, ∑ l, (1 - R j k l)) * (T : ℝ))
    (S_T : Finset (Fin T → Fin N' → ℝ))
    {A_event : Set ((ℕ → W) × (Fin #p → ℝ))} (hA_meas : MeasurableSet A_event)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hA_prob : 1 - ρ ≤ (ν_seq.prod π₀_p).real A_event)
    (hA_span : ∀ w x, (w, x) ∈ A_event → ∃ u ∈ S_T, ∀ j k l,
      1 - R j k l ≤ (T : ℝ)⁻¹ *
        ((cellVisitTimes f B p (D j) (E k) (F l)
          ((coordSplitEquiv p).symm (x, ŷ)) (extendControl u) w T).card : ℝ)) :
    let r := 1 - ∑ j : Fin d, ∑ k : Fin e, ∑ l : Fin f_card, (1 - R j k l)
    (1 - ρ) / M ≤
      (S_T.card : ℝ) * (T : ℝ) * (volume.real (⋃ j, D j)) *
        (∏ j : Fin d, ∏ k : Fin e, ∏ l : Fin f_card, cellInfDet p f (D j) (E k) (F l)) *
        c ^ (-(r * (T : ℝ) + (d * e * f_card : ℝ))) *
        ∏ j : Fin d, ∏ k : Fin e, ∏ l : Fin f_card,
          (cellInfDet p f (D j) (E k) (F l)) ^ (-((1 - R j k l) * (T : ℝ))) := by
  intro r
  have h1mρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hA_ne_top : (ν_seq.prod π₀_p) A_event ≠ ⊤ := by
    intro htop
    rw [measureReal_def, htop, ENNReal.toReal_top] at hA_prob
    linarith
  have hofReal_prob : ENNReal.ofReal (1 - ρ) ≤ (ν_seq.prod π₀_p) A_event := by
    rw [← ENNReal.ofReal_toReal hA_ne_top]
    exact ENNReal.ofReal_le_ofReal hA_prob
  let A_prod : (Fin T → Fin N' → ℝ) → Set ((ℕ → W) × (Fin #p → ℝ)) := fun u ↦
    {wx | ∀ j k l,
      1 - R j k l ≤ (T : ℝ)⁻¹ *
        ((cellVisitTimes f B p (D j) (E k) (F l)
          ((coordSplitEquiv p).symm (wx.2, ŷ)) (extendControl u) wx.1 T).card : ℝ)}
  have hA_sub : A_event ⊆ ⋃ u ∈ S_T, A_prod u := by
    rintro ⟨w, x⟩ hwx
    obtain ⟨u, huS, hu⟩ := hA_span w x hwx
    exact Set.mem_iUnion₂.mpr ⟨u, huS, hu⟩
  let Idx := Fin d × Fin e × Fin f_card
  let cCell : Idx → ℝ := fun q ↦ cellInfDet p f (D q.1) (E q.2.1) (F q.2.2)
  let a : Idx → ℝ := fun q ↦ 1 - R q.1 q.2.1 q.2.2
  let r' := 1 - ∑ q : Idx, a q
  let K := ∏ q : Idx, cCell q
  let P_pos := c ^ (r' * (T : ℝ) + (Fintype.card Idx : ℝ)) *
    ∏ q : Idx, (cCell q) ^ (a q * (T : ℝ))
  have hc_pos_all : ∀ q : Idx, 0 < cCell q := fun q ↦
    cellInfDet_pos (hD_ne q.1) (hE_ne q.2.1) (hF_ne q.2.2) hc0 hc_det
  have hK_nonneg : 0 ≤ K := Finset.prod_nonneg fun q _ ↦ (hc_pos_all q).le
  have hP_pos : 0 < P_pos :=
    mul_pos (Real.rpow_pos_of_pos hc0 _)
      (Finset.prod_pos fun q _ ↦ Real.rpow_pos_of_pos (hc_pos_all q) _)
  let B_slice : ℝ≥0∞ := ENNReal.ofReal (K * P_pos⁻¹) * ((T : ℝ≥0∞) * volume (⋃ j, D j))
  have htonelli_le : ∀ u ∈ S_T, (ν_seq.prod volume) (A_prod u) ≤ B_slice := by
    intro u _
    have hmeas_u := measurableSet_spanning_prod hf B p ŷ hD_meas hE_meas hF_meas R u
    rw [Measure.prod_apply hmeas_u]
    calc
      (∫⁻ w, volume (Prod.mk w ⁻¹' A_prod u) ∂ν_seq)
          ≤ ∫⁻ _w, B_slice ∂ν_seq :=
            lintegral_mono fun w ↦
              volume_spanning_slice_le B p hC1 hinj hunc hc0 hc1 hc_det
                hD_meas hD_disj hE_disj hF_disj hD_ne hE_ne hF_ne ŷ hT u w
      _ = B_slice := by simp
  have hprod_le :
      ENNReal.ofReal (1 - ρ) ≤ ENNReal.ofReal M * ((S_T.card : ℝ≥0∞) * B_slice) := by
    calc
      ENNReal.ofReal (1 - ρ)
          ≤ (ν_seq.prod π₀_p) A_event := hofReal_prob
      _ ≤ ∫⁻ w, π₀_p (Prod.mk w ⁻¹' A_event) ∂ν_seq := Measure.prod_apply_le hA_meas
      _ ≤ ∫⁻ w, ENNReal.ofReal M * volume (Prod.mk w ⁻¹' A_event) ∂ν_seq := by
            refine lintegral_mono fun w ↦ ?_
            have hle_w := Measure.le_iff.mp hπ₀_le (Prod.mk w ⁻¹' A_event)
              (hA_meas.preimage measurable_prodMk_left)
            simpa only [smul_apply, smul_eq_mul] using hle_w
      _ = ENNReal.ofReal M * ∫⁻ w, volume (Prod.mk w ⁻¹' A_event) ∂ν_seq :=
            lintegral_const_mul _ (measurable_measure_prodMk_left hA_meas)
      _ = ENNReal.ofReal M * (ν_seq.prod volume) A_event := by
            rw [Measure.prod_apply hA_meas]
      _ ≤ ENNReal.ofReal M * (ν_seq.prod volume) (⋃ u ∈ S_T, A_prod u) := by
            have hsub_meas := measure_mono (μ := ν_seq.prod volume) hA_sub
            gcongr
      _ ≤ ENNReal.ofReal M * ∑ u ∈ S_T, (ν_seq.prod volume) (A_prod u) := by
            have hbi := measure_biUnion_finset_le (μ := ν_seq.prod volume) S_T A_prod
            gcongr
      _ ≤ ENNReal.ofReal M * ∑ _u ∈ S_T, B_slice := by
            have hsum_b := Finset.sum_le_sum htonelli_le
            gcongr
      _ = ENNReal.ofReal M * ((S_T.card : ℝ≥0∞) * B_slice) := by simp
  have hvol_eq : volume (⋃ j, D j) = ENNReal.ofReal (volume.real (⋃ j, D j)) := by
    rw [measureReal_def, ENNReal.ofReal_toReal hD_vol.ne]
  let RHS_val : ℝ :=
    (S_T.card : ℝ) * (T : ℝ) * (volume.real (⋃ j, D j)) * K * P_pos⁻¹
  have hRHS_nonneg : 0 ≤ RHS_val :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      measureReal_nonneg) hK_nonneg) (inv_nonneg.mpr hP_pos.le)
  have hofReal_rhs :
      ENNReal.ofReal M * ((S_T.card : ℝ≥0∞) * B_slice) = ENNReal.ofReal (M * RHS_val) := by
    have hKp_nonneg : 0 ≤ K * P_pos⁻¹ := mul_nonneg hK_nonneg (inv_nonneg.mpr hP_pos.le)
    dsimp only [B_slice, RHS_val]
    rw [hvol_eq, ← ENNReal.ofReal_natCast T, ← ENNReal.ofReal_natCast S_T.card,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg T),
      ← ENNReal.ofReal_mul hKp_nonneg,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg S_T.card),
      ← ENNReal.ofReal_mul hM.le]
    congr 1
    ring
  rw [hofReal_rhs] at hprod_le
  have hreal_le : 1 - ρ ≤ M * RHS_val :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM.le hRHS_nonneg)).mp hprod_le
  have hdiv_le : (1 - ρ) / M ≤ RHS_val := (div_le_iff₀ hM).mpr (by linarith)
  have hRHS_eq : RHS_val =
      (S_T.card : ℝ) * (T : ℝ) * (volume.real (⋃ j, D j)) *
        (∏ j : Fin d, ∏ k : Fin e, ∏ l : Fin f_card, cellInfDet p f (D j) (E k) (F l)) *
        c ^ (-(r * (T : ℝ) + (d * e * f_card : ℝ))) *
        ∏ j : Fin d, ∏ k : Fin e, ∏ l : Fin f_card,
          (cellInfDet p f (D j) (E k) (F l)) ^ (-((1 - R j k l) * (T : ℝ))) := by
    have hr_eq : r' = r := by
      dsimp only [r', r, a]
      rw [triple_sum_eq_prod_sum]
    have hcard_idx : (Fintype.card Idx : ℝ) = (d * e * f_card : ℝ) := by
      simp [Idx, mul_assoc]
    have hK_eq : K = ∏ j : Fin d, ∏ k : Fin e, ∏ l : Fin f_card,
        cellInfDet p f (D j) (E k) (F l) := by
      dsimp only [K, cCell]
      exact (triple_prod_eq_prod_prod (fun j k l ↦ cellInfDet p f (D j) (E k) (F l))).symm
    have hP_inv : P_pos⁻¹ =
        c ^ (-(r * (T : ℝ) + (d * e * f_card : ℝ))) *
          ∏ j : Fin d, ∏ k : Fin e, ∏ l : Fin f_card,
            (cellInfDet p f (D j) (E k) (F l)) ^ (-((1 - R j k l) * (T : ℝ))) := by
      dsimp only [P_pos]
      rw [mul_inv, hr_eq, hcard_idx, ← Real.rpow_neg hc0.le, ← Finset.prod_inv_distrib,
        triple_prod_eq_prod_prod]
      congr 1
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      rw [← Real.rpow_neg (hc_pos_all q).le]
    dsimp only [RHS_val]
    rw [hK_eq, hP_inv]
    ring
  rwa [hRHS_eq] at hdiv_le

private lemma sq_div_four_le_two_rpow {η : ℝ} (hη : 0 < η) {T : ℕ} (hT1 : 1 ≤ T) :
    (η * Real.log 2) ^ 2 * (T : ℝ) ^ 2 / 4 ≤ (2 : ℝ) ^ (η * (T : ℝ)) := by
  let x := (η * Real.log 2) * (T : ℝ)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hx_nonneg : 0 ≤ x := by positivity
  have hexp_half : 1 + x / 2 ≤ Real.exp (x / 2) := by
    linarith [Real.add_one_le_exp (x / 2)]
  have hsq : x ^ 2 / 4 ≤ Real.exp x := by
    have h1 : x ^ 2 / 4 ≤ (1 + x / 2) * (1 + x / 2) := by nlinarith
    have h2 : (1 + x / 2) * (1 + x / 2) ≤ Real.exp (x / 2) * Real.exp (x / 2) :=
      mul_le_mul hexp_half hexp_half (by linarith) (Real.exp_nonneg _)
    have h3 : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
      rw [← Real.exp_add, add_halves]
    linarith
  have hrpow : (2 : ℝ) ^ (η * (T : ℝ)) = Real.exp x := by
    rw [Real.rpow_def_of_pos zero_lt_two]
    congr 1
    dsimp only [x]
    ring
  rw [hrpow]
  calc
    (η * Real.log 2) ^ 2 * (T : ℝ) ^ 2 / 4 = x ^ 2 / 4 := by
      dsimp only [x]
      ring
    _ ≤ Real.exp x := hsq

/-- **Asymptotic logarithmic partition sum bound**: if for every `η > 0`, all sufficiently large
horizons `T` admit a spanning control codebook `S_T` of cardinality at most
`2 ^ (T * (C_bound + η))` on an event of `(ν_seq.prod π₀_p)`-probability at least `1 - ρ`, then
`∑_{j, k, l} (1 - R j k l) * log₂ c_{j, k, l} + r * log₂ c ≤ C_bound`. -/
theorem partition_sum_le_of_card_bound {N N' d e f_card : ℕ} {W : Type*}
    [MeasurableSpace W] {f : (Fin N → ℝ) × W → (Fin N → ℝ)}
    (B : Matrix (Fin N) (Fin N') ℝ) (p : Finset (Fin N))
    (ν_seq : Measure (ℕ → W)) [IsProbabilityMeasure ν_seq]
    (π₀_p : Measure (Fin #p → ℝ)) {M : ℝ} (hM : 0 < M)
    (hπ₀_le : π₀_p ≤ ENNReal.ofReal M • volume)
    (hf : Measurable f)
    (hC1 : ∀ w : W, ContDiff ℝ 1 (fun z ↦ f (z, w)))
    (hinj : ∀ w : W, Function.Injective (fun z ↦ f (z, w)))
    (hunc : ∀ w : W, IsComplementUncoupled p (fun z ↦ f (z, w)))
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hc_det : ∀ (z : Fin N → ℝ) (w : W),
      c < |partialJacobianDet p (fun z' ↦ f (z', w)) z|)
    {D : Fin d → Set (Fin #p → ℝ)} {E : Fin e → Set (Fin #(pᶜ) → ℝ)}
    {F : Fin f_card → Set W}
    (hD_meas : ∀ j, MeasurableSet (D j))
    (hE_meas : ∀ k, MeasurableSet (E k))
    (hF_meas : ∀ l, MeasurableSet (F l))
    (hD_disj : Pairwise fun j₁ j₂ ↦ Disjoint (D j₁) (D j₂))
    (hE_disj : Pairwise fun k₁ k₂ ↦ Disjoint (E k₁) (E k₂))
    (hF_disj : Pairwise fun l₁ l₂ ↦ Disjoint (F l₁) (F l₂))
    (hD_ne : ∀ j, (D j).Nonempty)
    (hE_ne : ∀ k, (E k).Nonempty)
    (hF_ne : ∀ l, (F l).Nonempty)
    (hD_vol : volume (⋃ j, D j) < ⊤)
    {R : Fin d → Fin e → Fin f_card → ℝ}
    (hR_pos : 0 < ∑ j, ∑ k, ∑ l, (1 - R j k l))
    (ŷ : Fin #(pᶜ) → ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) {C_bound : ℝ}
    (hcard : ∀ η : ℝ, 0 < η → ∀ᶠ T : ℕ in atTop,
      ∃ (S_T : Finset (Fin T → Fin N' → ℝ)) (A_event : Set ((ℕ → W) × (Fin #p → ℝ))),
        MeasurableSet A_event ∧
          1 - ρ ≤ (ν_seq.prod π₀_p).real A_event ∧
          (S_T.card : ℝ) ≤ (2 : ℝ) ^ ((T : ℝ) * (C_bound + η)) ∧
          ∀ w x, (w, x) ∈ A_event → ∃ u ∈ S_T, ∀ j k l,
            1 - R j k l ≤ (T : ℝ)⁻¹ *
              ((cellVisitTimes f B p (D j) (E k) (F l)
                ((coordSplitEquiv p).symm (x, ŷ)) (extendControl u) w T).card : ℝ)) :
    let r := 1 - ∑ j : Fin d, ∑ k : Fin e, ∑ l : Fin f_card, (1 - R j k l)
    ∑ j : Fin d, ∑ k : Fin e, ∑ l : Fin f_card,
        (1 - R j k l) * Real.logb 2 (cellInfDet p f (D j) (E k) (F l)) +
      r * Real.logb 2 c ≤ C_bound := by
  intro r
  let Idx := Fin d × Fin e × Fin f_card
  let cCell : Idx → ℝ := fun q ↦ cellInfDet p f (D q.1) (E q.2.1) (F q.2.2)
  let a : Idx → ℝ := fun q ↦ 1 - R q.1 q.2.1 q.2.2
  let S_R := ∑ j : Fin d, ∑ k : Fin e, ∑ l : Fin f_card, (1 - R j k l)
  let L := ∑ j : Fin d, ∑ k : Fin e, ∑ l : Fin f_card,
      (1 - R j k l) * Real.logb 2 (cellInfDet p f (D j) (E k) (F l)) +
    r * Real.logb 2 c
  by_contra hlt_not
  have hlt : C_bound < L := not_le.mp hlt_not
  let η := (L - C_bound) / 2
  have hη : 0 < η := by dsimp only [η]; linarith
  have hc_pos_all : ∀ q : Idx, 0 < cCell q := fun q ↦
    cellInfDet_pos (hD_ne q.1) (hE_ne q.2.1) (hF_ne q.2.2) hc0 hc_det
  let V := volume.real (⋃ j, D j)
  let K := ∏ j : Fin d, ∏ k : Fin e, ∏ l : Fin f_card, cellInfDet p f (D j) (E k) (F l)
  have hK_nonneg : 0 ≤ K := by
    dsimp only [K]
    rw [triple_prod_eq_prod_prod]
    exact Finset.prod_nonneg fun q _ ↦ (hc_pos_all q).le
  let C₀ := V * K * (2 : ℝ) ^ (-(d * e * f_card : ℝ) * Real.logb 2 c)
  have hC₀_nonneg : 0 ≤ C₀ :=
    mul_nonneg (mul_nonneg measureReal_nonneg hK_nonneg) (Real.rpow_nonneg zero_le_two _)
  let α := η * Real.log 2
  have hα_pos : 0 < α := mul_pos hη (Real.log_pos one_lt_two)
  have hprob_div_pos : 0 < (1 - ρ) / M := div_pos (sub_pos.mpr hρ.2) hM
  let T_thresh : ℕ :=
    max 1 (max (Nat.ceil (1 / S_R)) (Nat.ceil ((4 * C₀ / α ^ 2) / ((1 - ρ) / M) + 1)))
  have hev_large : ∀ᶠ T : ℕ in atTop, T_thresh ≤ T := eventually_ge_atTop T_thresh
  obtain ⟨T, hT_ge, S_T, A_event, hA_meas, hA_prob, hS_card, hA_span⟩ :=
    (hev_large.and (hcard η hη)).exists
  have hT1 : 1 ≤ T := le_trans (le_max_left _ _) hT_ge
  have hT_pos : 0 < (T : ℝ) := by exact_mod_cast hT1
  have hT_SR : 1 ≤ S_R * (T : ℝ) := by
    have hceil : Nat.ceil (1 / S_R) ≤ T :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT_ge
    have hle_T : 1 / S_R ≤ (T : ℝ) := Nat.ceil_le.mp hceil
    have hmul := mul_le_mul_of_nonneg_left hle_T hR_pos.le
    rwa [mul_one_div_cancel hR_pos.ne'] at hmul
  have hspan_bound := spanning_finset_card_volume_bound B p ν_seq π₀_p hM hπ₀_le
    hf hC1 hinj hunc hc0 hc1 hc_det hD_meas hE_meas hF_meas
    hD_disj hE_disj hF_disj hD_ne hE_ne hF_ne hD_vol ŷ hT_SR S_T hA_meas hρ hA_prob hA_span
  have hrpow_base : ∀ {x : ℝ}, 0 < x → ∀ s : ℝ, x ^ s = (2 : ℝ) ^ (Real.logb 2 x * s) := by
    intro x hx s
    conv_lhs => rw [← Real.rpow_logb zero_lt_two (by norm_num : (2 : ℝ) ≠ 1) hx]
    rw [← Real.rpow_mul zero_le_two]
  have hc_term : c ^ (-(r * (T : ℝ) + (d * e * f_card : ℝ))) =
      (2 : ℝ) ^ (-(d * e * f_card : ℝ) * Real.logb 2 c) *
        (2 : ℝ) ^ (-(r * (T : ℝ) * Real.logb 2 c)) := by
    rw [hrpow_base hc0, ← Real.rpow_add zero_lt_two]
    congr 1
    ring
  have hprod_term :
      (∏ j : Fin d, ∏ k : Fin e, ∏ l : Fin f_card,
        (cellInfDet p f (D j) (E k) (F l)) ^ (-((1 - R j k l) * (T : ℝ)))) =
      (2 : ℝ) ^ (-(∑ j : Fin d, ∑ k : Fin e, ∑ l : Fin f_card,
        (1 - R j k l) * Real.logb 2 (cellInfDet p f (D j) (E k) (F l))) * (T : ℝ)) := by
    rw [triple_prod_eq_prod_prod, triple_sum_eq_prod_sum]
    have hcongr :
        (∏ q : Idx,
          (cellInfDet p f (D q.1) (E q.2.1) (F q.2.2)) ^
            (-((1 - R q.1 q.2.1 q.2.2) * (T : ℝ)))) =
        ∏ q : Idx, (2 : ℝ) ^ (-(a q * Real.logb 2 (cCell q) * (T : ℝ))) := by
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      change (cCell q) ^ (-(a q * (T : ℝ))) = _
      rw [hrpow_base (hc_pos_all q)]
      congr 1
      ring
    rw [hcongr, finset_prod_rpow zero_lt_two]
    congr 1
    dsimp only [a, cCell]
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
    ring
  have hupper_T : (1 - ρ) / M ≤ C₀ * (T : ℝ) * (2 : ℝ) ^ (-(η * (T : ℝ))) := by
    have htail_pos : 0 ≤ (T : ℝ) * V * K *
        c ^ (-(r * (T : ℝ) + (d * e * f_card : ℝ))) *
        ∏ j : Fin d, ∏ k : Fin e, ∏ l : Fin f_card,
          (cellInfDet p f (D j) (E k) (F l)) ^ (-((1 - R j k l) * (T : ℝ))) := by
      refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hT_pos.le measureReal_nonneg)
        hK_nonneg) (Real.rpow_nonneg hc0.le _)) ?_
      rw [triple_prod_eq_prod_prod]
      exact Finset.prod_nonneg fun q _ ↦ Real.rpow_nonneg (hc_pos_all q).le _
    have hstep1 : (1 - ρ) / M ≤
        (2 : ℝ) ^ ((T : ℝ) * (C_bound + η)) * ((T : ℝ) * V * K *
          c ^ (-(r * (T : ℝ) + (d * e * f_card : ℝ))) *
          ∏ j : Fin d, ∏ k : Fin e, ∏ l : Fin f_card,
            (cellInfDet p f (D j) (E k) (F l)) ^ (-((1 - R j k l) * (T : ℝ)))) := by
      refine hspan_bound.trans ?_
      have hassoc :
          (S_T.card : ℝ) * (T : ℝ) * V * K *
              c ^ (-(r * (T : ℝ) + (d * e * f_card : ℝ))) *
              (∏ j : Fin d, ∏ k : Fin e, ∏ l : Fin f_card,
                (cellInfDet p f (D j) (E k) (F l)) ^ (-((1 - R j k l) * (T : ℝ)))) =
            (S_T.card : ℝ) * ((T : ℝ) * V * K *
              c ^ (-(r * (T : ℝ) + (d * e * f_card : ℝ))) *
              ∏ j : Fin d, ∏ k : Fin e, ∏ l : Fin f_card,
                (cellInfDet p f (D j) (E k) (F l)) ^ (-((1 - R j k l) * (T : ℝ)))) := by ring
      rw [hassoc]
      exact mul_le_mul_of_nonneg_right hS_card htail_pos
    refine hstep1.trans_eq ?_
    rw [hc_term, hprod_term]
    have hcombine_two :
        (2 : ℝ) ^ ((T : ℝ) * (C_bound + η)) *
          ((2 : ℝ) ^ (-(r * (T : ℝ) * Real.logb 2 c)) *
            (2 : ℝ) ^ (-(∑ j : Fin d, ∑ k : Fin e, ∑ l : Fin f_card,
              (1 - R j k l) * Real.logb 2 (cellInfDet p f (D j) (E k) (F l))) * (T : ℝ))) =
          (2 : ℝ) ^ (-(η * (T : ℝ))) := by
      rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
      congr 1
      dsimp only [η, L]
      ring
    calc
      (2 : ℝ) ^ ((T : ℝ) * (C_bound + η)) * ((T : ℝ) * V * K *
          ((2 : ℝ) ^ (-(d * e * f_card : ℝ) * Real.logb 2 c) *
            (2 : ℝ) ^ (-(r * (T : ℝ) * Real.logb 2 c))) *
          (2 : ℝ) ^ (-(∑ j : Fin d, ∑ k : Fin e, ∑ l : Fin f_card,
            (1 - R j k l) * Real.logb 2 (cellInfDet p f (D j) (E k) (F l))) * (T : ℝ)))
          = C₀ * (T : ℝ) * ((2 : ℝ) ^ ((T : ℝ) * (C_bound + η)) *
              ((2 : ℝ) ^ (-(r * (T : ℝ) * Real.logb 2 c)) *
                (2 : ℝ) ^ (-(∑ j : Fin d, ∑ k : Fin e, ∑ l : Fin f_card,
                  (1 - R j k l) * Real.logb 2 (cellInfDet p f (D j) (E k) (F l))) * (T : ℝ)))) := by
            dsimp only [C₀]
            ring
      _ = C₀ * (T : ℝ) * (2 : ℝ) ^ (-(η * (T : ℝ))) := by rw [hcombine_two]
  have hquad := sq_div_four_le_two_rpow hη hT1
  have hquad_pos : 0 < α ^ 2 * (T : ℝ) ^ 2 / 4 := by positivity
  have hdecay_le : C₀ * (T : ℝ) * (2 : ℝ) ^ (-(η * (T : ℝ))) ≤ (4 * C₀ / α ^ 2) / (T : ℝ) := by
    rw [Real.rpow_neg zero_le_two, ← div_eq_mul_inv]
    calc
      C₀ * (T : ℝ) / (2 : ℝ) ^ (η * (T : ℝ))
          ≤ C₀ * (T : ℝ) / (α ^ 2 * (T : ℝ) ^ 2 / 4) :=
            div_le_div_of_nonneg_left (mul_nonneg hC₀_nonneg hT_pos.le) hquad_pos hquad
      _ = (4 * C₀ / α ^ 2) / (T : ℝ) := by
            field_simp [hα_pos.ne', hT_pos.ne']
  have hT_big : (4 * C₀ / α ^ 2) / ((1 - ρ) / M) + 1 ≤ (T : ℝ) := by
    have hceil : Nat.ceil ((4 * C₀ / α ^ 2) / ((1 - ρ) / M) + 1) ≤ T :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT_ge
    exact Nat.ceil_le.mp hceil
  have hstrict : (4 * C₀ / α ^ 2) / (T : ℝ) < (1 - ρ) / M := by
    rw [div_lt_iff₀ hT_pos]
    have hmul := mul_lt_mul_of_pos_left
      (lt_of_lt_of_le (lt_add_one ((4 * C₀ / α ^ 2) / ((1 - ρ) / M))) hT_big) hprob_div_pos
    rwa [mul_div_cancel₀ _ hprob_div_pos.ne'] at hmul
  linarith

end VolumeGrowth

end Papers.arxiv_2109_01968

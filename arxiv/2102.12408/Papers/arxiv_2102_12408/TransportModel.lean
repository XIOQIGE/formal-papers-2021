module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liu Liu, Tieyong Zeng, Zecheng Zhang, "A
   deep neural network approach on solving the linear transport model under diffusive scaling",
   arXiv:2102.12408, https://arxiv.org/abs/2102.12408. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Approximation.ShallowNetwork.Basic
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear Transport Equation Under Diffusive Scaling and PINN Loss Functionals

Foundational mathematical model for `arXiv:2102.12408` (*A deep neural network approach on solving
the linear transport model under diffusive scaling*, by Liu Liu, Tieyong Zeng, and Zecheng Zhang):

1. **Spacetime-velocity domain and `C^1` regularity**: canonical Euclidean embedding
   `toEuclid3 : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)`, partial time and space derivatives `dt` and
   `dx`, and box regularity predicate `C1OnBox T a b f` on `[0, T] × [a, b] × [-1, 1]`.
2. **Linear transport collision operator**: `collisionOp` and `transportCollision`, linearity,
   exact `L^2_v([-1, 1])` identity, `L^2` contraction bound, and `L^2` dissipativity.
3. **Phase boundary decomposition**: outward unit normal `outwardNormal` on `∂Ω = {a, b}`,
   outgoing (`gammaPlus`), incoming (`gammaMinus`), and singular (`gammaZero`) phase boundaries, and
   exact partition theorem.
4. **Governing PDE and PINN loss functionals**: `IsTransportPDE`, `HasInitialCond`,
   `HasInflowBC`, `HasSpecularBC`, `HasPeriodicBC`, `IsInflowTransportSol`, `geResidual`,
   `lossGE`, `lossIC`, `lossBC`, `lossBCSpecular`, `lossTotal`, and `lossTotalSpecular`.

## Main declarations

- `Papers.«arxiv-2102.12408».toEuclid3`, `Papers.«arxiv-2102.12408».dt`,
  `Papers.«arxiv-2102.12408».dx`, `Papers.«arxiv-2102.12408».C1OnBox`.
- `Papers.«arxiv-2102.12408».collisionOp`, `Papers.«arxiv-2102.12408».transportCollision`,
  `Papers.«arxiv-2102.12408».integral_collisionOp_sq_eq`,
  `Papers.«arxiv-2102.12408».integral_collisionOp_sq_le`,
  `Papers.«arxiv-2102.12408».integral_collisionOp_mul_nonpos`.
- `Papers.«arxiv-2102.12408».outwardNormal`, `Papers.«arxiv-2102.12408».gammaPlus`,
  `Papers.«arxiv-2102.12408».gammaMinus`, `Papers.«arxiv-2102.12408».gammaZero`,
  `Papers.«arxiv-2102.12408».gamma_partition`.
- `Papers.«arxiv-2102.12408».IsTransportPDE`, `Papers.«arxiv-2102.12408».IsInflowTransportSol`,
  `Papers.«arxiv-2102.12408».geResidual`, `Papers.«arxiv-2102.12408».lossGE`,
  `Papers.«arxiv-2102.12408».lossIC`, `Papers.«arxiv-2102.12408».lossBC`,
  `Papers.«arxiv-2102.12408».lossTotal`.

## Source correspondence

- `main_final.tex`, Section 2 (`\label{sec:LTE}`, `\label{LTE}`)
  and Section 3.1 (`\label{Loss1}`, `\label{Loss2}`, `\label{Loss3}`, `\label{d-GE}`).

## Formalization notes

- Section 3.1, Eq. `\eqref{Loss3}` (`main_final.tex:187`): prints the inflow boundary loss
  integral over the entire velocity domain `V = [-1, 1]` rather than the incoming phase boundary
  `γ_-` specified at `main_final.tex:182` and used in the energy estimates (`main_final.tex:249,
  275, 294`). `lossBC` restricts the velocity integral to `γ_-`; see
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2102_12408

open MeasureTheory Set Filter Topology
open scoped ContDiff Interval

/-! ### 1. Spacetime-Velocity Domain and `C^1` Box Regularity -/

section DomainAndCalculus

/-- Canonical embedding of spacetime-velocity coordinates `(t, x, v)` into
`EuclideanSpace ℝ (Fin 3)`. -/
def toEuclid3 (t x v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![t, x, v]

theorem toEuclid3_def (t x v : ℝ) : toEuclid3 t x v = WithLp.toLp 2 ![t, x, v] := rfl

/-- First coordinate projection of `toEuclid3 t x v` equals `t`. -/
@[simp, grind =]
theorem toEuclid3_apply_zero (t x v : ℝ) : (toEuclid3 t x v).ofLp 0 = t := rfl

/-- Second coordinate projection of `toEuclid3 t x v` equals `x`. -/
@[simp, grind =]
theorem toEuclid3_apply_one (t x v : ℝ) : (toEuclid3 t x v).ofLp 1 = x := rfl

/-- Third coordinate projection of `toEuclid3 t x v` equals `v`. -/
@[simp, grind =]
theorem toEuclid3_apply_two (t x v : ℝ) : (toEuclid3 t x v).ofLp 2 = v := rfl

/-- Reconstructing a 3D Euclidean point from its three coordinates yields the original point. -/
@[simp, grind =]
theorem toEuclid3_ofLp_symm (p : EuclideanSpace ℝ (Fin 3)) :
    toEuclid3 (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) = p := by
  ext i
  fin_cases i <;> rfl

/-- Basis coordinate vectors `toEuclid3 1 0 0`, `0 1 0`, `0 0 1` have norm `1`. -/
theorem norm_toEuclid3_basis (i : Fin 3) :
    ‖toEuclid3 (if i = 0 then 1 else 0) (if i = 1 then 1 else 0)
      (if i = 2 then 1 else 0)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  fin_cases i <;> simp [toEuclid3_def, Fin.sum_univ_three]

/-- Continuity of `p : ℝ × ℝ × ℝ ↦ toEuclid3 p.1 p.2.1 p.2.2`. -/
theorem continuous_toEuclid3 :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ toEuclid3 p.1 p.2.1 p.2.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_snd.comp continuous_snd

/-- Uncurried function on `EuclideanSpace ℝ (Fin 3)` associated to `f : ℝ → ℝ → ℝ → ℝ`. -/
def uncurry3 (f : ℝ → ℝ → ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  f (p.ofLp 0) (p.ofLp 1) (p.ofLp 2)

theorem uncurry3_def (f : ℝ → ℝ → ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    uncurry3 f p = f (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) := rfl

/-- Evaluating `uncurry3 f` at `toEuclid3 t x v` recovers `f t x v`. -/
@[simp, grind =]
theorem uncurry3_toEuclid3 (f : ℝ → ℝ → ℝ → ℝ) (t x v : ℝ) :
    uncurry3 f (toEuclid3 t x v) = f t x v := rfl

/-- Partial derivative with respect to time `t`. -/
noncomputable def dt (f : ℝ → ℝ → ℝ → ℝ) (t x v : ℝ) : ℝ :=
  deriv (fun s ↦ f s x v) t

/-- Partial derivative with respect to space `x`. -/
noncomputable def dx (f : ℝ → ℝ → ℝ → ℝ) (t x v : ℝ) : ℝ :=
  deriv (fun y ↦ f t y v) x

theorem dt_def (f : ℝ → ℝ → ℝ → ℝ) (t x v : ℝ) :
    dt f t x v = deriv (fun s ↦ f s x v) t := rfl

theorem dx_def (f : ℝ → ℝ → ℝ → ℝ) (t x v : ℝ) :
    dx f t x v = deriv (fun y ↦ f t y v) x := rfl

/-- Compact spacetime-velocity box `[0, T] × [a, b] × [-1, 1]` in `EuclideanSpace ℝ (Fin 3)`. -/
def spacetimeBox (T a b : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (fun p : ℝ × ℝ × ℝ ↦ toEuclid3 p.1 p.2.1 p.2.2) '' (Icc 0 T ×ˢ Icc a b ×ˢ Icc (-1 : ℝ) 1)

theorem mem_spacetimeBox_iff (T a b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ spacetimeBox T a b ↔
      p.ofLp 0 ∈ Icc 0 T ∧ p.ofLp 1 ∈ Icc a b ∧ p.ofLp 2 ∈ Icc (-1 : ℝ) 1 := by
  simp only [spacetimeBox, mem_image, mem_prod, Prod.exists]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, x, v, ⟨ht, hx, hv⟩, rfl⟩
    exact ⟨ht, hx, hv⟩
  · rintro ⟨ht, hx, hv⟩
    exact ⟨p.ofLp 0, p.ofLp 1, p.ofLp 2, ⟨ht, hx, hv⟩, toEuclid3_ofLp_symm p⟩

@[simp, grind =]
theorem toEuclid3_mem_spacetimeBox_iff (T a b t x v : ℝ) :
    toEuclid3 t x v ∈ spacetimeBox T a b ↔
      t ∈ Icc 0 T ∧ x ∈ Icc a b ∧ v ∈ Icc (-1 : ℝ) 1 := by
  simp [mem_spacetimeBox_iff]

/-- The compact box `spacetimeBox T a b` is compact in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCompact_spacetimeBox (T a b : ℝ) : IsCompact (spacetimeBox T a b) :=
  (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image continuous_toEuclid3

/-- Continuous differentiability (`C^1`) of `f(t, x, v)` on an open neighborhood of the compact
spacetime-velocity box `[0, T] × [a, b] × [-1, 1]`. -/
def C1OnBox (T a b : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ U : Set (EuclideanSpace ℝ (Fin 3)),
    IsOpen U ∧ spacetimeBox T a b ⊆ U ∧ ContDiffOn ℝ 1 (uncurry3 f) U

/-- Any globally `C^1` function on `EuclideanSpace ℝ (Fin 3)` satisfies `C1OnBox T a b`. -/
theorem c1OnBox_of_contDiff {T a b : ℝ} {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : ContDiff ℝ 1 g) :
    C1OnBox T a b (fun t x v ↦ g (toEuclid3 t x v)) := by
  refine ⟨univ, isOpen_univ, subset_univ _, ?_⟩
  have heq : uncurry3 (fun t x v ↦ g (toEuclid3 t x v)) = g := by
    ext p
    simp [uncurry3_def]
  rw [heq]
  exact hg.contDiffOn

private noncomputable def timeLineCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 3 ↦
      if i = 0 then ContinuousLinearMap.id ℝ ℝ else 0)

private noncomputable def spaceLineCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 3 ↦
      if i = 1 then ContinuousLinearMap.id ℝ ℝ else 0)

private lemma hasDerivAt_timeLine (t x v : ℝ) :
    HasDerivAt (fun s ↦ toEuclid3 s x v) (toEuclid3 1 0 0) t := by
  have heq : (fun s ↦ toEuclid3 s x v) = fun s ↦ timeLineCLM s + toEuclid3 0 x v := by
    ext s i
    fin_cases i <;> simp [toEuclid3_def, timeLineCLM]
  rw [heq]
  have h1 : timeLineCLM 1 = toEuclid3 1 0 0 := by
    ext i
    fin_cases i <;> simp [toEuclid3_def, timeLineCLM]
  simpa [h1] using (timeLineCLM.hasFDerivAt.hasDerivAt).add_const (toEuclid3 0 x v)

private lemma hasDerivAt_spaceLine (t x v : ℝ) :
    HasDerivAt (fun y ↦ toEuclid3 t y v) (toEuclid3 0 1 0) x := by
  have heq : (fun y ↦ toEuclid3 t y v) = fun y ↦ spaceLineCLM y + toEuclid3 t 0 v := by
    ext y i
    fin_cases i <;> simp [toEuclid3_def, spaceLineCLM]
  rw [heq]
  have h1 : spaceLineCLM 1 = toEuclid3 0 1 0 := by
    ext i
    fin_cases i <;> simp [toEuclid3_def, spaceLineCLM]
  simpa [h1] using (spaceLineCLM.hasFDerivAt.hasDerivAt).add_const (toEuclid3 t 0 v)

/-- If `C1OnBox T a b f`, then `s ↦ f s x v` is differentiable at every `(t, x, v)` in the box
with derivative equal to `fderiv ℝ (uncurry3 f) (toEuclid3 t x v) (toEuclid3 1 0 0)`. -/
theorem C1OnBox.hasDerivAt_t {T a b : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : C1OnBox T a b f) {t x v : ℝ}
    (ht : t ∈ Icc 0 T) (hx : x ∈ Icc a b) (hv : v ∈ Icc (-1 : ℝ) 1) :
    HasDerivAt (fun s ↦ f s x v)
      (fderiv ℝ (uncurry3 f) (toEuclid3 t x v) (toEuclid3 1 0 0)) t := by
  obtain ⟨U, hU, hsub, hfU⟩ := hf
  have hmem : toEuclid3 t x v ∈ U :=
    hsub ((toEuclid3_mem_spacetimeBox_iff T a b t x v).mpr ⟨ht, hx, hv⟩)
  have hdiff : DifferentiableAt ℝ (uncurry3 f) (toEuclid3 t x v) :=
    (hfU.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hmem)
  exact hdiff.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_timeLine t x v)

/-- If `C1OnBox T a b f`, then `y ↦ f t y v` is differentiable at every `(t, x, v)` in the box
with derivative equal to `fderiv ℝ (uncurry3 f) (toEuclid3 t x v) (toEuclid3 0 1 0)`. -/
theorem C1OnBox.hasDerivAt_x {T a b : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : C1OnBox T a b f) {t x v : ℝ}
    (ht : t ∈ Icc 0 T) (hx : x ∈ Icc a b) (hv : v ∈ Icc (-1 : ℝ) 1) :
    HasDerivAt (fun y ↦ f t y v)
      (fderiv ℝ (uncurry3 f) (toEuclid3 t x v) (toEuclid3 0 1 0)) x := by
  obtain ⟨U, hU, hsub, hfU⟩ := hf
  have hmem : toEuclid3 t x v ∈ U :=
    hsub ((toEuclid3_mem_spacetimeBox_iff T a b t x v).mpr ⟨ht, hx, hv⟩)
  have hdiff : DifferentiableAt ℝ (uncurry3 f) (toEuclid3 t x v) :=
    (hfU.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hmem)
  exact hdiff.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_spaceLine t x v)

/-- Formula for `dt f t x v` in terms of `fderiv ℝ (uncurry3 f)` on the spacetime box. -/
theorem C1OnBox.dt_eq_fderiv {T a b : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : C1OnBox T a b f) {t x v : ℝ}
    (ht : t ∈ Icc 0 T) (hx : x ∈ Icc a b) (hv : v ∈ Icc (-1 : ℝ) 1) :
    dt f t x v = fderiv ℝ (uncurry3 f) (toEuclid3 t x v) (toEuclid3 1 0 0) :=
  (C1OnBox.hasDerivAt_t hf ht hx hv).deriv

/-- Formula for `dx f t x v` in terms of `fderiv ℝ (uncurry3 f)` on the spacetime box. -/
theorem C1OnBox.dx_eq_fderiv {T a b : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : C1OnBox T a b f) {t x v : ℝ}
    (ht : t ∈ Icc 0 T) (hx : x ∈ Icc a b) (hv : v ∈ Icc (-1 : ℝ) 1) :
    dx f t x v = fderiv ℝ (uncurry3 f) (toEuclid3 t x v) (toEuclid3 0 1 0) :=
  (C1OnBox.hasDerivAt_x hf ht hx hv).deriv

/-- Continuity of `uncurry3 f` on `spacetimeBox T a b`. -/
theorem C1OnBox.continuousOn {T a b : ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hf : C1OnBox T a b f) :
    ContinuousOn (uncurry3 f) (spacetimeBox T a b) := by
  obtain ⟨_, _, hsub, hfU⟩ := hf
  exact hfU.continuousOn.mono hsub

/-- Continuity of `p ↦ dt f (p.ofLp 0) (p.ofLp 1) (p.ofLp 2)` on `spacetimeBox T a b`. -/
theorem C1OnBox.continuousOn_dt {T a b : ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hf : C1OnBox T a b f) :
    ContinuousOn (uncurry3 (dt f)) (spacetimeBox T a b) := by
  obtain ⟨U, hU, hsub, hfU⟩ := id hf
  have hcont_fd : ContinuousOn (fun p ↦ fderiv ℝ (uncurry3 f) p (toEuclid3 1 0 0)) U :=
    (hfU.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  refine (hcont_fd.mono hsub).congr fun p hp ↦ ?_
  rw [mem_spacetimeBox_iff] at hp
  have h1 := C1OnBox.dt_eq_fderiv hf hp.1 hp.2.1 hp.2.2
  simp only [uncurry3_def, toEuclid3_ofLp_symm] at h1 ⊢
  exact h1

/-- Continuity of `p ↦ dx f (p.ofLp 0) (p.ofLp 1) (p.ofLp 2)` on `spacetimeBox T a b`. -/
theorem C1OnBox.continuousOn_dx {T a b : ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hf : C1OnBox T a b f) :
    ContinuousOn (uncurry3 (dx f)) (spacetimeBox T a b) := by
  obtain ⟨U, hU, hsub, hfU⟩ := id hf
  have hcont_fd : ContinuousOn (fun p ↦ fderiv ℝ (uncurry3 f) p (toEuclid3 0 1 0)) U :=
    (hfU.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  refine (hcont_fd.mono hsub).congr fun p hp ↦ ?_
  rw [mem_spacetimeBox_iff] at hp
  have h1 := C1OnBox.dx_eq_fderiv hf hp.1 hp.2.1 hp.2.2
  simp only [uncurry3_def, toEuclid3_ofLp_symm] at h1 ⊢
  exact h1

/-- Difference of two `C1OnBox` functions is `C1OnBox`. -/
theorem C1OnBox.sub {T a b : ℝ} {f g : ℝ → ℝ → ℝ → ℝ}
    (hf : C1OnBox T a b f) (hg : C1OnBox T a b g) :
    C1OnBox T a b (fun t x v ↦ f t x v - g t x v) := by
  obtain ⟨Uf, hUf, hsubf, hcdf⟩ := hf
  obtain ⟨Ug, hUg, hsubg, hcdg⟩ := hg
  refine ⟨Uf ∩ Ug, hUf.inter hUg, subset_inter hsubf hsubg, ?_⟩
  have heq : uncurry3 (fun t x v ↦ f t x v - g t x v) = uncurry3 f - uncurry3 g := rfl
  rw [heq]
  exact (hcdf.mono inter_subset_left).sub (hcdg.mono inter_subset_right)

/-- Linearity of `dt` for `C1OnBox` functions on the box. -/
theorem C1OnBox.dt_sub {T a b : ℝ} {f g : ℝ → ℝ → ℝ → ℝ}
    (hf : C1OnBox T a b f) (hg : C1OnBox T a b g) {t x v : ℝ}
    (ht : t ∈ Icc 0 T) (hx : x ∈ Icc a b) (hv : v ∈ Icc (-1 : ℝ) 1) :
    dt (fun s y w ↦ f s y w - g s y w) t x v = dt f t x v - dt g t x v := by
  rw [C1OnBox.dt_eq_fderiv hf ht hx hv, C1OnBox.dt_eq_fderiv hg ht hx hv]
  change deriv ((fun s ↦ f s x v) - (fun s ↦ g s x v)) t = _
  exact ((C1OnBox.hasDerivAt_t hf ht hx hv).sub (C1OnBox.hasDerivAt_t hg ht hx hv)).deriv

/-- Linearity of `dx` for `C1OnBox` functions on the box. -/
theorem C1OnBox.dx_sub {T a b : ℝ} {f g : ℝ → ℝ → ℝ → ℝ}
    (hf : C1OnBox T a b f) (hg : C1OnBox T a b g) {t x v : ℝ}
    (ht : t ∈ Icc 0 T) (hx : x ∈ Icc a b) (hv : v ∈ Icc (-1 : ℝ) 1) :
    dx (fun s y w ↦ f s y w - g s y w) t x v = dx f t x v - dx g t x v := by
  rw [C1OnBox.dx_eq_fderiv hf ht hx hv, C1OnBox.dx_eq_fderiv hg ht hx hv]
  change deriv ((fun y ↦ f t y v) - (fun y ↦ g t y v)) x = _
  exact ((C1OnBox.hasDerivAt_x hf ht hx hv).sub (C1OnBox.hasDerivAt_x hg ht hx hv)).deriv

/-- Continuous slice `v ↦ f t x v` is interval integrable on `[-1, 1]` when `C1OnBox T a b f`. -/
theorem C1OnBox.intervalIntegrable_v {T a b : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : C1OnBox T a b f) {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc a b) :
    IntervalIntegrable (f t x) volume (-1) 1 := by
  have hcont : ContinuousOn (f t x) (Icc (-1 : ℝ) 1) := by
    have hcomp : ContinuousOn (fun v ↦ uncurry3 f (toEuclid3 t x v)) (Icc (-1 : ℝ) 1) :=
      hf.continuousOn.comp
        (continuous_toEuclid3.comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn
        (fun v hv ↦ (toEuclid3_mem_spacetimeBox_iff T a b t x v).mpr ⟨ht, hx, hv⟩)
    simpa [uncurry3_def] using hcomp
  rw [← uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hcont
  exact hcont.intervalIntegrable

end DomainAndCalculus

/-! ### 2. Linear Transport Collision Operator and Exact `L^2_v` Identities -/

section CollisionOperator

/-- Velocity collision operator `L(g)(x, v) = σ(x) * ((1 / 2) * ∫_{-1}^1 g(w) dw - g(v))`. -/
noncomputable def collisionOp (σ : ℝ → ℝ) (g : ℝ → ℝ) (x v : ℝ) : ℝ :=
  σ x * ((1 / 2 : ℝ) * (∫ w in (-1 : ℝ)..1, g w) - g v)

theorem collisionOp_def (σ : ℝ → ℝ) (g : ℝ → ℝ) (x v : ℝ) :
    collisionOp σ g x v = σ x * ((1 / 2 : ℝ) * (∫ w in (-1 : ℝ)..1, g w) - g v) := rfl

/-- Spacetime-velocity collision operator `L(f)(t, x, v) = collisionOp σ (f t x) x v`. -/
noncomputable def transportCollision (σ : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x v : ℝ) : ℝ :=
  collisionOp σ (f t x) x v

theorem transportCollision_def (σ : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x v : ℝ) :
    transportCollision σ f t x v =
      σ x * ((1 / 2 : ℝ) * (∫ w in (-1 : ℝ)..1, f t x w) - f t x v) := rfl

/-- Linearity of `collisionOp` under subtraction of velocity profiles. -/
theorem collisionOp_sub (σ : ℝ → ℝ) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IntervalIntegrable g₁ volume (-1) 1) (hg₂ : IntervalIntegrable g₂ volume (-1) 1)
    (x v : ℝ) :
    collisionOp σ (fun w ↦ g₁ w - g₂ w) x v =
      collisionOp σ g₁ x v - collisionOp σ g₂ x v := by
  simp only [collisionOp_def]
  rw [intervalIntegral.integral_sub hg₁ hg₂]
  ring

/-- Exact `L^2([-1, 1])` algebraic identity for the collision operator:
`∫_{-1}^1 (L(g)(x, v))^2 dv = -(σ(x)^2 / 2) * (∫_{-1}^1 g)^2 + σ(x)^2 * ∫_{-1}^1 g^2`. -/
theorem integral_collisionOp_sq_eq (σ : ℝ → ℝ) {g : ℝ → ℝ}
    (hg1 : IntervalIntegrable g volume (-1) 1)
    (hg2 : IntervalIntegrable (fun v ↦ g v ^ 2) volume (-1) 1) (x : ℝ) :
    (∫ v in (-1 : ℝ)..1, (collisionOp σ g x v) ^ 2) =
      -(σ x) ^ 2 / 2 * (∫ v in (-1 : ℝ)..1, g v) ^ 2 +
        (σ x) ^ 2 * (∫ v in (-1 : ℝ)..1, g v ^ 2) := by
  let m : ℝ := ∫ w in (-1 : ℝ)..1, g w
  have hexp : (fun v ↦ (collisionOp σ g x v) ^ 2) =
      fun v ↦ (σ x ^ 2 * m ^ 2 / 4) - (σ x ^ 2 * m) * g v + σ x ^ 2 * (g v ^ 2) := by
    ext v
    dsimp only [collisionOp_def, m]
    ring
  rw [hexp]
  have hi1 : IntervalIntegrable (fun _ : ℝ ↦ σ x ^ 2 * m ^ 2 / 4) volume (-1) 1 :=
    intervalIntegrable_const
  have hi2 : IntervalIntegrable (fun v ↦ (σ x ^ 2 * m) * g v) volume (-1) 1 :=
    hg1.const_mul _
  have hi3 : IntervalIntegrable (fun v ↦ σ x ^ 2 * (g v ^ 2)) volume (-1) 1 :=
    hg2.const_mul _
  rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  change (1 - (-1 : ℝ)) • (σ x ^ 2 * m ^ 2 / 4) - (σ x ^ 2 * m) * m +
      σ x ^ 2 * (∫ v in (-1 : ℝ)..1, g v ^ 2) =
    -(σ x) ^ 2 / 2 * m ^ 2 + (σ x) ^ 2 * (∫ v in (-1 : ℝ)..1, g v ^ 2)
  rw [smul_eq_mul]
  ring

/-- `L^2([-1, 1])` bound `∫_{-1}^1 (L(g)(x, v))^2 dv ≤ σ(x)^2 * ∫_{-1}^1 g(v)^2 dv`. -/
theorem integral_collisionOp_sq_le (σ : ℝ → ℝ) {g : ℝ → ℝ}
    (hg1 : IntervalIntegrable g volume (-1) 1)
    (hg2 : IntervalIntegrable (fun v ↦ g v ^ 2) volume (-1) 1) (x : ℝ) :
    (∫ v in (-1 : ℝ)..1, (collisionOp σ g x v) ^ 2) ≤
      (σ x) ^ 2 * (∫ v in (-1 : ℝ)..1, g v ^ 2) := by
  rw [integral_collisionOp_sq_eq σ hg1 hg2 x]
  have hnonneg : 0 ≤ (σ x) ^ 2 / 2 * (∫ v in (-1 : ℝ)..1, g v) ^ 2 := by positivity
  linarith

/-- Exact inner-product identity `∫_{-1}^1 L(g)(x, v) * g(v) dv`. -/
theorem integral_collisionOp_mul_eq (σ : ℝ → ℝ) {g : ℝ → ℝ}
    (hg1 : IntervalIntegrable g volume (-1) 1)
    (hg2 : IntervalIntegrable (fun v ↦ g v ^ 2) volume (-1) 1) (x : ℝ) :
    (∫ v in (-1 : ℝ)..1, collisionOp σ g x v * g v) =
      σ x * ((1 / 2 : ℝ) * (∫ v in (-1 : ℝ)..1, g v) ^ 2 -
        (∫ v in (-1 : ℝ)..1, g v ^ 2)) := by
  let m : ℝ := ∫ w in (-1 : ℝ)..1, g w
  have hexp : (fun v ↦ collisionOp σ g x v * g v) =
      fun v ↦ (σ x * m / 2) * g v - σ x * (g v ^ 2) := by
    ext v
    dsimp only [collisionOp_def, m]
    ring
  rw [hexp, intervalIntegral.integral_sub (hg1.const_mul _) (hg2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  change (σ x * m / 2) * m - σ x * (∫ v in (-1 : ℝ)..1, g v ^ 2) = _
  ring

/-- Non-positivity (dissipativity) of the collision inner product when `0 ≤ σ x`. -/
theorem integral_collisionOp_mul_nonpos (σ : ℝ → ℝ) {g : ℝ → ℝ} {x : ℝ}
    (hσ : 0 ≤ σ x) (hg1 : IntervalIntegrable g volume (-1) 1)
    (hg2 : IntervalIntegrable (fun v ↦ g v ^ 2) volume (-1) 1) :
    (∫ v in (-1 : ℝ)..1, collisionOp σ g x v * g v) ≤ 0 := by
  rw [integral_collisionOp_mul_eq σ hg1 hg2 x]
  refine mul_nonpos_of_nonneg_of_nonpos hσ ?_
  have hsq : 0 ≤ ∫ v in (-1 : ℝ)..1, (collisionOp (fun _ ↦ 1) g x v) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun v _ ↦ sq_nonneg _
  rw [integral_collisionOp_sq_eq (fun _ ↦ 1) hg1 hg2 x] at hsq
  linarith

end CollisionOperator

/-! ### 3. Phase Boundary Decomposition -/

section PhaseBoundary

/-- Unit outward normal `n_x` on `∂Ω = {a, b}` for `Ω = (a, b)`: `+1` at `b` and `-1` at `a`. -/
noncomputable def outwardNormal (a b x : ℝ) : ℝ :=
  if x = b then 1 else if x = a then -1 else 0

/-- Outward unit normal at the right spatial endpoint `b` equals `+1`. -/
@[simp, grind =]
theorem outwardNormal_right (a b : ℝ) : outwardNormal a b b = 1 := by
  simp [outwardNormal]

/-- Outward unit normal at the left spatial endpoint `a < b` equals `-1`. -/
@[simp, grind =]
theorem outwardNormal_left {a b : ℝ} (hab : a < b) : outwardNormal a b a = -1 := by
  simp [outwardNormal, hab.ne]

/-- Outgoing phase boundary `γ_+ = {(x, v) ∈ ∂Ω × [-1, 1] : n_x · v > 0}`. -/
def gammaPlus (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | (p.1 = b ∨ p.1 = a) ∧ p.2 ∈ Icc (-1 : ℝ) 1 ∧ 0 < outwardNormal a b p.1 * p.2}

/-- Incoming phase boundary `γ_- = {(x, v) ∈ ∂Ω × [-1, 1] : n_x · v < 0}`. -/
def gammaMinus (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | (p.1 = b ∨ p.1 = a) ∧ p.2 ∈ Icc (-1 : ℝ) 1 ∧ outwardNormal a b p.1 * p.2 < 0}

/-- Singular phase boundary `γ_0 = {(x, v) ∈ ∂Ω × [-1, 1] : n_x · v = 0}`. -/
def gammaZero (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | (p.1 = b ∨ p.1 = a) ∧ p.2 ∈ Icc (-1 : ℝ) 1 ∧ outwardNormal a b p.1 * p.2 = 0}

/-- Explicit characterization of `gammaPlus a b` for `a < b`. -/
theorem mem_gammaPlus_iff {a b : ℝ} (hab : a < b) (x v : ℝ) :
    (x, v) ∈ gammaPlus a b ↔
      (x = b ∧ v ∈ Ioc (0 : ℝ) 1) ∨ (x = a ∧ v ∈ Ico (-1 : ℝ) 0) := by
  change ((x = b ∨ x = a) ∧ v ∈ Icc (-1 : ℝ) 1 ∧ 0 < outwardNormal a b x * v) ↔ _
  rcases eq_or_ne x b with rfl | hxb
  · simp [outwardNormal_right, hab.ne.symm]
    grind
  · rcases eq_or_ne x a with rfl | hxa
    · simp [outwardNormal_left hab, hxb]
      grind
    · simp [hxb, hxa]

/-- Explicit characterization of `gammaMinus a b` for `a < b`. -/
theorem mem_gammaMinus_iff {a b : ℝ} (hab : a < b) (x v : ℝ) :
    (x, v) ∈ gammaMinus a b ↔
      (x = b ∧ v ∈ Ico (-1 : ℝ) 0) ∨ (x = a ∧ v ∈ Ioc (0 : ℝ) 1) := by
  change ((x = b ∨ x = a) ∧ v ∈ Icc (-1 : ℝ) 1 ∧ outwardNormal a b x * v < 0) ↔ _
  rcases eq_or_ne x b with rfl | hxb
  · simp [outwardNormal_right, hab.ne.symm]
    grind
  · rcases eq_or_ne x a with rfl | hxa
    · simp [outwardNormal_left hab, hxb]
      grind
    · simp [hxb, hxa]

/-- Exact disjoint partition `∂Ω × [-1, 1] = γ_+ ⊔ γ_- ⊔ γ_0`. -/
theorem gamma_partition (a b x v : ℝ) (hx : x = b ∨ x = a) (hv : v ∈ Icc (-1 : ℝ) 1) :
    ((x, v) ∈ gammaPlus a b ∨ (x, v) ∈ gammaMinus a b ∨ (x, v) ∈ gammaZero a b) ∧
      Disjoint (gammaPlus a b) (gammaMinus a b) ∧
      Disjoint (gammaPlus a b) (gammaZero a b) ∧
      Disjoint (gammaMinus a b) (gammaZero a b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases lt_trichotomy (outwardNormal a b x * v) 0 with h | h | h
    · exact Or.inr (Or.inl ⟨hx, hv, h⟩)
    · exact Or.inr (Or.inr ⟨hx, hv, h⟩)
    · exact Or.inl ⟨hx, hv, h⟩
  · rw [disjoint_left]; rintro p ⟨_, _, h1⟩ ⟨_, _, h2⟩; linarith
  · rw [disjoint_left]; rintro p ⟨_, _, h1⟩ ⟨_, _, h2⟩; linarith
  · rw [disjoint_left]; rintro p ⟨_, _, h1⟩ ⟨_, _, h2⟩; linarith

end PhaseBoundary

/-! ### 4. Governing Linear Transport PDE and PINN Loss Functionals -/

section TransportPDEAndLosses

/-- Governing linear transport equation under diffusive scaling:
`ε ∂_t f + v ∂_x f = (1 / ε) L(f)` on `[0, T] × [a, b] × [-1, 1]`. -/
def IsTransportPDE (ε : ℝ) (σ : ℝ → ℝ) (T a b : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  C1OnBox T a b f ∧
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, ∀ v ∈ Icc (-1 : ℝ) 1,
      ε * dt f t x v + v * dx f t x v = (1 / ε) * transportCollision σ f t x v

/-- Initial condition `f(0, x, v) = f₀(x, v)` on `[a, b] × [-1, 1]`. -/
def HasInitialCond (a b : ℝ) (f₀ : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc a b, ∀ v ∈ Icc (-1 : ℝ) 1, f 0 x v = f₀ x v

/-- Incoming boundary condition `f(t, x, v) = g(t, x, v)` on `[0, T] × γ_-`. -/
def HasInflowBC (T a b : ℝ) (g : ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T,
    (∀ v ∈ Icc (-1 : ℝ) 0, f t b v = g t b v) ∧
    (∀ v ∈ Icc (0 : ℝ) 1, f t a v = g t a v)

/-- Specular reflection boundary condition `f(t, x, -v) = f(t, x, v)` on `∂Ω × [-1, 1]`. -/
def HasSpecularBC (T a b : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ v ∈ Icc (-1 : ℝ) 1, f t a (-v) = f t a v ∧ f t b (-v) = f t b v

/-- Periodic spatial boundary condition `f(t, a, v) = f(t, b, v)`. -/
def HasPeriodicBC (T a b : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ v ∈ Icc (-1 : ℝ) 1, f t a v = f t b v

/-- Complete classical solution to the linear transport IBVP with inflow boundary data. -/
def IsInflowTransportSol (ε : ℝ) (σ : ℝ → ℝ) (T a b : ℝ)
    (f₀ : ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  IsTransportPDE ε σ T a b f ∧ HasInitialCond a b f₀ f ∧ HasInflowBC T a b g f

/-- Complete classical solution to the linear transport IBVP with specular reflection. -/
def IsSpecularTransportSol (ε : ℝ) (σ : ℝ → ℝ) (T a b : ℝ)
    (f₀ : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  IsTransportPDE ε σ T a b f ∧ HasInitialCond a b f₀ f ∧ HasSpecularBC T a b f

/-- Pointwise governing equation residual `d_ge(t, x, v)`. -/
noncomputable def geResidual (ε : ℝ) (σ : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x v : ℝ) : ℝ :=
  -(ε * dt f t x v + v * dx f t x v) + (1 / ε) * transportCollision σ f t x v

theorem geResidual_def (ε : ℝ) (σ : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x v : ℝ) :
    geResidual ε σ f t x v =
      -(ε * dt f t x v + v * dx f t x v) + (1 / ε) * transportCollision σ f t x v := rfl

/-- Vanishing of the pointwise governing equation residual on any classical solution of
`IsTransportPDE ε σ T a b`. -/
theorem geResidual_eq_zero_of_isTransportPDE {ε : ℝ} {σ : ℝ → ℝ} {T a b : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} (hf : IsTransportPDE ε σ T a b f)
    {t x v : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc a b) (hv : v ∈ Icc (-1 : ℝ) 1) :
    geResidual ε σ f t x v = 0 := by
  have hpde := hf.2 t ht x hx v hv
  simp only [geResidual_def]
  linarith

/-- Continuous governing equation loss `Loss_GE`. -/
noncomputable def lossGE (ε : ℝ) (σ : ℝ → ℝ) (T a b : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ∫ x in a..b, ∫ v in (-1 : ℝ)..1, (geResidual ε σ f t x v) ^ 2

/-- Continuous initial condition loss `Loss_IC`. -/
noncomputable def lossIC (a b : ℝ) (f₀ : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in a..b, ∫ v in (-1 : ℝ)..1, (f 0 x v - f₀ x v) ^ 2

/-- Continuous inflow boundary condition loss `Loss_BC` on `γ_-`. -/
noncomputable def lossBC (T a b : ℝ) (g : ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T,
    ((∫ v in (-1 : ℝ)..0, (f t b v - g t b v) ^ 2) +
     (∫ v in (0 : ℝ)..1, (f t a v - g t a v) ^ 2))

/-- Continuous specular-reflection boundary loss on `γ_-`. -/
noncomputable def lossBCSpecular (T a b : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T,
    ((∫ v in (-1 : ℝ)..0, (f t b (-v) - f t b v) ^ 2) +
     (∫ v in (0 : ℝ)..1, (f t a (-v) - f t a v) ^ 2))

/-- Weighted total PINN loss `w_g Loss_GE + w_i Loss_IC + w_b Loss_BC`. -/
noncomputable def lossTotal (w_g w_i w_b ε : ℝ) (σ : ℝ → ℝ) (T a b : ℝ)
    (f₀ : ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  w_g * lossGE ε σ T a b f + w_i * lossIC a b f₀ f + w_b * lossBC T a b g f

theorem lossTotal_def (w_g w_i w_b ε : ℝ) (σ : ℝ → ℝ) (T a b : ℝ)
    (f₀ : ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    lossTotal w_g w_i w_b ε σ T a b f₀ g f =
      w_g * lossGE ε σ T a b f + w_i * lossIC a b f₀ f + w_b * lossBC T a b g f := rfl

/-- Weighted total PINN loss for specular reflection boundary conditions. -/
noncomputable def lossTotalSpecular (w_g w_i w_b ε : ℝ) (σ : ℝ → ℝ) (T a b : ℝ)
    (f₀ : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  w_g * lossGE ε σ T a b f + w_i * lossIC a b f₀ f + w_b * lossBCSpecular T a b f

/-- Nonnegativity of the continuous governing equation loss `lossGE` for `0 ≤ T` and `a ≤ b`. -/
theorem lossGE_nonneg (ε : ℝ) (σ : ℝ → ℝ) {T a b : ℝ} (hT : 0 ≤ T) (hab : a ≤ b)
    (f : ℝ → ℝ → ℝ → ℝ) : 0 ≤ lossGE ε σ T a b f := by
  refine intervalIntegral.integral_nonneg hT fun t _ ↦ ?_
  refine intervalIntegral.integral_nonneg hab fun x _ ↦ ?_
  exact intervalIntegral.integral_nonneg (by norm_num) fun v _ ↦ sq_nonneg _

/-- Nonnegativity of the continuous initial condition loss `lossIC` for `a ≤ b`. -/
theorem lossIC_nonneg {a b : ℝ} (hab : a ≤ b) (f₀ : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    0 ≤ lossIC a b f₀ f := by
  refine intervalIntegral.integral_nonneg hab fun x _ ↦ ?_
  exact intervalIntegral.integral_nonneg (by norm_num) fun v _ ↦ sq_nonneg _

/-- Nonnegativity of the continuous inflow boundary loss `lossBC` for `0 ≤ T`. -/
theorem lossBC_nonneg {T : ℝ} (hT : 0 ≤ T) (a b : ℝ) (g f : ℝ → ℝ → ℝ → ℝ) :
    0 ≤ lossBC T a b g f := by
  refine intervalIntegral.integral_nonneg hT fun t _ ↦ add_nonneg ?_ ?_
  · exact intervalIntegral.integral_nonneg (by norm_num) fun v _ ↦ sq_nonneg _
  · exact intervalIntegral.integral_nonneg (by norm_num) fun v _ ↦ sq_nonneg _

/-- Nonnegativity of the continuous specular boundary loss `lossBCSpecular` for `0 ≤ T`. -/
theorem lossBCSpecular_nonneg {T : ℝ} (hT : 0 ≤ T) (a b : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    0 ≤ lossBCSpecular T a b f := by
  refine intervalIntegral.integral_nonneg hT fun t _ ↦ add_nonneg ?_ ?_
  · exact intervalIntegral.integral_nonneg (by norm_num) fun v _ ↦ sq_nonneg _
  · exact intervalIntegral.integral_nonneg (by norm_num) fun v _ ↦ sq_nonneg _

/-- Nonnegativity of the weighted continuous total PINN loss `lossTotal` under nonnegative
weights on `[0, T] × [a, b] × [-1, 1]`. -/
theorem lossTotal_nonneg {w_g w_i w_b : ℝ} (hwg : 0 ≤ w_g) (hwi : 0 ≤ w_i) (hwb : 0 ≤ w_b)
    (ε : ℝ) (σ : ℝ → ℝ) {T a b : ℝ} (hT : 0 ≤ T) (hab : a ≤ b)
    (f₀ : ℝ → ℝ → ℝ) (g f : ℝ → ℝ → ℝ → ℝ) :
    0 ≤ lossTotal w_g w_i w_b ε σ T a b f₀ g f :=
  add_nonneg (add_nonneg (mul_nonneg hwg (lossGE_nonneg ε σ hT hab f))
    (mul_nonneg hwi (lossIC_nonneg hab f₀ f))) (mul_nonneg hwb (lossBC_nonneg hT a b g f))

/-- Any exact classical solution `f` of the linear transport IBVP has `lossTotal = 0`. -/
theorem lossTotal_eq_zero_of_isInflowTransportSol {w_g w_i w_b ε : ℝ} {σ : ℝ → ℝ}
    {T a b : ℝ} (hT : 0 ≤ T) (hab : a ≤ b) {f₀ : ℝ → ℝ → ℝ}
    {g f : ℝ → ℝ → ℝ → ℝ} (hf : IsInflowTransportSol ε σ T a b f₀ g f) :
    lossTotal w_g w_i w_b ε σ T a b f₀ g f = 0 := by
  have hge : lossGE ε σ T a b f = 0 := by
    rw [lossGE]
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le hT] at ht
    refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le hab] at hx
    refine (intervalIntegral.integral_congr fun v hv ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le (by norm_num)] at hv
    simp [geResidual_eq_zero_of_isTransportPDE hf.1 ht hx hv]
  have hic : lossIC a b f₀ f = 0 := by
    rw [lossIC]
    refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le hab] at hx
    refine (intervalIntegral.integral_congr fun v hv ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le (by norm_num)] at hv
    simp [hf.2.1 x hx v hv]
  have hbc : lossBC T a b g f = 0 := by
    rw [lossBC]
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le hT] at ht
    have hb : (∫ v in (-1 : ℝ)..0, (f t b v - g t b v) ^ 2) = 0 := by
      refine (intervalIntegral.integral_congr fun v hv ↦ ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le (by norm_num)] at hv
      simp [(hf.2.2 t ht).1 v hv]
    have ha : (∫ v in (0 : ℝ)..1, (f t a v - g t a v) ^ 2) = 0 := by
      refine (intervalIntegral.integral_congr fun v hv ↦ ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le (by norm_num)] at hv
      simp [(hf.2.2 t ht).2 v hv]
    rw [hb, ha, add_zero]
  simp [lossTotal, hge, hic, hbc]

end TransportPDEAndLosses

end Papers.arxiv_2102_12408

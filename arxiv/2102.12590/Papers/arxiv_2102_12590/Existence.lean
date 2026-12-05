module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamilu Hassan, Salim Messaoudi, Toufic
   Arwadi, Mohammad Hindi, "Theoretical and numerical study of the decay in a viscoelastic
   Bresse System", arXiv:2102.12590, https://arxiv.org/abs/2102.12590. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.IntegralEquation.Volterra.Resolvent
public import Papers.arxiv_2102_12590.FourierModes

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Modal Volterra System, Single-Mode Strong Solutions, and Modal Energy Dissipation

This module formalizes the modal ODE-Volterra reduction for the one-dimensional viscoelastic
Bresse system (`arXiv:2102.12590v1`, Section 2):
1. The 6D modal Volterra integro-differential system on `[0, ∞)` and its unique global `C²`
   solvability `modeState` via `MeasureTheory.volterraNeumannSolution`.
2. `isStrongSolution_singleMode`: single-mode strong solution constructor on `[0, ∞)`.
3. `hasDerivWithinAt_modeEnergy`, `antitoneOn_modeEnergy`, `modeEnergy_le_modeEnergy_zero`, and
   `exists_highMode_coercivity`: modal energy dissipation and uniform high-mode coercivity for
   `λ_n ≥ 2 l`.
-/

public section

namespace Papers.arxiv_2102_12590

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped InnerProductSpace ENNReal Topology

/-! ### 1. Six-Dimensional Modal Volterra System -/

/-- Six-dimensional modal state space `ℝ⁶` for `(φ_n, φ_{n,t}, ψ_n, ψ_{n,t}, w_n, w_{n,t})`. -/
abbrev ModeVec := EuclideanSpace ℝ (Fin 6)

/-- Construct a `ModeVec` from six scalar modal coordinates. -/
noncomputable def mkModeVec (a₀ a₁ b₀ b₁ c₀ c₁ : ℝ) : ModeVec :=
  WithLp.toLp 2 ![a₀, a₁, b₀, b₁, c₀, c₁]

@[simp] lemma mkModeVec_zero (a₀ a₁ b₀ b₁ c₀ c₁ : ℝ) :
    mkModeVec a₀ a₁ b₀ b₁ c₀ c₁ 0 = a₀ := by simp [mkModeVec]
@[simp] lemma mkModeVec_one (a₀ a₁ b₀ b₁ c₀ c₁ : ℝ) :
    mkModeVec a₀ a₁ b₀ b₁ c₀ c₁ 1 = a₁ := by simp [mkModeVec]
@[simp] lemma mkModeVec_two (a₀ a₁ b₀ b₁ c₀ c₁ : ℝ) :
    mkModeVec a₀ a₁ b₀ b₁ c₀ c₁ 2 = b₀ := by simp [mkModeVec]
@[simp] lemma mkModeVec_three (a₀ a₁ b₀ b₁ c₀ c₁ : ℝ) :
    mkModeVec a₀ a₁ b₀ b₁ c₀ c₁ 3 = b₁ := by simp [mkModeVec]
@[simp] lemma mkModeVec_four (a₀ a₁ b₀ b₁ c₀ c₁ : ℝ) :
    mkModeVec a₀ a₁ b₀ b₁ c₀ c₁ 4 = c₀ := by simp [mkModeVec]
@[simp] lemma mkModeVec_five (a₀ a₁ b₀ b₁ c₀ c₁ : ℝ) :
    mkModeVec a₀ a₁ b₀ b₁ c₀ c₁ 5 = c₁ := by simp [mkModeVec]

/-- Reconstruction of any `ModeVec` from its six coordinates. -/
theorem eq_mkModeVec (Y : ModeVec) :
    mkModeVec (Y 0) (Y 1) (Y 2) (Y 3) (Y 4) (Y 5) = Y := by
  ext i; fin_cases i <;> simp

private lemma mkModeVec_eq_sum (a₀ a₁ b₀ b₁ c₀ c₁ : ℝ) :
    mkModeVec a₀ a₁ b₀ b₁ c₀ c₁ =
      a₀ • mkModeVec 1 0 0 0 0 0 + a₁ • mkModeVec 0 1 0 0 0 0 +
      b₀ • mkModeVec 0 0 1 0 0 0 + b₁ • mkModeVec 0 0 0 1 0 0 +
      c₀ • mkModeVec 0 0 0 0 1 0 + c₁ • mkModeVec 0 0 0 0 0 1 := by
  ext i; fin_cases i <;> simp [mkModeVec]

/-- Continuity of `mkModeVec` from six `ContinuousOn` scalar coordinates. -/
theorem continuousOn_mkModeVec {f0 f1 f2 f3 f4 f5 : ℝ → ℝ} {s : Set ℝ}
    (h0 : ContinuousOn f0 s) (h1 : ContinuousOn f1 s) (h2 : ContinuousOn f2 s)
    (h3 : ContinuousOn f3 s) (h4 : ContinuousOn f4 s) (h5 : ContinuousOn f5 s) :
    ContinuousOn (fun τ ↦ mkModeVec (f0 τ) (f1 τ) (f2 τ) (f3 τ) (f4 τ) (f5 τ)) s := by
  have heq : (fun τ ↦ mkModeVec (f0 τ) (f1 τ) (f2 τ) (f3 τ) (f4 τ) (f5 τ)) =
      fun τ ↦ f0 τ • mkModeVec 1 0 0 0 0 0 + f1 τ • mkModeVec 0 1 0 0 0 0 +
        f2 τ • mkModeVec 0 0 1 0 0 0 + f3 τ • mkModeVec 0 0 0 1 0 0 +
        f4 τ • mkModeVec 0 0 0 0 1 0 + f5 τ • mkModeVec 0 0 0 0 0 1 :=
    funext fun τ ↦ mkModeVec_eq_sum _ _ _ _ _ _
  rw [heq]
  exact (((((h0.smul continuousOn_const).add (h1.smul continuousOn_const)).add
    (h2.smul continuousOn_const)).add (h3.smul continuousOn_const)).add
    (h4.smul continuousOn_const)).add (h5.smul continuousOn_const)

/-- Right-sided differentiability of `mkModeVec` from six coordinate derivatives. -/
theorem hasDerivWithinAt_mkModeVec {f0 f1 f2 f3 f4 f5 : ℝ → ℝ} {d0 d1 d2 d3 d4 d5 : ℝ}
    {s : Set ℝ} {t : ℝ}
    (h0 : HasDerivWithinAt f0 d0 s t) (h1 : HasDerivWithinAt f1 d1 s t)
    (h2 : HasDerivWithinAt f2 d2 s t) (h3 : HasDerivWithinAt f3 d3 s t)
    (h4 : HasDerivWithinAt f4 d4 s t) (h5 : HasDerivWithinAt f5 d5 s t) :
    HasDerivWithinAt (fun τ ↦ mkModeVec (f0 τ) (f1 τ) (f2 τ) (f3 τ) (f4 τ) (f5 τ))
      (mkModeVec d0 d1 d2 d3 d4 d5) s t := by
  have heq : (fun τ ↦ mkModeVec (f0 τ) (f1 τ) (f2 τ) (f3 τ) (f4 τ) (f5 τ)) =
      fun τ ↦ f0 τ • mkModeVec 1 0 0 0 0 0 + f1 τ • mkModeVec 0 1 0 0 0 0 +
        f2 τ • mkModeVec 0 0 1 0 0 0 + f3 τ • mkModeVec 0 0 0 1 0 0 +
        f4 τ • mkModeVec 0 0 0 0 1 0 + f5 τ • mkModeVec 0 0 0 0 0 1 :=
    funext fun τ ↦ mkModeVec_eq_sum _ _ _ _ _ _
  rw [heq]
  exact ((((((h0.smul_const (mkModeVec 1 0 0 0 0 0)).add
    (h1.smul_const (mkModeVec 0 1 0 0 0 0))).add
    (h2.smul_const (mkModeVec 0 0 1 0 0 0))).add
    (h3.smul_const (mkModeVec 0 0 0 1 0 0))).add
    (h4.smul_const (mkModeVec 0 0 0 0 1 0))).add
    (h5.smul_const (mkModeVec 0 0 0 0 0 1))).congr_deriv (mkModeVec_eq_sum _ _ _ _ _ _).symm

private noncomputable def modeMatA (P : BresseParams) (n : ℕ) : ModeVec →L[ℝ] ModeVec :=
  let lam := modeFreq P.L n
  LinearMap.toContinuousLinearMap
    { toFun := fun Y ↦ mkModeVec
        (Y 1)
        ((-(P.k₁ * lam ^ 2 + P.l ^ 2 * P.k₃) * Y 0 - P.k₁ * lam * Y 2 -
          P.l * (P.k₁ + P.k₃) * lam * Y 4) / P.ρ₁)
        (Y 3)
        ((-P.k₁ * lam * Y 0 - (P.k₂ * lam ^ 2 + P.k₁) * Y 2 - P.l * P.k₁ * Y 4) / P.ρ₂)
        (Y 5)
        ((-P.l * (P.k₁ + P.k₃) * lam * Y 0 - P.l * P.k₁ * Y 2 -
          (P.k₃ * lam ^ 2 + P.l ^ 2 * P.k₁) * Y 4) / P.ρ₁)
      map_add' := fun Y Z ↦ by ext i; fin_cases i <;> simp [mkModeVec] <;> ring
      map_smul' := fun r Y ↦ by ext i; fin_cases i <;> simp [mkModeVec] <;> ring }

private noncomputable def modeMatB (P : BresseParams) (n : ℕ) : ModeVec →L[ℝ] ModeVec :=
  let lam := modeFreq P.L n
  LinearMap.toContinuousLinearMap
    { toFun := fun Y ↦ mkModeVec 0 0 0 ((lam ^ 2 / P.ρ₂) * Y 2) 0 0
      map_add' := fun Y Z ↦ by ext i; fin_cases i <;> simp [mkModeVec]; ring
      map_smul' := fun r Y ↦ by ext i; fin_cases i <;> simp [mkModeVec]; ring }

private noncomputable def gExt (g : ℝ → ℝ) (u : ℝ) : ℝ := g (max u 0)

private lemma continuous_gExt {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) :
    Continuous (gExt g) :=
  hg.comp_continuous (continuous_id.max continuous_const) fun u ↦ le_max_right u 0

private lemma gExt_of_nonneg (g : ℝ → ℝ) {u : ℝ} (hu : 0 ≤ u) : gExt g u = g u := by
  simp [gExt, max_eq_left hu]

/-- Integrated Volterra kernel `K_n(t, τ) = A_n + (∫_0^{t-τ} g(u) du) B_n` for mode `n : ℕ`. -/
noncomputable def modeVolterraKernel (P : BresseParams) (g : ℝ → ℝ) (n : ℕ)
    (t τ : ℝ) : ModeVec →L[ℝ] ModeVec :=
  modeMatA P n + (∫ u in (0 : ℝ)..(t - τ), gExt g u) • modeMatB P n

/-- Joint continuity of `modeVolterraKernel P g n` when `g` is continuous on `[0, ∞)`. -/
theorem continuous_modeVolterraKernel (P : BresseParams) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (n : ℕ) :
    Continuous (modeVolterraKernel P g n).uncurry := by
  have hgE := continuous_gExt hg
  have hprim : Continuous (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, gExt g u) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hgE.intervalIntegrable a b) 0
  exact continuous_const.add
    ((hprim.comp (continuous_fst.sub continuous_snd)).smul continuous_const)

/-- Unique global `C²` modal trajectory `Y_n(t)` on `[0, ∞)` with initial state `Y₀`. -/
noncomputable def modeState (P : BresseParams) (g : ℝ → ℝ) (n : ℕ)
    (Y₀ : ModeVec) (t : ℝ) : ModeVec :=
  MeasureTheory.volterraNeumannSolution (modeVolterraKernel P g n) 0
    (fun _ ↦ Y₀) (max t 0)

/-- Modal displacement trajectory `φ_n(t)` for mode `n : ℕ`. -/
noncomputable def modePhi (P : BresseParams) (g : ℝ → ℝ) (n : ℕ)
    (a₀ a₁ b₀ b₁ c₀ c₁ : ℝ) (t : ℝ) : ℝ :=
  modeState P g n (mkModeVec a₀ a₁ b₀ b₁ c₀ c₁) t 0

/-- Modal shear angle trajectory `ψ_n(t)` for mode `n : ℕ`. -/
noncomputable def modePsi (P : BresseParams) (g : ℝ → ℝ) (n : ℕ)
    (a₀ a₁ b₀ b₁ c₀ c₁ : ℝ) (t : ℝ) : ℝ :=
  modeState P g n (mkModeVec a₀ a₁ b₀ b₁ c₀ c₁) t 2

/-- Modal longitudinal displacement trajectory `w_n(t)` for mode `n : ℕ`. -/
noncomputable def modeW (P : BresseParams) (g : ℝ → ℝ) (n : ℕ)
    (a₀ a₁ b₀ b₁ c₀ c₁ : ℝ) (t : ℝ) : ℝ :=
  modeState P g n (mkModeVec a₀ a₁ b₀ b₁ c₀ c₁) t 4

lemma modePhi_def (P : BresseParams) (g : ℝ → ℝ) (n : ℕ)
    (a₀ a₁ b₀ b₁ c₀ c₁ : ℝ) (t : ℝ) :
    modePhi P g n a₀ a₁ b₀ b₁ c₀ c₁ t =
      modeState P g n (mkModeVec a₀ a₁ b₀ b₁ c₀ c₁) t 0 := by rfl

lemma modePsi_def (P : BresseParams) (g : ℝ → ℝ) (n : ℕ)
    (a₀ a₁ b₀ b₁ c₀ c₁ : ℝ) (t : ℝ) :
    modePsi P g n a₀ a₁ b₀ b₁ c₀ c₁ t =
      modeState P g n (mkModeVec a₀ a₁ b₀ b₁ c₀ c₁) t 2 := by rfl

lemma modeW_def (P : BresseParams) (g : ℝ → ℝ) (n : ℕ)
    (a₀ a₁ b₀ b₁ c₀ c₁ : ℝ) (t : ℝ) :
    modeW P g n a₀ a₁ b₀ b₁ c₀ c₁ t =
      modeState P g n (mkModeVec a₀ a₁ b₀ b₁ c₀ c₁) t 4 := by rfl

/-- `modeState P g n Y₀` solves the Volterra second-kind equation on `[0, T]` for `T ≥ 0`. -/
theorem isVolterra_modeState (P : BresseParams) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (n : ℕ) (Y₀ : ModeVec) {T : ℝ} (hT : 0 ≤ T) :
    MeasureTheory.IsVolterraSecondKindSolutionOn (modeVolterraKernel P g n) 0 T
      (fun _ ↦ Y₀) (modeState P g n Y₀) := by
  have hsol := MeasureTheory.isVolterraSecondKindSolutionOn_volterraNeumannSolution hT
    (continuous_modeVolterraKernel P hg n).continuousOn (continuousOn_const (c := Y₀))
  refine ⟨hsol.1.congr fun t ht ↦ by simp [modeState, max_eq_left ht.1], fun t ht ↦ ?_⟩
  have heq := hsol.2 t ht
  have hmax : modeState P g n Y₀ t =
      MeasureTheory.volterraNeumannSolution (modeVolterraKernel P g n) 0 (fun _ ↦ Y₀) t := by
    simp [modeState, max_eq_left ht.1]
  rw [hmax, ← heq]
  congr 1
  exact MeasureTheory.volterraOp_congr_Icc hT
    (fun s hs ↦ by simp [modeState, max_eq_left hs.1]) ht

/-- Initial condition `modeState P g n Y₀ 0 = Y₀`. -/
@[simp] theorem modeState_zero (P : BresseParams) (g : ℝ → ℝ) (n : ℕ) (Y₀ : ModeVec) :
    modeState P g n Y₀ 0 = Y₀ := by
  simp [modeState]

/-- For `t ≥ 0`, `modeState P g n Y₀ t` equals `volterraNeumannSolution` at `t`. -/
theorem modeState_of_nonneg (P : BresseParams) (g : ℝ → ℝ) (n : ℕ) (Y₀ : ModeVec)
    {t : ℝ} (ht : 0 ≤ t) :
    modeState P g n Y₀ t =
      MeasureTheory.volterraNeumannSolution (modeVolterraKernel P g n) 0 (fun _ ↦ Y₀) t := by
  simp [modeState, max_eq_left ht]

/-- Continuity of `modeState P g n Y₀` on `[0, ∞)`. -/
theorem continuousOn_modeState (P : BresseParams) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (n : ℕ) (Y₀ : ModeVec) :
    ContinuousOn (modeState P g n Y₀) (Ici 0) := by
  intro t (ht : 0 ≤ t)
  have hc := (isVolterra_modeState P hg n Y₀ (by linarith : 0 ≤ t + 1)).1
  have hmem : Icc 0 (t + 1) ∈ 𝓝[Ici 0] t :=
    mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, show t < t + 1 by linarith,
      fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩
  exact (hc t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hmem

/-- Global continuity of `modeState P g n Y₀` on `ℝ`. -/
theorem continuous_modeState (P : BresseParams) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (n : ℕ) (Y₀ : ModeVec) :
    Continuous (modeState P g n Y₀) := by
  have heq : modeState P g n Y₀ = fun t ↦ modeState P g n Y₀ (max t 0) := by
    ext t; simp [modeState]
  rw [heq]
  exact (continuousOn_modeState P hg n Y₀).comp_continuous
    (continuous_id.max continuous_const) fun t ↦ le_max_right t 0

/-- Scalar linearity `modeState P g n (r • Y₀) t = r • modeState P g n Y₀ t`. -/
theorem modeState_smul (P : BresseParams) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (n : ℕ) (r : ℝ) (Y₀ : ModeVec) {t : ℝ} (ht : 0 ≤ t) :
    modeState P g n (r • Y₀) t = r • modeState P g n Y₀ t := by
  have hbase := isVolterra_modeState P hg n Y₀ ht
  have hK : ContinuousOn (modeVolterraKernel P g n).uncurry (Icc 0 t ×ˢ Icc 0 t) :=
    (continuous_modeVolterraKernel P hg n).continuousOn
  have hscaled : MeasureTheory.IsVolterraSecondKindSolutionOn (modeVolterraKernel P g n) 0 t
      (fun _ ↦ r • Y₀) (fun s ↦ r • modeState P g n Y₀ s) := by
    refine ⟨hbase.1.const_smul r, fun s hs ↦ ?_⟩
    have hvol : MeasureTheory.volterraOp (modeVolterraKernel P g n) 0
        (fun τ ↦ r • modeState P g n Y₀ τ) s =
        r • MeasureTheory.volterraOp (modeVolterraKernel P g n) 0 (modeState P g n Y₀) s := by
      simp only [MeasureTheory.volterraOp_apply, map_smul, intervalIntegral.integral_smul]
    rw [hvol, ← smul_sub, hbase.2 s hs]
  have heq1 := hscaled.eq_volterraNeumannSolution ht hK continuousOn_const
    (⟨ht, le_rfl⟩ : t ∈ Icc 0 t)
  have heq2 := (isVolterra_modeState P hg n (r • Y₀) ht).eq_volterraNeumannSolution
    ht hK continuousOn_const (⟨ht, le_rfl⟩ : t ∈ Icc 0 t)
  rw [heq2, ← heq1]

private lemma intervalIntegral_triangular_swap_real {t : ℝ} (ht : 0 ≤ t)
    (F : ℝ → ℝ → ModeVec) (hF : ContinuousOn F.uncurry (Icc 0 t ×ˢ Icc 0 t)) :
    (∫ s in (0 : ℝ)..t, ∫ τ in (0 : ℝ)..s, F s τ) =
      ∫ τ in (0 : ℝ)..t, ∫ s in τ..t, F s τ := by
  classical
  let H : ℝ → ℝ → ModeVec := fun τ s ↦ if τ ≤ s then F s τ else 0
  have hmeas_set : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
    (isClosed_le continuous_fst continuous_snd).measurableSet
  have hF_swap : ContinuousOn (fun p : ℝ × ℝ ↦ F p.2 p.1) (Icc 0 t ×ˢ Icc 0 t) :=
    hF.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩
  have hH_meas : AEStronglyMeasurable H.uncurry
      (volume.restrict (uIoc 0 t ×ˢ uIoc 0 t)) := by
    have hint_on : IntegrableOn (fun p : ℝ × ℝ ↦ F p.2 p.1) (uIoc 0 t ×ˢ uIoc 0 t) volume :=
      (hF_swap.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono (uIoc_of_le ht ▸ Ioc_subset_Icc_self)
          (uIoc_of_le ht ▸ Ioc_subset_Icc_self))
    have h_eq : H.uncurry = Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2} (fun p ↦ F p.2 p.1) := by
      ext ⟨τ, s⟩; simp [H, Set.indicator_apply]
    exact h_eq ▸ hint_on.aestronglyMeasurable.indicator hmeas_set
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF
  have hH_int : IntegrableOn H.uncurry (uIoc 0 t ×ˢ uIoc 0 t) volume := by
    have hfin : volume (uIoc 0 t ×ˢ uIoc 0 t) < ⊤ :=
      lt_of_le_of_lt (measure_mono (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
        (isCompact_uIcc.prod isCompact_uIcc).measure_lt_top
    refine Integrable.mono' (integrableOn_const (hs := hfin.ne) (C := max B 0)) hH_meas ?_
    refine ae_restrict_of_forall_mem (measurableSet_uIoc.prod measurableSet_uIoc)
      fun ⟨τ, s⟩ hmem ↦ ?_
    rw [uIoc_of_le ht] at hmem
    dsimp [H, Function.uncurry]
    split_ifs
    · exact (hB (s, τ) ⟨Ioc_subset_Icc_self hmem.2, Ioc_subset_Icc_self hmem.1⟩).trans
        (le_max_left _ _)
    · simp
  have hswap := intervalIntegral_intervalIntegral_swap (F := H) (a := 0) (b := t) (c := 0) (d := t)
    hH_int
  have hL : (∫ τ in (0 : ℝ)..t, ∫ s in (0 : ℝ)..t, H τ s) =
      ∫ τ in (0 : ℝ)..t, ∫ s in τ..t, F s τ := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun τ hτ ↦ ?_)
    rw [uIoc_of_le ht] at hτ
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le hτ.2,
      ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_left hτ.1.le),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [ae_iff.2 (show volume {s : ℝ | ¬ s ≠ τ} = 0 by simp)] with s hsne hs
    simp only [H, Set.indicator_apply, mem_Ioc]
    by_cases hle : τ ≤ s
    · simp [hle, lt_of_le_of_ne hle (Ne.symm hsne), hs.2]
    · simp [hle, not_lt.2 (le_of_not_ge hle)]
  have hR : (∫ s in (0 : ℝ)..t, ∫ τ in (0 : ℝ)..t, H τ s) =
      ∫ s in (0 : ℝ)..t, ∫ τ in (0 : ℝ)..s, F s τ := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
    rw [uIoc_of_le ht] at hs
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le hs.1.le,
      ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_right hs.2),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioc (Filter.Eventually.of_forall fun τ hτ ↦ ?_)
    simp only [H, Set.indicator_apply, mem_Ioc]
    by_cases hle : τ ≤ s <;> simp [hle, hτ.1]
  rw [← hR, ← hL, hswap.symm]

/-- Right-hand side of the 6D modal integro-differential ODE system for mode `n : ℕ`. -/
noncomputable def modeRHS (P : BresseParams) (g : ℝ → ℝ) (n : ℕ)
    (Y : ℝ → ModeVec) (s : ℝ) : ModeVec :=
  modeMatA P n (Y s) + ∫ τ in (0 : ℝ)..s, gExt g (s - τ) • modeMatB P n (Y τ)

/-- Continuity of `modeRHS P g n Y` when `g` is continuous on `[0, ∞)` and `Y` is continuous. -/
theorem continuous_modeRHS (P : BresseParams) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (n : ℕ) {Y : ℝ → ModeVec} (hY : Continuous Y) :
    Continuous (modeRHS P g n Y) := by
  have hgE := continuous_gExt hg
  let F : ℝ → ℝ → ModeVec := fun s τ ↦ gExt g (s - τ) • modeMatB P n (Y τ)
  have hF : Continuous F.uncurry :=
    (hgE.comp (continuous_fst.sub continuous_snd)).smul
      ((modeMatB P n).continuous.comp (hY.comp continuous_snd))
  have hconv : Continuous (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s, F s τ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hF continuous_id
  exact ((modeMatA P n).continuous.comp hY).add hconv

/-- Equivalence between the Volterra integral operator `volterraOp (modeVolterraKernel P g n) 0 Y t`
and the integrated modal ODE right-hand side `∫ s in 0..t, modeRHS P g n Y s` for any continuous
`Y : ℝ → ModeVec`. -/
theorem volterraOp_modeVolterraKernel_eq_integral_modeRHS (P : BresseParams) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (n : ℕ) {Y : ℝ → ModeVec} (hY : Continuous Y)
    {t : ℝ} (ht : 0 ≤ t) :
    MeasureTheory.volterraOp (modeVolterraKernel P g n) 0 Y t =
      ∫ s in (0 : ℝ)..t, modeRHS P g n Y s := by
  rw [MeasureTheory.volterraOp_apply]
  have hgE := continuous_gExt hg
  let F : ℝ → ℝ → ModeVec := fun s τ ↦ gExt g (s - τ) • modeMatB P n (Y τ)
  have hF_cont : Continuous F.uncurry :=
    (hgE.comp (continuous_fst.sub continuous_snd)).smul
      ((modeMatB P n).continuous.comp (hY.comp continuous_snd))
  have hswap := intervalIntegral_triangular_swap_real ht F hF_cont.continuousOn
  have hint1 : IntervalIntegrable (fun s ↦ modeMatA P n (Y s)) volume 0 t :=
    ((modeMatA P n).continuous.comp hY).intervalIntegrable 0 t
  have hint2 : IntervalIntegrable (fun s ↦ ∫ τ in (0 : ℝ)..s, F s τ) volume 0 t :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hF_cont continuous_id
      ).intervalIntegrable 0 t
  change (∫ τ in (0 : ℝ)..t, modeVolterraKernel P g n t τ (Y τ)) =
    ∫ s in (0 : ℝ)..t, (modeMatA P n (Y s) + ∫ τ in (0 : ℝ)..s, F s τ)
  rw [intervalIntegral.integral_add hint1 hint2, hswap]
  have hintB : IntervalIntegrable (fun τ ↦ ∫ s in τ..t, F s τ) volume 0 t := by
    have hB : (fun τ ↦ ∫ s in τ..t, F s τ) =
        fun τ ↦ (∫ u in (0 : ℝ)..(t - τ), gExt g u) • modeMatB P n (Y τ) := by
      ext τ
      simp only [F, intervalIntegral.integral_smul_const]
      have hsub := intervalIntegral.integral_comp_sub_right (fun u ↦ gExt g u) τ (a := τ) (b := t)
      rw [sub_self] at hsub
      rw [hsub]
    rw [hB]
    exact (((intervalIntegral.continuous_primitive (fun a b ↦ hgE.intervalIntegrable a b) 0).comp
      (continuous_const.sub continuous_id)).smul
      ((modeMatB P n).continuous.comp hY)).intervalIntegrable 0 t
  rw [← intervalIntegral.integral_add hint1 hintB]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  simp only [modeVolterraKernel, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, F,
    intervalIntegral.integral_smul_const]
  have hsub := intervalIntegral.integral_comp_sub_right (fun u ↦ gExt g u) τ (a := τ) (b := t)
  rw [sub_self] at hsub
  rw [hsub]

/-- Volterra integral form `Y(t) = Y₀ + ∫_0^t modeRHS P g n Y s ds` for `t ≥ 0`. -/
theorem modeState_eq_integral_modeRHS (P : BresseParams) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (n : ℕ) (Y₀ : ModeVec) {t : ℝ} (ht : 0 ≤ t) :
    modeState P g n Y₀ t = Y₀ + ∫ s in (0 : ℝ)..t, modeRHS P g n (modeState P g n Y₀) s := by
  have hsol := isVolterra_modeState P hg n Y₀ ht
  have heq := eq_add_of_sub_eq (hsol.2 t ⟨ht, le_rfl⟩)
  rw [heq, volterraOp_modeVolterraKernel_eq_integral_modeRHS P hg n
    (continuous_modeState P hg n Y₀) ht]

/-- Right-sided differentiability of `modeState P g n Y₀` on `[0, ∞)`. -/
theorem hasDerivWithinAt_modeState (P : BresseParams) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (n : ℕ) (Y₀ : ModeVec) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (modeState P g n Y₀)
      (modeRHS P g n (modeState P g n Y₀) t) (Ici 0) t := by
  have hc := continuous_modeRHS P hg n (continuous_modeState P hg n Y₀)
  have hd : HasDerivWithinAt
      (fun τ ↦ Y₀ + ∫ s in (0 : ℝ)..τ, modeRHS P g n (modeState P g n Y₀) s)
      (modeRHS P g n (modeState P g n Y₀) t) (Ici 0) t := by
    simpa using ((hc.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt (s := Ici 0)
      ).const_add Y₀
  exact hd.congr (fun τ hτ ↦ modeState_eq_integral_modeRHS P hg n Y₀ hτ)
    (modeState_eq_integral_modeRHS P hg n Y₀ ht)

/-- Coordinate-wise right-sided differentiability of `modeState P g n Y₀` on `[0, ∞)`. -/
theorem hasDerivWithinAt_modeState_coord (P : BresseParams) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (n : ℕ) (Y₀ : ModeVec) (i : Fin 6) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ modeState P g n Y₀ τ i)
      (modeRHS P g n (modeState P g n Y₀) t i) (Ici 0) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_modeState P hg n Y₀ ht)

private lemma modeRHS_coord (P : BresseParams) {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (n : ℕ) {Y : ℝ → ModeVec} (hY : Continuous Y) (i : Fin 6) (s : ℝ) :
    modeRHS P g n Y s i =
      modeMatA P n (Y s) i + ∫ τ in (0 : ℝ)..s, gExt g (s - τ) * (modeMatB P n (Y τ) i) := by
  have hint : IntervalIntegrable
      (fun τ ↦ gExt g (s - τ) • modeMatB P n (Y τ)) volume 0 s :=
    (((continuous_gExt hg).comp (continuous_const.sub continuous_id)).smul
      ((modeMatB P n).continuous.comp hY)).intervalIntegrable 0 s
  change (EuclideanSpace.proj (𝕜 := ℝ) i) (modeRHS P g n Y s) = _
  rw [modeRHS, map_add,
    ← ContinuousLinearMap.intervalIntegral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) i) hint]
  rfl

/-- Coordinate 0 of `modeRHS`: `φ_n' = φ_{n,t}`. -/
theorem modeRHS_zero_eq (P : BresseParams) {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (n : ℕ) {Y : ℝ → ModeVec} (hY : Continuous Y) (s : ℝ) :
    modeRHS P g n Y s 0 = Y s 1 := by
  rw [modeRHS_coord P hg n hY 0 s]; simp [modeMatA, modeMatB]

/-- Coordinate 2 of `modeRHS`: `ψ_n' = ψ_{n,t}`. -/
theorem modeRHS_two_eq (P : BresseParams) {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (n : ℕ) {Y : ℝ → ModeVec} (hY : Continuous Y) (s : ℝ) :
    modeRHS P g n Y s 2 = Y s 3 := by
  rw [modeRHS_coord P hg n hY 2 s]; simp [modeMatA, modeMatB]

/-- Coordinate 4 of `modeRHS`: `w_n' = w_{n,t}`. -/
theorem modeRHS_four_eq (P : BresseParams) {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (n : ℕ) {Y : ℝ → ModeVec} (hY : Continuous Y) (s : ℝ) :
    modeRHS P g n Y s 4 = Y s 5 := by
  rw [modeRHS_coord P hg n hY 4 s]; simp [modeMatA, modeMatB]

/-- Coordinate 1 of `modeRHS`: modal acceleration of `φ_n`. -/
theorem modeRHS_one_eq (P : BresseParams) {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (n : ℕ) {Y : ℝ → ModeVec} (hY : Continuous Y) (s : ℝ) :
    modeRHS P g n Y s 1 =
      (-(P.k₁ * modeFreq P.L n ^ 2 + P.l ^ 2 * P.k₃) * Y s 0 -
        P.k₁ * modeFreq P.L n * Y s 2 -
        P.l * (P.k₁ + P.k₃) * modeFreq P.L n * Y s 4) / P.ρ₁ := by
  rw [modeRHS_coord P hg n hY 1 s]; simp [modeMatA, modeMatB]

/-- Coordinate 3 of `modeRHS`: modal acceleration of `ψ_n` with memory convolution. -/
theorem modeRHS_three_eq (P : BresseParams) {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (n : ℕ) {Y : ℝ → ModeVec} (hY : Continuous Y) {s : ℝ} (hs : 0 ≤ s) :
    modeRHS P g n Y s 3 =
      (-P.k₁ * modeFreq P.L n * Y s 0 - (P.k₂ * modeFreq P.L n ^ 2 + P.k₁) * Y s 2 -
        P.l * P.k₁ * Y s 4) / P.ρ₂ +
      (modeFreq P.L n ^ 2 / P.ρ₂) * ∫ τ in (0 : ℝ)..s, g (s - τ) * Y τ 2 := by
  rw [modeRHS_coord P hg n hY 3 s]
  simp only [modeMatA, modeMatB, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, mkModeVec_three]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le hs] at hτ
  rw [gExt_of_nonneg g (sub_nonneg.mpr hτ.2)]
  ring

/-- Coordinate 5 of `modeRHS`: modal acceleration of `w_n`. -/
theorem modeRHS_five_eq (P : BresseParams) {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (n : ℕ) {Y : ℝ → ModeVec} (hY : Continuous Y) (s : ℝ) :
    modeRHS P g n Y s 5 =
      (-P.l * (P.k₁ + P.k₃) * modeFreq P.L n * Y s 0 - P.l * P.k₁ * Y s 2 -
        (P.k₃ * modeFreq P.L n ^ 2 + P.l ^ 2 * P.k₁) * Y s 4) / P.ρ₁ := by
  rw [modeRHS_coord P hg n hY 5 s]; simp [modeMatA, modeMatB]

/-! ### 2. Single-Mode Strong Solution Constructor -/

private lemma dtH1_smul_const {L : ℝ} {f : ℝ → ℝ} {f' : ℝ → ℝ} (v : SpaceH2 L)
    (hf : ∀ t ≥ 0, HasDerivWithinAt f (f' t) (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    dtH1 (fun τ ↦ f τ • v) t = f' t • h2ToH1L L v := by
  rw [dtH1_def]
  have hd : HasDerivWithinAt (fun τ ↦ h2ToH1L L (f τ • v)) (f' t • h2ToH1L L v) (Ici 0) t := by
    simpa [map_smul] using (hf t ht).smul_const (h2ToH1L L v)
  exact hd.derivWithin (uniqueDiffOn_Ici 0 t ht)

private lemma dttL2_smul_const {L : ℝ} {f f' f'' : ℝ → ℝ} (v : SpaceH2 L)
    (hf : ∀ t ≥ 0, HasDerivWithinAt f (f' t) (Ici 0) t)
    (hf' : ∀ t ≥ 0, HasDerivWithinAt f' (f'' t) (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    dttL2 (fun τ ↦ f τ • v) t = f'' t • h2ValL L v := by
  rw [dttL2_def, dtL2_def, h2ValL_apply]
  have hd : HasDerivWithinAt (fun τ ↦ h1ValL L (dtH1 (fun s ↦ f s • v) τ))
      (f'' t • h1ValL L (h2ToH1L L v)) (Ici 0) t := by
    have hd0 := (hf' t ht).smul_const (h1ValL L (h2ToH1L L v))
    exact hd0.congr (fun τ hτ ↦ by rw [dtH1_smul_const v hf hτ, map_smul])
      (by rw [dtH1_smul_const v hf ht, map_smul])
  exact hd.derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- Single-mode strong solution constructor: for any mode `n : ℕ` and initial scalars
`(a₀, a₁, b₀, b₁, c₀, c₁ : ℝ)`, the `n`-th modal trajectory solves `(P)` strongly on `[0, ∞)`
whenever `g` is continuous on `[0, ∞)`. -/
theorem isStrongSolution_singleMode (P : BresseParams) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (n : ℕ) (a₀ a₁ b₀ b₁ c₀ c₁ : ℝ) :
    IsStrongSolution P g
      (a₀ • sinModeH2 P.hL n) (a₁ • sinModeH1 P.hL n)
      (b₀ • cosModeH2 P.hL n) (b₁ • cosModeH1 P.hL n)
      (c₀ • cosModeH2 P.hL n) (c₁ • cosModeH1 P.hL n)
      (fun t ↦ modePhi P g n a₀ a₁ b₀ b₁ c₀ c₁ t • sinModeH2 P.hL n)
      (fun t ↦ modePsi P g n a₀ a₁ b₀ b₁ c₀ c₁ t • cosModeH2 P.hL n)
      (fun t ↦ modeW P g n a₀ a₁ b₀ b₁ c₀ c₁ t • cosModeH2 P.hL n) := by
  set Y₀ := mkModeVec a₀ a₁ b₀ b₁ c₀ c₁
  set Y := modeState P g n Y₀
  have hY : Continuous Y := continuous_modeState P hg n Y₀
  have hR : Continuous (modeRHS P g n Y) := continuous_modeRHS P hg n hY
  have hcY : ∀ i : Fin 6, Continuous (fun t ↦ Y t i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hY
  have hcR : ∀ i : Fin 6, Continuous (fun t ↦ modeRHS P g n Y t i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hR
  have hd0 : ∀ t ≥ 0, HasDerivWithinAt (fun τ ↦ Y τ 0) (Y t 1) (Ici 0) t := fun t ht ↦
    (hasDerivWithinAt_modeState_coord P hg n Y₀ 0 ht).congr_deriv (modeRHS_zero_eq P hg n hY t)
  have hd2 : ∀ t ≥ 0, HasDerivWithinAt (fun τ ↦ Y τ 2) (Y t 3) (Ici 0) t := fun t ht ↦
    (hasDerivWithinAt_modeState_coord P hg n Y₀ 2 ht).congr_deriv (modeRHS_two_eq P hg n hY t)
  have hd4 : ∀ t ≥ 0, HasDerivWithinAt (fun τ ↦ Y τ 4) (Y t 5) (Ici 0) t := fun t ht ↦
    (hasDerivWithinAt_modeState_coord P hg n Y₀ 4 ht).congr_deriv (modeRHS_four_eq P hg n hY t)
  have hd1 : ∀ t ≥ 0, HasDerivWithinAt (fun τ ↦ Y τ 1) (modeRHS P g n Y t 1) (Ici 0) t :=
    fun t ht ↦ hasDerivWithinAt_modeState_coord P hg n Y₀ 1 ht
  have hd3 : ∀ t ≥ 0, HasDerivWithinAt (fun τ ↦ Y τ 3) (modeRHS P g n Y t 3) (Ici 0) t :=
    fun t ht ↦ hasDerivWithinAt_modeState_coord P hg n Y₀ 3 ht
  have hd5 : ∀ t ≥ 0, HasDerivWithinAt (fun τ ↦ Y τ 5) (modeRHS P g n Y t 5) (Ici 0) t :=
    fun t ht ↦ hasDerivWithinAt_modeState_coord P hg n Y₀ 5 ht
  have hdt0 : ∀ t ≥ 0, dtH1 (fun τ ↦ modePhi P g n a₀ a₁ b₀ b₁ c₀ c₁ τ • sinModeH2 P.hL n) t =
      Y t 1 • sinModeH1 P.hL n :=
    fun t ht ↦ (dtH1_smul_const _ hd0 ht).trans (by rw [h2ToH1L_sinModeH2])
  have hdt2 : ∀ t ≥ 0, dtH1 (fun τ ↦ modePsi P g n a₀ a₁ b₀ b₁ c₀ c₁ τ • cosModeH2 P.hL n) t =
      Y t 3 • cosModeH1 P.hL n :=
    fun t ht ↦ (dtH1_smul_const _ hd2 ht).trans (by rw [h2ToH1L_cosModeH2])
  have hdt4 : ∀ t ≥ 0, dtH1 (fun τ ↦ modeW P g n a₀ a₁ b₀ b₁ c₀ c₁ τ • cosModeH2 P.hL n) t =
      Y t 5 • cosModeH1 P.hL n :=
    fun t ht ↦ (dtH1_smul_const _ hd4 ht).trans (by rw [h2ToH1L_cosModeH2])
  refine
    { mem_φ := fun t _ ↦ Submodule.smul_mem _ _ (sinModeH2_mem_dirichletH2 P.hL n)
      mem_ψ := fun t _ ↦ Submodule.smul_mem _ _ (cosModeH2_mem_meanZeroNeumannH2 P.hL n)
      mem_w := fun t _ ↦ Submodule.smul_mem _ _ (cosModeH2_mem_meanZeroNeumannH2 P.hL n)
      cont_φ := ((hcY 0).smul continuous_const).continuousOn
      cont_ψ := ((hcY 2).smul continuous_const).continuousOn
      cont_w := ((hcY 4).smul continuous_const).continuousOn
      diff_φ := fun t ht ↦ by
        dsimp only [modePhi, Y, Y₀]
        simpa [map_smul] using ((hd0 t ht).smul_const (h2ToH1L P.L (sinModeH2 P.hL n))
          ).differentiableWithinAt
      diff_ψ := fun t ht ↦ by
        dsimp only [modePsi, Y, Y₀]
        simpa [map_smul] using ((hd2 t ht).smul_const (h2ToH1L P.L (cosModeH2 P.hL n))
          ).differentiableWithinAt
      diff_w := fun t ht ↦ by
        dsimp only [modeW, Y, Y₀]
        simpa [map_smul] using ((hd4 t ht).smul_const (h2ToH1L P.L (cosModeH2 P.hL n))
          ).differentiableWithinAt
      cont_dt_φ := ((hcY 1).smul (continuous_const (y := sinModeH1 P.hL n))).continuousOn.congr
        fun t ht ↦ hdt0 t ht
      cont_dt_ψ := ((hcY 3).smul (continuous_const (y := cosModeH1 P.hL n))).continuousOn.congr
        fun t ht ↦ hdt2 t ht
      cont_dt_w := ((hcY 5).smul (continuous_const (y := cosModeH1 P.hL n))).continuousOn.congr
        fun t ht ↦ hdt4 t ht
      mem_dt_φ := fun t ht ↦ hdt0 t ht ▸ Submodule.smul_mem _ _ (sinModeH1_mem_dirichletH1 P.hL n)
      mem_dt_ψ := fun t ht ↦ hdt2 t ht ▸ Submodule.smul_mem _ _ (cosModeH1_mem_meanZeroH1 P.hL n)
      mem_dt_w := fun t ht ↦ hdt4 t ht ▸ Submodule.smul_mem _ _ (cosModeH1_mem_meanZeroH1 P.hL n)
      diff2_φ := fun t ht ↦ (((hd1 t ht).smul_const (sinModeL2 P.hL n)).congr
        (fun τ hτ ↦ by rw [hdt0 τ hτ, map_smul, h1ValL_sinModeH1])
        (by rw [hdt0 t ht, map_smul, h1ValL_sinModeH1])).differentiableWithinAt
      diff2_ψ := fun t ht ↦ (((hd3 t ht).smul_const (cosModeL2 P.hL n)).congr
        (fun τ hτ ↦ by rw [hdt2 τ hτ, map_smul, h1ValL_cosModeH1])
        (by rw [hdt2 t ht, map_smul, h1ValL_cosModeH1])).differentiableWithinAt
      diff2_w := fun t ht ↦ (((hd5 t ht).smul_const (cosModeL2 P.hL n)).congr
        (fun τ hτ ↦ by rw [hdt4 τ hτ, map_smul, h1ValL_cosModeH1])
        (by rw [hdt4 t ht, map_smul, h1ValL_cosModeH1])).differentiableWithinAt
      cont_dtt_φ := ((hcR 1).smul (continuous_const (y := sinModeL2 P.hL n))).continuousOn.congr
        fun t ht ↦ (dttL2_smul_const _ hd0 hd1 ht).trans (by rw [h2ValL_sinModeH2]; rfl)
      cont_dtt_ψ := ((hcR 3).smul (continuous_const (y := cosModeL2 P.hL n))).continuousOn.congr
        fun t ht ↦ (dttL2_smul_const _ hd2 hd3 ht).trans (by rw [h2ValL_cosModeH2]; rfl)
      cont_dtt_w := ((hcR 5).smul (continuous_const (y := cosModeL2 P.hL n))).continuousOn.congr
        fun t ht ↦ (dttL2_smul_const _ hd4 hd5 ht).trans (by rw [h2ValL_cosModeH2]; rfl)
      pde1 := fun t ht ↦ ?_
      pde2 := fun t ht ↦ ?_
      pde3 := fun t ht ↦ ?_
      ic_φ := by simp [modePhi, modeState_zero]
      ic_φt := (hdt0 0 le_rfl).trans (by simp [Y, modeState_zero, Y₀])
      ic_ψ := by simp [modePsi, modeState_zero]
      ic_ψt := (hdt2 0 le_rfl).trans (by simp [Y, modeState_zero, Y₀])
      ic_w := by simp [modeW, modeState_zero]
      ic_wt := (hdt4 0 le_rfl).trans (by simp [Y, modeState_zero, Y₀]) }
  · change P.ρ₁ • dttL2 (fun τ ↦ Y τ 0 • sinModeH2 P.hL n) t - _ - _ = 0
    dsimp only [modePhi, modePsi, modeW, Y, Y₀]
    rw [dttL2_smul_const _ hd0 hd1 ht, h2ValL_sinModeH2, modeRHS_one_eq P hg n hY t,
      map_smul, h2Deriv2L_sinModeH2, map_smul, h2ToH1L_cosModeH2, map_smul, h1DerivL_cosModeH1,
      map_smul, h2ToH1L_cosModeH2, map_smul, h1DerivL_cosModeH1, map_smul, h2ValL_sinModeH2]
    simp only [smul_smul, ← sub_smul, ← add_smul]
    convert zero_smul ℝ (sinModeL2 P.hL n) using 2
    field_simp [P.hρ₁.ne']
    ring
  · change P.ρ₂ • dttL2 (fun τ ↦ Y τ 2 • cosModeH2 P.hL n) t - _ + _ + _ = 0
    dsimp only [modePhi, modePsi, modeW, Y, Y₀]
    have hint : (∫ s in (0 : ℝ)..t, g (t - s) • h2Deriv2L P.L (Y s 2 • cosModeH2 P.hL n)) =
        (-(modeFreq P.L n ^ 2) * ∫ s in (0 : ℝ)..t, g (t - s) * Y s 2) • cosModeL2 P.hL n := by
      have hcongr : (fun s ↦ g (t - s) • h2Deriv2L P.L (Y s 2 • cosModeH2 P.hL n)) =
          fun s ↦ (-(modeFreq P.L n ^ 2) * (g (t - s) * Y s 2)) • cosModeL2 P.hL n := by
        funext s
        rw [map_smul, h2Deriv2L_cosModeH2, smul_smul, smul_smul]
        congr 1; ring
      rw [hcongr, intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul]
    rw [dttL2_smul_const _ hd2 hd3 ht, h2ValL_cosModeH2, modeRHS_three_eq P hg n hY ht,
      hint, map_smul, h2Deriv2L_cosModeH2, map_smul, h2ToH1L_sinModeH2, map_smul,
      h1DerivL_sinModeH1, map_smul, h2ValL_cosModeH2, map_smul, h2ValL_cosModeH2]
    simp only [smul_smul, ← sub_smul, ← add_smul]
    convert zero_smul ℝ (cosModeL2 P.hL n) using 2
    field_simp [P.hρ₂.ne']
    ring
  · change P.ρ₁ • dttL2 (fun τ ↦ Y τ 4 • cosModeH2 P.hL n) t - _ + _ = 0
    dsimp only [modePhi, modePsi, modeW, Y, Y₀]
    rw [dttL2_smul_const _ hd4 hd5 ht, h2ValL_cosModeH2, modeRHS_five_eq P hg n hY t,
      map_smul, h2Deriv2L_cosModeH2, map_smul, h2ToH1L_sinModeH2, map_smul, h1DerivL_sinModeH1,
      map_smul, h2ValL_cosModeH2, map_smul, h2ValL_cosModeH2]
    simp only [smul_smul, ← sub_smul, ← add_smul]
    convert zero_smul ℝ (cosModeL2 P.hL n) using 2
    field_simp [P.hρ₁.ne']
    ring

/-! ### 3. Modal Energy Dissipation and High-Mode Coercivity -/

/-- Modal energy `E_n(t)` of the `n`-th Fourier mode `Y : ℝ → ModeVec`. -/
noncomputable def modeEnergy (P : BresseParams) (g : ℝ → ℝ) (n : ℕ)
    (Y : ℝ → ModeVec) (t : ℝ) : ℝ :=
  let lam := modeFreq P.L n
  (1 / 2 : ℝ) *
    (P.ρ₁ * Y t 1 ^ 2 + P.ρ₂ * Y t 3 ^ 2 + P.ρ₁ * Y t 5 ^ 2 +
      (P.k₂ - ∫ s in (0 : ℝ)..t, g s) * (lam * Y t 2) ^ 2 +
      P.k₃ * (-lam * Y t 4 - P.l * Y t 0) ^ 2 +
      P.k₁ * (lam * Y t 0 + Y t 2 + P.l * Y t 4) ^ 2) +
    (1 / 2 : ℝ) * lam ^ 2 * ∫ s in (0 : ℝ)..t, g (t - s) * (Y t 2 - Y s 2) ^ 2

lemma modeEnergy_def (P : BresseParams) (g : ℝ → ℝ) (n : ℕ) (Y : ℝ → ModeVec) (t : ℝ) :
    modeEnergy P g n Y t =
      (1 / 2 : ℝ) *
        (P.ρ₁ * Y t 1 ^ 2 + P.ρ₂ * Y t 3 ^ 2 + P.ρ₁ * Y t 5 ^ 2 +
          (P.k₂ - ∫ s in (0 : ℝ)..t, g s) * (modeFreq P.L n * Y t 2) ^ 2 +
          P.k₃ * (-modeFreq P.L n * Y t 4 - P.l * Y t 0) ^ 2 +
          P.k₁ * (modeFreq P.L n * Y t 0 + Y t 2 + P.l * Y t 4) ^ 2) +
        (1 / 2 : ℝ) * modeFreq P.L n ^ 2 *
          ∫ s in (0 : ℝ)..t, g (t - s) * (Y t 2 - Y s 2) ^ 2 := by rfl

/-- Modal energy dissipation rate `E_n'(t)` of the `n`-th Fourier mode `Y : ℝ → ModeVec`. -/
noncomputable def modeEnergyDeriv (P : BresseParams) (g : ℝ → ℝ) (n : ℕ)
    (Y : ℝ → ModeVec) (t : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * g t * (modeFreq P.L n * Y t 2) ^ 2 +
    (1 / 2 : ℝ) * modeFreq P.L n ^ 2 *
      ∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) * (Y t 2 - Y s 2) ^ 2

lemma modeEnergyDeriv_def (P : BresseParams) (g : ℝ → ℝ) (n : ℕ)
    (Y : ℝ → ModeVec) (t : ℝ) :
    modeEnergyDeriv P g n Y t =
      -(1 / 2 : ℝ) * g t * (modeFreq P.L n * Y t 2) ^ 2 +
        (1 / 2 : ℝ) * modeFreq P.L n ^ 2 *
          ∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) * (Y t 2 - Y s 2) ^ 2 := by rfl

/-- Initial modal energy `E_n(0)`. -/
theorem modeEnergy_zero (P : BresseParams) (g : ℝ → ℝ) (n : ℕ) (Y : ℝ → ModeVec) :
    modeEnergy P g n Y 0 =
      (1 / 2 : ℝ) *
        (P.ρ₁ * Y 0 1 ^ 2 + P.ρ₂ * Y 0 3 ^ 2 + P.ρ₁ * Y 0 5 ^ 2 +
          P.k₂ * (modeFreq P.L n * Y 0 2) ^ 2 +
          P.k₃ * (-modeFreq P.L n * Y 0 4 - P.l * Y 0 0) ^ 2 +
          P.k₁ * (modeFreq P.L n * Y 0 0 + Y 0 2 + P.l * Y 0 4) ^ 2) := by
  simp [modeEnergy]

/-- Non-negativity `0 ≤ modeEnergy P g n Y t` for `t ≥ 0` under `(A1)`. -/
theorem modeEnergy_nonneg {P : BresseParams} {g : ℝ → ℝ} (hA1 : RelaxationHypA1 P g)
    (n : ℕ) (Y : ℝ → ModeVec) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ modeEnergy P g n Y t := by
  dsimp [modeEnergy]
  have hkc := le_of_lt (kernel_coeff_pos hA1 ht)
  have hconv : 0 ≤ ∫ s in (0 : ℝ)..t, g (t - s) * (Y t 2 - Y s 2) ^ 2 :=
    intervalIntegral.integral_nonneg ht fun s hs ↦
      mul_nonneg (hA1.nonneg _ (sub_nonneg.mpr hs.2)) (sq_nonneg _)
  have a1 : 0 ≤ P.ρ₁ * Y t 1 ^ 2 := mul_nonneg P.hρ₁.le (sq_nonneg _)
  have a2 : 0 ≤ P.ρ₂ * Y t 3 ^ 2 := mul_nonneg P.hρ₂.le (sq_nonneg _)
  have a3 : 0 ≤ P.ρ₁ * Y t 5 ^ 2 := mul_nonneg P.hρ₁.le (sq_nonneg _)
  have a4 : 0 ≤ (P.k₂ - ∫ s in (0 : ℝ)..t, g s) * (modeFreq P.L n * Y t 2) ^ 2 :=
    mul_nonneg hkc (sq_nonneg _)
  have a5 : 0 ≤ P.k₃ * (-modeFreq P.L n * Y t 4 - P.l * Y t 0) ^ 2 :=
    mul_nonneg P.hk₃.le (sq_nonneg _)
  have a6 : 0 ≤ P.k₁ * (modeFreq P.L n * Y t 0 + Y t 2 + P.l * Y t 4) ^ 2 :=
    mul_nonneg P.hk₁.le (sq_nonneg _)
  have a7 : 0 ≤ (1 / 2 : ℝ) * modeFreq P.L n ^ 2 *
      ∫ s in (0 : ℝ)..t, g (t - s) * (Y t 2 - Y s 2) ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hconv
  linarith

private lemma continuousOn_conv_kernelDeriv {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {h : ℝ → ℝ} (hh : ContinuousOn h (Ici 0)) :
    ContinuousOn (fun r ↦ ∫ u in (0 : ℝ)..r, kernelDeriv g u * h (r - u)) (Ici 0) := by
  intro r₀ (hr₀ : 0 ≤ r₀)
  set T := r₀ + 1
  have hT : 0 ≤ T := by linarith
  have hmem : Icc 0 T ∈ 𝓝[Ici 0] r₀ :=
    mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, show r₀ < T by linarith, fun r hr ↦ ⟨hr.2, hr.1.le⟩⟩
  refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hmem
  let hE : ℝ → ℝ := fun x ↦ h (max x 0)
  have hhE : Continuous hE :=
    hh.comp_continuous (continuous_id.max continuous_const) fun x ↦ le_max_right x 0
  have hhE_eq : ∀ x ≥ 0, hE x = h x := fun x hx ↦ by simp [hE, max_eq_left hx]
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn hhE.continuousOn
  set M := max M₀ 0
  have hM : ∀ x ∈ Icc 0 T, |hE x| ≤ M := fun x hx ↦
    (Real.norm_eq_abs _ ▸ hM₀ x hx).trans (le_max_left _ _)
  have hg_unif := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := 0) (b := T)).uniformContinuousOn_of_continuous
      (hA1.continuousOn.mono fun _ (hx : _ ∈ Icc 0 T) ↦ hx.1))
  have hh_unif := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := 0) (b := T)).uniformContinuousOn_of_continuous hhE.continuousOn)
  have hg'_int : ∀ a b r : ℝ, 0 ≤ a → a ≤ b → b ≤ r → r ≤ T →
      IntervalIntegrable (fun u ↦ kernelDeriv g u * h (r - u)) volume a b := by
    intro a b r ha hab hbr _
    refine ((hA1.intervalIntegrable_kernelDeriv ha hab).smul_continuousOn
      (hhE.comp (continuous_const (y := r) |>.sub continuous_id)).continuousOn).congr
      fun u hu ↦ ?_
    rw [uIoc_of_le hab] at hu
    simp [smul_eq_mul, hhE_eq (r - u) (by linarith [hu.2, hbr])]
  have habs_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      ∫ u in a..b, |kernelDeriv g u| = g a - g b := by
    intro a b ha hab
    have hcongr : ∫ u in a..b, |kernelDeriv g u| = ∫ u in a..b, -kernelDeriv g u := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hab] at hu
      exact abs_of_nonpos (hA1.kernelDeriv_nonpos (le_trans ha hu.1))
    rw [hcongr, intervalIntegral.integral_neg, hA1.integral_kernelDeriv_eq_sub ha hab]
    ring
  have hG_nn : 0 ≤ g 0 - g T := by linarith [hA1.antitone le_rfl hT hT]
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := hg_unif (ε / (2 * (M + 1))) (by positivity)
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := hh_unif (ε / (2 * (g 0 - g T + 1))) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r hr hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hr₀_mem : r₀ ∈ Icc 0 T := ⟨hr₀, by linarith⟩
  have hle_case : ∀ r₁ r₂ : ℝ, r₁ ∈ Icc 0 T → r₂ ∈ Icc 0 T → r₁ ≤ r₂ → |r₂ - r₁| < min δ₁ δ₂ →
      |(∫ u in (0 : ℝ)..r₂, kernelDeriv g u * h (r₂ - u)) -
        (∫ u in (0 : ℝ)..r₁, kernelDeriv g u * h (r₁ - u))| < ε := by
    intro r₁ r₂ hr₁ hr₂ hr12 hlt
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hg'_int 0 r₁ r₂ le_rfl hr₁.1 hr12 hr₂.2) (hg'_int r₁ r₂ r₂ hr₁.1 hr12 le_rfl hr₂.2)
    have hsub := intervalIntegral.integral_sub
      (hg'_int 0 r₁ r₂ le_rfl hr₁.1 hr12 hr₂.2) (hg'_int 0 r₁ r₁ le_rfl hr₁.1 le_rfl hr₁.2)
    rw [← hadj, add_sub_right_comm, ← hsub]
    have hI_tail : |∫ u in r₁..r₂, kernelDeriv g u * h (r₂ - u)| ≤ (g r₁ - g r₂) * M := by
      rw [← Real.norm_eq_abs, ← habs_int r₁ r₂ hr₁.1 hr12, ← intervalIntegral.integral_mul_const]
      refine (intervalIntegral.norm_integral_le_integral_norm hr12).trans
        (intervalIntegral.integral_mono_on hr12
          (hg'_int r₁ r₂ r₂ hr₁.1 hr12 le_rfl hr₂.2).norm
          ((hA1.intervalIntegrable_kernelDeriv hr₁.1 hr12).norm.mul_const M) fun u hu ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [← hhE_eq (r₂ - u) (sub_nonneg.mpr hu.2)]
      exact hM (r₂ - u) ⟨sub_nonneg.mpr hu.2, by linarith [hr₂.2, hu.1, hr₁.1]⟩
    have hI_head : |∫ u in (0 : ℝ)..r₁, (kernelDeriv g u * h (r₂ - u) -
        kernelDeriv g u * h (r₁ - u))| ≤ (g 0 - g r₁) * (ε / (2 * (g 0 - g T + 1))) := by
      rw [← Real.norm_eq_abs, ← habs_int 0 r₁ le_rfl hr₁.1, ← intervalIntegral.integral_mul_const]
      refine (intervalIntegral.norm_integral_le_integral_norm hr₁.1).trans
        (intervalIntegral.integral_mono_on hr₁.1
          ((hg'_int 0 r₁ r₂ le_rfl hr₁.1 hr12 hr₂.2).sub
            (hg'_int 0 r₁ r₁ le_rfl hr₁.1 le_rfl hr₁.2)).norm
          ((hA1.intervalIntegrable_kernelDeriv le_rfl hr₁.1).norm.mul_const _) fun u hu ↦ ?_)
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [← hhE_eq (r₂ - u) (by linarith [hu.2, hr12]), ← hhE_eq (r₁ - u) (sub_nonneg.mpr hu.2),
        ← Real.dist_eq]
      exact (hδ₂_spec (r₂ - u) ⟨by linarith [hu.2, hr12], by linarith [hr₂.2, hu.1]⟩
        (r₁ - u) ⟨sub_nonneg.mpr hu.2, by linarith [hr₁.2, hu.1]⟩
        (by rw [Real.dist_eq]; ring_nf; exact lt_of_lt_of_le hlt (min_le_right _ _))).le
    have hg_diff : g r₁ - g r₂ < ε / (2 * (M + 1)) := by
      have h1 := hδ₁_spec r₁ hr₁ r₂ hr₂
        (by rw [Real.dist_eq, abs_sub_comm]; exact lt_of_lt_of_le hlt (min_le_left _ _))
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hA1.antitone hr₁.1 hr₂.1 hr12))] at h1
      exact h1
    have hb1 : (g r₁ - g r₂) * M < ε / 2 := by
      calc (g r₁ - g r₂) * M ≤ (g r₁ - g r₂) * (M + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr (hA1.antitone hr₁.1 hr₂.1 hr12))
        _ < (ε / (2 * (M + 1))) * (M + 1) :=
            mul_lt_mul_of_pos_right hg_diff (by positivity)
        _ = ε / 2 := by field_simp [show M + 1 ≠ 0 by positivity]
    have hb2 : (g 0 - g r₁) * (ε / (2 * (g 0 - g T + 1))) < ε / 2 := by
      have hle_G : g 0 - g r₁ ≤ g 0 - g T := by linarith [hA1.antitone hr₁.1 hT hr₁.2]
      calc (g 0 - g r₁) * (ε / (2 * (g 0 - g T + 1)))
          ≤ (g 0 - g T) * (ε / (2 * (g 0 - g T + 1))) :=
            mul_le_mul_of_nonneg_right hle_G (by positivity)
        _ < (g 0 - g T + 1) * (ε / (2 * (g 0 - g T + 1))) :=
            mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = ε / 2 := by field_simp [show g 0 - g T + 1 ≠ 0 by positivity]
    linarith [abs_add_le
      (∫ u in (0 : ℝ)..r₁, (kernelDeriv g u * h (r₂ - u) - kernelDeriv g u * h (r₁ - u)))
      (∫ u in r₁..r₂, kernelDeriv g u * h (r₂ - u))]
  rcases le_total r r₀ with hrr₀ | hr₀r
  · rw [abs_sub_comm]
    exact hle_case r r₀ hr hr₀_mem hrr₀ (by rwa [abs_sub_comm])
  · exact hle_case r₀ r hr₀_mem hr hr₀r hdist

private lemma intervalIntegral_triangular_swap_kernelDeriv {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {τ : ℝ} (hτ : 0 ≤ τ)
    {φ : ℝ → ℝ → ℝ} (hφ : ContinuousOn φ.uncurry (Icc 0 τ ×ˢ Icc 0 τ)) :
    (∫ x in (0 : ℝ)..τ, ∫ y in x..τ, kernelDeriv g x * φ x y) =
      ∫ y in (0 : ℝ)..τ, ∫ x in (0 : ℝ)..y, kernelDeriv g x * φ x y := by
  classical
  let H : ℝ → ℝ → ℝ := fun x y ↦ if x ≤ y then kernelDeriv g x * φ x y else 0
  have hmeas_set : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
    (isClosed_le continuous_fst continuous_snd).measurableSet
  let _ : IsFiniteMeasure (volume.restrict (uIoc 0 τ)) :=
    uIoc_of_le hτ ▸ Real.isFiniteMeasure_restrict_Ioc 0 τ
  have hg'_int : Integrable (kernelDeriv g) (volume.restrict (uIoc 0 τ)) := by
    rw [uIoc_of_le hτ]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ).mp
      (hA1.intervalIntegrable_kernelDeriv le_rfl hτ)
  have hg'_prod : Integrable (fun p : ℝ × ℝ ↦ kernelDeriv g p.1)
      ((volume.restrict (uIoc 0 τ)).prod (volume.restrict (uIoc 0 τ))) :=
    hg'_int.comp_fst (volume.restrict (uIoc 0 τ))
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hφ
  set B := max B₀ 0
  let ψ : ℝ × ℝ → ℝ := fun p ↦ if p.1 ≤ p.2 then φ p.1 p.2 else 0
  have hψ_meas : AEStronglyMeasurable ψ
      ((volume.restrict (uIoc 0 τ)).prod (volume.restrict (uIoc 0 τ))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hφ_int : IntegrableOn φ.uncurry (uIoc 0 τ ×ˢ uIoc 0 τ) volume :=
      (hφ.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono (uIoc_of_le hτ ▸ Ioc_subset_Icc_self)
          (uIoc_of_le hτ ▸ Ioc_subset_Icc_self))
    have heq : ψ = Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2} φ.uncurry := by
      ext ⟨x, y⟩; simp [ψ, Set.indicator_apply]
    exact heq ▸ hφ_int.aestronglyMeasurable.indicator hmeas_set
  have hH_int : IntegrableOn H.uncurry (uIoc 0 τ ×ˢ uIoc 0 τ) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have heq : H.uncurry = fun p : ℝ × ℝ ↦ ψ p * kernelDeriv g p.1 := by
      ext ⟨x, y⟩; simp [H, ψ, mul_comm]
    rw [heq]
    refine hg'_prod.bdd_mul hψ_meas (c := B) ?_
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    refine ae_restrict_of_forall_mem (measurableSet_uIoc.prod measurableSet_uIoc)
      fun ⟨x, y⟩ hmem ↦ ?_
    rw [uIoc_of_le hτ] at hmem
    dsimp [ψ]
    split_ifs
    · exact (hB₀ (x, y) ⟨Ioc_subset_Icc_self hmem.1, Ioc_subset_Icc_self hmem.2⟩).trans
        (le_max_left _ _)
    · simp [B]
  have hswap := intervalIntegral_intervalIntegral_swap (F := H) (a := 0) (b := τ) (c := 0) (d := τ)
    hH_int
  have hL : (∫ x in (0 : ℝ)..τ, ∫ y in (0 : ℝ)..τ, H x y) =
      ∫ x in (0 : ℝ)..τ, ∫ y in x..τ, kernelDeriv g x * φ x y := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ ?_)
    rw [uIoc_of_le hτ] at hx
    rw [intervalIntegral.integral_of_le hτ, intervalIntegral.integral_of_le hx.2,
      ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_left hx.1.le),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [ae_iff.2 (show volume {y : ℝ | ¬ y ≠ x} = 0 by simp)] with y hyne hy
    simp only [H, Set.indicator_apply, mem_Ioc]
    by_cases hle : x ≤ y
    · simp [hle, lt_of_le_of_ne hle (Ne.symm hyne), hy.2]
    · simp [hle, not_lt.2 (le_of_not_ge hle)]
  have hR : (∫ y in (0 : ℝ)..τ, ∫ x in (0 : ℝ)..τ, H x y) =
      ∫ y in (0 : ℝ)..τ, ∫ x in (0 : ℝ)..y, kernelDeriv g x * φ x y := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy ↦ ?_)
    rw [uIoc_of_le hτ] at hy
    rw [intervalIntegral.integral_of_le hτ, intervalIntegral.integral_of_le hy.1.le,
      ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_right hy.2),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioc (Filter.Eventually.of_forall fun x hx ↦ ?_)
    simp only [H, Set.indicator_apply, mem_Ioc]
    by_cases hle : x ≤ y <;> simp [hle, hx.1]
  rw [← hL, ← hR, hswap]

private lemma conv_eq_integral_conv_kernelDeriv {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {h : ℝ → ℝ} (hh : ContinuousOn h (Ici 0))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    (∫ s in (0 : ℝ)..τ, g (τ - s) * h s) =
      g 0 * (∫ s in (0 : ℝ)..τ, h s) +
        ∫ r in (0 : ℝ)..τ, ∫ u in (0 : ℝ)..r, kernelDeriv g u * h (r - u) := by
  let hE : ℝ → ℝ := fun x ↦ h (max x 0)
  have hhE : Continuous hE :=
    hh.comp_continuous (continuous_id.max continuous_const) fun x ↦ le_max_right x 0
  have hhE_eq : ∀ x ≥ 0, hE x = h x := fun x hx ↦ by simp [hE, max_eq_left hx]
  have hint_0 : IntervalIntegrable (fun s ↦ g 0 * h s) volume 0 τ :=
    ((hh.mono fun _ (hs : _ ∈ Icc 0 τ) ↦ hs.1).const_mul (g 0)).intervalIntegrable_of_Icc
      (μ := volume) hτ
  have hg'_ext : Integrable (Set.indicator (Ioc 0 τ) (kernelDeriv g)) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hτ).mp
      (hA1.intervalIntegrable_kernelDeriv le_rfl hτ)).integrable_indicator measurableSet_Ioc
  have hprim_cont :
      Continuous (fun y : ℝ ↦ ∫ u in (0 : ℝ)..y, Set.indicator (Ioc 0 τ) (kernelDeriv g) u) :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hg'_ext.intervalIntegrable) 0
  have hdecomp : (∫ s in (0 : ℝ)..τ, g (τ - s) * h s) =
      g 0 * (∫ s in (0 : ℝ)..τ, h s) +
        ∫ s in (0 : ℝ)..τ, (∫ u in (0 : ℝ)..(τ - s), kernelDeriv g u) * h s := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hint_0]
    · refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hτ] at hs
      rw [hA1.integral_kernelDeriv_eq_sub le_rfl (sub_nonneg.mpr hs.2)]
      ring
    · let Fp : ℝ → ℝ := fun s ↦
        ∫ u in (0 : ℝ)..(τ - s), Set.indicator (Ioc 0 τ) (kernelDeriv g) u
      have hFp : Continuous Fp :=
        hprim_cont.comp (continuous_const (y := τ) |>.sub continuous_id)
      refine ((hFp.continuousOn.mul
        (hh.mono fun _ (hs : _ ∈ Icc 0 τ) ↦ hs.1)).intervalIntegrable_of_Icc (μ := volume) hτ
        ).congr fun s hs ↦ ?_
      rw [uIoc_of_le hτ] at hs
      simp only [Pi.mul_apply, Fp]
      congr 1
      rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hs.2),
        intervalIntegral.integral_of_le (sub_nonneg.mpr hs.2)]
      refine setIntegral_congr_ae measurableSet_Ioc (ae_of_all _ fun u hu ↦ ?_)
      simp [hu.1, le_trans hu.2 (sub_le_self τ hs.1.le)]
  rw [hdecomp]
  congr 1
  have h1 : (∫ s in (0 : ℝ)..τ, (∫ u in (0 : ℝ)..(τ - s), kernelDeriv g u) * h s) =
      ∫ y in (0 : ℝ)..τ, ∫ u in (0 : ℝ)..y, kernelDeriv g u * h (τ - y) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun y ↦ ∫ u in (0 : ℝ)..y, kernelDeriv g u * h (τ - y)) τ (a := 0) (b := τ)
    rw [sub_self, sub_zero] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hτ] at hs
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun u _ ↦ by simp [sub_sub_cancel]
  have hφ1 : ContinuousOn (Function.uncurry fun _ y : ℝ ↦ hE (τ - y)) (Icc 0 τ ×ˢ Icc 0 τ) :=
    (hhE.comp (continuous_const.sub continuous_snd)).continuousOn
  have hswap1 := intervalIntegral_triangular_swap_kernelDeriv hA1 hτ hφ1
  have h2 : (∫ u in (0 : ℝ)..τ, ∫ y in u..τ, kernelDeriv g u * hE (τ - y)) =
      ∫ u in (0 : ℝ)..τ, ∫ r in u..τ, kernelDeriv g u * hE (r - u) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hτ] at hu
    have h3 := intervalIntegral.integral_comp_sub_left
      (fun y ↦ kernelDeriv g u * hE (y - u)) (u + τ) (a := u) (b := τ)
    have ha1 : u + τ - τ = u := by ring
    have ha2 : u + τ - u = τ := by ring
    rw [ha1, ha2] at h3
    rw [← h3]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    congr 2; ring
  have hφ2 : ContinuousOn (Function.uncurry fun u r : ℝ ↦ hE (r - u)) (Icc 0 τ ×ˢ Icc 0 τ) :=
    (hhE.comp (continuous_snd.sub continuous_fst)).continuousOn
  have hswap2 := intervalIntegral_triangular_swap_kernelDeriv hA1 hτ hφ2
  rw [h1]
  have h1' : (∫ y in (0 : ℝ)..τ, ∫ u in (0 : ℝ)..y, kernelDeriv g u * h (τ - y)) =
      ∫ y in (0 : ℝ)..τ, ∫ u in (0 : ℝ)..y, kernelDeriv g u * hE (τ - y) := by
    refine intervalIntegral.integral_congr fun y hy ↦ intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [uIcc_of_le hτ] at hy
    rw [hhE_eq (τ - y) (sub_nonneg.mpr hy.2)]
  rw [h1', ← hswap1, h2, hswap2]
  refine intervalIntegral.integral_congr fun r hr ↦ intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le hτ] at hr
  rw [uIcc_of_le hr.1] at hu
  rw [hhE_eq (r - u) (sub_nonneg.mpr hu.2)]

private lemma hasDerivWithinAt_conv_kernel {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {h : ℝ → ℝ} (hh : ContinuousOn h (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, g (τ - s) * h s)
      (g 0 * h t + ∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) * h s) (Ici 0) t := by
  let hE : ℝ → ℝ := fun x ↦ h (max x 0)
  have hhE : Continuous hE :=
    hh.comp_continuous (continuous_id.max continuous_const) fun x ↦ le_max_right x 0
  have hhE_eq : ∀ x ≥ 0, hE x = h x := fun x hx ↦ by simp [hE, max_eq_left hx]
  let K : ℝ → ℝ := fun r ↦ ∫ u in (0 : ℝ)..r, kernelDeriv g u * h (r - u)
  let KE : ℝ → ℝ := fun r ↦ K (max r 0)
  have hKE : Continuous KE :=
    (continuousOn_conv_kernelDeriv hA1 hh).comp_continuous (continuous_id.max continuous_const)
      fun r ↦ le_max_right r 0
  have hKE_eq : ∀ r ≥ 0, KE r = K r := fun r hr ↦ by simp [KE, max_eq_left hr]
  have hd1 : HasDerivWithinAt (fun τ ↦ g 0 * ∫ s in (0 : ℝ)..τ, hE s) (g 0 * h t) (Ici 0) t := by
    have h0 := ((hhE.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt (s := Ici 0)
      ).const_mul (g 0)
    rwa [hhE_eq t ht] at h0
  have hd2 : HasDerivWithinAt (fun τ ↦ ∫ r in (0 : ℝ)..τ, KE r)
      (∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) * h s) (Ici 0) t := by
    have h0 := (hKE.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt (s := Ici 0)
    rw [hKE_eq t ht] at h0
    refine h0.congr_deriv ?_
    dsimp [K]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun u ↦ kernelDeriv g u * h (t - u)) t (a := 0) (b := t)
    rw [sub_self, sub_zero] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun s _ ↦ by simp [sub_sub_cancel]
  refine (hd1.add hd2).congr (fun τ hτ ↦ ?_) ?_
  · rw [conv_eq_integral_conv_kernelDeriv hA1 hh hτ]
    congr 1
    · congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hτ] at hs
      exact (hhE_eq s hs.1).symm
    · refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hτ] at hr
      exact (hKE_eq r hr.1).symm
  · rw [conv_eq_integral_conv_kernelDeriv hA1 hh ht]
    congr 1
    · congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      exact (hhE_eq s hs.1).symm
    · refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le ht] at hr
      exact (hKE_eq r hr.1).symm

private lemma scalar_memory_deriv {P : BresseParams} {g : ℝ → ℝ} (hA1 : RelaxationHypA1 P g)
    {f f' : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hdf : ∀ t ≥ 0, HasDerivWithinAt f (f' t) (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, g (τ - s) * (f τ - f s) ^ 2)
      ((∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) * (f t - f s) ^ 2) +
        2 * f' t * ∫ s in (0 : ℝ)..t, g (t - s) * (f t - f s)) (Ici 0) t := by
  have hd_I0 := hasDerivWithinAt_conv_kernel hA1 (continuousOn_const (c := (1 : ℝ))) ht
  have hd_I1 := hasDerivWithinAt_conv_kernel hA1 hf ht
  have hd_I2 := hasDerivWithinAt_conv_kernel hA1 (hf.pow 2) ht
  have hdf2 : HasDerivWithinAt (fun τ ↦ f τ ^ 2) (2 * f t * f' t) (Ici 0) t :=
    ((hdf t ht).mul (hdf t ht)).congr (fun τ _ ↦ by simp [sq]) (by simp [sq])
      |>.congr_deriv (by ring)
  have hd_term1 := hdf2.mul hd_I0
  have hd_term2 := ((hdf t ht).const_mul (2 : ℝ)).mul hd_I1
  have hcongr : ∀ τ ≥ 0, (∫ s in (0 : ℝ)..τ, g (τ - s) * (f τ - f s) ^ 2) =
      f τ ^ 2 * (∫ s in (0 : ℝ)..τ, g (τ - s) * 1) -
        2 * f τ * (∫ s in (0 : ℝ)..τ, g (τ - s) * f s) +
        (∫ s in (0 : ℝ)..τ, g (τ - s) * f s ^ 2) := by
    intro τ hτ
    have hf_sub : ContinuousOn f (uIcc 0 τ) :=
      hf.mono fun x hx ↦ (uIcc_of_le hτ ▸ hx).1
    have hg_int := (hA1.continuousOn.comp (continuousOn_const.sub continuousOn_id)
      fun _ (hs : _ ∈ Icc 0 τ) ↦ sub_nonneg.mpr hs.2).intervalIntegrable_of_Icc (μ := volume) hτ
    have h0 : IntervalIntegrable (fun s ↦ g (τ - s) * 1) volume 0 τ :=
      hg_int.congr fun _ _ ↦ (mul_one _).symm
    have h1 : IntervalIntegrable (fun s ↦ g (τ - s) * f s) volume 0 τ :=
      (hg_int.smul_continuousOn hf_sub).congr fun _ _ ↦ smul_eq_mul _ _
    have h2 : IntervalIntegrable (fun s ↦ g (τ - s) * f s ^ 2) volume 0 τ :=
      (hg_int.smul_continuousOn (hf_sub.pow 2)).congr fun _ _ ↦ smul_eq_mul _ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (h0.const_mul _) (h1.const_mul _),
      ← intervalIntegral.integral_add ((h0.const_mul _).sub (h1.const_mul _)) h2]
    refine intervalIntegral.integral_congr fun _ _ ↦ by ring
  refine ((hd_term1.sub hd_term2).add hd_I2).congr (fun τ hτ ↦ hcongr τ hτ) (hcongr t ht)
    |>.congr_deriv ?_
  have hf_sub : ContinuousOn f (uIcc 0 t) :=
    hf.mono fun x hx ↦ (uIcc_of_le ht ▸ hx).1
  have hg_int := (hA1.continuousOn.comp (continuousOn_const.sub continuousOn_id)
    fun _ (hs : _ ∈ Icc 0 t) ↦ sub_nonneg.mpr hs.2).intervalIntegrable_of_Icc (μ := volume) ht
  have hg0 : IntervalIntegrable (fun s ↦ g (t - s) * 1) volume 0 t :=
    hg_int.congr fun _ _ ↦ (mul_one _).symm
  have hg1 : IntervalIntegrable (fun s ↦ g (t - s) * f s) volume 0 t :=
    (hg_int.smul_continuousOn hf_sub).congr fun _ _ ↦ smul_eq_mul _ _
  have hg'_int : IntervalIntegrable (fun s ↦ kernelDeriv g (t - s)) volume 0 t := by
    simpa [sub_self, sub_zero] using
      ((hA1.intervalIntegrable_kernelDeriv le_rfl ht).comp_sub_left t).symm
  have hk0 : IntervalIntegrable (fun s ↦ kernelDeriv g (t - s) * 1) volume 0 t :=
    hg'_int.congr fun _ _ ↦ (mul_one _).symm
  have hk1 : IntervalIntegrable (fun s ↦ kernelDeriv g (t - s) * f s) volume 0 t :=
    (hg'_int.smul_continuousOn hf_sub).congr fun _ _ ↦ smul_eq_mul _ _
  have hk2 : IntervalIntegrable (fun s ↦ kernelDeriv g (t - s) * f s ^ 2) volume 0 t :=
    (hg'_int.smul_continuousOn (hf_sub.pow 2)).congr fun _ _ ↦ smul_eq_mul _ _
  have hsplit_g : (∫ s in (0 : ℝ)..t, g (t - s) * (f t - f s)) =
      f t * (∫ s in (0 : ℝ)..t, g (t - s) * 1) - (∫ s in (0 : ℝ)..t, g (t - s) * f s) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hg0.const_mul _) hg1]
    refine intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hsplit_g' : (∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) * (f t - f s) ^ 2) =
      f t ^ 2 * (∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) * 1) -
        2 * f t * (∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) * f s) +
        (∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) * f s ^ 2) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hk0.const_mul _) (hk1.const_mul _),
      ← intervalIntegral.integral_add ((hk0.const_mul _).sub (hk1.const_mul _)) hk2]
    refine intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hsplit_g, hsplit_g']
  simp only [Pi.pow_apply]
  ring

/-- Exact modal energy dissipation identity along `Y = modeState P g n Y₀` for `t ≥ 0`. -/
theorem hasDerivWithinAt_modeEnergy {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) (n : ℕ) (Y₀ : ModeVec) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (modeEnergy P g n (modeState P g n Y₀))
      (-(1 / 2 : ℝ) * g t * (modeFreq P.L n * modeState P g n Y₀ t 2) ^ 2 +
        (1 / 2 : ℝ) * modeFreq P.L n ^ 2 *
          ∫ s in (0 : ℝ)..t,
            kernelDeriv g (t - s) * (modeState P g n Y₀ t 2 - modeState P g n Y₀ s 2) ^ 2)
      (Ici 0) t := by
  set Y := modeState P g n Y₀
  set lam := modeFreq P.L n
  have hY : Continuous Y := continuous_modeState P hA1.continuousOn n Y₀
  have hcY : ∀ i : Fin 6, Continuous (fun τ ↦ Y τ i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hY
  have hd0 : ∀ τ ≥ 0, HasDerivWithinAt (fun r ↦ Y r 0) (Y τ 1) (Ici 0) τ := fun τ hτ ↦
    (hasDerivWithinAt_modeState_coord P hA1.continuousOn n Y₀ 0 hτ).congr_deriv
      (modeRHS_zero_eq P hA1.continuousOn n hY τ)
  have hd2 : ∀ τ ≥ 0, HasDerivWithinAt (fun r ↦ Y r 2) (Y τ 3) (Ici 0) τ := fun τ hτ ↦
    (hasDerivWithinAt_modeState_coord P hA1.continuousOn n Y₀ 2 hτ).congr_deriv
      (modeRHS_two_eq P hA1.continuousOn n hY τ)
  have hd4 : ∀ τ ≥ 0, HasDerivWithinAt (fun r ↦ Y r 4) (Y τ 5) (Ici 0) τ := fun τ hτ ↦
    (hasDerivWithinAt_modeState_coord P hA1.continuousOn n Y₀ 4 hτ).congr_deriv
      (modeRHS_four_eq P hA1.continuousOn n hY τ)
  have hd1 := hasDerivWithinAt_modeState_coord P hA1.continuousOn n Y₀ 1 ht
  have hd3 := hasDerivWithinAt_modeState_coord P hA1.continuousOn n Y₀ 3 ht
  have hd5 := hasDerivWithinAt_modeState_coord P hA1.continuousOn n Y₀ 5 ht
  have hd_sq : ∀ {u : ℝ → ℝ} {u' : ℝ}, HasDerivWithinAt u u' (Ici 0) t →
      HasDerivWithinAt (fun τ ↦ u τ ^ 2) (2 * u t * u') (Ici 0) t := fun hu ↦
    (hu.mul hu).congr (fun _ _ ↦ by simp [sq]) (by simp [sq]) |>.congr_deriv (by ring)
  have hd_gint : HasDerivWithinAt (fun τ ↦ P.k₂ - ∫ s in (0 : ℝ)..τ, g s) (-g t) (Ici 0) t := by
    have h0 := (HasDerivAt.hasDerivWithinAt (s := Ici 0)
      ((continuous_gExt hA1.continuousOn).integral_hasStrictDerivAt 0 t).hasDerivAt).const_sub P.k₂
    rw [gExt_of_nonneg g ht] at h0
    refine h0.congr (fun τ (hτ : 0 ≤ τ) ↦ ?_) ?_
    · congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hτ] at hs
      exact (gExt_of_nonneg g hs.1).symm
    · congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      exact (gExt_of_nonneg g hs.1).symm
  have hd_mem := scalar_memory_deriv hA1 (hcY 2).continuousOn hd2 ht
  have h1 := (hd_sq hd1).const_mul P.ρ₁
  have h2 := (hd_sq hd3).const_mul P.ρ₂
  have h3 := (hd_sq hd5).const_mul P.ρ₁
  have h4 := hd_gint.mul (hd_sq ((hd2 t ht).const_mul lam))
  have h5 := (hd_sq (((hd4 t ht).const_mul (-lam)).sub ((hd0 t ht).const_mul P.l))).const_mul P.k₃
  have h6 := (hd_sq ((((hd0 t ht).const_mul lam).add (hd2 t ht)).add
    ((hd4 t ht).const_mul P.l))).const_mul P.k₁
  have hsum := (((((h1.add h2).add h3).add h4).add h5).add h6).const_mul (1 / 2 : ℝ)
  have htot := hsum.add (hd_mem.const_mul ((1 / 2 : ℝ) * lam ^ 2))
  refine (htot.congr (fun _ _ ↦ rfl) rfl).congr_deriv ?_
  rw [modeRHS_one_eq P hA1.continuousOn n hY t, modeRHS_three_eq P hA1.continuousOn n hY ht,
    modeRHS_five_eq P hA1.continuousOn n hY t]
  have hg_split : (∫ s in (0 : ℝ)..t, g (t - s) * (Y t 2 - Y s 2)) =
      Y t 2 * (∫ s in (0 : ℝ)..t, g s) - ∫ s in (0 : ℝ)..t, g (t - s) * Y s 2 := by
    have hg_int : IntervalIntegrable (fun s ↦ g (t - s)) volume 0 t :=
      ((hA1.continuousOn.comp (continuousOn_const.sub continuousOn_id)
        fun _ (hs : _ ∈ Icc 0 t) ↦ sub_nonneg.mpr hs.2).intervalIntegrable_of_Icc (μ := volume) ht
        ).congr fun _ _ ↦ rfl
    have hY_sub : ContinuousOn (fun s ↦ Y s 2) (uIcc 0 t) :=
      (hcY 2).continuousOn
    have hsub := intervalIntegral.integral_comp_sub_left g t (a := 0) (b := t)
    rw [sub_self, sub_zero] at hsub
    rw [← hsub, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hg_int.const_mul _)
        ((hg_int.smul_continuousOn hY_sub).congr fun _ _ ↦ smul_eq_mul _ _)]
    refine intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hg_split]
  simp only [Pi.add_apply, Pi.sub_apply]
  dsimp only [Y, lam]
  field_simp [P.hρ₁.ne', P.hρ₂.ne']
  ring

/-- Non-positivity of the modal energy derivative along `modeState P g n Y₀` for `t ≥ 0`. -/
theorem modeEnergyDeriv_nonpos {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) (n : ℕ) (Y₀ : ModeVec) {t : ℝ} (ht : 0 ≤ t) :
    -(1 / 2 : ℝ) * g t * (modeFreq P.L n * modeState P g n Y₀ t 2) ^ 2 +
      (1 / 2 : ℝ) * modeFreq P.L n ^ 2 *
        ∫ s in (0 : ℝ)..t,
          kernelDeriv g (t - s) * (modeState P g n Y₀ t 2 - modeState P g n Y₀ s 2) ^ 2 ≤ 0 := by
  have h1 : 0 ≤ (1 / 2 : ℝ) * g t * (modeFreq P.L n * modeState P g n Y₀ t 2) ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (hA1.nonneg t ht)) (sq_nonneg _)
  have h2 : 0 ≤ ∫ s in (0 : ℝ)..t,
      (-kernelDeriv g (t - s)) * (modeState P g n Y₀ t 2 - modeState P g n Y₀ s 2) ^ 2 :=
    intervalIntegral.integral_nonneg ht fun s hs ↦
      mul_nonneg (neg_nonneg.mpr (hA1.kernelDeriv_nonpos (sub_nonneg.mpr hs.2))) (sq_nonneg _)
  have h3 : (∫ s in (0 : ℝ)..t,
      (-kernelDeriv g (t - s)) * (modeState P g n Y₀ t 2 - modeState P g n Y₀ s 2) ^ 2) =
      -(∫ s in (0 : ℝ)..t,
        kernelDeriv g (t - s) * (modeState P g n Y₀ t 2 - modeState P g n Y₀ s 2) ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun _ _ ↦ by ring
  have h4 : 0 ≤ (1 / 2 : ℝ) * modeFreq P.L n ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  nlinarith

/-- Non-increasing monotonicity of `modeEnergy P g n (modeState P g n Y₀)` on `[0, ∞)`. -/
theorem antitoneOn_modeEnergy {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) (n : ℕ) (Y₀ : ModeVec) :
    AntitoneOn (modeEnergy P g n (modeState P g n Y₀)) (Ici 0) :=
  antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t (ht : 0 ≤ t) ↦ (hasDerivWithinAt_modeEnergy hA1 n Y₀ ht).continuousWithinAt)
    (fun t ht ↦ by
      rw [interior_Ici] at ht
      exact ((hasDerivWithinAt_modeEnergy hA1 n Y₀ ht.le).differentiableWithinAt.differentiableAt
        (Ici_mem_nhds ht)).differentiableWithinAt)
    (fun t ht ↦ by
      rw [interior_Ici] at ht
      rw [((hasDerivWithinAt_modeEnergy hA1 n Y₀ ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv]
      exact modeEnergyDeriv_nonpos hA1 n Y₀ ht.le)

/-- Uniform-in-time modal energy bound `E_n(t) ≤ E_n(0)` for all `t ≥ 0`. -/
theorem modeEnergy_le_modeEnergy_zero {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) (n : ℕ) (Y₀ : ModeVec) {t : ℝ} (ht : 0 ≤ t) :
    modeEnergy P g n (modeState P g n Y₀) t ≤ modeEnergy P g n (modeState P g n Y₀) 0 :=
  antitoneOn_modeEnergy hA1 n Y₀ (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht

/-- Uniform high-mode coercivity: for all modes `n` with `λ_n ≥ 2 l` and all `t ≥ 0`,
`modeEnergy P g n Y t` controls `(1 + λ_n²)(Y₀² + Y₂² + Y₄²) + Y₁² + Y₃² + Y₅²` uniformly in `n`. -/
theorem exists_highMode_coercivity {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) :
    ∃ c > 0, ∀ n : ℕ, 2 * P.l ≤ modeFreq P.L n →
      ∀ (Y : ℝ → ModeVec) {t : ℝ}, 0 ≤ t →
        c * ((1 + modeFreq P.L n ^ 2) * (Y t 0 ^ 2 + Y t 2 ^ 2 + Y t 4 ^ 2) +
          Y t 1 ^ 2 + Y t 3 ^ 2 + Y t 5 ^ 2) ≤ modeEnergy P g n Y t := by
  set α := P.k₂ - kernelMass g
  have hα : 0 < α := sub_pos.mpr hA1.kernelMass_lt
  set r := P.L / Real.pi
  have hr : 0 < r := div_pos P.hL Real.pi_pos
  set κ := min (min P.ρ₁ P.ρ₂) (min α (min P.k₃ P.k₁))
  have hκ : 0 < κ := lt_min (lt_min P.hρ₁ P.hρ₂) (lt_min hα (lt_min P.hk₃ P.hk₁))
  set M := (1 + r ^ 2) * (16 + 9 * r ^ 2) + 1
  have hM : 0 < M := by positivity
  refine ⟨κ / (2 * M), by positivity, fun n hlam Y {t} ht ↦ ?_⟩
  set lam := modeFreq P.L n
  have hlam_min : 1 ≤ r * lam := by
    have h1 := pi_div_le_modeFreq P.hL n
    have h2 := mul_le_mul_of_nonneg_left h1 hr.le
    have h3 : r * (Real.pi / P.L) = 1 := by
      dsimp only [r]; field_simp [P.hL.ne', Real.pi_ne_zero]
    linarith
  have h1_le : 1 ≤ (r * lam) ^ 2 := by nlinarith
  have h1_lam : 1 + lam ^ 2 ≤ (1 + r ^ 2) * lam ^ 2 := by
    have : (r * lam) ^ 2 = r ^ 2 * lam ^ 2 := by ring
    nlinarith [sq_nonneg lam]
  set a := Y t 0; set b := Y t 2; set d := Y t 4
  set S₁ := lam * a + b + P.l * d
  set S₂ := -lam * d - P.l * a
  set X := lam * a + P.l * d
  have hX_sq : X ^ 2 ≤ 2 * S₁ ^ 2 + 2 * b ^ 2 := by
    have hX : X = S₁ - b := by dsimp only [X, S₁]; ring
    rw [hX]; nlinarith [sq_nonneg (S₁ + b)]
  have hXZ : (1 / 4 : ℝ) * lam ^ 2 * (a ^ 2 + d ^ 2) ≤ X ^ 2 + S₂ ^ 2 := by
    have hid : X ^ 2 + S₂ ^ 2 - (1 / 4 : ℝ) * lam ^ 2 * (a ^ 2 + d ^ 2) =
        2 * lam * P.l * (a + d) ^ 2 +
          (1 / 4 : ℝ) * (lam - 2 * P.l) * (3 * lam - 2 * P.l) * (a ^ 2 + d ^ 2) := by
      dsimp only [X, S₂]; ring
    have ht1 : 0 ≤ 2 * lam * P.l * (a + d) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (modeFreq_pos P.hL n).le) P.hl.le)
        (sq_nonneg _)
    have ht2 : 0 ≤ (1 / 4 : ℝ) * (lam - 2 * P.l) * (3 * lam - 2 * P.l) * (a ^ 2 + d ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hlam))
        (by linarith [P.hl])) (by positivity)
    linarith
  have hb_sq : lam ^ 2 * b ^ 2 = (lam * b) ^ 2 := by ring
  have hb0_sq : b ^ 2 ≤ r ^ 2 * (lam * b) ^ 2 := by
    nlinarith [sq_nonneg b]
  have hquad_bound : lam ^ 2 * (a ^ 2 + b ^ 2 + d ^ 2) ≤
      (16 + 9 * r ^ 2) * ((lam * b) ^ 2 + S₂ ^ 2 + S₁ ^ 2) := by
    nlinarith [sq_nonneg (lam * b), sq_nonneg S₁, sq_nonneg S₂, sq_nonneg (r * (lam * b))]
  have hmain_bound : (1 + lam ^ 2) * (a ^ 2 + b ^ 2 + d ^ 2) + Y t 1 ^ 2 + Y t 3 ^ 2 + Y t 5 ^ 2 ≤
      M * (Y t 1 ^ 2 + Y t 3 ^ 2 + Y t 5 ^ 2 + (lam * b) ^ 2 + S₂ ^ 2 + S₁ ^ 2) := by
    have hpos_sum : 0 ≤ a ^ 2 + b ^ 2 + d ^ 2 := by positivity
    have h1 : (1 + lam ^ 2) * (a ^ 2 + b ^ 2 + d ^ 2) ≤
        ((1 + r ^ 2) * lam ^ 2) * (a ^ 2 + b ^ 2 + d ^ 2) :=
      mul_le_mul_of_nonneg_right h1_lam hpos_sum
    have h2 : ((1 + r ^ 2) * lam ^ 2) * (a ^ 2 + b ^ 2 + d ^ 2) =
        (1 + r ^ 2) * (lam ^ 2 * (a ^ 2 + b ^ 2 + d ^ 2)) := by ring
    have h3 : 0 ≤ Y t 1 ^ 2 + Y t 3 ^ 2 + Y t 5 ^ 2 := by positivity
    have h4 : 0 ≤ (lam * b) ^ 2 + S₂ ^ 2 + S₁ ^ 2 := by positivity
    have h5 : (1 + r ^ 2) * (lam ^ 2 * (a ^ 2 + b ^ 2 + d ^ 2)) ≤
        M * ((lam * b) ^ 2 + S₂ ^ 2 + S₁ ^ 2) := by
      have hmul := (mul_le_mul_of_nonneg_left hquad_bound (by positivity : 0 ≤ 1 + r ^ 2)).trans_eq
        (by ring : (1 + r ^ 2) * ((16 + 9 * r ^ 2) * ((lam * b) ^ 2 + S₂ ^ 2 + S₁ ^ 2)) =
          ((1 + r ^ 2) * (16 + 9 * r ^ 2)) * ((lam * b) ^ 2 + S₂ ^ 2 + S₁ ^ 2))
      have hM_ge : (1 + r ^ 2) * (16 + 9 * r ^ 2) ≤ M := by dsimp only [M]; linarith
      exact hmul.trans (mul_le_mul_of_nonneg_right hM_ge h4)
    have h6 : Y t 1 ^ 2 + Y t 3 ^ 2 + Y t 5 ^ 2 ≤
        M * (Y t 1 ^ 2 + Y t 3 ^ 2 + Y t 5 ^ 2) := by
      have hM_ge1 : 1 ≤ M := by dsimp only [M]; nlinarith
      nlinarith
    linarith
  have hE_lower : (1 / 2 : ℝ) * κ *
      (Y t 1 ^ 2 + Y t 3 ^ 2 + Y t 5 ^ 2 + (lam * b) ^ 2 + S₂ ^ 2 + S₁ ^ 2) ≤
      modeEnergy P g n Y t := by
    dsimp [modeEnergy]
    have hconv : 0 ≤ (1 / 2 : ℝ) * lam ^ 2 *
        ∫ s in (0 : ℝ)..t, g (t - s) * (Y t 2 - Y s 2) ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
        (intervalIntegral.integral_nonneg ht fun s hs ↦
          mul_nonneg (hA1.nonneg _ (sub_nonneg.mpr hs.2)) (sq_nonneg _))
    have hα_le : α ≤ P.k₂ - ∫ s in (0 : ℝ)..t, g s := by
      dsimp only [α]
      linarith [integral_kernel_le_kernelMass hA1 ht]
    have hκ1 : κ ≤ P.ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hκ2 : κ ≤ P.ρ₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hκα : κ ≤ α := (min_le_right _ _).trans (min_le_left _ _)
    have hκ3 : κ ≤ P.k₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hκk1 : κ ≤ P.k₁ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have t1 : κ * Y t 1 ^ 2 ≤ P.ρ₁ * Y t 1 ^ 2 := mul_le_mul_of_nonneg_right hκ1 (sq_nonneg _)
    have t2 : κ * Y t 3 ^ 2 ≤ P.ρ₂ * Y t 3 ^ 2 := mul_le_mul_of_nonneg_right hκ2 (sq_nonneg _)
    have t3 : κ * Y t 5 ^ 2 ≤ P.ρ₁ * Y t 5 ^ 2 := mul_le_mul_of_nonneg_right hκ1 (sq_nonneg _)
    have t4 : κ * (lam * b) ^ 2 ≤ (P.k₂ - ∫ s in (0 : ℝ)..t, g s) * (lam * b) ^ 2 :=
      mul_le_mul_of_nonneg_right (hκα.trans hα_le) (sq_nonneg _)
    have t5 : κ * S₂ ^ 2 ≤ P.k₃ * S₂ ^ 2 := mul_le_mul_of_nonneg_right hκ3 (sq_nonneg _)
    have t6 : κ * S₁ ^ 2 ≤ P.k₁ * S₁ ^ 2 := mul_le_mul_of_nonneg_right hκk1 (sq_nonneg _)
    dsimp only [b, S₂, S₁] at t4 t5 t6
    linarith
  have hdiv : (κ / (2 * M)) * M = (1 / 2 : ℝ) * κ := by field_simp [hM.ne']
  calc (κ / (2 * M)) * ((1 + lam ^ 2) * (a ^ 2 + b ^ 2 + d ^ 2) +
        Y t 1 ^ 2 + Y t 3 ^ 2 + Y t 5 ^ 2)
      ≤ (κ / (2 * M)) * (M * (Y t 1 ^ 2 + Y t 3 ^ 2 + Y t 5 ^ 2 +
          (lam * b) ^ 2 + S₂ ^ 2 + S₁ ^ 2)) :=
        mul_le_mul_of_nonneg_left hmain_bound (by positivity)
    _ = (1 / 2 : ℝ) * κ * (Y t 1 ^ 2 + Y t 3 ^ 2 + Y t 5 ^ 2 +
          (lam * b) ^ 2 + S₂ ^ 2 + S₁ ^ 2) := by
        rw [← mul_assoc, hdiv]
    _ ≤ modeEnergy P g n Y t := hE_lower

end Papers.arxiv_2102_12590
end

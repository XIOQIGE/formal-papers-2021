module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefania Bellavia, Natasa Krejic, Benedetta
   Morini, Simone Rebegoldi, "A stochastic first-order trust-region method with inexact
   restoration for finite-sum minimization", arXiv:2107.03129 (v3),
   https://arxiv.org/abs/2107.03129. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2107_03129.Defs

/-!
# SIRTR Standing Assumptions, Lyapunov Function, Index Sets, and Thresholds

Standing assumptions, penalty lower bound `\underline{θ}`, gradient accuracy events, Lyapunov
potential `Φ_k`, iteration index partition sets, and trust-region radius thresholds for
`arXiv:2107.03129v3` (Bellavia, Krejić, Morini, Rebegoldi, 2022).

## Main declarations

* `Papers.arxiv_2107_03129.kappaPhi`, `Papers.arxiv_2107_03129.HasSubsampledBounded`,
  `Papers.arxiv_2107_03129.thetaLow`: boundedness of subsampled objectives (``,
  ``) and penalty lower bound `\underline{θ}` (``).
* `Papers.arxiv_2107_03129.HasComponentLipschitzGrad`, `Papers.arxiv_2107_03129.halfMaxLip`,
  `Papers.arxiv_2107_03129.HasBoundedGradNorm`: global Lipschitz component gradients
  (``), constant `L`, and uniform gradient norm bound (``).
* `Papers.arxiv_2107_03129.accurateGradEst1`, `Papers.arxiv_2107_03129.accurateGradEst2`,
  `Papers.arxiv_2107_03129.isTrueIter`: gradient accuracy events `\mathcal{G}_{k,1}`,
  `\mathcal{G}_{k,2}` (``, ``) and true iterations.
* `Papers.arxiv_2107_03129.lyapunovFun`, `Papers.arxiv_2107_03129.idxI1`,
  `Papers.arxiv_2107_03129.idxI2`: Lyapunov function `(3.27)` and iteration index partition
  sets `(3.22)`–`(3.23)`.
* `Papers.arxiv_2107_03129.eta3`, `Papers.arxiv_2107_03129.deltaDagger`,
  `Papers.arxiv_2107_03129.xiMin`: complexity and radius thresholds (`Lemma 3.10`,
  `Lemma 3.11`, `Lemma 3.12`; `L900`, `L993`, `L1047`).

## Source correspondence

From `SIRTR_arxiv_v3.tex` (`arXiv:2107.03129v3`):
* `Assumption 3.2` (``, `L522–529`), `(3.19)` (``, `L532–534`),
  `(3.21)` (``, `L591`): `HasSubsampledBounded`, `kappaPhi`, `thetaLow`.
* `(3.22)`–`(3.23)` (``–``, `L601–606`): `idxI1`, `idxI2`.
* `(3.27)` (``, `L672`): `lyapunovFun`.
* `(3.38)`–`(3.39)` (``–``, `L821–825`): `accurateGradEst1`,
  `accurateGradEst2`, `isTrueIter`.
* `Assumption 3.3` (``, `L832–835`), `Assumption 3.4` (``, `L841–846`):
  `HasComponentLipschitzGrad`, `halfMaxLip`, `HasBoundedGradNorm`.
* `Lemma 3.10` (``, `L900`), `Lemma 3.11` (``, `L993`),
  `Lemma 3.12` (``, `L1047`), `(3.49)` (``), `(3.55)`
  (``): `eta3`, `deltaDagger`, `xiMin`.

## Formalization notes

* `thetaLow` includes `min θ₀` as a sharp repair covering the boundary case where `θ₀` starts
  below the update fraction `(1 - η)(1 - r)\underline{h}/(2κ_φ + \overline{h})`
  (``, `L591`).
-/

namespace Papers.arxiv_2107_03129

public section

section AssumptionsOnly

/-- Constant `κ_φ = max |f_low| |f_up|` bounding subsampled objective magnitudes. -/
@[expose] def kappaPhi (fLow fUp : ℝ) : ℝ := max |fLow| |fUp|

lemma kappaPhi_def (fLow fUp : ℝ) : kappaPhi fLow fUp = max |fLow| |fUp| := rfl

@[simp, grind =]
lemma kappaPhi_apply (fLow fUp : ℝ) : kappaPhi fLow fUp = max |fLow| |fUp| := rfl

lemma kappaPhi_nonneg (fLow fUp : ℝ) : 0 ≤ kappaPhi fLow fUp := by
  simp [kappaPhi]

/-- Uniform penalty lower bound `\underline{θ}` (with `min θ₀` guarding the case where `θ₀` starts
below the update fraction `(1 - η)(1 - r)\underline{h}/(2κ_φ + \overline{h})`). -/
@[expose] noncomputable def thetaLow (θ₀ η r hLow hHigh κφ : ℝ) : ℝ :=
  min θ₀ ((1 - η) * (1 - r) * hLow / (2 * κφ + hHigh))

lemma thetaLow_def (θ₀ η r hLow hHigh κφ : ℝ) :
    thetaLow θ₀ η r hLow hHigh κφ = min θ₀ ((1 - η) * (1 - r) * hLow / (2 * κφ + hHigh)) := rfl

lemma thetaLow_pos {θ₀ η r hLow hHigh κφ : ℝ} (hθ₀ : 0 < θ₀) (hη : η < 1) (hr : r < 1)
    (hhLow : 0 < hLow) (hhHigh : 0 < hHigh) (hκφ : 0 ≤ κφ) :
    0 < thetaLow θ₀ η r hLow hHigh κφ := by
  rw [thetaLow_def]
  exact lt_min hθ₀ (div_pos (mul_pos (mul_pos (sub_pos.2 hη) (sub_pos.2 hr)) hhLow)
    (by linarith))

/-- Boundedness of all subsampled objectives `f_M(x)` strictly between `fLow` and `fUp` on a set
`Ω ⊆ E` containing every iterate `x_k`. -/
@[expose] def HasSubsampledBounded {E : Type*} {N : ℕ} (φ : Fin N → E → ℝ) (x : ℕ → E)
    (Ω : Set E) (fLow fUp : ℝ) : Prop :=
  (∀ I : Finset (Fin N), I.Nonempty → ∀ y ∈ Ω,
    fLow < subsampleObj φ I y ∧ subsampleObj φ I y < fUp) ∧
    (∀ k : ℕ, x k ∈ Ω)

lemma hasSubsampledBounded_def {E : Type*} {N : ℕ} (φ : Fin N → E → ℝ) (x : ℕ → E) (Ω : Set E)
    (fLow fUp : ℝ) :
    HasSubsampledBounded φ x Ω fLow fUp =
      ((∀ I : Finset (Fin N), I.Nonempty → ∀ y ∈ Ω,
        fLow < subsampleObj φ I y ∧ subsampleObj φ I y < fUp) ∧
        (∀ k : ℕ, x k ∈ Ω)) := rfl

lemma HasSubsampledBounded.kappaPhi_pos {E : Type*} {N : ℕ} {φ : Fin N → E → ℝ} {x : ℕ → E}
    {Ω : Set E} {fLow fUp : ℝ} (hb : HasSubsampledBounded φ x Ω fLow fUp) [NeZero N] :
    0 < kappaPhi fLow fUp := by
  have hx0 := hb.2 0
  have hmem := hb.1 Finset.univ Finset.univ_nonempty (x 0) hx0
  have hlt : fLow < fUp := hmem.1.trans hmem.2
  rw [kappaPhi_def]
  by_contra hle
  have h0 : max |fLow| |fUp| ≤ 0 := not_lt.1 hle
  have h1 : |fLow| ≤ 0 := (le_max_left _ _).trans h0
  have h2 : |fUp| ≤ 0 := (le_max_right _ _).trans h0
  linarith [abs_nonneg fLow, abs_nonneg fUp, abs_nonpos_iff.1 h1, abs_nonpos_iff.1 h2]

lemma HasSubsampledBounded.abs_le_kappaPhi {E : Type*} {N : ℕ} {φ : Fin N → E → ℝ} {x : ℕ → E}
    {Ω : Set E} {fLow fUp : ℝ} (hb : HasSubsampledBounded φ x Ω fLow fUp) {I : Finset (Fin N)}
    (hI : I.Nonempty) {y : E} (hy : y ∈ Ω) :
    |subsampleObj φ I y| ≤ kappaPhi fLow fUp := by
  rcases hb.1 I hI y hy with ⟨hl, hu⟩
  rw [kappaPhi_def, abs_le]
  exact ⟨le_trans (neg_le_max_abs fLow fUp) hl.le,
    le_trans hu.le (le_trans (le_abs_self fUp) (le_max_right _ _))⟩
where
  neg_le_max_abs (a b : ℝ) : -max |a| |b| ≤ a := by
    have h : -a ≤ max |a| |b| := le_trans (neg_le_abs a) (le_max_left _ _)
    linarith

/-- Uniform bound on the gradient estimate norms: `gMax > 0` and `‖g_k‖ ≤ gMax` for all `k`. -/
@[expose] def HasBoundedGradNorm {E : Type*} [NormedAddCommGroup E] {N : ℕ}
    (tr : SIRTRTrajectory E N) (gMax : ℝ) : Prop :=
  0 < gMax ∧ ∀ k : ℕ, ‖tr.grad k‖ ≤ gMax

lemma hasBoundedGradNorm_def {E : Type*} [NormedAddCommGroup E] {N : ℕ}
    (tr : SIRTRTrajectory E N) (gMax : ℝ) :
    HasBoundedGradNorm tr gMax = (0 < gMax ∧ ∀ k : ℕ, ‖tr.grad k‖ ≤ gMax) := rfl

lemma HasBoundedGradNorm.pos {E : Type*} [NormedAddCommGroup E] {N : ℕ}
    {tr : SIRTRTrajectory E N} {gMax : ℝ} (hg : HasBoundedGradNorm tr gMax) : 0 < gMax := hg.1

lemma HasBoundedGradNorm.norm_le {E : Type*} [NormedAddCommGroup E] {N : ℕ}
    {tr : SIRTRTrajectory E N} {gMax : ℝ} (hg : HasBoundedGradNorm tr gMax) (k : ℕ) :
    ‖tr.grad k‖ ≤ gMax := hg.2 k

end AssumptionsOnly

section CompleteAmbient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Global component-wise Lipschitz gradient condition: each `φ_i` has globally
`L_i`-Lipschitz gradient. -/
@[expose] def HasComponentLipschitzGrad {N : ℕ} (φ : Fin N → E → ℝ) (L_comp : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, TauCeti.HasLipschitzGrad (L_comp i) (φ i) (gradient (φ i))

lemma hasComponentLipschitzGrad_def {N : ℕ} (φ : Fin N → E → ℝ) (L_comp : Fin N → ℝ) :
    HasComponentLipschitzGrad φ L_comp =
      ∀ i : Fin N, TauCeti.HasLipschitzGrad (L_comp i) (φ i) (gradient (φ i)) := rfl

@[simp, grind =]
lemma hasComponentLipschitzGrad_iff {N : ℕ} {φ : Fin N → E → ℝ} {L_comp : Fin N → ℝ} :
    HasComponentLipschitzGrad φ L_comp ↔
      ∀ i : Fin N, TauCeti.HasLipschitzGrad (L_comp i) (φ i) (gradient (φ i)) := Iff.rfl

/-- Constant `L = (1 / 2) * max_i L_i` representing half the maximum component gradient
Lipschitz constant. -/
@[expose] noncomputable def halfMaxLip {N : ℕ} [NeZero N] (L_comp : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * Finset.univ.sup' Finset.univ_nonempty L_comp

lemma halfMaxLip_def {N : ℕ} [NeZero N] (L_comp : Fin N → ℝ) :
    halfMaxLip L_comp = (1 / 2 : ℝ) * Finset.univ.sup' Finset.univ_nonempty L_comp := rfl

lemma le_two_mul_halfMaxLip {N : ℕ} [NeZero N] (L_comp : Fin N → ℝ) (i : Fin N) :
    L_comp i ≤ 2 * halfMaxLip L_comp := by
  have hsup : L_comp i ≤ Finset.univ.sup' Finset.univ_nonempty L_comp :=
    Finset.le_sup' L_comp (Finset.mem_univ i)
  rw [halfMaxLip_def]
  linarith

lemma halfMaxLip_nonneg {N : ℕ} [NeZero N] {φ : Fin N → E → ℝ} {L_comp : Fin N → ℝ}
    (hc : HasComponentLipschitzGrad φ L_comp) : 0 ≤ halfMaxLip L_comp := by
  have h0 : 0 ≤ L_comp 0 := (hc 0).nonneg
  have hle := le_two_mul_halfMaxLip L_comp 0
  linarith

/-- First gradient accuracy event: `‖∇ f_N(x_k) - g_k‖ ≤ ν δ_k`. -/
@[expose] def accurateGradEst1 {N : ℕ} (alg : SIRTRAlgorithm E N) (tr : SIRTRTrajectory E N)
    (ν : ℝ) (k : ℕ) : Prop :=
  ‖gradient (fullObj alg.φ) (tr.x k) - tr.grad k‖ ≤ ν * tr.radius k

lemma accurateGradEst1_def {N : ℕ} (alg : SIRTRAlgorithm E N) (tr : SIRTRTrajectory E N)
    (ν : ℝ) (k : ℕ) :
    accurateGradEst1 alg tr ν k =
      (‖gradient (fullObj alg.φ) (tr.x k) - tr.grad k‖ ≤ ν * tr.radius k) := rfl

/-- Second gradient accuracy event: `‖∇ f_N(x_k) - ∇ f_{N_{k+1}^t}(x_k)‖ ≤ ν δ_k`. -/
@[expose] def accurateGradEst2 {N : ℕ} (alg : SIRTRAlgorithm E N) (tr : SIRTRTrajectory E N)
    (ν : ℝ) (k : ℕ) : Prop :=
  ‖gradient (fullObj alg.φ) (tr.x k) -
    gradient (subsampleObj alg.φ (tr.trialSample k)) (tr.x k)‖ ≤ ν * tr.radius k

lemma accurateGradEst2_def {N : ℕ} (alg : SIRTRAlgorithm E N) (tr : SIRTRTrajectory E N)
    (ν : ℝ) (k : ℕ) :
    accurateGradEst2 alg tr ν k =
      (‖gradient (fullObj alg.φ) (tr.x k) -
        gradient (subsampleObj alg.φ (tr.trialSample k)) (tr.x k)‖ ≤ ν * tr.radius k) := rfl

/-- An iteration `k` is true when both gradient accuracy events hold at `k`. -/
@[expose] def isTrueIter {N : ℕ} (alg : SIRTRAlgorithm E N) (tr : SIRTRTrajectory E N)
    (ν : ℝ) (k : ℕ) : Prop :=
  accurateGradEst1 alg tr ν k ∧ accurateGradEst2 alg tr ν k

lemma isTrueIter_def {N : ℕ} (alg : SIRTRAlgorithm E N) (tr : SIRTRTrajectory E N)
    (ν : ℝ) (k : ℕ) :
    isTrueIter alg tr ν k =
      (accurateGradEst1 alg tr ν k ∧ accurateGradEst2 alg tr ν k) := rfl

@[simp, grind =]
lemma isTrueIter_iff {N : ℕ} {alg : SIRTRAlgorithm E N} {tr : SIRTRTrajectory E N}
    {ν : ℝ} {k : ℕ} :
    isTrueIter alg tr ν k ↔ accurateGradEst1 alg tr ν k ∧ accurateGradEst2 alg tr ν k := Iff.rfl

end CompleteAmbient

section LyapunovAndSets

variable {E : Type*}

/-- Lyapunov function `Φ_k = v (Ψ(x_k, N_k, θ_k) + θ_k Σ) + (1 - v) δ_k^2`. -/
@[expose] noncomputable def lyapunovFun {N : ℕ} (alg : SIRTRAlgorithm E N)
    (tr : SIRTRTrajectory E N) (v Sigma : ℝ) (k : ℕ) : ℝ :=
  v * (meritFun alg.φ alg.h (tr.x k) (tr.sample k) (tr.theta k) + tr.theta k * Sigma) +
    (1 - v) * (tr.radius k) ^ 2

lemma lyapunovFun_def {N : ℕ} (alg : SIRTRAlgorithm E N) (tr : SIRTRTrajectory E N)
    (v Sigma : ℝ) (k : ℕ) :
    lyapunovFun alg tr v Sigma k =
      v * (meritFun alg.φ alg.h (tr.x k) (tr.sample k) (tr.theta k) + tr.theta k * Sigma) +
        (1 - v) * (tr.radius k) ^ 2 := rfl

/-- Index set `ℐ₁ = { k ∣ N_k < \widetilde{N}_{k+1} }`. -/
@[expose] def idxI1 {N : ℕ} (tr : SIRTRTrajectory E N) : Set ℕ :=
  {k | (tr.sample k).card < tr.nTilde k}

/-- Index set `ℐ₂ = { k ∣ N_k = \widetilde{N}_{k+1} }`. -/
@[expose] def idxI2 {N : ℕ} (tr : SIRTRTrajectory E N) : Set ℕ :=
  {k | (tr.sample k).card = tr.nTilde k}

@[simp, grind =]
lemma mem_idxI1 {N : ℕ} {tr : SIRTRTrajectory E N} {k : ℕ} :
    k ∈ idxI1 tr ↔ (tr.sample k).card < tr.nTilde k := Iff.rfl

@[simp, grind =]
lemma mem_idxI2 {N : ℕ} {tr : SIRTRTrajectory E N} {k : ℕ} :
    k ∈ idxI2 tr ↔ (tr.sample k).card = tr.nTilde k := Iff.rfl

end LyapunovAndSets

section Thresholds

/-- Acceptance threshold constant
`η₃ = δ_max g_max (θ₀ (2 ν + L) + (1 - \underline{θ}) μ) / (η₁ (1 - η₁) (1 - r) \underline{h})`. -/
@[expose] noncomputable def eta3 (ΔMax gMax θ₀ θLow η r hLow μ ν L : ℝ) : ℝ :=
  ΔMax * gMax * (θ₀ * (2 * ν + L) + (1 - θLow) * μ) / (η * (1 - η) * (1 - r) * hLow)

lemma eta3_def (ΔMax gMax θ₀ θLow η r hLow μ ν L : ℝ) :
    eta3 ΔMax gMax θ₀ θLow η r hLow μ ν L =
      ΔMax * gMax * (θ₀ * (2 * ν + L) + (1 - θLow) * μ) /
        (η * (1 - η) * (1 - r) * hLow) := rfl

lemma eta3_pos {ΔMax gMax θ₀ θLow η r hLow μ ν L : ℝ} (hΔMax : 0 < ΔMax) (hgMax : 0 < gMax)
    (hθ₀ : 0 < θ₀) (hθLow : θLow < 1) (hη0 : 0 < η) (hη1 : η < 1) (hr : r < 1)
    (hhLow : 0 < hLow) (hμ : 0 < μ) (hν : 0 ≤ ν) (hL : 0 ≤ L) :
    0 < eta3 ΔMax gMax θ₀ θLow η r hLow μ ν L := by
  rw [eta3_def]
  have h1 : 0 ≤ θ₀ * (2 * ν + L) := mul_nonneg hθ₀.le (by linarith)
  have h2 : 0 < (1 - θLow) * μ := mul_pos (sub_pos.2 hθLow) hμ
  have hnum : 0 < ΔMax * gMax * (θ₀ * (2 * ν + L) + (1 - θLow) * μ) :=
    mul_pos (mul_pos hΔMax hgMax) (by linarith)
  have hden : 0 < η * (1 - η) * (1 - r) * hLow :=
    mul_pos (mul_pos (mul_pos hη0 (sub_pos.2 hη1)) (sub_pos.2 hr)) hhLow
  exact div_pos hnum hden

/-- Radius threshold `δ†` guaranteeing acceptance on a true iteration before reaching accuracy
`ε`. -/
@[expose] noncomputable def deltaDagger (ε ν η₂ η₃ η₁ L : ℝ) : ℝ :=
  min (ε / (2 * ν)) (min (ε / (2 * η₂)) (min (ε / (2 * η₃)) (ε * (1 - η₁) / (2 * (2 * ν + L)))))

lemma deltaDagger_def (ε ν η₂ η₃ η₁ L : ℝ) :
    deltaDagger ε ν η₂ η₃ η₁ L =
      min (ε / (2 * ν))
        (min (ε / (2 * η₂)) (min (ε / (2 * η₃)) (ε * (1 - η₁) / (2 * (2 * ν + L))))) := rfl

lemma deltaDagger_pos {ε ν η₂ η₃ η₁ L : ℝ} (hε : 0 < ε) (hν : 0 < ν) (hη₂ : 0 < η₂)
    (hη₃ : 0 < η₃) (hη₁ : η₁ < 1) (hL : 0 ≤ L) :
    0 < deltaDagger ε ν η₂ η₃ η₁ L := by
  rw [deltaDagger_def]
  refine lt_min (div_pos hε (by linarith))
    (lt_min (div_pos hε (by linarith))
      (lt_min (div_pos hε (by linarith))
        (div_pos (mul_pos hε (sub_pos.2 hη₁)) (by linarith))))

/-- Lower bound `ξ_min` on the scaling constant `ξ` such that `δ_ε = ε / ξ ≤ δ†`. -/
@[expose] noncomputable def xiMin (ν η₂ η₃ η₁ L : ℝ) : ℝ :=
  max (2 * ν) (max (2 * η₂) (max (2 * η₃) (2 * (2 * ν + L) / (1 - η₁))))

lemma xiMin_def (ν η₂ η₃ η₁ L : ℝ) :
    xiMin ν η₂ η₃ η₁ L =
      max (2 * ν) (max (2 * η₂) (max (2 * η₃) (2 * (2 * ν + L) / (1 - η₁)))) := rfl

lemma xiMin_pos {ν η₂ η₃ η₁ L : ℝ} (hν : 0 < ν) : 0 < xiMin ν η₂ η₃ η₁ L := by
  rw [xiMin_def]
  exact lt_of_lt_of_le (by linarith) (le_max_left _ _)

lemma div_xi_le_deltaDagger {ε ν η₂ η₃ η₁ L ξ : ℝ} (hε : 0 < ε) (hν : 0 < ν) (hη₂ : 0 < η₂)
    (hη₃ : 0 < η₃) (hη₁ : η₁ < 1) (hL : 0 ≤ L) (hξ : xiMin ν η₂ η₃ η₁ L ≤ ξ) :
    ε / ξ ≤ deltaDagger ε ν η₂ η₃ η₁ L := by
  rw [xiMin_def] at hξ
  have h1 : 2 * ν ≤ ξ := (le_max_left _ _).trans hξ
  have h234 : max (2 * η₂) (max (2 * η₃) (2 * (2 * ν + L) / (1 - η₁))) ≤ ξ :=
    (le_max_right _ _).trans hξ
  have h2 : 2 * η₂ ≤ ξ := (le_max_left _ _).trans h234
  have h34 : max (2 * η₃) (2 * (2 * ν + L) / (1 - η₁)) ≤ ξ := (le_max_right _ _).trans h234
  have h3 : 2 * η₃ ≤ ξ := (le_max_left _ _).trans h34
  have h4 : 2 * (2 * ν + L) / (1 - η₁) ≤ ξ := (le_max_right _ _).trans h34
  have h4pos : 0 < 2 * (2 * ν + L) / (1 - η₁) :=
    div_pos (by linarith) (sub_pos.2 hη₁)
  have h4eq : ε * (1 - η₁) / (2 * (2 * ν + L)) = ε / (2 * (2 * ν + L) / (1 - η₁)) := by
    rw [div_div_eq_mul_div]
  rw [deltaDagger_def]
  refine le_min (div_le_div_of_nonneg_left hε.le (by linarith) h1)
    (le_min (div_le_div_of_nonneg_left hε.le (by linarith) h2)
      (le_min (div_le_div_of_nonneg_left hε.le (by linarith) h3) ?_))
  rw [h4eq]
  exact div_le_div_of_nonneg_left hε.le h4pos h4

end Thresholds

end

end Papers.arxiv_2107_03129

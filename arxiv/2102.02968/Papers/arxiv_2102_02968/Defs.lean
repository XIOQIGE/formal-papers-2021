module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussein A. Ammar, Raviraj Adve, Shahram
   Shahbazpanahi, Gary Boudreau, Kothapalli Srinivas, "Resource Allocation and Scheduling in
   Non-coherent User-centric Cell-free MIMO", arXiv:2102.02968 (v1),
   https://arxiv.org/abs/2102.02968. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Nonconvex.MajorizationMinimization.Quadratic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity

/-!
# System Model and Optimization Definitions (`arXiv:2102.02968v1`)

Core definitions for non-coherent user-centric cell-free MIMO resource allocation and scheduling
from `main.tex` (`arXiv:2102.02968v1`):

1. **User-centric clustering** (Section II-A): `servingCluster` (`\mathcal{C}_u`), `servedUsers`
   (`\mathcal{E}_r`), and the bipartite duality `mem_servedUsers_iff`.
2. **Channel estimation and signal model** (Section II-B): `largeScaleMat` (`{\bf D}_{ru}`),
   `coPilotUsers` (`\mathcal{U}_u`), `pilotCrossCov` (`{\bf R}_{ru}`), `pilotCovMat` (`{\bf R}_r`),
   `lmmseEstCov` (`{\bf \Psi}_{ru}`), `lmmseErrCov` (`{\bf \Theta}_{ru}`), `downlinkSignal`
   (`eq:signalModel_imperfectChan`), `pilotSignal` (Eq. (1)), `vecPilotSignal`, and
   `lmmseChannelEst` (`main.tex:229`).
3. **Problem formulations `(P1)`–`(P3)` and auxiliary objectives** (Section III): `denomA`
   (`eq:simplifyingTerm`), `effectiveRate` (`eq:rate`), `sigPower`, `denomB`, `totalDenom`,
   `sinrP2` (`eq:TotalUtilityProblem_w_SINR`), `wsrP1` / `IsFeasibleP1` (`eq:TotalProblem_1`),
   `wsrP2` / `IsFeasibleP2` (`eq:TotalUtilityProblem_w`), `lagrangianP2` (`eq:Lagrangian`),
   `f1Obj` (`eq:objectiveFLag`), `f2Term` (`eq:objectiveFLag_c_term`), `f3Term`
   (`eq:objectiveFLag_c_term_linearized`), and `f4Obj` (`eq:objectiveFLag_V2_withoutpower`).
4. **Closed-form updates** (Section IV-A): `optBeta` (`eq:beta_opt`), `beamformerMatrix`,
   `f4Lagrangian`, `optBeamformer` (repaired `eq:beamformer_opt_2`), and `optBeamformerPrinted`.

## Source correspondence

Corresponds to Sections II–IV-A of `main.tex` (`arXiv:2102.02968v1`).

## Formalization notes

See `Papers/arxiv_2102_02968/README.md` (`## Formalization Notes`). In particular, `optBeamformer`
repairs the missing hat on `${\bf h}_{ru}` in `\eqref{eq:beamformer_opt_2}` (`main.tex:713`),
while `optBeamformerPrinted` retains the printed expression for counterexample verification.
-/

public section

namespace Papers.arxiv_2102_02968

open PaperLib
open scoped InnerProductSpace Matrix

section NetworkModel

/-- User-centric serving cluster `\mathcal{C}_u` of RRHs for user `u`: all RRHs `r` with
`ρ ≤ ψ r u * L (d r u)`, or if none satisfy this threshold, the RRH(s) maximizing
`ψ r u * L (d r u)`. -/
noncomputable def servingCluster {B U : Type*} [Fintype B] (ψ : B → U → ℝ) (L : ℝ → ℝ)
    (d : B → U → ℝ) (ρ : ℝ) (u : U) : Finset B :=
  let strong := Finset.univ.filter fun r ↦ ρ ≤ ψ r u * L (d r u)
  if strong.Nonempty then strong
  else Finset.univ.filter fun r ↦ ∀ r' : B, ψ r' u * L (d r' u) ≤ ψ r u * L (d r u)

/-- Definitional unfolding of `servingCluster`. -/
theorem servingCluster_def {B U : Type*} [Fintype B] (ψ : B → U → ℝ) (L : ℝ → ℝ)
    (d : B → U → ℝ) (ρ : ℝ) (u : U) :
    servingCluster ψ L d ρ u =
      let strong := Finset.univ.filter fun r ↦ ρ ≤ ψ r u * L (d r u)
      if strong.Nonempty then strong
      else Finset.univ.filter fun r ↦ ∀ r' : B, ψ r' u * L (d r' u) ≤ ψ r u * L (d r u) := by
  rw [servingCluster]

/-- Whenever the RRH set `B` is nonempty, `servingCluster` is nonempty for every user `u`. -/
theorem servingCluster_nonempty {B U : Type*} [Fintype B] [Nonempty B] (ψ : B → U → ℝ)
    (L : ℝ → ℝ) (d : B → U → ℝ) (ρ : ℝ) (u : U) : (servingCluster ψ L d ρ u).Nonempty := by
  rw [servingCluster_def]
  dsimp only
  split_ifs with h
  · exact h
  · obtain ⟨r₀, _, hr₀⟩ := Finset.exists_max_image Finset.univ (fun r ↦ ψ r u * L (d r u))
      Finset.univ_nonempty
    exact ⟨r₀, Finset.mem_filter.2 ⟨Finset.mem_univ r₀, fun r' ↦ hr₀ r' (Finset.mem_univ r')⟩⟩

/-- When `r` exceeds the threshold `ρ`, `r ∈ servingCluster ψ L d ρ u`. -/
theorem mem_servingCluster_of_le {B U : Type*} [Fintype B] (ψ : B → U → ℝ) (L : ℝ → ℝ)
    (d : B → U → ℝ) (ρ : ℝ) (u : U) {r : B} (hr : ρ ≤ ψ r u * L (d r u)) :
    r ∈ servingCluster ψ L d ρ u := by
  have hne : (Finset.univ.filter fun r' ↦ ρ ≤ ψ r' u * L (d r' u)).Nonempty :=
    ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ r, hr⟩⟩
  rw [servingCluster_def, ite_eq_left hne, Finset.mem_filter]
  exact ⟨Finset.mem_univ r, hr⟩

/-- Set `\mathcal{E}_r` of users potentially served by RRH `r`, induced by the user clusters
`C : U → Finset B`. -/
def servedUsers {B U : Type*} [Fintype U] [DecidableEq B] (C : U → Finset B) (r : B) :
    Finset U :=
  Finset.univ.filter fun u ↦ r ∈ C u

/-- Definitional unfolding of `servedUsers`. -/
theorem servedUsers_def {B U : Type*} [Fintype U] [DecidableEq B] (C : U → Finset B) (r : B) :
    servedUsers C r = Finset.univ.filter fun u ↦ r ∈ C u := by
  rw [servedUsers]

/-- Bipartite cluster duality: user `u` belongs to `\mathcal{E}_r` if and only if RRH `r`
belongs to `\mathcal{C}_u`. -/
@[simp, grind =]
theorem mem_servedUsers_iff {B U : Type*} [Fintype U] [DecidableEq B] (C : U → Finset B) (r : B)
    (u : U) : u ∈ servedUsers C r ↔ r ∈ C u := by
  simp [servedUsers_def]

end NetworkModel

section ChannelEstimation

/-- Diagonal large-scale fading covariance matrix `{\bf D}_{ru} = \beta_{ru} {\bf I}_M` in
`\mathbb{C}^{M \times M}`. -/
def largeScaleMat (M : ℕ) (β : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.diagonal fun _ ↦ (β : ℂ)

/-- Definitional unfolding of `largeScaleMat`. -/
theorem largeScaleMat_def (M : ℕ) (β : ℝ) :
    largeScaleMat M β = Matrix.diagonal fun _ ↦ (β : ℂ) := by
  rw [largeScaleMat]

/-- `largeScaleMat M β` equals `(β : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)`. -/
@[simp, grind =]
theorem largeScaleMat_eq_smul_one (M : ℕ) (β : ℝ) :
    largeScaleMat M β = (β : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
  ext i j
  by_cases hij : i = j <;> simp [largeScaleMat_def, hij]

/-- Co-pilot user set `\mathcal{U}_u` employing the same pilot sequence as user `u`. -/
def coPilotUsers {U P : Type*} [Fintype U] [DecidableEq P] (pilotOf : U → P) (u : U) : Finset U :=
  Finset.univ.filter fun u' ↦ pilotOf u' = pilotOf u

/-- Definitional unfolding of `coPilotUsers`. -/
theorem coPilotUsers_def {U P : Type*} [Fintype U] [DecidableEq P] (pilotOf : U → P) (u : U) :
    coPilotUsers pilotOf u = Finset.univ.filter fun u' ↦ pilotOf u' = pilotOf u := by
  rw [coPilotUsers]

/-- Membership characterization for `coPilotUsers`. -/
@[simp, grind =]
theorem mem_coPilotUsers_iff {U P : Type*} [Fintype U] [DecidableEq P] (pilotOf : U → P)
    (u u' : U) : u' ∈ coPilotUsers pilotOf u ↔ pilotOf u' = pilotOf u := by
  simp [coPilotUsers_def]

/-- Every user belongs to its own co-pilot set `\mathcal{U}_u`. -/
theorem self_mem_coPilotUsers {U P : Type*} [Fintype U] [DecidableEq P] (pilotOf : U → P) (u : U) :
    u ∈ coPilotUsers pilotOf u := by
  simp

/-- Cross-covariance matrix
`{\bf R}_{ru} = \sqrt{p_u} \beta_{ru} ({\bm \Phi}_u^* \otimes {\bf I}_M)` of size
`M \times (M \tau_p)` (indexed by `Fin M` and `Fin \tau_p \times Fin M`). -/
noncomputable def pilotCrossCov (M τp : ℕ) (pPilot : ℝ) (β : ℝ)
    (Φ : EuclideanSpace ℂ (Fin τp)) : Matrix (Fin M) (Fin τp × Fin M) ℂ :=
  ((Real.sqrt pPilot * β : ℝ) : ℂ) •
    Matrix.of fun i p ↦ star (Φ p.1) * if i = p.2 then 1 else 0

/-- Definitional unfolding of `pilotCrossCov`. -/
theorem pilotCrossCov_def (M τp : ℕ) (pPilot β : ℝ) (Φ : EuclideanSpace ℂ (Fin τp)) :
    pilotCrossCov M τp pPilot β Φ =
      ((Real.sqrt pPilot * β : ℝ) : ℂ) •
        Matrix.of fun i p ↦ star (Φ p.1) * if i = p.2 then 1 else 0 := by
  rw [pilotCrossCov]

/-- Received pilot covariance matrix
`{\bf R}_r = \sum_{u \in \mathcal{U}} p_u \beta_{ru} ({\bm \Phi}_u^T {\bm \Phi}_u^* \otimes
{\bf I}_M) + \sigma_z^2 {\bf I}_{M \tau_p}`. -/
noncomputable def pilotCovMat {B U : Type*} [Fintype U] (M τp : ℕ) (pPilot : U → ℝ)
    (β : B → U → ℝ) (Φ : U → EuclideanSpace ℂ (Fin τp)) (σZSq : ℝ) (r : B) :
    Matrix (Fin τp × Fin M) (Fin τp × Fin M) ℂ :=
  (∑ u : U, ((pPilot u * β r u : ℝ) : ℂ) •
    Matrix.kronecker (Matrix.vecMulVec (Φ u).ofLp (star (Φ u).ofLp))
      (1 : Matrix (Fin M) (Fin M) ℂ)) +
    ((σZSq : ℝ) : ℂ) • (1 : Matrix (Fin τp × Fin M) (Fin τp × Fin M) ℂ)

/-- Definitional unfolding of `pilotCovMat`. -/
theorem pilotCovMat_def {B U : Type*} [Fintype U] (M τp : ℕ) (pPilot : U → ℝ)
    (β : B → U → ℝ) (Φ : U → EuclideanSpace ℂ (Fin τp)) (σZSq : ℝ) (r : B) :
    pilotCovMat M τp pPilot β Φ σZSq r =
      (∑ u : U, ((pPilot u * β r u : ℝ) : ℂ) •
        Matrix.kronecker (Matrix.vecMulVec (Φ u).ofLp (star (Φ u).ofLp))
          (1 : Matrix (Fin M) (Fin M) ℂ)) +
        ((σZSq : ℝ) : ℂ) • (1 : Matrix (Fin τp × Fin M) (Fin τp × Fin M) ℂ) := by
  rw [pilotCovMat]

/-- LMMSE channel estimate covariance matrix
`{\bm \Psi}_{ru} = {\bf D}_{ru} (\sum_{u' \in \mathcal{U}_u} {\bf D}_{ru'} +
(\sigma_Z^2 / p_u) {\bf I}_M)^{-1} {\bf D}_{ru}`. -/
noncomputable def lmmseEstCov {B U : Type*} {M : ℕ} (D : B → U → Matrix (Fin M) (Fin M) ℂ)
    (coPilot : U → Finset U) (pPilot σZSq : ℝ) (r : B) (u : U) :
    Matrix (Fin M) (Fin M) ℂ :=
  D r u * (∑ u' ∈ coPilot u, D r u' + ((σZSq / pPilot : ℝ) : ℂ) • 1)⁻¹ * D r u

/-- Definitional unfolding of `lmmseEstCov`. -/
theorem lmmseEstCov_def {B U : Type*} {M : ℕ} (D : B → U → Matrix (Fin M) (Fin M) ℂ)
    (coPilot : U → Finset U) (pPilot σZSq : ℝ) (r : B) (u : U) :
    lmmseEstCov D coPilot pPilot σZSq r u =
      D r u * (∑ u' ∈ coPilot u, D r u' + ((σZSq / pPilot : ℝ) : ℂ) • 1)⁻¹ * D r u := by
  rw [lmmseEstCov]

/-- Channel estimation error covariance matrix `{\bm \Theta}_{ru} = {\bf D}_{ru} -
{\bm \Psi}_{ru}`. -/
noncomputable def lmmseErrCov {B U : Type*} {M : ℕ} (D : B → U → Matrix (Fin M) (Fin M) ℂ)
    (coPilot : U → Finset U) (pPilot σZSq : ℝ) (r : B) (u : U) :
    Matrix (Fin M) (Fin M) ℂ :=
  D r u - lmmseEstCov D coPilot pPilot σZSq r u

/-- Definitional unfolding of `lmmseErrCov`. -/
theorem lmmseErrCov_def {B U : Type*} {M : ℕ} (D : B → U → Matrix (Fin M) (Fin M) ℂ)
    (coPilot : U → Finset U) (pPilot σZSq : ℝ) (r : B) (u : U) :
    lmmseErrCov D coPilot pPilot σZSq r u =
      D r u - lmmseEstCov D coPilot pPilot σZSq r u := by
  rw [lmmseErrCov]

/-- Downlink received signal `y_u` under imperfect CSI (`eq:signalModel_imperfectChan`),
using `⟪h, w⟫_ℂ = hᴴ w`. -/
noncomputable def downlinkSignal {B U : Type*} [Fintype B] [DecidableEq U] {M : ℕ}
    (C : U → Finset B) (E : B → Finset U) (s : B → U → ℝ)
    (hHat e w : B → U → EuclideanSpace ℂ (Fin M)) (x : B → U → ℂ) (z : U → ℂ) (u : U) : ℂ :=
  (∑ r ∈ C u, (Real.sqrt (s r u) : ℂ) * (⟪hHat r u, w r u⟫_ℂ + ⟪e r u, w r u⟫_ℂ) * x r u) +
    (∑ r' : B, ∑ u' ∈ (E r').erase u,
      (Real.sqrt (s r' u') : ℂ) * (⟪hHat r' u, w r' u'⟫_ℂ + ⟪e r' u, w r' u'⟫_ℂ) * x r' u') +
    z u

/-- Definitional unfolding of `downlinkSignal`. -/
theorem downlinkSignal_def {B U : Type*} [Fintype B] [DecidableEq U] {M : ℕ}
    (C : U → Finset B) (E : B → Finset U) (s : B → U → ℝ)
    (hHat e w : B → U → EuclideanSpace ℂ (Fin M)) (x : B → U → ℂ) (z : U → ℂ) (u : U) :
    downlinkSignal C E s hHat e w x z u =
      (∑ r ∈ C u, (Real.sqrt (s r u) : ℂ) * (⟪hHat r u, w r u⟫_ℂ + ⟪e r u, w r u⟫_ℂ) * x r u) +
        (∑ r' : B, ∑ u' ∈ (E r').erase u,
          (Real.sqrt (s r' u') : ℂ) * (⟪hHat r' u, w r' u'⟫_ℂ + ⟪e r' u, w r' u'⟫_ℂ) * x r' u') +
        z u := by
  rw [downlinkSignal]

/-- Uplink received pilot signal matrix
`{\bf Y}_r = \sum_{u \in \mathcal{U}} \sqrt{p_u} {\bf h}_{ru} {\bm \Phi}_u + {\bf Z}_r`
in `\mathbb{C}^{M \times \tau_p}` (Section II-B, Eq. (1)). -/
noncomputable def pilotSignal {B U : Type*} [Fintype U] {M τp : ℕ} (pPilot : U → ℝ)
    (h : B → U → EuclideanSpace ℂ (Fin M)) (Φ : U → EuclideanSpace ℂ (Fin τp))
    (Z : B → Matrix (Fin M) (Fin τp) ℂ) (r : B) : Matrix (Fin M) (Fin τp) ℂ :=
  (∑ u : U, ((Real.sqrt (pPilot u) : ℝ) : ℂ) • Matrix.vecMulVec (h r u).ofLp (Φ u).ofLp) + Z r

/-- Definitional unfolding of `pilotSignal`. -/
theorem pilotSignal_def {B U : Type*} [Fintype U] {M τp : ℕ} (pPilot : U → ℝ)
    (h : B → U → EuclideanSpace ℂ (Fin M)) (Φ : U → EuclideanSpace ℂ (Fin τp))
    (Z : B → Matrix (Fin M) (Fin τp) ℂ) (r : B) :
    pilotSignal pPilot h Φ Z r =
      (∑ u : U, ((Real.sqrt (pPilot u) : ℝ) : ℂ) •
        Matrix.vecMulVec (h r u).ofLp (Φ u).ofLp) + Z r := by
  rw [pilotSignal]

/-- Column-major vectorization `{\bf \breve{y}}_r = \mathrm{vec}\{{\bf Y}_r\}` indexed by
`Fin \tau_p \times Fin M`, matching the Kronecker index order of `pilotCrossCov` and
`pilotCovMat` (`main.tex:229`). -/
def vecPilotSignal {M τp : ℕ} (Y : Matrix (Fin M) (Fin τp) ℂ) : Fin τp × Fin M → ℂ :=
  fun p ↦ Y p.2 p.1

/-- Definitional unfolding of `vecPilotSignal`. -/
@[simp, grind =]
theorem vecPilotSignal_apply {M τp : ℕ} (Y : Matrix (Fin M) (Fin τp) ℂ) (p : Fin τp × Fin M) :
    vecPilotSignal Y p = Y p.2 p.1 := by
  rw [vecPilotSignal]

/-- Linear MMSE channel estimate
`{\bf \hat{h}}_{ru} = {\bf R}_{ru} {\bf R}_r^{-1} {\bf \breve{y}}_r` (`main.tex:229`). -/
noncomputable def lmmseChannelEst {B U : Type*} [Fintype U] (M τp : ℕ) (pPilot : U → ℝ)
    (β : B → U → ℝ) (Φ : U → EuclideanSpace ℂ (Fin τp)) (σZSq : ℝ)
    (Y : B → Matrix (Fin M) (Fin τp) ℂ) (r : B) (u : U) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 ((pilotCrossCov M τp (pPilot u) (β r u) (Φ u) *
    (pilotCovMat M τp pPilot β Φ σZSq r)⁻¹) *ᵥ vecPilotSignal (Y r))

/-- Definitional unfolding of `lmmseChannelEst`. -/
theorem lmmseChannelEst_def {B U : Type*} [Fintype U] (M τp : ℕ) (pPilot : U → ℝ)
    (β : B → U → ℝ) (Φ : U → EuclideanSpace ℂ (Fin τp)) (σZSq : ℝ)
    (Y : B → Matrix (Fin M) (Fin τp) ℂ) (r : B) (u : U) :
    lmmseChannelEst M τp pPilot β Φ σZSq Y r u =
      WithLp.toLp 2 ((pilotCrossCov M τp (pPilot u) (β r u) (Φ u) *
        (pilotCovMat M τp pPilot β Φ σZSq r)⁻¹) *ᵥ vecPilotSignal (Y r)) := by
  rw [lmmseChannelEst]

end ChannelEstimation

section ProblemDefinitions

/-- Interference-plus-error-plus-noise denominator `A_u(\mathcal{S}, \mathcal{W})` in
`\eqref{eq:simplifyingTerm}`. -/
noncomputable def denomA {B U : Type*} [Fintype B] [DecidableEq U] {M : ℕ} (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (σZSq : ℝ) (s : B → U → ℝ) (w : B → U → EuclideanSpace ℂ (Fin M)) (u : U) : ℝ :=
  (∑ r' : B, ∑ u' ∈ (E r').erase u, s r' u' * ‖⟪hHat r' u, w r' u'⟫_ℂ‖ ^ 2) +
    (∑ r' : B, ∑ u' ∈ E r', s r' u' * Matrix.hermQuadForm (Θ r' u) (w r' u').ofLp) + σZSq

/-- Definitional unfolding of `denomA`. -/
theorem denomA_def {B U : Type*} [Fintype B] [DecidableEq U] {M : ℕ} (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (σZSq : ℝ) (s : B → U → ℝ) (w : B → U → EuclideanSpace ℂ (Fin M)) (u : U) :
    denomA E hHat Θ σZSq s w u =
      (∑ r' : B, ∑ u' ∈ (E r').erase u, s r' u' * ‖⟪hHat r' u, w r' u'⟫_ℂ‖ ^ 2) +
        (∑ r' : B, ∑ u' ∈ E r', s r' u' * Matrix.hermQuadForm (Θ r' u) (w r' u').ofLp) + σZSq := by
  rw [denomA]

/-- Effective achievable downlink rate `R_u` in `\eqref{eq:rate}`. -/
noncomputable def effectiveRate {B U : Type*} [Fintype B] [DecidableEq U] {M : ℕ}
    (C : U → Finset B) (E : B → Finset U) (hHat : B → U → EuclideanSpace ℂ (Fin M))
    (Θ : B → U → Matrix (Fin M) (Fin M) ℂ) (σZSq : ℝ) (τd τp : ℝ) (s : B → U → ℝ)
    (w : B → U → EuclideanSpace ℂ (Fin M)) (u : U) : ℝ :=
  ((τd - τp) / τd) * Real.log (1 +
    (∑ r ∈ C u, s r u * ‖⟪hHat r u, w r u⟫_ℂ‖ ^ 2) / denomA E hHat Θ σZSq s w u)

/-- Definitional unfolding of `effectiveRate`. -/
theorem effectiveRate_def {B U : Type*} [Fintype B] [DecidableEq U] {M : ℕ}
    (C : U → Finset B) (E : B → Finset U) (hHat : B → U → EuclideanSpace ℂ (Fin M))
    (Θ : B → U → Matrix (Fin M) (Fin M) ℂ) (σZSq τd τp : ℝ) (s : B → U → ℝ)
    (w : B → U → EuclideanSpace ℂ (Fin M)) (u : U) :
    effectiveRate C E hHat Θ σZSq τd τp s w u =
      ((τd - τp) / τd) * Real.log (1 +
        (∑ r ∈ C u, s r u * ‖⟪hHat r u, w r u⟫_ℂ‖ ^ 2) / denomA E hHat Θ σZSq s w u) := by
  rw [effectiveRate]

/-- Useful signal power `\sum_{r \in \mathcal{C}_u} |\hat{h}_{ru}^H w_{ru}|^2` in `(P2)`. -/
noncomputable def sigPower {B U : Type*} {M : ℕ} (C : U → Finset B)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (w : B → U → EuclideanSpace ℂ (Fin M)) (u : U) : ℝ :=
  ∑ r ∈ C u, ‖⟪hHat r u, w r u⟫_ℂ‖ ^ 2

/-- Definitional unfolding of `sigPower`. -/
theorem sigPower_def {B U : Type*} {M : ℕ} (C : U → Finset B)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (w : B → U → EuclideanSpace ℂ (Fin M)) (u : U) :
    sigPower C hHat w u = ∑ r ∈ C u, ‖⟪hHat r u, w r u⟫_ℂ‖ ^ 2 := by
  rw [sigPower]

/-- `sigPower` is always nonnegative. -/
theorem sigPower_nonneg {B U : Type*} {M : ℕ} (C : U → Finset B)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (w : B → U → EuclideanSpace ℂ (Fin M)) (u : U) :
    0 ≤ sigPower C hHat w u := by
  rw [sigPower_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Interference-plus-error-plus-noise denominator `B_u(\mathcal{W}) = A_u({\bf 1}, \mathcal{W})`
in `(P2)`. -/
noncomputable def denomB {B U : Type*} [Fintype B] [DecidableEq U] {M : ℕ} (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (σZSq : ℝ) (w : B → U → EuclideanSpace ℂ (Fin M)) (u : U) : ℝ :=
  denomA E hHat Θ σZSq (fun _ _ ↦ 1) w u

/-- Definitional unfolding of `denomB`. -/
theorem denomB_def {B U : Type*} [Fintype B] [DecidableEq U] {M : ℕ} (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (σZSq : ℝ) (w : B → U → EuclideanSpace ℂ (Fin M)) (u : U) :
    denomB E hHat Θ σZSq w u =
      (∑ r' : B, ∑ u' ∈ (E r').erase u, ‖⟪hHat r' u, w r' u'⟫_ℂ‖ ^ 2) +
        (∑ r' : B, ∑ u' ∈ E r', Matrix.hermQuadForm (Θ r' u) (w r' u').ofLp) + σZSq := by
  simp [denomB, denomA_def]

/-- Total received signal-plus-interference-plus-error-plus-noise denominator
`\sum_{r' \in \mathcal{B}} \sum_{u' \in \mathcal{E}_{r'}} w_{r'u'}^H (\hat{h}_{r'u}
\hat{h}_{r'u}^H + \Theta_{r'u}) w_{r'u'} + \sigma_z^2` appearing in `f_1, f_2, f_3` and
`\eqref{eq:beta_opt}`. -/
noncomputable def totalDenom {B U : Type*} [Fintype B] {M : ℕ} (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (σZSq : ℝ) (w : B → U → EuclideanSpace ℂ (Fin M)) (u : U) : ℝ :=
  (∑ r' : B, ∑ u' ∈ E r', Matrix.hermQuadForm
    (Matrix.vecMulVec (hHat r' u).ofLp (star (hHat r' u).ofLp) + Θ r' u) (w r' u').ofLp) + σZSq

/-- Definitional unfolding of `totalDenom`. -/
theorem totalDenom_def {B U : Type*} [Fintype B] {M : ℕ} (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (σZSq : ℝ) (w : B → U → EuclideanSpace ℂ (Fin M)) (u : U) :
    totalDenom E hHat Θ σZSq w u =
      (∑ r' : B, ∑ u' ∈ E r', Matrix.hermQuadForm
        (Matrix.vecMulVec (hHat r' u).ofLp (star (hHat r' u).ofLp) + Θ r' u) (w r' u').ofLp) +
        σZSq := by
  rw [totalDenom]

/-- Effective SINR `\gamma_u` in `\eqref{eq:TotalUtilityProblem_w_SINR}` for problem `(P2)`. -/
noncomputable def sinrP2 {B U : Type*} [Fintype B] [DecidableEq U] {M : ℕ} (C : U → Finset B)
    (E : B → Finset U) (hHat : B → U → EuclideanSpace ℂ (Fin M))
    (Θ : B → U → Matrix (Fin M) (Fin M) ℂ) (σZSq : ℝ) (w : B → U → EuclideanSpace ℂ (Fin M))
    (u : U) : ℝ :=
  sigPower C hHat w u / denomB E hHat Θ σZSq w u

/-- Definitional unfolding of `sinrP2`. -/
theorem sinrP2_def {B U : Type*} [Fintype B] [DecidableEq U] {M : ℕ} (C : U → Finset B)
    (E : B → Finset U) (hHat : B → U → EuclideanSpace ℂ (Fin M))
    (Θ : B → U → Matrix (Fin M) (Fin M) ℂ) (σZSq : ℝ) (w : B → U → EuclideanSpace ℂ (Fin M))
    (u : U) :
    sinrP2 C E hHat Θ σZSq w u = sigPower C hHat w u / denomB E hHat Θ σZSq w u := by
  rw [sinrP2]

/-- Weighted sum-rate objective `\sum_u \delta_u \log(1 + \gamma_u)` of `(P1)` in
`\eqref{eq:TotalProblem_1}`. -/
noncomputable def wsrP1 {B U : Type*} [Fintype B] [Fintype U] [DecidableEq U] {M : ℕ}
    (C : U → Finset B) (E : B → Finset U) (hHat : B → U → EuclideanSpace ℂ (Fin M))
    (Θ : B → U → Matrix (Fin M) (Fin M) ℂ) (σZSq : ℝ) (δ : U → ℝ) (s : B → U → ℝ)
    (w : B → U → EuclideanSpace ℂ (Fin M)) : ℝ :=
  ∑ u : U, δ u * Real.log (1 +
    (∑ r ∈ C u, s r u * ‖⟪hHat r u, w r u⟫_ℂ‖ ^ 2) / denomA E hHat Θ σZSq s w u)

/-- Definitional unfolding of `wsrP1`. -/
theorem wsrP1_def {B U : Type*} [Fintype B] [Fintype U] [DecidableEq U] {M : ℕ}
    (C : U → Finset B) (E : B → Finset U) (hHat : B → U → EuclideanSpace ℂ (Fin M))
    (Θ : B → U → Matrix (Fin M) (Fin M) ℂ) (σZSq : ℝ) (δ : U → ℝ) (s : B → U → ℝ)
    (w : B → U → EuclideanSpace ℂ (Fin M)) :
    wsrP1 C E hHat Θ σZSq δ s w = ∑ u : U, δ u * Real.log (1 +
      (∑ r ∈ C u, s r u * ‖⟪hHat r u, w r u⟫_ℂ‖ ^ 2) / denomA E hHat Θ σZSq s w u) := by
  rw [wsrP1]

/-- Feasibility predicate for problem `(P1)` (`\eqref{eq:TotalUtilityProblem_U_1}`,
`\eqref{eq:TotalUtilityProblem_U_1_w}`, `\eqref{eq:TotalUtilityProblem_U_1_tau}`). -/
def IsFeasibleP1 {B U : Type*} {M : ℕ} (E : B → Finset U) (p : ℝ) (s : B → U → ℝ)
    (w : B → U → EuclideanSpace ℂ (Fin M)) : Prop :=
  (∀ r : B, ∑ u ∈ E r, s r u ≤ (M : ℝ)) ∧
    (∀ r : B, ∑ u ∈ E r, ‖w r u‖ ^ 2 ≤ p) ∧
    (∀ r : B, ∀ u ∈ E r, s r u = 0 ∨ s r u = 1)

/-- Characterization of `IsFeasibleP1`. -/
@[simp, grind =]
theorem isFeasibleP1_iff {B U : Type*} {M : ℕ} (E : B → Finset U) (p : ℝ)
    (s : B → U → ℝ) (w : B → U → EuclideanSpace ℂ (Fin M)) :
    IsFeasibleP1 E p s w ↔
      (∀ r : B, ∑ u ∈ E r, s r u ≤ (M : ℝ)) ∧
        (∀ r : B, ∑ u ∈ E r, ‖w r u‖ ^ 2 ≤ p) ∧
        (∀ r : B, ∀ u ∈ E r, s r u = 0 ∨ s r u = 1) := by
  rw [IsFeasibleP1]

/-- Weighted sum-rate objective `\sum_u \delta_u \log(1 + \gamma_u)` of `(P2)` in
`\eqref{eq:TotalUtilityProblem_w}`. -/
noncomputable def wsrP2 {B U : Type*} [Fintype B] [Fintype U] [DecidableEq U] {M : ℕ}
    (C : U → Finset B) (E : B → Finset U) (hHat : B → U → EuclideanSpace ℂ (Fin M))
    (Θ : B → U → Matrix (Fin M) (Fin M) ℂ) (σZSq : ℝ) (δ : U → ℝ)
    (w : B → U → EuclideanSpace ℂ (Fin M)) : ℝ :=
  ∑ u : U, δ u * Real.log (1 + sinrP2 C E hHat Θ σZSq w u)

/-- Definitional unfolding of `wsrP2`. -/
theorem wsrP2_def {B U : Type*} [Fintype B] [Fintype U] [DecidableEq U] {M : ℕ}
    (C : U → Finset B) (E : B → Finset U) (hHat : B → U → EuclideanSpace ℂ (Fin M))
    (Θ : B → U → Matrix (Fin M) (Fin M) ℂ) (σZSq : ℝ) (δ : U → ℝ)
    (w : B → U → EuclideanSpace ℂ (Fin M)) :
    wsrP2 C E hHat Θ σZSq δ w =
      ∑ u : U, δ u * Real.log (1 + sinrP2 C E hHat Θ σZSq w u) := by
  rw [wsrP2]

/-- Feasibility predicate for problem `(P2)` and `(P3)`: weighted `\ell_1` capacity constraint
`\eqref{eq:TotalUtilityProblem_w_indc1}` and per-RRH power budget
`\eqref{eq:TotalUtilityProblem_w_powerBudget}`. -/
def IsFeasibleP2 {B U : Type*} {M : ℕ} (E : B → Finset U) (α : B → U → ℝ) (p : ℝ)
    (w : B → U → EuclideanSpace ℂ (Fin M)) : Prop :=
  (∀ r : B, ∑ u ∈ E r, α r u * ‖w r u‖ ^ 2 ≤ (M : ℝ)) ∧
    (∀ r : B, ∑ u ∈ E r, ‖w r u‖ ^ 2 ≤ p)

/-- Characterization of `IsFeasibleP2`. -/
@[simp, grind =]
theorem isFeasibleP2_iff {B U : Type*} {M : ℕ} (E : B → Finset U) (α : B → U → ℝ)
    (p : ℝ) (w : B → U → EuclideanSpace ℂ (Fin M)) :
    IsFeasibleP2 E α p w ↔
      (∀ r : B, ∑ u ∈ E r, α r u * ‖w r u‖ ^ 2 ≤ (M : ℝ)) ∧
        (∀ r : B, ∑ u ∈ E r, ‖w r u‖ ^ 2 ≤ p) := by
  rw [IsFeasibleP2]

/-- Lagrangian `\mathcal{L}(\mathcal{W}, {\bm \gamma}, {\bm \nu})` for the SINR equality
constraints in `(P2)` (`\eqref{eq:Lagrangian}`). -/
noncomputable def lagrangianP2 {B U : Type*} [Fintype B] [Fintype U] [DecidableEq U] {M : ℕ}
    (C : U → Finset B) (E : B → Finset U) (hHat : B → U → EuclideanSpace ℂ (Fin M))
    (Θ : B → U → Matrix (Fin M) (Fin M) ℂ) (σZSq : ℝ) (δ : U → ℝ)
    (w : B → U → EuclideanSpace ℂ (Fin M)) (γ ν : U → ℝ) : ℝ :=
  ∑ u : U, δ u * Real.log (1 + γ u) -
    ∑ u : U, ν u * (γ u - sinrP2 C E hHat Θ σZSq w u)

/-- Definitional unfolding of `lagrangianP2`. -/
theorem lagrangianP2_def {B U : Type*} [Fintype B] [Fintype U] [DecidableEq U] {M : ℕ}
    (C : U → Finset B) (E : B → Finset U) (hHat : B → U → EuclideanSpace ℂ (Fin M))
    (Θ : B → U → Matrix (Fin M) (Fin M) ℂ) (σZSq : ℝ) (δ : U → ℝ)
    (w : B → U → EuclideanSpace ℂ (Fin M)) (γ ν : U → ℝ) :
    lagrangianP2 C E hHat Θ σZSq δ w γ ν =
      ∑ u : U, δ u * Real.log (1 + γ u) -
        ∑ u : U, ν u * (γ u - sinrP2 C E hHat Θ σZSq w u) := by
  rw [lagrangianP2]

/-- Lagrangian dual transform objective `f_1(\mathcal{W}, {\bm \gamma})` in
`\eqref{eq:objectiveFLag}` / `(P3)`. -/
noncomputable def f1Obj {B U : Type*} [Fintype B] [Fintype U] {M : ℕ} (C : U → Finset B)
    (E : B → Finset U) (hHat : B → U → EuclideanSpace ℂ (Fin M))
    (Θ : B → U → Matrix (Fin M) (Fin M) ℂ) (σZSq : ℝ) (δ : U → ℝ)
    (w : B → U → EuclideanSpace ℂ (Fin M)) (γ : U → ℝ) : ℝ :=
  ∑ u : U, δ u * (Real.log (1 + γ u) - γ u) +
    ∑ u : U, δ u * ((1 + γ u) * sigPower C hHat w u / totalDenom E hHat Θ σZSq w u)

/-- Definitional unfolding of `f1Obj`. -/
theorem f1Obj_def {B U : Type*} [Fintype B] [Fintype U] {M : ℕ} (C : U → Finset B)
    (E : B → Finset U) (hHat : B → U → EuclideanSpace ℂ (Fin M))
    (Θ : B → U → Matrix (Fin M) (Fin M) ℂ) (σZSq : ℝ) (δ : U → ℝ)
    (w : B → U → EuclideanSpace ℂ (Fin M)) (γ : U → ℝ) :
    f1Obj C E hHat Θ σZSq δ w γ =
      ∑ u : U, δ u * (Real.log (1 + γ u) - γ u) +
        ∑ u : U, δ u * ((1 + γ u) * sigPower C hHat w u / totalDenom E hHat Θ σZSq w u) := by
  rw [f1Obj]

/-- Per-RRH decoupled fractional term `f_2(r; \mathcal{W}, {\bm \gamma})` in
`\eqref{eq:objectiveFLag_c_term}`. -/
noncomputable def f2Term {B U : Type*} [Fintype B] {M : ℕ} (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (σZSq : ℝ) (δ : U → ℝ) (r : B) (w : B → U → EuclideanSpace ℂ (Fin M)) (γ : U → ℝ) : ℝ :=
  ∑ u ∈ E r, δ u * ((1 + γ u) * ‖⟪hHat r u, w r u⟫_ℂ‖ ^ 2 / totalDenom E hHat Θ σZSq w u)

/-- Definitional unfolding of `f2Term`. -/
theorem f2Term_def {B U : Type*} [Fintype B] {M : ℕ} (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (σZSq : ℝ) (δ : U → ℝ) (r : B) (w : B → U → EuclideanSpace ℂ (Fin M)) (γ : U → ℝ) :
    f2Term E hHat Θ σZSq δ r w γ =
      ∑ u ∈ E r, δ u * ((1 + γ u) * ‖⟪hHat r u, w r u⟫_ℂ‖ ^ 2 / totalDenom E hHat Θ σZSq w u) := by
  rw [f2Term]

/-- Per-RRH quadratic-transformed term `f_3(r; \mathcal{W}, {\bm \gamma}, {\bm \beta}_r)` in
`\eqref{eq:objectiveFLag_c_term_linearized}`. -/
noncomputable def f3Term {B U : Type*} [Fintype B] {M : ℕ} (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (σZSq : ℝ) (δ : U → ℝ) (r : B) (w : B → U → EuclideanSpace ℂ (Fin M)) (γ : U → ℝ)
    (βr : U → ℂ) : ℝ :=
  ∑ u ∈ E r,
    (2 * RCLike.re (star (βr u) *
        ((Real.sqrt (δ u * (1 + γ u)) : ℂ) * ⟪w r u, hHat r u⟫_ℂ)) -
      ‖βr u‖ ^ 2 * totalDenom E hHat Θ σZSq w u)

/-- Definitional unfolding of `f3Term`. -/
theorem f3Term_def {B U : Type*} [Fintype B] {M : ℕ} (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (σZSq : ℝ) (δ : U → ℝ) (r : B) (w : B → U → EuclideanSpace ℂ (Fin M)) (γ : U → ℝ)
    (βr : U → ℂ) :
    f3Term E hHat Θ σZSq δ r w γ βr =
      ∑ u ∈ E r,
        (2 * RCLike.re (star (βr u) *
            ((Real.sqrt (δ u * (1 + γ u)) : ℂ) * ⟪w r u, hHat r u⟫_ℂ)) -
          ‖βr u‖ ^ 2 * totalDenom E hHat Θ σZSq w u) := by
  rw [f3Term]

/-- Reformulated joint objective `f_4(\mathcal{W}, {\bm \gamma}, {\bm \beta})` in
`\eqref{eq:objectiveFLag_V2_withoutpower}`. -/
noncomputable def f4Obj {B U : Type*} [Fintype B] [Fintype U] {M : ℕ} (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (σZSq : ℝ) (δ : U → ℝ) (w : B → U → EuclideanSpace ℂ (Fin M)) (γ : U → ℝ)
    (β : B → U → ℂ) : ℝ :=
  ∑ u : U, δ u * (Real.log (1 + γ u) - γ u) +
    ∑ r : B, f3Term E hHat Θ σZSq δ r w γ (β r)

/-- Definitional unfolding of `f4Obj`. -/
theorem f4Obj_def {B U : Type*} [Fintype B] [Fintype U] {M : ℕ} (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (σZSq : ℝ) (δ : U → ℝ) (w : B → U → EuclideanSpace ℂ (Fin M)) (γ : U → ℝ)
    (β : B → U → ℂ) :
    f4Obj E hHat Θ σZSq δ w γ β =
      ∑ u : U, δ u * (Real.log (1 + γ u) - γ u) +
        ∑ r : B, f3Term E hHat Θ σZSq δ r w γ (β r) := by
  rw [f4Obj]

end ProblemDefinitions

section OptimalExpressions

/-- Optimal auxiliary variable `\beta_{ru}` in `\eqref{eq:beta_opt}`. -/
noncomputable def optBeta {B U : Type*} [Fintype B] {M : ℕ} (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (σZSq : ℝ) (δ : U → ℝ) (w : B → U → EuclideanSpace ℂ (Fin M)) (γ : U → ℝ)
    (r : B) (u : U) : ℂ :=
  ((Real.sqrt (δ u * (1 + γ u)) : ℂ) * ⟪w r u, hHat r u⟫_ℂ) /
    (totalDenom E hHat Θ σZSq w u : ℂ)

/-- Definitional unfolding of `optBeta`. -/
theorem optBeta_def {B U : Type*} [Fintype B] {M : ℕ} (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (σZSq : ℝ) (δ : U → ℝ) (w : B → U → EuclideanSpace ℂ (Fin M)) (γ : U → ℝ)
    (r : B) (u : U) :
    optBeta E hHat Θ σZSq δ w γ r u =
      ((Real.sqrt (δ u * (1 + γ u)) : ℂ) * ⟪w r u, hHat r u⟫_ℂ) /
        (totalDenom E hHat Θ σZSq w u : ℂ) := by
  rw [optBeta]

/-- Hermitian matrix `{\bf Q}_{ru}` inverted in the optimal beamformer expression
`\eqref{eq:beamformer_opt_2}`:
`\sum_{r' \in \mathcal{B}} \sum_{u' \in \mathcal{E}_{r'}} |\beta_{r'u'}|^2
({\bf \hat{h}}_{ru'} {\bf \hat{h}}_{ru'}^H + {\bm \Theta}_{ru'}) + (\mu_r + \lambda_r
\alpha_{ru}) {\bf I}_M`. -/
noncomputable def beamformerMatrix {B U : Type*} [Fintype B] {M : ℕ} (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (α : B → U → ℝ) (μ lam : B → ℝ) (β : B → U → ℂ) (r : B) (u : U) :
    Matrix (Fin M) (Fin M) ℂ :=
  (∑ r' : B, ∑ u' ∈ E r', (‖β r' u'‖ ^ 2 : ℂ) •
      (Matrix.vecMulVec (hHat r u').ofLp (star (hHat r u').ofLp) + Θ r u')) +
    ((μ r + lam r * α r u : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)

/-- Definitional unfolding of `beamformerMatrix`. -/
theorem beamformerMatrix_def {B U : Type*} [Fintype B] {M : ℕ} (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (α : B → U → ℝ) (μ lam : B → ℝ) (β : B → U → ℂ) (r : B) (u : U) :
    beamformerMatrix E hHat Θ α μ lam β r u =
      (∑ r' : B, ∑ u' ∈ E r', (‖β r' u'‖ ^ 2 : ℂ) •
          (Matrix.vecMulVec (hHat r u').ofLp (star (hHat r u').ofLp) + Θ r u')) +
        ((μ r + lam r * α r u : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
  rw [beamformerMatrix]

/-- Lagrangian of `f_4` subject to the power budget
`\eqref{eq:TotalUtilityProblem_w_powerBudget}` and capacity constraint
`\eqref{eq:TotalUtilityProblem_w_indc1}` with multipliers `\mu_r, \lambda_r`. -/
noncomputable def f4Lagrangian {B U : Type*} [Fintype B] [Fintype U] {M : ℕ} (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (σZSq : ℝ) (δ : U → ℝ) (α : B → U → ℝ) (p : ℝ) (w : B → U → EuclideanSpace ℂ (Fin M))
    (γ : U → ℝ) (β : B → U → ℂ) (μ lam : B → ℝ) : ℝ :=
  f4Obj E hHat Θ σZSq δ w γ β -
    ∑ r : B, μ r * ((∑ u ∈ E r, ‖w r u‖ ^ 2) - p) -
    ∑ r : B, lam r * ((∑ u ∈ E r, α r u * ‖w r u‖ ^ 2) - (M : ℝ))

/-- Definitional unfolding of `f4Lagrangian`. -/
theorem f4Lagrangian_def {B U : Type*} [Fintype B] [Fintype U] {M : ℕ} (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (σZSq : ℝ) (δ : U → ℝ) (α : B → U → ℝ) (p : ℝ) (w : B → U → EuclideanSpace ℂ (Fin M))
    (γ : U → ℝ) (β : B → U → ℂ) (μ lam : B → ℝ) :
    f4Lagrangian E hHat Θ σZSq δ α p w γ β μ lam =
      f4Obj E hHat Θ σZSq δ w γ β -
        ∑ r : B, μ r * ((∑ u ∈ E r, ‖w r u‖ ^ 2) - p) -
        ∑ r : B, lam r * ((∑ u ∈ E r, α r u * ‖w r u‖ ^ 2) - (M : ℝ)) := by
  rw [f4Lagrangian]

/-- Repaired optimal beamformer expression `\eqref{eq:beamformer_opt_2}` using the estimated
channel `{\bf \hat{h}}_{ru}` in place of the true channel `{\bf h}_{ru}`. -/
noncomputable def optBeamformer {B U : Type*} [Fintype B] {M : ℕ} (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (δ : U → ℝ) (α : B → U → ℝ) (μ lam : B → ℝ) (γ : U → ℝ) (β : B → U → ℂ)
    (r : B) (u : U) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 (((Real.sqrt (δ u * (1 + γ u)) : ℂ) * star (β r u)) •
    ((beamformerMatrix E hHat Θ α μ lam β r u)⁻¹ *ᵥ (hHat r u).ofLp))

/-- Definitional unfolding of `optBeamformer`. -/
theorem optBeamformer_def {B U : Type*} [Fintype B] {M : ℕ} (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (δ : U → ℝ) (α : B → U → ℝ) (μ lam : B → ℝ) (γ : U → ℝ) (β : B → U → ℂ)
    (r : B) (u : U) :
    optBeamformer E hHat Θ δ α μ lam γ β r u =
      WithLp.toLp 2 (((Real.sqrt (δ u * (1 + γ u)) : ℂ) * star (β r u)) •
        ((beamformerMatrix E hHat Θ α μ lam β r u)⁻¹ *ᵥ (hHat r u).ofLp)) := by
  rw [optBeamformer]

/-- Printed beamformer expression in `\eqref{eq:beamformer_opt_2}` (`main.tex:713`), which
mistakenly multiplies by `{\bf h}_{ru}` (`hTrue r u`) instead of `{\bf \hat{h}}_{ru}`. -/
noncomputable def optBeamformerPrinted {B U : Type*} [Fintype B] {M : ℕ} (E : B → Finset U)
    (hHat hTrue : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (δ : U → ℝ) (α : B → U → ℝ) (μ lam : B → ℝ) (γ : U → ℝ) (β : B → U → ℂ)
    (r : B) (u : U) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 (((Real.sqrt (δ u * (1 + γ u)) : ℂ) * star (β r u)) •
    ((beamformerMatrix E hHat Θ α μ lam β r u)⁻¹ *ᵥ (hTrue r u).ofLp))

/-- Definitional unfolding of `optBeamformerPrinted`. -/
theorem optBeamformerPrinted_def {B U : Type*} [Fintype B] {M : ℕ} (E : B → Finset U)
    (hHat hTrue : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (δ : U → ℝ) (α : B → U → ℝ) (μ lam : B → ℝ) (γ : U → ℝ) (β : B → U → ℂ)
    (r : B) (u : U) :
    optBeamformerPrinted E hHat hTrue Θ δ α μ lam γ β r u =
      WithLp.toLp 2 (((Real.sqrt (δ u * (1 + γ u)) : ℂ) * star (β r u)) •
        ((beamformerMatrix E hHat Θ α μ lam β r u)⁻¹ *ᵥ (hTrue r u).ofLp)) := by
  rw [optBeamformerPrinted]

end OptimalExpressions

end Papers.arxiv_2102_02968

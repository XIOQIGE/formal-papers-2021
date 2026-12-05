/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengcheng Xu, Bruno Clerckx, Jianyun
   Zhang, "Multi-Antenna Joint Radar and Communications: Precoder Optimization and Weighted
   Sum-Rate vs Probing Power Tradeoff", arXiv:2101.11957 (v1), https://arxiv.org/abs/2101.11957,
   DOI: https://doi.org/10.1109/ACCESS.2020.3025156. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_11957.SystemModel

import TauCeti.Analysis.Matrix.PosSemidef.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orthogonal Baselines and Probing-Power Bounds

This module formalizes the matched channel concatenation, frequency-division (FD) and
time-division (TD) dual-function baselines, rank-one ULA beamforming witnesses, and exact analytic
probing-power upper bounds and attainments from Section V of Chengcheng Xu, Bruno Clerckx, and
Jianyun Zhang, *Multi-Antenna Joint Radar and Communications: Precoder Optimization and Weighted
Sum-Rate vs Probing Power Tradeoff* (`arXiv:2101.11957v1`), proved under standard Lean axioms.

## Main declarations

* **Matched channel gluing and zero-padded embedding**:
  `Papers.arxiv_2101_11957.matchedChannel`,
  `Papers.arxiv_2101_11957.matchedChannel_finSumFinEquiv`,
  `Papers.arxiv_2101_11957.embedCommPrecoder`.
* **Frequency-division (FD) and time-division (TD) dual-function baselines**:
  `Papers.arxiv_2101_11957.IsFDCommFeasible`,
  `Papers.arxiv_2101_11957.IsFDRadarFeasible`,
  `Papers.arxiv_2101_11957.fdWSR`, `Papers.arxiv_2101_11957.fdProbingPower`,
  `Papers.arxiv_2101_11957.IsTDCommFeasible`,
  `Papers.arxiv_2101_11957.IsTDRadarFeasible`,
  `Papers.arxiv_2101_11957.tdWSR`, `Papers.arxiv_2101_11957.tdProbingPower`,
  `Papers.arxiv_2101_11957.tdSlotProbingPower`,
  `Papers.arxiv_2101_11957.tdProbingPower_eq_one_sub_mul_slot`.
* **Analytic probing-power bounds, attainments, and `3 dB` gain**:
  `Papers.arxiv_2101_11957.sharedProbingPower_le`,
  `Papers.arxiv_2101_11957.sharedProbingPower_le_ula`,
  `Papers.arxiv_2101_11957.exists_sharedProbingPower_eq_ula`,
  `Papers.arxiv_2101_11957.sepProbingPower_le_ula`,
  `Papers.arxiv_2101_11957.exists_sepProbingPower_eq_ula`,
  `Papers.arxiv_2101_11957.fdProbingPower_le_ula`,
  `Papers.arxiv_2101_11957.exists_fdProbingPower_eq_ula`,
  `Papers.arxiv_2101_11957.tdProbingPower_le_ula`,
  `Papers.arxiv_2101_11957.exists_tdProbingPower_eq_ula`,
  `Papers.arxiv_2101_11957.tdSlotProbingPower_le`,
  `Papers.arxiv_2101_11957.tdSlotProbingPower_le_ula`,
  `Papers.arxiv_2101_11957.exists_tdSlotProbingPower_eq_ula`,
  `Papers.arxiv_2101_11957.tdSlotProbingPower_isGreatest_ula`,
  `Papers.arxiv_2101_11957.shared_max_probingPower_eq_two_mul_sep`.

## Source correspondence

Anchored to `access.tex` (`arXiv:2101.11957v1`), Section V:

* Section V preamble: `matchedChannel`, `matchedChannel_finSumFinEquiv`, `embedCommPrecoder`.
* Section V.A (Figs. 2–3): `sharedProbingPower_le_ula`,
  `exists_sharedProbingPower_eq_ula`, `sepProbingPower_le_ula`, `exists_sepProbingPower_eq_ula`,
  `shared_max_probingPower_eq_two_mul_sep`.
* Section V.B (Fig. 4): `IsFDCommFeasible`,
  `IsFDRadarFeasible`, `fdWSR`, `fdProbingPower`, `IsTDCommFeasible`, `IsTDRadarFeasible`, `tdWSR`,
  `tdProbingPower`, `tdSlotProbingPower`, `fdProbingPower_le_ula`, `exists_fdProbingPower_eq_ula`,
  `tdProbingPower_le_ula`, `exists_tdProbingPower_eq_ula`, `tdSlotProbingPower_le_ula`,
  `exists_tdSlotProbingPower_eq_ula`.
-/

public section

namespace Papers.arxiv_2101_11957

open Matrix PaperLib
open scoped ComplexConjugate ComplexOrder

/-! ### Matched channel gluing and precoder embedding -/

section MatchedChannel

/-- Matched shared channel vector `ȟₖ = [fₖ; hₖ]` obtained by concatenating the radar-subarray
channel `f k` and the communication-subarray channel `h k` along `finSumFinEquiv`. -/
def matchedChannel {Ntr Ntc K : ℕ} (f : Fin K → Fin Ntr → ℂ) (h : Fin K → Fin Ntc → ℂ) :
    Fin K → Fin (Ntr + Ntc) → ℂ :=
  fun k i ↦ Sum.elim (f k) (h k) (finSumFinEquiv.symm i)

/-- Definitional formula for `matchedChannel`. -/
theorem matchedChannel_def {Ntr Ntc K : ℕ} (f : Fin K → Fin Ntr → ℂ)
    (h : Fin K → Fin Ntc → ℂ) :
    matchedChannel f h = fun k i ↦ Sum.elim (f k) (h k) (finSumFinEquiv.symm i) := by
  rfl

/-- Elementwise evaluation of `matchedChannel`. -/
@[simp, grind =]
theorem matchedChannel_apply {Ntr Ntc K : ℕ} (f : Fin K → Fin Ntr → ℂ)
    (h : Fin K → Fin Ntc → ℂ) (k : Fin K) (i : Fin (Ntr + Ntc)) :
    matchedChannel f h k i = Sum.elim (f k) (h k) (finSumFinEquiv.symm i) := by
  rw [matchedChannel_def]

/-- Evaluating `matchedChannel` on `finSumFinEquiv i` recovers `f k` on `Sum.inl` and `h k` on
`Sum.inr`. -/
theorem matchedChannel_finSumFinEquiv {Ntr Ntc K : ℕ} (f : Fin K → Fin Ntr → ℂ)
    (h : Fin K → Fin Ntc → ℂ) (k : Fin K) (i : Fin Ntr ⊕ Fin Ntc) :
    matchedChannel f h k (finSumFinEquiv i) = Sum.elim (f k) (h k) i := by
  simp

/-- Left-block evaluation of `matchedChannel` on the radar subarray indices. -/
theorem matchedChannel_finSumFinEquiv_inl {Ntr Ntc K : ℕ} (f : Fin K → Fin Ntr → ℂ)
    (h : Fin K → Fin Ntc → ℂ) (k : Fin K) (i : Fin Ntr) :
    matchedChannel f h k (finSumFinEquiv (Sum.inl i)) = f k i := by
  simp

/-- Right-block evaluation of `matchedChannel` on the communication subarray indices. -/
theorem matchedChannel_finSumFinEquiv_inr {Ntr Ntc K : ℕ} (f : Fin K → Fin Ntr → ℂ)
    (h : Fin K → Fin Ntc → ℂ) (k : Fin K) (j : Fin Ntc) :
    matchedChannel f h k (finSumFinEquiv (Sum.inr j)) = h k j := by
  simp

/-- Zero-padded embedding of a communication-subarray precoder `P : Matrix (Fin Ntc) (Fin K) ℂ`
into the trailing `Ntc` rows of an `(Ntr + Ntc)`-antenna precoder `[0; P]`. -/
def embedCommPrecoder {Ntr Ntc K : ℕ} (P : Matrix (Fin Ntc) (Fin K) ℂ) :
    Matrix (Fin (Ntr + Ntc)) (Fin K) ℂ :=
  Matrix.of fun i k ↦ Sum.elim (fun _ ↦ 0) (fun j ↦ P j k) (finSumFinEquiv.symm i)

/-- Definitional formula for `embedCommPrecoder`. -/
theorem embedCommPrecoder_def {Ntr Ntc K : ℕ} (P : Matrix (Fin Ntc) (Fin K) ℂ) :
    embedCommPrecoder (Ntr := Ntr) P =
      Matrix.of fun i k ↦ Sum.elim (fun _ ↦ 0) (fun j ↦ P j k) (finSumFinEquiv.symm i) := by
  rfl

/-- Elementwise evaluation of `embedCommPrecoder`. -/
@[simp, grind =]
theorem embedCommPrecoder_apply {Ntr Ntc K : ℕ} (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (i : Fin (Ntr + Ntc)) (k : Fin K) :
    embedCommPrecoder (Ntr := Ntr) P i k =
      Sum.elim (fun _ ↦ 0) (fun j ↦ P j k) (finSumFinEquiv.symm i) := by
  rw [embedCommPrecoder_def, Matrix.of_apply]

/-- Zero-padding a communication precoder preserves total transmit power `tr(P Pᴴ)`. -/
theorem re_trace_embedCommPrecoder {Ntr Ntc K : ℕ} (P : Matrix (Fin Ntc) (Fin K) ℂ) :
    ((embedCommPrecoder (Ntr := Ntr) P * (embedCommPrecoder (Ntr := Ntr) P)ᴴ).trace).re =
      ((P * Pᴴ).trace).re := by
  rw [re_trace_mul_conjTranspose_eq_sum_normSq, re_trace_mul_conjTranspose_eq_sum_normSq]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp

/-- Inner product of the matched channel `matchedChannel f h k` with column `j` of
`embedCommPrecoder P` coincides with the separated communication inner product `hₖᴴ pⱼ`. -/
theorem star_matchedChannel_dotProduct_embedCommPrecoder {Ntr Ntc K : ℕ}
    (f : Fin K → Fin Ntr → ℂ) (h : Fin K → Fin Ntc → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (k j : Fin K) :
    star (matchedChannel f h k) ⬝ᵥ (fun i ↦ embedCommPrecoder (Ntr := Ntr) P i j) =
      star (h k) ⬝ᵥ (fun i ↦ P i j) := by
  rw [dotProduct, dotProduct, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp

end MatchedChannel

/-! ### Frequency-division and time-division dual-function baselines (Section V.B) -/

section Baselines

/-- Communication precoder feasibility for the frequency-division (FD) baseline: total
communication power `tr(Pfd Pfdᴴ) ≤ Pt / 2`. -/
def IsFDCommFeasible (Nt K : ℕ) (Pt : ℝ) (Pfd : Matrix (Fin Nt) (Fin K) ℂ) : Prop :=
  ((Pfd * Pfdᴴ).trace).re ≤ Pt / 2

/-- Definitional formula for `IsFDCommFeasible`. -/
theorem isFDCommFeasible_def (Nt K : ℕ) (Pt : ℝ) (Pfd : Matrix (Fin Nt) (Fin K) ℂ) :
    IsFDCommFeasible Nt K Pt Pfd = (((Pfd * Pfdᴴ).trace).re ≤ Pt / 2) := by rw [IsFDCommFeasible]

/-- Unfolding equivalence for `IsFDCommFeasible`. -/
@[simp, grind =]
theorem isFDCommFeasible_iff {Nt K : ℕ} {Pt : ℝ} {Pfd : Matrix (Fin Nt) (Fin K) ℂ} :
    IsFDCommFeasible Nt K Pt Pfd ↔ ((Pfd * Pfdᴴ).trace).re ≤ Pt / 2 := by
  rw [isFDCommFeasible_def]

/-- Radar covariance feasibility for the frequency-division (FD) baseline: uniform per-antenna
power `(Pt / 2) / Nt` and positive semidefiniteness `Rfd ⪰ 0`. -/
def IsFDRadarFeasible (Nt : ℕ) (Pt : ℝ) (Rfd : Matrix (Fin Nt) (Fin Nt) ℂ) : Prop :=
  (∀ i : Fin Nt, Rfd i i = (((Pt / 2) / (Nt : ℝ) : ℝ) : ℂ)) ∧ Rfd.PosSemidef

/-- Definitional formula for `IsFDRadarFeasible`. -/
theorem isFDRadarFeasible_def (Nt : ℕ) (Pt : ℝ) (Rfd : Matrix (Fin Nt) (Fin Nt) ℂ) :
    IsFDRadarFeasible Nt Pt Rfd =
      ((∀ i : Fin Nt, Rfd i i = (((Pt / 2) / (Nt : ℝ) : ℝ) : ℂ)) ∧ Rfd.PosSemidef) := by
  rw [IsFDRadarFeasible]

/-- Unfolding equivalence for `IsFDRadarFeasible`. -/
@[simp, grind =]
theorem isFDRadarFeasible_iff {Nt : ℕ} {Pt : ℝ} {Rfd : Matrix (Fin Nt) (Fin Nt) ℂ} :
    IsFDRadarFeasible Nt Pt Rfd ↔
      (∀ i : Fin Nt, Rfd i i = (((Pt / 2) / (Nt : ℝ) : ℝ) : ℂ)) ∧ Rfd.PosSemidef := by
  rw [isFDRadarFeasible_def]

/-- Weighted sum rate (WSR) of the interference-free frequency-division (FD) baseline. -/
noncomputable def fdWSR {Nt K : ℕ} (μ : Fin K → ℝ) (hcheck : Fin K → Fin Nt → ℂ)
    (Pfd : Matrix (Fin Nt) (Fin K) ℂ) : ℝ :=
  sharedWSR μ hcheck Pfd

/-- Definitional formula for `fdWSR`. -/
theorem fdWSR_def {Nt K : ℕ} (μ : Fin K → ℝ) (hcheck : Fin K → Fin Nt → ℂ)
    (Pfd : Matrix (Fin Nt) (Fin K) ℂ) :
    fdWSR μ hcheck Pfd = sharedWSR μ hcheck Pfd := by rw [fdWSR]

/-- For nonnegative weights `μ`, `fdWSR` is nonnegative. -/
theorem fdWSR_nonneg {Nt K : ℕ} {μ : Fin K → ℝ} (hμ : ∀ k, 0 ≤ μ k)
    (hcheck : Fin K → Fin Nt → ℂ) (Pfd : Matrix (Fin Nt) (Fin K) ℂ) :
    0 ≤ fdWSR μ hcheck Pfd := by
  rw [fdWSR_def]; exact sharedWSR_nonneg hμ hcheck Pfd

/-- Target probing power `aᴴ Rfd a` of the frequency-division (FD) baseline. -/
noncomputable def fdProbingPower {Nt : ℕ} (a : Fin Nt → ℂ)
    (Rfd : Matrix (Fin Nt) (Fin Nt) ℂ) : ℝ :=
  Matrix.hermQuadForm Rfd a

/-- Definitional formula for `fdProbingPower`. -/
theorem fdProbingPower_def {Nt : ℕ} (a : Fin Nt → ℂ) (Rfd : Matrix (Fin Nt) (Fin Nt) ℂ) :
    fdProbingPower a Rfd = Matrix.hermQuadForm Rfd a := by rw [fdProbingPower]

/-- Target probing power of the FD baseline is nonnegative for positive semidefinite `Rfd`. -/
theorem fdProbingPower_nonneg {Nt : ℕ} (a : Fin Nt → ℂ) {Rfd : Matrix (Fin Nt) (Fin Nt) ℂ}
    (hRfd : Rfd.PosSemidef) : 0 ≤ fdProbingPower a Rfd :=
  hRfd.hermQuadForm_nonneg a

/-- Communication precoder feasibility for the time-division (TD) baseline: total communication
power `tr(Ptd Ptdᴴ) ≤ Pt` during the communication time slot. -/
def IsTDCommFeasible (Nt K : ℕ) (Pt : ℝ) (Ptd : Matrix (Fin Nt) (Fin K) ℂ) : Prop :=
  ((Ptd * Ptdᴴ).trace).re ≤ Pt

/-- Definitional formula for `IsTDCommFeasible`. -/
theorem isTDCommFeasible_def (Nt K : ℕ) (Pt : ℝ) (Ptd : Matrix (Fin Nt) (Fin K) ℂ) :
    IsTDCommFeasible Nt K Pt Ptd = (((Ptd * Ptdᴴ).trace).re ≤ Pt) := by rw [IsTDCommFeasible]

/-- Unfolding equivalence for `IsTDCommFeasible`. -/
@[simp, grind =]
theorem isTDCommFeasible_iff {Nt K : ℕ} {Pt : ℝ} {Ptd : Matrix (Fin Nt) (Fin K) ℂ} :
    IsTDCommFeasible Nt K Pt Ptd ↔ ((Ptd * Ptdᴴ).trace).re ≤ Pt := by rw [isTDCommFeasible_def]

/-- Radar covariance feasibility for the time-division (TD) baseline: uniform per-antenna power
`Pt / Nt` and positive semidefiniteness `Rtd ⪰ 0` during the radar time slot. -/
def IsTDRadarFeasible (Nt : ℕ) (Pt : ℝ) (Rtd : Matrix (Fin Nt) (Fin Nt) ℂ) : Prop :=
  (∀ i : Fin Nt, Rtd i i = ((Pt / (Nt : ℝ) : ℝ) : ℂ)) ∧ Rtd.PosSemidef

/-- Definitional formula for `IsTDRadarFeasible`. -/
theorem isTDRadarFeasible_def (Nt : ℕ) (Pt : ℝ) (Rtd : Matrix (Fin Nt) (Fin Nt) ℂ) :
    IsTDRadarFeasible Nt Pt Rtd =
      ((∀ i : Fin Nt, Rtd i i = ((Pt / (Nt : ℝ) : ℝ) : ℂ)) ∧ Rtd.PosSemidef) := by
  rw [IsTDRadarFeasible]

/-- Unfolding equivalence for `IsTDRadarFeasible`. -/
@[simp, grind =]
theorem isTDRadarFeasible_iff {Nt : ℕ} {Pt : ℝ} {Rtd : Matrix (Fin Nt) (Fin Nt) ℂ} :
    IsTDRadarFeasible Nt Pt Rtd ↔
      (∀ i : Fin Nt, Rtd i i = ((Pt / (Nt : ℝ) : ℝ) : ℂ)) ∧ Rtd.PosSemidef := by
  rw [isTDRadarFeasible_def]

/-- Time-averaged weighted sum rate `α ⋅ sharedWSR μ hcheck Ptd` of the time-division (TD)
baseline spending fraction `α` of time on communication. -/
noncomputable def tdWSR {Nt K : ℕ} (α : ℝ) (μ : Fin K → ℝ) (hcheck : Fin K → Fin Nt → ℂ)
    (Ptd : Matrix (Fin Nt) (Fin K) ℂ) : ℝ :=
  α * sharedWSR μ hcheck Ptd

/-- Definitional formula for `tdWSR`. -/
theorem tdWSR_def {Nt K : ℕ} (α : ℝ) (μ : Fin K → ℝ) (hcheck : Fin K → Fin Nt → ℂ)
    (Ptd : Matrix (Fin Nt) (Fin K) ℂ) :
    tdWSR α μ hcheck Ptd = α * sharedWSR μ hcheck Ptd := by rw [tdWSR]

/-- For `0 ≤ α` and nonnegative weights `μ`, `tdWSR` is nonnegative. -/
theorem tdWSR_nonneg {Nt K : ℕ} {α : ℝ} (hα : 0 ≤ α) {μ : Fin K → ℝ} (hμ : ∀ k, 0 ≤ μ k)
    (hcheck : Fin K → Fin Nt → ℂ) (Ptd : Matrix (Fin Nt) (Fin K) ℂ) :
    0 ≤ tdWSR α μ hcheck Ptd := by
  rw [tdWSR_def]; exact mul_nonneg hα (sharedWSR_nonneg hμ hcheck Ptd)

/-- Time-averaged target probing power `(1 - α) ⋅ aᴴ Rtd a` of the time-division (TD) baseline
spending fraction `1 - α` of time on radar probing. -/
noncomputable def tdProbingPower {Nt : ℕ} (α : ℝ) (a : Fin Nt → ℂ)
    (Rtd : Matrix (Fin Nt) (Fin Nt) ℂ) : ℝ :=
  (1 - α) * Matrix.hermQuadForm Rtd a

/-- Definitional formula for `tdProbingPower`. -/
theorem tdProbingPower_def {Nt : ℕ} (α : ℝ) (a : Fin Nt → ℂ)
    (Rtd : Matrix (Fin Nt) (Fin Nt) ℂ) :
    tdProbingPower α a Rtd = (1 - α) * Matrix.hermQuadForm Rtd a := by rw [tdProbingPower]

/-- For `α ≤ 1` and positive semidefinite `Rtd`, `tdProbingPower` is nonnegative. -/
theorem tdProbingPower_nonneg {Nt : ℕ} {α : ℝ} (hα : α ≤ 1) (a : Fin Nt → ℂ)
    {Rtd : Matrix (Fin Nt) (Fin Nt) ℂ} (hRtd : Rtd.PosSemidef) :
    0 ≤ tdProbingPower α a Rtd := by
  rw [tdProbingPower_def]; exact mul_nonneg (sub_nonneg.mpr hα) (hRtd.hermQuadForm_nonneg a)

/-- Active radar-slot target probing power `aᴴ Rtd a` of the time-division (TD) baseline during
the radar time fraction `1 - α` with power budget `Pt`, matching the full-power TD probing-power
curve in the rate-power tradeoff. -/
noncomputable def tdSlotProbingPower {Nt : ℕ} (a : Fin Nt → ℂ)
    (Rtd : Matrix (Fin Nt) (Fin Nt) ℂ) : ℝ :=
  Matrix.hermQuadForm Rtd a

/-- Definitional formula for `tdSlotProbingPower`. -/
theorem tdSlotProbingPower_def {Nt : ℕ} (a : Fin Nt → ℂ) (Rtd : Matrix (Fin Nt) (Fin Nt) ℂ) :
    tdSlotProbingPower a Rtd = Matrix.hermQuadForm Rtd a := by rw [tdSlotProbingPower]

/-- Active radar-slot probing power of the TD baseline is nonnegative for positive semidefinite
`Rtd`. -/
theorem tdSlotProbingPower_nonneg {Nt : ℕ} (a : Fin Nt → ℂ) {Rtd : Matrix (Fin Nt) (Fin Nt) ℂ}
    (hRtd : Rtd.PosSemidef) : 0 ≤ tdSlotProbingPower a Rtd :=
  hRtd.hermQuadForm_nonneg a

/-- Relation between time-averaged and active radar-slot TD probing powers. -/
theorem tdProbingPower_eq_one_sub_mul_slot {Nt : ℕ} (α : ℝ) (a : Fin Nt → ℂ)
    (Rtd : Matrix (Fin Nt) (Fin Nt) ℂ) :
    tdProbingPower α a Rtd = (1 - α) * tdSlotProbingPower a Rtd := by
  rw [tdProbingPower_def, tdSlotProbingPower_def]

end Baselines

/-! ### PSD quadratic-form trace bounds and rank-one ULA beamformers -/

section RankOneULA

/-- Any positive semidefinite matrix `R` satisfies `aᴴ R a ≤ (∑ i, ‖a i‖²) * Re(tr R)`. -/
theorem hermQuadForm_posSemidef_le {m : ℕ} {R : Matrix (Fin m) (Fin m) ℂ}
    (hR : R.PosSemidef) (a : Fin m → ℂ) :
    Matrix.hermQuadForm R a ≤ (∑ i : Fin m, ‖a i‖ ^ 2) * (R.trace).re := by
  have hdiag_nn : ∀ i : Fin m, 0 ≤ RCLike.re (R i i) := fun i ↦
    (RCLike.nonneg_iff.mp (by simpa using hR.diag_nonneg (i := i))).1
  have hexp :
      Matrix.hermQuadForm R a =
        ∑ i : Fin m, ∑ j : Fin m, RCLike.re (star (a i) * (R i j * a j)) := by
    rw [Matrix.hermQuadForm_def, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.star_apply, mulVec, dotProduct, Finset.mul_sum, map_sum]
  have hentry : ∀ i j : Fin m,
      RCLike.re (star (a i) * (R i j * a j)) ≤
        (‖a i‖ * Real.sqrt (RCLike.re (R i i))) * (‖a j‖ * Real.sqrt (RCLike.re (R j j))) := by
    intro i j
    have hRij : ‖R i j‖ ≤ Real.sqrt (RCLike.re (R i i)) * Real.sqrt (RCLike.re (R j j)) := by
      refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      calc
        ‖R i j‖ ^ 2 = RCLike.normSq (R i j) := (RCLike.normSq_eq_def' (R i j)).symm
        _ ≤ RCLike.re (R i i) * RCLike.re (R j j) := hR.normSq_le i j
        _ = (Real.sqrt (RCLike.re (R i i)) * Real.sqrt (RCLike.re (R j j))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (hdiag_nn i), Real.sq_sqrt (hdiag_nn j)]
    calc
      RCLike.re (star (a i) * (R i j * a j)) ≤ ‖star (a i) * (R i j * a j)‖ :=
        RCLike.re_le_norm _
      _ = ‖a i‖ * ‖R i j‖ * ‖a j‖ := by simp only [norm_mul, norm_star, mul_assoc]
      _ ≤ ‖a i‖ * (Real.sqrt (RCLike.re (R i i)) * Real.sqrt (RCLike.re (R j j))) * ‖a j‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hRij (norm_nonneg (a i))) (norm_nonneg (a j))
      _ = (‖a i‖ * Real.sqrt (RCLike.re (R i i))) * (‖a j‖ * Real.sqrt (RCLike.re (R j j))) := by
          ring
  have htr : ∑ i : Fin m, (Real.sqrt (RCLike.re (R i i))) ^ 2 = (R.trace).re := by
    change ∑ i : Fin m, (Real.sqrt (RCLike.re (R i i))) ^ 2 = RCLike.re R.trace
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hdiag_nn i)
  calc
    Matrix.hermQuadForm R a
        ≤ ∑ i : Fin m, ∑ j : Fin m,
            (‖a i‖ * Real.sqrt (RCLike.re (R i i))) *
              (‖a j‖ * Real.sqrt (RCLike.re (R j j))) := by
          rw [hexp]
          exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
    _ = (∑ i : Fin m, ‖a i‖ * Real.sqrt (RCLike.re (R i i))) ^ 2 := by
          rw [sq, Finset.sum_mul_sum]
    _ ≤ (∑ i : Fin m, ‖a i‖ ^ 2) * ∑ i : Fin m, (Real.sqrt (RCLike.re (R i i))) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖a i‖)
            (fun i ↦ Real.sqrt (RCLike.re (R i i)))
    _ = (∑ i : Fin m, ‖a i‖ ^ 2) * (R.trace).re := by rw [htr]

private lemma re_trace_eq_of_diag_eq {m : ℕ} (hm : 0 < m)
    {R : Matrix (Fin m) (Fin m) ℂ} {c : ℝ}
    (hdiag : ∀ i : Fin m, R i i = ((c / (m : ℝ) : ℝ) : ℂ)) :
    (R.trace).re = c := by
  rw [Matrix.trace, Complex.re_sum]
  calc
    ∑ i : Fin m, (R i i).re = ∑ _i : Fin m, (c / (m : ℝ)) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hdiag i, Complex.ofReal_re]
    _ = (m : ℝ) * (c / (m : ℝ)) := by simp
    _ = c := mul_div_cancel₀ c (Nat.cast_ne_zero.mpr hm.ne')

private lemma star_dotProduct_self_of_norm_eq_one {m : ℕ} {a : Fin m → ℂ}
    (ha : ∀ i : Fin m, ‖a i‖ = 1) :
    star a ⬝ᵥ a = ((m : ℝ) : ℂ) := by
  rw [dotProduct]
  calc
    ∑ i : Fin m, star (a i) * a i = ∑ i : Fin m, ((‖a i‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow]
      rfl
    _ = ∑ _i : Fin m, (1 : ℂ) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [ha i]
    _ = ((m : ℝ) : ℂ) := by simp

/-- Rank-one radar transmit covariance `(Ptot / N) * a aᴴ` aligned with unit-modulus vector `a`.
-/
noncomputable def ulaRankOneCov {N : ℕ} (Ptot : ℝ) (a : Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ((Ptot / (N : ℝ) : ℝ) : ℂ) • Matrix.vecMulVec a (star a)

/-- Diagonal entries of `ulaRankOneCov Ptot a` equal `Ptot / N` for unit-modulus `a`. -/
theorem ulaRankOneCov_diag {N : ℕ} {Ptot : ℝ} {a : Fin N → ℂ}
    (ha : ∀ i : Fin N, ‖a i‖ = 1) (i : Fin N) :
    ulaRankOneCov Ptot a i i = ((Ptot / (N : ℝ) : ℝ) : ℂ) := by
  have hself : a i * (starRingEnd ℂ) (a i) = 1 := by
    rw [RCLike.mul_conj, ← RCLike.ofReal_pow, ha i]
    simp
  simp [ulaRankOneCov, Matrix.vecMulVec_apply, hself]

/-- `ulaRankOneCov Ptot a` is positive semidefinite for `0 ≤ Ptot`. -/
theorem posSemidef_ulaRankOneCov {N : ℕ} {Ptot : ℝ} (hPtot : 0 ≤ Ptot)
    (a : Fin N → ℂ) : (ulaRankOneCov Ptot a).PosSemidef :=
  (posSemidef_vecMulVec_self_star a).smul
    (RCLike.ofReal_nonneg.mpr (div_nonneg hPtot (Nat.cast_nonneg N)))

/-- Probing power `aᴴ (ulaRankOneCov Ptot a) a` equals `N * Ptot` for unit-modulus `a` and
`0 < N`. -/
theorem hermQuadForm_ulaRankOneCov {N : ℕ} (hN : 0 < N) (Ptot : ℝ) {a : Fin N → ℂ}
    (ha : ∀ i : Fin N, ‖a i‖ = 1) :
    Matrix.hermQuadForm (ulaRankOneCov Ptot a) a = (N : ℝ) * Ptot := by
  have hsmul :
      ((Ptot / (N : ℝ) : ℝ) : ℂ) • Matrix.vecMulVec a (star a) =
        (Ptot / (N : ℝ)) • Matrix.vecMulVec a (star a) := by
    ext i j
    simp [Complex.real_smul]
  rw [ulaRankOneCov, hsmul, Matrix.hermQuadForm_smul, Matrix.hermQuadForm_vecMulVec_self_star,
    star_dotProduct_self_of_norm_eq_one ha, Complex.norm_real, Real.norm_natCast]
  field_simp [Nat.cast_ne_zero.mpr hN.ne']

/-- Rank-one communication precoder placing `√(Ptot / N) * a` in column `0`. -/
noncomputable def ulaRankOnePrecoder {N K : ℕ} (hK : 0 < K) (Ptot : ℝ)
    (a : Fin N → ℂ) : Matrix (Fin N) (Fin K) ℂ :=
  Matrix.of fun i k ↦
    if k = ⟨0, hK⟩ then ((Real.sqrt (Ptot / (N : ℝ)) : ℝ) : ℂ) * a i else 0

/-- Elementwise evaluation of `ulaRankOnePrecoder`. -/
theorem ulaRankOnePrecoder_apply {N K : ℕ} (hK : 0 < K) (Ptot : ℝ) (a : Fin N → ℂ)
    (i : Fin N) (k : Fin K) :
    ulaRankOnePrecoder hK Ptot a i k =
      if k = ⟨0, hK⟩ then ((Real.sqrt (Ptot / (N : ℝ)) : ℝ) : ℂ) * a i else 0 := by
  rw [ulaRankOnePrecoder]; rfl

/-- Row squared norms of `ulaRankOnePrecoder` equal `Ptot / N` for unit-modulus `a` and
`0 ≤ Ptot`. -/
theorem ulaRankOnePrecoder_rowSum {N K : ℕ} (hK : 0 < K) {Ptot : ℝ} (hPtot : 0 ≤ Ptot)
    {a : Fin N → ℂ} (ha : ∀ i : Fin N, ‖a i‖ = 1) (i : Fin N) :
    ∑ k : Fin K, ‖ulaRankOnePrecoder hK Ptot a i k‖ ^ 2 = Ptot / (N : ℝ) := by
  let k₀ : Fin K := ⟨0, hK⟩
  rw [Finset.sum_eq_single k₀]
  · simp only [ulaRankOnePrecoder, k₀, Matrix.of_apply, ite_true, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, ha i, mul_one, sq_abs,
      Real.sq_sqrt (div_nonneg hPtot (Nat.cast_nonneg N))]
  · intro k _ hk
    simp [ulaRankOnePrecoder, k₀, hk]
  · intro hk0
    exact absurd (Finset.mem_univ k₀) hk0

/-- Trace power `Re tr(P Pᴴ)` of `ulaRankOnePrecoder` equals `Ptot` for unit-modulus `a`,
`0 < N`, and `0 ≤ Ptot`. -/
theorem re_trace_ulaRankOnePrecoder {N K : ℕ} (hN : 0 < N) (hK : 0 < K) {Ptot : ℝ}
    (hPtot : 0 ≤ Ptot) {a : Fin N → ℂ} (ha : ∀ i : Fin N, ‖a i‖ = 1) :
    ((ulaRankOnePrecoder hK Ptot a * (ulaRankOnePrecoder hK Ptot a)ᴴ).trace).re = Ptot := by
  rw [re_trace_mul_conjTranspose_eq_sum_normSq]
  calc
    ∑ i : Fin N, ∑ k : Fin K, ‖ulaRankOnePrecoder hK Ptot a i k‖ ^ 2
        = ∑ _i : Fin N, (Ptot / (N : ℝ)) :=
          Finset.sum_congr rfl fun i _ ↦ ulaRankOnePrecoder_rowSum hK hPtot ha i
    _ = (N : ℝ) * (Ptot / (N : ℝ)) := by simp
    _ = Ptot := mul_div_cancel₀ Ptot (Nat.cast_ne_zero.mpr hN.ne')

/-- Probing power `aᴴ P Pᴴ a` of `ulaRankOnePrecoder` equals `N * Ptot` for unit-modulus `a`,
`0 < N`, and `0 ≤ Ptot`. -/
theorem hermQuadForm_ulaRankOnePrecoder {N K : ℕ} (hN : 0 < N) (hK : 0 < K) {Ptot : ℝ}
    (hPtot : 0 ≤ Ptot) {a : Fin N → ℂ} (ha : ∀ i : Fin N, ‖a i‖ = 1) :
    Matrix.hermQuadForm
        (ulaRankOnePrecoder hK Ptot a * (ulaRankOnePrecoder hK Ptot a)ᴴ) a =
      (N : ℝ) * Ptot := by
  let k₀ : Fin K := ⟨0, hK⟩
  have hexp :
      Matrix.hermQuadForm
          (ulaRankOnePrecoder hK Ptot a * (ulaRankOnePrecoder hK Ptot a)ᴴ) a =
        ∑ k : Fin K, ‖star a ⬝ᵥ (fun i ↦ ulaRankOnePrecoder hK Ptot a i k)‖ ^ 2 := by
    rw [← sharedProbingPower_def, sharedProbingPower_eq_sum_col]
  rw [hexp, Finset.sum_eq_single k₀]
  · have hdot :
        star a ⬝ᵥ (fun i ↦ ulaRankOnePrecoder hK Ptot a i k₀) =
          ((Real.sqrt (Ptot / (N : ℝ)) * (N : ℝ) : ℝ) : ℂ) := by
      rw [dotProduct]
      calc
        ∑ i : Fin N, star (a i) * ulaRankOnePrecoder hK Ptot a i k₀
            = ((Real.sqrt (Ptot / (N : ℝ)) : ℝ) : ℂ) * ∑ i : Fin N, star (a i) * a i := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp [ulaRankOnePrecoder, k₀]
              ring
        _ = ((Real.sqrt (Ptot / (N : ℝ)) : ℝ) : ℂ) * (star a ⬝ᵥ a) := rfl
        _ = ((Real.sqrt (Ptot / (N : ℝ)) * (N : ℝ) : ℝ) : ℂ) := by
            rw [star_dotProduct_self_of_norm_eq_one ha]
            push_cast
            rfl
    rw [hdot, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (div_nonneg hPtot (Nat.cast_nonneg N))]
    field_simp [Nat.cast_ne_zero.mpr hN.ne']
  · intro k _ hk
    have hcol0 : (fun i ↦ ulaRankOnePrecoder hK Ptot a i k) = 0 := by
      ext i
      simp [ulaRankOnePrecoder, k₀, hk]
    simp [hcol0]
  · intro hk0
    exact absurd (Finset.mem_univ k₀) hk0

end RankOneULA

/-! ### Exact analytic probing-power bounds and attainments -/

section ProbingPowerBounds

/-- Upper bound on shared probing power for any feasible precoder `Pcheck`:
`sharedProbingPower a Pcheck ≤ (∑ i, ‖a i‖²) * Pt`. -/
theorem sharedProbingPower_le {Nt K : ℕ} {Pt : ℝ} (hNt : 0 < Nt) (a : Fin Nt → ℂ)
    {Pcheck : Matrix (Fin Nt) (Fin K) ℂ} (hfeas : IsSharedFeasible Nt K Pt Pcheck) :
    sharedProbingPower a Pcheck ≤ (∑ i : Fin Nt, ‖a i‖ ^ 2) * Pt := by
  rw [sharedProbingPower_def, ← re_trace_eq_of_isSharedFeasible hNt hfeas]
  exact hermQuadForm_posSemidef_le (posSemidef_self_mul_conjTranspose Pcheck) a

/-- ULA specialization of the shared probing-power upper bound:
`sharedProbingPower (ulaSteeringVec Nt δ θm) Pcheck ≤ Nt * Pt`. -/
theorem sharedProbingPower_le_ula {Nt K : ℕ} {Pt : ℝ} (hNt : 0 < Nt) (δ θm : ℝ)
    {Pcheck : Matrix (Fin Nt) (Fin K) ℂ} (hfeas : IsSharedFeasible Nt K Pt Pcheck) :
    sharedProbingPower (ulaSteeringVec Nt δ θm) Pcheck ≤ (Nt : ℝ) * Pt := by
  have h := sharedProbingPower_le hNt (ulaSteeringVec Nt δ θm) hfeas
  rwa [sum_normSq_ulaSteeringVec] at h

/-- Exact attainment of the maximum ULA probing power `(Nt : ℝ) * Pt` in the shared deployment
whenever `0 < Nt`, `0 < K`, and `0 ≤ Pt`. -/
theorem exists_sharedProbingPower_eq_ula {Nt K : ℕ} {Pt : ℝ} (hNt : 0 < Nt) (hK : 0 < K)
    (hPt : 0 ≤ Pt) (δ θm : ℝ) :
    ∃ Pcheck : Matrix (Fin Nt) (Fin K) ℂ,
      IsSharedFeasible Nt K Pt Pcheck ∧
        sharedProbingPower (ulaSteeringVec Nt δ θm) Pcheck = (Nt : ℝ) * Pt := by
  refine ⟨ulaRankOnePrecoder hK Pt (ulaSteeringVec Nt δ θm), ?_, ?_⟩
  · exact isSharedFeasible_iff_rowSum.mpr fun i ↦
      ulaRankOnePrecoder_rowSum hK hPt (norm_ulaSteeringVec_apply Nt δ θm) i
  · rw [sharedProbingPower_def]
    exact hermQuadForm_ulaRankOnePrecoder hNt hK hPt (norm_ulaSteeringVec_apply Nt δ θm)

/-- Maximum ULA probing power characterisation in the shared deployment via `IsGreatest`. -/
theorem sharedProbingPower_isGreatest_ula {Nt K : ℕ} {Pt : ℝ} (hNt : 0 < Nt) (hK : 0 < K)
    (hPt : 0 ≤ Pt) (δ θm : ℝ) :
    IsGreatest
      {p : ℝ | ∃ Pcheck : Matrix (Fin Nt) (Fin K) ℂ,
        IsSharedFeasible Nt K Pt Pcheck ∧
          p = sharedProbingPower (ulaSteeringVec Nt δ θm) Pcheck}
      ((Nt : ℝ) * Pt) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Pcheck, hfeas, hpow⟩ := exists_sharedProbingPower_eq_ula hNt hK hPt δ θm
    exact ⟨Pcheck, hfeas, hpow.symm⟩
  · rintro _ ⟨Pcheck, hfeas, rfl⟩
    exact sharedProbingPower_le_ula hNt δ θm hfeas

/-- Upper bound on separated probing power for any feasible `(P, Rx)`:
`sepProbingPower a₁ a₂ Rx P ≤ (∑ i, ‖a₁ i‖²) * Pr + (∑ j, ‖a₂ j‖²) * Pc`. -/
theorem sepProbingPower_le {Ntr Ntc K : ℕ} {Pr Pc : ℝ} (hNtr : 0 < Ntr)
    (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ) {P : Matrix (Fin Ntc) (Fin K) ℂ}
    {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ} (hfeas : IsSepFeasible Ntr Ntc K Pr Pc P Rx) :
    sepProbingPower a₁ a₂ Rx P ≤
      (∑ i : Fin Ntr, ‖a₁ i‖ ^ 2) * Pr + (∑ j : Fin Ntc, ‖a₂ j‖ ^ 2) * Pc := by
  obtain ⟨hdiag, htr, hpsd⟩ := isSepFeasible_iff.mp hfeas
  rw [sepProbingPower_def, sepRadarProbingPower_def, sepCommProbingPower_def]
  have htr_r : (Rx.trace).re = Pr := re_trace_eq_of_diag_eq hNtr hdiag
  have hr : Matrix.hermQuadForm Rx a₁ ≤ (∑ i : Fin Ntr, ‖a₁ i‖ ^ 2) * Pr := by
    rw [← htr_r]
    exact hermQuadForm_posSemidef_le hpsd a₁
  have hc : Matrix.hermQuadForm (P * Pᴴ) a₂ ≤ (∑ j : Fin Ntc, ‖a₂ j‖ ^ 2) * Pc := by
    refine (hermQuadForm_posSemidef_le (posSemidef_self_mul_conjTranspose P) a₂).trans ?_
    exact mul_le_mul_of_nonneg_left htr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact add_le_add hr hc

/-- ULA specialization of the separated probing-power upper bound:
`sepProbingPower (ulaSteeringRadar Ntr δ θm) (ulaSteeringComm Ntr Ntc δ θm) Rx P ≤
Ntr * Pr + Ntc * Pc`. -/
theorem sepProbingPower_le_ula {Ntr Ntc K : ℕ} {Pr Pc : ℝ} (hNtr : 0 < Ntr) (δ θm : ℝ)
    {P : Matrix (Fin Ntc) (Fin K) ℂ} {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ}
    (hfeas : IsSepFeasible Ntr Ntc K Pr Pc P Rx) :
    sepProbingPower (ulaSteeringRadar Ntr δ θm) (ulaSteeringComm Ntr Ntc δ θm) Rx P ≤
      (Ntr : ℝ) * Pr + (Ntc : ℝ) * Pc := by
  have h := sepProbingPower_le hNtr
    (ulaSteeringRadar Ntr δ θm) (ulaSteeringComm Ntr Ntc δ θm) hfeas
  rwa [sum_normSq_ulaSteeringRadar, sum_normSq_ulaSteeringComm] at h

/-- Exact attainment of the maximum ULA probing power `Ntr * Pr + Ntc * Pc` in the separated
deployment whenever `0 < Ntr`, `0 < Ntc`, `0 < K`, `0 ≤ Pr`, and `0 ≤ Pc`. -/
theorem exists_sepProbingPower_eq_ula {Ntr Ntc K : ℕ} {Pr Pc : ℝ} (hNtr : 0 < Ntr)
    (hNtc : 0 < Ntc) (hK : 0 < K) (hPr : 0 ≤ Pr) (hPc : 0 ≤ Pc) (δ θm : ℝ) :
    ∃ (P : Matrix (Fin Ntc) (Fin K) ℂ) (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ),
      IsSepFeasible Ntr Ntc K Pr Pc P Rx ∧
        sepProbingPower (ulaSteeringRadar Ntr δ θm) (ulaSteeringComm Ntr Ntc δ θm) Rx P =
          (Ntr : ℝ) * Pr + (Ntc : ℝ) * Pc := by
  refine ⟨ulaRankOnePrecoder hK Pc (ulaSteeringComm Ntr Ntc δ θm),
    ulaRankOneCov Pr (ulaSteeringRadar Ntr δ θm), ?_, ?_⟩
  · refine isSepFeasible_iff.mpr
      ⟨fun i ↦ ulaRankOneCov_diag (norm_ulaSteeringRadar_apply Ntr δ θm) i,
        ?_, posSemidef_ulaRankOneCov hPr _⟩
    exact (re_trace_ulaRankOnePrecoder hNtc hK hPc (norm_ulaSteeringComm_apply Ntr Ntc δ θm)).le
  · rw [sepProbingPower_def, sepRadarProbingPower_def, sepCommProbingPower_def,
      hermQuadForm_ulaRankOneCov hNtr Pr (norm_ulaSteeringRadar_apply Ntr δ θm),
      hermQuadForm_ulaRankOnePrecoder hNtc hK hPc (norm_ulaSteeringComm_apply Ntr Ntc δ θm)]

/-- Maximum ULA probing power characterization in the separated deployment via `IsGreatest`. -/
theorem sepProbingPower_isGreatest_ula {Ntr Ntc K : ℕ} {Pr Pc : ℝ} (hNtr : 0 < Ntr)
    (hNtc : 0 < Ntc) (hK : 0 < K) (hPr : 0 ≤ Pr) (hPc : 0 ≤ Pc) (δ θm : ℝ) :
    IsGreatest
      {p : ℝ | ∃ (P : Matrix (Fin Ntc) (Fin K) ℂ) (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ),
        IsSepFeasible Ntr Ntc K Pr Pc P Rx ∧
          p = sepProbingPower (ulaSteeringRadar Ntr δ θm)
            (ulaSteeringComm Ntr Ntc δ θm) Rx P}
      ((Ntr : ℝ) * Pr + (Ntc : ℝ) * Pc) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨P, Rx, hfeas, hpow⟩ := exists_sepProbingPower_eq_ula hNtr hNtc hK hPr hPc δ θm
    exact ⟨P, Rx, hfeas, hpow.symm⟩
  · rintro _ ⟨P, Rx, hfeas, rfl⟩
    exact sepProbingPower_le_ula hNtr δ θm hfeas

/-- Upper bound on FD probing power for any feasible `Rfd`:
`fdProbingPower a Rfd ≤ (∑ i, ‖a i‖²) * (Pt / 2)`. -/
theorem fdProbingPower_le {Nt : ℕ} {Pt : ℝ} (hNt : 0 < Nt) (a : Fin Nt → ℂ)
    {Rfd : Matrix (Fin Nt) (Fin Nt) ℂ} (hfeas : IsFDRadarFeasible Nt Pt Rfd) :
    fdProbingPower a Rfd ≤ (∑ i : Fin Nt, ‖a i‖ ^ 2) * (Pt / 2) := by
  rw [fdProbingPower_def, ← re_trace_eq_of_diag_eq hNt hfeas.1]
  exact hermQuadForm_posSemidef_le hfeas.2 a

/-- ULA specialization of the FD probing-power upper bound:
`fdProbingPower (ulaSteeringVec Nt δ θm) Rfd ≤ Nt * (Pt / 2)`. -/
theorem fdProbingPower_le_ula {Nt : ℕ} {Pt : ℝ} (hNt : 0 < Nt) (δ θm : ℝ)
    {Rfd : Matrix (Fin Nt) (Fin Nt) ℂ} (hfeas : IsFDRadarFeasible Nt Pt Rfd) :
    fdProbingPower (ulaSteeringVec Nt δ θm) Rfd ≤ (Nt : ℝ) * (Pt / 2) := by
  have h := fdProbingPower_le hNt (ulaSteeringVec Nt δ θm) hfeas
  rwa [sum_normSq_ulaSteeringVec] at h

/-- Exact attainment of the maximum ULA probing power `Nt * (Pt / 2)` in the FD baseline
whenever `0 < Nt` and `0 ≤ Pt`. -/
theorem exists_fdProbingPower_eq_ula {Nt : ℕ} {Pt : ℝ} (hNt : 0 < Nt) (hPt : 0 ≤ Pt)
    (δ θm : ℝ) :
    ∃ Rfd : Matrix (Fin Nt) (Fin Nt) ℂ,
      IsFDRadarFeasible Nt Pt Rfd ∧
        fdProbingPower (ulaSteeringVec Nt δ θm) Rfd = (Nt : ℝ) * (Pt / 2) := by
  refine ⟨ulaRankOneCov (Pt / 2) (ulaSteeringVec Nt δ θm), ?_, ?_⟩
  · exact ⟨fun i ↦ ulaRankOneCov_diag (norm_ulaSteeringVec_apply Nt δ θm) i,
      posSemidef_ulaRankOneCov (div_nonneg hPt (by norm_num)) _⟩
  · rw [fdProbingPower_def]
    exact hermQuadForm_ulaRankOneCov hNt (Pt / 2) (norm_ulaSteeringVec_apply Nt δ θm)

/-- Maximum ULA probing power characterization in the FD baseline via `IsGreatest`. -/
theorem fdProbingPower_isGreatest_ula {Nt : ℕ} {Pt : ℝ} (hNt : 0 < Nt) (hPt : 0 ≤ Pt)
    (δ θm : ℝ) :
    IsGreatest
      {p : ℝ | ∃ Rfd : Matrix (Fin Nt) (Fin Nt) ℂ,
        IsFDRadarFeasible Nt Pt Rfd ∧
          p = fdProbingPower (ulaSteeringVec Nt δ θm) Rfd}
      ((Nt : ℝ) * (Pt / 2)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Rfd, hfeas, hpow⟩ := exists_fdProbingPower_eq_ula hNt hPt δ θm
    exact ⟨Rfd, hfeas, hpow.symm⟩
  · rintro _ ⟨Rfd, hfeas, rfl⟩
    exact fdProbingPower_le_ula hNt δ θm hfeas

/-- Upper bound on TD probing power for any feasible `Rtd` and `α ≤ 1`:
`tdProbingPower α a Rtd ≤ (1 - α) * ((∑ i, ‖a i‖²) * Pt)`. -/
theorem tdProbingPower_le {Nt : ℕ} {Pt α : ℝ} (hNt : 0 < Nt) (hα : α ≤ 1) (a : Fin Nt → ℂ)
    {Rtd : Matrix (Fin Nt) (Fin Nt) ℂ} (hfeas : IsTDRadarFeasible Nt Pt Rtd) :
    tdProbingPower α a Rtd ≤ (1 - α) * ((∑ i : Fin Nt, ‖a i‖ ^ 2) * Pt) := by
  rw [tdProbingPower_def, ← re_trace_eq_of_diag_eq hNt hfeas.1]
  exact mul_le_mul_of_nonneg_left (hermQuadForm_posSemidef_le hfeas.2 a) (sub_nonneg.mpr hα)

/-- ULA specialization of the TD probing-power upper bound for `α ≤ 1`:
`tdProbingPower α (ulaSteeringVec Nt δ θm) Rtd ≤ (1 - α) * Nt * Pt`. -/
theorem tdProbingPower_le_ula {Nt : ℕ} {Pt α : ℝ} (hNt : 0 < Nt) (hα : α ≤ 1) (δ θm : ℝ)
    {Rtd : Matrix (Fin Nt) (Fin Nt) ℂ} (hfeas : IsTDRadarFeasible Nt Pt Rtd) :
    tdProbingPower α (ulaSteeringVec Nt δ θm) Rtd ≤ (1 - α) * (Nt : ℝ) * Pt := by
  have h := tdProbingPower_le hNt hα (ulaSteeringVec Nt δ θm) hfeas
  rw [sum_normSq_ulaSteeringVec] at h
  linarith

/-- Exact attainment of the maximum ULA probing power `(1 - α) * Nt * Pt` in the TD baseline
whenever `0 < Nt` and `0 ≤ Pt` (in particular for all `α ∈ [0, 1]`). -/
theorem exists_tdProbingPower_eq_ula {Nt : ℕ} {Pt : ℝ} (hNt : 0 < Nt) (hPt : 0 ≤ Pt)
    (α δ θm : ℝ) :
    ∃ Rtd : Matrix (Fin Nt) (Fin Nt) ℂ,
      IsTDRadarFeasible Nt Pt Rtd ∧
        tdProbingPower α (ulaSteeringVec Nt δ θm) Rtd = (1 - α) * (Nt : ℝ) * Pt := by
  refine ⟨ulaRankOneCov Pt (ulaSteeringVec Nt δ θm), ?_, ?_⟩
  · exact ⟨fun i ↦ ulaRankOneCov_diag (norm_ulaSteeringVec_apply Nt δ θm) i,
      posSemidef_ulaRankOneCov hPt _⟩
  · rw [tdProbingPower_def, hermQuadForm_ulaRankOneCov hNt Pt (norm_ulaSteeringVec_apply Nt δ θm)]
    ring

/-- Maximum ULA probing power characterization in the TD baseline for `α ∈ [0, 1]` via
`IsGreatest`. -/
theorem tdProbingPower_isGreatest_ula {Nt : ℕ} {Pt α : ℝ} (hNt : 0 < Nt) (hPt : 0 ≤ Pt)
    (hα : α ≤ 1) (δ θm : ℝ) :
    IsGreatest
      {p : ℝ | ∃ Rtd : Matrix (Fin Nt) (Fin Nt) ℂ,
        IsTDRadarFeasible Nt Pt Rtd ∧
          p = tdProbingPower α (ulaSteeringVec Nt δ θm) Rtd}
      ((1 - α) * (Nt : ℝ) * Pt) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Rtd, hfeas, hpow⟩ := exists_tdProbingPower_eq_ula hNt hPt α δ θm
    exact ⟨Rtd, hfeas, hpow.symm⟩
  · rintro _ ⟨Rtd, hfeas, rfl⟩
    exact tdProbingPower_le_ula hNt hα δ θm hfeas

/-- Upper bound on active radar-slot TD probing power for any feasible `Rtd`:
`tdSlotProbingPower a Rtd ≤ (∑ i, ‖a i‖²) * Pt`. -/
theorem tdSlotProbingPower_le {Nt : ℕ} {Pt : ℝ} (hNt : 0 < Nt) (a : Fin Nt → ℂ)
    {Rtd : Matrix (Fin Nt) (Fin Nt) ℂ} (hfeas : IsTDRadarFeasible Nt Pt Rtd) :
    tdSlotProbingPower a Rtd ≤ (∑ i : Fin Nt, ‖a i‖ ^ 2) * Pt := by
  rw [tdSlotProbingPower_def, ← re_trace_eq_of_diag_eq hNt hfeas.1]
  exact hermQuadForm_posSemidef_le hfeas.2 a

/-- ULA specialization of the active radar-slot TD probing-power upper bound:
`tdSlotProbingPower (ulaSteeringVec Nt δ θm) Rtd ≤ Nt * Pt`. -/
theorem tdSlotProbingPower_le_ula {Nt : ℕ} {Pt : ℝ} (hNt : 0 < Nt) (δ θm : ℝ)
    {Rtd : Matrix (Fin Nt) (Fin Nt) ℂ} (hfeas : IsTDRadarFeasible Nt Pt Rtd) :
    tdSlotProbingPower (ulaSteeringVec Nt δ θm) Rtd ≤ (Nt : ℝ) * Pt := by
  have h := tdSlotProbingPower_le hNt (ulaSteeringVec Nt δ θm) hfeas
  rwa [sum_normSq_ulaSteeringVec] at h

/-- Exact attainment of the maximum active radar-slot ULA probing power `Nt * Pt` in the TD
baseline whenever `0 < Nt` and `0 ≤ Pt`. -/
theorem exists_tdSlotProbingPower_eq_ula {Nt : ℕ} {Pt : ℝ} (hNt : 0 < Nt) (hPt : 0 ≤ Pt)
    (δ θm : ℝ) :
    ∃ Rtd : Matrix (Fin Nt) (Fin Nt) ℂ,
      IsTDRadarFeasible Nt Pt Rtd ∧
        tdSlotProbingPower (ulaSteeringVec Nt δ θm) Rtd = (Nt : ℝ) * Pt := by
  refine ⟨ulaRankOneCov Pt (ulaSteeringVec Nt δ θm), ?_, ?_⟩
  · exact ⟨fun i ↦ ulaRankOneCov_diag (norm_ulaSteeringVec_apply Nt δ θm) i,
      posSemidef_ulaRankOneCov hPt _⟩
  · rw [tdSlotProbingPower_def,
      hermQuadForm_ulaRankOneCov hNt Pt (norm_ulaSteeringVec_apply Nt δ θm)]

/-- Maximum active radar-slot ULA probing power characterization in the TD baseline via
`IsGreatest`. -/
theorem tdSlotProbingPower_isGreatest_ula {Nt : ℕ} {Pt : ℝ} (hNt : 0 < Nt) (hPt : 0 ≤ Pt)
    (δ θm : ℝ) :
    IsGreatest
      {p : ℝ | ∃ Rtd : Matrix (Fin Nt) (Fin Nt) ℂ,
        IsTDRadarFeasible Nt Pt Rtd ∧
          p = tdSlotProbingPower (ulaSteeringVec Nt δ θm) Rtd}
      ((Nt : ℝ) * Pt) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Rtd, hfeas, hpow⟩ := exists_tdSlotProbingPower_eq_ula hNt hPt δ θm
    exact ⟨Rtd, hfeas, hpow.symm⟩
  · rintro _ ⟨Rtd, hfeas, rfl⟩
    exact tdSlotProbingPower_le_ula hNt δ θm hfeas

/-- Under fair resource split (`Ntr = Ntc`, `Nt = Ntr + Ntc`, `Pr = Pc = Pt / 2`), the shared
deployment maximum ULA probing power `Nt * Pt` equals exactly `2` times (`3 dB` above) both the
separated and FD maximum ULA probing powers. -/
theorem shared_max_probingPower_eq_two_mul_sep {Nt Ntr Ntc K : ℕ} {Pt Pr Pc : ℝ}
    (δ θm : ℝ) (hNtr : 0 < Ntr) (hK : 0 < K) (hPt : 0 ≤ Pt)
    (hsplit : Ntr = Ntc) (hNt_eq : Nt = Ntr + Ntc) (hPr_eq : Pr = Pt / 2)
    (hPc_eq : Pc = Pt / 2) :
    sSup {p : ℝ | ∃ Pcheck : Matrix (Fin Nt) (Fin K) ℂ, IsSharedFeasible Nt K Pt Pcheck ∧
        p = sharedProbingPower (ulaSteeringVec Nt δ θm) Pcheck} =
      2 * sSup {p : ℝ | ∃ (P : Matrix (Fin Ntc) (Fin K) ℂ)
        (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ), IsSepFeasible Ntr Ntc K Pr Pc P Rx ∧
          p = sepProbingPower (ulaSteeringRadar Ntr δ θm)
            (ulaSteeringComm Ntr Ntc δ θm) Rx P} ∧
    sSup {p : ℝ | ∃ Pcheck : Matrix (Fin Nt) (Fin K) ℂ, IsSharedFeasible Nt K Pt Pcheck ∧
        p = sharedProbingPower (ulaSteeringVec Nt δ θm) Pcheck} =
      2 * sSup {p : ℝ | ∃ Rfd : Matrix (Fin Nt) (Fin Nt) ℂ, IsFDRadarFeasible Nt Pt Rfd ∧
        p = fdProbingPower (ulaSteeringVec Nt δ θm) Rfd} ∧
    (Nt : ℝ) * Pt = 2 * ((Ntr : ℝ) * Pr + (Ntc : ℝ) * Pc) ∧
    (Nt : ℝ) * Pt = 2 * ((Nt : ℝ) * (Pt / 2)) := by
  have hNtc : 0 < Ntc := hsplit ▸ hNtr
  have hNt : 0 < Nt := by omega
  have hPr : 0 ≤ Pr := by linarith
  have hPc : 0 ≤ Pc := by linarith
  have hs := (sharedProbingPower_isGreatest_ula hNt hK hPt δ θm).csSup_eq
  have hsep := (sepProbingPower_isGreatest_ula hNtr hNtc hK hPr hPc δ θm).csSup_eq
  have hfd := (fdProbingPower_isGreatest_ula hNt hPt δ θm).csSup_eq
  have halg1 : (Nt : ℝ) * Pt = 2 * ((Ntr : ℝ) * Pr + (Ntc : ℝ) * Pc) := by
    subst hsplit hNt_eq hPr_eq hPc_eq
    push_cast
    ring
  have halg2 : (Nt : ℝ) * Pt = 2 * ((Nt : ℝ) * (Pt / 2)) := by ring
  refine ⟨?_, ?_, halg1, halg2⟩
  · rw [hs, hsep, halg1]
  · rw [hs, hfd, halg2]

end ProbingPowerBounds

end Papers.arxiv_2101_11957

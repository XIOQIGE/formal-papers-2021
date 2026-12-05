module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyang Pang, Kang Huang, Daniel E.
   Quevedo, Branka Vucetic, Yonghui Li, Wanchun Liu, "Deep Reinforcement Learning for Wireless
   Scheduling in Distributed Networked Control", arXiv:2109.12562 (v5),
   https://arxiv.org/abs/2109.12562. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_12562.ActionSpace
public import Papers.arxiv_2109_12562.ClosedLoop
public import Papers.arxiv_2109_12562.CostAlgebra
public import Papers.arxiv_2109_12562.CostExpansions
public import Papers.arxiv_2109_12562.CostProposition
public import Papers.arxiv_2109_12562.MdpCoupling
public import Papers.arxiv_2109_12562.MdpDefs
public import Papers.arxiv_2109_12562.MdpLaw
public import Papers.arxiv_2109_12562.MdpOpenLoop
public import Papers.arxiv_2109_12562.MdpWarmup
public import Papers.arxiv_2109_12562.PlantDefs
public import Papers.arxiv_2109_12562.ReducedMdp
public import Papers.arxiv_2109_12562.StabilityDefs
public import Papers.arxiv_2109_12562.StabilityNecessity
public import Papers.arxiv_2109_12562.StabilitySufficiencyMain

import PaperLib.Optimization.Control.Controllability.Basic
import Mathlib.Analysis.Matrix.PosDef

/-!
# Joint Non-Vacuity Witness on a Heterogeneous Multi-Plant, Multi-Frequency WNCS

Constructs a concrete heterogeneous 2-plant, 2-frequency network `nonvacNet` combining
`nonvacTwoPlant` ($n = 2, v = 2$, invertible non-diagonal $\mathbf{A}_0 = !![1, 1; 0, 1]$,
$\mathbf{Q}_0^w \neq \mathbf{Q}_0^v$, $\rho(\mathbf{A}_0) = 1$) with `nonvacScalarPlant`
($n = 1, v = 1$, invertible $\mathbf{A}_1 = 2\mathbf{I}$, $\rho(\mathbf{A}_1) = 2$), spatially
diverse link probabilities, and positive-definite cost weights `nonvacSx`, `nonvacSu`, jointly
verifying:

1. Spatially diverse stabilizability index `stabilityIndex nonvacNet < 1` and Theorem 1(a)
   mean-square stabilization (`stabilizability_sufficient`), alongside nonsingular $v$-step
   controllability (`LinearPlant.reachableSubmoduleUpTo_eq_top`) and exact action counts.
2. Propositions 1 and 2 (`proposition_one_repaired`, `proposition_two_repaired`) on `v = 2`
   `nonvacTwoPlant` at a positive-probability warm-up state `ext₀` (`exists_warmup_of_pos_probs`).
3. Post-warm-up ETDC / MDP equivalence (`wncsEtdc_cond_eq_mdpDiscountedCost`), truncated full and
   reduced-action Bellman fixed points (`truncMdp_*`, `truncReducedMdp_*`), finite-horizon
   agreement, truncation error bound (`abs_truncMdpDiscountedCost_sub_le`), and value dominance
   (`truncMdp_optimalValue_le_truncReducedMdp`).
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal MatrixOrder Topology

namespace Papers.arxiv_2109_12562

/-! ### Concrete heterogeneous 2-plant, 2-frequency WNCS witness -/

section NonVacuityWitness

/-- Invertible non-diagonal 2-step deadbeat plant with $A = !![1, 1; 0, 1]$, $B = !![0; 1]$,
$K = !![-1, -2]$, $v = 2$, $Q_w = \mathrm{diag}(1, 2) \neq Q_v = I$, and $\rho(A) = 1$. -/
noncomputable def nonvacTwoPlant : LinearPlant where
  n := 2
  m := 1
  p := 2
  hn := two_pos
  hm := one_pos
  hp := two_pos
  A := !![1, 1; 0, 1]
  B := !![0; 1]
  C := 1
  Qw := Matrix.diagonal ![1, 2]
  Qv := 1
  v := 2
  hv := two_pos
  Ktilde := !![-1, -2]
  hQw := (Matrix.PosDef.diagonal fun j ↦ by fin_cases j <;> norm_num).posSemidef
  hQv := Matrix.PosDef.one
  hDeadbeat := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply] <;> norm_num
  hObs := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx; simpa using hx 0
  hCtrlW := by
    rw [Matrix.isControllable_iff, eq_top_iff]; intro x _
    let u : Fin 2 → ℝ := ![x 0, (1 / 2 : ℝ) * x 1]
    have hmul : (!![(1 : ℝ), 1; 0, 1] ^ 0 * Matrix.diagonal ![1, 2]) *ᵥ u = x := by
      ext i; fin_cases i <;> simp [u, Matrix.mulVec, dotProduct]
    rw [← hmul]
    exact Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ 0 u

/-- Invertible scalar deadbeat plant with $A = 2$, $K = -2$, $v = 1$, and $\rho(A) = 2$. -/
noncomputable def nonvacScalarPlant : LinearPlant where
  n := 1
  m := 1
  p := 1
  hn := one_pos
  hm := one_pos
  hp := one_pos
  A := (2 : ℝ) • 1
  B := 1
  C := 1
  Qw := 1
  Qv := 1
  v := 1
  hv := one_pos
  Ktilde := (-2 : ℝ) • 1
  hQw := Matrix.PosDef.one.posSemidef
  hQv := Matrix.PosDef.one
  hDeadbeat := by simp
  hObs := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx; simpa using hx 0
  hCtrlW := by
    rw [Matrix.isControllable_iff, eq_top_iff]; intro x _
    simpa using Matrix.pow_mul_mulVec_mem_reachableSubmodule
      ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 0 x

private noncomputable def nonvacXiS (m i : Fin 2) : ℝ :=
  match m.1, i.1 with
  | 0, 0 => 1 / 2
  | 0, _ => 1 / 2
  | _, 0 => 1 / 3
  | _, _ => 9 / 10

private noncomputable def nonvacXiC (m i : Fin 2) : ℝ :=
  match m.1, i.1 with
  | 0, 0 => 2 / 3
  | 0, _ => 3 / 5
  | _, 0 => 1 / 4
  | _, _ => 4 / 5

/-- Concrete heterogeneous 2-plant, 2-frequency WNCS pairing `nonvacTwoPlant` ($n = 2, v = 2$)
with `nonvacScalarPlant` ($n = 1, v = 1$). -/
noncomputable def nonvacNet : WncsNetwork where
  N := 2
  M := 2
  hN := two_pos
  hM := two_pos
  hMN := by omega
  plants i := match i.1 with | 0 => nonvacTwoPlant | _ => nonvacScalarPlant
  xiS := nonvacXiS
  xiC := nonvacXiC
  hxiS m i := by fin_cases m <;> fin_cases i <;> simp [nonvacXiS] <;> norm_num
  hxiC m i := by fin_cases m <;> fin_cases i <;> simp [nonvacXiC] <;> norm_num

/-- Positive-definite state cost weights for `nonvacNet`. -/
noncomputable def nonvacSx :
    ∀ i : Fin nonvacNet.N, Matrix (Fin (nonvacNet.plants i).n) (Fin (nonvacNet.plants i).n) ℝ :=
  fun i ↦ Matrix.diagonal fun j ↦ (i : ℝ) + (j : ℝ) + 1

/-- Positive-definite control cost weights for `nonvacNet`. -/
noncomputable def nonvacSu :
    ∀ i : Fin nonvacNet.N, Matrix (Fin (nonvacNet.plants i).m) (Fin (nonvacNet.plants i).m) ℝ :=
  fun i ↦ Matrix.diagonal fun j ↦ (1 / 2 : ℝ) * ((i : ℝ) + (j : ℝ) + 1)

lemma posDef_nonvacSx (i : Fin nonvacNet.N) : (nonvacSx i).PosDef :=
  Matrix.PosDef.diagonal fun j ↦ by positivity

lemma posDef_nonvacSu (i : Fin nonvacNet.N) : (nonvacSu i).PosDef :=
  Matrix.PosDef.diagonal fun j ↦ by positivity

/-- Spectral radius of `nonvacTwoPlant`: $\rho(\mathbf{A}_0) = 1$. -/
theorem plantSpectralRadius_nonvacTwoPlant : plantSpectralRadius nonvacTwoPlant = 1 := by
  have hspec : matSpectralRadius (!![(1 : ℝ), 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 1; 0, 1]
    obtain ⟨μ, v, hv, hnorm, heig⟩ := exists_left_eigenvector_norm_eq_matSpectralRadius A₂
    have htr : (A₂.map Complex.ofRealHom)ᵀ = !![(1 : ℂ), 0; 1, 1] := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [A₂]
    rw [htr] at heig
    have h0' : v 0 = μ * v 0 := by
      simpa [A₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun heig 0
    have h1' : v 0 + v 1 = μ * v 1 := by
      simpa [A₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun heig 1
    have hμ1 : μ = 1 := by
      by_cases hv0 : v 0 = 0
      · have hv1 : v 1 ≠ 0 := fun h ↦ hv (funext fun j ↦ by fin_cases j <;> assumption)
        rw [hv0, zero_add] at h1'
        exact (mul_eq_right₀ hv1).mp h1'.symm
      · exact (mul_eq_right₀ hv0).mp h0'.symm
    rw [← hnorm, hμ1, norm_one]
  simpa [plantSpectralRadius_apply, nonvacTwoPlant] using hspec

private lemma matSpectralRadius_one_of_eq {n : ℕ} (inst : Fintype (Fin n)) (hn : n = 1) :
    @matSpectralRadius (Fin n) inst 1 = 1 := by
  subst hn
  have hO : ((1 : Matrix (Fin 1) (Fin 1) ℝ).map Complex.ofRealHom)ᵀ =
      (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    simp [Matrix.map_one, Matrix.transpose_one]
  obtain ⟨μ, v, hv, hμ, heig⟩ :=
    exists_left_eigenvector_norm_eq_matSpectralRadius (1 : Matrix (Fin 1) (Fin 1) ℝ)
  rw [hO, one_mulVec] at heig
  obtain ⟨j, hj⟩ : ∃ j : Fin 1, v j ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  have hμ1 : μ = 1 := by
    have hcon := congrFun heig j; rw [Pi.smul_apply, smul_eq_mul] at hcon
    exact (mul_eq_right₀ hj).mp hcon.symm
  have hbase : matSpectralRadius (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    rw [← hμ, hμ1, norm_one]
  convert hbase

/-- Spectral radius of `nonvacScalarPlant`: $\rho(\mathbf{A}_1) = 2$. -/
theorem plantSpectralRadius_nonvacScalarPlant : plantSpectralRadius nonvacScalarPlant = 2 := by
  rw [plantSpectralRadius_apply]
  have hA : nonvacScalarPlant.A =
      (2 : ℝ) • (1 : Matrix (Fin nonvacScalarPlant.n) (Fin nonvacScalarPlant.n) ℝ) := rfl
  rw [hA, matSpectralRadius_smul,
    matSpectralRadius_one_of_eq _ (rfl : nonvacScalarPlant.n = 1), mul_one]
  norm_num

/-- `nonvacNet` fails `HasNoSpatialDiversity`, witnessing genuine heterogeneous channels. -/
theorem nonvacNet_not_noSpatialDiversity : ¬ HasNoSpatialDiversity nonvacNet := by
  intro h
  rw [hasNoSpatialDiversity_iff_xiS] at h
  have h0 := (h ⟨0, nonvacNet.hM⟩ ⟨0, nonvacNet.hN⟩).2
  dsimp only [nonvacNet, nonvacXiS, nonvacXiC] at h0
  norm_num at h0

/-- Stabilizability index of `nonvacNet` satisfies `stabilityIndex nonvacNet < 1`. -/
theorem nonvacNet_stabilityIndex_lt_one : stabilityIndex nonvacNet < 1 := by
  have hN2 : nonvacNet.N = 2 := rfl
  have hM2 : nonvacNet.M = 2 := rfl
  let i0 : Fin nonvacNet.N := ⟨0, by omega⟩
  let i1 : Fin nonvacNet.N := ⟨1, by omega⟩
  let m0 : Fin nonvacNet.M := ⟨0, by omega⟩
  let m1 : Fin nonvacNet.M := ⟨1, by omega⟩
  have hρ0 : plantSpectralRadius (nonvacNet.plants i0) = 1 := plantSpectralRadius_nonvacTwoPlant
  have hρ1 : plantSpectralRadius (nonvacNet.plants i1) = 2 := plantSpectralRadius_nonvacScalarPlant
  have hunst : unstablePlants nonvacNet = Finset.univ := by
    ext i
    simp only [mem_unstablePlants, Finset.mem_univ, iff_true]
    rcases i with ⟨k, hk⟩
    have hk2 : k < 2 := hN2 ▸ hk
    interval_cases k
    · change 1 ≤ plantSpectralRadius (nonvacNet.plants i0); rw [hρ0]
    · change 1 ≤ plantSpectralRadius (nonvacNet.plants i1); rw [hρ1]; norm_num
  let F : Fin nonvacNet.M → Finset (Fin nonvacNet.N) :=
    fun m ↦ if (m : ℕ) = 0 then {i0} else {i1}
  have hF0 : F m0 = {i0} := rfl
  have hF1 : F m1 = {i1} := rfl
  have hF : IsUnstablePartition nonvacNet F := by
    rw [isUnstablePartition_iff]
    refine ⟨fun a b hab ↦ ?_, ?_⟩
    · rcases a with ⟨ka, hka⟩; rcases b with ⟨kb, hkb⟩
      have hka2 : ka < 2 := hM2 ▸ hka; have hkb2 : kb < 2 := hM2 ▸ hkb
      interval_cases ka <;> interval_cases kb
      · exact (hab rfl).elim
      · simp [F, i0, i1, Fin.ext_iff]
      · simp [F, i0, i1, Fin.ext_iff]
      · exact (hab rfl).elim
    · rw [hunst]
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      rcases i with ⟨k, hk⟩
      have hk2 : k < 2 := hN2 ▸ hk
      interval_cases k
      · exact ⟨m0, by simp [hF0, i0]⟩
      · exact ⟨m1, by simp [hF1, i1]⟩
  refine (stabilityIndex_le_partitionKappa hF).trans_lt ?_
  rw [partitionKappa_lt_iff zero_lt_one]
  intro m hm
  rcases m with ⟨km, hkm⟩
  have hkm2 : km < 2 := hM2 ▸ hkm
  interval_cases km
  · have hFm : F ⟨0, hkm⟩ = {i0} := hF0
    have hr : blockRhoMax nonvacNet (F ⟨0, hkm⟩) ≤ 1 := by
      rw [blockRhoMax_apply, dite_eq_left ⟨i0, by simp [hFm]⟩]
      refine Finset.sup'_le _ _ fun j hj ↦ ?_
      rw [hFm, Finset.mem_singleton] at hj; subst hj; rw [hρ0]; norm_num
    have hx : blockXiBarMax nonvacNet ⟨0, hkm⟩ (F ⟨0, hkm⟩) ≤ 1 / 2 := by
      rw [blockXiBarMax_apply, dite_eq_left ⟨i0, by simp [hFm]⟩]
      refine Finset.sup'_le _ _ fun j hj ↦ ?_
      rw [hFm, Finset.mem_singleton] at hj; subst hj
      rw [WncsNetwork.xiSBar_apply, WncsNetwork.xiCBar_apply]
      dsimp [nonvacNet, nonvacXiS, nonvacXiC, i0]; norm_num
    nlinarith [blockRhoMax_nonneg nonvacNet (F ⟨0, hkm⟩),
      blockXiBarMax_nonneg nonvacNet ⟨0, hkm⟩ (F ⟨0, hkm⟩)]
  · have hFm : F ⟨1, hkm⟩ = {i1} := hF1
    have hr : blockRhoMax nonvacNet (F ⟨1, hkm⟩) ≤ 4 := by
      rw [blockRhoMax_apply, dite_eq_left ⟨i1, by simp [hFm]⟩]
      refine Finset.sup'_le _ _ fun j hj ↦ ?_
      rw [hFm, Finset.mem_singleton] at hj; subst hj; rw [hρ1]; norm_num
    have hx : blockXiBarMax nonvacNet ⟨1, hkm⟩ (F ⟨1, hkm⟩) ≤ 1 / 5 := by
      rw [blockXiBarMax_apply, dite_eq_left ⟨i1, by simp [hFm]⟩]
      refine Finset.sup'_le _ _ fun j hj ↦ ?_
      rw [hFm, Finset.mem_singleton] at hj; subst hj
      rw [WncsNetwork.xiSBar_apply, WncsNetwork.xiCBar_apply]
      dsimp [nonvacNet, nonvacXiS, nonvacXiC, i1]; norm_num
    nlinarith [blockRhoMax_nonneg nonvacNet (F ⟨1, hkm⟩),
      blockXiBarMax_nonneg nonvacNet ⟨1, hkm⟩ (F ⟨1, hkm⟩)]

private lemma nonvacNet_pos_probs :
    ∀ i : Fin nonvacNet.N,
      (∃ m : Fin nonvacNet.M, 0 < nonvacNet.xiS m i) ∧
        (∃ m : Fin nonvacNet.M, 0 < nonvacNet.xiC m i) := fun i ↦ by
  have hN2 : nonvacNet.N = 2 := rfl
  refine ⟨⟨⟨0, nonvacNet.hM⟩, ?_⟩, ⟨⟨0, nonvacNet.hM⟩, ?_⟩⟩ <;>
    · rcases i with ⟨k, hk⟩
      have hk2 : k < 2 := hN2 ▸ hk
      interval_cases k <;> simp [nonvacNet, nonvacXiS, nonvacXiC]

private lemma nonvacTwoPlant_isUnit_A :
    IsUnit (nonvacNet.plants ⟨0, nonvacNet.hN⟩).A := by
  change IsUnit (!![(1 : ℝ), 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)
  have hdet : (!![(1 : ℝ), 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by
    rw [Matrix.det_fin_two_of]; norm_num
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet)

private noncomputable def matEntrySum {d1 d2 : ℕ} (X : Matrix (Fin d1) (Fin d2) ℝ) : ℝ :=
  ∑ a : Fin d1, ∑ b : Fin d2, |X a b|

private lemma matEntrySum_nonneg {d1 d2 : ℕ} (X : Matrix (Fin d1) (Fin d2) ℝ) :
    0 ≤ matEntrySum X :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma abs_apply_le_matEntrySum {d1 d2 : ℕ} (X : Matrix (Fin d1) (Fin d2) ℝ)
    (a : Fin d1) (b : Fin d2) : |X a b| ≤ matEntrySum X :=
  (Finset.single_le_sum (fun b' _ ↦ abs_nonneg (X a b')) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ abs_nonneg (X a' b'))
      (Finset.mem_univ a))

private lemma abs_mul_apply_le {d1 d2 d3 : ℕ} {X : Matrix (Fin d1) (Fin d2) ℝ}
    {Y : Matrix (Fin d2) (Fin d3) ℝ} {B1 B2 : ℝ} (hB1 : 0 ≤ B1) (_hB2 : 0 ≤ B2)
    (hX : ∀ a c, |X a c| ≤ B1) (hY : ∀ c b, |Y c b| ≤ B2) (a : Fin d1) (b : Fin d3) :
    |(X * Y) a b| ≤ (d2 : ℝ) * (B1 * B2) := by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ c : Fin d2, |X a c * Y c b|
      = ∑ c : Fin d2, |X a c| * |Y c b| := Finset.sum_congr rfl fun c _ ↦ abs_mul _ _
    _ ≤ ∑ _c : Fin d2, B1 * B2 :=
        Finset.sum_le_sum fun c _ ↦ mul_le_mul (hX a c) (hY c b) (abs_nonneg _) hB1
    _ = (d2 : ℝ) * (B1 * B2) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

private lemma abs_triple_mul_apply_le {d1 d2 d3 d4 : ℕ} {X : Matrix (Fin d1) (Fin d2) ℝ}
    {M : Matrix (Fin d2) (Fin d3) ℝ} {Y : Matrix (Fin d3) (Fin d4) ℝ} {B1 Bm B2 : ℝ}
    (hB1 : 0 ≤ B1) (hBm : 0 ≤ Bm) (hB2 : 0 ≤ B2)
    (hX : ∀ a c, |X a c| ≤ B1) (hM : ∀ c e, |M c e| ≤ Bm) (hY : ∀ e b, |Y e b| ≤ B2)
    (a : Fin d1) (b : Fin d4) :
    |(X * M * Y) a b| ≤ (d2 : ℝ) * (d3 : ℝ) * (B1 * Bm * B2) := by
  have hXM : ∀ a e, |(X * M) a e| ≤ (d2 : ℝ) * (B1 * Bm) :=
    abs_mul_apply_le hB1 hBm hX hM
  have h := abs_mul_apply_le (mul_nonneg (Nat.cast_nonneg d2) (mul_nonneg hB1 hBm)) hB2 hXM hY a b
  exact h.trans_eq (by ring)

private lemma abs_trace_le {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ} {B : ℝ}
    (hX : ∀ a b, |X a b| ≤ B) : |X.trace| ≤ (d : ℝ) * B := by
  rw [Matrix.trace]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a : Fin d, |X a a|
      ≤ ∑ _a : Fin d, B := Finset.sum_le_sum fun a _ ↦ hX a a
    _ = (d : ℝ) * B := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

private lemma exists_entry_bound_of_isSchurStable {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSchurStable) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (k : ℕ) (a b : Fin d), |(A ^ k) a b| ≤ C := by
  have hlim : Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0) :=
    Matrix.isSchurStable_iff.mp hA
  have hent : ∀ a b : Fin d, ∃ Cab : ℝ, 0 ≤ Cab ∧ ∀ k : ℕ, |(A ^ k) a b| ≤ Cab := fun a b ↦ by
    have hkab : Tendsto (fun k : ℕ ↦ (A ^ k) a b) atTop (𝓝 0) :=
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim a) b
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hkab 1 zero_lt_one
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, |(A ^ k) a b| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    refine ⟨(∑ k ∈ Finset.range N, |(A ^ k) a b|) + 1, by linarith, fun k ↦ ?_⟩
    by_cases hk : k < N
    · exact (Finset.single_le_sum (fun j _ ↦ abs_nonneg ((A ^ j) a b))
        (Finset.mem_range.mpr hk)).trans (by linarith)
    · have hlt := hN k (not_lt.mp hk)
      rw [Real.dist_eq, sub_zero] at hlt
      exact hlt.le.trans (by linarith)
  choose Cab hCab_nn hCab using hent
  have hsum_nn : 0 ≤ ∑ a : Fin d, ∑ b : Fin d, Cab a b :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hCab_nn a b
  refine ⟨(∑ a : Fin d, ∑ b : Fin d, Cab a b) + 1, by linarith, fun k a b ↦ ?_⟩
  exact (hCab a b k).trans <|
    (Finset.single_le_sum (fun b' _ ↦ hCab_nn a b') (Finset.mem_univ b)).trans <|
    (Finset.single_le_sum (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ hCab_nn a' b')
      (Finset.mem_univ a)).trans (by linarith)

private lemma exists_poly_le_exp (k : ℕ) {r : ℝ} (hr : 1 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ((m : ℝ) + 1) ^ k ≤ C * r ^ m := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hinv_nn : 0 ≤ r⁻¹ := inv_nonneg.mpr hr_pos.le
  have hinv_lt : ‖r⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg hinv_nn]
    exact inv_lt_one_of_one_lt₀ hr
  have hlim : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ k * (r⁻¹) ^ m) atTop (𝓝 0) :=
    (summable_pow_mul_geometric_of_norm_lt_one k hinv_lt).tendsto_atTop_zero
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  have hsum_nn : 0 ≤ ∑ m ∈ Finset.range N, |(m : ℝ) ^ k * (r⁻¹) ^ m| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let C₀ : ℝ := (∑ m ∈ Finset.range N, |(m : ℝ) ^ k * (r⁻¹) ^ m|) + 1
  have hC₀_ge : 1 ≤ C₀ := by change 1 ≤ _ + 1; linarith
  have hC₀ : ∀ m : ℕ, (m : ℝ) ^ k * (r⁻¹) ^ m ≤ C₀ := fun m ↦ by
    by_cases hm : m < N
    · have hle : |(m : ℝ) ^ k * (r⁻¹) ^ m| ≤ ∑ j ∈ Finset.range N, |(j : ℝ) ^ k * (r⁻¹) ^ j| :=
        Finset.single_le_sum (f := fun j : ℕ ↦ |(j : ℝ) ^ k * (r⁻¹) ^ j|)
          (fun j _ ↦ abs_nonneg ((j : ℝ) ^ k * (r⁻¹) ^ j)) (Finset.mem_range.mpr hm)
      calc (m : ℝ) ^ k * (r⁻¹) ^ m ≤ |(m : ℝ) ^ k * (r⁻¹) ^ m| := le_abs_self _
        _ ≤ ∑ j ∈ Finset.range N, |(j : ℝ) ^ k * (r⁻¹) ^ j| := hle
        _ ≤ C₀ := by change _ ≤ _ + 1; linarith
    · have hlt := hN m (not_lt.mp hm)
      rw [Real.dist_eq, sub_zero] at hlt
      exact (le_abs_self _).trans <| hlt.le.trans hC₀_ge
  refine ⟨C₀ * r, mul_nonneg (zero_le_one.trans hC₀_ge) hr_pos.le, fun m ↦ ?_⟩
  have h1 := hC₀ (m + 1)
  have hpow_pos : 0 < r ^ (m + 1) := pow_pos hr_pos (m + 1)
  have hmul := mul_le_mul_of_nonneg_right h1 hpow_pos.le
  have hid : (r⁻¹) ^ (m + 1) * r ^ (m + 1) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hr_pos.ne', one_pow]
  calc ((m : ℝ) + 1) ^ k
      = (((m + 1 : ℕ) : ℝ) ^ k * (r⁻¹) ^ (m + 1)) * r ^ (m + 1) := by
          push_cast; rw [mul_assoc, hid, mul_one]
    _ ≤ C₀ * r ^ (m + 1) := hmul
    _ = (C₀ * r) * r ^ m := by rw [pow_succ']; ring

private lemma tauAt_le_of_forall_le {v M : ℕ} {s : AoiState v} (h : ∀ j, s.tau j ≤ M)
    (m : ℕ) : s.tauAt m ≤ M := by
  rw [AoiState.tauAt_def]
  split_ifs with hm
  · exact h ⟨m, hm⟩
  · exact Nat.zero_le M

private lemma etaAt_le_of_forall_le {v M : ℕ} {s : AoiState v} (h : ∀ j, s.eta j ≤ M)
    (m : ℕ) : s.etaAt m ≤ M := by
  rw [AoiState.etaAt_def]
  split_ifs with hm
  · exact h ⟨m, hm⟩
  · exact Nat.zero_le M

private lemma etaSum_le_of_forall_le {v M : ℕ} {s : AoiState v} (h : ∀ j, s.eta j ≤ M)
    (a b : ℕ) : etaSum s a b ≤ (b - a) * M := by
  rw [etaSum_def]
  calc ∑ m ∈ Finset.Ico a b, s.etaAt m
      ≤ ∑ _m ∈ Finset.Ico a b, M := Finset.sum_le_sum fun m _ ↦ etaAt_le_of_forall_le h m
    _ = (b - a) * M := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]

private lemma deltaIdx_le_of_forall_le {v M : ℕ} {s : AoiState v}
    (ht : ∀ j, s.tau j ≤ M) (he : ∀ j, s.eta j ≤ M) (a b : ℕ) :
    deltaIdx s a b ≤ (b - a + 1) * M := by
  rw [deltaIdx_def]
  have h1 := etaSum_le_of_forall_le he a b
  have h2 := tauAt_le_of_forall_le ht b
  calc etaSum s a b + s.tauAt b - s.tauAt a
      ≤ etaSum s a b + s.tauAt b := Nat.sub_le _ _
    _ ≤ (b - a) * M + M := add_le_add h1 h2
    _ = (b - a + 1) * M := by ring

private lemma nonvacTwoPlant_A_pow_abs_le (k : ℕ) (a b : Fin nonvacTwoPlant.n) :
    |(nonvacTwoPlant.A ^ k) a b| ≤ (k : ℝ) + 1 := by
  have hpow : (!![(1 : ℝ), 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) ^ k =
      !![1, (k : ℝ); 0, 1] := by
    induction k with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      rw [pow_succ, ih]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
  have hbd : ∀ i j : Fin 2,
      |(!![(1 : ℝ), (k : ℝ); 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ (k : ℝ) + 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp
    linarith [Nat.cast_nonneg (α := ℝ) k]
  change |((!![(1 : ℝ), 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) ^ k) ⟨a.1, a.2⟩ ⟨b.1, b.2⟩| ≤
    (k : ℝ) + 1
  rw [hpow]
  exact hbd ⟨a.1, a.2⟩ ⟨b.1, b.2⟩

private lemma nonvacTwoPlant_phi_pow_abs_le (k : ℕ) (a b : Fin nonvacTwoPlant.n) :
    |(nonvacTwoPlant.phi ^ k) a b| ≤ 1 := by
  have hphi : nonvacTwoPlant.phi = !![(1 : ℝ), 1; -1, -1] := by
    have hmat : (!![(1 : ℝ), 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) +
        (!![(0 : ℝ); 1] : Matrix (Fin 2) (Fin 1) ℝ) *
          (!![(-1 : ℝ), -2] : Matrix (Fin 1) (Fin 2) ℝ) = !![(1 : ℝ), 1; -1, -1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
    rw [LinearPlant.phi_def]
    exact hmat
  rcases k with _ | _ | k
  · rw [pow_zero]; by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  · rw [pow_one, hphi]
    have hbd : ∀ i j : Fin 2,
        |(!![(1 : ℝ), 1; -1, -1] : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 1 := by
      intro i j; fin_cases i <;> fin_cases j <;> norm_num
    exact hbd ⟨a.1, a.2⟩ ⟨b.1, b.2⟩
  · rw [nonvacTwoPlant.phi_pow_eq_zero_of_le (by change 2 ≤ k + 2; omega)]
    simp

private lemma exists_matBounds (P : LinearPlant)
    (Sx : Matrix (Fin P.n) (Fin P.n) ℝ) (Su : Matrix (Fin P.m) (Fin P.m) ℝ) :
    ∃ Qm : ℝ, 1 ≤ Qm ∧
      (∀ a b, |P.Qw a b| ≤ Qm) ∧
      (∀ a b, |P.Qv a b| ≤ Qm) ∧
      (∀ a b, |P.steadyErrCov a b| ≤ Qm) ∧
      (∀ a b, |P.steadyGain a b| ≤ Qm) ∧
      (∀ a b, |((1 : Matrix (Fin P.n) (Fin P.n) ℝ) - P.steadyGain * P.C) a b| ≤ Qm) ∧
      (∀ a b, |Sx a b| ≤ Qm) ∧
      (∀ a b, |Su a b| ≤ Qm) ∧
      (∀ a b, |P.Ktilde a b| ≤ Qm) := by
  let IKC : Matrix (Fin P.n) (Fin P.n) ℝ :=
    (1 : Matrix (Fin P.n) (Fin P.n) ℝ) - P.steadyGain * P.C
  let Qm : ℝ := matEntrySum P.Qw + matEntrySum P.Qv + matEntrySum P.steadyErrCov +
    matEntrySum P.steadyGain + matEntrySum IKC +
    matEntrySum Sx + matEntrySum Su + matEntrySum P.Ktilde + 1
  have hn1 := matEntrySum_nonneg P.Qw
  have hn2 := matEntrySum_nonneg P.Qv
  have hn3 := matEntrySum_nonneg P.steadyErrCov
  have hn4 := matEntrySum_nonneg P.steadyGain
  have hn5 := matEntrySum_nonneg IKC
  have hn6 := matEntrySum_nonneg Sx
  have hn7 := matEntrySum_nonneg Su
  have hn8 := matEntrySum_nonneg P.Ktilde
  refine ⟨Qm, by dsimp only [Qm]; linarith,
    fun a b ↦ (abs_apply_le_matEntrySum P.Qw a b).trans (by dsimp only [Qm]; linarith),
    fun a b ↦ (abs_apply_le_matEntrySum P.Qv a b).trans (by dsimp only [Qm]; linarith),
    fun a b ↦ (abs_apply_le_matEntrySum P.steadyErrCov a b).trans (by dsimp only [Qm]; linarith),
    fun a b ↦ (abs_apply_le_matEntrySum P.steadyGain a b).trans (by dsimp only [Qm]; linarith),
    fun a b ↦ (abs_apply_le_matEntrySum IKC a b).trans (by dsimp only [Qm]; linarith),
    fun a b ↦ (abs_apply_le_matEntrySum Sx a b).trans (by dsimp only [Qm]; linarith),
    fun a b ↦ (abs_apply_le_matEntrySum Su a b).trans (by dsimp only [Qm]; linarith),
    fun a b ↦ (abs_apply_le_matEntrySum P.Ktilde a b).trans (by dsimp only [Qm]; linarith)⟩

private lemma exists_vConsts (dn dp dv Cz Qm : ℝ)
    (hdn1 : 1 ≤ dn) (hdp1 : 1 ≤ dp) (hdv1 : 1 ≤ dv) (hCz1 : 1 ≤ Cz) (hQm1 : 1 ≤ Qm) :
    ∃ dmx Cmat Cquad Cv : ℝ,
      dn ≤ dmx ∧ dp ≤ dmx ∧ 0 ≤ dmx ∧
      1 ≤ Cmat ∧ 0 ≤ Cmat ∧
      2 * dv * dn ^ 3 * Cz ≤ Cmat ∧
      dn + 2 * dv * dn ^ 4 * Cz * Qm ≤ Cmat ∧
      2 * dv * dn ^ 4 * Cz * Qm ≤ Cmat ∧
      2 * dv * dn ^ 3 * Cz + dn * Cz ≤ Cmat ∧
      dn + 2 * dv * dn ^ 4 * Cz * Qm + dn ^ 2 * Cz * Qm ≤ Cmat ∧
      dn ^ 2 * Cz * Qm + 2 * dv * dn ^ 4 * Cz * Qm ≤ Cmat ∧
      1 + dn ^ 2 * Cz * Qm ≤ Cmat ∧
      dn ^ 2 * Cz * Qm ≤ Cmat ∧
      0 ≤ Cquad ∧
      dmx ^ 2 * Cmat ^ 2 * Qm = Cquad ∧
      0 ≤ Cv ∧
      (5 + 4 * dv) * Cquad = Cv := by
  have hdn_nn : 0 ≤ dn := zero_le_one.trans hdn1
  have hdp_nn : 0 ≤ dp := zero_le_one.trans hdp1
  have hdv_nn : 0 ≤ dv := zero_le_one.trans hdv1
  have hCz_nn : 0 ≤ Cz := zero_le_one.trans hCz1
  have hQm_nn : 0 ≤ Qm := zero_le_one.trans hQm1
  let dmx : ℝ := max dn dp
  have hdmx_nn : 0 ≤ dmx := hdn_nn.trans (le_max_left _ _)
  let Cmat : ℝ := 1 + dn + dn ^ 2 * Cz * Qm + 2 * dv * dn ^ 4 * Cz * Qm
  have h4 : 0 ≤ dn ^ 2 * Cz * Qm := by positivity
  have h5 : 0 ≤ 2 * dv * dn ^ 4 * Cz * Qm := by positivity
  have hCmat1 : 1 ≤ Cmat := by dsimp only [Cmat]; linarith
  let Cquad : ℝ := dmx ^ 2 * Cmat ^ 2 * Qm
  let Cv : ℝ := (5 + 4 * dv) * Cquad
  have h2 : 2 * dv * dn ^ 3 * Cz ≤ 2 * dv * dn ^ 4 * Cz * Qm := by
    have hp : 0 ≤ 2 * dv * dn ^ 3 * Cz := by positivity
    calc 2 * dv * dn ^ 3 * Cz = (2 * dv * dn ^ 3 * Cz) * (1 * 1) := by ring
      _ ≤ (2 * dv * dn ^ 3 * Cz) * (dn * Qm) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hdn1 hQm1 zero_le_one hdn_nn) hp
      _ = 2 * dv * dn ^ 4 * Cz * Qm := by ring
  have h3 : dn * Cz ≤ dn ^ 2 * Cz * Qm := by
    have hp : 0 ≤ dn * Cz := by positivity
    calc dn * Cz = (dn * Cz) * (1 * 1) := by ring
      _ ≤ (dn * Cz) * (dn * Qm) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hdn1 hQm1 zero_le_one hdn_nn) hp
      _ = dn ^ 2 * Cz * Qm := by ring
  refine ⟨dmx, Cmat, Cquad, Cv, le_max_left _ _, le_max_right _ _, hdmx_nn, hCmat1,
    zero_le_one.trans hCmat1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by positivity, rfl,
    by positivity, rfl⟩ <;> dsimp only [Cmat] <;> linarith

private lemma linearPlant_v_bound (P : LinearPlant)
    (Sx : Matrix (Fin P.n) (Fin P.n) ℝ) (Su : Matrix (Fin P.m) (Fin P.m) ℝ)
    (hphi : ∀ k a b, |(P.phi ^ k) a b| ≤ 1) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ (M : ℕ) (bA₁ bA₂ : ℝ),
      1 ≤ M → 1 ≤ bA₁ → bA₁ ^ 2 ≤ bA₂ →
      (∀ k ≤ M, ∀ a b, |(P.A ^ k) a b| ≤ bA₁) →
      (∀ k ≤ (P.v + 1) * M, ∀ a b, |(P.A ^ k) a b| ≤ bA₂) →
      ∀ (st : AoiState P.v) (ext : ExtendedAoiState P.v) (γ : Bool),
        (∀ j, st.tau j ≤ M) → (∀ j, st.eta j ≤ M) →
        (∀ j, ext.tau j ≤ M) → (∀ j, ext.eta j ≤ M) →
        |stateCost P Sx st| ≤ Cp * ((M : ℝ) + 1) * bA₂ ^ 2 ∧
        |repairedCtrlCost P Su ext γ| ≤ Cp * ((M : ℝ) + 1) * bA₂ ^ 2 := by
  obtain ⟨Cz, hCz1, hCz⟩ := exists_entry_bound_of_isSchurStable P.isSchurStable_errProp
  have hCz_nn : 0 ≤ Cz := zero_le_one.trans hCz1
  obtain ⟨Qm, hQm1, hQw, hQv, hErr, hGain, hIKC, hSx, hSu, hKt⟩ := exists_matBounds P Sx Su
  have hQm_nn : 0 ≤ Qm := zero_le_one.trans hQm1
  have hdn1 : (1 : ℝ) ≤ P.n := by exact_mod_cast P.hn
  have hdp1 : (1 : ℝ) ≤ P.p := by exact_mod_cast P.hp
  have hdm1 : (1 : ℝ) ≤ P.m := by exact_mod_cast P.hm
  have hdv1 : (1 : ℝ) ≤ P.v := by exact_mod_cast P.hv
  have hdn_nn : (0 : ℝ) ≤ P.n := zero_le_one.trans hdn1
  have hdp_nn : (0 : ℝ) ≤ P.p := zero_le_one.trans hdp1
  have hdm_nn : (0 : ℝ) ≤ P.m := zero_le_one.trans hdm1
  have hdv_nn : (0 : ℝ) ≤ P.v := zero_le_one.trans hdv1
  obtain ⟨dmx, Cmat, Cquad, Cv, hdn_dmx, hdp_dmx, hdmx_nn, hCmat1, hCmat_nn,
    hCm_D, hCm_CE, hCm_CF, hCm_TD, hCm_RDE, hCm_RDF, hCm_W, hCm_V,
    hCquad_nn, hCquad_eq, hCv_nn, hCv_eq⟩ :=
    exists_vConsts P.n P.p P.v Cz Qm hdn1 hdp1 hdv1 hCz1 hQm1
  refine ⟨(P.m : ℝ) ^ 2 * (P.n : ℝ) ^ 4 * Qm ^ 3 * Cv, by positivity, ?_⟩
  intro M bA₁ bA₂ hM hbA1 hbA_sq hA1 hA2 st ext γ hst hse het hee
  have hbA1_le : bA₁ ≤ bA₂ := by nlinarith
  have hbA2_ge1 : 1 ≤ bA₂ := hbA1.trans hbA1_le
  have hbA1_nn : 0 ≤ bA₁ := zero_le_one.trans hbA1
  have hbA2_nn : 0 ≤ bA₂ := zero_le_one.trans hbA2_ge1
  have hV_poly : ∀ (s : AoiState P.v), (∀ j, s.tau j ≤ M) → (∀ j, s.eta j ≤ M) →
      (∀ a b, |paperV P s a b| ≤ Cv * ((M : ℝ) + 1) * bA₂ ^ 2) ∧
      (∀ a b, |repairedVHat P s a b| ≤ Cv * ((M : ℝ) + 1) * bA₂ ^ 2) := by
    intro s hs_t hs_e
    have hM1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith
    have hterm_bd : ∀ e1 e2 e3 e4 : ℕ, e2 ≤ M → e3 ≤ M → ∀ a b,
        |(P.phi ^ e1 * (P.A ^ e2 - P.phi ^ e2) * P.A ^ e3 * P.errProp ^ e4) a b| ≤
          2 * (P.n : ℝ) ^ 3 * Cz * bA₂ := by
      intro e1 e2 e3 e4 he2 he3 a b
      have h2b1_nn : 0 ≤ 2 * bA₁ := by positivity
      have h12_nn : 0 ≤ 2 * (P.n : ℝ) * bA₁ := by positivity
      have h123_nn : 0 ≤ 2 * (P.n : ℝ) ^ 2 * bA₂ := by positivity
      have hdiff : ∀ x y, |(P.A ^ e2 - P.phi ^ e2) x y| ≤ 2 * bA₁ := fun x y ↦ by
        rw [Matrix.sub_apply]
        exact (abs_sub _ _).trans (by linarith [hA1 e2 he2 x y, hphi e2 x y])
      have h12 : ∀ x y, |(P.phi ^ e1 * (P.A ^ e2 - P.phi ^ e2)) x y| ≤
          2 * (P.n : ℝ) * bA₁ := fun x y ↦
        (abs_mul_apply_le zero_le_one h2b1_nn (hphi e1) hdiff x y).trans_eq (by ring)
      have h123 : ∀ x y, |(P.phi ^ e1 * (P.A ^ e2 - P.phi ^ e2) * P.A ^ e3) x y| ≤
          2 * (P.n : ℝ) ^ 2 * bA₂ := fun x y ↦ by
        have hm := abs_mul_apply_le h12_nn hbA1_nn h12 (hA1 e3 he3) x y
        calc _ ≤ (P.n : ℝ) * (2 * (P.n : ℝ) * bA₁ * bA₁) := hm
          _ = 2 * (P.n : ℝ) ^ 2 * (bA₁ ^ 2) := by ring
          _ ≤ 2 * (P.n : ℝ) ^ 2 * bA₂ := mul_le_mul_of_nonneg_left hbA_sq (by positivity)
      have hm := abs_mul_apply_le h123_nn hCz_nn h123 (hCz e4) a b
      exact hm.trans_eq (by ring)
    have hD_tight : ∀ a b, |matrixD P s a b| ≤
        2 * (P.v : ℝ) * (P.n : ℝ) ^ 3 * Cz * bA₂ := fun a b ↦ by
      rw [matrixD_def, Matrix.sum_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j ∈ Finset.Icc 1 P.v, |(P.phi ^ etaSum s 0 (j - 1) *
              (P.A ^ s.etaAt (j - 1) - P.phi ^ s.etaAt (j - 1)) * P.A ^ s.tauAt j *
              P.errProp ^ deltaIdx s j P.v) a b|
          ≤ ∑ _j ∈ Finset.Icc 1 P.v, 2 * (P.n : ℝ) ^ 3 * Cz * bA₂ :=
            Finset.sum_le_sum fun j _ ↦
              hterm_bd _ _ _ _ (etaAt_le_of_forall_le hs_e _) (tauAt_le_of_forall_le hs_t _) a b
        _ = (Finset.Icc 1 P.v).card * (2 * (P.n : ℝ) ^ 3 * Cz * bA₂) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (P.v : ℝ) * (2 * (P.n : ℝ) ^ 3 * Cz * bA₂) := by
            rw [Nat.card_Icc, show P.v + 1 - 1 = P.v by omega]
        _ = 2 * (P.v : ℝ) * (P.n : ℝ) ^ 3 * Cz * bA₂ := by ring
    have hD_cmat : ∀ a b, |matrixD P s a b| ≤ Cmat * bA₂ := fun a b ↦
      (hD_tight a b).trans (mul_le_mul_of_nonneg_right hCm_D hbA2_nn)
    have hdel_step : ∀ n : ℕ, deltaIdx s n (n + 1) ≤ 2 * M := fun n ↦
      (deltaIdx_le_of_forall_le hs_t hs_e n (n + 1)).trans (Nat.mul_le_mul_right M (by omega))
    have h2n3_nn : 0 ≤ 2 * (P.n : ℝ) ^ 3 * Cz * bA₂ := by positivity
    have hCE_tight : ∀ n ∈ Finset.Ico 1 P.v, ∀ i < deltaIdx s n (n + 1), ∀ a b,
        |checkE P s n i a b| ≤
          ((P.n : ℝ) + 2 * (P.v : ℝ) * (P.n : ℝ) ^ 4 * Cz * Qm) * bA₂ := by
      intro n hn i hi a b
      rw [Finset.mem_Ico] at hn
      have hi2 : i ≤ 2 * M := (Nat.lt_of_lt_of_le hi (hdel_step n)).le
      have htau_n : s.tauAt n + i ≤ (P.v + 1) * M := by
        have := tauAt_le_of_forall_le hs_t n
        have h3v : 3 ≤ P.v + 1 := by omega
        calc s.tauAt n + i ≤ 3 * M := by omega
          _ ≤ (P.v + 1) * M := Nat.mul_le_mul_right M h3v
      have hpart1 : |(P.phi ^ etaSum s 0 n * P.A ^ (s.tauAt n + i)) a b| ≤
          (P.n : ℝ) * bA₂ :=
        (abs_mul_apply_le zero_le_one hbA2_nn (hphi _) (hA2 _ htau_n) a b).trans_eq (by ring)
      have hcard_n : ((Finset.Icc 1 n).card : ℝ) ≤ P.v := by
        rw [Nat.card_Icc, show n + 1 - 1 = n by omega]
        exact_mod_cast hn.2.le
      have hpart2 : |(∑ j ∈ Finset.Icc 1 n, P.phi ^ etaSum s 0 (j - 1) *
          (P.A ^ s.etaAt (j - 1) - P.phi ^ s.etaAt (j - 1)) * P.A ^ s.tauAt j *
          P.errProp ^ (i + deltaIdx s j n) *
          ((1 : Matrix (Fin P.n) (Fin P.n) ℝ) - P.steadyGain * P.C)) a b| ≤
          2 * (P.v : ℝ) * (P.n : ℝ) ^ 4 * Cz * Qm * bA₂ := by
        rw [Matrix.sum_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm2 : ∀ j ∈ Finset.Icc 1 n, |((P.phi ^ etaSum s 0 (j - 1) *
            (P.A ^ s.etaAt (j - 1) - P.phi ^ s.etaAt (j - 1)) * P.A ^ s.tauAt j *
            P.errProp ^ (i + deltaIdx s j n)) *
            ((1 : Matrix (Fin P.n) (Fin P.n) ℝ) - P.steadyGain * P.C)) a b| ≤
            2 * (P.n : ℝ) ^ 4 * Cz * Qm * bA₂ := fun j _ ↦
          (abs_mul_apply_le h2n3_nn hQm_nn (hterm_bd _ _ _ _
            (etaAt_le_of_forall_le hs_e _) (tauAt_le_of_forall_le hs_t _)) hIKC a b).trans_eq
            (by ring)
        calc ∑ j ∈ Finset.Icc 1 n, |((P.phi ^ etaSum s 0 (j - 1) *
                (P.A ^ s.etaAt (j - 1) - P.phi ^ s.etaAt (j - 1)) * P.A ^ s.tauAt j *
                P.errProp ^ (i + deltaIdx s j n)) *
                ((1 : Matrix (Fin P.n) (Fin P.n) ℝ) - P.steadyGain * P.C)) a b|
            ≤ ∑ _j ∈ Finset.Icc 1 n, 2 * (P.n : ℝ) ^ 4 * Cz * Qm * bA₂ :=
              Finset.sum_le_sum hterm2
          _ = ((Finset.Icc 1 n).card : ℝ) * (2 * (P.n : ℝ) ^ 4 * Cz * Qm * bA₂) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (P.v : ℝ) * (2 * (P.n : ℝ) ^ 4 * Cz * Qm * bA₂) :=
              mul_le_mul_of_nonneg_right hcard_n (by positivity)
          _ = 2 * (P.v : ℝ) * (P.n : ℝ) ^ 4 * Cz * Qm * bA₂ := by ring
      rw [checkE_def, Matrix.add_apply]
      exact ((abs_add_le _ _).trans (add_le_add hpart1 hpart2)).trans_eq (by ring)
    have hCE_cmat : ∀ n ∈ Finset.Ico 1 P.v, ∀ i < deltaIdx s n (n + 1), ∀ a b,
        |checkE P s n i a b| ≤ Cmat * bA₂ := fun n hn i hi a b ↦
      (hCE_tight n hn i hi a b).trans (mul_le_mul_of_nonneg_right hCm_CE hbA2_nn)
    have hCF_tight : ∀ n ∈ Finset.Ico 1 P.v, ∀ i a b,
        |checkF P s n i a b| ≤ 2 * (P.v : ℝ) * (P.n : ℝ) ^ 4 * Cz * Qm * bA₂ :=
      fun n hn i a b ↦ by
        rw [Finset.mem_Ico] at hn
        rw [checkF_def, Matrix.sum_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hcard_n : ((Finset.Icc 1 n).card : ℝ) ≤ P.v := by
          rw [Nat.card_Icc, show n + 1 - 1 = n by omega]
          exact_mod_cast hn.2.le
        have hterm2 : ∀ j ∈ Finset.Icc 1 n, |((P.phi ^ etaSum s 0 (j - 1) *
            (P.A ^ s.etaAt (j - 1) - P.phi ^ s.etaAt (j - 1)) * P.A ^ s.tauAt j *
            P.errProp ^ (deltaIdx s j n + i)) * P.steadyGain) a b| ≤
            2 * (P.n : ℝ) ^ 4 * Cz * Qm * bA₂ := fun j _ ↦
          (abs_mul_apply_le h2n3_nn hQm_nn (hterm_bd _ _ _ _
            (etaAt_le_of_forall_le hs_e _) (tauAt_le_of_forall_le hs_t _)) hGain a b).trans_eq
            (by ring)
        calc ∑ j ∈ Finset.Icc 1 n, |((P.phi ^ etaSum s 0 (j - 1) *
                (P.A ^ s.etaAt (j - 1) - P.phi ^ s.etaAt (j - 1)) * P.A ^ s.tauAt j *
                P.errProp ^ (deltaIdx s j n + i)) * P.steadyGain) a b|
            ≤ ∑ _j ∈ Finset.Icc 1 n, 2 * (P.n : ℝ) ^ 4 * Cz * Qm * bA₂ :=
              Finset.sum_le_sum hterm2
          _ = ((Finset.Icc 1 n).card : ℝ) * (2 * (P.n : ℝ) ^ 4 * Cz * Qm * bA₂) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (P.v : ℝ) * (2 * (P.n : ℝ) ^ 4 * Cz * Qm * bA₂) :=
              mul_le_mul_of_nonneg_right hcard_n (by positivity)
          _ = 2 * (P.v : ℝ) * (P.n : ℝ) ^ 4 * Cz * Qm * bA₂ := by ring
    have hCF_cmat : ∀ n ∈ Finset.Ico 1 P.v, ∀ i a b,
        |checkF P s n i a b| ≤ Cmat * bA₂ := fun n hn i a b ↦
      (hCF_tight n hn i a b).trans (mul_le_mul_of_nonneg_right hCm_CF hbA2_nn)
    have hA_cmat : ∀ i, i < s.etaAt 0 + s.tauAt 1 → ∀ a b, |(P.A ^ i) a b| ≤ Cmat * bA₂ :=
      fun i hi a b ↦ by
        have hi2 : i ≤ (P.v + 1) * M := by
          have := etaAt_le_of_forall_le hs_e 0
          have := tauAt_le_of_forall_le hs_t 1
          have h2v : 2 ≤ P.v + 1 := by have := P.hv; omega
          calc i ≤ 2 * M := by omega
            _ ≤ (P.v + 1) * M := Nat.mul_le_mul_right M h2v
        exact (hA2 i hi2 a b).trans (le_mul_of_one_le_left hbA2_nn hCmat1)
    have hTD_cmat : ∀ a b, |tildeD P s a b| ≤ Cmat * bA₂ := fun a b ↦ by
      rw [tildeD_def, Matrix.sub_apply]
      have hm : |(P.A ^ s.tauAt 0 * P.errProp ^ deltaIdx s 0 P.v) a b| ≤
          (P.n : ℝ) * Cz * bA₁ :=
        (abs_mul_apply_le hbA1_nn hCz_nn
          (hA1 _ (tauAt_le_of_forall_le hs_t 0)) (hCz _) a b).trans_eq (by ring)
      have hm' : |(P.A ^ s.tauAt 0 * P.errProp ^ deltaIdx s 0 P.v) a b| ≤
          (P.n : ℝ) * Cz * bA₂ :=
        hm.trans (mul_le_mul_of_nonneg_left hbA1_le (by positivity))
      exact ((abs_sub _ _).trans (add_le_add (hD_tight a b) hm')).trans
        ((mul_le_mul_of_nonneg_right hCm_TD hbA2_nn).trans_eq' (by ring))
    have htrip_IKC : ∀ (e : ℕ) (a b : Fin P.n), |(P.A ^ s.tauAt 0 * P.errProp ^ e *
        ((1 : Matrix (Fin P.n) (Fin P.n) ℝ) - P.steadyGain * P.C)) a b| ≤
        (P.n : ℝ) ^ 2 * Cz * Qm * bA₂ := fun e a b ↦ by
      have hm : |(P.A ^ s.tauAt 0 * P.errProp ^ e *
          ((1 : Matrix (Fin P.n) (Fin P.n) ℝ) - P.steadyGain * P.C)) a b| ≤
          (P.n : ℝ) ^ 2 * Cz * Qm * bA₁ :=
        (abs_triple_mul_apply_le hbA1_nn hCz_nn hQm_nn
          (hA1 _ (tauAt_le_of_forall_le hs_t 0)) (hCz e) hIKC a b).trans_eq (by ring)
      exact hm.trans (mul_le_mul_of_nonneg_left hbA1_le (by positivity))
    have htrip_Gain : ∀ (e : ℕ) (a : Fin P.n) (b : Fin P.p),
        |(P.A ^ s.tauAt 0 * P.errProp ^ e * P.steadyGain) a b| ≤
        (P.n : ℝ) ^ 2 * Cz * Qm * bA₂ := fun e a b ↦ by
      have hm : |(P.A ^ s.tauAt 0 * P.errProp ^ e * P.steadyGain) a b| ≤
          (P.n : ℝ) ^ 2 * Cz * Qm * bA₁ :=
        (abs_triple_mul_apply_le hbA1_nn hCz_nn hQm_nn
          (hA1 _ (tauAt_le_of_forall_le hs_t 0)) (hCz e) hGain a b).trans_eq (by ring)
      exact hm.trans (mul_le_mul_of_nonneg_left hbA1_le (by positivity))
    have hRDE_cmat : ∀ n ∈ Finset.Ico 1 P.v, ∀ i < deltaIdx s n (n + 1), ∀ a b,
        |repairedDotE P s n i a b| ≤ Cmat * bA₂ := fun n hn i hi a b ↦ by
      rw [repairedDotE_def, Matrix.sub_apply]
      have htot := (abs_sub _ _).trans
        (add_le_add (hCE_tight n hn i hi a b) (htrip_IKC (deltaIdx s 0 n + i) a b))
      calc _ ≤ ((P.n : ℝ) + 2 * (P.v : ℝ) * (P.n : ℝ) ^ 4 * Cz * Qm) * bA₂ +
              (P.n : ℝ) ^ 2 * Cz * Qm * bA₂ := htot
        _ = ((P.n : ℝ) + 2 * (P.v : ℝ) * (P.n : ℝ) ^ 4 * Cz * Qm +
              (P.n : ℝ) ^ 2 * Cz * Qm) * bA₂ := by ring
        _ ≤ Cmat * bA₂ := mul_le_mul_of_nonneg_right hCm_RDE hbA2_nn
    have hRDF_cmat : ∀ n ∈ Finset.Ico 1 P.v, ∀ i a b,
        |repairedDotF P s n i a b| ≤ Cmat * bA₂ := fun n hn i a b ↦ by
      rw [repairedDotF_def, Matrix.sub_apply]
      have htot := (abs_sub _ _).trans
        (add_le_add (htrip_Gain (deltaIdx s 0 n + i) a b) (hCF_tight n hn i a b))
      calc _ ≤ (P.n : ℝ) ^ 2 * Cz * Qm * bA₂ +
              2 * (P.v : ℝ) * (P.n : ℝ) ^ 4 * Cz * Qm * bA₂ := htot
        _ = ((P.n : ℝ) ^ 2 * Cz * Qm +
              2 * (P.v : ℝ) * (P.n : ℝ) ^ 4 * Cz * Qm) * bA₂ := by ring
        _ ≤ Cmat * bA₂ := mul_le_mul_of_nonneg_right hCm_RDF hbA2_nn
    have hW_cmat : ∀ (i : ℕ), i < deltaIdx s 0 1 → ∀ (a b : Fin P.n),
        |(P.A ^ (s.tauAt 0 + i) - P.A ^ s.tauAt 0 * P.errProp ^ i *
          ((1 : Matrix (Fin P.n) (Fin P.n) ℝ) - P.steadyGain * P.C)) a b| ≤
        Cmat * bA₂ := fun i hi a b ↦ by
      rw [deltaIdx_def] at hi
      have htau0i : s.tauAt 0 + i ≤ (P.v + 1) * M := by
        have := etaSum_le_of_forall_le hs_e 0 1
        have := tauAt_le_of_forall_le hs_t 1
        have h2v : 2 ≤ P.v + 1 := by have := P.hv; omega
        calc s.tauAt 0 + i ≤ 2 * M := by omega
          _ ≤ (P.v + 1) * M := Nat.mul_le_mul_right M h2v
      rw [Matrix.sub_apply]
      have htot := (abs_sub _ _).trans (add_le_add (hA2 _ htau0i a b) (htrip_IKC i a b))
      calc _ ≤ bA₂ + (P.n : ℝ) ^ 2 * Cz * Qm * bA₂ := htot
        _ = (1 + (P.n : ℝ) ^ 2 * Cz * Qm) * bA₂ := by ring
        _ ≤ Cmat * bA₂ := mul_le_mul_of_nonneg_right hCm_W hbA2_nn
    have hV_cmat : ∀ (i : ℕ) (a : Fin P.n) (b : Fin P.p),
        |(P.A ^ s.tauAt 0 * P.errProp ^ i * P.steadyGain) a b| ≤ Cmat * bA₂ := fun i a b ↦
      (htrip_Gain i a b).trans (mul_le_mul_of_nonneg_right hCm_V hbA2_nn)
    have hquad_nn : ∀ {X Mmid : Matrix (Fin P.n) (Fin P.n) ℝ},
        (∀ x y, |X x y| ≤ Cmat * bA₂) → (∀ x y, |Mmid x y| ≤ Qm) →
        ∀ a b, |(X * Mmid * Xᵀ) a b| ≤ Cquad * bA₂ ^ 2 := fun hX hMid a b ↦ by
      have hm := abs_triple_mul_apply_le (mul_nonneg hCmat_nn hbA2_nn) hQm_nn
        (mul_nonneg hCmat_nn hbA2_nn) hX hMid (fun x y ↦ by simpa using hX y x) a b
      calc _ ≤ (P.n : ℝ) * (P.n : ℝ) * (Cmat * bA₂ * Qm * (Cmat * bA₂)) := hm
        _ ≤ dmx * dmx * (Cmat * bA₂ * Qm * (Cmat * bA₂)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hdn_dmx hdn_dmx hdn_nn hdmx_nn) (by positivity)
        _ = (dmx ^ 2 * Cmat ^ 2 * Qm) * bA₂ ^ 2 := by ring
        _ = Cquad * bA₂ ^ 2 := by rw [hCquad_eq]
    have hquad_np : ∀ {X : Matrix (Fin P.n) (Fin P.p) ℝ} {Mmid : Matrix (Fin P.p) (Fin P.p) ℝ},
        (∀ x y, |X x y| ≤ Cmat * bA₂) → (∀ x y, |Mmid x y| ≤ Qm) →
        ∀ a b, |(X * Mmid * Xᵀ) a b| ≤ Cquad * bA₂ ^ 2 := fun hX hMid a b ↦ by
      have hm := abs_triple_mul_apply_le (mul_nonneg hCmat_nn hbA2_nn) hQm_nn
        (mul_nonneg hCmat_nn hbA2_nn) hX hMid (fun x y ↦ by simpa using hX y x) a b
      calc _ ≤ (P.p : ℝ) * (P.p : ℝ) * (Cmat * bA₂ * Qm * (Cmat * bA₂)) := hm
        _ ≤ dmx * dmx * (Cmat * bA₂ * Qm * (Cmat * bA₂)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hdp_dmx hdp_dmx hdp_nn hdmx_nn) (by positivity)
        _ = (dmx ^ 2 * Cmat ^ 2 * Qm) * bA₂ ^ 2 := by ring
        _ = Cquad * bA₂ ^ 2 := by rw [hCquad_eq]
    have hsum_range : ∀ (K : ℕ), K ≤ 2 * M →
        ∀ (F : ℕ → Matrix (Fin P.n) (Fin P.n) ℝ),
        (∀ i < K, ∀ a b, |F i a b| ≤ Cquad * bA₂ ^ 2) →
        ∀ a b, |(∑ i ∈ Finset.range K, F i) a b| ≤ 2 * Cquad * ((M : ℝ) + 1) * bA₂ ^ 2 := by
      intro K hK F hF a b
      rw [Matrix.sum_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hK_le : (K : ℝ) ≤ 2 * ((M : ℝ) + 1) := by
        have hkR : (K : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hK
        linarith
      calc ∑ i ∈ Finset.range K, |F i a b|
          ≤ ∑ _i ∈ Finset.range K, Cquad * bA₂ ^ 2 :=
            Finset.sum_le_sum fun i hi ↦ hF i (Finset.mem_range.mp hi) a b
        _ = (K : ℝ) * (Cquad * bA₂ ^ 2) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (2 * ((M : ℝ) + 1)) * (Cquad * bA₂ ^ 2) :=
            mul_le_mul_of_nonneg_right hK_le (by positivity)
        _ = 2 * Cquad * ((M : ℝ) + 1) * bA₂ ^ 2 := by ring
    have hsum_dbl : ∀ (F : ℕ → ℕ → Matrix (Fin P.n) (Fin P.n) ℝ),
        (∀ n ∈ Finset.Ico 1 P.v, ∀ i < deltaIdx s n (n + 1), ∀ a b, |F n i a b| ≤ Cquad * bA₂ ^ 2) →
        ∀ a b, |(∑ n ∈ Finset.Ico 1 P.v, ∑ i ∈ Finset.range (deltaIdx s n (n + 1)), F n i) a b| ≤
          2 * (P.v : ℝ) * Cquad * ((M : ℝ) + 1) * bA₂ ^ 2 := by
      intro F hF a b
      rw [Matrix.sum_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hcard_v : ((Finset.Ico 1 P.v).card : ℝ) ≤ P.v := by
        rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le P.v 1
      calc ∑ n ∈ Finset.Ico 1 P.v, |(∑ i ∈ Finset.range (deltaIdx s n (n + 1)), F n i) a b|
          ≤ ∑ _n ∈ Finset.Ico 1 P.v, 2 * Cquad * ((M : ℝ) + 1) * bA₂ ^ 2 :=
            Finset.sum_le_sum fun n hn ↦ hsum_range _ (hdel_step n) (F n) (hF n hn) a b
        _ = ((Finset.Ico 1 P.v).card : ℝ) * (2 * Cquad * ((M : ℝ) + 1) * bA₂ ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (P.v : ℝ) * (2 * Cquad * ((M : ℝ) + 1) * bA₂ ^ 2) :=
            mul_le_mul_of_nonneg_right hcard_v (by positivity)
        _ = 2 * (P.v : ℝ) * Cquad * ((M : ℝ) + 1) * bA₂ ^ 2 := by ring
    have het0t1 : s.etaAt 0 + s.tauAt 1 ≤ 2 * M := by
      have := etaAt_le_of_forall_le hs_e 0
      have := tauAt_le_of_forall_le hs_t 1
      omega
    have hCquad_M : Cquad * bA₂ ^ 2 ≤ Cquad * ((M : ℝ) + 1) * bA₂ ^ 2 := by
      calc Cquad * bA₂ ^ 2 = 1 * (Cquad * bA₂ ^ 2) := by ring
        _ ≤ ((M : ℝ) + 1) * (Cquad * bA₂ ^ 2) :=
            mul_le_mul_of_nonneg_right hM1 (mul_nonneg hCquad_nn (sq_nonneg bA₂))
        _ = Cquad * ((M : ℝ) + 1) * bA₂ ^ 2 := by ring
    refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
    · rw [paperV_def, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply]
      have h1 := (hquad_nn hD_cmat hErr a b).trans hCquad_M
      have h2 := hsum_dbl (fun n i ↦ checkE P s n i * P.Qw * (checkE P s n i)ᵀ)
        (fun n hn i hi ↦ hquad_nn (hCE_cmat n hn i hi) hQw) a b
      have h3 := hsum_range _ het0t1 (fun i ↦ P.A ^ i * P.Qw * (P.A ^ i)ᵀ)
        (fun i hi ↦ hquad_nn (hA_cmat i hi) hQw) a b
      have h4 := hsum_dbl (fun n i ↦ checkF P s n i * P.Qv * (checkF P s n i)ᵀ)
        (fun n hn i _ ↦ hquad_np (hCF_cmat n hn i) hQv) a b
      have htot := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)) h4)
      have hCv_paper : (3 + 4 * (P.v : ℝ)) * Cquad ≤ Cv := by
        rw [← hCv_eq]; exact mul_le_mul_of_nonneg_right (by linarith) hCquad_nn
      calc _ ≤ Cquad * ((M : ℝ) + 1) * bA₂ ^ 2 +
              2 * (P.v : ℝ) * Cquad * ((M : ℝ) + 1) * bA₂ ^ 2 +
              2 * Cquad * ((M : ℝ) + 1) * bA₂ ^ 2 +
              2 * (P.v : ℝ) * Cquad * ((M : ℝ) + 1) * bA₂ ^ 2 := htot
        _ = (3 + 4 * (P.v : ℝ)) * Cquad * (((M : ℝ) + 1) * bA₂ ^ 2) := by ring
        _ ≤ Cv * (((M : ℝ) + 1) * bA₂ ^ 2) :=
            mul_le_mul_of_nonneg_right hCv_paper (mul_nonneg (by positivity) (sq_nonneg bA₂))
        _ = Cv * ((M : ℝ) + 1) * bA₂ ^ 2 := by ring
    · rw [repairedVHat_def, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply]
      have h1 := (hquad_nn hTD_cmat hErr a b).trans hCquad_M
      have h2 := hsum_dbl (fun n i ↦ repairedDotE P s n i * P.Qw * (repairedDotE P s n i)ᵀ)
        (fun n hn i hi ↦ hquad_nn (hRDE_cmat n hn i hi) hQw) a b
      have h3 := hsum_range _ (hdel_step 0)
        (fun i ↦ (P.A ^ (s.tauAt 0 + i) - P.A ^ s.tauAt 0 * P.errProp ^ i *
            (1 - P.steadyGain * P.C)) * P.Qw *
          (P.A ^ (s.tauAt 0 + i) - P.A ^ s.tauAt 0 * P.errProp ^ i *
            (1 - P.steadyGain * P.C))ᵀ)
        (fun i hi ↦ hquad_nn (hW_cmat i hi) hQw) a b
      have h4 := hsum_dbl (fun n i ↦ repairedDotF P s n i * P.Qv * (repairedDotF P s n i)ᵀ)
        (fun n hn i _ ↦ hquad_np (hRDF_cmat n hn i) hQv) a b
      have h5 := hsum_range _ (hdel_step 0)
        (fun i ↦ (P.A ^ s.tauAt 0 * P.errProp ^ i * P.steadyGain) * P.Qv *
          (P.A ^ s.tauAt 0 * P.errProp ^ i * P.steadyGain)ᵀ)
        (fun i _ ↦ hquad_np (hV_cmat i) hQv) a b
      have htot := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)) h4))
        h5)
      exact htot.trans_eq (by rw [← hCv_eq]; ring)
  have hstV := (hV_poly st hst hse).1
  let s' : AoiState P.v := if γ then ext.toAoiState else shiftPreState ext
  have hs't : ∀ j, s'.tau j ≤ M := fun j ↦ by
    dsimp only [s']; split_ifs <;> simp [het _]
  have hs'e : ∀ j, s'.eta j ≤ M := fun j ↦ by
    dsimp only [s']; split_ifs <;> simp [hee _]
  have hrepV := (hV_poly s' hs't hs'e).2
  have hBnonneg : 0 ≤ Cv * ((M : ℝ) + 1) * bA₂ ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · rw [stateCost_apply]
    have hmul : ∀ a b, |(Sx * paperV P st) a b| ≤
        (P.n : ℝ) * (Qm * (Cv * ((M : ℝ) + 1) * bA₂ ^ 2)) :=
      abs_mul_apply_le hQm_nn hBnonneg hSx hstV
    have htr : |(Sx * paperV P st).trace| ≤
        (P.n : ℝ) ^ 2 * Qm * (Cv * ((M : ℝ) + 1) * bA₂ ^ 2) :=
      (abs_trace_le hmul).trans_eq (by ring)
    have hle : (P.n : ℝ) ^ 2 * Qm ≤ (P.m : ℝ) ^ 2 * (P.n : ℝ) ^ 4 * Qm ^ 3 := by
      have hdn2 : (1 : ℝ) ≤ (P.n : ℝ) ^ 2 := one_le_pow₀ hdn1
      have hdm2 : (1 : ℝ) ≤ (P.m : ℝ) ^ 2 := one_le_pow₀ hdm1
      have hqm2 : (1 : ℝ) ≤ Qm ^ 2 := one_le_pow₀ hQm1
      calc (P.n : ℝ) ^ 2 * Qm = 1 * ((P.n : ℝ) ^ 2 * 1) * (Qm * 1) := by ring
        _ ≤ (P.m : ℝ) ^ 2 * ((P.n : ℝ) ^ 2 * (P.n : ℝ) ^ 2) * (Qm * Qm ^ 2) :=
            mul_le_mul (mul_le_mul hdm2 (mul_le_mul_of_nonneg_left hdn2 (by positivity))
              (by positivity) (by positivity))
              (mul_le_mul_of_nonneg_left hqm2 hQm_nn) (by positivity) (by positivity)
        _ = (P.m : ℝ) ^ 2 * (P.n : ℝ) ^ 4 * Qm ^ 3 := by ring
    exact htr.trans ((mul_le_mul_of_nonneg_right hle hBnonneg).trans_eq (by ring))
  · rw [repairedCtrlCost_apply]
    let e := if γ then 0 else ext.eta 0
    let G := P.Ktilde * P.phi ^ e
    have hG_nn : 0 ≤ (P.n : ℝ) * Qm := by positivity
    have hGSG_nn : 0 ≤ (P.m : ℝ) ^ 2 * (P.n : ℝ) ^ 2 * Qm ^ 3 := by positivity
    have hG : ∀ a b, |G a b| ≤ (P.n : ℝ) * Qm := fun a b ↦
      (abs_mul_apply_le hQm_nn zero_le_one hKt (hphi e) a b).trans_eq (by ring)
    have hGSG : ∀ a b, |(Gᵀ * Su * G) a b| ≤ (P.m : ℝ) ^ 2 * (P.n : ℝ) ^ 2 * Qm ^ 3 := fun a b ↦
      (abs_triple_mul_apply_le hG_nn hQm_nn hG_nn
        (fun x y ↦ by simpa using hG y x) hSu hG a b).trans_eq (by ring)
    have hmul : ∀ a b, |(Gᵀ * Su * G * repairedVHat P s') a b| ≤
        (P.n : ℝ) * ((P.m : ℝ) ^ 2 * (P.n : ℝ) ^ 2 * Qm ^ 3 * (Cv * ((M : ℝ) + 1) * bA₂ ^ 2)) :=
      abs_mul_apply_le hGSG_nn hBnonneg hGSG hrepV
    exact (abs_trace_le hmul).trans_eq (by ring)

private lemma nonvacTwoPlant_cost_bound :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (M : ℕ), 1 ≤ M →
      ∀ (st : AoiState nonvacTwoPlant.v) (ext : ExtendedAoiState nonvacTwoPlant.v) (γ : Bool),
        (∀ j, st.tau j ≤ M) → (∀ j, st.eta j ≤ M) →
        (∀ j, ext.tau j ≤ M) → (∀ j, ext.eta j ≤ M) →
        |stateCost nonvacTwoPlant (nonvacSx ⟨0, nonvacNet.hN⟩) st| ≤ C₀ * (24 : ℝ) ^ M ∧
        |repairedCtrlCost nonvacTwoPlant (nonvacSu ⟨0, nonvacNet.hN⟩) ext γ| ≤
          C₀ * (24 : ℝ) ^ M := by
  obtain ⟨Cp, hCp_nn, hCp⟩ := linearPlant_v_bound nonvacTwoPlant (nonvacSx ⟨0, nonvacNet.hN⟩)
    (nonvacSu ⟨0, nonvacNet.hN⟩) nonvacTwoPlant_phi_pow_abs_le
  obtain ⟨Ce, hCe_nn, hCe⟩ := exists_poly_le_exp 5 (r := 2) (by norm_num : (1 : ℝ) < 2)
  refine ⟨256 * Cp * Ce, by positivity, fun M hM st ext γ hst hse het hee ↦ ?_⟩
  let B : ℝ := (M : ℝ) + 1
  have hB1 : 1 ≤ B := by change 1 ≤ (M : ℝ) + 1; linarith
  have hA1 : ∀ k ≤ M, ∀ a b, |(nonvacTwoPlant.A ^ k) a b| ≤ 4 * B := fun k hk a b ↦
    (nonvacTwoPlant_A_pow_abs_le k a b).trans (by
      have : (k : ℝ) ≤ M := by exact_mod_cast hk
      change (k : ℝ) + 1 ≤ 4 * ((M : ℝ) + 1); linarith)
  have hA2 : ∀ k ≤ (nonvacTwoPlant.v + 1) * M, ∀ a b,
      |(nonvacTwoPlant.A ^ k) a b| ≤ 16 * B ^ 2 := fun k hk a b ↦
    (nonvacTwoPlant_A_pow_abs_le k a b).trans (by
      have h3 : (k : ℝ) ≤ 3 * (M : ℝ) := by
        exact_mod_cast hk.trans_eq (by change (2 + 1) * M = 3 * M; ring)
      change (k : ℝ) + 1 ≤ 16 * B ^ 2
      have : (k : ℝ) + 1 ≤ 4 * B := by change (k : ℝ) + 1 ≤ 4 * ((M : ℝ) + 1); linarith
      nlinarith)
  have hbd := hCp M (4 * B) (16 * B ^ 2) hM (by linarith) (by ring_nf; rfl) hA1 hA2
    st ext γ hst hse het hee
  have h2_24 : (2 : ℝ) ^ M ≤ (24 : ℝ) ^ M := pow_le_pow_left₀ (by norm_num) (by norm_num) M
  have hB5 : Cp * B * (16 * B ^ 2) ^ 2 ≤ 256 * Cp * Ce * (24 : ℝ) ^ M := by
    calc Cp * B * (16 * B ^ 2) ^ 2 = 256 * Cp * B ^ 5 := by ring
      _ ≤ 256 * Cp * (Ce * (2 : ℝ) ^ M) := mul_le_mul_of_nonneg_left (hCe M) (by positivity)
      _ ≤ 256 * Cp * (Ce * (24 : ℝ) ^ M) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h2_24 hCe_nn) (by positivity)
      _ = 256 * Cp * Ce * (24 : ℝ) ^ M := by ring
  exact ⟨hbd.1.trans hB5, hbd.2.trans hB5⟩

private lemma nonvacScalarPlant_A_pow_abs_le (k : ℕ) (a b : Fin nonvacScalarPlant.n) :
    |(nonvacScalarPlant.A ^ k) a b| ≤ (2 : ℝ) ^ k := by
  have hA : nonvacScalarPlant.A =
      (2 : ℝ) • (1 : Matrix (Fin nonvacScalarPlant.n) (Fin nonvacScalarPlant.n) ℝ) := rfl
  rw [hA, smul_pow, one_pow, Matrix.smul_apply, smul_eq_mul]
  have hk : 0 ≤ (2 : ℝ) ^ k := pow_nonneg (by norm_num) k
  by_cases hab : a = b <;> simp [Matrix.one_apply, hab, abs_of_nonneg hk]

private lemma nonvacScalarPlant_phi_pow_abs_le (k : ℕ) (a b : Fin nonvacScalarPlant.n) :
    |(nonvacScalarPlant.phi ^ k) a b| ≤ 1 := by
  have hphi : nonvacScalarPlant.phi = 0 := by
    have hmat : (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) +
        (1 : Matrix (Fin 1) (Fin 1) ℝ) * ((-2 : ℝ) • 1) = 0 := by
      rw [one_mul, neg_smul, add_neg_cancel]
    exact (LinearPlant.phi_def nonvacScalarPlant).trans hmat
  rcases k with _ | k
  · rw [pow_zero]; by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  · rw [pow_succ, hphi, mul_zero, Matrix.zero_apply, abs_zero]
    exact zero_le_one

private lemma nonvacScalarPlant_cost_bound :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (M : ℕ), 1 ≤ M →
      ∀ (st : AoiState nonvacScalarPlant.v) (ext : ExtendedAoiState nonvacScalarPlant.v) (γ : Bool),
        (∀ j, st.tau j ≤ M) → (∀ j, st.eta j ≤ M) →
        (∀ j, ext.tau j ≤ M) → (∀ j, ext.eta j ≤ M) →
        |stateCost nonvacScalarPlant (nonvacSx ⟨1, by decide⟩) st| ≤ C₁ * (24 : ℝ) ^ M ∧
        |repairedCtrlCost nonvacScalarPlant (nonvacSu ⟨1, by decide⟩) ext γ| ≤
          C₁ * (24 : ℝ) ^ M := by
  obtain ⟨Cp, hCp_nn, hCp⟩ := linearPlant_v_bound nonvacScalarPlant (nonvacSx ⟨1, by decide⟩)
    (nonvacSu ⟨1, by decide⟩) nonvacScalarPlant_phi_pow_abs_le
  obtain ⟨Ce, hCe_nn, hCe⟩ := exists_poly_le_exp 1 (r := 3 / 2) (by norm_num : (1 : ℝ) < 3 / 2)
  refine ⟨Cp * Ce, by positivity, fun M hM st ext γ hst hse het hee ↦ ?_⟩
  have hsq : ((2 : ℝ) ^ M) ^ 2 = (4 : ℝ) ^ M := by
    rw [← pow_mul, mul_comm M 2, pow_mul]; norm_num
  have hA1 : ∀ k ≤ M, ∀ a b, |(nonvacScalarPlant.A ^ k) a b| ≤ (2 : ℝ) ^ M := fun k hk a b ↦
    (nonvacScalarPlant_A_pow_abs_le k a b).trans (pow_le_pow_right₀ (by norm_num) hk)
  have hA2 : ∀ k ≤ (nonvacScalarPlant.v + 1) * M, ∀ a b,
      |(nonvacScalarPlant.A ^ k) a b| ≤ (4 : ℝ) ^ M := fun k hk a b ↦
    (nonvacScalarPlant_A_pow_abs_le k a b).trans <|
      (pow_le_pow_right₀ (by norm_num) (by
        exact hk.trans_eq (by change (1 + 1) * M = 2 * M; ring))).trans_eq
        (by rw [pow_mul]; norm_num)
  have hbd := hCp M ((2 : ℝ) ^ M) ((4 : ℝ) ^ M) hM (one_le_pow₀ (by norm_num)) hsq.le
    hA1 hA2 st ext γ hst hse het hee
  have h16 : ((4 : ℝ) ^ M) ^ 2 = (16 : ℝ) ^ M := by
    rw [← pow_mul, mul_comm M 2, pow_mul]; norm_num
  have hM16 : Cp * ((M : ℝ) + 1) * ((4 : ℝ) ^ M) ^ 2 ≤ Cp * Ce * (24 : ℝ) ^ M := by
    have h1 : (M : ℝ) + 1 ≤ Ce * (3 / 2 : ℝ) ^ M := by simpa using hCe M
    rw [h16]
    calc Cp * ((M : ℝ) + 1) * (16 : ℝ) ^ M
        ≤ Cp * (Ce * (3 / 2 : ℝ) ^ M) * (16 : ℝ) ^ M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hCp_nn)
            (pow_nonneg (by norm_num) M)
      _ = Cp * Ce * ((3 / 2 : ℝ) ^ M * (16 : ℝ) ^ M) := by ring
      _ = Cp * Ce * (24 : ℝ) ^ M := by rw [← mul_pow]; norm_num
  exact ⟨hbd.1.trans hM16, hbd.2.trans hM16⟩

private lemma nonvacNet_wncsMdpCost_bound :
    ∃ C : ℝ, ∀ (M : ℕ), 1 ≤ M →
      ∀ (s : WncsMdpState nonvacNet) (a : SchedAction nonvacNet.N nonvacNet.M),
        (∀ i, (∀ j, 1 ≤ (s i).tau j) ∧ (∀ j, 1 ≤ (s i).eta j)) →
        (∀ i, (∀ j, (s i).tau j ≤ M) ∧ (∀ j, (s i).eta j ≤ M)) →
        |wncsMdpCost nonvacNet nonvacSx nonvacSu s a| ≤ C * (24 : ℝ) ^ M := by
  obtain ⟨C₀, _, hC₀⟩ := nonvacTwoPlant_cost_bound
  obtain ⟨C₁, _, hC₁⟩ := nonvacScalarPlant_cost_bound
  refine ⟨2 * (C₀ + C₁), fun M hM s a _ hsM ↦ ?_⟩
  let i₀ : Fin nonvacNet.N := ⟨0, nonvacNet.hN⟩
  let i₁ : Fin nonvacNet.N := ⟨1, by decide⟩
  have hsum_pmf : ∀ i : Fin nonvacNet.N, ∑ γ : Bool, (plantGammaPMF nonvacNet a i γ).toReal = 1 :=
    fun i ↦ by
      rw [← tsum_fintype (L := SummationFilter.unconditional _),
        ← ENNReal.tsum_toReal_eq (plantGammaPMF nonvacNet a i).apply_ne_top,
        (plantGammaPMF nonvacNet a i).tsum_coe, ENNReal.toReal_one]
  have h0 : |stateCost (nonvacNet.plants i₀) (nonvacSx i₀) (s i₀).toAoiState +
      ∑ γ : Bool, (plantGammaPMF nonvacNet a i₀ γ).toReal *
        repairedCtrlCost (nonvacNet.plants i₀) (nonvacSu i₀) (s i₀) γ| ≤
      2 * C₀ * (24 : ℝ) ^ M := by
    have ht0 : ∀ j, (s i₀).toAoiState.tau j ≤ M := fun j ↦ by
      simpa [ExtendedAoiState.toAoiState_tau] using (hsM i₀).1 j.castSucc
    have he0 : ∀ j, (s i₀).toAoiState.eta j ≤ M := fun j ↦ by
      simpa [ExtendedAoiState.toAoiState_eta] using (hsM i₀).2 j.castSucc
    have hsc := (hC₀ M hM (s i₀).toAoiState (s i₀) true ht0 he0 (hsM i₀).1 (hsM i₀).2).1
    have hctrl : ∀ γ : Bool,
        |repairedCtrlCost nonvacTwoPlant (nonvacSu i₀) (s i₀) γ| ≤ C₀ * (24 : ℝ) ^ M :=
      fun γ ↦ (hC₀ M hM (s i₀).toAoiState (s i₀) γ ht0 he0 (hsM i₀).1 (hsM i₀).2).2
    have hsum_ctrl : |∑ γ : Bool, (plantGammaPMF nonvacNet a i₀ γ).toReal *
        repairedCtrlCost nonvacTwoPlant (nonvacSu i₀) (s i₀) γ| ≤ C₀ * (24 : ℝ) ^ M := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ γ : Bool, |(plantGammaPMF nonvacNet a i₀ γ).toReal *
              repairedCtrlCost nonvacTwoPlant (nonvacSu i₀) (s i₀) γ|
          = ∑ γ : Bool, (plantGammaPMF nonvacNet a i₀ γ).toReal *
              |repairedCtrlCost nonvacTwoPlant (nonvacSu i₀) (s i₀) γ| :=
            Finset.sum_congr rfl fun γ _ ↦ by
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        _ ≤ ∑ γ : Bool, (plantGammaPMF nonvacNet a i₀ γ).toReal * (C₀ * (24 : ℝ) ^ M) :=
            Finset.sum_le_sum fun γ _ ↦
              mul_le_mul_of_nonneg_left (hctrl γ) ENNReal.toReal_nonneg
        _ = C₀ * (24 : ℝ) ^ M := by rw [← Finset.sum_mul, hsum_pmf i₀, one_mul]
    exact (abs_add_le _ _).trans ((add_le_add hsc hsum_ctrl).trans_eq (by ring))
  have h1 : |stateCost (nonvacNet.plants i₁) (nonvacSx i₁) (s i₁).toAoiState +
      ∑ γ : Bool, (plantGammaPMF nonvacNet a i₁ γ).toReal *
        repairedCtrlCost (nonvacNet.plants i₁) (nonvacSu i₁) (s i₁) γ| ≤
      2 * C₁ * (24 : ℝ) ^ M := by
    have ht1 : ∀ j, (s i₁).toAoiState.tau j ≤ M := fun j ↦ by
      simpa [ExtendedAoiState.toAoiState_tau] using (hsM i₁).1 j.castSucc
    have he1 : ∀ j, (s i₁).toAoiState.eta j ≤ M := fun j ↦ by
      simpa [ExtendedAoiState.toAoiState_eta] using (hsM i₁).2 j.castSucc
    have hsc := (hC₁ M hM (s i₁).toAoiState (s i₁) true ht1 he1 (hsM i₁).1 (hsM i₁).2).1
    have hctrl : ∀ γ : Bool,
        |repairedCtrlCost nonvacScalarPlant (nonvacSu i₁) (s i₁) γ| ≤ C₁ * (24 : ℝ) ^ M :=
      fun γ ↦ (hC₁ M hM (s i₁).toAoiState (s i₁) γ ht1 he1 (hsM i₁).1 (hsM i₁).2).2
    have hsum_ctrl : |∑ γ : Bool, (plantGammaPMF nonvacNet a i₁ γ).toReal *
        repairedCtrlCost nonvacScalarPlant (nonvacSu i₁) (s i₁) γ| ≤ C₁ * (24 : ℝ) ^ M := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ γ : Bool, |(plantGammaPMF nonvacNet a i₁ γ).toReal *
              repairedCtrlCost nonvacScalarPlant (nonvacSu i₁) (s i₁) γ|
          = ∑ γ : Bool, (plantGammaPMF nonvacNet a i₁ γ).toReal *
              |repairedCtrlCost nonvacScalarPlant (nonvacSu i₁) (s i₁) γ| :=
            Finset.sum_congr rfl fun γ _ ↦ by
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        _ ≤ ∑ γ : Bool, (plantGammaPMF nonvacNet a i₁ γ).toReal * (C₁ * (24 : ℝ) ^ M) :=
            Finset.sum_le_sum fun γ _ ↦
              mul_le_mul_of_nonneg_left (hctrl γ) ENNReal.toReal_nonneg
        _ = C₁ * (24 : ℝ) ^ M := by rw [← Finset.sum_mul, hsum_pmf i₁, one_mul]
    exact (abs_add_le _ _).trans ((add_le_add hsc hsum_ctrl).trans_eq (by ring))
  let plantTerm (i : Fin nonvacNet.N) : ℝ :=
    stateCost (nonvacNet.plants i) (nonvacSx i) (s i).toAoiState +
      ∑ γ : Bool, (plantGammaPMF nonvacNet a i γ).toReal *
        repairedCtrlCost (nonvacNet.plants i) (nonvacSu i) (s i) γ
  have hsum_eq : (∑ i : Fin nonvacNet.N, plantTerm i) = plantTerm i₀ + plantTerm i₁ :=
    Fin.sum_univ_two fun i : Fin 2 ↦ plantTerm ⟨i.1, i.2⟩
  rw [wncsMdpCost_apply]
  change |∑ i : Fin nonvacNet.N, plantTerm i| ≤ _
  rw [hsum_eq]
  exact (abs_add_le _ _).trans ((add_le_add h0 h1).trans_eq (by ring))

/-- **Joint Non-Vacuity Theorem**: verifies simultaneously on `nonvacNet`, `nonvacSx`, `nonvacSu`,
one genuine `WncsRealization`, one stabilizing stationary policy, and one positive-probability
warm-up prefix `(k₀, a₀, ext₀, E₀)`:
1. Spatially diverse multi-plant/multi-frequency structure, `PosDef` weights, action counts, and
   nonsingular `v`-step controllability (`LinearPlant.reachableSubmoduleUpTo_eq_top`).
2. `stabilityIndex nonvacNet < 1` and mean-square stability of `persistentPolicy` (`Theorem 1(a)`).
3. Repaired Proposition 1 and Proposition 2 moment/cost identities on `nonvacTwoPlant` (`v = 2`) at
   `ext₀ 0`.
4. Genuine `Summable` ETDC / MDP discounted-cost series and exact conditional equivalence
   (`wncsEtdc_cond_eq_mdpDiscountedCost`, `ϑ = 1 / 32`), truncated Bellman fixed-point equations and
   greedy optimality (`truncMdp_*`), finite-horizon agreement & truncation error bound
   (`abs_truncMdpDiscountedCost_sub_le`), and reduced-action Bellman Q-optimality and value
   dominance (`truncMdp_optimalValue_le_truncReducedMdp`). -/
theorem joint_main_theorems_nonvacuous :
    ∃ (S : Type) (_ : Fintype S) (π_stab : StationaryDetPolicy nonvacNet S)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (R : WncsRealization nonvacNet Ω P)
      (k₀ : ℕ) (a₀ : ℕ → SchedAction nonvacNet.N nonvacNet.M)
      (β₀ γ₀ : Fin nonvacNet.N → ℕ → Bool)
      (t₀ : (i : Fin nonvacNet.N) → Fin ((nonvacNet.plants i).v + 3) → ℕ)
      (s₀ : (i : Fin nonvacNet.N) → Fin ((nonvacNet.plants i).v + 2) → ℕ)
      (ext₀ : WncsMdpState nonvacNet) (E₀ : Set Ω),
      nonvacNet.N = 2 ∧
      nonvacNet.M = 2 ∧
      (nonvacNet.plants ⟨0, nonvacNet.hN⟩).v = 2 ∧
      (nonvacNet.plants ⟨1, show 1 < nonvacNet.N by decide⟩).v = 1 ∧
      ¬ HasNoSpatialDiversity nonvacNet ∧
      (∀ i, (nonvacSx i).PosDef) ∧
      (∀ i, (nonvacSu i).PosDef) ∧
      Fintype.card (SchedAction nonvacNet.N nonvacNet.M) = 21 ∧
      Fintype.card (ReducedSchedAction nonvacNet.N nonvacNet.M) = 7 ∧
      Matrix.reachableSubmoduleUpTo (nonvacNet.plants ⟨0, nonvacNet.hN⟩).A
        (nonvacNet.plants ⟨0, nonvacNet.hN⟩).B (nonvacNet.plants ⟨0, nonvacNet.hN⟩).v = ⊤ ∧
      stabilityIndex nonvacNet < 1 ∧
      HasBoundedInitEnergy R ∧
      IsMeanSquareStable (fun i ↦ (nonvacNet.plants i).n) P
        (fun i k ω ↦ clPlant π_stab.toCausalPolicy R (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) i k ω) ∧
      1 ≤ k₀ ∧
      (∀ i, ValidPreHistory (nonvacNet.plants i).v (β₀ i) (γ₀ i) k₀ (t₀ i) (s₀ i) (ext₀ i)) ∧
      0 < P.real E₀ ∧
      (let i₀ : Fin nonvacNet.N := ⟨0, nonvacNet.hN⟩
       let P₀ := nonvacNet.plants i₀
       let tup ω k := detLoopTuple P₀ (R.x0 i₀ ω) (R.x0 i₀ ω - R.es0 i₀ ω) 0 0
         (fun t ↦ R.w i₀ t ω) (fun t ↦ R.v i₀ t ω) (β₀ i₀) (γ₀ i₀) k
       let x ω k := (tup ω k).1
       let u ω k := (tup ω k).2.2.2 ⟨0, P₀.hv⟩
       (Integrable (fun ω ↦ x ω k₀ ⬝ᵥ (nonvacSx i₀ *ᵥ x ω k₀)) P ∧
         ∫ ω, x ω k₀ ⬝ᵥ (nonvacSx i₀ *ᵥ x ω k₀) ∂P =
           stateCost P₀ (nonvacSx i₀) (ext₀ i₀).toAoiState) ∧
       (Integrable (fun ω ↦ u ω k₀ ⬝ᵥ (nonvacSu i₀ *ᵥ u ω k₀)) P ∧
         ∫ ω, u ω k₀ ⬝ᵥ (nonvacSu i₀ *ᵥ u ω k₀) ∂P =
           repairedCtrlCost P₀ (nonvacSu i₀) (ext₀ i₀) (γ₀ i₀ k₀))) ∧
      (let L₁ : ℕ := k₀ + 2
       let L₂ : ℕ := k₀ + 4
       let hL₁ : 1 ≤ L₁ := by omega
       let hL₂ : 1 ≤ L₂ := by omega
       let ϑ : ℝ := 1 / 32
       let π_trunc := countableMdpGreedyRule (truncMdpKernel nonvacNet L₁ hL₁)
         (truncMdpCost nonvacNet nonvacSx nonvacSu L₁) ϑ
       let π_mdp : WncsMdpState nonvacNet → SchedAction nonvacNet.N nonvacNet.M :=
         fun s ↦ π_trunc (clampTruncatedMdpState nonvacNet L₁ hL₁ s)
       let π := mdpCausalPolicy k₀ a₀ ext₀ π_mdp
       let σ :
           RandCausalMdpStrategy (WncsMdpState nonvacNet) (SchedAction nonvacNet.N nonvacNet.M) :=
         RandCausalMdpStrategy.ofStationary π_mdp
       let s_trunc₁ : TruncatedMdpState nonvacNet L₁ := clampTruncatedMdpState nonvacNet L₁ hL₁ ext₀
       let sm_red₁ : TruncatedReducedMdpState nonvacNet L₁ := fun i ↦ (s_trunc₁ i, .uplink)
       Summable (fun r : ℕ ↦ ϑ ^ r * ∑ i : Fin nonvacNet.N, ∫ ω in E₀,
           (clPlant π R (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) i (k₀ + r) ω ⬝ᵥ
             (nonvacSx i *ᵥ clPlant π R (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) i (k₀ + r) ω) +
            clControl π R (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) i (k₀ + r) ω ⬝ᵥ
             (nonvacSu i *ᵥ clControl π R (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) i (k₀ + r) ω)) ∂P) ∧
       Summable (fun r : ℕ ↦ ϑ ^ r * countableMdpStageCost (PMF.pure ext₀)
           (wncsMdpKernel nonvacNet) (wncsMdpCost nonvacNet nonvacSx nonvacSu) σ r) ∧
       (∑' r : ℕ, ϑ ^ r * ∑ i : Fin nonvacNet.N, ∫ ω in E₀,
           (clPlant π R (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) i (k₀ + r) ω ⬝ᵥ
             (nonvacSx i *ᵥ clPlant π R (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) i (k₀ + r) ω) +
            clControl π R (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) i (k₀ + r) ω ⬝ᵥ
             (nonvacSu i *ᵥ clControl π R (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) i (k₀ + r) ω)) ∂P =
         P.real E₀ * countableMdpDiscountedCost (PMF.pure ext₀) (wncsMdpKernel nonvacNet)
           (wncsMdpCost nonvacNet nonvacSx nonvacSu) ϑ σ) ∧
       countableMdpBellmanOp (truncMdpKernel nonvacNet L₁ hL₁)
           (truncMdpCost nonvacNet nonvacSx nonvacSu L₁) ϑ
           (countableMdpOptimalValue (truncMdpKernel nonvacNet L₁ hL₁)
             (truncMdpCost nonvacNet nonvacSx nonvacSu L₁) ϑ) =
         countableMdpOptimalValue (truncMdpKernel nonvacNet L₁ hL₁)
           (truncMdpCost nonvacNet nonvacSx nonvacSu L₁) ϑ ∧
       countableMdpBellmanQOp (truncMdpKernel nonvacNet L₁ hL₁)
           (truncMdpCost nonvacNet nonvacSx nonvacSu L₁) ϑ
           (countableMdpOptimalQValue (truncMdpKernel nonvacNet L₁ hL₁)
             (truncMdpCost nonvacNet nonvacSx nonvacSu L₁) ϑ) =
         countableMdpOptimalQValue (truncMdpKernel nonvacNet L₁ hL₁)
           (truncMdpCost nonvacNet nonvacSx nonvacSu L₁) ϑ ∧
       countableMdpDiscountedCost (PMF.pure s_trunc₁) (truncMdpKernel nonvacNet L₁ hL₁)
           (truncMdpCost nonvacNet nonvacSx nonvacSu L₁) ϑ
           (RandCausalMdpStrategy.ofStationary π_trunc) =
         countableMdpOptimalValue (truncMdpKernel nonvacNet L₁ hL₁)
           (truncMdpCost nonvacNet nonvacSx nonvacSu L₁) ϑ s_trunc₁ ∧
       (∀ t ≤ 2, countableMdpStageCost (PMF.pure s_trunc₁) (truncMdpKernel nonvacNet L₁ hL₁)
           (truncMdpCost nonvacNet nonvacSx nonvacSu L₁) (truncStrategy L₁ σ) t =
         countableMdpStageCost (PMF.pure ext₀) (wncsMdpKernel nonvacNet)
           (wncsMdpCost nonvacNet nonvacSx nonvacSu) σ t) ∧
       (∃ B : ℝ, (∀ s a, |truncMdpCost nonvacNet nonvacSx nonvacSu L₂ s a| ≤ B) ∧
         |countableMdpDiscountedCost (PMF.pure s_trunc₁) (truncMdpKernel nonvacNet L₁ hL₁)
             (truncMdpCost nonvacNet nonvacSx nonvacSu L₁) ϑ (truncStrategy L₁ σ) -
           countableMdpDiscountedCost (PMF.pure (clampTruncatedMdpState nonvacNet L₂ hL₂ ext₀))
             (truncMdpKernel nonvacNet L₂ hL₂)
             (truncMdpCost nonvacNet nonvacSx nonvacSu L₂) ϑ (truncStrategy L₂ σ)| ≤
           2 * B * ϑ ^ (L₁ + 1 - k₀) / (1 - ϑ)) ∧
       countableMdpBellmanQOp (truncReducedMdpKernel nonvacNet L₁ hL₁)
           (truncReducedMdpCost nonvacNet nonvacSx nonvacSu L₁) ϑ
           (countableMdpOptimalQValue (truncReducedMdpKernel nonvacNet L₁ hL₁)
             (truncReducedMdpCost nonvacNet nonvacSx nonvacSu L₁) ϑ) =
         countableMdpOptimalQValue (truncReducedMdpKernel nonvacNet L₁ hL₁)
           (truncReducedMdpCost nonvacNet nonvacSx nonvacSu L₁) ϑ ∧
       countableMdpDiscountedCost (PMF.pure sm_red₁) (truncReducedMdpKernel nonvacNet L₁ hL₁)
           (truncReducedMdpCost nonvacNet nonvacSx nonvacSu L₁) ϑ
           (RandCausalMdpStrategy.ofStationary
             (countableMdpGreedyRule (truncReducedMdpKernel nonvacNet L₁ hL₁)
               (truncReducedMdpCost nonvacNet nonvacSx nonvacSu L₁) ϑ)) =
         countableMdpOptimalValue (truncReducedMdpKernel nonvacNet L₁ hL₁)
           (truncReducedMdpCost nonvacNet nonvacSx nonvacSu L₁) ϑ sm_red₁ ∧
       countableMdpOptimalValue (truncMdpKernel nonvacNet L₁ hL₁)
           (truncMdpCost nonvacNet nonvacSx nonvacSu L₁) ϑ s_trunc₁ ≤
         countableMdpOptimalValue (truncReducedMdpKernel nonvacNet L₁ hL₁)
           (truncReducedMdpCost nonvacNet nonvacSx nonvacSu L₁) ϑ sm_red₁) := by
  have hκ : stabilityIndex nonvacNet < 1 := nonvacNet_stabilityIndex_lt_one
  obtain ⟨S, hSfin, π_stab, hStab⟩ := stabilizability_sufficient hκ
  obtain ⟨Ω, mΩ, P, R, hInit⟩ := exists_wncsRealization nonvacNet
  obtain ⟨k₀, a₀, β₀, γ₀, t₀, s₀, ext₀, E₀, hk₀_pos, hPre₀, hbds, hP_pos, hE₀_fac, hE₀_match⟩ :=
    exists_warmup_of_pos_probs R nonvacNet_pos_probs
  obtain ⟨Ccost, hcost⟩ := nonvacNet_wncsMdpCost_bound
  have hcardFull : Fintype.card (SchedAction nonvacNet.N nonvacNet.M) = 21 := by
    rw [card_schedAction]
    simp only [nonvacNet, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.choose, Nat.descFactorial]
  have hcardRed : Fintype.card (ReducedSchedAction nonvacNet.N nonvacNet.M) = 7 := by
    rw [card_reducedSchedAction]
    simp only [nonvacNet, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.choose, Nat.descFactorial]
  have hReach : Matrix.reachableSubmoduleUpTo (nonvacNet.plants ⟨0, nonvacNet.hN⟩).A
      (nonvacNet.plants ⟨0, nonvacNet.hN⟩).B (nonvacNet.plants ⟨0, nonvacNet.hN⟩).v = ⊤ :=
    (nonvacNet.plants ⟨0, nonvacNet.hN⟩).reachableSubmoduleUpTo_eq_top nonvacTwoPlant_isUnit_A
  refine ⟨S, hSfin, π_stab, Ω, mΩ, P, R, k₀, a₀, β₀, γ₀, t₀, s₀, ext₀, E₀,
    rfl, rfl, rfl, rfl, nonvacNet_not_noSpatialDiversity, posDef_nonvacSx, posDef_nonvacSu,
    hcardFull, hcardRed, hReach, hκ, hInit, hStab R hInit _ _, hk₀_pos, hPre₀, hP_pos, ?_, ?_⟩
  · dsimp only
    let i₀ : Fin nonvacNet.N := ⟨0, nonvacNet.hN⟩
    let P₀ := nonvacNet.plants i₀
    let tup ω k := detLoopTuple P₀ (R.x0 i₀ ω) (R.x0 i₀ ω - R.es0 i₀ ω) 0 0
      (fun t ↦ R.w i₀ t ω) (fun t ↦ R.v i₀ t ω) (β₀ i₀) (γ₀ i₀) k
    let x ω k := (tup ω k).1
    let xhat ω k := (tup ω k).2.2.1
    let u ω k := (tup ω k).2.2.2 ⟨0, P₀.hv⟩
    have hdet := fun ω ↦ detLoop_eq P₀ (R.x0 i₀ ω) (R.x0 i₀ ω - R.es0 i₀ ω) 0 0
      (fun t ↦ R.w i₀ t ω) (fun t ↦ R.v i₀ t ω) (β₀ i₀) (γ₀ i₀)
    have hx_eq : ∀ ω m, x ω m = plantState P₀ (R.x0 i₀ ω) (u ω) (fun q ↦ R.w i₀ q ω) m :=
      fun ω m ↦ (hdet ω).1 m
    have hxhat_eq : ∀ ω m, xhat ω m = remoteEstimate P₀ (R.x0 i₀ ω)
        (R.x0 i₀ ω - R.es0 i₀ ω) 0 (u ω) (fun q ↦ R.w i₀ q ω) (fun q ↦ R.v i₀ q ω) (β₀ i₀) m :=
      fun ω m ↦ (hdet ω).2.2.1 m
    have hu_eq : ∀ ω m, u ω m = appliedControl P₀ 0 (xhat ω) (γ₀ i₀) m :=
      fun ω m ↦ (hdet ω).2.2.2 m
    exact ⟨proposition_one_repaired R i₀ (nonvacSx i₀) 0 0 (β₀ i₀) (γ₀ i₀) x xhat u
        hx_eq hxhat_eq hu_eq (ValidCovHistory.to_truncate (hPre₀ i₀)),
      proposition_two_repaired R i₀ (nonvacSu i₀) 0 0 (β₀ i₀) (γ₀ i₀) xhat u
        hxhat_eq hu_eq (hPre₀ i₀)⟩
  · intro L₁ L₂ hL₁ hL₂ ϑ π_trunc π_mdp π σ s_trunc₁ sm_red₁
    have hϑ_pos : 0 < ϑ := by norm_num [ϑ]
    have hϑ₀ : (0 : ℝ) ≤ ϑ := hϑ_pos.le
    have hϑ₁ : ϑ < 1 := by norm_num [ϑ]
    have hs1 : ∀ i, (∀ j, 1 ≤ (ext₀ i).tau j) ∧ (∀ j, 1 ≤ (ext₀ i).eta j) := fun i ↦
      ⟨fun j ↦ (hbds i).1 j |>.1, fun j ↦ (hbds i).2 j |>.1⟩
    have hsM : ∀ i, (∀ j, (ext₀ i).tau j ≤ k₀) ∧ (∀ j, (ext₀ i).eta j ≤ k₀) := fun i ↦
      ⟨fun j ↦ (hbds i).1 j |>.2, fun j ↦ (hbds i).2 j |>.2⟩
    have heq := wncsEtdc_cond_eq_mdpDiscountedCost R hInit nonvacSx nonvacSu
      (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) k₀ a₀ β₀ γ₀ t₀ s₀ ext₀ hPre₀ E₀ hE₀_fac hE₀_match
      π_mdp ϑ hϑ_pos hϑ₁ hP_pos
    have hsum_mdp : Summable fun r : ℕ ↦ ϑ ^ r * countableMdpStageCost (PMF.pure ext₀)
        (wncsMdpKernel nonvacNet) (wncsMdpCost nonvacNet nonvacSx nonvacSu) σ r :=
      (summable_mdpStageCost_of_coord_bound nonvacSx nonvacSu hk₀_pos hs1 hsM
        (by norm_num : (0 : ℝ) ≤ 24) hϑ₀ (by norm_num [ϑ] : ϑ * (24 : ℝ) < 1) hcost σ).2
    refine ⟨heq.1.mpr hsum_mdp, hsum_mdp, heq.2,
      truncMdp_bellman_optimalValue nonvacNet nonvacSx nonvacSu L₁ hL₁ hϑ₀ hϑ₁,
      truncMdp_bellmanQ_optimalQValue nonvacNet nonvacSx nonvacSu L₁ hL₁ hϑ₀ hϑ₁,
      truncMdp_discountedCost_greedyRule nonvacNet nonvacSx nonvacSu L₁ hL₁ hϑ₀ hϑ₁ s_trunc₁,
      fun t ht ↦ truncMdp_stageCost_eq_full_of_le nonvacSx nonvacSu hk₀_pos hL₁ hs1 hsM σ t
        (by dsimp only [L₁]; omega),
      ?_,
      truncReducedMdp_bellmanQ_optimalQValue nonvacNet nonvacSx nonvacSu L₁ hL₁ hϑ₀ hϑ₁,
      truncReducedMdp_discountedCost_greedyRule nonvacNet nonvacSx nonvacSu L₁ hL₁ hϑ₀ hϑ₁
        sm_red₁,
      ?_⟩
    · simpa only [L₁, L₂] using
        abs_truncMdpDiscountedCost_sub_le nonvacSx nonvacSu hk₀_pos
          (by dsimp only [L₁]; omega) (by dsimp only [L₁, L₂]; omega) hϑ₀ hϑ₁ hs1 hsM σ
    · have hdom := truncMdp_optimalValue_le_truncReducedMdp nonvacNet nonvacSx nonvacSu L₁ hL₁
        hϑ₀ hϑ₁ sm_red₁
      simpa only [sm_red₁] using hdom

/-- **Remark 1 (disturbance-free $v_i$-step deadbeat zeroing, `Manuscript.tex:295–299`)**: if the
remote estimate at time $0$ is exact ($\hat{\mathbf{x}}_0 = \mathbf{x}_0$) and the plant is
disturbance-free ($\mathbf{w} = 0$), applying all $v_i$ commands of `predictiveCmd P x₀` drives
`plantState P x₀ u 0 P.v` to `0`. -/
theorem plantState_deadbeat_zero (P : LinearPlant) (x₀ : Fin P.n → ℝ) :
    let u : ℕ → Fin P.m → ℝ := fun t ↦ if ht : t < P.v then predictiveCmd P x₀ ⟨t, ht⟩ else 0
    plantState P x₀ u 0 P.v = 0 := by
  intro u
  have hpow : ∀ t ≤ P.v, plantState P x₀ u 0 t = (P.phi ^ t) *ᵥ x₀ := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      rw [plantState_succ, ih (by omega), Pi.zero_apply, add_zero]
      have hu : u t = (P.Ktilde * P.phi ^ t) *ᵥ x₀ := by
        simp [u, show t < P.v by omega, predictiveCmd_apply]
      rw [hu, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc P.B P.Ktilde (P.phi ^ t),
        ← add_mulVec, ← Matrix.add_mul, ← LinearPlant.phi_def, ← pow_succ']
  rw [hpow P.v le_rfl, P.phi_pow_v, zero_mulVec]

end NonVacuityWitness

end Papers.arxiv_2109_12562

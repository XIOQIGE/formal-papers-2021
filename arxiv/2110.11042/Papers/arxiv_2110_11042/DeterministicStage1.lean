module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alka Arya, Shubham Singh, "A New Robust
   Network Slack Based Measure Model", arXiv:2110.11042, https://arxiv.org/abs/2110.11042.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11042.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Deterministic Stage 1 SBM Models and Basic SBM Equivalence

Formalizes Tone's Table 1 Charnes–Cooper equivalence and slack characterization (§2.1), Stage 1
scaling and LP equivalence chain (`mod1` ↔ `mod3` ↔ `mod4` ↔ `mod02` ↔ `mod04` ↔ `mod004`),
the literal `mod5`/`mod6` unindexed dual mismatch witness, Stage 1 efficiency bounds (`Thm.effi1`),
and a non-degenerate `Fin 2` witness for Arya and Singh (`arXiv:2110.11042`, §2.1 & §3.1).
-/

public section

namespace Papers.arxiv_2110_11042

open Matrix PaperLib.Optimization
open scoped BigOperators

private lemma eq_of_sum_le {ι : Type*} [Fintype ι] {f g : ι → ℝ} (hle : ∀ i, f i ≤ g i)
    (hsum : ∑ i, g i ≤ ∑ i, f i) (i : ι) : f i = g i := by
  have hfg : ∑ j, f j ≤ ∑ j, g j := Finset.sum_le_sum fun j _ ↦ hle j
  have heq : ∑ j, (g j - f j) = 0 := by rw [Finset.sum_sub_distrib]; linarith
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hle j)).mp heq i
    (Finset.mem_univ i)
  linarith

private lemma sum_mul_single {m n : ℕ} (a : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (k : Fin n) : ∑ j : Fin n, a i j * (Pi.single k (1 : ℝ) : Fin n → ℝ) j = a i k := by
  simp [Pi.single_apply]

/-! ### 1. Preliminaries: Table 1 Charnes–Cooper Equivalence and SBM Efficiency -/

section PreliminariesBasicSBM

/-- Canonical self-evaluation feasible point `(e_k, 0, 0)` for Tone's Table 1 basic SBM. -/
def basicSBMSelfEval (m n s : ℕ) (k : Fin n) : BasicSBMVar n m s := (Pi.single k (1 : ℝ), 0, 0)

lemma basicSBMSelfEval_def (m n s : ℕ) (k : Fin n) :
    basicSBMSelfEval m n s k = (Pi.single k (1 : ℝ), 0, 0) := by rfl

/-- Self-evaluation `(e_k, 0, 0)` is unconditionally feasible for Table 1 basic SBM. -/
theorem basicSBMSelfEval_mem_basicSBMFeasible {m n s : ℕ}
    (x : Matrix (Fin m) (Fin n) ℝ) (y : Matrix (Fin s) (Fin n) ℝ) (k : Fin n) :
    basicSBMSelfEval m n s k ∈ basicSBMFeasible x y k := by
  rw [mem_basicSBMFeasible_iff]
  refine ⟨fun j ↦ ?_, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
    fun i ↦ by simp [basicSBMSelfEval, sum_mul_single],
    fun r ↦ by simp [basicSBMSelfEval, sum_mul_single],
    by simp [basicSBMSelfEval], by simp [basicSBMSelfEval]⟩
  change 0 ≤ (Pi.single k (1 : ℝ) : Fin n → ℝ) j; simp [Pi.single_apply]; split_ifs <;> norm_num

/-- Basic SBM objective at self-evaluation equals `1`. -/
@[simp, grind =] theorem basicSBMObj_basicSBMSelfEval {m n s : ℕ}
    (x : Matrix (Fin m) (Fin n) ℝ) (y : Matrix (Fin s) (Fin n) ℝ) (k : Fin n) :
    basicSBMObj x y k (basicSBMSelfEval m n s k) = 1 := by
  rw [basicSBMObj_def, lfpObj_apply, basicSBMNumLin_apply, basicSBMDenLin_apply]
  simp [basicSBMSelfEval]

private lemma basicSBM_den_pos_of_mem {m n s : ℕ} {x : Matrix (Fin m) (Fin n) ℝ}
    {y : Matrix (Fin s) (Fin n) ℝ} {k : Fin n} {v : BasicSBMVar n m s}
    (hy : ∀ r : Fin s, 0 < y r k) (hv : v ∈ basicSBMFeasible x y k) :
    0 < basicSBMDenLin y k v + 1 := by
  rw [mem_basicSBMFeasible_iff] at hv; rw [basicSBMDenLin_apply]
  have hnn : 0 ≤ (∑ r : Fin s, v.2.2 r / y r k) / (s : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun r _ ↦ div_nonneg (hv.2.2.1 r) (hy r).le) (Nat.cast_nonneg s)
  linarith

/-- On `basicSBMFeasible` with `y · k > 0`, `basicSBMObj > 0` and equals `1 / basicSBMRecipObj`. -/
theorem basicSBMObj_pos_of_mem {m n s : ℕ} {x : Matrix (Fin m) (Fin n) ℝ}
    {y : Matrix (Fin s) (Fin n) ℝ} {k : Fin n} {v : BasicSBMVar n m s}
    (hy : ∀ r : Fin s, 0 < y r k) (hv : v ∈ basicSBMFeasible x y k) :
    0 < basicSBMObj x y k v ∧ basicSBMObj x y k v = 1 / basicSBMRecipObj x y k v := by
  have hnum : 0 < basicSBMNumLin x k v + 1 := denom_pos_of_mem_lfpFeasible
    (by rwa [basicSBMFeasible_def] at hv)
  rw [basicSBMObj_def, basicSBMRecipObj_def, lfpObj_apply, lfpObj_apply]
  exact ⟨div_pos hnum (basicSBM_den_pos_of_mem hy hv), (one_div_div _ _).symm⟩

/-- Charnes–Cooper LP objective along `charnesCooperMap` matches `basicSBMRecipObj`. -/
theorem basicSBM_charnesCooperObj_map {m n s : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (y : Matrix (Fin s) (Fin n) ℝ) (k : Fin n) (v : BasicSBMVar n m s) :
    charnesCooperObj (basicSBMDenLin y k) 1 (charnesCooperMap (basicSBMNumLin x k) 1 v) =
      basicSBMRecipObj x y k v := by
  rw [basicSBMRecipObj_def]
  exact charnesCooperObj_charnesCooperMap (basicSBMDenLin y k)
    (basicSBMNumLin x k) 1 1 v

/-- Inverse Charnes–Cooper recovery for Table 1 basic SBM via `Optimization.lfpObj_inv`. -/
theorem basicSBM_recipObj_charnesCooperInv {m n s : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (y : Matrix (Fin s) (Fin n) ℝ) (k : Fin n) {p : BasicSBMVar n m s × ℝ}
    (hp : p ∈ charnesCooperFeasible (basicSBMCone n m s) (basicSBMConstraintLin x y)
      (basicSBMConstraintRhs x y k) (basicSBMNumLin x k) 1) :
    basicSBMRecipObj x y k (charnesCooperInv p) = charnesCooperObj (basicSBMDenLin y k) 1 p := by
  rw [basicSBMRecipObj_def]; exact lfpObj_inv hp

/-- Bundled Charnes–Cooper bijection between Table 1 fractional and LP feasible sets. -/
noncomputable def basicSBM_charnesCooperEquiv {m n s : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (y : Matrix (Fin s) (Fin n) ℝ) (k : Fin n) :
    basicSBMFeasible x y k ≃
      charnesCooperFeasible (basicSBMCone n m s) (basicSBMConstraintLin x y)
        (basicSBMConstraintRhs x y k) (basicSBMNumLin x k) 1 :=
  ((Equiv.refl (BasicSBMVar n m s)).subtypeEquiv fun _ ↦
    by rw [basicSBMFeasible_def]; rfl).trans
    (charnesCooperEquiv (basicSBMCone n m s) (basicSBMConstraintLin x y)
      (basicSBMConstraintRhs x y k) (basicSBMNumLin x k) 1 (basicSBMCone_smul_mem (n := n)))

@[simp, grind =] lemma basicSBM_charnesCooperEquiv_apply {m n s : ℕ}
    (x : Matrix (Fin m) (Fin n) ℝ) (y : Matrix (Fin s) (Fin n) ℝ) (k : Fin n)
    (v : basicSBMFeasible x y k) :
    (basicSBM_charnesCooperEquiv x y k v : BasicSBMVar n m s × ℝ) =
      charnesCooperMap (basicSBMNumLin x k) 1 v := by
  simp [basicSBM_charnesCooperEquiv, charnesCooperEquiv_apply]

@[simp, grind =] lemma basicSBM_charnesCooperEquiv_symm_apply {m n s : ℕ}
    (x : Matrix (Fin m) (Fin n) ℝ) (y : Matrix (Fin s) (Fin n) ℝ) (k : Fin n)
    (p : charnesCooperFeasible (basicSBMCone n m s) (basicSBMConstraintLin x y)
      (basicSBMConstraintRhs x y k) (basicSBMNumLin x k) 1) :
    ((basicSBM_charnesCooperEquiv x y k).symm p : BasicSBMVar n m s) = charnesCooperInv p := by
  simp [basicSBM_charnesCooperEquiv, charnesCooperEquiv_symm_apply]

/-- Exact Table 1 Charnes–Cooper equivalence: minimizing `basicSBMObj` over `basicSBMFeasible`
iff maximizing `charnesCooperObj` over `charnesCooperFeasible`. -/
theorem isMinOn_basicSBMObj_iff_charnesCooper {m n s : ℕ}
    {x : Matrix (Fin m) (Fin n) ℝ} {y : Matrix (Fin s) (Fin n) ℝ} {k : Fin n}
    (hy : ∀ r : Fin s, 0 < y r k) {v : BasicSBMVar n m s} (hv : v ∈ basicSBMFeasible x y k) :
    IsMinOn (basicSBMObj x y k) (basicSBMFeasible x y k) v ↔
      IsMaxOn (charnesCooperObj (basicSBMDenLin y k) 1)
        (charnesCooperFeasible (basicSBMCone n m s) (basicSBMConstraintLin x y)
          (basicSBMConstraintRhs x y k) (basicSBMNumLin x k) 1)
        (charnesCooperMap (basicSBMNumLin x k) 1 v) := by
  have hrecip : ∀ {u}, u ∈ basicSBMFeasible x y k → 0 < basicSBMRecipObj x y k u := fun hu ↦ by
    have hpos := (basicSBMObj_pos_of_mem hy hu).1
    rw [(basicSBMObj_pos_of_mem hy hu).2] at hpos; exact one_div_pos.mp hpos
  have hmin_max : IsMinOn (basicSBMObj x y k) (basicSBMFeasible x y k) v ↔
      IsMaxOn (basicSBMRecipObj x y k) (basicSBMFeasible x y k) v := by
    simp only [isMinOn_iff, isMaxOn_iff]; refine forall₂_congr fun u hu ↦ ?_
    rw [(basicSBMObj_pos_of_mem hy hv).2, (basicSBMObj_pos_of_mem hy hu).2]
    exact one_div_le_one_div (hrecip hv) (hrecip hu)
  rw [hmin_max, basicSBMRecipObj_def, basicSBMFeasible_def]
  exact isMaxOn_lfpObj_iff_charnesCooper (basicSBMCone_smul_mem (n := n)) v

/-- Any Table 1 minimizer satisfies `basicSBMObj ≤ 1`. -/
theorem basicSBMObj_le_one_of_isMinOn {m n s : ℕ} {x : Matrix (Fin m) (Fin n) ℝ}
    {y : Matrix (Fin s) (Fin n) ℝ} {k : Fin n} {v : BasicSBMVar n m s}
    (hmin : IsMinOn (basicSBMObj x y k) (basicSBMFeasible x y k) v) :
    basicSBMObj x y k v ≤ 1 := by
  simpa using hmin (basicSBMSelfEval_mem_basicSBMFeasible x y k)

/-- Any feasible Table 1 minimizer with positive target outputs has efficiency in `(0, 1]`. -/
theorem basicSBMObj_mem_Ioc_of_isMinOn {m n s : ℕ} {x : Matrix (Fin m) (Fin n) ℝ}
    {y : Matrix (Fin s) (Fin n) ℝ} {k : Fin n} {v : BasicSBMVar n m s}
    (hy : ∀ r : Fin s, 0 < y r k) (hv : v ∈ basicSBMFeasible x y k)
    (hmin : IsMinOn (basicSBMObj x y k) (basicSBMFeasible x y k) v) :
    basicSBMObj x y k v ∈ Set.Ioc 0 1 :=
  ⟨(basicSBMObj_pos_of_mem hy hv).1, basicSBMObj_le_one_of_isMinOn hmin⟩

/-- Tone's Table 1 efficiency characterization: `basicSBMObj = 1` iff all slacks vanish. -/
theorem basicSBMObj_eq_one_iff_slacks_zero {m n s : ℕ} {x : Matrix (Fin m) (Fin n) ℝ}
    {y : Matrix (Fin s) (Fin n) ℝ} {k : Fin n} {v : BasicSBMVar n m s}
    (hv : v ∈ basicSBMFeasible x y k) (hm : 0 < m) (hs : 0 < s)
    (hx : ∀ i : Fin m, 0 < x i k) (hy : ∀ r : Fin s, 0 < y r k) :
    basicSBMObj x y k v = 1 ↔ (∀ i : Fin m, v.2.1 i = 0) ∧ (∀ r : Fin s, v.2.2 r = 0) := by
  have hden := basicSBM_den_pos_of_mem hy hv
  rw [mem_basicSBMFeasible_iff] at hv
  rw [basicSBMObj_def, lfpObj_apply, basicSBMNumLin_apply, basicSBMDenLin_apply]
  rw [basicSBMDenLin_apply] at hden
  have hA_nn : 0 ≤ (∑ i : Fin m, v.2.1 i / x i k) / (m : ℝ) := div_nonneg
    (Finset.sum_nonneg fun i _ ↦ div_nonneg (hv.2.1 i) (hx i).le) (Nat.cast_nonneg m)
  have hB_nn : 0 ≤ (∑ r : Fin s, v.2.2 r / y r k) / (s : ℝ) := div_nonneg
    (Finset.sum_nonneg fun r _ ↦ div_nonneg (hv.2.2.1 r) (hy r).le) (Nat.cast_nonneg s)
  constructor
  · intro heq; rw [div_eq_one_iff_eq hden.ne'] at heq
    have hA0 : ∑ i : Fin m, v.2.1 i / x i k = 0 :=
      (div_eq_zero_iff.mp (by linarith)).resolve_right (Nat.cast_ne_zero.mpr hm.ne')
    have hB0 : ∑ r : Fin s, v.2.2 r / y r k = 0 :=
      (div_eq_zero_iff.mp (by linarith)).resolve_right (Nat.cast_ne_zero.mpr hs.ne')
    refine ⟨fun i ↦ (div_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        div_nonneg (hv.2.1 j) (hx j).le).mp hA0 i (Finset.mem_univ i))).resolve_right (hx i).ne',
      fun r ↦ (div_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        div_nonneg (hv.2.2.1 j) (hy j).le).mp hB0 r (Finset.mem_univ r))).resolve_right
        (hy r).ne'⟩
  · rintro ⟨hi, hr⟩; simp [hi, hr]

end PreliminariesBasicSBM

/-! ### 2. Stage 1 Scaling, Equivalence Chain, and Dual Indexing Analysis -/

section Stage1Equivalences

/-- Positive homogeneous scaling `(t p₁, t λ', t S⁻, t S_d)` of a `Stage1Point`. -/
def scaleStage1Point (t : ℝ) {m D n : ℕ} (s : Stage1Point m D n) : Stage1Point m D n :=
  ⟨t * s.p, fun j ↦ t * s.lam j, fun i ↦ t * s.sMinus i, fun d ↦ t * s.sInt d⟩

lemma scaleStage1Point_def (t : ℝ) {m D n : ℕ} (s : Stage1Point m D n) :
    scaleStage1Point t s =
      ⟨t * s.p, fun j ↦ t * s.lam j, fun i ↦ t * s.sMinus i, fun d ↦ t * s.sInt d⟩ := by rfl

@[simp] lemma scaleStage1Point_one {m D n : ℕ} (s : Stage1Point m D n) :
    scaleStage1Point 1 s = s := by ext <;> simp [scaleStage1Point]

/-- Stage 1 objective scales linearly under `scaleStage1Point`. -/
@[simp, grind =] theorem stage1Obj_scaleStage1Point (t : ℝ) {m D n : ℕ}
    (z : Matrix (Fin D) (Fin n) ℝ) (k : Fin n) (s : Stage1Point m D n) :
    stage1Obj z k (scaleStage1Point t s) = t * stage1Obj z k s := by
  rw [stage1Obj_def, stage1Obj_def]
  simp only [scaleStage1Point, mul_div_assoc, ← Finset.mul_sum]; ring

/-- Canonical Stage 1 self-evaluation point `(1, e_k, 0, 0)`. -/
def stage1PointSelfEval (m D n : ℕ) (k : Fin n) : Stage1Point m D n :=
  ⟨1, Pi.single k (1 : ℝ), 0, 0⟩

lemma stage1PointSelfEval_def (m D n : ℕ) (k : Fin n) :
    stage1PointSelfEval m D n k = ⟨1, Pi.single k (1 : ℝ), 0, 0⟩ := by rfl

/-- Canonical Stage 1 epigraph self-evaluation point `(1, 1, e_k, 0, 0, 0, 0)`. -/
def stage1SelfEval (m D n : ℕ) (k : Fin n) : Stage1EpigraphPoint m D n :=
  ⟨1, 1, Pi.single k (1 : ℝ), 0, 0, 0, 0⟩

lemma stage1SelfEval_def (m D n : ℕ) (k : Fin n) :
    stage1SelfEval m D n k = ⟨1, 1, Pi.single k (1 : ℝ), 0, 0, 0, 0⟩ := by rfl

/-- Stage 1 self-evaluation point `stage1PointSelfEval` is unconditionally feasible in `mod1`. -/
theorem stage1PointSelfEval_feasible_mod1 {m D n : ℕ}
    (x : Matrix (Fin m) (Fin n) ℝ) (z : Matrix (Fin D) (Fin n) ℝ) (k : Fin n) :
    IsFeasibleMod1 x z k (stage1PointSelfEval m D n k) := by
  rw [isFeasibleMod1_iff, isFeasibleMod3_iff]
  refine ⟨by simp [stage1PointSelfEval],
    fun i ↦ by simp [stage1PointSelfEval, sum_mul_single],
    fun d ↦ by simp [stage1PointSelfEval, sum_mul_single],
    by simp [stage1PointSelfEval], zero_lt_one,
    fun j ↦ ?_, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  change 0 ≤ (Pi.single k (1 : ℝ) : Fin n → ℝ) j; simp [Pi.single_apply]; split_ifs <;> norm_num

/-- Stage 1 objective at self-evaluation point `stage1PointSelfEval` equals `1`. -/
@[simp, grind =] theorem stage1Obj_stage1PointSelfEval {m D n : ℕ}
    (z : Matrix (Fin D) (Fin n) ℝ) (k : Fin n) :
    stage1Obj z k (stage1PointSelfEval m D n k) = 1 := by
  rw [stage1Obj_def]; simp [stage1PointSelfEval]

private noncomputable def mod4Lhs {m D n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ) (k : Fin n)
    (s : Stage1Point m D n) : ℝ :=
  s.p - (∑ i : Fin m, s.sMinus i / x i k) / (m : ℝ)

private lemma sum_mul_scale {n : ℕ} (f g : Fin n → ℝ) (α : ℝ) :
    ∑ j : Fin n, f j * (α * g j) = α * ∑ j : Fin n, f j * g j := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm (f j) α (g j)

private lemma isFeasibleMod3_scale_iff {t α : ℝ} (hα : 0 < α) {m D n : ℕ}
    {x : Matrix (Fin m) (Fin n) ℝ} {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n}
    {s : Stage1Point m D n} :
    IsFeasibleMod3 t x z k s ↔ IsFeasibleMod3 (α * t) x z k (scaleStage1Point α s) := by
  rw [isFeasibleMod3_iff, isFeasibleMod3_iff]
  simp only [scaleStage1Point, sum_mul_scale, ← Finset.mul_sum, mul_div_assoc]
  have hnorm : α * s.p - α * ((∑ i : Fin m, s.sMinus i / x i k) / (m : ℝ)) = α * t ↔
      s.p - (∑ i : Fin m, s.sMinus i / x i k) / (m : ℝ) = t := by
    rw [← mul_sub, mul_right_inj' hα.ne']
  have hx_eq (i : Fin m) : α * s.p * x i k = α * (∑ j, x i j * s.lam j) + α * s.sMinus i ↔
      s.p * x i k = (∑ j, x i j * s.lam j) + s.sMinus i := by
    rw [mul_assoc α, ← mul_add, mul_right_inj' hα.ne']
  have hz_eq (d : Fin D) : α * s.p * z d k = α * (∑ j, z d j * s.lam j) - α * s.sInt d ↔
      s.p * z d k = (∑ j, z d j * s.lam j) - s.sInt d := by
    rw [mul_assoc α, ← mul_sub, mul_right_inj' hα.ne']
  rw [hnorm, mul_right_inj' hα.ne']
  simp_rw [hx_eq, hz_eq, mul_pos_iff_of_pos_left hα, mul_nonneg_iff_of_pos_left hα]

/-- Feasibility equivalence between `mod1` and `mod3` under positive `t`-scaling. -/
theorem isFeasibleMod1_iff_isFeasibleMod3_scale {t : ℝ} (ht : 0 < t) {m D n : ℕ}
    {x : Matrix (Fin m) (Fin n) ℝ} {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n}
    {s : Stage1Point m D n} :
    IsFeasibleMod1 x z k s ↔ IsFeasibleMod3 t x z k (scaleStage1Point t s) := by
  rw [isFeasibleMod1_iff]; simpa [mul_one] using isFeasibleMod3_scale_iff (t := 1) ht (s := s)

/-- Optimality equivalence between `mod1` and `mod3` under positive `t`-scaling (repairing the
`p₁` component omitted from the source scaling tuple). -/
theorem isOptimalMod1_iff_isOptimalMod3 {t : ℝ} (ht : 0 < t) {m D n : ℕ}
    {x : Matrix (Fin m) (Fin n) ℝ} {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n}
    {s : Stage1Point m D n} :
    IsOptimalMod1 x z k s ↔ IsOptimalMod3 t x z k (scaleStage1Point t s) := by
  have hcancel : ∀ u : Stage1Point m D n, scaleStage1Point t (scaleStage1Point t⁻¹ u) = u :=
    fun u ↦ by ext <;> simp [scaleStage1Point, ← mul_assoc, mul_inv_cancel₀ ht.ne']
  rw [isOptimalMod1_iff, isOptimalMod3_iff]; constructor
  · rintro ⟨hfeas, hopt⟩
    refine ⟨(isFeasibleMod1_iff_isFeasibleMod3_scale ht).mp hfeas, fun s' hs' ↦ ?_⟩
    have hs'' : IsFeasibleMod1 x z k (scaleStage1Point t⁻¹ s') := by
      rw [isFeasibleMod1_iff_isFeasibleMod3_scale ht, hcancel]; exact hs'
    have hle := mul_le_mul_of_nonneg_left (hopt _ hs'') ht.le
    rwa [← stage1Obj_scaleStage1Point, hcancel, ← stage1Obj_scaleStage1Point] at hle
  · rintro ⟨hfeas, hopt⟩
    refine ⟨(isFeasibleMod1_iff_isFeasibleMod3_scale ht).mpr hfeas, fun s' hs' ↦ ?_⟩
    have hle := hopt _ ((isFeasibleMod1_iff_isFeasibleMod3_scale ht).mp hs')
    rw [stage1Obj_scaleStage1Point, stage1Obj_scaleStage1Point] at hle
    exact le_of_mul_le_mul_left hle ht

private def addStage1Point {m D n : ℕ} (s₁ s₂ : Stage1Point m D n) : Stage1Point m D n :=
  ⟨s₁.p + s₂.p, fun j ↦ s₁.lam j + s₂.lam j, fun i ↦ s₁.sMinus i + s₂.sMinus i,
    fun d ↦ s₁.sInt d + s₂.sInt d⟩

private lemma stage1Obj_pos_of_pos {m D n : ℕ} {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n}
    (hz : ∀ d : Fin D, 0 < z d k) {s : Stage1Point m D n} (hp : 0 < s.p)
    (hsi : ∀ d : Fin D, 0 ≤ s.sInt d) : 0 < stage1Obj z k s := by
  rw [stage1Obj_def]
  have hnn : 0 ≤ (∑ d : Fin D, s.sInt d / z d k) / (D : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun d _ ↦ div_nonneg (hsi d) (hz d).le) (Nat.cast_nonneg D)
  linarith

private lemma isFeasibleMod4_add {t₁ t₂ : ℝ} {m D n : ℕ} {x : Matrix (Fin m) (Fin n) ℝ}
    {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n} {s₁ s₂ : Stage1Point m D n}
    (h1 : IsFeasibleMod4 t₁ x z k s₁) (h2 : IsFeasibleMod4 t₂ x z k s₂) :
    IsFeasibleMod4 (t₁ + t₂) x z k (addStage1Point s₁ s₂) := by
  rw [isFeasibleMod4_iff] at h1 h2 ⊢
  refine ⟨?_, fun i ↦ ?_, fun d ↦ ?_, ?_, add_pos h1.2.2.2.2.1 h2.2.2.2.2.1,
    fun j ↦ add_nonneg (h1.2.2.2.2.2.1 j) (h2.2.2.2.2.2.1 j),
    fun i ↦ add_nonneg (h1.2.2.2.2.2.2.1 i) (h2.2.2.2.2.2.2.1 i),
    fun d ↦ add_nonneg (h1.2.2.2.2.2.2.2 d) (h2.2.2.2.2.2.2.2 d)⟩
  · simp only [addStage1Point, add_div, Finset.sum_add_distrib]; linarith [h1.1, h2.1]
  · simp only [addStage1Point, mul_add, Finset.sum_add_distrib]; linarith [h1.2.1 i, h2.2.1 i]
  · simp only [addStage1Point, mul_add, Finset.sum_add_distrib]; linarith [h1.2.2.1 d, h2.2.2.1 d]
  · simp only [addStage1Point, Finset.sum_add_distrib, h1.2.2.2.1, h2.2.2.2.1]

private lemma scale_to_mod3_of_mod4_pos {t : ℝ} {m D n : ℕ}
    {x : Matrix (Fin m) (Fin n) ℝ} {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n}
    {s : Stage1Point m D n} (hs : IsFeasibleMod4 t x z k s) (hpos : 0 < mod4Lhs x k s) :
    IsFeasibleMod3 t x z k (scaleStage1Point (t / mod4Lhs x k s) s) := by
  have hα : 0 < t / mod4Lhs x k s := div_pos (lt_of_lt_of_le hpos (isFeasibleMod4_iff.mp hs).1) hpos
  have h3 := (isFeasibleMod3_scale_iff hα).mp
    (isFeasibleMod3_iff.mpr ⟨rfl, (isFeasibleMod4_iff.mp hs).2⟩)
  change IsFeasibleMod3 (t / mod4Lhs x k s * mod4Lhs x k s) x z k _ at h3
  rwa [div_mul_cancel₀ t hpos.ne'] at h3

/-- Stage 1 inequality-normalized Model `mod4` (``) is equivalent to `mod3` for
`0 < t` and `z · k > 0`, proved via homogeneous scaling and cone-recession perturbation. -/
theorem theorem_mod4_equiv {t : ℝ} (ht : 0 < t) {m D n : ℕ}
    {x : Matrix (Fin m) (Fin n) ℝ} {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n}
    (hz : ∀ d : Fin D, 0 < z d k) {s : Stage1Point m D n} :
    IsOptimalMod3 t x z k s ↔ IsOptimalMod4 t x z k s := by
  rw [isOptimalMod3_iff, isOptimalMod4_iff]; constructor
  · rintro ⟨hfeas3, hopt3⟩
    have h4 : IsFeasibleMod4 t x z k s :=
      isFeasibleMod4_iff.mpr ⟨(isFeasibleMod3_iff.mp hfeas3).1.le, (isFeasibleMod3_iff.mp hfeas3).2⟩
    refine ⟨h4, fun s' hs' ↦ ?_⟩
    have hs'4 := isFeasibleMod4_iff.mp hs'
    have hobj_s' := stage1Obj_pos_of_pos hz hs'4.2.2.2.2.1 hs'4.2.2.2.2.2.2.2
    have hobj_s := stage1Obj_pos_of_pos hz (isFeasibleMod3_iff.mp hfeas3).2.2.2.2.1
      (isFeasibleMod3_iff.mp hfeas3).2.2.2.2.2.2.2
    by_cases hpos : 0 < mod4Lhs x k s'
    · have hle := hopt3 _ (scale_to_mod3_of_mod4_pos hs' hpos)
      rw [stage1Obj_scaleStage1Point] at hle
      exact (le_mul_of_one_le_left hobj_s'.le ((one_le_div hpos).mpr hs'4.1)).trans hle
    · exfalso; push Not at hpos
      let r : ℝ := t / (2 * (1 - mod4Lhs x k s'))
      have hr_pos : 0 < r := div_pos ht (by linarith)
      let mix := addStage1Point s (scaleStage1Point r s')
      have hs_lhs : mod4Lhs x k s = t := (isFeasibleMod3_iff.mp hfeas3).1
      have hterm : r * (-mod4Lhs x k s') < t / 2 := by
        dsimp [r]; rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by linarith) two_pos]; nlinarith
      have hmix_lhs : mod4Lhs x k mix = t + r * mod4Lhs x k s' := by
        dsimp [mod4Lhs] at hs_lhs ⊢
        simp only [mix, addStage1Point, scaleStage1Point, add_div, mul_div_assoc,
          Finset.sum_add_distrib, ← Finset.mul_sum]; linarith
      have hmix_pos : 0 < mod4Lhs x k mix := by linarith
      have hmix_le : mod4Lhs x k mix ≤ t := by nlinarith
      have hmix4 : IsFeasibleMod4 t x z k mix := by
        have h3 := (isFeasibleMod3_scale_iff hr_pos).mp (isFeasibleMod3_iff.mpr ⟨rfl, hs'4.2⟩)
        rw [isFeasibleMod3_iff] at h3
        have hm := isFeasibleMod4_iff.mp (isFeasibleMod4_add h4 (isFeasibleMod4_iff.mpr
          ⟨h3.1.le.trans (mul_le_mul_of_nonneg_left hs'4.1 hr_pos.le), h3.2⟩))
        exact isFeasibleMod4_iff.mpr ⟨hmix_le, hm.2⟩
      have hle := hopt3 _ (scale_to_mod3_of_mod4_pos hmix4 hmix_pos)
      have hobj_mix : stage1Obj z k mix = stage1Obj z k s + r * stage1Obj z k s' := by
        simp only [stage1Obj_def, mix, addStage1Point, scaleStage1Point, add_div, mul_div_assoc,
          Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      rw [stage1Obj_scaleStage1Point, hobj_mix] at hle
      have hgt : stage1Obj z k s < stage1Obj z k s + r * stage1Obj z k s' := by
        linarith [mul_pos hr_pos hobj_s']
      linarith [le_mul_of_one_le_left (lt_trans hobj_s hgt).le ((one_le_div hmix_pos).mpr hmix_le)]
  · rintro ⟨hfeas4, hopt4⟩
    have hs4 := isFeasibleMod4_iff.mp hfeas4
    have hobj_s := stage1Obj_pos_of_pos hz hs4.2.2.2.2.1 hs4.2.2.2.2.2.2.2
    have h_eq : mod4Lhs x k s = t := by
      rcases lt_trichotomy (mod4Lhs x k s) t with hlt | heq | hgt
      · exfalso; by_cases hpos : 0 < mod4Lhs x k s
        · have hα_gt : 1 < t / mod4Lhs x k s := (one_lt_div hpos).mpr hlt
          have h3 := scale_to_mod3_of_mod4_pos hfeas4 hpos
          have hle := hopt4 _ (isFeasibleMod4_iff.mpr
            ⟨(isFeasibleMod3_iff.mp h3).1.le, (isFeasibleMod3_iff.mp h3).2⟩)
          rw [stage1Obj_scaleStage1Point] at hle; nlinarith
        · push Not at hpos
          let s₀ := scaleStage1Point t (stage1PointSelfEval m D n k)
          have hs₀ : IsFeasibleMod3 t x z k s₀ := (isFeasibleMod1_iff_isFeasibleMod3_scale ht).mp
            (stage1PointSelfEval_feasible_mod1 x z k)
          have hmix : IsFeasibleMod4 t x z k (addStage1Point s₀ s) := by
            simpa [add_zero] using isFeasibleMod4_add
              (isFeasibleMod4_iff.mpr ⟨(isFeasibleMod3_iff.mp hs₀).1.le,
                (isFeasibleMod3_iff.mp hs₀).2⟩) (isFeasibleMod4_iff.mpr ⟨hpos, hs4.2⟩)
          have hle := hopt4 _ hmix
          have hobj_mix : stage1Obj z k (addStage1Point s₀ s) =
              stage1Obj z k s₀ + stage1Obj z k s := by
            simp only [stage1Obj_def, addStage1Point, add_div, Finset.sum_add_distrib]; ring
          rw [hobj_mix, stage1Obj_scaleStage1Point, stage1Obj_stage1PointSelfEval, mul_one] at hle
          linarith
      · exact heq
      · exact absurd hgt (not_lt.mpr hs4.1)
    exact ⟨isFeasibleMod3_iff.mpr ⟨h_eq, hs4.2⟩,
      fun s' hs' ↦ hopt4 s' (isFeasibleMod4_iff.mpr
        ⟨(isFeasibleMod3_iff.mp hs').1.le, (isFeasibleMod3_iff.mp hs').2⟩)⟩

/-- Concrete `m = 2, D = 1, n = 2` witness showing that the literal summed dual constraints
in `mod5` / `mod6` break weak duality (`t * θ < stage1Obj`). -/
theorem exists_mod5_unindexed_dual_mismatch :
    ∃ (x : Matrix (Fin 2) (Fin 2) ℝ) (z : Matrix (Fin 1) (Fin 2) ℝ)
      (s : Stage1Point 2 1 2) (u : Fin 2 → ℝ) (v : Fin 1 → ℝ) (θ a : ℝ),
      (∀ i j, 0 < x i j) ∧ (∀ d j, 0 < z d j) ∧
      IsFeasibleMod3 1 x z 0 s ∧ 0 ≤ θ ∧
      (∀ i : Fin 2, (∑ i' : Fin 2, u i') + θ / ((2 : ℝ) * x i 0) ≤ 0) ∧
      (∀ d : Fin 1, (∑ d' : Fin 1, v d') - 1 / ((1 : ℝ) * z d 0) ≥ 0) ∧
      (∀ j : Fin 2, (∑ i : Fin 2, u i * x i j) + (∑ d : Fin 1, v d * z d j) + a ≤ 0) ∧
      θ + (∑ i : Fin 2, u i * x i 0) + (∑ d : Fin 1, v d * z d 0) + a ≥ 1 ∧
      1 * θ < stage1Obj z 0 s := by
  let x : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![4, 1]]
  let z : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 3]]
  let s : Stage1Point 2 1 2 := ⟨8 / 3, ![0, 8 / 3], ![8 / 3, 8], ![16 / 3]⟩
  let u : Fin 2 → ℝ := ![-9 / 4, 2]; let v : Fin 1 → ℝ := ![1]; let θ : ℝ := 1; let a : ℝ := -9 / 2
  refine ⟨x, z, s, u, v, θ, a,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [x],
    fun d j ↦ by fin_cases d; fin_cases j <;> norm_num [z], ?_, by norm_num [θ],
    fun i ↦ by fin_cases i <;> norm_num [u, θ, x, Fin.sum_univ_two],
    fun d ↦ by fin_cases d; norm_num [v, z],
    fun j ↦ by fin_cases j <;> norm_num [u, v, x, z, a, Fin.sum_univ_two],
    by norm_num [θ, u, v, x, z, a, Fin.sum_univ_two],
    by rw [stage1Obj_def]; norm_num [θ, s, z]⟩
  rw [isFeasibleMod3_iff]
  exact ⟨by norm_num [s, x, Fin.sum_univ_two],
    fun i ↦ by fin_cases i <;> norm_num [s, x, Fin.sum_univ_two],
    fun d ↦ by fin_cases d; norm_num [s, z, Fin.sum_univ_two],
    by norm_num [s, Fin.sum_univ_two], by norm_num [s],
    fun j ↦ by fin_cases j <;> norm_num [s],
    fun i ↦ by fin_cases i <;> norm_num [s], fun d ↦ by fin_cases d; norm_num [s]⟩

private noncomputable def tightenMod02 {m D n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (z : Matrix (Fin D) (Fin n) ℝ) (k : Fin n) (s : Stage1Point m D n) : Stage1Point m D n :=
  ⟨s.p, s.lam, fun i ↦ s.p * x i k - ∑ j, x i j * s.lam j,
    fun d ↦ (∑ j, z d j * s.lam j) - s.p * z d k⟩

private lemma isFeasibleMod4_of_isFeasibleMod02_tighten {m D n : ℕ}
    {x : Matrix (Fin m) (Fin n) ℝ} {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n}
    (hx : ∀ i : Fin m, 0 < x i k) {s : Stage1Point m D n} (hs : IsFeasibleMod02 x z k s) :
    IsFeasibleMod4 1 x z k (tightenMod02 x z k s) := by
  rw [isFeasibleMod02_iff] at hs; rcases hs with ⟨h1, h2, h3, h4, hp, hlam, hsm, hsi⟩
  rw [isFeasibleMod4_iff]
  have hsm_le : ∀ i, s.sMinus i ≤ (tightenMod02 x z k s).sMinus i := fun i ↦ by
    dsimp [tightenMod02]; linarith [h2 i]
  have hsi_le : ∀ d, s.sInt d ≤ (tightenMod02 x z k s).sInt d := fun d ↦ by
    dsimp [tightenMod02]; linarith [h3 d]
  have hsum_s : ∑ i : Fin m, s.sMinus i / x i k ≤
      ∑ i : Fin m, (tightenMod02 x z k s).sMinus i / x i k :=
    Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right (hsm_le i) (hx i).le
  refine ⟨(sub_le_sub_left (div_le_div_of_nonneg_right hsum_s (Nat.cast_nonneg m)) s.p).trans h1,
    fun i ↦ by dsimp [tightenMod02]; ring, fun d ↦ by dsimp [tightenMod02]; ring,
    by dsimp [tightenMod02]; linarith, hp, hlam, fun i ↦ (hsm i).trans (hsm_le i),
    fun d ↦ (hsi d).trans (hsi_le d)⟩

private lemma stage1Obj_le_tightenMod02 {m D n : ℕ} {x : Matrix (Fin m) (Fin n) ℝ}
    {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n} (hz : ∀ d : Fin D, 0 < z d k)
    {s : Stage1Point m D n} (hs : IsFeasibleMod02 x z k s) :
    stage1Obj z k s ≤ stage1Obj z k (tightenMod02 x z k s) := by
  rw [isFeasibleMod02_iff] at hs; rw [stage1Obj_def, stage1Obj_def]
  have hsum_s : ∑ d : Fin D, s.sInt d / z d k ≤
      ∑ d : Fin D, (tightenMod02 x z k s).sInt d / z d k :=
    Finset.sum_le_sum fun d _ ↦ div_le_div_of_nonneg_right
      (by dsimp [tightenMod02]; linarith [hs.2.2.1 d]) (hz d).le
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hsum_s (Nat.cast_nonneg D))

/-- Stage 1 Model `mod1` and Model `mod02` are equivalent under `x · k > 0` and `z · k > 0`. -/
theorem isOptimalMod1_iff_isOptimalMod02 {m D n : ℕ}
    {x : Matrix (Fin m) (Fin n) ℝ} {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n}
    (hx : ∀ i : Fin m, 0 < x i k) (hz : ∀ d : Fin D, 0 < z d k) {s : Stage1Point m D n} :
    IsOptimalMod1 x z k s ↔ IsOptimalMod02 x z k s := by
  have h14 : ∀ u, IsOptimalMod1 x z k u ↔ IsOptimalMod4 1 x z k u := fun u ↦ by
    simpa [scaleStage1Point_one] using
      (isOptimalMod1_iff_isOptimalMod3 (t := 1) zero_lt_one (x := x) (z := z) (k := k)
        (s := u)).trans (theorem_mod4_equiv zero_lt_one hz)
  have h402 : ∀ u, IsFeasibleMod4 1 x z k u → IsFeasibleMod02 x z k u := fun u hu ↦ by
    rw [isFeasibleMod4_iff] at hu; rw [isFeasibleMod02_iff]
    exact ⟨hu.1, fun i ↦ by linarith [hu.2.1 i], fun d ↦ by linarith [hu.2.2.1 d],
      by linarith [hu.2.2.2.1], hu.2.2.2.2⟩
  rw [h14 s, isOptimalMod4_iff, isOptimalMod02_iff]; constructor
  · rintro ⟨h4, hopt4⟩
    exact ⟨h402 s h4, fun s' hs' ↦ (stage1Obj_le_tightenMod02 hz hs').trans
      (hopt4 _ (isFeasibleMod4_of_isFeasibleMod02_tighten hx hs'))⟩
  · rintro ⟨h02, hopt02⟩
    let s' := tightenMod02 x z k s
    have hs'4 := isFeasibleMod4_of_isFeasibleMod02_tighten hx h02
    have hopt4' : IsOptimalMod4 1 x z k s' := isOptimalMod4_iff.mpr
      ⟨hs'4, fun u hu ↦ (hopt02 u (h402 u hu)).trans (stage1Obj_le_tightenMod02 hz h02)⟩
    have hs'1 := isFeasibleMod3_iff.mp (isFeasibleMod1_iff.mp
      ((isOptimalMod1_iff.mp ((h14 s').mpr hopt4')).1))
    have heq_obj : stage1Obj z k s = stage1Obj z k s' :=
      le_antisymm (stage1Obj_le_tightenMod02 hz h02) (hopt02 s' (h402 s' hs'4))
    rw [isFeasibleMod02_iff] at h02
    have hs_eq : s = s' := Stage1Point.ext rfl rfl (funext fun i ↦ by
      have hsm_le : ∀ i', s.sMinus i' / x i' k ≤ s'.sMinus i' / x i' k := fun i' ↦
        div_le_div_of_nonneg_right (by dsimp [s', tightenMod02]; linarith [h02.2.1 i']) (hx i').le
      have hsum_ge : ∑ i', s'.sMinus i' / x i' k ≤ ∑ i', s.sMinus i' / x i' k :=
        (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr (Fin.pos i))).mp
          (by dsimp [s', tightenMod02] at hs'1 ⊢; linarith [hs'1.1, h02.1])
      exact (div_left_inj₀ (hx i).ne').mp (eq_of_sum_le hsm_le hsum_ge i)) (funext fun d ↦ by
      have hsi_le : ∀ d', s.sInt d' / z d' k ≤ s'.sInt d' / z d' k := fun d' ↦
        div_le_div_of_nonneg_right (by dsimp [s', tightenMod02]; linarith [h02.2.2.1 d']) (hz d').le
      rw [stage1Obj_def, stage1Obj_def] at heq_obj
      have hsum_ge : ∑ d', s'.sInt d' / z d' k ≤ ∑ d', s.sInt d' / z d' k :=
        (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr (Fin.pos d))).mp
          (by dsimp [s', tightenMod02] at heq_obj ⊢; linarith)
      exact (div_left_inj₀ (hz d).ne').mp (eq_of_sum_le hsi_le hsum_ge d))
    rw [hs_eq]; exact isOptimalMod4_iff.mp hopt4'

/-- Any optimal epigraph point `(w, s)` of `mod04` satisfies `w = stage1Obj z k s`. -/
theorem eq_stage1Obj_of_isOptimalMod04 {m D n : ℕ} {x : Matrix (Fin m) (Fin n) ℝ}
    {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n} {w : ℝ} {s : Stage1Point m D n}
    (hs : IsOptimalMod04 x z k w s) : w = stage1Obj z k s := by
  rw [isOptimalMod04_iff, isFeasibleMod04_iff] at hs
  refine le_antisymm (by rw [stage1Obj_def]; linarith [hs.1.1]) (hs.2 (stage1Obj z k s) s ?_)
  rw [isFeasibleMod04_iff, stage1Obj_def]; exact ⟨by ring_nf; exact le_rfl, hs.1.2⟩

/-- Model `mod02` and epigraph Model `mod04` are unconditionally equivalent. -/
theorem isOptimalMod02_iff_isOptimalMod04 {m D n : ℕ} {x : Matrix (Fin m) (Fin n) ℝ}
    {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n} {s : Stage1Point m D n} :
    IsOptimalMod02 x z k s ↔ IsOptimalMod04 x z k (stage1Obj z k s) s := by
  rw [isOptimalMod02_iff, isOptimalMod04_iff]; constructor
  · rintro ⟨h02, hopt02⟩
    refine ⟨isFeasibleMod04_iff.mpr ⟨by rw [stage1Obj_def]; ring_nf; exact le_rfl, h02⟩,
      fun w' s' hs' ↦ ?_⟩
    rw [isFeasibleMod04_iff] at hs'
    exact (by rw [stage1Obj_def]; linarith [hs'.1] : w' ≤ stage1Obj z k s').trans (hopt02 s' hs'.2)
  · rintro ⟨h04, hopt04⟩; rw [isFeasibleMod04_iff] at h04
    exact ⟨h04.2, fun s' hs' ↦ hopt04 _ s'
      (isFeasibleMod04_iff.mpr ⟨by rw [stage1Obj_def]; ring_nf; exact le_rfl, hs'⟩)⟩

/-- Projection from `Stage1EpigraphPoint` to `Stage1Point`. -/
def toStage1Point {m D n : ℕ} (s : Stage1EpigraphPoint m D n) : Stage1Point m D n :=
  ⟨s.p, s.lam, s.sMinus, s.sInt⟩

lemma toStage1Point_def {m D n : ℕ} (s : Stage1EpigraphPoint m D n) :
    toStage1Point s = ⟨s.p, s.lam, s.sMinus, s.sInt⟩ := by rfl

/-- Canonical lift of `(w, s)` from `mod04` to `mod004`. -/
noncomputable def liftStage1Point {m D n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (z : Matrix (Fin D) (Fin n) ℝ) (k : Fin n) (w : ℝ) (s : Stage1Point m D n) :
    Stage1EpigraphPoint m D n :=
  ⟨w, s.p, s.lam, s.sMinus, s.sInt, fun i ↦ s.sMinus i / x i k, fun d ↦ s.sInt d / z d k⟩

lemma liftStage1Point_def {m D n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (z : Matrix (Fin D) (Fin n) ℝ) (k : Fin n) (w : ℝ) (s : Stage1Point m D n) :
    liftStage1Point x z k w s = ⟨w, s.p, s.lam, s.sMinus, s.sInt,
      fun i ↦ s.sMinus i / x i k, fun d ↦ s.sInt d / z d k⟩ := by rfl

@[simp] lemma liftStage1Point_w {m D n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (z : Matrix (Fin D) (Fin n) ℝ) (k : Fin n) (w : ℝ) (s : Stage1Point m D n) :
    (liftStage1Point x z k w s).w = w := by rfl

@[simp] lemma toStage1Point_liftStage1Point {m D n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (z : Matrix (Fin D) (Fin n) ℝ) (k : Fin n) (w : ℝ) (s : Stage1Point m D n) :
    toStage1Point (liftStage1Point x z k w s) = s := by ext <;> rfl

private lemma isFeasibleMod04_toStage1Point_of_isFeasibleMod004 {m D n : ℕ}
    {x : Matrix (Fin m) (Fin n) ℝ} {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n}
    (hx : ∀ i : Fin m, 0 < x i k) (hz : ∀ d : Fin D, 0 < z d k)
    {s : Stage1EpigraphPoint m D n} (hs : IsFeasibleMod004 x z k s) :
    IsFeasibleMod04 x z k s.w (toStage1Point s) := by
  rw [isFeasibleMod004_iff] at hs
  rcases hs with ⟨hw, hp, hx_ineq, hz_ineq, hb, ha, hsum, hp_pos, hlam, hsm, hsi⟩
  have hsb : ∑ d : Fin D, s.b d ≤ ∑ d : Fin D, s.sInt d / z d k :=
    Finset.sum_le_sum fun d _ ↦ (le_div_iff₀ (hz d)).mpr (by linarith [hb d])
  have hsa : ∑ i : Fin m, s.a i ≤ ∑ i : Fin m, s.sMinus i / x i k :=
    Finset.sum_le_sum fun i _ ↦ (le_div_iff₀ (hx i)).mpr (by linarith [ha i])
  have hsum_b := div_le_div_of_nonneg_right hsb (Nat.cast_nonneg D)
  have hsum_a := div_le_div_of_nonneg_right hsa (Nat.cast_nonneg m)
  rw [isFeasibleMod04_iff, isFeasibleMod02_iff]; simp only [toStage1Point]
  exact ⟨by linarith, by linarith, fun i ↦ by linarith [hx_ineq i], hz_ineq, hsum, hp_pos,
    hlam, hsm, hsi⟩

private lemma isFeasibleMod004_liftStage1Point_of_isFeasibleMod04 {m D n : ℕ}
    {x : Matrix (Fin m) (Fin n) ℝ} {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n}
    (hx : ∀ i : Fin m, x i k ≠ 0) (hz : ∀ d : Fin D, z d k ≠ 0)
    {w : ℝ} {s : Stage1Point m D n} (hs : IsFeasibleMod04 x z k w s) :
    IsFeasibleMod004 x z k (liftStage1Point x z k w s) := by
  rw [isFeasibleMod04_iff, isFeasibleMod02_iff] at hs
  rcases hs with ⟨hw, ⟨hp, hx_ineq, hz_ineq, hsum, hp_pos, hlam, hsm, hsi⟩⟩
  rw [isFeasibleMod004_iff]; simp only [liftStage1Point]
  exact ⟨hw, hp, fun i ↦ by linarith [hx_ineq i], hz_ineq,
    fun d ↦ by rw [mul_div_cancel₀ _ (hz d), sub_self],
    fun i ↦ by rw [mul_div_cancel₀ _ (hx i), sub_self], hsum, hp_pos, hlam, hsm, hsi⟩

private lemma isOptimalMod04_toStage1Point_of_isOptimalMod004 {m D n : ℕ}
    {x : Matrix (Fin m) (Fin n) ℝ} {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n}
    (hx : ∀ i : Fin m, 0 < x i k) (hz : ∀ d : Fin D, 0 < z d k)
    {s : Stage1EpigraphPoint m D n} (hs : IsOptimalMod004 x z k s) :
    IsOptimalMod04 x z k s.w (toStage1Point s) := by
  rw [isOptimalMod004_iff] at hs; rw [isOptimalMod04_iff]
  exact ⟨isFeasibleMod04_toStage1Point_of_isFeasibleMod004 hx hz hs.1, fun w' s' hs' ↦
    hs.2 _ (isFeasibleMod004_liftStage1Point_of_isFeasibleMod04
      (fun i ↦ (hx i).ne') (fun d ↦ (hz d).ne') hs')⟩

/-- Lifting `(w, s)` via `liftStage1Point` preserves optimality between `mod04` and `mod004`. -/
theorem isOptimalMod04_iff_isOptimalMod004_lift {m D n : ℕ}
    {x : Matrix (Fin m) (Fin n) ℝ} {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n}
    (hx : ∀ i : Fin m, 0 < x i k) (hz : ∀ d : Fin D, 0 < z d k)
    {w : ℝ} {s : Stage1Point m D n} :
    IsOptimalMod04 x z k w s ↔ IsOptimalMod004 x z k (liftStage1Point x z k w s) := by
  constructor
  · intro h04; rw [isOptimalMod04_iff] at h04; rw [isOptimalMod004_iff]
    exact ⟨isFeasibleMod004_liftStage1Point_of_isFeasibleMod04
      (fun i ↦ (hx i).ne') (fun d ↦ (hz d).ne') h04.1, fun s' hs' ↦
      h04.2 s'.w (toStage1Point s') (isFeasibleMod04_toStage1Point_of_isFeasibleMod004 hx hz hs')⟩
  · intro h004; simpa using isOptimalMod04_toStage1Point_of_isOptimalMod004 hx hz h004

/-- Model `mod04` optimality iff existence of ratio variables `(a, b)` solving `mod004`. -/
theorem isOptimalMod04_iff_exists_isOptimalMod004 {m D n : ℕ}
    {x : Matrix (Fin m) (Fin n) ℝ} {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n}
    (hx : ∀ i : Fin m, 0 < x i k) (hz : ∀ d : Fin D, 0 < z d k)
    {w : ℝ} {s : Stage1Point m D n} :
    IsOptimalMod04 x z k w s ↔
      ∃ a b, IsOptimalMod004 x z k ⟨w, s.p, s.lam, s.sMinus, s.sInt, a, b⟩ :=
  ⟨fun h ↦ ⟨fun i ↦ s.sMinus i / x i k, fun d ↦ s.sInt d / z d k, by
      simpa [liftStage1Point_def] using (isOptimalMod04_iff_isOptimalMod004_lift hx hz).mp h⟩,
   fun ⟨_, _, hopt⟩ ↦ isOptimalMod04_toStage1Point_of_isOptimalMod004 hx hz hopt⟩

/-- An optimal point of Model `mod004` projects to an optimal point of `mod04` with exact ratio
equalities `x_{ik} a_{ik} = S⁻_{ik}` and `z_{dk} b_{dk} = S_{dk}`. -/
theorem isOptimalMod004_iff_isOptimalMod04 {m D n : ℕ}
    {x : Matrix (Fin m) (Fin n) ℝ} {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n}
    (hx : ∀ i : Fin m, 0 < x i k) (hz : ∀ d : Fin D, 0 < z d k)
    {s : Stage1EpigraphPoint m D n} :
    IsOptimalMod004 x z k s ↔
      IsOptimalMod04 x z k s.w (toStage1Point s) ∧
      (∀ i : Fin m, x i k * s.a i = s.sMinus i) ∧
      (∀ d : Fin D, z d k * s.b d = s.sInt d) := by
  constructor
  · intro hs004
    have h04 := isOptimalMod04_toStage1Point_of_isOptimalMod004 hx hz hs004
    have hw := eq_stage1Obj_of_isOptimalMod04 h04
    have h1 := (isOptimalMod1_iff_isOptimalMod02 hx hz).mpr
      (isOptimalMod02_iff_isOptimalMod04.mpr (hw ▸ h04))
    rw [isOptimalMod1_iff, isFeasibleMod1_iff, isFeasibleMod3_iff] at h1
    rw [stage1Obj_def] at hw; simp only [toStage1Point] at h1 hw
    have hfeas := isFeasibleMod004_iff.mp (isOptimalMod004_iff.mp hs004).1
    refine ⟨h04, fun i ↦ ?_, fun d ↦ ?_⟩
    · have ha_le : ∀ i', s.a i' ≤ s.sMinus i' / x i' k := fun i' ↦
        (le_div_iff₀ (hx i')).mpr (by linarith [hfeas.2.2.2.2.2.1 i'])
      have hsum_le : ∑ i', s.sMinus i' / x i' k ≤ ∑ i', s.a i' :=
        (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr (Fin.pos i))).mp
          (by linarith [h1.1.1, hfeas.2.1])
      rw [← (eq_of_sum_le ha_le hsum_le i).symm, mul_div_cancel₀ _ (hx i).ne']
    · have hb_le : ∀ d', s.b d' ≤ s.sInt d' / z d' k := fun d' ↦
        (le_div_iff₀ (hz d')).mpr (by linarith [hfeas.2.2.2.2.1 d'])
      have hsum_le : ∑ d', s.sInt d' / z d' k ≤ ∑ d', s.b d' :=
        (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr (Fin.pos d))).mp (by linarith [hfeas.1])
      rw [← (eq_of_sum_le hb_le hsum_le d).symm, mul_div_cancel₀ _ (hz d).ne']
  · rintro ⟨h04, ha_eq, hb_eq⟩
    have hs_eq : s = liftStage1Point x z k s.w (toStage1Point s) :=
      Stage1EpigraphPoint.ext rfl rfl rfl rfl rfl
        (funext fun i ↦ eq_div_of_mul_eq (hx i).ne' ((mul_comm _ _).trans (ha_eq i)))
        (funext fun d ↦ eq_div_of_mul_eq (hz d).ne' ((mul_comm _ _).trans (hb_eq d)))
    rw [hs_eq]; exact (isOptimalMod04_iff_isOptimalMod004_lift hx hz).mp h04

/-- Every optimal point of Model `mod004` projects to an optimal point of Model `mod1`. -/
theorem isOptimalMod1_of_isOptimalMod004 {m D n : ℕ}
    {x : Matrix (Fin m) (Fin n) ℝ} {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n}
    (hx : ∀ i : Fin m, 0 < x i k) (hz : ∀ d : Fin D, 0 < z d k)
    {s : Stage1EpigraphPoint m D n} (hs : IsOptimalMod004 x z k s) :
    IsOptimalMod1 x z k (toStage1Point s) := by
  have h04 := isOptimalMod04_toStage1Point_of_isOptimalMod004 hx hz hs
  exact (isOptimalMod1_iff_isOptimalMod02 hx hz).mpr
    (isOptimalMod02_iff_isOptimalMod04.mpr (eq_stage1Obj_of_isOptimalMod04 h04 ▸ h04))

/-- Every optimal point of Model `mod1` lifts to an optimal point of Model `mod004`. -/
theorem isOptimalMod004_of_isOptimalMod1 {m D n : ℕ}
    {x : Matrix (Fin m) (Fin n) ℝ} {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n}
    (hx : ∀ i : Fin m, 0 < x i k) (hz : ∀ d : Fin D, 0 < z d k)
    {s : Stage1Point m D n} (hs : IsOptimalMod1 x z k s) :
    IsOptimalMod004 x z k (liftStage1Point x z k (stage1Obj z k s) s) :=
  (isOptimalMod04_iff_isOptimalMod004_lift hx hz).mp
    (isOptimalMod02_iff_isOptimalMod04.mp ((isOptimalMod1_iff_isOptimalMod02 hx hz).mp hs))

/-- Combined equivalence between Model `mod1` optimality and lifted Model `mod004` optimality. -/
theorem isOptimalMod1_iff_isOptimalMod004_lift {m D n : ℕ}
    {x : Matrix (Fin m) (Fin n) ℝ} {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n}
    (hx : ∀ i : Fin m, 0 < x i k) (hz : ∀ d : Fin D, 0 < z d k) {s : Stage1Point m D n} :
    IsOptimalMod1 x z k s ↔
      IsOptimalMod004 x z k (liftStage1Point x z k (stage1Obj z k s) s) :=
  ⟨isOptimalMod004_of_isOptimalMod1 hx hz, fun h ↦ by
    simpa using isOptimalMod1_of_isOptimalMod004 hx hz h⟩

end Stage1Equivalences

/-! ### 3. Stage 1 Efficiency Bounds and Self-Evaluation (`def1`, `Thm.effi1`) -/

section Stage1Efficiency

/-- Stage 1 epigraph self-evaluation point `stage1SelfEval` is feasible in `mod004`. -/
theorem stage1SelfEval_feasible_mod004 {m D n : ℕ}
    (x : Matrix (Fin m) (Fin n) ℝ) (z : Matrix (Fin D) (Fin n) ℝ) (k : Fin n) :
    IsFeasibleMod004 x z k (stage1SelfEval m D n k) := by
  rw [isFeasibleMod004_iff]
  refine ⟨by simp [stage1SelfEval], by simp [stage1SelfEval],
    fun i ↦ by simp [stage1SelfEval, sum_mul_single],
    fun d ↦ by simp [stage1SelfEval, sum_mul_single], fun d ↦ by simp [stage1SelfEval],
    fun i ↦ by simp [stage1SelfEval], by simp [stage1SelfEval], zero_lt_one,
    fun j ↦ ?_, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  change 0 ≤ (Pi.single k (1 : ℝ) : Fin n → ℝ) j; simp [Pi.single_apply]; split_ifs <;> norm_num

/-- Theorem (`Thm.effi1`): any optimal solution of `mod004` satisfies `1 ≤ s.w` and
`stage1Eff s ∈ (0, 1]`. -/
theorem thm_effi1 {m D n : ℕ} {x : Matrix (Fin m) (Fin n) ℝ}
    {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n} {s : Stage1EpigraphPoint m D n}
    (hs : IsOptimalMod004 x z k s) : 1 ≤ s.w ∧ stage1Eff s ∈ Set.Ioc 0 1 := by
  rw [isOptimalMod004_iff] at hs
  have hw : 1 ≤ s.w := by simpa [stage1SelfEval] using hs.2 _ (stage1SelfEval_feasible_mod004 x z k)
  rw [stage1Eff_def]
  exact ⟨hw, one_div_pos.mpr (by linarith), div_le_one_of_le₀ hw (by linarith)⟩

/-- Characterization of Stage 1 efficiency `Eff_k^1 = 1` in Model `mod004`. -/
theorem stage1Eff_eq_one_iff {m D n : ℕ} (s : Stage1EpigraphPoint m D n) :
    stage1Eff s = 1 ↔ s.w = 1 := by rw [stage1Eff_def, one_div, inv_eq_one]

/-- Stage 1 efficiency theorem for Model `mod1`: `1 ≤ stage1Obj z k s` and
`stage1EffMod1 z k s ∈ (0, 1]`. -/
theorem thm_effi1_mod1 {m D n : ℕ} {x : Matrix (Fin m) (Fin n) ℝ}
    {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n} {s : Stage1Point m D n}
    (hs : IsOptimalMod1 x z k s) : 1 ≤ stage1Obj z k s ∧ stage1EffMod1 z k s ∈ Set.Ioc 0 1 := by
  rw [isOptimalMod1_iff] at hs
  have hobj : 1 ≤ stage1Obj z k s := by simpa using hs.2 _ (stage1PointSelfEval_feasible_mod1 x z k)
  rw [stage1EffMod1_def]
  exact ⟨hobj, one_div_pos.mpr (by linarith), div_le_one_of_le₀ hobj (by linarith)⟩

/-- Characterization of Stage 1 efficiency `θ_k^1 = 1` in Model `mod1`. -/
theorem stage1EffMod1_eq_one_iff {m D n : ℕ} (z : Matrix (Fin D) (Fin n) ℝ) (k : Fin n)
    (s : Stage1Point m D n) : stage1EffMod1 z k s = 1 ↔ stage1Obj z k s = 1 := by
  rw [stage1EffMod1_def, one_div, inv_eq_one]

/-- In `mod1` with `0 < m, 0 < D` and positive data, `stage1Obj = 1` iff all slacks vanish. -/
theorem stage1Obj_eq_one_iff_slacks_zero {m D n : ℕ} {x : Matrix (Fin m) (Fin n) ℝ}
    {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n} {s : Stage1Point m D n}
    (hs : IsFeasibleMod1 x z k s) (hm : 0 < m) (hD : 0 < D)
    (hx : ∀ i : Fin m, 0 < x i k) (hz : ∀ d : Fin D, 0 < z d k) :
    stage1Obj z k s = 1 ↔ (∀ i : Fin m, s.sMinus i = 0) ∧ (∀ d : Fin D, s.sInt d = 0) := by
  rw [isFeasibleMod1_iff, isFeasibleMod3_iff] at hs
  rcases hs with ⟨hnorm, _, _, _, _, _, hsm, hsi⟩
  have hA_nn : 0 ≤ (∑ i : Fin m, s.sMinus i / x i k) / (m : ℝ) := div_nonneg
    (Finset.sum_nonneg fun i _ ↦ div_nonneg (hsm i) (hx i).le) (Nat.cast_nonneg m)
  have hB_nn : 0 ≤ (∑ d : Fin D, s.sInt d / z d k) / (D : ℝ) := div_nonneg
    (Finset.sum_nonneg fun d _ ↦ div_nonneg (hsi d) (hz d).le) (Nat.cast_nonneg D)
  rw [stage1Obj_def]; constructor
  · intro heq
    have hA0 : ∑ i : Fin m, s.sMinus i / x i k = 0 :=
      (div_eq_zero_iff.mp (by linarith)).resolve_right (Nat.cast_ne_zero.mpr hm.ne')
    have hB0 : ∑ d : Fin D, s.sInt d / z d k = 0 :=
      (div_eq_zero_iff.mp (by linarith)).resolve_right (Nat.cast_ne_zero.mpr hD.ne')
    refine ⟨fun i ↦ (div_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        div_nonneg (hsm j) (hx j).le).mp hA0 i (Finset.mem_univ i))).resolve_right (hx i).ne',
      fun d ↦ (div_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        div_nonneg (hsi j) (hz j).le).mp hB0 d (Finset.mem_univ d))).resolve_right (hz d).ne'⟩
  · rintro ⟨hi, hd⟩; simp only [hi, hd, zero_div, Finset.sum_const_zero, sub_zero] at hnorm ⊢
    linarith

end Stage1Efficiency

/-! ### 4. Concrete Non-Degenerate `Fin 2` Witness -/

section Stage1Witness

/-- Non-degenerate `2 × 2` DMU instance witnessing joint satisfiability of `IsOptimalMod1` and
`IsOptimalMod004`, with DMU `0` efficient (`w = 1`, `Eff = 1`) and DMU `1` strictly inefficient
(`w = 9/2 > 1`, `Eff = 2/9 ∈ (0, 1)`). -/
theorem stage1_fin2_witness :
    ∃ (x z : Matrix (Fin 2) (Fin 2) ℝ)
      (p₀ p₁ : Stage1Point 2 2 2) (s₀ s₁ : Stage1EpigraphPoint 2 2 2),
      (∀ i j, 0 < x i j) ∧ (∀ d j, 0 < z d j) ∧
      IsOptimalMod1 x z 0 p₀ ∧ IsOptimalMod004 x z 0 s₀ ∧
      stage1Obj z 0 p₀ = 1 ∧ stage1EffMod1 z 0 p₀ = 1 ∧ s₀.w = 1 ∧ stage1Eff s₀ = 1 ∧
      IsOptimalMod1 x z 1 p₁ ∧ IsOptimalMod004 x z 1 s₁ ∧
      1 < stage1Obj z 1 p₁ ∧ stage1EffMod1 z 1 p₁ ∈ Set.Ioo 0 1 ∧
      1 < s₁.w ∧ stage1Eff s₁ ∈ Set.Ioo 0 1 := by
  let x : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 3], ![4, 6]]
  let z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 1], ![6, 4]]
  have hx_pos : ∀ i j, 0 < x i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [x]
  have hz_pos : ∀ d j, 0 < z d j := fun d j ↦ by fin_cases d <;> fin_cases j <;> norm_num [z]
  let p₀ : Stage1Point 2 2 2 := stage1PointSelfEval 2 2 2 0
  let p₁ : Stage1Point 2 2 2 := ⟨2, ![2, 0], ![4, 4], ![4, 4]⟩
  let s₀ := liftStage1Point x z 0 (stage1Obj z 0 p₀) p₀
  let s₁ := liftStage1Point x z 1 (stage1Obj z 1 p₁) p₁
  have hp₀_opt : IsOptimalMod1 x z 0 p₀ := by
    rw [isOptimalMod1_iff]; refine ⟨stage1PointSelfEval_feasible_mod1 x z 0, fun p' hp' ↦ ?_⟩
    rw [isFeasibleMod1_iff, isFeasibleMod3_iff] at hp'
    rcases hp' with ⟨hnorm, hx_eq, hz_eq, hlam_sum, _, hlam, hsm, hsi⟩
    have hx0 := hx_eq 0; have hx1 := hx_eq 1; have hz0 := hz_eq 0; have hz1 := hz_eq 1
    simp only [x, z, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx0 hx1 hz0 hz1 hlam_sum hnorm
    have hp_one : p'.p = 1 := by linarith [hlam 1, hsm 0]
    have hsi0 : p'.sInt 0 = 0 := by linarith [hlam 1, hsm 0, hsi 0]
    have hsi1 : p'.sInt 1 = 0 := by linarith [hlam 1, hsm 0, hsi 1]
    rw [stage1Obj_def, stage1Obj_stage1PointSelfEval]; simp [Fin.sum_univ_two, hp_one, hsi0, hsi1]
  have hp₁_opt : IsOptimalMod1 x z 1 p₁ := by
    rw [isOptimalMod1_iff]; refine ⟨?_, fun p' hp' ↦ ?_⟩
    · rw [isFeasibleMod1_iff, isFeasibleMod3_iff]
      exact ⟨by norm_num [p₁, x, Fin.sum_univ_two],
        fun i ↦ by fin_cases i <;> norm_num [p₁, x, Fin.sum_univ_two],
        fun d ↦ by fin_cases d <;> norm_num [p₁, z, Fin.sum_univ_two],
        by norm_num [p₁, Fin.sum_univ_two], by norm_num [p₁],
        fun j ↦ by fin_cases j <;> norm_num [p₁],
        fun i ↦ by fin_cases i <;> norm_num [p₁], fun d ↦ by fin_cases d <;> norm_num [p₁]⟩
    · rw [isFeasibleMod1_iff, isFeasibleMod3_iff] at hp'
      rcases hp' with ⟨hnorm, hx_eq, hz_eq, hlam_sum, _, hlam, _, _⟩
      have hx0 := hx_eq 0; have hx1 := hx_eq 1; have hz0 := hz_eq 0; have hz1 := hz_eq 1
      simp only [x, z, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx0 hx1 hz0 hz1 hlam_sum hnorm
      rw [stage1Obj_def, stage1Obj_def]; norm_num [p₁, z, Fin.sum_univ_two]; linarith [hlam 1]
  have hs₀_opt := isOptimalMod004_of_isOptimalMod1 (fun i ↦ hx_pos i 0) (fun d ↦ hz_pos d 0) hp₀_opt
  have hs₁_opt := isOptimalMod004_of_isOptimalMod1 (fun i ↦ hx_pos i 1) (fun d ↦ hz_pos d 1) hp₁_opt
  have hp₀_obj : stage1Obj z 0 p₀ = 1 := stage1Obj_stage1PointSelfEval z 0
  have hp₁_obj : stage1Obj z 1 p₁ = 9 / 2 := by
    rw [stage1Obj_def]; norm_num [p₁, z, Fin.sum_univ_two]
  refine ⟨x, z, p₀, p₁, s₀, s₁, hx_pos, hz_pos, hp₀_opt, hs₀_opt, hp₀_obj,
    by rw [stage1EffMod1_def, hp₀_obj]; norm_num, by simp [s₀, liftStage1Point, hp₀_obj],
    by rw [stage1Eff_def]; simp [s₀, liftStage1Point, hp₀_obj], hp₁_opt, hs₁_opt,
    by rw [hp₁_obj]; norm_num, by rw [stage1EffMod1_def, hp₁_obj]; exact ⟨by norm_num, by norm_num⟩,
    by simp only [s₁, liftStage1Point, hp₁_obj]; norm_num, ?_⟩
  rw [stage1Eff_def]; simp only [s₁, liftStage1Point, hp₁_obj]; exact ⟨by norm_num, by norm_num⟩

end Stage1Witness

end Papers.arxiv_2110_11042

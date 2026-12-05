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

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Stage 2 SBM Equivalences, Efficiency, and Literal Errata

Deterministic preliminaries (§2.2, §2.5), Case-1 source discrepancy counterexamples for literal
Stage 2
models (`mod2`/`05`, `07`, `09`), repaired equivalence theorems (`05 ↔ 07 ↔ 09`), Stage 2
efficiency (`Thm.effi2`) and overall series efficiency bounds, and concrete non-degenerate `Fin 2`
witnesses for Arya and Singh (`arXiv:2110.11042`).

Corresponds to `template.tex` Section 2.2 (lines 213–223),
Section 2.5 (``, lines 254–267), and Section 3 (``, ``,
``, ``, ``, lines 435–445 and 568–605).
-/

public section

namespace Papers.arxiv_2110_11042

open Matrix
open scoped BigOperators

/-! ### 1. Preliminaries §2.2 & §2.5 (`undesirableSBMObj` and `mod002`) -/

section Stage2Preliminaries

/-- Tone's SBM objective with undesirable outputs lies in `(0, 1]` and equals `1` if and only
if all input, desirable output, and undesirable output slacks vanish (§2.2). -/
theorem undesirableSBMObj_le_one_and_eq_one_iff {m s₁ s₂ : ℕ} (hm : 0 < m)
    (hs : 0 < s₁ + s₂) {x : Fin m → ℝ} {yD : Fin s₁ → ℝ} {yU : Fin s₂ → ℝ}
    (hx : ∀ i, 0 < x i) (hyD : ∀ r₁, 0 < yD r₁) (hyU : ∀ r₂, 0 < yU r₂)
    {sMinus : Fin m → ℝ} {sDes : Fin s₁ → ℝ} {sUndes : Fin s₂ → ℝ}
    (hsM : ∀ i, 0 ≤ sMinus i) (hsD : ∀ r₁, 0 ≤ sDes r₁) (hsU : ∀ r₂, 0 ≤ sUndes r₂)
    (hnum : 0 < 1 - (∑ i : Fin m, sMinus i / x i) / (m : ℝ)) :
    undesirableSBMObj x yD yU sMinus sDes sUndes ∈ Set.Ioc 0 1 ∧
      (undesirableSBMObj x yD yU sMinus sDes sUndes = 1 ↔
        (∀ i, sMinus i = 0) ∧ (∀ r₁, sDes r₁ = 0) ∧ (∀ r₂, sUndes r₂ = 0)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hs_pos : (0 : ℝ) < (s₁ + s₂ : ℕ) := Nat.cast_pos.mpr hs
  have hsumM : 0 ≤ ∑ i : Fin m, sMinus i / x i :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (hsM i) (hx i).le
  have hsumD : 0 ≤ ∑ r₁ : Fin s₁, sDes r₁ / yD r₁ :=
    Finset.sum_nonneg fun r₁ _ ↦ div_nonneg (hsD r₁) (hyD r₁).le
  have hsumU : 0 ≤ ∑ r₂ : Fin s₂, sUndes r₂ / yU r₂ :=
    Finset.sum_nonneg fun r₂ _ ↦ div_nonneg (hsU r₂) (hyU r₂).le
  set num := 1 - (∑ i : Fin m, sMinus i / x i) / (m : ℝ)
  set den := 1 + ((∑ r₁ : Fin s₁, sDes r₁ / yD r₁) + (∑ r₂ : Fin s₂, sUndes r₂ / yU r₂)) /
    ((s₁ + s₂ : ℕ) : ℝ)
  have hnum_le : num ≤ 1 := by have := div_nonneg hsumM hm_pos.le; linarith
  have hden_ge : 1 ≤ den := by have := div_nonneg (add_nonneg hsumD hsumU) hs_pos.le; linarith
  have hden_pos : 0 < den := lt_of_lt_of_le zero_lt_one hden_ge
  rw [undesirableSBMObj_def]
  change num / den ∈ Set.Ioc 0 1 ∧ (num / den = 1 ↔ _)
  refine ⟨⟨div_pos hnum hden_pos, (div_le_one hden_pos).mpr (hnum_le.trans hden_ge)⟩, ?_⟩
  rw [div_eq_one_iff_eq hden_pos.ne']
  refine ⟨fun heq ↦ ?_, fun ⟨hM, hD, hU⟩ ↦ by simp [num, den, hM, hD, hU]⟩
  have hM0 : ∑ i : Fin m, sMinus i / x i = 0 :=
    (div_eq_zero_iff.mp (by linarith : (∑ i, sMinus i / x i) / (m : ℝ) = 0)).resolve_right
      hm_pos.ne'
  have hDU0 : (∑ r₁ : Fin s₁, sDes r₁ / yD r₁) + (∑ r₂ : Fin s₂, sUndes r₂ / yU r₂) = 0 :=
    (div_eq_zero_iff.mp (by linarith : ((∑ r₁, sDes r₁ / yD r₁) +
      (∑ r₂, sUndes r₂ / yU r₂)) / ((s₁ + s₂ : ℕ) : ℝ) = 0)).resolve_right hs_pos.ne'
  have hdiv0 : ∀ {k : ℕ} (f g : Fin k → ℝ), (∀ j, 0 ≤ f j) → (∀ j, 0 < g j) →
      ∑ j, f j / g j = 0 → ∀ j, f j = 0 := fun f g hf hg hs0 j ↦
    (div_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦
      div_nonneg (hf t) (hg t).le).mp hs0 j (Finset.mem_univ j))).resolve_right (hg j).ne'
  have hD0 : ∑ r₁ : Fin s₁, sDes r₁ / yD r₁ = 0 := by linarith
  have hU0 : ∑ r₂ : Fin s₂, sUndes r₂ / yU r₂ = 0 := by linarith
  refine ⟨hdiv0 sMinus x hsM hx hM0, hdiv0 sDes yD hsD hyD hD0, hdiv0 sUndes yU hsU hyU hU0⟩

/-- Self-evaluation `(e_k, 0, 0, 0)` is unconditionally feasible for Tone's undesirable SBM
model (§2.2). -/
theorem undesirableSBMFeasible_selfEval {m s₁ s₂ n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (yD : Matrix (Fin s₁) (Fin n) ℝ) (yU : Matrix (Fin s₂) (Fin n) ℝ) (k : Fin n) :
    undesirableSBMFeasible x yD yU k (Pi.single k (1 : ℝ)) 0 0 0 := by
  rw [undesirableSBMFeasible_iff]
  refine ⟨fun j ↦ ?_, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
    fun i ↦ by simp [Pi.single_apply], fun r₁ ↦ by simp [Pi.single_apply],
    fun r₂ ↦ by simp [Pi.single_apply]⟩
  simp [Pi.single_apply]; split_ifs <;> norm_num

/-- Every `undesirableSBMFeasible` point with positive numerator and positive DMU-`k` data has
`undesirableSBMObj ∈ (0, 1]`, equal to `1` if and only if all slacks vanish (§2.2). -/
theorem undesirableSBMObj_le_one_and_eq_one_iff_of_feasible {m s₁ s₂ n : ℕ}
    (hm : 0 < m) (hs : 0 < s₁ + s₂) {x : Matrix (Fin m) (Fin n) ℝ}
    {yD : Matrix (Fin s₁) (Fin n) ℝ} {yU : Matrix (Fin s₂) (Fin n) ℝ} {k : Fin n}
    (hx : ∀ i, 0 < x i k) (hyD : ∀ r₁, 0 < yD r₁ k) (hyU : ∀ r₂, 0 < yU r₂ k)
    {lam : Fin n → ℝ} {sMinus : Fin m → ℝ} {sDes : Fin s₁ → ℝ} {sUndes : Fin s₂ → ℝ}
    (hfeas : undesirableSBMFeasible x yD yU k lam sMinus sDes sUndes)
    (hnum : 0 < 1 - (∑ i : Fin m, sMinus i / x i k) / (m : ℝ)) :
    undesirableSBMObj (fun i ↦ x i k) (fun r₁ ↦ yD r₁ k) (fun r₂ ↦ yU r₂ k)
        sMinus sDes sUndes ∈ Set.Ioc 0 1 ∧
      (undesirableSBMObj (fun i ↦ x i k) (fun r₁ ↦ yD r₁ k) (fun r₂ ↦ yU r₂ k)
        sMinus sDes sUndes = 1 ↔
          (∀ i, sMinus i = 0) ∧ (∀ r₁, sDes r₁ = 0) ∧ (∀ r₂, sUndes r₂ = 0)) := by
  rcases undesirableSBMFeasible_iff.mp hfeas with ⟨_, hsM, hsD, hsU, _⟩
  exact undesirableSBMObj_le_one_and_eq_one_iff hm hs hx hyD hyU hsM hsD hsU hnum

/-- Objective `F_k^2` for undesirable-free Stage 2 Model `mod002` (§2.5). -/
noncomputable def stage2NoUndesObj {D s n : ℕ} (y : Matrix (Fin s) (Fin n) ℝ)
    (k : Fin n) (pt : Stage2Point D s 0 n) : ℝ :=
  pt.p + (∑ r : Fin s, pt.sDes r / y r k) / (s : ℝ)

lemma stage2NoUndesObj_def {D s n : ℕ} (y : Matrix (Fin s) (Fin n) ℝ)
    (k : Fin n) (pt : Stage2Point D s 0 n) :
    stage2NoUndesObj y k pt = pt.p + (∑ r : Fin s, pt.sDes r / y r k) / (s : ℝ) := by rfl

lemma stage2NoUndesObj_eq_stage2Obj_empty_undes {D s n : ℕ} (y : Matrix (Fin s) (Fin n) ℝ)
    (yU : Matrix (Fin 0) (Fin n) ℝ) (k : Fin n) (pt : Stage2Point D s 0 n) :
    stage2NoUndesObj y k pt = stage2Obj y yU k pt := by
  simp [stage2NoUndesObj_def, stage2Obj_def]

/-- Feasibility for undesirable-free Stage 2 Model `mod002` (§2.5, `template.tex:254-262`). -/
def IsFeasibleMod002 {D s n : ℕ} (z : Matrix (Fin D) (Fin n) ℝ)
    (y : Matrix (Fin s) (Fin n) ℝ) (k : Fin n) (pt : Stage2Point D s 0 n) : Prop :=
  pt.p - (∑ d : Fin D, pt.sInt d / z d k) / (D : ℝ) = 1 ∧
  (∀ d : Fin D, pt.p * z d k = (∑ j : Fin n, z d j * pt.lam j) + pt.sInt d) ∧
  (∀ r : Fin s, pt.p * y r k = (∑ j : Fin n, y r j * pt.lam j) - pt.sDes r) ∧
  ∑ j : Fin n, pt.lam j = pt.p ∧ 0 < pt.p ∧ (∀ j : Fin n, 0 ≤ pt.lam j) ∧
  (∀ d : Fin D, 0 ≤ pt.sInt d) ∧ (∀ r : Fin s, 0 ≤ pt.sDes r)

@[simp, grind =]
lemma isFeasibleMod002_iff {D s n : ℕ} {z : Matrix (Fin D) (Fin n) ℝ}
    {y : Matrix (Fin s) (Fin n) ℝ} {k : Fin n} {pt : Stage2Point D s 0 n} :
    IsFeasibleMod002 z y k pt ↔
      pt.p - (∑ d : Fin D, pt.sInt d / z d k) / (D : ℝ) = 1 ∧
      (∀ d : Fin D, pt.p * z d k = (∑ j : Fin n, z d j * pt.lam j) + pt.sInt d) ∧
      (∀ r : Fin s, pt.p * y r k = (∑ j : Fin n, y r j * pt.lam j) - pt.sDes r) ∧
      ∑ j : Fin n, pt.lam j = pt.p ∧ 0 < pt.p ∧ (∀ j : Fin n, 0 ≤ pt.lam j) ∧
      (∀ d : Fin D, 0 ≤ pt.sInt d) ∧ (∀ r : Fin s, 0 ≤ pt.sDes r) := by rfl

/-- Optimality for undesirable-free Stage 2 Model `mod002` (§2.5). -/
def IsOptimalMod002 {D s n : ℕ} (z : Matrix (Fin D) (Fin n) ℝ)
    (y : Matrix (Fin s) (Fin n) ℝ) (k : Fin n) (pt : Stage2Point D s 0 n) : Prop :=
  IsFeasibleMod002 z y k pt ∧
    ∀ pt', IsFeasibleMod002 z y k pt' → stage2NoUndesObj y k pt' ≤ stage2NoUndesObj y k pt

lemma isOptimalMod002_iff {D s n : ℕ} {z : Matrix (Fin D) (Fin n) ℝ}
    {y : Matrix (Fin s) (Fin n) ℝ} {k : Fin n} {pt : Stage2Point D s 0 n} :
    IsOptimalMod002 z y k pt ↔
      IsFeasibleMod002 z y k pt ∧
        ∀ pt', IsFeasibleMod002 z y k pt' →
          stage2NoUndesObj y k pt' ≤ stage2NoUndesObj y k pt := Iff.rfl

/-- `IsFeasibleMod002` is the `s₂ = 0` specialization of `IsFeasibleMod05`. -/
theorem isFeasibleMod002_iff_mod05_empty_undes {D s n : ℕ} {z : Matrix (Fin D) (Fin n) ℝ}
    {y : Matrix (Fin s) (Fin n) ℝ} (yU : Matrix (Fin 0) (Fin n) ℝ) {k : Fin n}
    {pt : Stage2Point D s 0 n} :
    IsFeasibleMod002 z y k pt ↔ IsFeasibleMod05 z y yU k pt := by
  rw [isFeasibleMod002_iff, isFeasibleMod05_iff]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦
    ⟨h1, fun d ↦ by linarith [h2 d], fun r ↦ by linarith [h3 r], fun r₂ ↦ r₂.elim0,
      by linarith, h5, h6, h7, h8, fun r₂ ↦ r₂.elim0⟩,
    fun ⟨h1, h2, h3, _, h5, h6, h7, h8, h9, _⟩ ↦
    ⟨h1, fun d ↦ by linarith [h2 d], fun r ↦ by linarith [h3 r], by linarith, h6, h7, h8, h9⟩⟩

/-- Equivalence between `IsOptimalMod002` and `s₂ = 0` specialization of `IsOptimalMod05`. -/
theorem isOptimalMod002_iff_mod05_empty_undes {D s n : ℕ} {z : Matrix (Fin D) (Fin n) ℝ}
    {y : Matrix (Fin s) (Fin n) ℝ} (yU : Matrix (Fin 0) (Fin n) ℝ) {k : Fin n}
    {pt : Stage2Point D s 0 n} :
    IsOptimalMod002 z y k pt ↔ IsOptimalMod05 z y yU k pt := by
  simp only [isOptimalMod002_iff, isOptimalMod05_iff,
    isFeasibleMod002_iff_mod05_empty_undes yU, stage2NoUndesObj_eq_stage2Obj_empty_undes y yU k]

/-- For every feasible (hence every optimal) solution of `mod002`, `1 / F_k^2 ∈ (0, 1]`. -/
theorem mod002_eff_mem_Ioc {D s n : ℕ} {z : Matrix (Fin D) (Fin n) ℝ}
    {y : Matrix (Fin s) (Fin n) ℝ} {k : Fin n} {pt : Stage2Point D s 0 n}
    (hz : ∀ d, 0 < z d k) (hy : ∀ r, 0 < y r k) (h : IsFeasibleMod002 z y k pt) :
    (1 / stage2NoUndesObj y k pt) ∈ Set.Ioc 0 1 := by
  rw [isFeasibleMod002_iff] at h
  have hsumZ : 0 ≤ (∑ d : Fin D, pt.sInt d / z d k) / (D : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun d _ ↦ div_nonneg (h.2.2.2.2.2.2.1 d) (hz d).le)
      (Nat.cast_nonneg D)
  have hsumY : 0 ≤ (∑ r : Fin s, pt.sDes r / y r k) / (s : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun r _ ↦ div_nonneg (h.2.2.2.2.2.2.2 r) (hy r).le)
      (Nat.cast_nonneg s)
  have hw : 1 ≤ stage2NoUndesObj y k pt := by rw [stage2NoUndesObj_def]; linarith [h.1]
  exact ⟨one_div_pos.mpr (by linarith), div_le_one_of_le₀ hw (by linarith)⟩

end Stage2Preliminaries

/-! ### 2. Case-1 Source Discrepancy Counterexamples for Literal Stage 2 Models -/

section Stage2LiteralErrata

/-- Self-evaluation `Stage2Point` (`p₂ = 1`, `λ' = e_k`, zero slacks). -/
@[expose] def stage2PointSelfEval (D s₁ s₂ n : ℕ) (k : Fin n) : Stage2Point D s₁ s₂ n :=
  ⟨1, Pi.single k 1, 0, 0, 0⟩

/-- `stage2PointSelfEval` is unconditionally feasible in Model `05`. -/
theorem stage2PointSelfEval_feasible_mod05 {D s₁ s₂ n : ℕ} (z : Matrix (Fin D) (Fin n) ℝ)
    (yD : Matrix (Fin s₁) (Fin n) ℝ) (yU : Matrix (Fin s₂) (Fin n) ℝ) (k : Fin n) :
    IsFeasibleMod05 z yD yU k (stage2PointSelfEval D s₁ s₂ n k) := by
  rw [isFeasibleMod05_iff]
  refine ⟨by simp [stage2PointSelfEval], fun _ ↦ by simp [stage2PointSelfEval, Pi.single_apply],
    fun _ ↦ by simp [stage2PointSelfEval, Pi.single_apply],
    fun _ ↦ by simp [stage2PointSelfEval, Pi.single_apply], by simp [stage2PointSelfEval],
    zero_lt_one, fun j ↦ by by_cases hj : j = k <;> simp [stage2PointSelfEval, hj],
    fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩

@[simp, grind =]
lemma stage2Obj_stage2PointSelfEval {D s₁ s₂ n : ℕ} (yD : Matrix (Fin s₁) (Fin n) ℝ)
    (yU : Matrix (Fin s₂) (Fin n) ℝ) (k : Fin n) :
    stage2Obj yD yU k (stage2PointSelfEval D s₁ s₂ n k) = 1 := by
  simp [stage2Obj_def, stage2PointSelfEval]

@[simp, grind =]
lemma stage2ObjLiteral_stage2PointSelfEval {D s₁ s₂ n : ℕ} (yD : Matrix (Fin s₁) (Fin n) ℝ)
    (yU : Matrix (Fin s₂) (Fin n) ℝ) (k : Fin n) :
    stage2ObjLiteral yD yU k (stage2PointSelfEval D s₁ s₂ n k) = 1 := by
  simp [stage2ObjLiteral_def, stage2PointSelfEval]

/-- Any literal `05` optimum satisfies `1 ≤ stage2ObjLiteral` by self-evaluation feasibility. -/
theorem one_le_stage2ObjLiteral_of_isOptimalMod05Literal {D s₁ s₂ n : ℕ}
    {z : Matrix (Fin D) (Fin n) ℝ} {yD : Matrix (Fin s₁) (Fin n) ℝ}
    {yU : Matrix (Fin s₂) (Fin n) ℝ} {k : Fin n} {s : Stage2Point D s₁ s₂ n}
    (h : IsOptimalMod05Literal z yD yU k s) : 1 ≤ stage2ObjLiteral yD yU k s := by
  rw [isOptimalMod05Literal_iff] at h
  simpa using h.2 _ (stage2PointSelfEval_feasible_mod05 z yD yU k)

/-- Case-1 witness (`D = 1, s₁ = 1, s₂ = 1, n = 2, k = 1`) showing the literal `-` sign on
undesirable output slacks breaks `05 ↔ 07`: a dominated DMU stays rated `1` under
`IsOptimalMod05Literal`, its repaired `IsOptimalMod05` optimum `sDom` gives `stage2ObjLiteral < 1`
(`stage2EffMod05Literal > 1`), while `IsFeasibleMod07Literal` drops `sUndes = 0` to exceed `1`. -/
theorem exists_stage2_literal_sign_breaks_mod05_mod07 :
    ∃ (z : Matrix (Fin 1) (Fin 2) ℝ) (yD : Matrix (Fin 1) (Fin 2) ℝ)
      (yU : Matrix (Fin 1) (Fin 2) ℝ) (sOpt sDom s07 : Stage2Point 1 1 1 2) (w07 : ℝ),
      (∀ d j, 0 < z d j) ∧ (∀ r₁ j, 0 < yD r₁ j) ∧ (∀ r₂ j, 0 < yU r₂ j) ∧
      IsOptimalMod05Literal z yD yU 1 sOpt ∧ IsOptimalMod05 z yD yU 1 sDom ∧
      stage2ObjLiteral yD yU 1 sDom < 1 ∧ 1 < stage2EffMod05Literal yD yU 1 sDom ∧
      IsFeasibleMod07Literal z yD yU 1 w07 s07 ∧
      (∀ r₂, s07.sUndes r₂ = 0) ∧ stage2ObjLiteral yD yU 1 sOpt < w07 := by
  let z : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![3, 4]]
  let yD : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
  let yU : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 10]]
  let sOpt := stage2PointSelfEval 1 1 1 2 1
  let sDom : Stage2Point 1 1 1 2 := ⟨4 / 3, ![4 / 3, 0], ![4 / 3], ![0], ![12]⟩
  let s07 : Stage2Point 1 1 1 2 := ⟨4 / 3, ![4 / 3, 0], ![4 / 3], ![0], ![0]⟩
  refine ⟨z, yD, yU, sOpt, sDom, s07, 4 / 3,
    fun d j ↦ by fin_cases d; fin_cases j <;> norm_num [z],
    fun r₁ j ↦ by fin_cases r₁; fin_cases j <;> norm_num [yD],
    fun r₂ j ↦ by fin_cases r₂; fin_cases j <;> norm_num [yU], ?_, ?_,
    by simp [stage2ObjLiteral_def, yD, yU, sDom]; norm_num,
    by simp [stage2EffMod05Literal_def, stage2ObjLiteral_def, yD, yU, sDom]; norm_num, ?_,
    Fin.forall_fin_one.mpr rfl, by rw [stage2ObjLiteral_stage2PointSelfEval]; norm_num⟩
  · rw [isOptimalMod05Literal_iff]
    refine ⟨stage2PointSelfEval_feasible_mod05 z yD yU 1, fun s' hs' ↦ ?_⟩
    rcases (isFeasibleMod05_iff).mp hs' with ⟨hnorm, hz0, hyD0, hyU0, hsum, _, hlam, _, _, _⟩
    have hz_eq := hz0 0; have hyD_eq := hyD0 0; have hyU_eq := hyU0 0; have hlam0 := hlam 0
    rw [stage2ObjLiteral_stage2PointSelfEval]
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, z, yD, yU, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      stage2ObjLiteral_def, one_add_one_eq_two, Nat.cast_one, Nat.cast_ofNat]
      at hnorm hz_eq hyD_eq hyU_eq hsum ⊢
    linarith
  · rw [isOptimalMod05_iff]
    refine ⟨(isFeasibleMod05_iff).mpr ?_, fun s' hs' ↦ ?_⟩
    · refine ⟨?_, Fin.forall_fin_one.mpr ?_, Fin.forall_fin_one.mpr ?_, Fin.forall_fin_one.mpr ?_,
        ?_, ?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_one.mpr ?_,
        Fin.forall_fin_one.mpr ?_, Fin.forall_fin_one.mpr ?_⟩ <;>
        norm_num [sDom, z, yD, yU, Fin.sum_univ_one, Fin.sum_univ_two]
    · rcases (isFeasibleMod05_iff).mp hs' with ⟨hnorm, hz0, hyD0, hyU0, hsum, _, hlam, _, _, _⟩
      have hz_eq := hz0 0; have hyD_eq := hyD0 0; have hyU_eq := hyU0 0
      have hlam0 := hlam 0; have hlam1 := hlam 1
      simp only [Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, z, yD, yU, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, stage2Obj_def,
        one_add_one_eq_two, sDom] at hnorm hz_eq hyD_eq hyU_eq hsum ⊢
      norm_num; linarith
  · rw [isFeasibleMod07Literal_iff]
    refine ⟨?_, ?_, Fin.forall_fin_one.mpr ?_, Fin.forall_fin_one.mpr ?_,
      Fin.forall_fin_one.mpr ?_, ?_, ?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_one.mpr ?_, Fin.forall_fin_one.mpr ?_⟩ <;>
      norm_num [stage2ObjLiteral_def, s07, z, yD, yU, Fin.sum_univ_one, Fin.sum_univ_two]

/-- Literal Model `09` (`-` sign on `cUndes`) with intensity nonnegativity `0 ≤ s.lam`
restored. -/
def IsFeasibleMod09LiteralNonneg {D s₁ s₂ n : ℕ} (z : Matrix (Fin D) (Fin n) ℝ)
    (yD : Matrix (Fin s₁) (Fin n) ℝ) (yU : Matrix (Fin s₂) (Fin n) ℝ) (k : Fin n)
    (s : Stage2EpigraphPoint D s₁ s₂ n) : Prop :=
  s.w - s.p - ((∑ r₁ : Fin s₁, s.cDes r₁) - (∑ r₂ : Fin s₂, s.cUndes r₂)) /
    ((s₁ + s₂ : ℕ) : ℝ) ≤ 0 ∧ s.p - (∑ d : Fin D, s.b d) / (D : ℝ) ≤ 1 ∧
  (∀ d : Fin D, 0 ≤ s.p * z d k - (∑ j : Fin n, z d j * s.lam j) - s.sInt d) ∧
  (∀ r₁ : Fin s₁, s.p * yD r₁ k - (∑ j : Fin n, yD r₁ j * s.lam j) + s.sDes r₁ ≤ 0) ∧
  (∀ r₂ : Fin s₂, -(s.p * yU r₂ k) + (∑ j : Fin n, yU r₂ j * s.lam j) + s.sUndes r₂ ≤ 0) ∧
  s.p - ∑ j : Fin n, s.lam j = 0 ∧ (∀ r₁ : Fin s₁, yD r₁ k * s.cDes r₁ - s.sDes r₁ ≤ 0) ∧
  (∀ r₂ : Fin s₂, yU r₂ k * s.cUndes r₂ - s.sUndes r₂ ≤ 0) ∧
  (∀ d : Fin D, z d k * s.b d - s.sInt d ≤ 0) ∧ 0 < s.p ∧ (∀ j : Fin n, 0 ≤ s.lam j) ∧
  (∀ d : Fin D, 0 ≤ s.sInt d) ∧ (∀ r₁ : Fin s₁, 0 ≤ s.sDes r₁) ∧
  (∀ r₂ : Fin s₂, 0 ≤ s.sUndes r₂)

@[simp, grind =]
lemma isFeasibleMod09LiteralNonneg_iff {D s₁ s₂ n : ℕ} {z : Matrix (Fin D) (Fin n) ℝ}
    {yD : Matrix (Fin s₁) (Fin n) ℝ} {yU : Matrix (Fin s₂) (Fin n) ℝ} {k : Fin n}
    {s : Stage2EpigraphPoint D s₁ s₂ n} :
    IsFeasibleMod09LiteralNonneg z yD yU k s ↔
      s.w - s.p - ((∑ r₁ : Fin s₁, s.cDes r₁) - (∑ r₂ : Fin s₂, s.cUndes r₂)) /
        ((s₁ + s₂ : ℕ) : ℝ) ≤ 0 ∧ s.p - (∑ d : Fin D, s.b d) / (D : ℝ) ≤ 1 ∧
      (∀ d : Fin D, 0 ≤ s.p * z d k - (∑ j : Fin n, z d j * s.lam j) - s.sInt d) ∧
      (∀ r₁ : Fin s₁, s.p * yD r₁ k - (∑ j : Fin n, yD r₁ j * s.lam j) + s.sDes r₁ ≤ 0) ∧
      (∀ r₂ : Fin s₂, -(s.p * yU r₂ k) + (∑ j : Fin n, yU r₂ j * s.lam j) + s.sUndes r₂ ≤ 0) ∧
      s.p - ∑ j : Fin n, s.lam j = 0 ∧ (∀ r₁ : Fin s₁, yD r₁ k * s.cDes r₁ - s.sDes r₁ ≤ 0) ∧
      (∀ r₂ : Fin s₂, yU r₂ k * s.cUndes r₂ - s.sUndes r₂ ≤ 0) ∧
      (∀ d : Fin D, z d k * s.b d - s.sInt d ≤ 0) ∧ 0 < s.p ∧ (∀ j : Fin n, 0 ≤ s.lam j) ∧
      (∀ d : Fin D, 0 ≤ s.sInt d) ∧ (∀ r₁ : Fin s₁, 0 ≤ s.sDes r₁) ∧
      (∀ r₂ : Fin s₂, 0 ≤ s.sUndes r₂) := by rfl

/-- Even with `0 ≤ s.lam` restored, literal Model `09` (`-` sign on `cUndes`) is unbounded above
on positive data because `cUndes` lacks a lower bound. -/
theorem exists_mod09_literal_unbounded :
    ∃ (z : Matrix (Fin 1) (Fin 1) ℝ) (yD : Matrix (Fin 1) (Fin 1) ℝ)
      (yU : Matrix (Fin 1) (Fin 1) ℝ),
      (∀ d j, 0 < z d j) ∧ (∀ r₁ j, 0 < yD r₁ j) ∧ (∀ r₂ j, 0 < yU r₂ j) ∧
      ∀ M : ℝ, ∃ s : Stage2EpigraphPoint 1 1 1 1,
        IsFeasibleMod09LiteralNonneg z yD yU 0 s ∧ M ≤ s.w := by
  let ones : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
  refine ⟨ones, ones, ones, fun _ _ ↦ by norm_num [ones], fun _ _ ↦ by norm_num [ones],
    fun _ _ ↦ by norm_num [ones], fun M ↦ ?_⟩
  let t : ℝ := max M 0
  let s : Stage2EpigraphPoint 1 1 1 1 :=
    ⟨1 + t, 1, ![1], ![0], ![0], ![0], ![0], ![0], ![-(2 * t)]⟩
  have ht : 0 ≤ t := le_max_right M 0
  refine ⟨s, (isFeasibleMod09LiteralNonneg_iff).mpr ?_,
    by simp only [s]; linarith [le_max_left M 0]⟩
  refine ⟨?_, ?_, Fin.forall_fin_one.mpr ?_, Fin.forall_fin_one.mpr ?_, Fin.forall_fin_one.mpr ?_,
    ?_, Fin.forall_fin_one.mpr ?_, Fin.forall_fin_one.mpr ?_, Fin.forall_fin_one.mpr ?_, ?_,
    Fin.forall_fin_one.mpr ?_, Fin.forall_fin_one.mpr ?_, Fin.forall_fin_one.mpr ?_,
    Fin.forall_fin_one.mpr ?_⟩ <;>
    (simp only [s, ones, Fin.sum_univ_one, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_fin_one, one_add_one_eq_two]; linarith)

/-- Literal Model `09` (`template.tex:589`, with `s.lam j = 0`) is unconditionally infeasible. -/
theorem not_exists_isFeasibleMod09Literal {D s₁ s₂ n : ℕ} (z : Matrix (Fin D) (Fin n) ℝ)
    (yD : Matrix (Fin s₁) (Fin n) ℝ) (yU : Matrix (Fin s₂) (Fin n) ℝ) (k : Fin n) :
    ¬ ∃ s : Stage2EpigraphPoint D s₁ s₂ n, IsFeasibleMod09Literal z yD yU k s := by
  rintro ⟨s, hs⟩; rw [isFeasibleMod09Literal_iff] at hs
  have hsum : ∑ j : Fin n, s.lam j = 0 := Finset.sum_eq_zero fun j _ ↦ hs.2.2.2.2.2.2.2.2.2.2.1 j
  exact hs.2.2.2.2.2.2.2.2.2.1.ne' (by linarith [hs.2.2.2.2.2.1, hsum])

/-- Concrete positive-data witness that literal Model `09` (`IsFeasibleMod09Literal`) is empty. -/
theorem exists_mod09_literal_empty :
    ∃ (z : Matrix (Fin 1) (Fin 1) ℝ) (yD : Matrix (Fin 1) (Fin 1) ℝ)
      (yU : Matrix (Fin 1) (Fin 1) ℝ) (k : Fin 1),
      (∀ d j, 0 < z d j) ∧ (∀ r₁ j, 0 < yD r₁ j) ∧ (∀ r₂ j, 0 < yU r₂ j) ∧
      ¬ ∃ s : Stage2EpigraphPoint 1 1 1 1, IsFeasibleMod09Literal z yD yU k s := by
  let ones : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
  exact ⟨ones, ones, ones, 0, fun _ _ ↦ by norm_num [ones], fun _ _ ↦ by norm_num [ones],
    fun _ _ ↦ by norm_num [ones], not_exists_isFeasibleMod09Literal ones ones ones 0⟩

/-- Model `07` with repaired `+` sign in `stage2Obj` but omitting `0 ≤ s.sInt`
(`template.tex:579`). -/
def IsFeasibleMod07NoIntNonneg {D s₁ s₂ n : ℕ} (z : Matrix (Fin D) (Fin n) ℝ)
    (yD : Matrix (Fin s₁) (Fin n) ℝ) (yU : Matrix (Fin s₂) (Fin n) ℝ) (k : Fin n)
    (w : ℝ) (s : Stage2Point D s₁ s₂ n) : Prop :=
  w - stage2Obj yD yU k s ≤ 0 ∧ s.p - (∑ d : Fin D, s.sInt d / z d k) / (D : ℝ) ≤ 1 ∧
  (∀ d : Fin D, 0 ≤ s.p * z d k - (∑ j : Fin n, z d j * s.lam j) - s.sInt d) ∧
  (∀ r₁ : Fin s₁, s.p * yD r₁ k - (∑ j : Fin n, yD r₁ j * s.lam j) + s.sDes r₁ ≤ 0) ∧
  (∀ r₂ : Fin s₂, -(s.p * yU r₂ k) + (∑ j : Fin n, yU r₂ j * s.lam j) + s.sUndes r₂ ≤ 0) ∧
  s.p - ∑ j : Fin n, s.lam j = 0 ∧ 0 < s.p ∧ (∀ j : Fin n, 0 ≤ s.lam j) ∧
  (∀ r₁ : Fin s₁, 0 ≤ s.sDes r₁) ∧ (∀ r₂ : Fin s₂, 0 ≤ s.sUndes r₂)

@[simp, grind =]
lemma isFeasibleMod07NoIntNonneg_iff {D s₁ s₂ n : ℕ} {z : Matrix (Fin D) (Fin n) ℝ}
    {yD : Matrix (Fin s₁) (Fin n) ℝ} {yU : Matrix (Fin s₂) (Fin n) ℝ} {k : Fin n}
    {w : ℝ} {s : Stage2Point D s₁ s₂ n} :
    IsFeasibleMod07NoIntNonneg z yD yU k w s ↔
      w - stage2Obj yD yU k s ≤ 0 ∧ s.p - (∑ d : Fin D, s.sInt d / z d k) / (D : ℝ) ≤ 1 ∧
      (∀ d : Fin D, 0 ≤ s.p * z d k - (∑ j : Fin n, z d j * s.lam j) - s.sInt d) ∧
      (∀ r₁ : Fin s₁, s.p * yD r₁ k - (∑ j : Fin n, yD r₁ j * s.lam j) + s.sDes r₁ ≤ 0) ∧
      (∀ r₂ : Fin s₂, -(s.p * yU r₂ k) + (∑ j : Fin n, yU r₂ j * s.lam j) + s.sUndes r₂ ≤ 0) ∧
      s.p - ∑ j : Fin n, s.lam j = 0 ∧ 0 < s.p ∧ (∀ j : Fin n, 0 ≤ s.lam j) ∧
      (∀ r₁ : Fin s₁, 0 ≤ s.sDes r₁) ∧ (∀ r₂ : Fin s₂, 0 ≤ s.sUndes r₂) := by rfl

/-- Omitting `0 ≤ s.sInt` in Model `07` (`template.tex:579`) even with repaired `+` sign in
`stage2Obj` breaks `05 ↔ 07`: `IsOptimalMod05` has value `1` while `IsFeasibleMod07NoIntNonneg`
reaches `5 > 1`. -/
theorem exists_mod07_without_sInt_nonneg_breaks_mod05 :
    ∃ (z : Matrix (Fin 1) (Fin 2) ℝ) (yD : Matrix (Fin 1) (Fin 2) ℝ)
      (yU : Matrix (Fin 1) (Fin 2) ℝ) (s05 s07 : Stage2Point 1 1 1 2) (w07 : ℝ),
      (∀ d j, 0 < z d j) ∧ (∀ r₁ j, 0 < yD r₁ j) ∧ (∀ r₂ j, 0 < yU r₂ j) ∧
      IsOptimalMod05 z yD yU 1 s05 ∧ stage2Obj yD yU 1 s05 = 1 ∧
      IsFeasibleMod07NoIntNonneg z yD yU 1 w07 s07 ∧ w07 = 5 ∧
      stage2Obj yD yU 1 s05 < w07 := by
  let z : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![2, 1]]
  let yD : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![19, 1]]
  let yU : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
  let s05 := stage2PointSelfEval 1 1 1 2 1
  let s07 : Stage2Point 1 1 1 2 := ⟨1 / 2, ![1 / 2, 0], ![-(1 / 2)], ![9], ![0]⟩
  refine ⟨z, yD, yU, s05, s07, 5,
    fun d j ↦ by fin_cases d; fin_cases j <;> norm_num [z],
    fun r₁ j ↦ by fin_cases r₁; fin_cases j <;> norm_num [yD],
    fun r₂ j ↦ by fin_cases r₂; fin_cases j <;> norm_num [yU],
    ?_, stage2Obj_stage2PointSelfEval yD yU 1, ?_, rfl,
    by rw [stage2Obj_stage2PointSelfEval]; norm_num⟩
  · rw [isOptimalMod05_iff]
    refine ⟨stage2PointSelfEval_feasible_mod05 z yD yU 1, fun s' hs' ↦ ?_⟩
    rcases (isFeasibleMod05_iff).mp hs' with ⟨hnorm, hz0, hyD0, hyU0, hsum, _, hlam, hsInt, _, _⟩
    have hz_eq := hz0 0; have hyD_eq := hyD0 0; have hyU_eq := hyU0 0
    have hlam0_nn := hlam 0; have hsInt0_nn := hsInt 0
    rw [stage2Obj_stage2PointSelfEval]
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, z, yD, yU, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      stage2Obj_def, one_add_one_eq_two, Nat.cast_one, Nat.cast_ofNat]
      at hnorm hz_eq hyD_eq hyU_eq hsum ⊢
    linarith
  · rw [isFeasibleMod07NoIntNonneg_iff]
    refine ⟨?_, ?_, Fin.forall_fin_one.mpr ?_, Fin.forall_fin_one.mpr ?_,
      Fin.forall_fin_one.mpr ?_, ?_, ?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_one.mpr ?_, Fin.forall_fin_one.mpr ?_⟩ <;>
      norm_num [stage2Obj_def, s07, z, yD, yU, Fin.sum_univ_one, Fin.sum_univ_two]

end Stage2LiteralErrata

/-! ### 3. Repaired Stage 2 Equivalences (`05 ↔ 07 ↔ 09`) -/

section Stage2Equivalence

/-- Positive cone scaling on `Stage2Point`. -/
@[expose] def scaleStage2Point {D s₁ s₂ n : ℕ} (t : ℝ) (s : Stage2Point D s₁ s₂ n) :
    Stage2Point D s₁ s₂ n :=
  ⟨t * s.p, fun j ↦ t * s.lam j, fun d ↦ t * s.sInt d, fun r₁ ↦ t * s.sDes r₁,
    fun r₂ ↦ t * s.sUndes r₂⟩

private def addStage2Point {D s₁ s₂ n : ℕ} (u v : Stage2Point D s₁ s₂ n) :
    Stage2Point D s₁ s₂ n :=
  ⟨u.p + v.p, fun j ↦ u.lam j + v.lam j, fun d ↦ u.sInt d + v.sInt d,
    fun r₁ ↦ u.sDes r₁ + v.sDes r₁, fun r₂ ↦ u.sUndes r₂ + v.sUndes r₂⟩

/-- Slack-tightened `Stage2Point` realizing equality in the intermediate/output constraints. -/
@[expose] def stage2TightenSlacks {D s₁ s₂ n : ℕ} (z : Matrix (Fin D) (Fin n) ℝ)
    (yD : Matrix (Fin s₁) (Fin n) ℝ) (yU : Matrix (Fin s₂) (Fin n) ℝ) (k : Fin n)
    (s : Stage2Point D s₁ s₂ n) : Stage2Point D s₁ s₂ n :=
  ⟨s.p, s.lam, fun d ↦ s.p * z d k - ∑ j, z d j * s.lam j,
    fun r₁ ↦ (∑ j, yD r₁ j * s.lam j) - s.p * yD r₁ k,
    fun r₂ ↦ s.p * yU r₂ k - ∑ j, yU r₂ j * s.lam j⟩

private noncomputable def stage2NormLhs {D s₁ s₂ n : ℕ} (z : Matrix (Fin D) (Fin n) ℝ)
    (k : Fin n) (s : Stage2Point D s₁ s₂ n) : ℝ :=
  s.p - (∑ d : Fin D, s.sInt d / z d k) / (D : ℝ)

lemma stage2Obj_scaleStage2Point {D s₁ s₂ n : ℕ} (yD : Matrix (Fin s₁) (Fin n) ℝ)
    (yU : Matrix (Fin s₂) (Fin n) ℝ) (k : Fin n) (t : ℝ) (s : Stage2Point D s₁ s₂ n) :
    stage2Obj yD yU k (scaleStage2Point t s) = t * stage2Obj yD yU k s := by
  simp only [stage2Obj_def, scaleStage2Point, mul_div_assoc, ← Finset.mul_sum]; ring

private lemma stage2Obj_add {D s₁ s₂ n : ℕ} (yD : Matrix (Fin s₁) (Fin n) ℝ)
    (yU : Matrix (Fin s₂) (Fin n) ℝ) (k : Fin n) (u v : Stage2Point D s₁ s₂ n) :
    stage2Obj yD yU k (addStage2Point u v) = stage2Obj yD yU k u + stage2Obj yD yU k v := by
  simp only [stage2Obj_def, addStage2Point, add_div, Finset.sum_add_distrib]; ring

private lemma stage2NormLhs_scale {D s₁ s₂ n : ℕ} (z : Matrix (Fin D) (Fin n) ℝ) (k : Fin n)
    (t : ℝ) (s : Stage2Point D s₁ s₂ n) :
    stage2NormLhs z k (scaleStage2Point t s) = t * stage2NormLhs z k s := by
  simp only [stage2NormLhs, scaleStage2Point, mul_div_assoc, ← Finset.mul_sum]; ring

private lemma stage2NormLhs_add {D s₁ s₂ n : ℕ} (z : Matrix (Fin D) (Fin n) ℝ) (k : Fin n)
    (u v : Stage2Point D s₁ s₂ n) :
    stage2NormLhs z k (addStage2Point u v) = stage2NormLhs z k u + stage2NormLhs z k v := by
  simp only [stage2NormLhs, addStage2Point, add_div, Finset.sum_add_distrib]; ring

private lemma sum_mul_add_scale {n : ℕ} (a u v : Fin n → ℝ) (c M : ℝ) :
    (∑ j : Fin n, a j * (c * u j + M * v j)) =
      c * (∑ j : Fin n, a j * u j) + M * (∑ j : Fin n, a j * v j) := by
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma stage2Obj_pos_of_feasible07 {D s₁ s₂ n : ℕ} {z : Matrix (Fin D) (Fin n) ℝ}
    {yD : Matrix (Fin s₁) (Fin n) ℝ} {yU : Matrix (Fin s₂) (Fin n) ℝ} {k : Fin n}
    {w : ℝ} {s : Stage2Point D s₁ s₂ n}
    (hyD : ∀ r₁, 0 < yD r₁ k) (hyU : ∀ r₂, 0 < yU r₂ k) (h : IsFeasibleMod07 z yD yU k w s) :
    0 < stage2Obj yD yU k s := by
  rw [isFeasibleMod07_iff] at h
  have h1 : 0 ≤ ∑ r₁, s.sDes r₁ / yD r₁ k :=
    Finset.sum_nonneg fun r₁ _ ↦ div_nonneg (h.2.2.2.2.2.2.2.2.2.1 r₁) (hyD r₁).le
  have h2 : 0 ≤ ∑ r₂, s.sUndes r₂ / yU r₂ k :=
    Finset.sum_nonneg fun r₂ _ ↦ div_nonneg (h.2.2.2.2.2.2.2.2.2.2 r₂) (hyU r₂).le
  have h3 := div_nonneg (add_nonneg h1 h2) (Nat.cast_nonneg (s₁ + s₂))
  rw [stage2Obj_def]; linarith [h.2.2.2.2.2.2.1]

private lemma stage2TightenSlacks_feasible {D s₁ s₂ n : ℕ} {z : Matrix (Fin D) (Fin n) ℝ}
    {yD : Matrix (Fin s₁) (Fin n) ℝ} {yU : Matrix (Fin s₂) (Fin n) ℝ} {k : Fin n}
    {w : ℝ} {s : Stage2Point D s₁ s₂ n}
    (hz : ∀ d, 0 < z d k) (hyD : ∀ r₁, 0 < yD r₁ k) (hyU : ∀ r₂, 0 < yU r₂ k)
    (h : IsFeasibleMod07 z yD yU k w s) :
    let u := stage2TightenSlacks z yD yU k s
    (∀ d, s.sInt d ≤ u.sInt d) ∧ (∀ r₁, s.sDes r₁ ≤ u.sDes r₁) ∧
    (∀ r₂, s.sUndes r₂ ≤ u.sUndes r₂) ∧ stage2Obj yD yU k s ≤ stage2Obj yD yU k u ∧
    stage2NormLhs z k u ≤ stage2NormLhs z k s ∧ stage2NormLhs z k s ≤ 1 ∧
    IsFeasibleMod07 z yD yU k (stage2Obj yD yU k u) u := by
  rcases (isFeasibleMod07_iff).mp h with
    ⟨_, hnorm, hz0, hyD0, hyU0, hsum, hp, hlam, hsInt, hsDes, hsUndes⟩
  have hI : ∀ d, s.sInt d ≤ (stage2TightenSlacks z yD yU k s).sInt d := fun d ↦ by
    dsimp [stage2TightenSlacks]; linarith [hz0 d]
  have hD : ∀ r₁, s.sDes r₁ ≤ (stage2TightenSlacks z yD yU k s).sDes r₁ := fun r₁ ↦ by
    dsimp [stage2TightenSlacks]; linarith [hyD0 r₁]
  have hU : ∀ r₂, s.sUndes r₂ ≤ (stage2TightenSlacks z yD yU k s).sUndes r₂ := fun r₂ ↦ by
    dsimp [stage2TightenSlacks]; linarith [hyU0 r₂]
  have hnl : stage2NormLhs z k (stage2TightenSlacks z yD yU k s) ≤ stage2NormLhs z k s :=
    sub_le_sub_left (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun d _ ↦ div_le_div_of_nonneg_right (hI d) (hz d).le)
      (Nat.cast_nonneg D)) _
  refine ⟨hI, hD, hU, ?_, hnl, hnorm, (isFeasibleMod07_iff).mpr ⟨sub_self _ |>.le, hnl.trans hnorm,
    fun d ↦ by dsimp [stage2TightenSlacks]; ring_nf; rfl,
    fun r₁ ↦ by dsimp [stage2TightenSlacks]; ring_nf; rfl,
    fun r₂ ↦ by dsimp [stage2TightenSlacks]; ring_nf; rfl, hsum, hp, hlam,
    fun d ↦ (hsInt d).trans (hI d), fun r₁ ↦ (hsDes r₁).trans (hD r₁),
    fun r₂ ↦ (hsUndes r₂).trans (hU r₂)⟩⟩
  rw [stage2Obj_def, stage2Obj_def]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add
    (Finset.sum_le_sum fun r₁ _ ↦ div_le_div_of_nonneg_right (hD r₁) (hyD r₁).le)
    (Finset.sum_le_sum fun r₂ _ ↦ div_le_div_of_nonneg_right (hU r₂) (hyU r₂).le))
    (Nat.cast_nonneg _))

private lemma isFeasibleMod05_tighten_comb {D s₁ s₂ n : ℕ} {z : Matrix (Fin D) (Fin n) ℝ}
    {yD : Matrix (Fin s₁) (Fin n) ℝ} {yU : Matrix (Fin s₂) (Fin n) ℝ} {k : Fin n}
    (hz : ∀ d, 0 < z d k) (hyD : ∀ r₁, 0 < yD r₁ k) (hyU : ∀ r₂, 0 < yU r₂ k)
    {w : ℝ} {s : Stage2Point D s₁ s₂ n} (hs : IsFeasibleMod07 z yD yU k w s)
    {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hnorm : c * stage2NormLhs z k (stage2TightenSlacks z yD yU k s) + M = 1) :
    IsFeasibleMod05 z yD yU k
      (addStage2Point (scaleStage2Point c (stage2TightenSlacks z yD yU k s))
        (scaleStage2Point M (stage2PointSelfEval D s₁ s₂ n k))) := by
  let u := stage2TightenSlacks z yD yU k s
  let s0 := stage2PointSelfEval D s₁ s₂ n k
  rcases (isFeasibleMod07_iff).mp (stage2TightenSlacks_feasible hz hyD hyU hs).2.2.2.2.2.2 with
    ⟨_, _, _, _, _, hsum, hp, hlam, hsInt, hsDes, hsUndes⟩
  rcases (isFeasibleMod05_iff).mp (stage2PointSelfEval_feasible_mod05 z yD yU k) with
    ⟨hs0_norm, hs0_z, hs0_D, hs0_U, hs0_sum, hs0_p, hs0_lam, hs0_I, hs0_sD, hs0_sU⟩
  rw [isFeasibleMod05_iff]
  refine ⟨?_, fun d ↦ ?_, fun r₁ ↦ ?_, fun r₂ ↦ ?_, ?_,
    by dsimp [addStage2Point, scaleStage2Point]; linarith [mul_pos hc hp, mul_nonneg hM hs0_p.le],
    fun j ↦ add_nonneg (mul_nonneg hc.le (hlam j)) (mul_nonneg hM (hs0_lam j)),
    fun d ↦ add_nonneg (mul_nonneg hc.le (hsInt d)) (mul_nonneg hM (hs0_I d)),
    fun r₁ ↦ add_nonneg (mul_nonneg hc.le (hsDes r₁)) (mul_nonneg hM (hs0_sD r₁)),
    fun r₂ ↦ add_nonneg (mul_nonneg hc.le (hsUndes r₂)) (mul_nonneg hM (hs0_sU r₂))⟩
  · change stage2NormLhs z k (addStage2Point (scaleStage2Point c u) (scaleStage2Point M s0)) = 1
    rw [stage2NormLhs_add, stage2NormLhs_scale, stage2NormLhs_scale]
    have h0 : stage2NormLhs z k s0 = 1 := hs0_norm
    rw [h0]; linarith
  · simp only [addStage2Point, scaleStage2Point, sum_mul_add_scale]
    have h1 : u.p * z d k - (∑ j, z d j * u.lam j) - u.sInt d = 0 := by
      dsimp [u, stage2TightenSlacks]; ring
    linear_combination c * h1 + M * hs0_z d
  · simp only [addStage2Point, scaleStage2Point, sum_mul_add_scale]
    have h1 : u.p * yD r₁ k - (∑ j, yD r₁ j * u.lam j) + u.sDes r₁ = 0 := by
      dsimp [u, stage2TightenSlacks]; ring
    linear_combination c * h1 + M * hs0_D r₁
  · simp only [addStage2Point, scaleStage2Point, sum_mul_add_scale]
    have h1 : -(u.p * yU r₂ k) + (∑ j, yU r₂ j * u.lam j) + u.sUndes r₂ = 0 := by
      dsimp [u, stage2TightenSlacks]; ring
    linear_combination c * h1 + M * hs0_U r₂
  · simp only [addStage2Point, scaleStage2Point, Finset.sum_add_distrib, ← Finset.mul_sum]
    linear_combination c * hsum + M * hs0_sum

private lemma isFeasibleMod05_scale_tighten {D s₁ s₂ n : ℕ} {z : Matrix (Fin D) (Fin n) ℝ}
    {yD : Matrix (Fin s₁) (Fin n) ℝ} {yU : Matrix (Fin s₂) (Fin n) ℝ} {k : Fin n}
    (hz : ∀ d, 0 < z d k) (hyD : ∀ r₁, 0 < yD r₁ k) (hyU : ∀ r₂, 0 < yU r₂ k)
    {w : ℝ} {s : Stage2Point D s₁ s₂ n} (hs : IsFeasibleMod07 z yD yU k w s)
    (hpos : 0 < stage2NormLhs z k (stage2TightenSlacks z yD yU k s)) :
    IsFeasibleMod05 z yD yU k (scaleStage2Point
      (1 / stage2NormLhs z k (stage2TightenSlacks z yD yU k s))
      (stage2TightenSlacks z yD yU k s)) := by
  have hcomb := isFeasibleMod05_tighten_comb hz hyD hyU hs (one_div_pos.mpr hpos) le_rfl
    (by simp [hpos.ne'])
  have heq : addStage2Point (scaleStage2Point
      (1 / stage2NormLhs z k (stage2TightenSlacks z yD yU k s))
      (stage2TightenSlacks z yD yU k s))
      (scaleStage2Point 0 (stage2PointSelfEval D s₁ s₂ n k)) =
      scaleStage2Point (1 / stage2NormLhs z k (stage2TightenSlacks z yD yU k s))
        (stage2TightenSlacks z yD yU k s) := by
    ext <;> simp [addStage2Point, scaleStage2Point]
  rwa [heq] at hcomb

private lemma mod05_unbounded_of_tighten_nonpos {D s₁ s₂ n : ℕ} {z : Matrix (Fin D) (Fin n) ℝ}
    {yD : Matrix (Fin s₁) (Fin n) ℝ} {yU : Matrix (Fin s₂) (Fin n) ℝ} {k : Fin n}
    (hz : ∀ d, 0 < z d k) (hyD : ∀ r₁, 0 < yD r₁ k) (hyU : ∀ r₂, 0 < yU r₂ k)
    {w : ℝ} {s : Stage2Point D s₁ s₂ n} (hs : IsFeasibleMod07 z yD yU k w s)
    (hnp : stage2NormLhs z k (stage2TightenSlacks z yD yU k s) ≤ 0) (B : ℝ) :
    ∃ v : Stage2Point D s₁ s₂ n, IsFeasibleMod05 z yD yU k v ∧ B < stage2Obj yD yU k v := by
  let u := stage2TightenSlacks z yD yU k s
  have hu_pos := stage2Obj_pos_of_feasible07 hyD hyU
    (stage2TightenSlacks_feasible hz hyD hyU hs).2.2.2.2.2.2
  let c : ℝ := (max B 0 + 1) / stage2Obj yD yU k u
  have hc : 0 < c := div_pos (by linarith [le_max_right B 0]) hu_pos
  let M : ℝ := 1 - c * stage2NormLhs z k u
  have hM : 0 ≤ M := by nlinarith [hc.le]
  refine ⟨_, isFeasibleMod05_tighten_comb hz hyD hyU hs hc hM (by dsimp [M]; ring), ?_⟩
  rw [stage2Obj_add, stage2Obj_scaleStage2Point, stage2Obj_scaleStage2Point,
    stage2Obj_stage2PointSelfEval]
  have hc_obj : c * stage2Obj yD yU k u = max B 0 + 1 := div_mul_cancel₀ _ hu_pos.ne'
  linarith [le_max_left B 0]

private lemma isFeasibleMod07_of_mod05 {D s₁ s₂ n : ℕ} {z : Matrix (Fin D) (Fin n) ℝ}
    {yD : Matrix (Fin s₁) (Fin n) ℝ} {yU : Matrix (Fin s₂) (Fin n) ℝ} {k : Fin n}
    {s : Stage2Point D s₁ s₂ n} (h : IsFeasibleMod05 z yD yU k s) :
    IsFeasibleMod07 z yD yU k (stage2Obj yD yU k s) s := by
  rw [isFeasibleMod05_iff] at h; rw [isFeasibleMod07_iff]
  exact ⟨sub_self _ |>.le, h.1.le, fun d ↦ (h.2.1 d).ge, fun r₁ ↦ (h.2.2.1 r₁).le,
    fun r₂ ↦ (h.2.2.2.1 r₂).le, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

/-- Any optimal `(w, s)` of Model `07` satisfies `w = stage2Obj yD yU k s`. -/
theorem eq_stage2Obj_of_isOptimalMod07 {D s₁ s₂ n : ℕ} {z : Matrix (Fin D) (Fin n) ℝ}
    {yD : Matrix (Fin s₁) (Fin n) ℝ} {yU : Matrix (Fin s₂) (Fin n) ℝ} {k : Fin n}
    {w : ℝ} {s : Stage2Point D s₁ s₂ n} (h : IsOptimalMod07 z yD yU k w s) :
    w = stage2Obj yD yU k s := by
  rw [isOptimalMod07_iff] at h
  exact le_antisymm (by linarith [(isFeasibleMod07_iff.mp h.1).1])
    (h.2 _ s ((isFeasibleMod07_iff).mpr ⟨sub_self _ |>.le, (isFeasibleMod07_iff.mp h.1).2⟩))

private lemma stage2_output_slacks_eq {D s₁ s₂ n : ℕ} {yD : Matrix (Fin s₁) (Fin n) ℝ}
    {yU : Matrix (Fin s₂) (Fin n) ℝ} {k : Fin n} (hyD : ∀ r₁, 0 < yD r₁ k)
    (hyU : ∀ r₂, 0 < yU r₂ k) (u s : Stage2Point D s₁ s₂ n) (hp : u.p = s.p)
    (hD : ∀ r₁, s.sDes r₁ ≤ u.sDes r₁) (hU : ∀ r₂, s.sUndes r₂ ≤ u.sUndes r₂)
    (hobj : stage2Obj yD yU k u = stage2Obj yD yU k s) :
    (∀ r₁, u.sDes r₁ = s.sDes r₁) ∧ (∀ r₂, u.sUndes r₂ = s.sUndes r₂) := by
  by_cases hzero : s₁ + s₂ = 0
  · exact ⟨fun r₁ ↦ Fin.elim0 (Nat.eq_zero_of_add_eq_zero_right hzero ▸ r₁),
      fun r₂ ↦ Fin.elim0 (Nat.eq_zero_of_add_eq_zero_left hzero ▸ r₂)⟩
  · have hs_pos : (0 : ℝ) < (s₁ + s₂ : ℕ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero)
    have hdiff : stage2Obj yD yU k u - stage2Obj yD yU k s = 0 := by linarith
    simp only [stage2Obj_def, hp] at hdiff
    have hdiv : ((∑ r₁, u.sDes r₁ / yD r₁ k - ∑ r₁, s.sDes r₁ / yD r₁ k) +
        (∑ r₂, u.sUndes r₂ / yU r₂ k - ∑ r₂, s.sUndes r₂ / yU r₂ k)) /
        ((s₁ + s₂ : ℕ) : ℝ) = 0 := by linear_combination hdiff
    have hsum_eq : (∑ r₁, (u.sDes r₁ - s.sDes r₁) / yD r₁ k) +
        (∑ r₂, (u.sUndes r₂ - s.sUndes r₂) / yU r₂ k) = 0 := by
      simpa only [← Finset.sum_sub_distrib, sub_div] using
        (div_eq_zero_iff.mp hdiv).resolve_right hs_pos.ne'
    have h1 : 0 ≤ ∑ r₁, (u.sDes r₁ - s.sDes r₁) / yD r₁ k :=
      Finset.sum_nonneg fun r₁ _ ↦ div_nonneg (sub_nonneg.mpr (hD r₁)) (hyD r₁).le
    have h2 : 0 ≤ ∑ r₂, (u.sUndes r₂ - s.sUndes r₂) / yU r₂ k :=
      Finset.sum_nonneg fun r₂ _ ↦ div_nonneg (sub_nonneg.mpr (hU r₂)) (hyU r₂).le
    refine ⟨fun r₁ ↦ ?_, fun r₂ ↦ ?_⟩
    · have hr := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
        div_nonneg (sub_nonneg.mpr (hD r)) (hyD r).le).mp (by linarith) r₁ (Finset.mem_univ r₁)
      linarith [(div_eq_zero_iff.mp hr).resolve_right (hyD r₁).ne']
    · have hr := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
        div_nonneg (sub_nonneg.mpr (hU r)) (hyU r).le).mp (by linarith) r₂ (Finset.mem_univ r₂)
      linarith [(div_eq_zero_iff.mp hr).resolve_right (hyU r₂).ne']

/-- Equivalence between repaired Stage 2 Models `05` and `07`. -/
theorem isOptimalMod05_iff_isOptimalMod07 {D s₁ s₂ n : ℕ} {z : Matrix (Fin D) (Fin n) ℝ}
    {yD : Matrix (Fin s₁) (Fin n) ℝ} {yU : Matrix (Fin s₂) (Fin n) ℝ} {k : Fin n}
    (hz : ∀ d, 0 < z d k) (hyD : ∀ r₁, 0 < yD r₁ k) (hyU : ∀ r₂, 0 < yU r₂ k)
    (s : Stage2Point D s₁ s₂ n) :
    IsOptimalMod05 z yD yU k s ↔ IsOptimalMod07 z yD yU k (stage2Obj yD yU k s) s := by
  constructor
  · intro h05; rw [isOptimalMod05_iff] at h05; rw [isOptimalMod07_iff]
    refine ⟨isFeasibleMod07_of_mod05 h05.1, fun w' s' hs' ↦ ?_⟩
    have hw' : w' ≤ stage2Obj yD yU k s' := by linarith [(isFeasibleMod07_iff.mp hs').1]
    have ht := stage2TightenSlacks_feasible hz hyD hyU hs'
    let u := stage2TightenSlacks z yD yU k s'
    by_cases hpos : 0 < stage2NormLhs z k u
    · have hopt := h05.2 _ (isFeasibleMod05_scale_tighten hz hyD hyU hs' hpos)
      rw [stage2Obj_scaleStage2Point] at hopt
      have hscale : stage2Obj yD yU k u ≤ (1 / stage2NormLhs z k u) * stage2Obj yD yU k u :=
        le_mul_of_one_le_left ((stage2Obj_pos_of_feasible07 hyD hyU hs').le.trans ht.2.2.2.1)
          ((one_le_div hpos).mpr (ht.2.2.2.2.1.trans ht.2.2.2.2.2.1))
      exact hw'.trans (ht.2.2.2.1.trans (hscale.trans hopt))
    · obtain ⟨v, hv05, hv_gt⟩ :=
        mod05_unbounded_of_tighten_nonpos hz hyD hyU hs' (not_lt.mp hpos) (stage2Obj yD yU k s)
      exact absurd (h05.2 v hv05) (not_le.mpr hv_gt)
  · intro h07; rw [isOptimalMod07_iff] at h07
    have ht := stage2TightenSlacks_feasible hz hyD hyU h07.1
    let u := stage2TightenSlacks z yD yU k s
    have hnorm_u_pos : 0 < stage2NormLhs z k u := by
      by_contra hnp
      obtain ⟨v, hv05, hv_gt⟩ :=
        mod05_unbounded_of_tighten_nonpos hz hyD hyU h07.1 (not_lt.mp hnp) (stage2Obj yD yU k s)
      exact absurd (h07.2 _ v (isFeasibleMod07_of_mod05 hv05)) (not_le.mpr hv_gt)
    have hnorm_u_eq : stage2NormLhs z k u = 1 := by
      refine le_antisymm (ht.2.2.2.2.1.trans ht.2.2.2.2.2.1) (not_lt.mp fun hlt ↦ ?_)
      have hopt := h07.2 _ _ (isFeasibleMod07_of_mod05
        (isFeasibleMod05_scale_tighten hz hyD hyU h07.1 hnorm_u_pos))
      rw [stage2Obj_scaleStage2Point] at hopt
      have hmul := lt_mul_of_one_lt_left (stage2Obj_pos_of_feasible07 hyD hyU ht.2.2.2.2.2.2)
        ((one_lt_div hnorm_u_pos).mpr hlt)
      linarith [ht.2.2.2.1]
    have hnorm_s_eq : stage2NormLhs z k s = 1 :=
      le_antisymm ht.2.2.2.2.2.1 (hnorm_u_eq ▸ ht.2.2.2.2.1)
    have hu07_p := (isFeasibleMod07_iff).mp ht.2.2.2.2.2.2
    have hu05 : IsFeasibleMod05 z yD yU k u := (isFeasibleMod05_iff).mpr ⟨hnorm_u_eq,
      fun d ↦ by dsimp [u, stage2TightenSlacks]; ring,
      fun r₁ ↦ by dsimp [u, stage2TightenSlacks]; ring,
      fun r₂ ↦ by dsimp [u, stage2TightenSlacks]; ring, hu07_p.2.2.2.2.2.1,
      hu07_p.2.2.2.2.2.2.1, hu07_p.2.2.2.2.2.2.2.1, hu07_p.2.2.2.2.2.2.2.2.1,
      hu07_p.2.2.2.2.2.2.2.2.2.1, hu07_p.2.2.2.2.2.2.2.2.2.2⟩
    have hout := stage2_output_slacks_eq hyD hyU u s rfl ht.2.1 ht.2.2.1
      (le_antisymm (h07.2 _ u (isFeasibleMod07_of_mod05 hu05)) ht.2.2.2.1)
    have hs_p := (isFeasibleMod07_iff).mp h07.1
    rw [isOptimalMod05_iff]
    refine ⟨(isFeasibleMod05_iff).mpr ⟨hnorm_s_eq, fun d ↦ ?_,
        fun r₁ ↦ by rw [← hout.1 r₁]; dsimp [u, stage2TightenSlacks]; ring,
        fun r₂ ↦ by rw [← hout.2 r₂]; dsimp [u, stage2TightenSlacks]; ring,
        hs_p.2.2.2.2.2.1, hs_p.2.2.2.2.2.2.1, hs_p.2.2.2.2.2.2.2.1, hs_p.2.2.2.2.2.2.2.2.1,
        hs_p.2.2.2.2.2.2.2.2.2.1, hs_p.2.2.2.2.2.2.2.2.2.2⟩,
      fun s' hs' ↦ h07.2 _ s' (isFeasibleMod07_of_mod05 hs')⟩
    have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (Fin.pos d)
    have hdiff : stage2NormLhs z k s - stage2NormLhs z k u = 0 := by linarith
    have hup : u.p = s.p := rfl
    have hdiv : ((∑ d', u.sInt d' / z d' k) - (∑ d', s.sInt d' / z d' k)) / (D : ℝ) = 0 := by
      simp only [stage2NormLhs, hup] at hdiff; linear_combination hdiff
    have hsum_eq : ∑ d' : Fin D, (u.sInt d' - s.sInt d') / z d' k = 0 := by
      simpa only [← Finset.sum_sub_distrib, sub_div] using
        (div_eq_zero_iff.mp hdiv).resolve_right hD_pos.ne'
    have hd_eq := (Finset.sum_eq_zero_iff_of_nonneg fun d' _ ↦
      div_nonneg (sub_nonneg.mpr (ht.1 d')) (hz d').le).mp hsum_eq d (Finset.mem_univ d)
    have hsInt_eq : u.sInt d = s.sInt d := by
      linarith [(div_eq_zero_iff.mp hd_eq).resolve_right (hz d).ne']
    rw [← hsInt_eq]; dsimp [u, stage2TightenSlacks]; ring

/-- Project a `Stage2EpigraphPoint` to `Stage2Point` by forgetting `(w, b, cDes, cUndes)`. -/
@[expose] def toStage2Point {D s₁ s₂ n : ℕ} (s : Stage2EpigraphPoint D s₁ s₂ n) :
    Stage2Point D s₁ s₂ n := ⟨s.p, s.lam, s.sInt, s.sDes, s.sUndes⟩

/-- Lift a `Stage2Point` with objective `w` to `Stage2EpigraphPoint` via exact ratios. -/
@[expose] noncomputable def toStage2EpigraphPoint {D s₁ s₂ n : ℕ}
    (z : Matrix (Fin D) (Fin n) ℝ) (yD : Matrix (Fin s₁) (Fin n) ℝ)
    (yU : Matrix (Fin s₂) (Fin n) ℝ) (k : Fin n) (w : ℝ)
    (s : Stage2Point D s₁ s₂ n) : Stage2EpigraphPoint D s₁ s₂ n :=
  ⟨w, s.p, s.lam, s.sInt, s.sDes, s.sUndes, fun d ↦ s.sInt d / z d k,
    fun r₁ ↦ s.sDes r₁ / yD r₁ k, fun r₂ ↦ s.sUndes r₂ / yU r₂ k⟩

private lemma isFeasibleMod09_of_mod07 {D s₁ s₂ n : ℕ} {z : Matrix (Fin D) (Fin n) ℝ}
    {yD : Matrix (Fin s₁) (Fin n) ℝ} {yU : Matrix (Fin s₂) (Fin n) ℝ} {k : Fin n}
    (hz : ∀ d, 0 < z d k) (hyD : ∀ r₁, 0 < yD r₁ k) (hyU : ∀ r₂, 0 < yU r₂ k)
    {w : ℝ} {s : Stage2Point D s₁ s₂ n} (h : IsFeasibleMod07 z yD yU k w s) :
    IsFeasibleMod09 z yD yU k (toStage2EpigraphPoint z yD yU k w s) := by
  rcases (isFeasibleMod07_iff).mp h with
    ⟨hw, hnorm, hz0, hyD0, hyU0, hsum, hp, hlam, hsInt, hsDes, hsUndes⟩
  rw [isFeasibleMod09_iff]
  refine ⟨?_, hnorm, hz0, hyD0, hyU0, hsum, fun r₁ ↦ ?_, fun r₂ ↦ ?_, fun d ↦ ?_,
    hp, hlam, hsInt, hsDes, hsUndes⟩
  · rw [stage2Obj_def] at hw; dsimp [toStage2EpigraphPoint]; linarith
  · dsimp [toStage2EpigraphPoint]; rw [mul_div_cancel₀ _ (hyD r₁).ne', sub_self]
  · dsimp [toStage2EpigraphPoint]; rw [mul_div_cancel₀ _ (hyU r₂).ne', sub_self]
  · dsimp [toStage2EpigraphPoint]; rw [mul_div_cancel₀ _ (hz d).ne', sub_self]

private lemma isFeasibleMod07_of_mod09 {D s₁ s₂ n : ℕ} {z : Matrix (Fin D) (Fin n) ℝ}
    {yD : Matrix (Fin s₁) (Fin n) ℝ} {yU : Matrix (Fin s₂) (Fin n) ℝ} {k : Fin n}
    (hz : ∀ d, 0 < z d k) (hyD : ∀ r₁, 0 < yD r₁ k) (hyU : ∀ r₂, 0 < yU r₂ k)
    {s : Stage2EpigraphPoint D s₁ s₂ n} (h : IsFeasibleMod09 z yD yU k s) :
    IsFeasibleMod07 z yD yU k s.w (toStage2Point s) := by
  rcases (isFeasibleMod09_iff).mp h with
    ⟨hw, hnorm, hz0, hyD0, hyU0, hsum, hcD, hcU, hb, hp, hlam, hsInt, hsDes, hsUndes⟩
  have hb_le : ∀ d, s.b d ≤ s.sInt d / z d k := fun d ↦
    (le_div_iff₀ (hz d)).mpr (by linarith [hb d, mul_comm (z d k) (s.b d)])
  have hcD_le : ∀ r₁, s.cDes r₁ ≤ s.sDes r₁ / yD r₁ k := fun r₁ ↦
    (le_div_iff₀ (hyD r₁)).mpr (by linarith [hcD r₁, mul_comm (yD r₁ k) (s.cDes r₁)])
  have hcU_le : ∀ r₂, s.cUndes r₂ ≤ s.sUndes r₂ / yU r₂ k := fun r₂ ↦
    (le_div_iff₀ (hyU r₂)).mpr (by linarith [hcU r₂, mul_comm (yU r₂ k) (s.cUndes r₂)])
  rw [isFeasibleMod07_iff]
  refine ⟨?_, ?_, hz0, hyD0, hyU0, hsum, hp, hlam, hsInt, hsDes, hsUndes⟩
  · rw [stage2Obj_def]
    have hsum_le : ((∑ r₁ : Fin s₁, s.cDes r₁) + (∑ r₂ : Fin s₂, s.cUndes r₂)) /
          ((s₁ + s₂ : ℕ) : ℝ) ≤ ((∑ r₁ : Fin s₁, s.sDes r₁ / yD r₁ k) +
          (∑ r₂ : Fin s₂, s.sUndes r₂ / yU r₂ k)) / ((s₁ + s₂ : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (add_le_add (Finset.sum_le_sum fun r₁ _ ↦ hcD_le r₁)
        (Finset.sum_le_sum fun r₂ _ ↦ hcU_le r₂)) (Nat.cast_nonneg (s₁ + s₂))
    dsimp [toStage2Point]; linarith
  · have hsum_le : (∑ d : Fin D, s.b d) / (D : ℝ) ≤ (∑ d : Fin D, s.sInt d / z d k) / (D : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun d _ ↦ hb_le d) (Nat.cast_nonneg D)
    dsimp [toStage2Point]; linarith

/-- Lifting an optimal solution of Model `07` to Model `09`. -/
theorem isOptimalMod07_to_isOptimalMod09 {D s₁ s₂ n : ℕ} {z : Matrix (Fin D) (Fin n) ℝ}
    {yD : Matrix (Fin s₁) (Fin n) ℝ} {yU : Matrix (Fin s₂) (Fin n) ℝ} {k : Fin n}
    (hz : ∀ d, 0 < z d k) (hyD : ∀ r₁, 0 < yD r₁ k) (hyU : ∀ r₂, 0 < yU r₂ k)
    {w : ℝ} {s : Stage2Point D s₁ s₂ n} (h : IsOptimalMod07 z yD yU k w s) :
    IsOptimalMod09 z yD yU k (toStage2EpigraphPoint z yD yU k w s) := by
  rw [isOptimalMod07_iff] at h; rw [isOptimalMod09_iff]
  exact ⟨isFeasibleMod09_of_mod07 hz hyD hyU h.1, fun s' hs' ↦
    h.2 s'.w (toStage2Point s') (isFeasibleMod07_of_mod09 hz hyD hyU hs')⟩

/-- Projecting an optimal solution of Model `09` to Model `07`. -/
theorem isOptimalMod09_to_isOptimalMod07 {D s₁ s₂ n : ℕ} {z : Matrix (Fin D) (Fin n) ℝ}
    {yD : Matrix (Fin s₁) (Fin n) ℝ} {yU : Matrix (Fin s₂) (Fin n) ℝ} {k : Fin n}
    (hz : ∀ d, 0 < z d k) (hyD : ∀ r₁, 0 < yD r₁ k) (hyU : ∀ r₂, 0 < yU r₂ k)
    {s : Stage2EpigraphPoint D s₁ s₂ n} (h : IsOptimalMod09 z yD yU k s) :
    IsOptimalMod07 z yD yU k s.w (toStage2Point s) := by
  rw [isOptimalMod09_iff] at h; rw [isOptimalMod07_iff]
  exact ⟨isFeasibleMod07_of_mod09 hz hyD hyU h.1, fun w' s' hs' ↦
    h.2 (toStage2EpigraphPoint z yD yU k w' s') (isFeasibleMod09_of_mod07 hz hyD hyU hs')⟩

/-- Equivalence between repaired Stage 2 Models `05` and `09`. -/
theorem isOptimalMod05_iff_isOptimalMod09 {D s₁ s₂ n : ℕ} {z : Matrix (Fin D) (Fin n) ℝ}
    {yD : Matrix (Fin s₁) (Fin n) ℝ} {yU : Matrix (Fin s₂) (Fin n) ℝ} {k : Fin n}
    (hz : ∀ d, 0 < z d k) (hyD : ∀ r₁, 0 < yD r₁ k) (hyU : ∀ r₂, 0 < yU r₂ k)
    (s : Stage2Point D s₁ s₂ n) :
    IsOptimalMod05 z yD yU k s ↔
      IsOptimalMod09 z yD yU k (toStage2EpigraphPoint z yD yU k (stage2Obj yD yU k s) s) := by
  refine ⟨fun h05 ↦ isOptimalMod07_to_isOptimalMod09 hz hyD hyU
      ((isOptimalMod05_iff_isOptimalMod07 hz hyD hyU s).mp h05), fun h09 ↦ ?_⟩
  have h07 := isOptimalMod09_to_isOptimalMod07 hz hyD hyU h09
  change IsOptimalMod07 z yD yU k (stage2Obj yD yU k s) s at h07
  exact (isOptimalMod05_iff_isOptimalMod07 hz hyD hyU s).mpr h07

/-- Projecting an optimal solution of Model `09` directly to Model `05`. -/
theorem isOptimalMod09_to_isOptimalMod05 {D s₁ s₂ n : ℕ} {z : Matrix (Fin D) (Fin n) ℝ}
    {yD : Matrix (Fin s₁) (Fin n) ℝ} {yU : Matrix (Fin s₂) (Fin n) ℝ} {k : Fin n}
    (hz : ∀ d, 0 < z d k) (hyD : ∀ r₁, 0 < yD r₁ k) (hyU : ∀ r₂, 0 < yU r₂ k)
    {s : Stage2EpigraphPoint D s₁ s₂ n} (h : IsOptimalMod09 z yD yU k s) :
    IsOptimalMod05 z yD yU k (toStage2Point s) ∧ s.w = stage2Obj yD yU k (toStage2Point s) := by
  have h07 := isOptimalMod09_to_isOptimalMod07 hz hyD hyU h
  have hw := eq_stage2Obj_of_isOptimalMod07 h07
  rw [hw] at h07
  exact ⟨(isOptimalMod05_iff_isOptimalMod07 hz hyD hyU _).mpr h07, hw⟩

end Stage2Equivalence

/-! ### 4. Stage 2 Efficiency (`Thm.effi2`) and Overall Efficiency -/

section Stage2Efficiency

/-- Self-evaluation `Stage2EpigraphPoint` (`w = 1, p₂ = 1, λ' = e_k`, zero slacks and ratios). -/
@[expose] def stage2SelfEval (D s₁ s₂ n : ℕ) (k : Fin n) : Stage2EpigraphPoint D s₁ s₂ n :=
  ⟨1, 1, Pi.single k 1, 0, 0, 0, 0, 0, 0⟩

/-- `stage2SelfEval` is unconditionally feasible in Model `09`. -/
theorem stage2SelfEval_feasible_mod09 {D s₁ s₂ n : ℕ} (z : Matrix (Fin D) (Fin n) ℝ)
    (yD : Matrix (Fin s₁) (Fin n) ℝ) (yU : Matrix (Fin s₂) (Fin n) ℝ) (k : Fin n) :
    IsFeasibleMod09 z yD yU k (stage2SelfEval D s₁ s₂ n k) := by
  rw [isFeasibleMod09_iff]
  refine ⟨by simp [stage2SelfEval], by simp [stage2SelfEval],
    fun _ ↦ by simp [stage2SelfEval, Pi.single_apply],
    fun _ ↦ by simp [stage2SelfEval, Pi.single_apply],
    fun _ ↦ by simp [stage2SelfEval, Pi.single_apply], by simp [stage2SelfEval],
    fun _ ↦ by simp [stage2SelfEval], fun _ ↦ by simp [stage2SelfEval],
    fun _ ↦ by simp [stage2SelfEval], zero_lt_one,
    fun j ↦ by by_cases hj : j = k <;> simp [stage2SelfEval, hj],
    fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩

/-- Theorem `Thm.effi2` (`template.tex:599-605`): every optimal solution of Model `09` has
`1 ≤ s.w` and `stage2Eff s ∈ (0, 1]`. -/
theorem thm_effi2 {D s₁ s₂ n : ℕ} {z : Matrix (Fin D) (Fin n) ℝ}
    {yD : Matrix (Fin s₁) (Fin n) ℝ} {yU : Matrix (Fin s₂) (Fin n) ℝ} {k : Fin n}
    {s : Stage2EpigraphPoint D s₁ s₂ n} (h : IsOptimalMod09 z yD yU k s) :
    1 ≤ s.w ∧ stage2Eff s ∈ Set.Ioc 0 1 := by
  rw [isOptimalMod09_iff] at h
  have hw : 1 ≤ s.w := h.2 _ (stage2SelfEval_feasible_mod09 z yD yU k)
  rw [stage2Eff_def]
  exact ⟨hw, one_div_pos.mpr (by linarith), div_le_one_of_le₀ hw (by linarith)⟩

/-- Analog of `Thm.effi2` directly for Model `05` (`1 ≤ stage2Obj` and
`stage2EffMod05 ∈ (0, 1]`). -/
theorem thm_effi2_mod05 {D s₁ s₂ n : ℕ} {z : Matrix (Fin D) (Fin n) ℝ}
    {yD : Matrix (Fin s₁) (Fin n) ℝ} {yU : Matrix (Fin s₂) (Fin n) ℝ} {k : Fin n}
    {s : Stage2Point D s₁ s₂ n} (h : IsOptimalMod05 z yD yU k s) :
    1 ≤ stage2Obj yD yU k s ∧ stage2EffMod05 yD yU k s ∈ Set.Ioc 0 1 := by
  rw [isOptimalMod05_iff] at h
  have hobj : 1 ≤ stage2Obj yD yU k s := by
    simpa using h.2 _ (stage2PointSelfEval_feasible_mod05 z yD yU k)
  rw [stage2EffMod05_def]
  exact ⟨hobj, one_div_pos.mpr (by linarith), div_le_one_of_le₀ hobj (by linarith)⟩

lemma stage2Eff_eq_one_iff {D s₁ s₂ n : ℕ} (s : Stage2EpigraphPoint D s₁ s₂ n) :
    stage2Eff s = 1 ↔ s.w = 1 := by
  rw [stage2Eff_def, one_div, inv_eq_one]

/-- Overall two-stage series efficiency `Eff_k^O = e1 * e2` lies in `(0, 1]` whenever
`e1, e2 ∈ (0, 1]` (`template.tex:595-597`). -/
theorem overallEff_mem_Ioc {e1 e2 : ℝ} (he1 : e1 ∈ Set.Ioc 0 1) (he2 : e2 ∈ Set.Ioc 0 1) :
    overallEff e1 e2 ∈ Set.Ioc 0 1 := by
  rw [overallEff_def]; exact ⟨mul_pos he1.1 he2.1, by nlinarith [he1.1, he1.2, he2.1, he2.2]⟩

/-- Overall two-stage series efficiency equals `1` iff both stage efficiencies equal `1`
(repairing `template.tex:596` typo `Eff_k^{2*} = 1 and Eff_k^{2*} = 1`). -/
theorem overallEff_eq_one_iff {e1 e2 : ℝ} (he1 : e1 ∈ Set.Ioc 0 1) (he2 : e2 ∈ Set.Ioc 0 1) :
    overallEff e1 e2 = 1 ↔ e1 = 1 ∧ e2 = 1 := by
  rw [overallEff_def]
  refine ⟨fun hmul ↦ ?_, by rintro ⟨rfl, rfl⟩; norm_num⟩
  by_contra hne
  rcases lt_or_eq_of_le he1.2 with h1 | rfl
  · have : e1 * e2 < 1 := by nlinarith [he1.1, he2.1, he2.2]
    linarith
  · have h2 : e2 < 1 := lt_of_le_of_ne he2.2 fun h ↦ hne ⟨rfl, h⟩
    linarith

end Stage2Efficiency

/-! ### 5. Non-Degenerate `Fin 2` Witness for Stage 2 Models `09` and `05` -/

section Stage2Witnesses

/-- Concrete positive-data `Fin 2` instance (`D = 1, s₁ = 1, s₂ = 1, n = 2`) where DMU `0` is
SSSBM-efficient (`w = 1`, `stage2Eff = 1`) and DMU `1` is strictly inefficient (`w = 7/2 > 1`,
`stage2Eff = 2/7 ∈ (0, 1)`), proving joint satisfiability of `IsOptimalMod09` and
`IsOptimalMod05`. -/
theorem exists_stage2_fin2_eff_and_ineff :
    ∃ (z : Matrix (Fin 1) (Fin 2) ℝ) (yD : Matrix (Fin 1) (Fin 2) ℝ)
      (yU : Matrix (Fin 1) (Fin 2) ℝ) (s0 s1 : Stage2EpigraphPoint 1 1 1 2),
      (∀ d j, 0 < z d j) ∧ (∀ r₁ j, 0 < yD r₁ j) ∧ (∀ r₂ j, 0 < yU r₂ j) ∧
      IsOptimalMod09 z yD yU 0 s0 ∧ IsOptimalMod05 z yD yU 0 (toStage2Point s0) ∧
      s0.w = 1 ∧ stage2Eff s0 = 1 ∧
      IsOptimalMod09 z yD yU 1 s1 ∧ IsOptimalMod05 z yD yU 1 (toStage2Point s1) ∧
      1 < s1.w ∧ stage2Eff s1 ∈ Set.Ioo 0 1 ∧
      stage2EffMod05 yD yU 1 (toStage2Point s1) ∈ Set.Ioo 0 1 := by
  let z : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 2]]
  let yD : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![2, 1]]
  let yU : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 2]]
  let s0 := stage2SelfEval 1 1 1 2 0
  let s1 : Stage2EpigraphPoint 1 1 1 2 := ⟨7 / 2, 2, ![2, 0], ![2], ![2], ![2], ![1], ![2], ![1]⟩
  have hz : ∀ d j, 0 < z d j := fun d j ↦ by fin_cases d; fin_cases j <;> norm_num [z]
  have hyD : ∀ r₁ j, 0 < yD r₁ j := fun r₁ j ↦ by fin_cases r₁; fin_cases j <;> norm_num [yD]
  have hyU : ∀ r₂ j, 0 < yU r₂ j := fun r₂ j ↦ by fin_cases r₂; fin_cases j <;> norm_num [yU]
  have h0_opt : IsOptimalMod09 z yD yU 0 s0 := by
    refine (isOptimalMod09_iff).mpr ⟨stage2SelfEval_feasible_mod09 z yD yU 0, fun s' hs' ↦ ?_⟩
    rcases (isFeasibleMod09_iff).mp hs' with
      ⟨hw, hnorm, hz0, hyD0, hyU0, hsum, hcD, hcU, hb, _, hlam, hsI, hsD, hsU⟩
    have hz_eq := hz0 0; have hyD_eq := hyD0 0; have hyU_eq := hyU0 0
    have hcD_eq := hcD 0; have hcU_eq := hcU 0; have hb_eq := hb 0
    have hlam1 := hlam 1; have hsI0 := hsI 0; have hsD0 := hsD 0; have hsU0 := hsU 0
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, z, yD, yU, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_add_one_eq_two]
      at hw hnorm hz_eq hyD_eq hyU_eq hsum hcD_eq hcU_eq hb_eq
    dsimp only [s0, stage2SelfEval]; linarith
  have h1_opt : IsOptimalMod09 z yD yU 1 s1 := by
    rw [isOptimalMod09_iff]
    refine ⟨(isFeasibleMod09_iff).mpr ?_, fun s' hs' ↦ ?_⟩
    · refine ⟨?_, ?_, Fin.forall_fin_one.mpr ?_, Fin.forall_fin_one.mpr ?_,
        Fin.forall_fin_one.mpr ?_, ?_, Fin.forall_fin_one.mpr ?_, Fin.forall_fin_one.mpr ?_,
        Fin.forall_fin_one.mpr ?_, ?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
        Fin.forall_fin_one.mpr ?_, Fin.forall_fin_one.mpr ?_, Fin.forall_fin_one.mpr ?_⟩ <;>
        norm_num [s1, z, yD, yU, Fin.sum_univ_one, Fin.sum_univ_two, one_add_one_eq_two]
    · rcases (isFeasibleMod09_iff).mp hs' with
        ⟨hw, hnorm, hz0, hyD0, hyU0, hsum, hcD, hcU, hb, _, hlam, _, _, _⟩
      have hz_eq := hz0 0; have hyD_eq := hyD0 0; have hyU_eq := hyU0 0
      have hcD_eq := hcD 0; have hcU_eq := hcU 0; have hb_eq := hb 0; have hlam1 := hlam 1
      simp only [Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, z, yD, yU, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_add_one_eq_two]
        at hw hnorm hz_eq hyD_eq hyU_eq hsum hcD_eq hcU_eq hb_eq
      dsimp only [s1]; linarith
  have h0_05 := isOptimalMod09_to_isOptimalMod05 (hz · 0) (hyD · 0) (hyU · 0) h0_opt
  have h1_05 := isOptimalMod09_to_isOptimalMod05 (hz · 1) (hyD · 1) (hyU · 1) h1_opt
  refine ⟨z, yD, yU, s0, s1, hz, hyD, hyU, h0_opt, h0_05.1, rfl,
    by simp [stage2Eff_def, s0, stage2SelfEval], h1_opt, h1_05.1, by norm_num [s1], ?_, ?_⟩
  · simp only [stage2Eff_def, s1, Set.mem_Ioo]; constructor <;> norm_num
  · rw [stage2EffMod05_def, ← h1_05.2]; simp only [s1, Set.mem_Ioo]; constructor <;> norm_num

end Stage2Witnesses

end Papers.arxiv_2110_11042

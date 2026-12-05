module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue M. Lu, "Householder Dice: A Matrix-Free
   Algorithm for Simulating Dynamics on Gaussian and Random Orthogonal Ensembles",
   arXiv:2101.07464, https://arxiv.org/abs/2101.07464, DOI:
   https://doi.org/10.1109/tit.2021.3114351. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07464.HaarDice

import Mathlib.Tactic.Ring

/-!
# Bi-Invariant Ensemble `Q = U Σ V`: State, Invariant Representation, and Pathwise Coupling

Definitions (`rectDiagMatrix`, `BiHaarHDState`, `biHaarStepAdvance`, `biHaarHDState`,
`hdBiHaarTrajectory`, `biHaarRep`), algebraic step identity (`biHaarRep_step`), and pathwise
coupling (`biHaarRep_applyMode_eq`, `directTrajectory_biHaarRep_eq`) for `Q = U * S * V`
(``, Section 3.4 of `arXiv:2101.07464`), proved under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2101_07464

open Complex Filter Function Matrix MeasureTheory ProbabilityTheory Set TauCeti
open scoped ComplexConjugate ENNReal Matrix

/-! ### Rectangular diagonal matrices (``) -/

section RectDiag

/-- Rectangular `m × n` diagonal matrix with diagonal entries `σ : Fin (min m n) → 𝕜`. -/
def rectDiagMatrix {𝕜 : Type*} [Zero 𝕜] (m n : ℕ) (σ : Fin (min m n) → 𝕜) :
    Matrix (Fin m) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦ if h : i.1 = j.1 then σ ⟨i.1, lt_min i.isLt (h ▸ j.isLt)⟩ else 0

theorem rectDiagMatrix_def {𝕜 : Type*} [Zero 𝕜] (m n : ℕ) (σ : Fin (min m n) → 𝕜) :
    rectDiagMatrix m n σ =
      Matrix.of fun i j ↦ if h : i.1 = j.1 then σ ⟨i.1, lt_min i.isLt (h ▸ j.isLt)⟩ else 0 :=
  (rfl)

@[simp] theorem rectDiagMatrix_apply_eq {𝕜 : Type*} [Zero 𝕜] {m n : ℕ} (σ : Fin (min m n) → 𝕜)
    {i : Fin m} {j : Fin n} (h : i.1 = j.1) :
    rectDiagMatrix m n σ i j = σ ⟨i.1, lt_min i.isLt (h ▸ j.isLt)⟩ := by
  simp [rectDiagMatrix, h]

@[simp] theorem rectDiagMatrix_apply_ne {𝕜 : Type*} [Zero 𝕜] {m n : ℕ} (σ : Fin (min m n) → 𝕜)
    {i : Fin m} {j : Fin n} (h : i.1 ≠ j.1) :
    rectDiagMatrix m n σ i j = 0 := by
  simp [rectDiagMatrix, h]

theorem measurable_rectDiagMatrix {𝕜 : Type*} [MeasurableSpace 𝕜] [Zero 𝕜] (m n : ℕ) :
    Measurable (rectDiagMatrix (𝕜 := 𝕜) m n) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  by_cases h : i.1 = j.1
  · simp_rw [rectDiagMatrix_apply_eq _ h]
    exact measurable_pi_apply (⟨i.1, lt_min i.isLt (h ▸ j.isLt)⟩ : Fin (min m n))
  · simp_rw [rectDiagMatrix_apply_ne _ h]
    exact measurable_const

end RectDiag

/-! ### Coupled two-matrix Householder Dice state and trajectory -/

section BiHaarState

/-- Internal state maintained by the coupled Householder Dice algorithm for `Q = U * S * V`. -/
@[ext]
structure BiHaarHDState (𝕜 : Type*) [CommRing 𝕜] [StarRing 𝕜] (m n T d : ℕ)
    (initMode : Fin d → AccessMode) (mode : Fin T → AccessMode) (finalMode : AccessMode) where
  /-- Current trajectory buffer `x : TrajVec 𝕜 m n T d initMode mode finalMode`. -/
  x : TrajVec 𝕜 m n T d initMode mode finalMode
  /-- Left Householder reflectors `LU : ℕ → U(m)` for `U`. -/
  LU : ℕ → Matrix.unitaryGroup (Fin m) 𝕜
  /-- Right Householder reflectors `RU : ℕ → U(m)` for `U`. -/
  RU : ℕ → Matrix.unitaryGroup (Fin m) 𝕜
  /-- Left Householder reflectors `LV : ℕ → U(n)` for `V`. -/
  LV : ℕ → Matrix.unitaryGroup (Fin n) 𝕜
  /-- Right Householder reflectors `RV : ℕ → U(n)` for `V`. -/
  RV : ℕ → Matrix.unitaryGroup (Fin n) 𝕜

/-- One coupled step advancing `(LU, RU, LV, RV)` and outputting `Q *ᵥ x` (`.direct`, stepping `V`
then `U`) or `Qᴴ *ᵥ x` (`.adjoint`, stepping `U` then `V`) for `Q = U * S * V`. -/
def biHaarStepAdvance {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ} (S : Matrix (Fin m) (Fin n) 𝕜)
    (md : AccessMode) (LU RU : ℕ → Matrix.unitaryGroup (Fin m) 𝕜)
    (LV RV : ℕ → Matrix.unitaryGroup (Fin n) 𝕜) (k : ℕ) (hk_m : k < m) (hk_n : k < n)
    (xt : Fin (inDim m n md) → 𝕜) (gUk : Fin m → 𝕜) (gVk : Fin n → 𝕜) :
    ((ℕ → Matrix.unitaryGroup (Fin m) 𝕜) × (ℕ → Matrix.unitaryGroup (Fin m) 𝕜) ×
     (ℕ → Matrix.unitaryGroup (Fin n) 𝕜) × (ℕ → Matrix.unitaryGroup (Fin n) 𝕜)) ×
      (Fin (outDim m n md) → 𝕜) :=
  match md with
  | .direct =>
    let LV' := Function.update LV k (haarStepL .direct LV RV k hk_n xt gVk)
    let RV' := Function.update RV k (haarStepR .direct LV RV k hk_n xt gVk)
    let yV := haarStepY .direct LV RV k hk_n xt gVk
    let w := S *ᵥ yV
    let LU' := Function.update LU k (haarStepL .direct LU RU k hk_m w gUk)
    let RU' := Function.update RU k (haarStepR .direct LU RU k hk_m w gUk)
    let yU := haarStepY .direct LU RU k hk_m w gUk
    ((LU', RU', LV', RV'), yU)
  | .adjoint =>
    let LU' := Function.update LU k (haarStepL .adjoint LU RU k hk_m xt gUk)
    let RU' := Function.update RU k (haarStepR .adjoint LU RU k hk_m xt gUk)
    let yU := haarStepY .adjoint LU RU k hk_m xt gUk
    let w := Sᴴ *ᵥ yU
    let LV' := Function.update LV k (haarStepL .adjoint LV RV k hk_n w gVk)
    let RV' := Function.update RV k (haarStepR .adjoint LV RV k hk_n w gVk)
    let yV := haarStepY .adjoint LV RV k hk_n w gVk
    ((LU', RU', LV', RV'), yV)

theorem biHaarStepAdvance_direct {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ} (S : Matrix (Fin m) (Fin n) 𝕜)
    {md : AccessMode} (hmd : md = .direct) (LU RU : ℕ → Matrix.unitaryGroup (Fin m) 𝕜)
    (LV RV : ℕ → Matrix.unitaryGroup (Fin n) 𝕜) (k : ℕ) (hk_m : k < m) (hk_n : k < n)
    (xt : Fin (inDim m n md) → 𝕜) (gUk : Fin m → 𝕜) (gVk : Fin n → 𝕜) :
    let xt_n : Fin n → 𝕜 := castVec (by rw [hmd, inDim_direct]) xt
    let yV := haarStepY .direct LV RV k hk_n xt_n gVk
    let w := S *ᵥ yV
    biHaarStepAdvance S md LU RU LV RV k hk_m hk_n xt gUk gVk =
      ((Function.update LU k (haarStepL .direct LU RU k hk_m w gUk),
        Function.update RU k (haarStepR .direct LU RU k hk_m w gUk),
        Function.update LV k (haarStepL .direct LV RV k hk_n xt_n gVk),
        Function.update RV k (haarStepR .direct LV RV k hk_n xt_n gVk)),
       castVec (by rw [hmd, outDim_direct]) (haarStepY .direct LU RU k hk_m w gUk)) := by
  subst hmd; dsimp only [biHaarStepAdvance]
  let xt' : Fin n → 𝕜 := xt
  have hxt : xt' = castVec (inDim_direct m n) xt := (castVec_rfl xt).symm
  change ((Function.update LU k (haarStepL .direct LU RU k hk_m
      (S *ᵥ haarStepY .direct LV RV k hk_n xt' gVk) gUk),
    Function.update RU k (haarStepR .direct LU RU k hk_m
      (S *ᵥ haarStepY .direct LV RV k hk_n xt' gVk) gUk),
    Function.update LV k (haarStepL .direct LV RV k hk_n xt' gVk),
    Function.update RV k (haarStepR .direct LV RV k hk_n xt' gVk)),
    haarStepY .direct LU RU k hk_m (S *ᵥ haarStepY .direct LV RV k hk_n xt' gVk) gUk) = _
  rw [hxt]; exact congrArg (Prod.mk _) (castVec_rfl _).symm

theorem biHaarStepAdvance_adjoint {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ} (S : Matrix (Fin m) (Fin n) 𝕜)
    {md : AccessMode} (hmd : md = .adjoint) (LU RU : ℕ → Matrix.unitaryGroup (Fin m) 𝕜)
    (LV RV : ℕ → Matrix.unitaryGroup (Fin n) 𝕜) (k : ℕ) (hk_m : k < m) (hk_n : k < n)
    (xt : Fin (inDim m n md) → 𝕜) (gUk : Fin m → 𝕜) (gVk : Fin n → 𝕜) :
    let xt_m : Fin m → 𝕜 := castVec (by rw [hmd, inDim_adjoint]) xt
    let yU := haarStepY .adjoint LU RU k hk_m xt_m gUk
    let w := Sᴴ *ᵥ yU
    biHaarStepAdvance S md LU RU LV RV k hk_m hk_n xt gUk gVk =
      ((Function.update LU k (haarStepL .adjoint LU RU k hk_m xt_m gUk),
        Function.update RU k (haarStepR .adjoint LU RU k hk_m xt_m gUk),
        Function.update LV k (haarStepL .adjoint LV RV k hk_n w gVk),
        Function.update RV k (haarStepR .adjoint LV RV k hk_n w gVk)),
       castVec (by rw [hmd, outDim_adjoint]) (haarStepY .adjoint LV RV k hk_n w gVk)) := by
  subst hmd; dsimp only [biHaarStepAdvance]
  let xt' : Fin m → 𝕜 := xt
  have hxt : xt' = castVec (inDim_adjoint m n) xt := (castVec_rfl xt).symm
  change ((Function.update LU k (haarStepL .adjoint LU RU k hk_m xt' gUk),
    Function.update RU k (haarStepR .adjoint LU RU k hk_m xt' gUk),
    Function.update LV k (haarStepL .adjoint LV RV k hk_n
      (Sᴴ *ᵥ haarStepY .adjoint LU RU k hk_m xt' gUk) gVk),
    Function.update RV k (haarStepR .adjoint LV RV k hk_n
      (Sᴴ *ᵥ haarStepY .adjoint LU RU k hk_m xt' gUk) gVk)),
    haarStepY .adjoint LV RV k hk_n (Sᴴ *ᵥ haarStepY .adjoint LU RU k hk_m xt' gUk) gVk) = _
  rw [hxt]; exact congrArg (Prod.mk _) (castVec_rfl _).symm

/-- Recursive coupled Householder Dice state after `k ≤ T` steps (`T ≤ min m n`). -/
def biHaarHDState {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ} (hm : T ≤ m) (hn : T ≤ n)
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (S : Matrix (Fin m) (Fin n) 𝕜) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode) :
    ∀ k : ℕ, k ≤ T → HaarStepVecs 𝕜 m k → HaarStepVecs 𝕜 n k →
      BiHaarHDState 𝕜 m n T d initMode mode finalMode
  | 0, _, _, _ =>
    { x := fun i ↦ if hi : i.1 < d + 1 then
          castVec (congrArg (trajDim m n initMode mode finalMode) (Fin.ext rfl)) (xInit ⟨i.1, hi⟩)
        else 0
      LU := fun _ ↦ 1
      RU := fun _ ↦ 1
      LV := fun _ ↦ 1
      RV := fun _ ↦ 1 }
  | k + 1, hk1, gU, gV =>
    let st := biHaarHDState hm hn S f xInit k (Nat.le_of_succ_le hk1)
      (fun j ↦ gU j.castSucc) (fun j ↦ gV j.castSucc)
    let xt := castVec (trajDim_step_eq m n T d initMode mode finalMode ⟨k, hk1⟩)
      (st.x ⟨d + k, by omega⟩)
    let adv := biHaarStepAdvance S (mode ⟨k, hk1⟩) st.LU st.RU st.LV st.RV k
      (lt_of_lt_of_le hk1 hm) (lt_of_lt_of_le hk1 hn) xt (gU (Fin.last k)) (gV (Fin.last k))
    let win : ∀ j : Fin (d + 1),
        Fin (trajDim m n initMode mode finalMode ⟨d + k - j.1, by omega⟩) → 𝕜 :=
      fun j ↦ st.x ⟨d + k - j.1, by omega⟩
    { x := Function.update st.x ⟨d + k + 1, by omega⟩ (f ⟨k, hk1⟩ adv.2 win)
      LU := adv.1.1
      RU := adv.1.2.1
      LV := adv.1.2.2.1
      RV := adv.1.2.2.2 }

theorem biHaarHDState_zero {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ} (hm : T ≤ m) (hn : T ≤ n)
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (S : Matrix (Fin m) (Fin n) 𝕜) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode)
    (gU : HaarStepVecs 𝕜 m 0) (gV : HaarStepVecs 𝕜 n 0) :
    biHaarHDState hm hn S f xInit 0 (Nat.zero_le T) gU gV =
      { x := fun i ↦ if hi : i.1 < d + 1 then
            castVec (congrArg (trajDim m n initMode mode finalMode) (Fin.ext rfl))
              (xInit ⟨i.1, hi⟩)
          else 0
        LU := fun _ ↦ 1
        RU := fun _ ↦ 1
        LV := fun _ ↦ 1
        RV := fun _ ↦ 1 } := (rfl)

theorem biHaarHDState_succ {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ} (hm : T ≤ m) (hn : T ≤ n)
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (S : Matrix (Fin m) (Fin n) 𝕜) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode) (k : ℕ) (hk1 : k + 1 ≤ T)
    (gU : HaarStepVecs 𝕜 m (k + 1)) (gV : HaarStepVecs 𝕜 n (k + 1)) :
    biHaarHDState hm hn S f xInit (k + 1) hk1 gU gV =
      let st := biHaarHDState hm hn S f xInit k (Nat.le_of_succ_le hk1)
        (fun j ↦ gU j.castSucc) (fun j ↦ gV j.castSucc)
      let xt := castVec (trajDim_step_eq m n T d initMode mode finalMode ⟨k, hk1⟩)
        (st.x ⟨d + k, by omega⟩)
      let adv := biHaarStepAdvance S (mode ⟨k, hk1⟩) st.LU st.RU st.LV st.RV k
        (lt_of_lt_of_le hk1 hm) (lt_of_lt_of_le hk1 hn) xt (gU (Fin.last k)) (gV (Fin.last k))
      let win : ∀ j : Fin (d + 1),
          Fin (trajDim m n initMode mode finalMode ⟨d + k - j.1, by omega⟩) → 𝕜 :=
        fun j ↦ st.x ⟨d + k - j.1, by omega⟩
      { x := Function.update st.x ⟨d + k + 1, by omega⟩ (f ⟨k, hk1⟩ adv.2 win)
        LU := adv.1.1
        RU := adv.1.2.1
        LV := adv.1.2.2.1
        RV := adv.1.2.2.2 } := (rfl)

/-- Full trajectory of length `T + d + 1` generated by coupled Householder Dice for
`Q = U * S * V` (``). -/
def hdBiHaarTrajectory {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ} (hm : T ≤ m) (hn : T ≤ n)
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (S : Matrix (Fin m) (Fin n) 𝕜) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode)
    (gU : HaarStepVecs 𝕜 m T) (gV : HaarStepVecs 𝕜 n T) :
    TrajVec 𝕜 m n T d initMode mode finalMode :=
  (biHaarHDState hm hn S f xInit T le_rfl gU gV).x

theorem hdBiHaarTrajectory_def {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ} (hm : T ≤ m) (hn : T ≤ n)
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (S : Matrix (Fin m) (Fin n) 𝕜) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode)
    (gU : HaarStepVecs 𝕜 m T) (gV : HaarStepVecs 𝕜 n T) :
    hdBiHaarTrajectory hm hn S f xInit gU gV =
      (biHaarHDState hm hn S f xInit T le_rfl gU gV).x := (rfl)

theorem biHaarHDState_prefix_congr {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ} (hm : T ≤ m) (hn : T ≤ n)
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (S : Matrix (Fin m) (Fin n) 𝕜) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode) {k k' : ℕ} (hle : k ≤ k') (hk' : k' ≤ T)
    (gU : HaarStepVecs 𝕜 m k') (gV : HaarStepVecs 𝕜 n k') :
    let st := biHaarHDState hm hn S f xInit k (le_trans hle hk')
      (fun j ↦ gU ⟨j.1, by omega⟩) (fun j ↦ gV ⟨j.1, by omega⟩)
    let st' := biHaarHDState hm hn S f xInit k' hk' gU gV
    (∀ i : Fin (T + d + 1), i.1 ≤ d + k → st'.x i = st.x i) ∧
      (∀ j, j < k → st'.LU j = st.LU j ∧ st'.RU j = st.RU j ∧
        st'.LV j = st.LV j ∧ st'.RV j = st.RV j) := by
  induction k' with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact ⟨fun _ _ ↦ rfl, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | succ k' ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩⟩
    · have hk'_le : k ≤ k' := Nat.lt_succ_iff.mp hlt
      have ihk := ih hk'_le (Nat.le_of_succ_le hk') (fun j ↦ gU j.castSucc) (fun j ↦ gV j.castSucc)
      have hgU : (fun j : Fin k ↦ (fun j' : Fin k' ↦ gU j'.castSucc) ⟨j.1, by omega⟩) =
          fun j ↦ gU ⟨j.1, by omega⟩ := rfl
      have hgV : (fun j : Fin k ↦ (fun j' : Fin k' ↦ gV j'.castSucc) ⟨j.1, by omega⟩) =
          fun j ↦ gV ⟨j.1, by omega⟩ := rfl
      rw [hgU, hgV] at ihk
      rw [biHaarHDState_succ]; dsimp only
      refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
      · have hne : i ≠ ⟨d + k' + 1, by omega⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        rw [Function.update_of_ne hne]; exact ihk.1 i hi
      · have hne : j ≠ k' := by omega
        by_cases hmd : mode ⟨k', hk'⟩ = .direct
        · simp only [biHaarStepAdvance_direct _ hmd, Function.update_of_ne hne]
          exact ihk.2 j hj
        · have hmd' : mode ⟨k', hk'⟩ = .adjoint := by cases h : mode ⟨k', hk'⟩ <;> simp_all
          simp only [biHaarStepAdvance_adjoint _ hmd', Function.update_of_ne hne]
          exact ihk.2 j hj

theorem biHaarHDState_reflector_mem {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ} (hm : T ≤ m)
    (hn : T ≤ n) {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode}
    {finalMode : AccessMode} (S : Matrix (Fin m) (Fin n) 𝕜)
    (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode) :
    ∀ (k : ℕ) (hk : k ≤ T) (gU : HaarStepVecs 𝕜 m k) (gV : HaarStepVecs 𝕜 n k)
      (j : ℕ) (hj : j < k),
      let st := biHaarHDState hm hn S f xInit k hk gU gV
      (∃ v, st.LU j = genHouseholderUnitary ⟨j, lt_of_lt_of_le hj (le_trans hk hm)⟩ v) ∧
      (∃ v, st.RU j = genHouseholderUnitary ⟨j, lt_of_lt_of_le hj (le_trans hk hm)⟩ v) ∧
      (∃ v, st.LV j = genHouseholderUnitary ⟨j, lt_of_lt_of_le hj (le_trans hk hn)⟩ v) ∧
      (∃ v, st.RV j = genHouseholderUnitary ⟨j, lt_of_lt_of_le hj (le_trans hk hn)⟩ v)
  | 0, _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, hk1, gU, gV, j, hj => by
    rw [biHaarHDState_succ]; dsimp only
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · have ih := biHaarHDState_reflector_mem hm hn S f xInit k (Nat.le_of_succ_le hk1)
        (fun i ↦ gU i.castSucc) (fun i ↦ gV i.castSucc) j hlt
      by_cases hmd : mode ⟨k, hk1⟩ = .direct
      · simp only [biHaarStepAdvance_direct _ hmd, Function.update_of_ne (Nat.ne_of_lt hlt)]
        exact ih
      · have hmd' : mode ⟨k, hk1⟩ = .adjoint := by cases h : mode ⟨k, hk1⟩ <;> simp_all
        simp only [biHaarStepAdvance_adjoint _ hmd', Function.update_of_ne (Nat.ne_of_lt hlt)]
        exact ih
    · by_cases hmd : mode ⟨j, hk1⟩ = .direct
      · simp only [biHaarStepAdvance_direct _ hmd, Function.update_self, haarStepL_def,
          haarStepR_def]
        exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
      · have hmd' : mode ⟨j, hk1⟩ = .adjoint := by cases h : mode ⟨j, hk1⟩ <;> simp_all
        simp only [biHaarStepAdvance_adjoint _ hmd', Function.update_self, haarStepL_def,
          haarStepR_def]
        exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

end BiHaarState

/-! ### Coupled invariant representation and pathwise coupling (``) -/

section BiHaarCoupling

/-- Coupled invariant matrix representation `U^{(k)} * S * V^{(k)}` after `k ≤ T` steps. -/
def biHaarRep {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ} (hm : T ≤ m) (hn : T ≤ n)
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (S : Matrix (Fin m) (Fin n) 𝕜) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (k : ℕ) (hk : k ≤ T) (xInit : InitVec 𝕜 m n T d initMode mode finalMode)
    (gU : HaarStepVecs 𝕜 m k) (gV : HaarStepVecs 𝕜 n k)
    (U_sub : Matrix.unitaryGroup (Fin (m - k)) 𝕜)
    (V_sub : Matrix.unitaryGroup (Fin (n - k)) 𝕜) : Matrix (Fin m) (Fin n) 𝕜 :=
  let st := biHaarHDState hm hn S f xInit k hk gU gV
  (haarRepMatrix m k st.LU st.RU U_sub).1 * S * (haarRepMatrix n k st.LV st.RV V_sub).1

theorem biHaarRep_def {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ} (hm : T ≤ m) (hn : T ≤ n)
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (S : Matrix (Fin m) (Fin n) 𝕜) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (k : ℕ) (hk : k ≤ T) (xInit : InitVec 𝕜 m n T d initMode mode finalMode)
    (gU : HaarStepVecs 𝕜 m k) (gV : HaarStepVecs 𝕜 n k)
    (U_sub : Matrix.unitaryGroup (Fin (m - k)) 𝕜)
    (V_sub : Matrix.unitaryGroup (Fin (n - k)) 𝕜) :
    biHaarRep hm hn S f k hk xInit gU gV U_sub V_sub =
      let st := biHaarHDState hm hn S f xInit k hk gU gV
      (haarRepMatrix m k st.LU st.RU U_sub).1 * S *
        (haarRepMatrix n k st.LV st.RV V_sub).1 := (rfl)

private lemma haarRepMatrix_zero_one {𝕜 : Type*} [RCLike 𝕜] (p : ℕ)
    (L R : ℕ → Matrix.unitaryGroup (Fin p) 𝕜) (Q_sub : Matrix.unitaryGroup (Fin (p - 0)) 𝕜) :
    haarRepMatrix p 0 L R Q_sub = Q_sub := by
  rw [haarRepMatrix_def, unitaryPrefixProdRight_zero, unitaryPrefixProdRight_zero,
    inv_one, one_mul, mul_one]
  apply Subtype.ext; ext i j
  rw [coe_blockTailUnitary, blockTailMatrix_apply_of_le 0 _ (Nat.zero_le i.1) (Nat.zero_le j.1)]
  rfl

theorem biHaarRep_zero {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ} (hm : T ≤ m) (hn : T ≤ n)
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (S : Matrix (Fin m) (Fin n) 𝕜) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode)
    (gU : HaarStepVecs 𝕜 m 0) (gV : HaarStepVecs 𝕜 n 0)
    (U_sub : Matrix.unitaryGroup (Fin (m - 0)) 𝕜)
    (V_sub : Matrix.unitaryGroup (Fin (n - 0)) 𝕜) :
    biHaarRep hm hn S f 0 (Nat.zero_le T) xInit gU gV U_sub V_sub = U_sub.1 * S * V_sub.1 := by
  rw [biHaarRep_def]; dsimp only
  rw [haarRepMatrix_zero_one, haarRepMatrix_zero_one]

private lemma unitaryPrefixProdRight_update_self' {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {p : ℕ}
    (U : ℕ → Matrix.unitaryGroup (Fin p) 𝕜) (k : ℕ) (M : Matrix.unitaryGroup (Fin p) 𝕜) :
    unitaryPrefixProdRight (Function.update U k M) (k + 1) =
      M * unitaryPrefixProdRight U k := by
  rw [unitaryPrefixProdRight_step, Function.update_self]
  congr 1; exact unitaryPrefixProdRight_congr fun _ hj ↦ Function.update_of_ne hj.ne M U

private lemma haarRepMatrix_update_step {𝕜 : Type*} [RCLike 𝕜] {p : ℕ} (md : AccessMode)
    (L R : ℕ → Matrix.unitaryGroup (Fin p) 𝕜) (k : ℕ) (hk : k < p) (xt gk : Fin p → 𝕜)
    (Q_sub' : Matrix.unitaryGroup (Fin (p - (k + 1))) 𝕜) :
    haarRepMatrix p (k + 1) (Function.update L k (haarStepL md L R k hk xt gk))
        (Function.update R k (haarStepR md L R k hk xt gk)) Q_sub' =
      haarRepMatrix p k L R (haarStepSub md k hk (haarStepP md L R k xt) gk Q_sub') := by
  rw [haarRepMatrix_def, haarRepMatrix_def, unitaryPrefixProdRight_update_self',
    unitaryPrefixProdRight_update_self', _root_.mul_inv_rev]
  set Lk := haarStepL md L R k hk xt gk
  set Rk := haarStepR md L R k hk xt gk
  have hbt : (blockTailUnitary (𝕜 := 𝕜) p k)
      (haarStepSub md k hk (haarStepP md L R k xt) gk Q_sub') =
      Lk⁻¹ * blockTailUnitary p (k + 1) Q_sub' * Rk := by
    cases md <;> simp only [haarStepSub_def, map_mul, map_inv,
      blockTailUnitary_tailHouseholderUnitary ⟨k, hk⟩,
      blockTailUnitary_tailBlockOneUnitary hk Q_sub', Lk, Rk, haarStepL_def, haarStepR_def]
  calc
    (unitaryPrefixProdRight L k)⁻¹ * Lk⁻¹ * blockTailUnitary p (k + 1) Q_sub' *
        (Rk * unitaryPrefixProdRight R k)
      = (unitaryPrefixProdRight L k)⁻¹ * (Lk⁻¹ * blockTailUnitary p (k + 1) Q_sub' * Rk) *
          unitaryPrefixProdRight R k := by simp only [mul_assoc]
    _ = (unitaryPrefixProdRight L k)⁻¹ *
          blockTailUnitary p k (haarStepSub md k hk (haarStepP md L R k xt) gk Q_sub') *
          unitaryPrefixProdRight R k := by rw [← hbt]

/-- One-step algebraic replacement identity for `biHaarRep`. -/
theorem biHaarRep_step {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ} (hm : T ≤ m) (hn : T ≤ n)
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (S : Matrix (Fin m) (Fin n) 𝕜) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (k : ℕ) (hk1 : k + 1 ≤ T) (xInit : InitVec 𝕜 m n T d initMode mode finalMode)
    (gU : HaarStepVecs 𝕜 m (k + 1)) (gV : HaarStepVecs 𝕜 n (k + 1))
    (U_sub' : Matrix.unitaryGroup (Fin (m - (k + 1))) 𝕜)
    (V_sub' : Matrix.unitaryGroup (Fin (n - (k + 1))) 𝕜) :
    let gUPrev : HaarStepVecs 𝕜 m k := fun j ↦ gU j.castSucc
    let gVPrev : HaarStepVecs 𝕜 n k := fun j ↦ gV j.castSucc
    let st := biHaarHDState hm hn S f xInit k (Nat.le_of_succ_le hk1) gUPrev gVPrev
    let hk_m : k < m := lt_of_lt_of_le hk1 hm
    let hk_n : k < n := lt_of_lt_of_le hk1 hn
    let xt := castVec (trajDim_step_eq m n T d initMode mode finalMode ⟨k, hk1⟩)
      (st.x ⟨d + k, by omega⟩)
    let U_sub := if hmd : mode ⟨k, hk1⟩ = .direct then
        let yV := haarStepY .direct st.LV st.RV k hk_n (castVec (by rw [hmd, inDim_direct]) xt)
          (gV (Fin.last k))
        haarStepSub .direct k hk_m (haarStepP .direct st.LU st.RU k (S *ᵥ yV))
          (gU (Fin.last k)) U_sub'
      else
        let hmd' : mode ⟨k, hk1⟩ = .adjoint := by cases h : mode ⟨k, hk1⟩ <;> simp_all
        haarStepSub .adjoint k hk_m
          (haarStepP .adjoint st.LU st.RU k (castVec (by rw [hmd', inDim_adjoint]) xt))
          (gU (Fin.last k)) U_sub'
    let V_sub := if hmd : mode ⟨k, hk1⟩ = .direct then
        haarStepSub .direct k hk_n
          (haarStepP .direct st.LV st.RV k (castVec (by rw [hmd, inDim_direct]) xt))
          (gV (Fin.last k)) V_sub'
      else
        let hmd' : mode ⟨k, hk1⟩ = .adjoint := by cases h : mode ⟨k, hk1⟩ <;> simp_all
        let yU := haarStepY .adjoint st.LU st.RU k hk_m (castVec (by rw [hmd', inDim_adjoint]) xt)
          (gU (Fin.last k))
        haarStepSub .adjoint k hk_n (haarStepP .adjoint st.LV st.RV k (Sᴴ *ᵥ yU))
          (gV (Fin.last k)) V_sub'
    biHaarRep hm hn S f (k + 1) hk1 xInit gU gV U_sub' V_sub' =
      biHaarRep hm hn S f k (Nat.le_of_succ_le hk1) xInit gUPrev gVPrev U_sub V_sub := by
  dsimp only
  rw [biHaarRep_def, biHaarRep_def, biHaarHDState_succ]; dsimp only
  by_cases hmd : mode ⟨k, hk1⟩ = .direct
  · simp only [biHaarStepAdvance_direct _ hmd]
    split_ifs
    rw [haarRepMatrix_update_step, haarRepMatrix_update_step]
  · have hmd' : mode ⟨k, hk1⟩ = .adjoint := by cases h : mode ⟨k, hk1⟩ <;> simp_all
    simp only [biHaarStepAdvance_adjoint _ hmd']
    split_ifs
    rw [haarRepMatrix_update_step, haarRepMatrix_update_step]

private lemma castVec_eq_self' {𝕜 : Type*} {p : ℕ} (h : p = p) (v : Fin p → 𝕜) :
    castVec h v = v := castVec_rfl v

private lemma applyMode_eq_direct' {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (Q : Matrix (Fin m) (Fin n) 𝕜) {md : AccessMode} (hmd : md = .direct)
    (v : Fin (inDim m n md) → 𝕜) :
    applyMode Q md v = castVec (by rw [hmd, outDim_direct])
      (Q *ᵥ castVec (by rw [hmd, inDim_direct]) v) := by
  subst hmd
  have h1 : applyMode Q .direct v = applyMode Q .direct (castVec (by rw [inDim_direct]) v) := by
    congr 1; exact (castVec_eq_self' _ _).symm
  exact (h1.trans (applyMode_direct Q _)).trans (castVec_eq_self' _ _).symm

private lemma applyMode_eq_adjoint' {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (Q : Matrix (Fin m) (Fin n) 𝕜) {md : AccessMode} (hmd : md = .adjoint)
    (v : Fin (inDim m n md) → 𝕜) :
    applyMode Q md v = castVec (by rw [hmd, outDim_adjoint])
      (Qᴴ *ᵥ castVec (by rw [hmd, inDim_adjoint]) v) := by
  subst hmd
  have h1 : applyMode Q .adjoint v =
      applyMode Q .adjoint (castVec (by rw [inDim_adjoint]) v) := by
    congr 1; exact (castVec_eq_self' _ _).symm
  exact (h1.trans (applyMode_adjoint Q _)).trans (castVec_eq_self' _ _).symm

/-- Step matrix-vector coupling for `biHaarRep T`. -/
theorem biHaarRep_applyMode_eq {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ} (hm : T ≤ m) (hn : T ≤ n)
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (S : Matrix (Fin m) (Fin n) 𝕜) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode)
    (gU : HaarStepVecs 𝕜 m T) (gV : HaarStepVecs 𝕜 n T)
    (U_sub : Matrix.unitaryGroup (Fin (m - T)) 𝕜)
    (V_sub : Matrix.unitaryGroup (Fin (n - T)) 𝕜) (t : Fin T) :
    let stT := biHaarHDState hm hn S f xInit T le_rfl gU gV
    let st_t := biHaarHDState hm hn S f xInit t.1 (Nat.le_of_lt t.isLt)
      (fun j ↦ gU ⟨j.1, by omega⟩) (fun j ↦ gV ⟨j.1, by omega⟩)
    let xtT := castVec (trajDim_step_eq m n T d initMode mode finalMode t)
      (stT.x ⟨d + t.1, by omega⟩)
    let xt_t := castVec (trajDim_step_eq m n T d initMode mode finalMode t)
      (st_t.x ⟨d + t.1, by omega⟩)
    let rep := biHaarRep hm hn S f T le_rfl xInit gU gV U_sub V_sub
    applyMode rep (mode t) xtT =
      (biHaarStepAdvance S (mode t) st_t.LU st_t.RU st_t.LV st_t.RV t.1
        (lt_of_lt_of_le t.isLt hm) (lt_of_lt_of_le t.isLt hn) xt_t (gU t) (gV t)).2 := by
  intro stT st_t xtT xt_t rep
  set st_t1 := biHaarHDState hm hn S f xInit (t.1 + 1) t.isLt
    (fun j ↦ gU ⟨j.1, by omega⟩) (fun j ↦ gV ⟨j.1, by omega⟩)
  have hpref_t := biHaarHDState_prefix_congr hm hn S f xInit (Nat.le_of_lt t.isLt) le_rfl gU gV
  have hpref_t1 := biHaarHDState_prefix_congr hm hn S f xInit t.isLt le_rfl gU gV
  dsimp only at hpref_t hpref_t1
  have hxt_eq : xtT = xt_t := congrArg (castVec _) (hpref_t.1 ⟨d + t.1, by omega⟩ le_rfl)
  have hLU_mem : ∀ j (hj : j < T), ∃ v,
      stT.LU j = genHouseholderUnitary ⟨j, lt_of_lt_of_le hj hm⟩ v :=
    fun j hj ↦ (biHaarHDState_reflector_mem hm hn S f xInit T le_rfl gU gV j hj).1
  have hRU_mem : ∀ j (hj : j < T), ∃ v,
      stT.RU j = genHouseholderUnitary ⟨j, lt_of_lt_of_le hj hm⟩ v :=
    fun j hj ↦ (biHaarHDState_reflector_mem hm hn S f xInit T le_rfl gU gV j hj).2.1
  have hLV_mem : ∀ j (hj : j < T), ∃ v,
      stT.LV j = genHouseholderUnitary ⟨j, lt_of_lt_of_le hj hn⟩ v :=
    fun j hj ↦ (biHaarHDState_reflector_mem hm hn S f xInit T le_rfl gU gV j hj).2.2.1
  have hRV_mem : ∀ j (hj : j < T), ∃ v,
      stT.RV j = genHouseholderUnitary ⟨j, lt_of_lt_of_le hj hn⟩ v :=
    fun j hj ↦ (biHaarHDState_reflector_mem hm hn S f xInit T le_rfl gU gV j hj).2.2.2
  have hLU_pre := unitaryPrefixProdRight_congr fun j hj ↦ (hpref_t.2 j hj).1
  have hRU_pre := unitaryPrefixProdRight_congr fun j hj ↦ (hpref_t.2 j hj).2.1
  have hLV_pre := unitaryPrefixProdRight_congr fun j hj ↦ (hpref_t.2 j hj).2.2.1
  have hRV_pre := unitaryPrefixProdRight_congr fun j hj ↦ (hpref_t.2 j hj).2.2.2
  have hLU1_pre := unitaryPrefixProdRight_congr fun j hj ↦ (hpref_t1.2 j hj).1
  have hRU1_pre := unitaryPrefixProdRight_congr fun j hj ↦ (hpref_t1.2 j hj).2.1
  have hLV1_pre := unitaryPrefixProdRight_congr fun j hj ↦ (hpref_t1.2 j hj).2.2.1
  have hRV1_pre := unitaryPrefixProdRight_congr fun j hj ↦ (hpref_t1.2 j hj).2.2.2
  have hLU_self := (hpref_t1.2 t.1 (Nat.lt_succ_self t.1)).1
  have hRU_self := (hpref_t1.2 t.1 (Nat.lt_succ_self t.1)).2.1
  have hLV_self := (hpref_t1.2 t.1 (Nat.lt_succ_self t.1)).2.2.1
  have hRV_self := (hpref_t1.2 t.1 (Nat.lt_succ_self t.1)).2.2.2
  by_cases hmd : mode t = .direct
  · rw [applyMode_eq_direct' _ hmd, biHaarStepAdvance_direct _ hmd]; congr 1
    set x_n := castVec (by rw [hmd, inDim_direct]) xt_t
    have hV_step : (haarRepMatrix n T stT.LV stT.RV V_sub).1 *ᵥ x_n =
        haarStepY .direct st_t.LV st_t.RV t.1 (lt_of_lt_of_le t.isLt hn) x_n (gV t) := by
      have hRV_eq : AccessMode.direct = .direct →
          stT.RV t.1 = genHouseholderUnitary ⟨t.1, lt_of_lt_of_le t.isLt hn⟩
            ((unitaryPrefixProdRight stT.RV t.1).1 *ᵥ x_n) := fun _ ↦ by
        rw [hRV_self, hRV_pre, biHaarHDState_succ]; dsimp only
        rw [biHaarStepAdvance_direct _ hmd]; dsimp only
        rw [Function.update_self]; simp only [haarStepR_def, haarStepP_def]; rfl
      have hmV := haarRepMatrix_mulVec_eq hn stT.LV stT.RV hLV_mem hRV_mem V_sub t.isLt x_n .direct
        (fun h ↦ by cases h) hRV_eq
      rw [squareApplyMode_direct] at hmV
      rw [hmV, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, haarStepY_def]; dsimp only
      rw [hRV_pre, hLV1_pre, hRV_self, biHaarHDState_succ]; dsimp only
      rw [biHaarStepAdvance_direct _ hmd]; dsimp only
      rw [Function.update_self]; simp only [haarStepL_def, haarStepR_def, haarStepP_def]; rfl
    set w := S *ᵥ haarStepY .direct st_t.LV st_t.RV t.1 (lt_of_lt_of_le t.isLt hn) x_n (gV t)
    have hU_step : (haarRepMatrix m T stT.LU stT.RU U_sub).1 *ᵥ w =
        haarStepY .direct st_t.LU st_t.RU t.1 (lt_of_lt_of_le t.isLt hm) w (gU t) := by
      have hRU_eq : AccessMode.direct = .direct →
          stT.RU t.1 = genHouseholderUnitary ⟨t.1, lt_of_lt_of_le t.isLt hm⟩
            ((unitaryPrefixProdRight stT.RU t.1).1 *ᵥ w) := fun _ ↦ by
        rw [hRU_self, hRU_pre, biHaarHDState_succ]; dsimp only
        rw [biHaarStepAdvance_direct _ hmd]; dsimp only
        rw [Function.update_self]; simp only [haarStepR_def, haarStepP_def]; rfl
      have hmU := haarRepMatrix_mulVec_eq hm stT.LU stT.RU hLU_mem hRU_mem U_sub t.isLt w .direct
        (fun h ↦ by cases h) hRU_eq
      rw [squareApplyMode_direct] at hmU
      rw [hmU, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, haarStepY_def]; dsimp only
      rw [hRU_pre, hLU1_pre, hRU_self, biHaarHDState_succ]; dsimp only
      rw [biHaarStepAdvance_direct _ hmd]; dsimp only
      rw [Function.update_self]; simp only [haarStepL_def, haarStepR_def, haarStepP_def]; rfl
    dsimp only [rep]; rw [biHaarRep_def]; dsimp only
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxt_eq, hV_step, hU_step]
  · have hmd' : mode t = .adjoint := by cases h : mode t <;> simp_all
    rw [applyMode_eq_adjoint' _ hmd', biHaarStepAdvance_adjoint _ hmd']; congr 1
    set x_m := castVec (by rw [hmd', inDim_adjoint]) xt_t
    have hU_step : (haarRepMatrix m T stT.LU stT.RU U_sub).1ᴴ *ᵥ x_m =
        haarStepY .adjoint st_t.LU st_t.RU t.1 (lt_of_lt_of_le t.isLt hm) x_m (gU t) := by
      have hLU_eq : AccessMode.adjoint = .adjoint →
          stT.LU t.1 = genHouseholderUnitary ⟨t.1, lt_of_lt_of_le t.isLt hm⟩
            ((unitaryPrefixProdRight stT.LU t.1).1 *ᵥ x_m) := fun _ ↦ by
        rw [hLU_self, hLU_pre, biHaarHDState_succ]; dsimp only
        rw [biHaarStepAdvance_adjoint _ hmd']; dsimp only
        rw [Function.update_self]; simp only [haarStepL_def, haarStepP_def]; rfl
      have hmU := haarRepMatrix_mulVec_eq hm stT.LU stT.RU hLU_mem hRU_mem U_sub t.isLt x_m
        .adjoint hLU_eq (fun h ↦ by cases h)
      rw [squareApplyMode_adjoint] at hmU
      rw [hmU, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), haarStepY_def]; dsimp only
      rw [hLU_pre, hRU1_pre, hLU_self, biHaarHDState_succ]; dsimp only
      rw [biHaarStepAdvance_adjoint _ hmd']; dsimp only
      rw [Function.update_self]; simp only [haarStepL_def, haarStepR_def, haarStepP_def]; rfl
    set w := Sᴴ *ᵥ haarStepY .adjoint st_t.LU st_t.RU t.1 (lt_of_lt_of_le t.isLt hm) x_m (gU t)
    have hV_step : (haarRepMatrix n T stT.LV stT.RV V_sub).1ᴴ *ᵥ w =
        haarStepY .adjoint st_t.LV st_t.RV t.1 (lt_of_lt_of_le t.isLt hn) w (gV t) := by
      have hLV_eq : AccessMode.adjoint = .adjoint →
          stT.LV t.1 = genHouseholderUnitary ⟨t.1, lt_of_lt_of_le t.isLt hn⟩
            ((unitaryPrefixProdRight stT.LV t.1).1 *ᵥ w) := fun _ ↦ by
        rw [hLV_self, hLV_pre, biHaarHDState_succ]; dsimp only
        rw [biHaarStepAdvance_adjoint _ hmd']; dsimp only
        rw [Function.update_self]; simp only [haarStepL_def, haarStepP_def]; rfl
      have hmV := haarRepMatrix_mulVec_eq hn stT.LV stT.RV hLV_mem hRV_mem V_sub t.isLt w
        .adjoint hLV_eq (fun h ↦ by cases h)
      rw [squareApplyMode_adjoint] at hmV
      rw [hmV, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), haarStepY_def]; dsimp only
      rw [hLV_pre, hRV1_pre, hLV_self, biHaarHDState_succ]; dsimp only
      rw [biHaarStepAdvance_adjoint _ hmd']; dsimp only
      rw [Function.update_self]; simp only [haarStepL_def, haarStepR_def, haarStepP_def]; rfl
    dsimp only [rep]; rw [biHaarRep_def]; dsimp only
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxt_eq, hU_step, hV_step]

/-- **Pathwise coupling** for `Q = U * S * V` (``): direct simulation on `biHaarRep`
matches `hdBiHaarTrajectory` identically for all `xInit, gU, gV, U_sub, V_sub`. -/
theorem directTrajectory_biHaarRep_eq {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    (hm : T ≤ m) (hn : T ≤ n) {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode}
    {finalMode : AccessMode} (S : Matrix (Fin m) (Fin n) 𝕜)
    (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode)
    (gU : HaarStepVecs 𝕜 m T) (gV : HaarStepVecs 𝕜 n T)
    (U_sub : Matrix.unitaryGroup (Fin (m - T)) 𝕜)
    (V_sub : Matrix.unitaryGroup (Fin (n - T)) 𝕜) :
    let rep := biHaarRep hm hn S f T le_rfl xInit gU gV U_sub V_sub
    directTrajectory rep f xInit = hdBiHaarTrajectory hm hn S f xInit gU gV := by
  intro rep
  suffices hk : ∀ (k : ℕ) (hk : k ≤ T) (i : Fin (d + k + 1)),
      (biHaarHDState hm hn S f xInit k hk (fun j ↦ gU ⟨j.1, by omega⟩)
        (fun j ↦ gV ⟨j.1, by omega⟩)).x ⟨i.1, by omega⟩ =
        directTrajectory rep f xInit ⟨i.1, by omega⟩ by
    ext idx j; rw [hdBiHaarTrajectory_def]
    exact congrFun (hk T le_rfl ⟨idx.1, by omega⟩).symm j
  intro k hk
  induction k with
  | zero =>
    intro i; rw [biHaarHDState_zero]; dsimp only
    split_ifs with hi
    · rw [castVec_rfl]
      exact (directTrajectory_init rep f xInit ⟨i.1, hi⟩).symm
    · exact absurd i.isLt hi
  | succ k ih =>
    intro i
    by_cases hi : i.1 < d + k + 1
    · have hp := biHaarHDState_prefix_congr hm hn S f xInit (Nat.le_succ k) hk
        (fun j ↦ gU ⟨j.1, by omega⟩) (fun j ↦ gV ⟨j.1, by omega⟩)
      dsimp only at hp
      rw [hp.1 ⟨i.1, by omega⟩ (Nat.lt_succ_iff.mp hi)]
      exact ih (Nat.le_of_succ_le hk) ⟨i.1, hi⟩
    · have hi_eq : i.1 = d + k + 1 := by have := i.isLt; omega
      have hidx : (⟨i.1, by omega⟩ : Fin (T + d + 1)) = ⟨d + k + 1, by omega⟩ := Fin.ext hi_eq
      rw [hidx, biHaarHDState_succ]; dsimp only; rw [Function.update_self]
      let t : Fin T := ⟨k, hk⟩
      conv_rhs => change directTrajectory rep f xInit ⟨d + t.1 + 1, by omega⟩
      rw [directTrajectory_step]
      have hxt : (biHaarHDState hm hn S f xInit k (Nat.le_of_succ_le hk)
          (fun j ↦ gU ⟨j.1, by omega⟩) (fun j ↦ gV ⟨j.1, by omega⟩)).x ⟨d + k, by omega⟩ =
          directTrajectory rep f xInit ⟨d + t.1, by omega⟩ :=
        ih (Nat.le_of_succ_le hk) ⟨d + k, by omega⟩
      have hpref := biHaarHDState_prefix_congr hm hn S f xInit (Nat.le_of_lt hk) le_rfl gU gV
      dsimp only at hpref
      have hxt_T : (biHaarHDState hm hn S f xInit T le_rfl gU gV).x ⟨d + t.1, by omega⟩ =
          directTrajectory rep f xInit ⟨d + t.1, by omega⟩ := by
        rw [hpref.1 ⟨d + t.1, by omega⟩ le_rfl, hxt]
      have hm_eq := biHaarRep_applyMode_eq hm hn S f xInit gU gV U_sub V_sub t
      dsimp only at hm_eq
      rw [← hxt_T]
      congr 1
      · exact hm_eq.symm
      · funext j; exact ih (Nat.le_of_succ_le hk) ⟨d + k - j.1, by omega⟩

end BiHaarCoupling

end Papers.arxiv_2101_07464

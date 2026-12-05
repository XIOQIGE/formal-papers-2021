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

public import Papers.arxiv_2101_07464.Householder
public import Papers.arxiv_2101_07464.Dynamics

import Mathlib.Tactic.Ring

/-!
# Gaussian Householder Dice: Algorithm 1 State and Algebraic Step Coupling

Access counters (`rCount`, `lCount`), Gaussian step vector laws, recursive Algorithm 1 state
(`gaussHDState`, `hdGaussianTrajectory`, ``), measurability, algebraic
invariants, and the invariant matrix representation `gaussRep` (``) with its
step equation `gaussRep_step` (``, ``) and explicit low-step
factorizations from `arXiv:2101.07464`. Uses standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2101_07464

open Complex Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal Matrix

/-! ### Access counters (`rCount`, `lCount`) -/

section AccessCounters

/-- Number of `.direct` (`Q`) steps among indices `0 ≤ j < k`. -/
def rCount {T : ℕ} (mode : Fin T → AccessMode) : ℕ → ℕ
  | 0 => 0
  | k + 1 => rCount mode k + if hk : k < T then if mode ⟨k, hk⟩ = .direct then 1 else 0 else 0

/-- Number of `.adjoint` (`Qᴴ` / `Qᵀ`) steps among indices `0 ≤ j < k`. -/
def lCount {T : ℕ} (mode : Fin T → AccessMode) : ℕ → ℕ
  | 0 => 0
  | k + 1 => lCount mode k + if hk : k < T then if mode ⟨k, hk⟩ = .adjoint then 1 else 0 else 0

@[simp] theorem rCount_zero {T : ℕ} (mode : Fin T → AccessMode) : rCount mode 0 = 0 := by rfl
@[simp] theorem lCount_zero {T : ℕ} (mode : Fin T → AccessMode) : lCount mode 0 = 0 := by rfl

theorem rCount_succ_direct {T : ℕ} (mode : Fin T → AccessMode) {k : ℕ} (hk : k < T)
    (hmd : mode ⟨k, hk⟩ = .direct) : rCount mode (k + 1) = rCount mode k + 1 := by
  simp [rCount, hk, hmd]

theorem rCount_succ_adjoint {T : ℕ} (mode : Fin T → AccessMode) {k : ℕ} (hk : k < T)
    (hmd : mode ⟨k, hk⟩ = .adjoint) : rCount mode (k + 1) = rCount mode k := by
  simp [rCount, hk, hmd]

theorem lCount_succ_direct {T : ℕ} (mode : Fin T → AccessMode) {k : ℕ} (hk : k < T)
    (hmd : mode ⟨k, hk⟩ = .direct) : lCount mode (k + 1) = lCount mode k := by
  simp [lCount, hk, hmd]

theorem lCount_succ_adjoint {T : ℕ} (mode : Fin T → AccessMode) {k : ℕ} (hk : k < T)
    (hmd : mode ⟨k, hk⟩ = .adjoint) : lCount mode (k + 1) = lCount mode k + 1 := by
  simp [lCount, hk, hmd]

theorem rCount_add_lCount {T : ℕ} (mode : Fin T → AccessMode) {k : ℕ} (hk : k ≤ T) :
    rCount mode k + lCount mode k = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkT : k < T := hk
    have ihk := ih (Nat.le_of_lt hkT)
    cases hmd : mode ⟨k, hkT⟩
    · rw [rCount_succ_direct mode hkT hmd, lCount_succ_direct mode hkT hmd]; omega
    · rw [rCount_succ_adjoint mode hkT hmd, lCount_succ_adjoint mode hkT hmd]; omega

theorem rCount_le {T : ℕ} (mode : Fin T → AccessMode) (k : ℕ) : rCount mode k ≤ k := by
  induction k with
  | zero => simp
  | succ k ih => dsimp [rCount]; split_ifs <;> omega

theorem lCount_le {T : ℕ} (mode : Fin T → AccessMode) (k : ℕ) : lCount mode k ≤ k := by
  induction k with
  | zero => simp
  | succ k ih => dsimp [lCount]; split_ifs <;> omega

theorem rCount_mono {T : ℕ} (mode : Fin T → AccessMode) {j k : ℕ} (hjk : j ≤ k) :
    rCount mode j ≤ rCount mode k := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · have h1 := ih (Nat.lt_succ_iff.mp hlt); dsimp [rCount]; split_ifs <;> omega

theorem lCount_mono {T : ℕ} (mode : Fin T → AccessMode) {j k : ℕ} (hjk : j ≤ k) :
    lCount mode j ≤ lCount mode k := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · have h1 := ih (Nat.lt_succ_iff.mp hlt); dsimp [lCount]; split_ifs <;> omega

theorem rCount_lt {T n : ℕ} (mode : Fin T → AccessMode) (hn : T ≤ n) {k : ℕ} (hk : k < T) :
    rCount mode k < n :=
  lt_of_le_of_lt (rCount_le mode k) (lt_of_lt_of_le hk hn)

theorem lCount_lt {T m : ℕ} (mode : Fin T → AccessMode) (hm : T ≤ m) {k : ℕ} (hk : k < T) :
    lCount mode k < m :=
  lt_of_le_of_lt (lCount_le mode k) (lt_of_lt_of_le hk hm)

end AccessCounters

/-! ### Gaussian step vectors and Algorithm 1 (``) -/

section Algorithm1

/-- Full family of Gaussian step vectors `g_t ∈ 𝕜^{outDim m n (mode t)}` for `t : Fin T`. -/
@[expose, reducible] def GaussStepVecs (𝕜 : Type*) (m n T : ℕ) (mode : Fin T → AccessMode) :
    Type _ :=
  ∀ t : Fin T, Fin (outDim m n (mode t)) → 𝕜

/-- Prefix of Gaussian step vectors for indices `j : Fin k` (`hk : k ≤ T`). -/
@[expose, reducible] def GaussStepPrefix (𝕜 : Type*) (m n : ℕ) {T : ℕ}
    (mode : Fin T → AccessMode) (k : ℕ) (hk : k ≤ T) : Type _ :=
  ∀ j : Fin k, Fin (outDim m n (mode ⟨j.1, lt_of_lt_of_le j.isLt hk⟩)) → 𝕜

/-- Restrict a full `GaussStepVecs` family to its length-`k` prefix. -/
def restrictStepVecs {𝕜 : Type*} {m n T : ℕ} {mode : Fin T → AccessMode} (k : ℕ) (hk : k ≤ T)
    (g : GaussStepVecs 𝕜 m n T mode) : GaussStepPrefix 𝕜 m n mode k hk :=
  fun j ↦ g ⟨j.1, lt_of_lt_of_le j.isLt hk⟩

theorem restrictStepVecs_def {𝕜 : Type*} {m n T : ℕ} {mode : Fin T → AccessMode} (k : ℕ)
    (hk : k ≤ T) (g : GaussStepVecs 𝕜 m n T mode) :
    restrictStepVecs k hk g = fun j : Fin k ↦ g ⟨j.1, lt_of_lt_of_le j.isLt hk⟩ := by rfl

@[simp] theorem restrictStepVecs_apply {𝕜 : Type*} {m n T : ℕ} {mode : Fin T → AccessMode}
    (k : ℕ) (hk : k ≤ T) (g : GaussStepVecs 𝕜 m n T mode) (j : Fin k) :
    restrictStepVecs k hk g j = g ⟨j.1, lt_of_lt_of_le j.isLt hk⟩ := by rfl

@[simp] theorem restrictStepVecs_T {𝕜 : Type*} {m n T : ℕ} {mode : Fin T → AccessMode}
    (g : GaussStepVecs 𝕜 m n T mode) : restrictStepVecs T le_rfl g = g := by rfl

/-- Append a step vector `gk` at index `k` onto a length-`k` prefix `gPref`. -/
def snocGaussStep {𝕜 : Type*} {m n T : ℕ} {mode : Fin T → AccessMode} {k : ℕ} (hk1 : k + 1 ≤ T)
    (gPref : GaussStepPrefix 𝕜 m n mode k (Nat.le_of_succ_le hk1))
    (gk : Fin (outDim m n (mode ⟨k, hk1⟩)) → 𝕜) :
    GaussStepPrefix 𝕜 m n mode (k + 1) hk1 :=
  fun j ↦ if hj : j.1 < k then gPref ⟨j.1, hj⟩ else
    castVec (by congr 2; exact Fin.ext (by have := j.isLt; simp; omega)) gk

theorem snocGaussStep_def {𝕜 : Type*} {m n T : ℕ} {mode : Fin T → AccessMode} {k : ℕ}
    (hk1 : k + 1 ≤ T) (gPref : GaussStepPrefix 𝕜 m n mode k (Nat.le_of_succ_le hk1))
    (gk : Fin (outDim m n (mode ⟨k, hk1⟩)) → 𝕜) :
    snocGaussStep hk1 gPref gk = fun j : Fin (k + 1) ↦ if hj : j.1 < k then gPref ⟨j.1, hj⟩ else
      castVec (by congr 2; exact Fin.ext (by have := j.isLt; simp; omega)) gk := by rfl

@[simp] theorem snocGaussStep_castSucc {𝕜 : Type*} {m n T : ℕ} {mode : Fin T → AccessMode}
    {k : ℕ} (hk1 : k + 1 ≤ T) (gPref : GaussStepPrefix 𝕜 m n mode k (Nat.le_of_succ_le hk1))
    (gk : Fin (outDim m n (mode ⟨k, hk1⟩)) → 𝕜) (j : Fin k) :
    snocGaussStep hk1 gPref gk j.castSucc = gPref j := by
  simp [snocGaussStep, j.isLt]

@[simp] theorem snocGaussStep_last {𝕜 : Type*} {m n T : ℕ} {mode : Fin T → AccessMode}
    {k : ℕ} (hk1 : k + 1 ≤ T) (gPref : GaussStepPrefix 𝕜 m n mode k (Nat.le_of_succ_le hk1))
    (gk : Fin (outDim m n (mode ⟨k, hk1⟩)) → 𝕜) :
    snocGaussStep hk1 gPref gk (Fin.last k) = gk := by
  simp [snocGaussStep]

/-- Product probability measure on `GaussStepVecs` with i.i.d. entries distributed as `μ₀`. -/
def gaussStepMeasure {𝕜 : Type*} [MeasurableSpace 𝕜] (μ₀ : Measure 𝕜) (m n T : ℕ)
    (mode : Fin T → AccessMode) : Measure (GaussStepVecs 𝕜 m n T mode) :=
  Measure.pi fun _ ↦ Measure.pi fun _ ↦ μ₀

theorem gaussStepMeasure_def {𝕜 : Type*} [MeasurableSpace 𝕜] (μ₀ : Measure 𝕜) (m n T : ℕ)
    (mode : Fin T → AccessMode) :
    gaussStepMeasure μ₀ m n T mode = Measure.pi fun _ ↦ Measure.pi fun _ ↦ μ₀ := by rfl

instance isProbabilityMeasure_gaussStepMeasure {𝕜 : Type*} [MeasurableSpace 𝕜] (μ₀ : Measure 𝕜)
    [IsProbabilityMeasure μ₀] (m n T : ℕ) (mode : Fin T → AccessMode) :
    IsProbabilityMeasure (gaussStepMeasure μ₀ m n T mode) :=
  Measure.pi.instIsProbabilityMeasure _

/-- Product probability measure on the length-`k` prefix `GaussStepPrefix`. -/
def gaussStepMeasurePrefix {𝕜 : Type*} [MeasurableSpace 𝕜] (μ₀ : Measure 𝕜) (m n : ℕ)
    {T : ℕ} (mode : Fin T → AccessMode) (k : ℕ) (hk : k ≤ T) :
    Measure (GaussStepPrefix 𝕜 m n mode k hk) :=
  Measure.pi fun _ : Fin k ↦ Measure.pi fun _ ↦ μ₀

theorem gaussStepMeasurePrefix_def {𝕜 : Type*} [MeasurableSpace 𝕜] (μ₀ : Measure 𝕜) (m n : ℕ)
    {T : ℕ} (mode : Fin T → AccessMode) (k : ℕ) (hk : k ≤ T) :
    gaussStepMeasurePrefix μ₀ m n mode k hk = Measure.pi fun _ : Fin k ↦ Measure.pi fun _ ↦ μ₀ :=
  by rfl

instance isProbabilityMeasure_gaussStepMeasurePrefix {𝕜 : Type*} [MeasurableSpace 𝕜]
    (μ₀ : Measure 𝕜) [IsProbabilityMeasure μ₀] (m n T : ℕ) (mode : Fin T → AccessMode)
    (k : ℕ) (hk : k ≤ T) :
    IsProbabilityMeasure (gaussStepMeasurePrefix μ₀ m n mode k hk) :=
  Measure.pi.instIsProbabilityMeasure _

@[simp] theorem gaussStepMeasurePrefix_T {𝕜 : Type*} [MeasurableSpace 𝕜] (μ₀ : Measure 𝕜)
    (m n T : ℕ) (mode : Fin T → AccessMode) :
    gaussStepMeasurePrefix μ₀ m n mode T le_rfl = gaussStepMeasure μ₀ m n T mode := by rfl

/-- Reflector and rank-one basis accumulator maintained by Algorithm 1. -/
structure GaussRLUV (𝕜 : Type*) (m n : ℕ) where
  /-- Right generalized Householder reflectors `R 0, ..., R (r - 1)`. -/
  R : ℕ → Matrix (Fin n) (Fin n) 𝕜
  /-- Left generalized Householder reflectors `L 0, ..., L (ℓ - 1)`. -/
  L : ℕ → Matrix (Fin m) (Fin m) 𝕜
  /-- Rank-one left vectors `u 0, ..., u (k - 1)`. -/
  u : ℕ → (Fin m → 𝕜)
  /-- Rank-one right vectors `v 0, ..., v (k - 1)`. -/
  v : ℕ → (Fin n → 𝕜)

/-- Full internal state of Algorithm 1 (``) after `k` steps (`hk : k ≤ T`). -/
structure GaussHDState (𝕜 : Type*) (m n T d : ℕ) (initMode : Fin d → AccessMode)
    (mode : Fin T → AccessMode) (finalMode : AccessMode) (k : ℕ) (hk : k ≤ T) where
  /-- Trajectory prefix `x_0, ..., x_{d+k}`. -/
  xPref : PrefixVec 𝕜 m n T d initMode mode finalMode (d + k + 1) (by omega)
  /-- Reflectors and basis vectors `(R, L, u, v)`. -/
  rluv : GaussRLUV 𝕜 m n

/-- Initial reflector/basis accumulator `(I_n, I_m, 0, 0)`. -/
def gaussRLUVInit {𝕜 : Type*} [Semiring 𝕜] (m n : ℕ) : GaussRLUV 𝕜 m n where
  R := fun _ ↦ 1
  L := fun _ ↦ 1
  u := fun _ ↦ 0
  v := fun _ ↦ 0

/-- Single step update of `(R, L, u, v)` and output vector `y_k` in Algorithm 1
(``–``). -/
def gaussAdvance {𝕜 : Type*} [RCLike 𝕜] {m n T : ℕ} {mode : Fin T → AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (k : ℕ) (hk : k < T)
    (xt : Fin (inDim m n (mode ⟨k, hk⟩)) → 𝕜)
    (gk : Fin (outDim m n (mode ⟨k, hk⟩)) → 𝕜) (acc : GaussRLUV 𝕜 m n) :
    GaussRLUV 𝕜 m n × (Fin (outDim m n (mode ⟨k, hk⟩)) → 𝕜) :=
  let r := rCount mode k
  let ℓ := lCount mode k
  if hmd : mode ⟨k, hk⟩ = .direct then
    let hr : r < n := rCount_lt mode hn hk
    let xt_n : Fin n → 𝕜 := castVec (by rw [hmd, inDim_direct]) xt
    let gk_m : Fin m → 𝕜 := castVec (by rw [hmd, outDim_direct]) gk
    let Rk := genHouseholder ⟨r, hr⟩ (prefixProdRight acc.R r *ᵥ xt_n)
    let R' := Function.update acc.R r Rk
    let uk : Fin m → 𝕜 := (prefixProdRight acc.L ℓ)ᴴ *ᵥ (suffixProj m ℓ *ᵥ gk_m)
    let vk : Fin n → 𝕜 := (prefixProdRight R' (r + 1))ᴴ *ᵥ Pi.single ⟨r, hr⟩ (1 : 𝕜)
    let u' := Function.update acc.u k uk
    let v' := Function.update acc.v k vk
    let yk : Fin m → 𝕜 := ∑ i ∈ Finset.range (k + 1), (star (v' i) ⬝ᵥ xt_n) • u' i
    (⟨R', acc.L, u', v'⟩, castVec (by rw [hmd, outDim_direct]) yk)
  else
    have hmd' : mode ⟨k, hk⟩ = .adjoint := by cases h : mode ⟨k, hk⟩ <;> simp_all
    let hℓ : ℓ < m := lCount_lt mode hm hk
    let xt_m : Fin m → 𝕜 := castVec (by rw [hmd', inDim_adjoint]) xt
    let gk_n : Fin n → 𝕜 := castVec (by rw [hmd', outDim_adjoint]) gk
    let Lk := genHouseholder ⟨ℓ, hℓ⟩ (prefixProdRight acc.L ℓ *ᵥ xt_m)
    let L' := Function.update acc.L ℓ Lk
    let uk : Fin m → 𝕜 := (prefixProdRight L' (ℓ + 1))ᴴ *ᵥ Pi.single ⟨ℓ, hℓ⟩ (1 : 𝕜)
    let vk : Fin n → 𝕜 := (prefixProdRight acc.R r)ᴴ *ᵥ (suffixProj n r *ᵥ gk_n)
    let u' := Function.update acc.u k uk
    let v' := Function.update acc.v k vk
    let yk : Fin n → 𝕜 := ∑ i ∈ Finset.range (k + 1), (star (u' i) ⬝ᵥ xt_m) • v' i
    (⟨acc.R, L', u', v'⟩, castVec (by rw [hmd', outDim_adjoint]) yk)

theorem gaussAdvance_direct {𝕜 : Type*} [RCLike 𝕜] {m n T : ℕ} {mode : Fin T → AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (k : ℕ) (hk : k < T)
    (xt : Fin (inDim m n (mode ⟨k, hk⟩)) → 𝕜)
    (gk : Fin (outDim m n (mode ⟨k, hk⟩)) → 𝕜) (acc : GaussRLUV 𝕜 m n)
    (hmd : mode ⟨k, hk⟩ = .direct) :
    let r := rCount mode k
    let ℓ := lCount mode k
    let hr : r < n := rCount_lt mode hn hk
    let xt_n : Fin n → 𝕜 := castVec (by rw [hmd, inDim_direct]) xt
    let gk_m : Fin m → 𝕜 := castVec (by rw [hmd, outDim_direct]) gk
    let Rk := genHouseholder ⟨r, hr⟩ (prefixProdRight acc.R r *ᵥ xt_n)
    let R' := Function.update acc.R r Rk
    let uk : Fin m → 𝕜 := (prefixProdRight acc.L ℓ)ᴴ *ᵥ (suffixProj m ℓ *ᵥ gk_m)
    let vk : Fin n → 𝕜 := (prefixProdRight R' (r + 1))ᴴ *ᵥ Pi.single ⟨r, hr⟩ (1 : 𝕜)
    let u' := Function.update acc.u k uk
    let v' := Function.update acc.v k vk
    let yk : Fin m → 𝕜 := ∑ i ∈ Finset.range (k + 1), (star (v' i) ⬝ᵥ xt_n) • u' i
    gaussAdvance hm hn k hk xt gk acc = (⟨R', acc.L, u', v'⟩,
      castVec (by rw [hmd, outDim_direct]) yk) := by
  dsimp only [gaussAdvance]; rw [dite_eq_left hmd]

theorem gaussAdvance_adjoint {𝕜 : Type*} [RCLike 𝕜] {m n T : ℕ} {mode : Fin T → AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (k : ℕ) (hk : k < T)
    (xt : Fin (inDim m n (mode ⟨k, hk⟩)) → 𝕜)
    (gk : Fin (outDim m n (mode ⟨k, hk⟩)) → 𝕜) (acc : GaussRLUV 𝕜 m n)
    (hmd : mode ⟨k, hk⟩ = .adjoint) :
    let r := rCount mode k
    let ℓ := lCount mode k
    let hℓ : ℓ < m := lCount_lt mode hm hk
    let xt_m : Fin m → 𝕜 := castVec (by rw [hmd, inDim_adjoint]) xt
    let gk_n : Fin n → 𝕜 := castVec (by rw [hmd, outDim_adjoint]) gk
    let Lk := genHouseholder ⟨ℓ, hℓ⟩ (prefixProdRight acc.L ℓ *ᵥ xt_m)
    let L' := Function.update acc.L ℓ Lk
    let uk : Fin m → 𝕜 := (prefixProdRight L' (ℓ + 1))ᴴ *ᵥ Pi.single ⟨ℓ, hℓ⟩ (1 : 𝕜)
    let vk : Fin n → 𝕜 := (prefixProdRight acc.R r)ᴴ *ᵥ (suffixProj n r *ᵥ gk_n)
    let u' := Function.update acc.u k uk
    let v' := Function.update acc.v k vk
    let yk : Fin n → 𝕜 := ∑ i ∈ Finset.range (k + 1), (star (u' i) ⬝ᵥ xt_m) • v' i
    gaussAdvance hm hn k hk xt gk acc = (⟨acc.R, L', u', v'⟩,
      castVec (by rw [hmd, outDim_adjoint]) yk) := by
  dsimp only [gaussAdvance]; rw [dite_eq_right (by simp [hmd])]

/-- Recursive Algorithm 1 state at step `k ≤ T`. -/
def gaussHDState {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode) :
    ∀ (k : ℕ) (hk : k ≤ T), GaussStepPrefix 𝕜 m n mode k hk →
      GaussHDState 𝕜 m n T d initMode mode finalMode k hk
  | 0, _, _ => ⟨fun i ↦ xInit ⟨i.1, i.isLt⟩, gaussRLUVInit m n⟩
  | k + 1, hk1, g =>
    let prev := gaussHDState hm hn f xInit k (Nat.le_of_succ_le hk1) (fun j ↦ g j.castSucc)
    let t : Fin T := ⟨k, hk1⟩
    let xt := castVec (trajDim_step_eq m n T d initMode mode finalMode t)
      (prev.xPref ⟨d + k, by omega⟩)
    let adv := gaussAdvance hm hn k hk1 xt (g (Fin.last k)) prev.rluv
    let nextVec := f t adv.2 (fun j ↦ prev.xPref ⟨d + k - j.1, by omega⟩)
    let xPref' : PrefixVec 𝕜 m n T d initMode mode finalMode (d + (k + 1) + 1) (by omega) :=
      fun i ↦ if hi : i.1 < d + k + 1 then prev.xPref ⟨i.1, hi⟩
        else castVec (by congr 1; apply Fin.ext; dsimp [t]; have := i.isLt; omega) nextVec
    ⟨xPref', adv.1⟩

theorem gaussHDState_succ_rluv {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode) (k : ℕ) (hk1 : k + 1 ≤ T)
    (g : GaussStepPrefix 𝕜 m n mode (k + 1) hk1) :
    (gaussHDState hm hn f xInit (k + 1) hk1 g).rluv =
      (gaussAdvance hm hn k hk1 (castVec (trajDim_step_eq m n T d initMode mode finalMode
        ⟨k, hk1⟩) ((gaussHDState hm hn f xInit k (Nat.le_of_succ_le hk1)
          (fun j ↦ g j.castSucc)).xPref ⟨d + k, by omega⟩)) (g (Fin.last k))
        (gaussHDState hm hn f xInit k (Nat.le_of_succ_le hk1)
          (fun j ↦ g j.castSucc)).rluv).1 := by rfl

/-- Full length-`(T + d + 1)` trajectory produced by Algorithm 1 (``). -/
def hdGaussianTrajectory {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode) (g : GaussStepVecs 𝕜 m n T mode) :
    TrajVec 𝕜 m n T d initMode mode finalMode :=
  fun i ↦ castVec (congrArg (trajDim m n initMode mode finalMode) (Fin.ext rfl))
    ((gaussHDState hm hn f xInit T le_rfl (restrictStepVecs T le_rfl g)).xPref ⟨i.1, by omega⟩)

/-- Accumulator reconstruction from a trajectory prefix `hist` and step vectors `g`. -/
def gaussBasis {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (g : GaussStepVecs 𝕜 m n T mode) :
    ∀ (k : ℕ) (hk : k ≤ T), PrefixVec 𝕜 m n T d initMode mode finalMode (d + k + 1) (by omega) →
      GaussRLUV 𝕜 m n
  | 0, _, _ => gaussRLUVInit m n
  | k + 1, hk1, hist =>
    let prev := gaussBasis hm hn g k (Nat.le_of_succ_le hk1) (fun i ↦ hist ⟨i.1, by omega⟩)
    let t : Fin T := ⟨k, hk1⟩
    let xt := castVec (trajDim_step_eq m n T d initMode mode finalMode t)
      (hist ⟨d + k, by omega⟩)
    (gaussAdvance hm hn k hk1 xt (g t) prev).1

/-- Oracle function induced by Algorithm 1 for a fixed step-vector realization `g`. -/
def gaussOracle {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (g : GaussStepVecs 𝕜 m n T mode) :
    OracleFn 𝕜 m n T d initMode mode finalMode := fun t hist ↦
  let acc := gaussBasis hm hn g t.1 (Nat.le_of_lt t.isLt) hist
  let xt := castVec (trajDim_step_eq m n T d initMode mode finalMode t)
    (hist ⟨d + t.1, by omega⟩)
  (gaussAdvance hm hn t.1 t.isLt xt (g t) acc).2

theorem gaussOracle_apply {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (g : GaussStepVecs 𝕜 m n T mode) (t : Fin T)
    (hist : PrefixVec 𝕜 m n T d initMode mode finalMode (d + t.1 + 1) (by omega)) :
    gaussOracle hm hn g t hist = (gaussAdvance hm hn t.1 t.isLt (castVec (trajDim_step_eq m n T d
      initMode mode finalMode t) (hist ⟨d + t.1, by omega⟩)) (g t)
      (gaussBasis hm hn g t.1 (Nat.le_of_lt t.isLt) hist)).2 := by rfl

private lemma gaussHDState_xPref_succ_lt {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode) (k : ℕ) (hk1 : k + 1 ≤ T)
    (g : GaussStepPrefix 𝕜 m n mode (k + 1) hk1) (i : Fin (d + (k + 1) + 1))
    (hi : i.1 < d + k + 1) :
    (gaussHDState hm hn f xInit (k + 1) hk1 g).xPref i =
      (gaussHDState hm hn f xInit k (Nat.le_of_succ_le hk1) (fun j ↦ g j.castSucc)).xPref
        ⟨i.1, hi⟩ := by
  dsimp only [gaussHDState]; exact dite_eq_left hi

theorem gaussHDState_xPref_lt {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode) (g : GaussStepVecs 𝕜 m n T mode)
    {k k' : ℕ} (hk : k ≤ T) (hk' : k' ≤ T) (hle : k ≤ k') (i : Fin (d + k + 1)) :
    (gaussHDState hm hn f xInit k' hk' (restrictStepVecs k' hk' g)).xPref ⟨i.1, by omega⟩ =
      (gaussHDState hm hn f xInit k hk (restrictStepVecs k hk g)).xPref i := by
  induction k' with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ k' ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · rw [gaussHDState_xPref_succ_lt hm hn f xInit k' hk' (restrictStepVecs (k' + 1) hk' g)
        ⟨i.1, by omega⟩ (by simp; omega)]
      exact ih (Nat.le_of_succ_le hk') (Nat.lt_succ_iff.mp hlt)

private lemma castVec_traj_apply_eq {𝕜 : Type*} {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (v : TrajVec 𝕜 m n T d initMode mode finalMode) {p₁ p₂ : Fin (T + d + 1)} (hp : p₁ = p₂)
    (h : trajDim m n initMode mode finalMode p₁ = trajDim m n initMode mode finalMode p₂) :
    castVec h (v p₁) = v p₂ := by subst hp; exact castVec_rfl _

private lemma gaussHDState_eq_oracle_aux {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode) (g : GaussStepVecs 𝕜 m n T mode) :
    ∀ (k : ℕ) (hk : k ≤ T),
      (gaussHDState hm hn f xInit k hk (restrictStepVecs k hk g)).rluv =
        gaussBasis hm hn g k hk
          (gaussHDState hm hn f xInit k hk (restrictStepVecs k hk g)).xPref ∧
      ∀ (i : Fin (d + k + 1)),
        (gaussHDState hm hn f xInit k hk (restrictStepVecs k hk g)).xPref i =
          trajPrefix (oracleIterate (gaussOracle hm hn g) f xInit) (d + k + 1) (by omega) i := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨rfl, fun i ↦ ?_⟩
    dsimp only [gaussHDState]; rw [trajPrefix_apply]
    exact (oracleIterate_init (gaussOracle hm hn g) f xInit ⟨i.1, i.isLt⟩).symm
  | succ k ih =>
    obtain ⟨ihR, ihX⟩ := ih (Nat.le_of_succ_le hk)
    have hxEq : (fun i : Fin (d + k + 1) ↦
        (gaussHDState hm hn f xInit (k + 1) hk (restrictStepVecs (k + 1) hk g)).xPref
          ⟨i.1, by omega⟩) =
        (gaussHDState hm hn f xInit k (Nat.le_of_succ_le hk)
          (restrictStepVecs k (Nat.le_of_succ_le hk) g)).xPref := by
      ext i idx; exact congrFun (gaussHDState_xPref_succ_lt hm hn f xInit k hk
        (restrictStepVecs (k + 1) hk g) ⟨i.1, by omega⟩ (by simp; omega)) idx
    have hR : (gaussHDState hm hn f xInit (k + 1) hk (restrictStepVecs (k + 1) hk g)).rluv =
        gaussBasis hm hn g (k + 1) hk
          (gaussHDState hm hn f xInit (k + 1) hk (restrictStepVecs (k + 1) hk g)).xPref := by
      have hxt : (gaussHDState hm hn f xInit (k + 1) hk (restrictStepVecs (k + 1) hk g)).xPref
          ⟨d + k, by omega⟩ = (gaussHDState hm hn f xInit k (Nat.le_of_succ_le hk)
            (restrictStepVecs k (Nat.le_of_succ_le hk) g)).xPref ⟨d + k, by omega⟩ :=
        congrFun hxEq ⟨d + k, by omega⟩
      conv_rhs => dsimp only [gaussBasis]; rw [hxEq, ← ihR, hxt]
      dsimp only [gaussHDState]; rfl
    refine ⟨hR, fun i ↦ ?_⟩
    by_cases hi : i.1 < d + k + 1
    · rw [gaussHDState_xPref_succ_lt hm hn f xInit k hk (restrictStepVecs (k + 1) hk g) i hi]
      have hrest : (fun j : Fin k ↦ restrictStepVecs (k + 1) hk g j.castSucc) =
          restrictStepVecs k (Nat.le_of_succ_le hk) g := by rfl
      rw [hrest, ihX ⟨i.1, hi⟩, trajPrefix_apply, trajPrefix_apply]
    · have hi_eq : i.1 = d + k + 1 := by have := i.isLt; omega
      rcases i with ⟨iv, ilt⟩; dsimp at hi_eq; subst hi_eq
      dsimp only [gaussHDState]; split_ifs with hlt
      · exfalso; simp at hlt
      · rw [castVec_rfl, trajPrefix_apply]
        have hstep := oracleIterate_step (gaussOracle hm hn g) f xInit ⟨k, hk⟩
        rw [hstep]
        have hprefEq : (fun j : Fin (d + k + 1) ↦
            (gaussHDState hm hn f xInit k (Nat.le_of_succ_le hk)
              (restrictStepVecs k (Nat.le_of_succ_le hk) g)).xPref j) =
            trajPrefix (oracleIterate (gaussOracle hm hn g) f xInit) (d + k + 1) (by omega) :=
          funext ihX
        have hwin : (fun j : Fin (d + 1) ↦
            (gaussHDState hm hn f xInit k (Nat.le_of_succ_le hk)
              (restrictStepVecs k (Nat.le_of_succ_le hk) g)).xPref ⟨d + k - j.1, by omega⟩) =
            fun j : Fin (d + 1) ↦
              oracleIterate (gaussOracle hm hn g) f xInit ⟨d + k - j.1, by omega⟩ := by
          ext j idx
          rw [congrFun (ihX ⟨d + k - j.1, by omega⟩) idx, trajPrefix_apply]
        have hrestr : (fun j : Fin k ↦ restrictStepVecs (k + 1) hk g j.castSucc) =
            restrictStepVecs k (Nat.le_of_succ_le hk) g := rfl
        have hlast : restrictStepVecs (k + 1) hk g (Fin.last k) = g ⟨k, hk⟩ := rfl
        have hyEq : (gaussAdvance hm hn k hk
            (castVec (trajDim_step_eq m n T d initMode mode finalMode ⟨k, hk⟩)
              ((gaussHDState hm hn f xInit k (Nat.le_of_succ_le hk)
                (restrictStepVecs k (Nat.le_of_succ_le hk) g)).xPref ⟨d + k, by omega⟩))
            (g ⟨k, hk⟩)
            (gaussHDState hm hn f xInit k (Nat.le_of_succ_le hk)
              (restrictStepVecs k (Nat.le_of_succ_le hk) g)).rluv).2 =
            gaussOracle hm hn g ⟨k, hk⟩
              (trajPrefix (oracleIterate (gaussOracle hm hn g) f xInit)
                (d + k + 1) (by omega)) := by
          rw [gaussOracle_apply, ← hprefEq, ← ihR]
        rw [hrestr, hlast, hyEq, hwin]

/-- Algorithm 1 coincides with `oracleIterate (gaussOracle hm hn g) f xInit`. -/
theorem hdGaussianTrajectory_eq_oracleIterate {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode) (g : GaussStepVecs 𝕜 m n T mode) :
    hdGaussianTrajectory hm hn f xInit g = oracleIterate (gaussOracle hm hn g) f xInit := by
  ext i idx
  have h1 := (gaussHDState_eq_oracle_aux hm hn f xInit g T le_rfl).2 ⟨i.1, by omega⟩
  rw [trajPrefix_apply] at h1
  have h2 : hdGaussianTrajectory hm hn f xInit g i =
      castVec (congrArg (trajDim m n initMode mode finalMode) (Fin.ext rfl))
        (oracleIterate (gaussOracle hm hn g) f xInit ⟨(⟨i.1, by omega⟩ : Fin (d + T + 1)).1,
          by omega⟩) := by
    change castVec _ ((gaussHDState hm hn f xInit T le_rfl (restrictStepVecs T le_rfl g)).xPref
      ⟨i.1, by omega⟩) = _
    rw [h1]
  rw [h2, castVec_traj_apply_eq _ (Fin.ext rfl)]

theorem hdGaussianTrajectory_init {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode) (g : GaussStepVecs 𝕜 m n T mode)
    (i : Fin (d + 1)) : hdGaussianTrajectory hm hn f xInit g ⟨i.1, by omega⟩ = xInit i := by
  rw [hdGaussianTrajectory_eq_oracleIterate, oracleIterate_init]

theorem gaussHDState_rluv_eq_gaussBasis {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode) (g : GaussStepVecs 𝕜 m n T mode)
    (k : ℕ) (hk : k ≤ T) :
    (gaussHDState hm hn f xInit k hk (restrictStepVecs k hk g)).rluv =
      gaussBasis hm hn g k hk
        (gaussHDState hm hn f xInit k hk (restrictStepVecs k hk g)).xPref :=
  (gaussHDState_eq_oracle_aux hm hn f xInit g k hk).1

theorem gaussHDState_xPref_eq_oracleIterate {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode) (g : GaussStepVecs 𝕜 m n T mode)
    {k : ℕ} (hk : k ≤ T) (i : Fin (d + k + 1)) :
    (gaussHDState hm hn f xInit k hk (restrictStepVecs k hk g)).xPref i =
      oracleIterate (gaussOracle hm hn g) f xInit ⟨i.1, by omega⟩ := by
  simpa only [trajPrefix_apply] using (gaussHDState_eq_oracle_aux hm hn f xInit g k hk).2 i

theorem hdGaussianTrajectory_step_y {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode) (g : GaussStepVecs 𝕜 m n T mode)
    (t : Fin T) :
    gaussOracle hm hn g t
      (trajPrefix (oracleIterate (gaussOracle hm hn g) f xInit) (d + t.1 + 1) (by omega)) =
    (gaussAdvance hm hn t.1 t.isLt (castVec (trajDim_step_eq m n T d initMode mode finalMode t)
      ((gaussHDState hm hn f xInit t.1 (Nat.le_of_lt t.isLt)
        (restrictStepVecs t.1 (Nat.le_of_lt t.isLt) g)).xPref ⟨d + t.1, by omega⟩)) (g t)
      (gaussHDState hm hn f xInit t.1 (Nat.le_of_lt t.isLt)
        (restrictStepVecs t.1 (Nat.le_of_lt t.isLt) g)).rluv).2 := by
  have hpref : trajPrefix (oracleIterate (gaussOracle hm hn g) f xInit) (d + t.1 + 1) (by omega) =
      (gaussHDState hm hn f xInit t.1 (Nat.le_of_lt t.isLt)
        (restrictStepVecs t.1 (Nat.le_of_lt t.isLt) g)).xPref :=
    funext fun i ↦ ((gaussHDState_eq_oracle_aux hm hn f xInit g t.1 (Nat.le_of_lt t.isLt)).2
      i).symm
  rw [gaussOracle_apply, hpref, ← gaussHDState_rluv_eq_gaussBasis]

/-! #### Algebraic invariants and measurability of `gaussHDState` -/

private lemma gaussHDState_rluv_props {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode) :
    ∀ (k : ℕ) (hk : k ≤ T) (g : GaussStepPrefix 𝕜 m n mode k hk),
      (∀ j, (gaussHDState hm hn f xInit k hk g).rluv.R j ∈ Matrix.unitaryGroup (Fin n) 𝕜) ∧
      (∀ j, (gaussHDState hm hn f xInit k hk g).rluv.L j ∈ Matrix.unitaryGroup (Fin m) 𝕜) ∧
      (∀ j (w : Fin n → 𝕜), (∀ a : Fin n, j ≤ a.1 → w a = 0) →
        (gaussHDState hm hn f xInit k hk g).rluv.R j *ᵥ w = w) ∧
      (∀ j (w : Fin m → 𝕜), (∀ a : Fin m, j ≤ a.1 → w a = 0) →
        (gaussHDState hm hn f xInit k hk g).rluv.L j *ᵥ w = w) := by
  intro k hk g
  induction k with
  | zero =>
    refine ⟨fun _ ↦ Submonoid.one_mem _, fun _ ↦ Submonoid.one_mem _,
      fun _ _ _ ↦ Matrix.one_mulVec _, fun _ _ _ ↦ Matrix.one_mulVec _⟩
  | succ k ih =>
    obtain ⟨ihR, ihL, ihRs, ihLs⟩ := ih (Nat.le_of_succ_le hk) (fun j ↦ g j.castSucc)
    dsimp only [gaussHDState]
    by_cases hmd : mode ⟨k, hk⟩ = .direct
    · rw [gaussAdvance_direct hm hn k hk _ _ _ hmd]; dsimp only
      refine ⟨fun j ↦ ?_, ihL, fun j w hw ↦ ?_, ihLs⟩
      · rw [Function.update_apply]; split_ifs
        · exact genHouseholder_mem_unitaryGroup _ _
        · exact ihR j
      · rw [Function.update_apply]; split_ifs with hj
        · subst hj; exact genHouseholder_mulVec_of_suffixZero le_rfl _ hw
        · exact ihRs j w hw
    · have hmd' : mode ⟨k, hk⟩ = .adjoint := by cases h : mode ⟨k, hk⟩ <;> simp_all
      rw [gaussAdvance_adjoint hm hn k hk _ _ _ hmd']; dsimp only
      refine ⟨ihR, fun j ↦ ?_, ihRs, fun j w hw ↦ ?_⟩
      · rw [Function.update_apply]; split_ifs
        · exact genHouseholder_mem_unitaryGroup _ _
        · exact ihL j
      · rw [Function.update_apply]; split_ifs with hj
        · subst hj; exact genHouseholder_mulVec_of_suffixZero le_rfl _ hw
        · exact ihLs j w hw

theorem gaussHDState_R_mem_unitaryGroup {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode) {k : ℕ} (hk : k ≤ T)
    (g : GaussStepPrefix 𝕜 m n mode k hk) (j : ℕ) :
    (gaussHDState hm hn f xInit k hk g).rluv.R j ∈ Matrix.unitaryGroup (Fin n) 𝕜 :=
  (gaussHDState_rluv_props hm hn f xInit k hk g).1 j

theorem gaussHDState_L_mem_unitaryGroup {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode) {k : ℕ} (hk : k ≤ T)
    (g : GaussStepPrefix 𝕜 m n mode k hk) (j : ℕ) :
    (gaussHDState hm hn f xInit k hk g).rluv.L j ∈ Matrix.unitaryGroup (Fin m) 𝕜 :=
  (gaussHDState_rluv_props hm hn f xInit k hk g).2.1 j

theorem gaussHDState_R_mulVec_of_suffixZero {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode) {k : ℕ} (hk : k ≤ T)
    (g : GaussStepPrefix 𝕜 m n mode k hk) (j : ℕ) {w : Fin n → 𝕜}
    (hw : ∀ a : Fin n, j ≤ a.1 → w a = 0) :
    (gaussHDState hm hn f xInit k hk g).rluv.R j *ᵥ w = w :=
  (gaussHDState_rluv_props hm hn f xInit k hk g).2.2.1 j w hw

theorem gaussHDState_L_mulVec_of_suffixZero {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode) {k : ℕ} (hk : k ≤ T)
    (g : GaussStepPrefix 𝕜 m n mode k hk) (j : ℕ) {w : Fin m → 𝕜}
    (hw : ∀ a : Fin m, j ≤ a.1 → w a = 0) :
    (gaussHDState hm hn f xInit k hk g).rluv.L j *ᵥ w = w :=
  (gaussHDState_rluv_props hm hn f xInit k hk g).2.2.2 j w hw

theorem gaussHDState_prefix_succ {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode) (k : ℕ) (hk1 : k + 1 ≤ T)
    (g : GaussStepPrefix 𝕜 m n mode (k + 1) hk1) :
    let st := gaussHDState hm hn f xInit k (Nat.le_of_succ_le hk1) (fun j ↦ g j.castSucc)
    let st1 := gaussHDState hm hn f xInit (k + 1) hk1 g
    (∀ j, j < rCount mode k → st1.rluv.R j = st.rluv.R j) ∧
    (∀ j, j < lCount mode k → st1.rluv.L j = st.rluv.L j) ∧
    (∀ i, i < k → st1.rluv.u i = st.rluv.u i) ∧
    (∀ i, i < k → st1.rluv.v i = st.rluv.v i) := by
  dsimp only [gaussHDState]
  by_cases hmd : mode ⟨k, hk1⟩ = .direct
  · rw [gaussAdvance_direct hm hn k hk1 _ _ _ hmd]; dsimp only
    refine ⟨fun j hj ↦ Function.update_of_ne hj.ne _ _, fun _ _ ↦ rfl,
      fun i hi ↦ Function.update_of_ne hi.ne _ _, fun i hi ↦ Function.update_of_ne hi.ne _ _⟩
  · have hmd' : mode ⟨k, hk1⟩ = .adjoint := by cases h : mode ⟨k, hk1⟩ <;> simp_all
    rw [gaussAdvance_adjoint hm hn k hk1 _ _ _ hmd']; dsimp only
    refine ⟨fun _ _ ↦ rfl, fun j hj ↦ Function.update_of_ne hj.ne _ _,
      fun i hi ↦ Function.update_of_ne hi.ne _ _, fun i hi ↦ Function.update_of_ne hi.ne _ _⟩

theorem gaussHDState_prefix_le {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode) (g : GaussStepVecs 𝕜 m n T mode)
    {k k' : ℕ} (hk : k ≤ T) (hk' : k' ≤ T) (hle : k ≤ k') :
    let st := gaussHDState hm hn f xInit k hk (restrictStepVecs k hk g)
    let st' := gaussHDState hm hn f xInit k' hk' (restrictStepVecs k' hk' g)
    (∀ j, j < rCount mode k → st'.rluv.R j = st.rluv.R j) ∧
    (∀ j, j < lCount mode k → st'.rluv.L j = st.rluv.L j) ∧
    (∀ i, i < k → st'.rluv.u i = st.rluv.u i) ∧
    (∀ i, i < k → st'.rluv.v i = st.rluv.v i) := by
  induction k' with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  | succ k' ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    · have hk'le : k ≤ k' := Nat.lt_succ_iff.mp hlt
      obtain ⟨ihR, ihL, ihu, ihv⟩ := ih (Nat.le_of_succ_le hk') hk'le
      have hpr := gaussHDState_prefix_succ hm hn f xInit k' hk' (restrictStepVecs (k' + 1) hk' g)
      refine ⟨fun j hj ↦ (hpr.1 j (lt_of_lt_of_le hj (rCount_mono mode hk'le))).trans (ihR j hj),
        fun j hj ↦ (hpr.2.1 j (lt_of_lt_of_le hj (lCount_mono mode hk'le))).trans (ihL j hj),
        fun i hi ↦ (hpr.2.2.1 i (lt_of_lt_of_le hi hk'le)).trans (ihu i hi),
        fun i hi ↦ (hpr.2.2.2 i (lt_of_lt_of_le hi hk'le)).trans (ihv i hi)⟩

theorem gaussHDState_step_formulas {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode) :
    ∀ (k : ℕ) (hk : k ≤ T) (g : GaussStepPrefix 𝕜 m n mode k hk) (i : ℕ) (hi : i < k),
      let st := gaussHDState hm hn f xInit k hk g
      let ti : Fin T := ⟨i, lt_of_lt_of_le hi hk⟩
      let xi := castVec (trajDim_step_eq m n T d initMode mode finalMode ti)
        (st.xPref ⟨d + i, by omega⟩)
      let gi := g ⟨i, hi⟩
      (∀ (hmd : mode ti = .direct),
        let hr := rCount_lt mode hn ti.isLt
        let xi_n := castVec (by rw [hmd, inDim_direct]) xi
        let gi_m := castVec (by rw [hmd, outDim_direct]) gi
        st.rluv.R (rCount mode i) =
          genHouseholder ⟨rCount mode i, hr⟩ (prefixProdRight st.rluv.R (rCount mode i) *ᵥ xi_n) ∧
        st.rluv.u i = (prefixProdRight st.rluv.L (lCount mode i))ᴴ *ᵥ
          (suffixProj m (lCount mode i) *ᵥ gi_m) ∧
        st.rluv.v i = (prefixProdRight st.rluv.R (rCount mode i + 1))ᴴ *ᵥ
          Pi.single ⟨rCount mode i, hr⟩ (1 : 𝕜)) ∧
      (∀ (hmd : mode ti = .adjoint),
        let hℓ := lCount_lt mode hm ti.isLt
        let xi_m := castVec (by rw [hmd, inDim_adjoint]) xi
        let gi_n := castVec (by rw [hmd, outDim_adjoint]) gi
        st.rluv.L (lCount mode i) =
          genHouseholder ⟨lCount mode i, hℓ⟩ (prefixProdRight st.rluv.L (lCount mode i) *ᵥ xi_m) ∧
        st.rluv.u i = (prefixProdRight st.rluv.L (lCount mode i + 1))ᴴ *ᵥ
          Pi.single ⟨lCount mode i, hℓ⟩ (1 : 𝕜) ∧
        st.rluv.v i = (prefixProdRight st.rluv.R (rCount mode i))ᴴ *ᵥ
          (suffixProj n (rCount mode i) *ᵥ gi_n)) := by
  intro k
  induction k with
  | zero => intro _ _ _ hi; omega
  | succ k ih =>
    intro hk g i hi
    have hk_le : k ≤ T := Nat.le_of_succ_le hk
    let gPref : GaussStepPrefix 𝕜 m n mode k hk_le := fun j ↦ g j.castSucc
    have hpr := gaussHDState_prefix_succ hm hn f xInit k hk g
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | hi_eq
    · obtain ⟨ihd, iha⟩ := ih hk_le gPref i hik
      have hxEq : (gaussHDState hm hn f xInit (k + 1) hk g).xPref ⟨d + i, by omega⟩ =
          (gaussHDState hm hn f xInit k hk_le gPref).xPref ⟨d + i, by omega⟩ :=
        gaussHDState_xPref_succ_lt hm hn f xInit k hk g ⟨d + i, by omega⟩ (by simp; omega)
      have hR_le : prefixProdRight (gaussHDState hm hn f xInit (k + 1) hk g).rluv.R
          (rCount mode i) = prefixProdRight (gaussHDState hm hn f xInit k hk_le gPref).rluv.R
          (rCount mode i) :=
        prefixProdRight_congr fun j hj ↦ hpr.1 j (lt_of_lt_of_le hj (rCount_mono mode hik.le))
      have hL_le : prefixProdRight (gaussHDState hm hn f xInit (k + 1) hk g).rluv.L
          (lCount mode i) = prefixProdRight (gaussHDState hm hn f xInit k hk_le gPref).rluv.L
          (lCount mode i) :=
        prefixProdRight_congr fun j hj ↦ hpr.2.1 j (lt_of_lt_of_le hj (lCount_mono mode hik.le))
      refine ⟨fun hmd ↦ ?_, fun hmd ↦ ?_⟩
      · obtain ⟨hR, hu, hv⟩ := ihd hmd
        have hr1 : rCount mode i + 1 ≤ rCount mode k := by
          rw [← rCount_succ_direct mode (lt_of_lt_of_le hik hk_le) hmd]
          exact rCount_mono mode hik
        have hR1 : prefixProdRight (gaussHDState hm hn f xInit (k + 1) hk g).rluv.R
            (rCount mode i + 1) = prefixProdRight
            (gaussHDState hm hn f xInit k hk_le gPref).rluv.R (rCount mode i + 1) :=
          prefixProdRight_congr fun j hj ↦ hpr.1 j (lt_of_lt_of_le hj hr1)
        refine ⟨?_, ?_, ?_⟩
        · rw [hpr.1 _ hr1, hR, hxEq, hR_le]
        · rw [hpr.2.2.1 i hik, hu, hL_le]; rfl
        · rw [hpr.2.2.2 i hik, hv, hR1]
      · obtain ⟨hL, hu, hv⟩ := iha hmd
        have hℓ1 : lCount mode i + 1 ≤ lCount mode k := by
          rw [← lCount_succ_adjoint mode (lt_of_lt_of_le hik hk_le) hmd]
          exact lCount_mono mode hik
        have hL1 : prefixProdRight (gaussHDState hm hn f xInit (k + 1) hk g).rluv.L
            (lCount mode i + 1) = prefixProdRight
            (gaussHDState hm hn f xInit k hk_le gPref).rluv.L (lCount mode i + 1) :=
          prefixProdRight_congr fun j hj ↦ hpr.2.1 j (lt_of_lt_of_le hj hℓ1)
        refine ⟨?_, ?_, ?_⟩
        · rw [hpr.2.1 _ hℓ1, hL, hxEq, hL_le]
        · rw [hpr.2.2.1 i hik, hu, hL1]
        · rw [hpr.2.2.2 i hik, hv, hR_le]; rfl
    · subst i
      have hxEq : (gaussHDState hm hn f xInit (k + 1) hk g).xPref ⟨d + k, by omega⟩ =
          (gaussHDState hm hn f xInit k hk_le gPref).xPref ⟨d + k, by omega⟩ :=
        gaussHDState_xPref_succ_lt hm hn f xInit k hk g ⟨d + k, by omega⟩ (by simp)
      have hR_le : prefixProdRight (gaussHDState hm hn f xInit (k + 1) hk g).rluv.R
          (rCount mode k) = prefixProdRight (gaussHDState hm hn f xInit k hk_le gPref).rluv.R
          (rCount mode k) := prefixProdRight_congr fun j hj ↦ hpr.1 j hj
      have hL_le : prefixProdRight (gaussHDState hm hn f xInit (k + 1) hk g).rluv.L
          (lCount mode k) = prefixProdRight (gaussHDState hm hn f xInit k hk_le gPref).rluv.L
          (lCount mode k) := prefixProdRight_congr fun j hj ↦ hpr.2.1 j hj
      refine ⟨fun hmd ↦ ?_, fun hmd ↦ ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · conv_rhs => rw [hxEq, hR_le]
          dsimp only [gaussHDState]; rw [gaussAdvance_direct hm hn k hk _ _ _ hmd]; dsimp only
          rw [Function.update_self]
        · conv_rhs => rw [hL_le]
          dsimp only [gaussHDState]; rw [gaussAdvance_direct hm hn k hk _ _ _ hmd]; dsimp only
          rw [Function.update_self]; rfl
        · dsimp only [gaussHDState]; rw [gaussAdvance_direct hm hn k hk _ _ _ hmd]; dsimp only
          rw [Function.update_self]
      · refine ⟨?_, ?_, ?_⟩
        · conv_rhs => rw [hxEq, hL_le]
          dsimp only [gaussHDState]; rw [gaussAdvance_adjoint hm hn k hk _ _ _ hmd]; dsimp only
          rw [Function.update_self]
        · dsimp only [gaussHDState]; rw [gaussAdvance_adjoint hm hn k hk _ _ _ hmd]; dsimp only
          rw [Function.update_self]
        · conv_rhs => rw [hR_le]
          dsimp only [gaussHDState]; rw [gaussAdvance_adjoint hm hn k hk _ _ _ hmd]; dsimp only
          rw [Function.update_self]; rfl

private lemma measurable_matrix_mulVec_pair {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] [SecondCountableTopology 𝕜] {p q : ℕ}
    {A : α → Matrix (Fin p) (Fin q) 𝕜} (hA : Measurable A) {x : α → Fin q → 𝕜}
    (hx : Measurable x) : Measurable fun a ↦ A a *ᵥ x a := by
  refine measurable_pi_iff.mpr fun i ↦ ?_; simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    ((measurable_matrix_entry i j).comp hA).mul ((measurable_pi_apply j).comp hx)

private lemma measurable_matrix_conjTranspose {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {p q : ℕ} {A : α → Matrix (Fin p) (Fin q) 𝕜}
    (hA : Measurable A) : Measurable fun a ↦ (A a)ᴴ := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [Matrix.conjTranspose_apply]
  exact continuous_star.measurable.comp ((measurable_matrix_entry j i).comp hA)

private lemma measurable_dotProduct_pair {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] [SecondCountableTopology 𝕜] {p : ℕ}
    {u v : α → Fin p → 𝕜} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun a ↦ u a ⬝ᵥ v a := by
  simp only [dotProduct]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_pi_apply i).comp hu).mul ((measurable_pi_apply i).comp hv)

private lemma measurable_star_vec {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {p : ℕ} {v : α → Fin p → 𝕜} (hv : Measurable v) :
    Measurable fun a ↦ star (v a) :=
  measurable_pi_iff.mpr fun i ↦ continuous_star.measurable.comp ((measurable_pi_apply i).comp hv)

private lemma measurable_gaussAdvance {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] [SecondCountableTopology 𝕜] {m n T : ℕ}
    {mode : Fin T → AccessMode} (hm : T ≤ m) (hn : T ≤ n) (k : ℕ) (hk : k < T)
    {xt : α → Fin (inDim m n (mode ⟨k, hk⟩)) → 𝕜} (hxt : Measurable xt)
    {gk : α → Fin (outDim m n (mode ⟨k, hk⟩)) → 𝕜} (hgk : Measurable gk)
    {acc : α → GaussRLUV 𝕜 m n} (hR : ∀ j, Measurable fun a ↦ (acc a).R j)
    (hL : ∀ j, Measurable fun a ↦ (acc a).L j) (hu : ∀ j, Measurable fun a ↦ (acc a).u j)
    (hv : ∀ j, Measurable fun a ↦ (acc a).v j) :
    (∀ j, Measurable fun a ↦ (gaussAdvance hm hn k hk (xt a) (gk a) (acc a)).1.R j) ∧
    (∀ j, Measurable fun a ↦ (gaussAdvance hm hn k hk (xt a) (gk a) (acc a)).1.L j) ∧
    (∀ j, Measurable fun a ↦ (gaussAdvance hm hn k hk (xt a) (gk a) (acc a)).1.u j) ∧
    (∀ j, Measurable fun a ↦ (gaussAdvance hm hn k hk (xt a) (gk a) (acc a)).1.v j) ∧
    (Measurable fun a ↦ (gaussAdvance hm hn k hk (xt a) (gk a) (acc a)).2) := by
  have hPR : Measurable fun a ↦ prefixProdRight (acc a).R (rCount mode k) :=
    measurable_prefixProdRight _ fun j _ ↦ hR j
  have hPL : Measurable fun a ↦ prefixProdRight (acc a).L (lCount mode k) :=
    measurable_prefixProdRight _ fun j _ ↦ hL j
  by_cases hmd : mode ⟨k, hk⟩ = .direct
  · simp_rw [gaussAdvance_direct hm hn k hk _ _ _ hmd]
    let RkFn : α → Matrix (Fin n) (Fin n) 𝕜 := fun a ↦
      genHouseholder ⟨rCount mode k, rCount_lt mode hn hk⟩
        (prefixProdRight (acc a).R (rCount mode k) *ᵥ castVec (by rw [hmd, inDim_direct]) (xt a))
    have hRk : Measurable RkFn :=
      (measurable_genHouseholder _).comp
        (measurable_matrix_mulVec_pair hPR ((measurable_castVec _).comp hxt))
    have hR' : ∀ j, Measurable fun a ↦ Function.update (acc a).R (rCount mode k) (RkFn a) j :=
      fun j ↦ by
        by_cases hj : j = rCount mode k
        · subst hj; simpa only [Function.update_self] using hRk
        · simpa only [Function.update_of_ne hj] using hR j
    let ukFn : α → Fin m → 𝕜 := fun a ↦ (prefixProdRight (acc a).L (lCount mode k))ᴴ *ᵥ
      (suffixProj m (lCount mode k) *ᵥ castVec (by rw [hmd, outDim_direct]) (gk a))
    have huk : Measurable ukFn :=
      measurable_matrix_mulVec_pair (measurable_matrix_conjTranspose hPL)
        (measurable_matrix_mulVec_pair measurable_const ((measurable_castVec _).comp hgk))
    let vkFn : α → Fin n → 𝕜 := fun a ↦
      (prefixProdRight (Function.update (acc a).R (rCount mode k) (RkFn a)) (rCount mode k + 1))ᴴ *ᵥ
        Pi.single ⟨rCount mode k, rCount_lt mode hn hk⟩ (1 : 𝕜)
    have hvk : Measurable vkFn :=
      measurable_matrix_mulVec_pair (measurable_matrix_conjTranspose
        (measurable_prefixProdRight _ fun j _ ↦ hR' j)) measurable_const
    have hu' : ∀ j, Measurable fun a ↦ Function.update (acc a).u k (ukFn a) j := fun j ↦ by
      by_cases hj : j = k
      · subst hj; simpa only [Function.update_self] using huk
      · simpa only [Function.update_of_ne hj] using hu j
    have hv' : ∀ j, Measurable fun a ↦ Function.update (acc a).v k (vkFn a) j := fun j ↦ by
      by_cases hj : j = k
      · subst hj; simpa only [Function.update_self] using hvk
      · simpa only [Function.update_of_ne hj] using hv j
    let yFn : α → Fin (outDim m n (mode ⟨k, hk⟩)) → 𝕜 := fun a ↦
      castVec (by rw [hmd, outDim_direct])
        (∑ i ∈ Finset.range (k + 1), (star (Function.update (acc a).v k (vkFn a) i) ⬝ᵥ
          castVec (by rw [hmd, inDim_direct]) (xt a)) • Function.update (acc a).u k (ukFn a) i)
    have hy : Measurable yFn :=
      (measurable_castVec (by rw [hmd, outDim_direct])).comp (measurable_pi_iff.mpr fun idx ↦ by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.measurable_sum _ fun i _ ↦ (measurable_dotProduct_pair
          (measurable_star_vec (hv' i)) ((measurable_castVec _).comp hxt)).mul
          ((measurable_pi_apply idx).comp (hu' i)))
    exact ⟨hR', hL, hu', hv', hy⟩
  · have hmd' : mode ⟨k, hk⟩ = .adjoint := by cases h : mode ⟨k, hk⟩ <;> simp_all
    simp_rw [gaussAdvance_adjoint hm hn k hk _ _ _ hmd']
    let LkFn : α → Matrix (Fin m) (Fin m) 𝕜 := fun a ↦
      genHouseholder ⟨lCount mode k, lCount_lt mode hm hk⟩
        (prefixProdRight (acc a).L (lCount mode k) *ᵥ castVec (by rw [hmd', inDim_adjoint]) (xt a))
    have hLk : Measurable LkFn :=
      (measurable_genHouseholder _).comp
        (measurable_matrix_mulVec_pair hPL ((measurable_castVec _).comp hxt))
    have hL' : ∀ j, Measurable fun a ↦ Function.update (acc a).L (lCount mode k) (LkFn a) j :=
      fun j ↦ by
        by_cases hj : j = lCount mode k
        · subst hj; simpa only [Function.update_self] using hLk
        · simpa only [Function.update_of_ne hj] using hL j
    let ukFn : α → Fin m → 𝕜 := fun a ↦
      (prefixProdRight (Function.update (acc a).L (lCount mode k) (LkFn a)) (lCount mode k + 1))ᴴ *ᵥ
        Pi.single ⟨lCount mode k, lCount_lt mode hm hk⟩ (1 : 𝕜)
    have huk : Measurable ukFn :=
      measurable_matrix_mulVec_pair (measurable_matrix_conjTranspose
        (measurable_prefixProdRight _ fun j _ ↦ hL' j)) measurable_const
    let vkFn : α → Fin n → 𝕜 := fun a ↦ (prefixProdRight (acc a).R (rCount mode k))ᴴ *ᵥ
      (suffixProj n (rCount mode k) *ᵥ castVec (by rw [hmd', outDim_adjoint]) (gk a))
    have hvk : Measurable vkFn :=
      measurable_matrix_mulVec_pair (measurable_matrix_conjTranspose hPR)
        (measurable_matrix_mulVec_pair measurable_const ((measurable_castVec _).comp hgk))
    have hu' : ∀ j, Measurable fun a ↦ Function.update (acc a).u k (ukFn a) j := fun j ↦ by
      by_cases hj : j = k
      · subst hj; simpa only [Function.update_self] using huk
      · simpa only [Function.update_of_ne hj] using hu j
    have hv' : ∀ j, Measurable fun a ↦ Function.update (acc a).v k (vkFn a) j := fun j ↦ by
      by_cases hj : j = k
      · subst hj; simpa only [Function.update_self] using hvk
      · simpa only [Function.update_of_ne hj] using hv j
    let yFn : α → Fin (outDim m n (mode ⟨k, hk⟩)) → 𝕜 := fun a ↦
      castVec (by rw [hmd', outDim_adjoint])
        (∑ i ∈ Finset.range (k + 1), (star (Function.update (acc a).u k (ukFn a) i) ⬝ᵥ
          castVec (by rw [hmd', inDim_adjoint]) (xt a)) • Function.update (acc a).v k (vkFn a) i)
    have hy : Measurable yFn :=
      (measurable_castVec (by rw [hmd', outDim_adjoint])).comp (measurable_pi_iff.mpr fun idx ↦ by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.measurable_sum _ fun i _ ↦ (measurable_dotProduct_pair
          (measurable_star_vec (hu' i)) ((measurable_castVec _).comp hxt)).mul
          ((measurable_pi_apply idx).comp (hv' i)))
    exact ⟨hR, hL', hu', hv', hy⟩

theorem measurable_gaussHDState {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [SecondCountableTopology 𝕜] {m n T d : ℕ} {initMode : Fin d → AccessMode}
    {mode : Fin T → AccessMode} {finalMode : AccessMode} (hm : T ≤ m) (hn : T ≤ n)
    (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t))) :
    ∀ (k : ℕ) (hk : k ≤ T),
      (Measurable fun p : InitVec 𝕜 m n T d initMode mode finalMode ×
          GaussStepPrefix 𝕜 m n mode k hk ↦ (gaussHDState hm hn f p.1 k hk p.2).xPref) ∧
      (∀ j, Measurable fun p : InitVec 𝕜 m n T d initMode mode finalMode ×
          GaussStepPrefix 𝕜 m n mode k hk ↦ (gaussHDState hm hn f p.1 k hk p.2).rluv.R j) ∧
      (∀ j, Measurable fun p : InitVec 𝕜 m n T d initMode mode finalMode ×
          GaussStepPrefix 𝕜 m n mode k hk ↦ (gaussHDState hm hn f p.1 k hk p.2).rluv.L j) ∧
      (∀ j, Measurable fun p : InitVec 𝕜 m n T d initMode mode finalMode ×
          GaussStepPrefix 𝕜 m n mode k hk ↦ (gaussHDState hm hn f p.1 k hk p.2).rluv.u j) ∧
      (∀ j, Measurable fun p : InitVec 𝕜 m n T d initMode mode finalMode ×
          GaussStepPrefix 𝕜 m n mode k hk ↦ (gaussHDState hm hn f p.1 k hk p.2).rluv.v j) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨measurable_pi_iff.mpr fun i ↦
        (measurable_pi_apply (⟨i.1, i.isLt⟩ : Fin (d + 1))).comp measurable_fst,
      fun _ ↦ measurable_const, fun _ ↦ measurable_const,
      fun _ ↦ measurable_const, fun _ ↦ measurable_const⟩
  | succ k ih =>
    have hk_le : k ≤ T := Nat.le_of_succ_le hk
    obtain ⟨ihX, ihR, ihL, ihu, ihv⟩ := ih hk_le
    let restr : InitVec 𝕜 m n T d initMode mode finalMode × GaussStepPrefix 𝕜 m n mode (k + 1) hk →
        InitVec 𝕜 m n T d initMode mode finalMode × GaussStepPrefix 𝕜 m n mode k hk_le :=
      fun p ↦ (p.1, fun j ↦ p.2 j.castSucc)
    have hrestr : Measurable restr := measurable_fst.prodMk (measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply j.castSucc).comp measurable_snd)
    have hX := ihX.comp hrestr
    let xtFn : InitVec 𝕜 m n T d initMode mode finalMode × GaussStepPrefix 𝕜 m n mode (k + 1) hk →
        Fin (inDim m n (mode ⟨k, hk⟩)) → 𝕜 := fun p ↦
      castVec (trajDim_step_eq m n T d initMode mode finalMode ⟨k, hk⟩)
        ((gaussHDState hm hn f p.1 k hk_le (fun j ↦ p.2 j.castSucc)).xPref ⟨d + k, by omega⟩)
    have hxtFn : Measurable xtFn :=
      (measurable_castVec (trajDim_step_eq m n T d initMode mode finalMode ⟨k, hk⟩)).comp
        ((measurable_pi_apply (⟨d + k, by omega⟩ : Fin (d + k + 1))).comp hX)
    have hgkFn : Measurable fun p : InitVec 𝕜 m n T d initMode mode finalMode ×
        GaussStepPrefix 𝕜 m n mode (k + 1) hk ↦ p.2 (Fin.last k) :=
      (measurable_pi_apply (Fin.last k)).comp measurable_snd
    have hadv := measurable_gaussAdvance hm hn k hk hxtFn hgkFn
      (fun j ↦ (ihR j).comp hrestr) (fun j ↦ (ihL j).comp hrestr)
      (fun j ↦ (ihu j).comp hrestr) (fun j ↦ (ihv j).comp hrestr)
    let ykFn := fun p : InitVec 𝕜 m n T d initMode mode finalMode ×
        GaussStepPrefix 𝕜 m n mode (k + 1) hk ↦ (gaussAdvance hm hn k hk (xtFn p)
          (p.2 (Fin.last k)) (gaussHDState hm hn f p.1 k hk_le (fun j ↦ p.2 j.castSucc)).rluv).2
    have hxNext : Measurable fun p : InitVec 𝕜 m n T d initMode mode finalMode ×
          GaussStepPrefix 𝕜 m n mode (k + 1) hk ↦ f ⟨k, hk⟩ (ykFn p)
          (fun j ↦ (gaussHDState hm hn f p.1 k hk_le (fun j ↦ p.2 j.castSucc)).xPref
            ⟨d + k - j.1, by omega⟩) :=
      (hf ⟨k, hk⟩).comp (hadv.2.2.2.2.prodMk (measurable_pi_iff.mpr fun j ↦
        (measurable_pi_apply ⟨d + k - j.1, by omega⟩).comp hX))
    refine ⟨measurable_pi_iff.mpr fun i ↦ ?_, hadv.1, hadv.2.1, hadv.2.2.1, hadv.2.2.2.1⟩
    by_cases hi : i.1 < d + k + 1
    · have heq : (fun p : InitVec 𝕜 m n T d initMode mode finalMode ×
            GaussStepPrefix 𝕜 m n mode (k + 1) hk ↦
          (gaussHDState hm hn f p.1 (k + 1) hk p.2).xPref i) = fun p ↦
            (gaussHDState hm hn f p.1 k hk_le (fun j ↦ p.2 j.castSucc)).xPref ⟨i.1, hi⟩ :=
        funext fun p ↦ gaussHDState_xPref_succ_lt hm hn f p.1 k hk p.2 i hi
      rw [heq]; exact (measurable_pi_apply ⟨i.1, hi⟩).comp hX
    · have hi_eq : i.1 = d + k + 1 := by have := i.isLt; omega
      have heq : (fun p : InitVec 𝕜 m n T d initMode mode finalMode ×
            GaussStepPrefix 𝕜 m n mode (k + 1) hk ↦
          (gaussHDState hm hn f p.1 (k + 1) hk p.2).xPref i) = fun p ↦
            castVec (by congr 1; apply Fin.ext; exact hi_eq.symm)
              (f ⟨k, hk⟩ (ykFn p) (fun j ↦ (gaussHDState hm hn f p.1 k hk_le
                (fun j ↦ p.2 j.castSucc)).xPref ⟨d + k - j.1, by omega⟩)) := by
        funext p; dsimp only [gaussHDState]; exact dite_eq_right hi
      rw [heq]; exact (measurable_castVec _).comp hxNext

/-- Joint measurability of `(xInit, g) ↦ hdGaussianTrajectory hm hn f xInit g`. -/
theorem measurable_hdGaussianTrajectory {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [SecondCountableTopology 𝕜] {m n T d : ℕ} {initMode : Fin d → AccessMode}
    {mode : Fin T → AccessMode} {finalMode : AccessMode} (hm : T ≤ m) (hn : T ≤ n)
    (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t))) :
    Measurable fun p : InitVec 𝕜 m n T d initMode mode finalMode × GaussStepVecs 𝕜 m n T mode ↦
      hdGaussianTrajectory hm hn f p.1 p.2 := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simp_rw [hdGaussianTrajectory, restrictStepVecs_T]
  exact (measurable_castVec _).comp ((measurable_pi_apply (⟨i.1, by omega⟩ : Fin (d + T + 1))).comp
    (measurable_gaussHDState hm hn f hf T le_rfl).1)

end Algorithm1

/-! ### Invariant representation (``) and step identity -/

section Representation

/-- Invariant matrix representation `` after `k` steps (`hk : k ≤ T`). -/
def gaussRep {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (k : ℕ) (hk : k ≤ T)
    (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode)
    (g : GaussStepPrefix 𝕜 m n mode k hk) (G : Matrix (Fin m) (Fin n) 𝕜) :
    Matrix (Fin m) (Fin n) 𝕜 :=
  let st := gaussHDState hm hn f xInit k hk g
  let tail : Matrix (Fin m) (Fin n) 𝕜 :=
    (prefixProdRight st.rluv.L (lCount mode k))ᴴ * suffixProj m (lCount mode k) * G *
      suffixProj n (rCount mode k) * prefixProdRight st.rluv.R (rCount mode k)
  (∑ i ∈ Finset.range k, Matrix.vecMulVec (st.rluv.u i) (star (st.rluv.v i))) + tail

theorem gaussRep_def {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (k : ℕ) (hk : k ≤ T)
    (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode)
    (g : GaussStepPrefix 𝕜 m n mode k hk) (G : Matrix (Fin m) (Fin n) 𝕜) :
    gaussRep hm hn k hk f xInit g G =
      (∑ i ∈ Finset.range k, Matrix.vecMulVec ((gaussHDState hm hn f xInit k hk g).rluv.u i)
        (star ((gaussHDState hm hn f xInit k hk g).rluv.v i))) +
      (((prefixProdRight (gaussHDState hm hn f xInit k hk g).rluv.L (lCount mode k))ᴴ *
        suffixProj m (lCount mode k) * G * suffixProj n (rCount mode k) *
        prefixProdRight (gaussHDState hm hn f xInit k hk g).rluv.R (rCount mode k)) :
        Matrix (Fin m) (Fin n) 𝕜) := by rfl

@[simp] theorem gaussRep_zero {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode)
    (g : GaussStepPrefix 𝕜 m n mode 0 (Nat.zero_le T)) (G : Matrix (Fin m) (Fin n) 𝕜) :
    gaussRep hm hn 0 (Nat.zero_le T) f xInit g G = G := by
  simp [gaussRep]

/-- One-step Ginibre matrix replacement `stepG` for `` and ``. -/
def gaussStepMat {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (k : ℕ) (hk1 : k + 1 ≤ T)
    (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode)
    (gPref : GaussStepPrefix 𝕜 m n mode k (Nat.le_of_succ_le hk1))
    (gk : Fin (outDim m n (mode ⟨k, hk1⟩)) → 𝕜) (G : Matrix (Fin m) (Fin n) 𝕜) :
    Matrix (Fin m) (Fin n) 𝕜 :=
  let st := gaussHDState hm hn f xInit k (Nat.le_of_succ_le hk1) gPref
  let xt := castVec (trajDim_step_eq m n T d initMode mode finalMode ⟨k, hk1⟩)
    (st.xPref ⟨d + k, by omega⟩)
  if hmd : mode ⟨k, hk1⟩ = .direct then
    let r := rCount mode k
    let Rk := genHouseholder ⟨r, rCount_lt mode hn hk1⟩
      (prefixProdRight st.rluv.R r *ᵥ castVec (by rw [hmd, inDim_direct]) xt)
    colReplace ⟨r, rCount_lt mode hn hk1⟩ G (castVec (by rw [hmd, outDim_direct]) gk) * Rk
  else
    have hmd' : mode ⟨k, hk1⟩ = .adjoint := by cases h : mode ⟨k, hk1⟩ <;> simp_all
    let ℓ := lCount mode k
    let Lk := genHouseholder ⟨ℓ, lCount_lt mode hm hk1⟩
      (prefixProdRight st.rluv.L ℓ *ᵥ castVec (by rw [hmd', inDim_adjoint]) xt)
    Lkᴴ * rowReplace ⟨ℓ, lCount_lt mode hm hk1⟩ G
      (star (castVec (by rw [hmd', outDim_adjoint]) gk))

theorem gaussStepMat_direct {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (k : ℕ) (hk1 : k + 1 ≤ T)
    (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode)
    (gPref : GaussStepPrefix 𝕜 m n mode k (Nat.le_of_succ_le hk1))
    (gk : Fin (outDim m n (mode ⟨k, hk1⟩)) → 𝕜) (G : Matrix (Fin m) (Fin n) 𝕜)
    (hmd : mode ⟨k, hk1⟩ = .direct) :
    let st := gaussHDState hm hn f xInit k (Nat.le_of_succ_le hk1) gPref
    let xt := castVec (trajDim_step_eq m n T d initMode mode finalMode ⟨k, hk1⟩)
      (st.xPref ⟨d + k, by omega⟩)
    let r := rCount mode k
    let Rk := genHouseholder ⟨r, rCount_lt mode hn hk1⟩
      (prefixProdRight st.rluv.R r *ᵥ castVec (by rw [hmd, inDim_direct]) xt)
    gaussStepMat hm hn k hk1 f xInit gPref gk G =
      colReplace ⟨r, rCount_lt mode hn hk1⟩ G (castVec (by rw [hmd, outDim_direct]) gk) * Rk := by
  dsimp only [gaussStepMat]; rw [dite_eq_left hmd]

theorem gaussStepMat_adjoint {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (k : ℕ) (hk1 : k + 1 ≤ T)
    (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode)
    (gPref : GaussStepPrefix 𝕜 m n mode k (Nat.le_of_succ_le hk1))
    (gk : Fin (outDim m n (mode ⟨k, hk1⟩)) → 𝕜) (G : Matrix (Fin m) (Fin n) 𝕜)
    (hmd : mode ⟨k, hk1⟩ = .adjoint) :
    let st := gaussHDState hm hn f xInit k (Nat.le_of_succ_le hk1) gPref
    let xt := castVec (trajDim_step_eq m n T d initMode mode finalMode ⟨k, hk1⟩)
      (st.xPref ⟨d + k, by omega⟩)
    let ℓ := lCount mode k
    let Lk := genHouseholder ⟨ℓ, lCount_lt mode hm hk1⟩
      (prefixProdRight st.rluv.L ℓ *ᵥ castVec (by rw [hmd, inDim_adjoint]) xt)
    gaussStepMat hm hn k hk1 f xInit gPref gk G =
      Lkᴴ * rowReplace ⟨ℓ, lCount_lt mode hm hk1⟩ G
        (star (castVec (by rw [hmd, outDim_adjoint]) gk)) := by
  dsimp only [gaussStepMat]; rw [dite_eq_right (by simp [hmd])]

theorem vecMul_eq_star_conjTranspose_mulVec {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    {p q : ℕ} (w : Fin p → 𝕜) (A : Matrix (Fin p) (Fin q) 𝕜) :
    star w ᵥ* A = star (Aᴴ *ᵥ w) := by
  ext j
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply, Matrix.conjTranspose_apply,
    star_sum, star_mul', star_star, mul_comm]

theorem star_single_one {𝕜 : Type*} [Ring 𝕜] [StarRing 𝕜] {p : ℕ} (k : Fin p) :
    star (Pi.single k (1 : 𝕜) : Fin p → 𝕜) = Pi.single k (1 : 𝕜) := by
  ext i; by_cases hik : i = k <;> simp [hik]

/-- Step identity (``, ``):
`gaussRep (k + 1) ... (snocGaussStep hk1 gPref gk) G =
  gaussRep k ... gPref (gaussStepMat ... G)`. -/
theorem gaussRep_step {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (k : ℕ) (hk1 : k + 1 ≤ T)
    (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode)
    (gPref : GaussStepPrefix 𝕜 m n mode k (Nat.le_of_succ_le hk1))
    (gk : Fin (outDim m n (mode ⟨k, hk1⟩)) → 𝕜) (G : Matrix (Fin m) (Fin n) 𝕜) :
    gaussRep hm hn (k + 1) hk1 f xInit (snocGaussStep hk1 gPref gk) G =
      gaussRep hm hn k (Nat.le_of_succ_le hk1) f xInit gPref
        (gaussStepMat hm hn k hk1 f xInit gPref gk G) := by
  have hrestr : (fun j : Fin k ↦ snocGaussStep hk1 gPref gk j.castSucc) = gPref :=
    funext fun j ↦ snocGaussStep_castSucc hk1 gPref gk j
  have hpr := gaussHDState_prefix_succ hm hn f xInit k hk1 (snocGaussStep hk1 gPref gk)
  rw [hrestr] at hpr
  let st := gaussHDState hm hn f xInit k (Nat.le_of_succ_le hk1) gPref
  let st1 := gaussHDState hm hn f xInit (k + 1) hk1 (snocGaussStep hk1 gPref gk)
  have hprev : gaussHDState hm hn f xInit k (Nat.le_of_succ_le hk1)
      (fun j ↦ snocGaussStep hk1 gPref gk j.castSucc) = st := by rw [hrestr]
  have hsum_eq : ∑ i ∈ Finset.range k, Matrix.vecMulVec (st1.rluv.u i) (star (st1.rluv.v i)) =
      ∑ i ∈ Finset.range k, Matrix.vecMulVec (st.rluv.u i) (star (st.rluv.v i)) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [hpr.2.2.1 i (Finset.mem_range.mp hi), hpr.2.2.2 i (Finset.mem_range.mp hi)]
  dsimp only [gaussRep]
  change (∑ i ∈ Finset.range (k + 1), Matrix.vecMulVec (st1.rluv.u i) (star (st1.rluv.v i))) +
      (((prefixProdRight st1.rluv.L (lCount mode (k + 1)))ᴴ * suffixProj m (lCount mode (k + 1)) *
        G * suffixProj n (rCount mode (k + 1)) *
        prefixProdRight st1.rluv.R (rCount mode (k + 1))) : Matrix (Fin m) (Fin n) 𝕜) = _
  rw [Finset.sum_range_succ, hsum_eq]
  have hPL_eq : prefixProdRight st1.rluv.L (lCount mode k) =
      prefixProdRight st.rluv.L (lCount mode k) := prefixProdRight_congr hpr.2.1
  have hPR_eq : prefixProdRight st1.rluv.R (rCount mode k) =
      prefixProdRight st.rluv.R (rCount mode k) := prefixProdRight_congr hpr.1
  cases hmd : mode ⟨k, hk1⟩
  · rw [gaussStepMat_direct hm hn k hk1 f xInit gPref gk G hmd]
    rw [rCount_succ_direct mode hk1 hmd, lCount_succ_direct mode hk1 hmd]
    let r := rCount mode k; let ℓ := lCount mode k
    let hr : r < n := rCount_lt mode hn hk1
    let xt_n := castVec (by rw [hmd, inDim_direct]) (castVec
      (trajDim_step_eq m n T d initMode mode finalMode ⟨k, hk1⟩) (st.xPref ⟨d + k, by omega⟩))
    let gk_m := castVec (by rw [hmd, outDim_direct]) gk
    let Rk := genHouseholder ⟨r, hr⟩ (prefixProdRight st.rluv.R r *ᵥ xt_n)
    have hst1R : st1.rluv.R r = Rk := by
      dsimp only [st1, gaussHDState]; rw [gaussAdvance_direct hm hn k hk1 _ _ _ hmd]; dsimp only
      rw [Function.update_self, hprev]
    have hst1u : st1.rluv.u k = (prefixProdRight st.rluv.L ℓ)ᴴ *ᵥ (suffixProj m ℓ *ᵥ gk_m) := by
      dsimp only [st1, gaussHDState]; rw [gaussAdvance_direct hm hn k hk1 _ _ _ hmd]; dsimp only
      rw [Function.update_self, snocGaussStep_last, hprev]
    have hst1v : st1.rluv.v k = (Rk * prefixProdRight st.rluv.R r)ᴴ *ᵥ
        Pi.single ⟨r, hr⟩ (1 : 𝕜) := by
      dsimp only [st1, gaussHDState]; rw [gaussAdvance_direct hm hn k hk1 _ _ _ hmd]; dsimp only
      rw [Function.update_self, hprev, prefixProdRight_step, Function.update_self]
      have hupd : prefixProdRight (Function.update st.rluv.R r Rk) r =
          prefixProdRight st.rluv.R r :=
        prefixProdRight_congr fun j hj ↦ Function.update_of_ne hj.ne _ _
      rw [hupd]
    have hPR1 : prefixProdRight st1.rluv.R (r + 1) = Rk * prefixProdRight st.rluv.R r := by
      rw [prefixProdRight_step, hst1R, hPR_eq]
    have hstar_v : star (st1.rluv.v k) =
        Pi.single ⟨r, hr⟩ (1 : 𝕜) ᵥ* (Rk * prefixProdRight st.rluv.R r) := by
      rw [hst1v, ← vecMul_eq_star_conjTranspose_mulVec, star_single_one]
    have hcol : colReplace ⟨r, hr⟩ G gk_m * Rk * suffixProj n r =
        Matrix.vecMulVec gk_m (Pi.single ⟨r, hr⟩ 1) * Rk +
          (G * suffixProj n (r + 1) * Rk : Matrix (Fin m) (Fin n) 𝕜) := by
      rw [Matrix.mul_assoc _ Rk (suffixProj n r), ← commute_suffixProj_genHouseholder le_rfl,
        ← Matrix.mul_assoc, colReplace_eq_vecMulVec_add, Matrix.add_mul, Matrix.vecMulVec_mul,
        vecMul_single_suffixProj, Matrix.mul_assoc G, singleZeroProj_mul_suffixProj,
        Matrix.add_mul, Matrix.mul_assoc G]
    have hterm : (((prefixProdRight st.rluv.L ℓ)ᴴ * suffixProj m ℓ) *
        (colReplace ⟨r, hr⟩ G gk_m * Rk) * suffixProj n r * prefixProdRight st.rluv.R r :
          Matrix (Fin m) (Fin n) 𝕜) =
        Matrix.vecMulVec (st1.rluv.u k) (star (st1.rluv.v k)) +
          ((prefixProdRight st1.rluv.L ℓ)ᴴ * suffixProj m ℓ * G * suffixProj n (r + 1) *
            prefixProdRight st1.rluv.R (r + 1) : Matrix (Fin m) (Fin n) 𝕜) := by
      rw [Matrix.mul_assoc _ (colReplace ⟨r, hr⟩ G gk_m * Rk) (suffixProj n r), hcol,
        Matrix.mul_add, Matrix.add_mul, hPR1, hstar_v, hst1u]
      congr 1
      · simp only [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
          Matrix.mulVec_mulVec, Matrix.vecMul_vecMul]
      · dsimp only [ℓ]; rw [← hPL_eq]; simp only [Matrix.mul_assoc]
    dsimp only [r, ℓ] at hterm
    rw [add_assoc (∑ i ∈ Finset.range k, Matrix.vecMulVec (st.rluv.u i) (star (st.rluv.v i))),
      ← hterm]
  · rw [gaussStepMat_adjoint hm hn k hk1 f xInit gPref gk G hmd]
    rw [rCount_succ_adjoint mode hk1 hmd, lCount_succ_adjoint mode hk1 hmd]
    let r := rCount mode k; let ℓ := lCount mode k
    let hℓ : ℓ < m := lCount_lt mode hm hk1
    let xt_m := castVec (by rw [hmd, inDim_adjoint]) (castVec
      (trajDim_step_eq m n T d initMode mode finalMode ⟨k, hk1⟩) (st.xPref ⟨d + k, by omega⟩))
    let gk_n := castVec (by rw [hmd, outDim_adjoint]) gk
    let Lk := genHouseholder ⟨ℓ, hℓ⟩ (prefixProdRight st.rluv.L ℓ *ᵥ xt_m)
    have hst1L : st1.rluv.L ℓ = Lk := by
      dsimp only [st1, gaussHDState]; rw [gaussAdvance_adjoint hm hn k hk1 _ _ _ hmd]; dsimp only
      rw [Function.update_self, hprev]
    have hst1u : st1.rluv.u k = (Lk * prefixProdRight st.rluv.L ℓ)ᴴ *ᵥ
        Pi.single ⟨ℓ, hℓ⟩ (1 : 𝕜) := by
      dsimp only [st1, gaussHDState]; rw [gaussAdvance_adjoint hm hn k hk1 _ _ _ hmd]; dsimp only
      rw [Function.update_self, hprev, prefixProdRight_step, Function.update_self]
      have hupd : prefixProdRight (Function.update st.rluv.L ℓ Lk) ℓ =
          prefixProdRight st.rluv.L ℓ :=
        prefixProdRight_congr fun j hj ↦ Function.update_of_ne hj.ne _ _
      rw [hupd]
    have hst1v : st1.rluv.v k = (prefixProdRight st.rluv.R r)ᴴ *ᵥ (suffixProj n r *ᵥ gk_n) := by
      dsimp only [st1, gaussHDState]; rw [gaussAdvance_adjoint hm hn k hk1 _ _ _ hmd]; dsimp only
      rw [Function.update_self, snocGaussStep_last, hprev]
    have hPL1 : (prefixProdRight st1.rluv.L (ℓ + 1))ᴴ =
        (prefixProdRight st.rluv.L ℓ)ᴴ * Lkᴴ := by
      rw [prefixProdRight_step, hst1L, hPL_eq, Matrix.conjTranspose_mul]
    have hstar_v : star (st1.rluv.v k) =
        star gk_n ᵥ* (suffixProj n r * prefixProdRight st.rluv.R r) := by
      rw [hst1v, Matrix.mulVec_mulVec]
      conv_rhs => rw [vecMul_eq_star_conjTranspose_mulVec, Matrix.conjTranspose_mul,
        suffixProj_conjTranspose]
    have hrow : suffixProj m ℓ * (Lkᴴ * rowReplace ⟨ℓ, hℓ⟩ G (star gk_n)) =
        Lkᴴ * Matrix.vecMulVec (Pi.single (⟨ℓ, hℓ⟩ : Fin m) (1 : 𝕜)) (star gk_n) +
          (Lkᴴ * (suffixProj m (ℓ + 1) * G) : Matrix (Fin m) (Fin n) 𝕜) := by
      have hcomm : suffixProj m ℓ * Lkᴴ = Lkᴴ * suffixProj m ℓ :=
        commute_suffixProj_genHouseholder_conjTranspose (r := ℓ) (k := ⟨ℓ, hℓ⟩) le_rfl _
      have hs1 : suffixProj m ℓ *ᵥ Pi.single (⟨ℓ, hℓ⟩ : Fin m) (1 : 𝕜) =
          Pi.single ⟨ℓ, hℓ⟩ 1 := suffixProj_mulVec_single ⟨ℓ, hℓ⟩
      have hs2 : suffixProj m ℓ * singleZeroProj (⟨ℓ, hℓ⟩ : Fin m) =
          (suffixProj m (ℓ + 1) : Matrix (Fin m) (Fin m) 𝕜) := suffixProj_mul_singleZeroProj ⟨ℓ, hℓ⟩
      rw [← Matrix.mul_assoc (suffixProj m ℓ), hcomm, Matrix.mul_assoc Lkᴴ,
        rowReplace_eq_vecMulVec_add, Matrix.mul_add, Matrix.mul_vecMulVec, hs1,
        ← Matrix.mul_assoc (suffixProj m ℓ), hs2, Matrix.mul_add]
    have hterm : ((((prefixProdRight st.rluv.L ℓ)ᴴ * suffixProj m ℓ : Matrix (Fin m) (Fin m) 𝕜) *
        (Lkᴴ * rowReplace ⟨ℓ, hℓ⟩ G (star gk_n)) : Matrix (Fin m) (Fin n) 𝕜) *
          suffixProj n r * prefixProdRight st.rluv.R r : Matrix (Fin m) (Fin n) 𝕜) =
        Matrix.vecMulVec (st1.rluv.u k) (star (st1.rluv.v k)) +
          ((prefixProdRight st1.rluv.L (ℓ + 1))ᴴ * suffixProj m (ℓ + 1) * G * suffixProj n r *
            prefixProdRight st1.rluv.R r : Matrix (Fin m) (Fin n) 𝕜) := by
      rw [Matrix.mul_assoc ((prefixProdRight st.rluv.L ℓ)ᴴ) (suffixProj m ℓ), hrow,
        Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hPL1, hstar_v, hst1u,
        Matrix.conjTranspose_mul]
      congr 1
      · simp only [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
          Matrix.mulVec_mulVec, Matrix.vecMul_vecMul]
      · dsimp only [r]; rw [← hPR_eq]; simp only [Matrix.mul_assoc]
    dsimp only [r, ℓ] at hterm
    rw [add_assoc (∑ i ∈ Finset.range k, Matrix.vecMulVec (st.rluv.u i) (star (st.rluv.v i))),
      ← hterm]

/-- Explicit 1-step factorization (``, ``)
when step `0` is `.direct`. -/
theorem gaussRep_one_direct {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (hT : 1 ≤ T)
    (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode)
    (g : GaussStepPrefix 𝕜 m n mode 1 hT) (G : Matrix (Fin m) (Fin n) 𝕜)
    (hmd : mode ⟨0, hT⟩ = .direct) :
    let x₀ := castVec (by rw [hmd, inDim_direct]) (castVec (trajDim_step_eq m n T d initMode
      mode finalMode ⟨0, hT⟩) (xInit ⟨d, by omega⟩))
    let g₀ := castVec (by rw [hmd, outDim_direct]) (g ⟨0, Nat.zero_lt_one⟩)
    let R₀ := genHouseholder ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hT hn)⟩ x₀
    gaussRep hm hn 1 hT f xInit g G =
      (Matrix.vecMulVec g₀ (Pi.single ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one
        (le_trans hT hn)⟩ 1) + (G * suffixProj n 1 : Matrix (Fin m) (Fin n) 𝕜)) * R₀ := by
  have hg : g = snocGaussStep hT (fun j ↦ g j.castSucc) (g (Fin.last 0)) := by
    funext i; have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
    rw [show (0 : Fin 1) = Fin.last 0 from rfl, snocGaussStep_last]
  dsimp only; conv_lhs => rw [hg]
  rw [gaussRep_step, gaussRep_zero, gaussStepMat_direct hm hn 0 hT _ _ _ _ _ hmd]
  simp only [rCount_zero, prefixProdRight_zero, Matrix.one_mulVec]
  rw [colReplace_eq_vecMulVec_add]
  have hs : singleZeroProj (𝕜 := 𝕜) ⟨0, rCount_lt mode hn hT⟩ = suffixProj n 1 := by
    simpa [suffixProj_zero] using singleZeroProj_mul_suffixProj (𝕜 := 𝕜) ⟨0, rCount_lt mode hn hT⟩
  rw [hs]; dsimp only [gaussHDState]; rfl

/-- Explicit 2-step factorization (``, ``) when steps `0, 1`
are both `.direct`. -/
theorem gaussRep_two_direct_direct {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (hT : 2 ≤ T)
    (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode)
    (g : GaussStepPrefix 𝕜 m n mode 2 hT) (G : Matrix (Fin m) (Fin n) 𝕜)
    (hmd0 : mode ⟨0, by omega⟩ = .direct) (hmd1 : mode ⟨1, by omega⟩ = .direct) :
    let st := gaussHDState hm hn f xInit 2 hT g
    gaussRep hm hn 2 hT f xInit g G =
      Matrix.vecMulVec (st.rluv.u 0) (star (st.rluv.v 0)) +
        Matrix.vecMulVec (st.rluv.u 1) (star (st.rluv.v 1)) +
        ((G * suffixProj n 2 * (st.rluv.R 1 * st.rluv.R 0)) : Matrix (Fin m) (Fin n) 𝕜) := by
  dsimp only [gaussRep]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  rw [lCount_succ_direct mode (by omega) hmd1, lCount_succ_direct mode (by omega) hmd0, lCount_zero]
  rw [rCount_succ_direct mode (by omega) hmd1, rCount_succ_direct mode (by omega) hmd0, rCount_zero]
  simp [prefixProdRight_step, Matrix.mul_assoc]

/-- Explicit 3-step representation (``) when steps `0, 1` are `.direct` and step `2`
is `.adjoint`. -/
theorem gaussRep_three_direct_direct_adjoint {𝕜 : Type*} [RCLike 𝕜] {m n T d : ℕ}
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (hm : T ≤ m) (hn : T ≤ n) (hT : 3 ≤ T)
    (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode)
    (g : GaussStepPrefix 𝕜 m n mode 3 hT) (G : Matrix (Fin m) (Fin n) 𝕜)
    (hmd0 : mode ⟨0, by omega⟩ = .direct) (hmd1 : mode ⟨1, by omega⟩ = .direct)
    (hmd2 : mode ⟨2, by omega⟩ = .adjoint) :
    let st := gaussHDState hm hn f xInit 3 hT g
    gaussRep hm hn 3 hT f xInit g G =
      (∑ i ∈ Finset.range 3, Matrix.vecMulVec (st.rluv.u i) (star (st.rluv.v i))) +
        (((st.rluv.L 0)ᴴ * suffixProj m 1 * G * suffixProj n 2 * (st.rluv.R 1 * st.rluv.R 0)) :
          Matrix (Fin m) (Fin n) 𝕜) := by
  dsimp only [gaussRep]
  rw [lCount_succ_adjoint mode (by omega) hmd2, lCount_succ_direct mode (by omega) hmd1,
    lCount_succ_direct mode (by omega) hmd0, lCount_zero]
  rw [rCount_succ_adjoint mode (by omega) hmd2, rCount_succ_direct mode (by omega) hmd1,
    rCount_succ_direct mode (by omega) hmd0, rCount_zero]
  simp [prefixProdRight_step, Matrix.mul_assoc]

end Representation

end Papers.arxiv_2101_07464

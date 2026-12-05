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

/-!
# Householder Dice Algorithm 2 Step and Invariant Representation

Formalization of Algorithm 2 (``, ``--``; noting
that line 532 of `arXiv:2101.07464` prints `L_0 = I_m` as a typo for `I_n` in the square
`n × n` setting), its measurability and prefix/oracle equivalence, and the algebraic invariant
representation `` (`haarRep`, `haarRep_step`, ``, ``,
``) from Sections 3.3 and 3.4 of Yue M. Lu, "Householder Dice", proved under
standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2101_07464

open Complex Filter Function Matrix MeasureTheory ProbabilityTheory Set TauCeti
open scoped ComplexConjugate ENNReal Matrix

/-! ### Algorithm 2 state, oracle, and trajectory (``) -/

section Algorithm2

/-- Stacked Gaussian step vectors `g₀, ..., g_{T-1} ∈ 𝕜ⁿ` used by Algorithm 2. -/
@[expose, reducible] def HaarStepVecs (𝕜 : Type*) (n T : ℕ) : Type _ := Fin T → (Fin n → 𝕜)

/-- Law of the first `k` i.i.d. Gaussian step vectors in `HaarStepVecs 𝕜 n k`. -/
def haarStepMeasurePrefix {𝕜 : Type*} [MeasurableSpace 𝕜] (μ₀ : Measure 𝕜) (n k : ℕ) :
    Measure (HaarStepVecs 𝕜 n k) :=
  Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ μ₀

/-- Definitional expansion of `haarStepMeasurePrefix`. -/
theorem haarStepMeasurePrefix_def {𝕜 : Type*} [MeasurableSpace 𝕜] (μ₀ : Measure 𝕜) (n k : ℕ) :
    haarStepMeasurePrefix μ₀ n k = Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ μ₀ :=
  (rfl)

/-- `haarStepMeasurePrefix` is a probability measure whenever `μ₀` is. -/
instance isProbabilityMeasure_haarStepMeasurePrefix {𝕜 : Type*} [MeasurableSpace 𝕜]
    (μ₀ : Measure 𝕜) [IsProbabilityMeasure μ₀] (n k : ℕ) :
    IsProbabilityMeasure (haarStepMeasurePrefix μ₀ n k) := by
  rw [haarStepMeasurePrefix_def]; infer_instance

/-- Law of all `T` i.i.d. Gaussian step vectors in `HaarStepVecs 𝕜 n T`. -/
def haarStepMeasure {𝕜 : Type*} [MeasurableSpace 𝕜] (μ₀ : Measure 𝕜) (n T : ℕ) :
    Measure (HaarStepVecs 𝕜 n T) :=
  haarStepMeasurePrefix μ₀ n T

/-- Definitional expansion of `haarStepMeasure`. -/
theorem haarStepMeasure_def {𝕜 : Type*} [MeasurableSpace 𝕜] (μ₀ : Measure 𝕜) (n T : ℕ) :
    haarStepMeasure μ₀ n T = Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin n ↦ μ₀ := (rfl)

/-- `haarStepMeasurePrefix μ₀ n T` equals `haarStepMeasure μ₀ n T`. -/
theorem haarStepMeasurePrefix_eq_haarStepMeasure {𝕜 : Type*} [MeasurableSpace 𝕜]
    (μ₀ : Measure 𝕜) (n T : ℕ) :
    haarStepMeasurePrefix μ₀ n T = haarStepMeasure μ₀ n T := (rfl)

/-- `haarStepMeasure` is a probability measure whenever `μ₀` is. -/
instance isProbabilityMeasure_haarStepMeasure {𝕜 : Type*} [MeasurableSpace 𝕜]
    (μ₀ : Measure 𝕜) [IsProbabilityMeasure μ₀] (n T : ℕ) :
    IsProbabilityMeasure (haarStepMeasure μ₀ n T) := by
  rw [haarStepMeasure_def]; infer_instance

/-- Recursive state `(x, L, R)` maintained by Algorithm 2 (``). Note that line 532
of `arXiv:2101.07464` prints `L_0 = I_m` as a typo for `I_n` in the square `n × n` setting. -/
@[ext]
structure HaarHDState (𝕜 : Type*) [CommRing 𝕜] [StarRing 𝕜] (n T d : ℕ) where
  /-- Current trajectory buffer `x : Fin (T + d + 1) → Fin n → 𝕜`. -/
  x : Fin (T + d + 1) → Fin n → 𝕜
  /-- Left Householder reflectors `L : ℕ → U(n)`. -/
  L : ℕ → Matrix.unitaryGroup (Fin n) 𝕜
  /-- Right Householder reflectors `R : ℕ → U(n)`. -/
  R : ℕ → Matrix.unitaryGroup (Fin n) 𝕜

private lemma unitaryPrefixProdRight_update_self {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {n : ℕ}
    (U : ℕ → Matrix.unitaryGroup (Fin n) 𝕜) (k : ℕ) (M : Matrix.unitaryGroup (Fin n) 𝕜) :
    unitaryPrefixProdRight (Function.update U k M) (k + 1) =
      M * unitaryPrefixProdRight U k := by
  rw [unitaryPrefixProdRight_step, Function.update_self]
  congr 1
  exact unitaryPrefixProdRight_congr fun _ hj ↦ Function.update_of_ne (Nat.ne_of_lt hj) M U

private lemma unitaryPrefixProdRight_update_eq {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {n : ℕ}
    (U : ℕ → Matrix.unitaryGroup (Fin n) 𝕜) (k : ℕ) (M : Matrix.unitaryGroup (Fin n) 𝕜) :
    unitaryPrefixProdRight (Function.update U k M) k = unitaryPrefixProdRight U k :=
  unitaryPrefixProdRight_congr fun _ hj ↦ Function.update_of_ne (Nat.ne_of_lt hj) M U

/-- Pre-reflection vector `p_t` (``, ``) at step `k`. -/
def haarStepP {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (m : AccessMode)
    (L R : ℕ → Matrix.unitaryGroup (Fin n) 𝕜) (k : ℕ) (xt : Fin n → 𝕜) : Fin n → 𝕜 :=
  match m with
  | .direct => (unitaryPrefixProdRight R k).1 *ᵥ xt
  | .adjoint => (unitaryPrefixProdRight L k).1 *ᵥ xt

/-- Definitional expansion of `haarStepP`. -/
theorem haarStepP_def {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (m : AccessMode)
    (L R : ℕ → Matrix.unitaryGroup (Fin n) 𝕜) (k : ℕ) (xt : Fin n → 𝕜) :
    haarStepP m L R k xt = match m with
      | .direct => (unitaryPrefixProdRight R k).1 *ᵥ xt
      | .adjoint => (unitaryPrefixProdRight L k).1 *ᵥ xt := (rfl)

/-- New left reflector `L_k` at step `k` of Algorithm 2. -/
def haarStepL {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (m : AccessMode)
    (L R : ℕ → Matrix.unitaryGroup (Fin n) 𝕜) (k : ℕ) (hk : k < n)
    (xt gk : Fin n → 𝕜) : Matrix.unitaryGroup (Fin n) 𝕜 :=
  match m with
  | .direct => genHouseholderUnitary ⟨k, hk⟩ gk
  | .adjoint => genHouseholderUnitary ⟨k, hk⟩ (haarStepP m L R k xt)

/-- Definitional expansion of `haarStepL`. -/
theorem haarStepL_def {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (m : AccessMode)
    (L R : ℕ → Matrix.unitaryGroup (Fin n) 𝕜) (k : ℕ) (hk : k < n)
    (xt gk : Fin n → 𝕜) :
    haarStepL m L R k hk xt gk = match m with
      | .direct => genHouseholderUnitary ⟨k, hk⟩ gk
      | .adjoint => genHouseholderUnitary ⟨k, hk⟩ (haarStepP m L R k xt) := (rfl)

/-- New right reflector `R_k` at step `k` of Algorithm 2. -/
def haarStepR {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (m : AccessMode)
    (L R : ℕ → Matrix.unitaryGroup (Fin n) 𝕜) (k : ℕ) (hk : k < n)
    (xt gk : Fin n → 𝕜) : Matrix.unitaryGroup (Fin n) 𝕜 :=
  match m with
  | .direct => genHouseholderUnitary ⟨k, hk⟩ (haarStepP m L R k xt)
  | .adjoint => genHouseholderUnitary ⟨k, hk⟩ gk

/-- Definitional expansion of `haarStepR`. -/
theorem haarStepR_def {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (m : AccessMode)
    (L R : ℕ → Matrix.unitaryGroup (Fin n) 𝕜) (k : ℕ) (hk : k < n)
    (xt gk : Fin n → 𝕜) :
    haarStepR m L R k hk xt gk = match m with
      | .direct => genHouseholderUnitary ⟨k, hk⟩ (haarStepP m L R k xt)
      | .adjoint => genHouseholderUnitary ⟨k, hk⟩ gk := (rfl)

/-- Simulated matrix-vector product `y_t` (``, ``) at step `k`. -/
def haarStepY {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (m : AccessMode)
    (L R : ℕ → Matrix.unitaryGroup (Fin n) 𝕜) (k : ℕ) (hk : k < n)
    (xt gk : Fin n → 𝕜) : Fin n → 𝕜 :=
  let p := haarStepP m L R k xt
  let Lk := haarStepL m L R k hk xt gk
  let Rk := haarStepR m L R k hk xt gk
  match m with
  | .direct => ((unitaryPrefixProdRight (Function.update L k Lk) (k + 1))⁻¹ * Rk).1 *ᵥ p
  | .adjoint => ((unitaryPrefixProdRight (Function.update R k Rk) (k + 1))⁻¹ * Lk).1 *ᵥ p

/-- Definitional expansion of `haarStepY`. -/
theorem haarStepY_def {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (m : AccessMode)
    (L R : ℕ → Matrix.unitaryGroup (Fin n) 𝕜) (k : ℕ) (hk : k < n)
    (xt gk : Fin n → 𝕜) :
    haarStepY m L R k hk xt gk =
      let p := haarStepP m L R k xt
      let Lk := haarStepL m L R k hk xt gk
      let Rk := haarStepR m L R k hk xt gk
      match m with
      | .direct => ((unitaryPrefixProdRight (Function.update L k Lk) (k + 1))⁻¹ * Rk).1 *ᵥ p
      | .adjoint => ((unitaryPrefixProdRight (Function.update R k Rk) (k + 1))⁻¹ * Lk).1 *ᵥ p :=
  (rfl)

/-- Recursive Algorithm 2 state after `k ≤ T` steps (`hT : T ≤ n`). -/
def haarHDState {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : T ≤ n)
    (mode : Fin T → AccessMode)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜) :
    ∀ k : ℕ, k ≤ T → HaarStepVecs 𝕜 n k → HaarHDState 𝕜 n T d
  | 0, _, _ =>
    { x := fun i ↦ if hi : i.1 < d + 1 then xInit ⟨i.1, hi⟩ else 0
      L := fun _ ↦ 1
      R := fun _ ↦ 1 }
  | k + 1, hk1, g =>
    let st := haarHDState hT mode f xInit k (Nat.le_of_succ_le hk1) (fun j ↦ g j.castSucc)
    let m := mode ⟨k, hk1⟩
    let hk_n : k < n := lt_of_lt_of_le hk1 hT
    let xt : Fin n → 𝕜 := st.x ⟨d + k, by omega⟩
    let gk : Fin n → 𝕜 := g (Fin.last k)
    let win : Fin (d + 1) → Fin n → 𝕜 := fun j ↦ st.x ⟨d + k - j.1, by omega⟩
    let y := haarStepY m st.L st.R k hk_n xt gk
    { x := Function.update st.x ⟨d + k + 1, by omega⟩ (f ⟨k, hk1⟩ y win)
      L := Function.update st.L k (haarStepL m st.L st.R k hk_n xt gk)
      R := Function.update st.R k (haarStepR m st.L st.R k hk_n xt gk) }

/-- Base-case expansion of `haarHDState` at `k = 0`. -/
theorem haarHDState_zero {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : T ≤ n)
    (mode : Fin T → AccessMode)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜) (g : HaarStepVecs 𝕜 n 0) :
    haarHDState hT mode f xInit 0 (Nat.zero_le T) g =
      { x := fun i ↦ if hi : i.1 < d + 1 then xInit ⟨i.1, hi⟩ else 0
        L := fun _ ↦ 1
        R := fun _ ↦ 1 } := (rfl)

/-- Recursive step expansion of `haarHDState` at `k + 1 ≤ T`. -/
theorem haarHDState_succ {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : T ≤ n)
    (mode : Fin T → AccessMode)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜) (k : ℕ) (hk1 : k + 1 ≤ T)
    (g : HaarStepVecs 𝕜 n (k + 1)) :
    haarHDState hT mode f xInit (k + 1) hk1 g =
      let st := haarHDState hT mode f xInit k (Nat.le_of_succ_le hk1) (fun j ↦ g j.castSucc)
      let m := mode ⟨k, hk1⟩
      let hk_n : k < n := lt_of_lt_of_le hk1 hT
      let xt : Fin n → 𝕜 := st.x ⟨d + k, by omega⟩
      let gk : Fin n → 𝕜 := g (Fin.last k)
      let win : Fin (d + 1) → Fin n → 𝕜 := fun j ↦ st.x ⟨d + k - j.1, by omega⟩
      let y := haarStepY m st.L st.R k hk_n xt gk
      { x := Function.update st.x ⟨d + k + 1, by omega⟩ (f ⟨k, hk1⟩ y win)
        L := Function.update st.L k (haarStepL m st.L st.R k hk_n xt gk)
        R := Function.update st.R k (haarStepR m st.L st.R k hk_n xt gk) } := (rfl)

/-- Full trajectory of length `T + d + 1` generated by Algorithm 2 (``). -/
def hdHaarTrajectory {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : T ≤ n)
    (mode : Fin T → AccessMode)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜) (g : HaarStepVecs 𝕜 n T) :
    Fin (T + d + 1) → Fin n → 𝕜 :=
  (haarHDState hT mode f xInit T le_rfl g).x

/-- Definitional expansion of `hdHaarTrajectory`. -/
theorem hdHaarTrajectory_def {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : T ≤ n)
    (mode : Fin T → AccessMode)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜) (g : HaarStepVecs 𝕜 n T) :
    hdHaarTrajectory hT mode f xInit g = (haarHDState hT mode f xInit T le_rfl g).x := (rfl)

/-- Reflectors `(L, R)` reconstructed from trajectory prefix `hist` and `g`. -/
def haarLRFromHist {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : T ≤ n)
    (mode : Fin T → AccessMode) (g : HaarStepVecs 𝕜 n T) :
    ∀ k : ℕ, k ≤ T → (Fin (d + k + 1) → Fin n → 𝕜) →
      (ℕ → Matrix.unitaryGroup (Fin n) 𝕜) × (ℕ → Matrix.unitaryGroup (Fin n) 𝕜)
  | 0, _, _ => (fun _ ↦ 1, fun _ ↦ 1)
  | k + 1, hk1, hist =>
    let lr := haarLRFromHist hT mode g k (Nat.le_of_succ_le hk1)
      (fun i : Fin (d + k + 1) ↦ hist ⟨i.1, by omega⟩)
    let m := mode ⟨k, hk1⟩
    let hk_n : k < n := lt_of_lt_of_le hk1 hT
    let xt := hist ⟨d + k, by omega⟩
    let gk := g ⟨k, hk1⟩
    (Function.update lr.1 k (haarStepL m lr.1 lr.2 k hk_n xt gk),
     Function.update lr.2 k (haarStepR m lr.1 lr.2 k hk_n xt gk))

/-- Base-case expansion of `haarLRFromHist` at `k = 0`. -/
theorem haarLRFromHist_zero {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : T ≤ n)
    (mode : Fin T → AccessMode) (g : HaarStepVecs 𝕜 n T)
    (hist : Fin (d + 0 + 1) → Fin n → 𝕜) :
    haarLRFromHist hT mode g 0 (Nat.zero_le T) hist = (fun _ ↦ 1, fun _ ↦ 1) := (rfl)

/-- Recursive step expansion of `haarLRFromHist` at `k + 1 ≤ T`. -/
theorem haarLRFromHist_succ {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : T ≤ n)
    (mode : Fin T → AccessMode) (g : HaarStepVecs 𝕜 n T) (k : ℕ) (hk1 : k + 1 ≤ T)
    (hist : Fin (d + (k + 1) + 1) → Fin n → 𝕜) :
    haarLRFromHist hT mode g (k + 1) hk1 hist =
      let lr := haarLRFromHist hT mode g k (Nat.le_of_succ_le hk1)
        (fun i : Fin (d + k + 1) ↦ hist ⟨i.1, by omega⟩)
      let m := mode ⟨k, hk1⟩
      let hk_n : k < n := lt_of_lt_of_le hk1 hT
      let xt := hist ⟨d + k, by omega⟩
      let gk := g ⟨k, hk1⟩
      (Function.update lr.1 k (haarStepL m lr.1 lr.2 k hk_n xt gk),
       Function.update lr.2 k (haarStepR m lr.1 lr.2 k hk_n xt gk)) := (rfl)

/-- History-dependent matrix-vector product oracle realizing Algorithm 2. -/
def haarYOracle {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : T ≤ n)
    (mode : Fin T → AccessMode) (g : HaarStepVecs 𝕜 n T) :
    ∀ t : Fin T, (Fin (d + t.1 + 1) → Fin n → 𝕜) → (Fin n → 𝕜) := fun t hist ↦
  let lr := haarLRFromHist hT mode g t.1 (Nat.le_of_lt t.isLt) hist
  haarStepY (mode t) lr.1 lr.2 t.1 (lt_of_lt_of_le t.isLt hT) (hist ⟨d + t.1, by omega⟩) (g t)

/-- Definitional expansion of `haarYOracle`. -/
theorem haarYOracle_def {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : T ≤ n)
    (mode : Fin T → AccessMode) (g : HaarStepVecs 𝕜 n T) (t : Fin T)
    (hist : Fin (d + t.1 + 1) → Fin n → 𝕜) :
    haarYOracle hT mode g t hist =
      let lr := haarLRFromHist hT mode g t.1 (Nat.le_of_lt t.isLt) hist
      haarStepY (mode t) lr.1 lr.2 t.1 (lt_of_lt_of_le t.isLt hT)
        (hist ⟨d + t.1, by omega⟩) (g t) := (rfl)

/-- Prefix stability of `haarHDState`: state components up to `k` depend only on `g|_{Fin k}`. -/
theorem haarHDState_prefix_congr {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : T ≤ n)
    (mode : Fin T → AccessMode)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜) {k k' : ℕ} (hle : k ≤ k') (hk' : k' ≤ T)
    (g : HaarStepVecs 𝕜 n k') :
    let st := haarHDState hT mode f xInit k (le_trans hle hk') (fun j ↦ g ⟨j.1, by omega⟩)
    let st' := haarHDState hT mode f xInit k' hk' g
    (∀ i : Fin (T + d + 1), i.1 ≤ d + k → st'.x i = st.x i) ∧
      (∀ j : ℕ, j < k → st'.L j = st.L j ∧ st'.R j = st.R j) := by
  induction k' with
  | zero =>
    obtain rfl : k = 0 := (by omega)
    exact ⟨fun _ _ ↦ rfl, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | succ k' ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩
    · have hk'_le : k ≤ k' := Nat.lt_succ_iff.mp hlt
      have ihk := ih hk'_le (Nat.le_of_succ_le hk') (fun j ↦ g j.castSucc)
      have hg_eq : (fun j : Fin k ↦ (fun j' : Fin k' ↦ g j'.castSucc) ⟨j.1, by omega⟩) =
          fun j ↦ g ⟨j.1, by omega⟩ := rfl
      rw [hg_eq] at ihk
      rw [haarHDState_succ]; dsimp only
      refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
      · have hne : i ≠ ⟨d + k' + 1, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
        rw [Function.update_of_ne hne]; exact ihk.1 i hi
      · have hne : j ≠ k' := by omega
        rw [Function.update_of_ne hne, Function.update_of_ne hne]; exact ihk.2 j hj

/-- Every reflector `L j` and `R j` (`j < k`) in `haarHDState` is a `genHouseholderUnitary ⟨j, _⟩`
reflector. -/
theorem haarHDState_reflector_mem {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : T ≤ n)
    (mode : Fin T → AccessMode)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜) :
    ∀ (k : ℕ) (hk : k ≤ T) (g : HaarStepVecs 𝕜 n k) (j : ℕ) (hj : j < k),
      let st := haarHDState hT mode f xInit k hk g
      (∃ v, st.L j = genHouseholderUnitary ⟨j, lt_of_lt_of_le hj (le_trans hk hT)⟩ v) ∧
        (∃ w, st.R j = genHouseholderUnitary ⟨j, lt_of_lt_of_le hj (le_trans hk hT)⟩ w)
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, hk1, g, j, hj => by
    rw [haarHDState_succ]; dsimp only
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · have ih := haarHDState_reflector_mem hT mode f xInit k (Nat.le_of_succ_le hk1)
        (fun i ↦ g i.castSucc) j hlt
      rw [Function.update_of_ne (Nat.ne_of_lt hlt), Function.update_of_ne (Nat.ne_of_lt hlt)]
      exact ih
    · rw [Function.update_self, Function.update_self, haarStepL_def, haarStepR_def]
      cases mode ⟨j, hk1⟩ <;> exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- Equivalence between history-reconstructed reflectors `haarLRFromHist` and `haarHDState`
reflectors whenever the history agrees with the `haarHDState` prefix. -/
theorem haarLRFromHist_eq_haarHDState {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : T ≤ n)
    (mode : Fin T → AccessMode)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜) (g : HaarStepVecs 𝕜 n T) :
    ∀ (k : ℕ) (hk : k ≤ T) (hist : Fin (d + k + 1) → Fin n → 𝕜),
      (∀ i : Fin (d + k + 1),
        hist i = (haarHDState hT mode f xInit k hk (fun j ↦ g ⟨j.1, by omega⟩)).x
          ⟨i.1, by omega⟩) →
      haarLRFromHist hT mode g k hk hist =
        ((haarHDState hT mode f xInit k hk (fun j ↦ g ⟨j.1, by omega⟩)).L,
         (haarHDState hT mode f xInit k hk (fun j ↦ g ⟨j.1, by omega⟩)).R)
  | 0, _, _, _ => rfl
  | k + 1, hk1, hist, hhist => by
    have ih := haarLRFromHist_eq_haarHDState hT mode f xInit g k (Nat.le_of_succ_le hk1)
      (fun i : Fin (d + k + 1) ↦ hist ⟨i.1, by omega⟩) (fun i ↦ by
        have hp := haarHDState_prefix_congr hT mode f xInit (Nat.le_succ k) hk1
          (fun j ↦ g ⟨j.1, by omega⟩)
        dsimp only at hp
        exact (hhist ⟨i.1, by omega⟩).trans (hp.1 ⟨i.1, by omega⟩ (Nat.lt_succ_iff.mp i.isLt)))
    have hxt : hist ⟨d + k, by omega⟩ =
        (haarHDState hT mode f xInit k (Nat.le_of_succ_le hk1)
          (fun j ↦ g ⟨j.1, by omega⟩)).x ⟨d + k, by omega⟩ := by
      have hp := haarHDState_prefix_congr hT mode f xInit (Nat.le_succ k) hk1
        (fun j ↦ g ⟨j.1, by omega⟩)
      dsimp only at hp
      exact (hhist ⟨d + k, by omega⟩).trans (hp.1 ⟨d + k, by omega⟩ le_rfl)
    rw [haarLRFromHist_succ]; dsimp only
    rw [ih, haarHDState_succ]; simp only [hxt]; rfl

/-- Agreement between `hdHaarTrajectory` and `squareOracleIterate (haarYOracle hT mode g)`. -/
theorem hdHaarTrajectory_eq_squareOracleIterate {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ}
    (hT : T ≤ n) (mode : Fin T → AccessMode)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜) (g : HaarStepVecs 𝕜 n T) :
    hdHaarTrajectory hT mode f xInit g = squareOracleIterate (haarYOracle hT mode g) f xInit := by
  have hstep : ∀ (k : ℕ) (hk : k ≤ T) (i : Fin (d + k + 1)),
      (haarHDState hT mode f xInit k hk (fun j ↦ g ⟨j.1, by omega⟩)).x ⟨i.1, by omega⟩ =
        squareOracleIterate (haarYOracle hT mode g) f xInit ⟨i.1, by omega⟩ := by
    intro k hk
    induction k with
    | zero =>
      intro i
      rw [haarHDState_zero]; dsimp only; rw [dite_eq_left i.isLt]
      have h0 : (⟨i.1, by omega⟩ : Fin (T + d + 1)) = ⟨(⟨i.1, i.isLt⟩ : Fin (d + 1)).1, by omega⟩ :=
        rfl
      rw [h0, squareOracleIterate_init]
    | succ k ih =>
      intro i
      by_cases hi : i.1 < d + k + 1
      · have hp := haarHDState_prefix_congr hT mode f xInit (Nat.le_succ k) hk
          (fun j ↦ g ⟨j.1, by omega⟩)
        dsimp only at hp
        rw [hp.1 ⟨i.1, by omega⟩ (Nat.lt_succ_iff.mp hi)]
        exact ih (Nat.le_of_succ_le hk) ⟨i.1, hi⟩
      · have hi_eq : i.1 = d + k + 1 := by have := i.isLt; omega
        have hidx : (⟨i.1, by omega⟩ : Fin (T + d + 1)) = ⟨d + k + 1, by omega⟩ :=
          Fin.ext hi_eq
        rw [hidx, haarHDState_succ]; dsimp only; rw [Function.update_self]
        let t : Fin T := ⟨k, hk⟩
        have hsq := squareOracleIterate_step (haarYOracle hT mode g) f xInit t
        change f t _ _ = squareOracleIterate (haarYOracle hT mode g) f xInit ⟨d + t.1 + 1, by omega⟩
        rw [hsq]
        have hhist : ∀ j : Fin (d + t.1 + 1),
            squareOracleIterate (haarYOracle hT mode g) f xInit ⟨j.1, by omega⟩ =
              (haarHDState hT mode f xInit k (Nat.le_of_succ_le hk)
                (fun m ↦ g ⟨m.1, by omega⟩)).x ⟨j.1, by omega⟩ :=
          fun j ↦ (ih (Nat.le_of_succ_le hk) j).symm
        have hlr := haarLRFromHist_eq_haarHDState hT mode f xInit g k (Nat.le_of_succ_le hk)
          (fun j : Fin (d + t.1 + 1) ↦
            squareOracleIterate (haarYOracle hT mode g) f xInit ⟨j.1, by omega⟩) hhist
        have hxt : squareOracleIterate (haarYOracle hT mode g) f xInit ⟨d + t.1, by omega⟩ =
            (haarHDState hT mode f xInit k (Nat.le_of_succ_le hk)
              (fun m ↦ g ⟨m.1, by omega⟩)).x ⟨d + k, by omega⟩ := hhist ⟨d + t.1, by omega⟩
        have hy : haarYOracle hT mode g t
              (fun j : Fin (d + t.1 + 1) ↦
                squareOracleIterate (haarYOracle hT mode g) f xInit ⟨j.1, by omega⟩) =
            haarStepY (mode t)
              (haarHDState hT mode f xInit k (Nat.le_of_succ_le hk) (fun m ↦ g ⟨m.1, by omega⟩)).L
              (haarHDState hT mode f xInit k (Nat.le_of_succ_le hk) (fun m ↦ g ⟨m.1, by omega⟩)).R
              k (lt_of_lt_of_le hk hT)
              ((haarHDState hT mode f xInit k (Nat.le_of_succ_le hk)
                (fun m ↦ g ⟨m.1, by omega⟩)).x ⟨d + k, by omega⟩)
              (g t) := by
          rw [haarYOracle_def]; dsimp only; rw [hlr, hxt]
        rw [hy]; congr 1; funext j; exact ih (Nat.le_of_succ_le hk) ⟨d + k - j.1, by omega⟩
  funext i; exact hstep T le_rfl ⟨i.1, by omega⟩

/-- Initial-window evaluation of `hdHaarTrajectory`. -/
theorem hdHaarTrajectory_init {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : T ≤ n)
    (mode : Fin T → AccessMode)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜) (g : HaarStepVecs 𝕜 n T) (i : Fin (d + 1)) :
    hdHaarTrajectory hT mode f xInit g ⟨i.1, by omega⟩ = xInit i := by
  rw [hdHaarTrajectory_eq_squareOracleIterate, squareOracleIterate_init]

/-- One-step recurrence of `hdHaarTrajectory` at `t : Fin T`. -/
theorem hdHaarTrajectory_step {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : T ≤ n)
    (mode : Fin T → AccessMode)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜) (g : HaarStepVecs 𝕜 n T) (t : Fin T) :
    hdHaarTrajectory hT mode f xInit g ⟨d + t.1 + 1, by omega⟩ =
      f t (haarYOracle hT mode g t
          (fun j : Fin (d + t.1 + 1) ↦ hdHaarTrajectory hT mode f xInit g ⟨j.1, by omega⟩))
        (fun j ↦ hdHaarTrajectory hT mode f xInit g ⟨d + t.1 - j.1, by omega⟩) := by
  rw [hdHaarTrajectory_eq_squareOracleIterate, squareOracleIterate_step]

/-- Pointwise measurability of products of measurable `Matrix.unitaryGroup (Fin n) 𝕜` maps. -/
theorem measurable_unitaryGroup_mul {α 𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [MeasurableSpace α] [MeasurableSpace 𝕜] [MeasurableAdd₂ 𝕜] [MeasurableMul₂ 𝕜] {n : ℕ}
    {U V : α → Matrix.unitaryGroup (Fin n) 𝕜} (hU : Measurable U) (hV : Measurable V) :
    Measurable fun a ↦ U a * V a := by
  refine Measurable.subtype_mk (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_)
  change Measurable fun a ↦ ((U a).1 * (V a).1) i j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    ((measurable_matrix_entry i k).comp (measurable_subtype_coe.comp hU)).mul
      ((measurable_matrix_entry k j).comp (measurable_subtype_coe.comp hV))

private lemma measurable_unitaryGroup_mulVec_pair {α 𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [MeasurableSpace α] [MeasurableSpace 𝕜] [MeasurableAdd₂ 𝕜] [MeasurableMul₂ 𝕜] {n : ℕ}
    {U : α → Matrix.unitaryGroup (Fin n) 𝕜} (hU : Measurable U) {v : α → Fin n → 𝕜}
    (hv : Measurable v) : Measurable fun a ↦ (U a).1 *ᵥ v a := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    ((measurable_matrix_entry i j).comp (measurable_subtype_coe.comp hU)).mul
      ((measurable_pi_apply j).comp hv)

private lemma measurable_update_fin {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {m : ℕ}
    {f : α → Fin m → β} (hf : Measurable f) (idx : Fin m) {v : α → β} (hv : Measurable v) :
    Measurable fun a ↦ Function.update (f a) idx (v a) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases hi : i = idx
  · subst hi; simp only [Function.update_self]; exact hv
  · simp only [Function.update_of_ne hi]; exact (measurable_pi_apply i).comp hf

private lemma measurable_update_nat {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → ℕ → β} (hf : ∀ j : ℕ, Measurable fun a ↦ f a j) (idx : ℕ) {v : α → β}
    (hv : Measurable v) : ∀ j : ℕ, Measurable fun a ↦ Function.update (f a) idx (v a) j := by
  intro j
  by_cases hj : j = idx
  · subst hj; simp only [Function.update_self]; exact hv
  · simp only [Function.update_of_ne hj]; exact hf j

/-- Joint measurability of `haarStepP`. -/
theorem measurable_haarStepP {Ω 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [MeasurableSpace Ω] {n : ℕ} (m : AccessMode) {L R : Ω → ℕ → Matrix.unitaryGroup (Fin n) 𝕜}
    (hL : ∀ j : ℕ, Measurable fun ω ↦ L ω j) (hR : ∀ j : ℕ, Measurable fun ω ↦ R ω j)
    (k : ℕ) {xt : Ω → Fin n → 𝕜} (hxt : Measurable xt) :
    Measurable fun ω ↦ haarStepP m (L ω) (R ω) k (xt ω) := by
  simp_rw [haarStepP_def]
  cases m
  · exact measurable_unitaryGroup_mulVec_pair
      (measurable_unitaryPrefixProdRight (fun j ω ↦ R ω j) fun j _ ↦ hR j) hxt
  · exact measurable_unitaryGroup_mulVec_pair
      (measurable_unitaryPrefixProdRight (fun j ω ↦ L ω j) fun j _ ↦ hL j) hxt

private lemma measurable_haarStepLR_Y {Ω 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [MeasurableSpace Ω] {n : ℕ} (m : AccessMode) {L R : Ω → ℕ → Matrix.unitaryGroup (Fin n) 𝕜}
    (hL : ∀ j : ℕ, Measurable fun ω ↦ L ω j) (hR : ∀ j : ℕ, Measurable fun ω ↦ R ω j)
    (k : ℕ) (hk : k < n) {xt gk : Ω → Fin n → 𝕜} (hxt : Measurable xt) (hgk : Measurable gk) :
    Measurable (fun ω ↦ haarStepL m (L ω) (R ω) k hk (xt ω) (gk ω)) ∧
      Measurable (fun ω ↦ haarStepR m (L ω) (R ω) k hk (xt ω) (gk ω)) ∧
      Measurable (fun ω ↦ haarStepY m (L ω) (R ω) k hk (xt ω) (gk ω)) := by
  have hp := measurable_haarStepP m hL hR k hxt
  have hLk : Measurable fun ω ↦ haarStepL m (L ω) (R ω) k hk (xt ω) (gk ω) := by
    simp_rw [haarStepL_def]
    cases m
    · exact (measurable_genHouseholderUnitary ⟨k, hk⟩).comp hgk
    · exact (measurable_genHouseholderUnitary ⟨k, hk⟩).comp hp
  have hRk : Measurable fun ω ↦ haarStepR m (L ω) (R ω) k hk (xt ω) (gk ω) := by
    simp_rw [haarStepR_def]
    cases m
    · exact (measurable_genHouseholderUnitary ⟨k, hk⟩).comp hp
    · exact (measurable_genHouseholderUnitary ⟨k, hk⟩).comp hgk
  have hy : Measurable fun ω ↦ haarStepY m (L ω) (R ω) k hk (xt ω) (gk ω) := by
    simp_rw [haarStepY_def]
    cases m
    · have hL' := measurable_update_nat hL k hLk
      have hprod := measurable_unitaryPrefixProdRight (fun j ω ↦ Function.update (L ω) k
        (haarStepL .direct (L ω) (R ω) k hk (xt ω) (gk ω)) j) (k := k + 1) fun j _ ↦ hL' j
      exact measurable_unitaryGroup_mulVec_pair
        (measurable_unitaryGroup_mul (continuous_inv.measurable.comp hprod) hRk) hp
    · have hR' := measurable_update_nat hR k hRk
      have hprod := measurable_unitaryPrefixProdRight (fun j ω ↦ Function.update (R ω) k
        (haarStepR .adjoint (L ω) (R ω) k hk (xt ω) (gk ω)) j) (k := k + 1) fun j _ ↦ hR' j
      exact measurable_unitaryGroup_mulVec_pair
        (measurable_unitaryGroup_mul (continuous_inv.measurable.comp hprod) hLk) hp
  exact ⟨hLk, hRk, hy⟩

/-- Joint measurability of `haarHDState` at every stage `k ≤ T`. -/
theorem measurable_haarHDState {Ω 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [MeasurableSpace Ω] {n T d : ℕ} (hT : T ≤ n) (mode : Fin T → AccessMode)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t)))
    (xInit : Ω → Fin (d + 1) → Fin n → 𝕜) (hxInit : Measurable xInit) :
    ∀ (k : ℕ) (hk : k ≤ T) (g : Ω → HaarStepVecs 𝕜 n k), Measurable g →
      Measurable (fun ω ↦ (haarHDState hT mode f (xInit ω) k hk (g ω)).x) ∧
        (∀ j : ℕ, Measurable fun ω ↦ (haarHDState hT mode f (xInit ω) k hk (g ω)).L j) ∧
        (∀ j : ℕ, Measurable fun ω ↦ (haarHDState hT mode f (xInit ω) k hk (g ω)).R j)
  | 0, _, g, _ => by
    refine ⟨measurable_pi_iff.mpr fun i ↦ ?_, fun _ ↦ measurable_const, fun _ ↦ measurable_const⟩
    by_cases hi : i.1 < d + 1
    · rw [show (fun ω ↦ (haarHDState hT mode f (xInit ω) 0 (Nat.zero_le T) (g ω)).x i) =
          fun ω ↦ xInit ω ⟨i.1, hi⟩ from funext fun ω ↦ by
        rw [haarHDState_zero]; dsimp only; split_ifs; rfl]
      exact (measurable_pi_apply ⟨i.1, hi⟩).comp hxInit
    · rw [show (fun ω ↦ (haarHDState hT mode f (xInit ω) 0 (Nat.zero_le T) (g ω)).x i) =
          fun _ ↦ 0 from funext fun ω ↦ by
        rw [haarHDState_zero]; dsimp only; split_ifs; rfl]
      exact measurable_const
  | k + 1, hk1, g, hg => by
    have hgPrev : Measurable fun ω (j : Fin k) ↦ g ω j.castSucc :=
      measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j.castSucc).comp hg
    obtain ⟨hx_ih, hL_ih, hR_ih⟩ := measurable_haarHDState hT mode f hf xInit hxInit k
      (Nat.le_of_succ_le hk1) (fun ω j ↦ g ω j.castSucc) hgPrev
    have hxt : Measurable fun ω ↦
        (haarHDState hT mode f (xInit ω) k (Nat.le_of_succ_le hk1) (fun j ↦ g ω j.castSucc)).x
          ⟨d + k, by omega⟩ := (measurable_pi_apply _).comp hx_ih
    have hgk : Measurable fun ω ↦ g ω (Fin.last k) := (measurable_pi_apply (Fin.last k)).comp hg
    obtain ⟨hLk, hRk, hy⟩ := measurable_haarStepLR_Y (mode ⟨k, hk1⟩) hL_ih hR_ih k
      (lt_of_lt_of_le hk1 hT) hxt hgk
    have hwin : Measurable fun ω (j : Fin (d + 1)) ↦
        (haarHDState hT mode f (xInit ω) k (Nat.le_of_succ_le hk1) (fun j ↦ g ω j.castSucc)).x
          ⟨d + k - j.1, by omega⟩ :=
      measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply _).comp hx_ih
    have hnext : Measurable fun ω ↦ f ⟨k, hk1⟩ _ _ := (hf ⟨k, hk1⟩).comp (hy.prodMk hwin)
    simp only [haarHDState_succ]
    exact ⟨measurable_update_fin hx_ih ⟨d + k + 1, by omega⟩ hnext,
      measurable_update_nat hL_ih k hLk, measurable_update_nat hR_ih k hRk⟩

/-- Joint measurability of `(xInit, g) ↦ hdHaarTrajectory hT mode f xInit g`. -/
theorem measurable_hdHaarTrajectory {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {n T d : ℕ} (hT : T ≤ n) (mode : Fin T → AccessMode)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t))) :
    Measurable fun p : (Fin (d + 1) → Fin n → 𝕜) × HaarStepVecs 𝕜 n T ↦
      hdHaarTrajectory hT mode f p.1 p.2 :=
  (measurable_haarHDState hT mode f hf Prod.fst measurable_fst T le_rfl Prod.snd measurable_snd).1

end Algorithm2

/-! ### Invariant representation (``) -/

section InvariantRepresentation

/-- Unitary matrix representation `(unitaryPrefixProdRight L k)⁻¹ * blockTailUnitary n k Q_sub *
unitaryPrefixProdRight R k` (``). -/
def haarRepMatrix {𝕜 : Type*} [RCLike 𝕜] (n k : ℕ)
    (L R : ℕ → Matrix.unitaryGroup (Fin n) 𝕜)
    (Q_sub : Matrix.unitaryGroup (Fin (n - k)) 𝕜) : Matrix.unitaryGroup (Fin n) 𝕜 :=
  (unitaryPrefixProdRight L k)⁻¹ * blockTailUnitary n k Q_sub * unitaryPrefixProdRight R k

/-- Definitional expansion of `haarRepMatrix`. -/
theorem haarRepMatrix_def {𝕜 : Type*} [RCLike 𝕜] (n k : ℕ)
    (L R : ℕ → Matrix.unitaryGroup (Fin n) 𝕜)
    (Q_sub : Matrix.unitaryGroup (Fin (n - k)) 𝕜) :
    haarRepMatrix n k L R Q_sub =
      (unitaryPrefixProdRight L k)⁻¹ * blockTailUnitary n k Q_sub *
        unitaryPrefixProdRight R k := (rfl)

/-- Algorithm 2 invariant representation `Q^{(k)}` (``) at stage `k ≤ T`. -/
def haarRep {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : T ≤ n) (mode : Fin T → AccessMode)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (k : ℕ) (hk : k ≤ T) (xInit : Fin (d + 1) → Fin n → 𝕜) (g : HaarStepVecs 𝕜 n k)
    (Q_sub : Matrix.unitaryGroup (Fin (n - k)) 𝕜) : Matrix.unitaryGroup (Fin n) 𝕜 :=
  let st := haarHDState hT mode f xInit k hk g
  haarRepMatrix n k st.L st.R Q_sub

/-- Definitional expansion of `haarRep`. -/
theorem haarRep_def {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : T ≤ n) (mode : Fin T → AccessMode)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (k : ℕ) (hk : k ≤ T) (xInit : Fin (d + 1) → Fin n → 𝕜) (g : HaarStepVecs 𝕜 n k)
    (Q_sub : Matrix.unitaryGroup (Fin (n - k)) 𝕜) :
    haarRep hT mode f k hk xInit g Q_sub =
      let st := haarHDState hT mode f xInit k hk g
      haarRepMatrix n k st.L st.R Q_sub := (rfl)

/-- One-step tail-block factorization updating `Q_{n-k}` from `Q_{n-k-1}` and `gk`. -/
def haarStepSub {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (m : AccessMode)
    (k : ℕ) (hk : k < n) (p gk : Fin n → 𝕜)
    (Q_sub' : Matrix.unitaryGroup (Fin (n - (k + 1))) 𝕜) : Matrix.unitaryGroup (Fin (n - k)) 𝕜 :=
  match m with
  | .direct =>
    (tailHouseholderUnitary hk (vecTail k gk))⁻¹ * tailBlockOneUnitary hk Q_sub' *
      tailHouseholderUnitary hk (vecTail k p)
  | .adjoint =>
    (tailHouseholderUnitary hk (vecTail k p))⁻¹ * tailBlockOneUnitary hk Q_sub' *
      tailHouseholderUnitary hk (vecTail k gk)

/-- Definitional expansion of `haarStepSub`. -/
theorem haarStepSub_def {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (m : AccessMode)
    (k : ℕ) (hk : k < n) (p gk : Fin n → 𝕜)
    (Q_sub' : Matrix.unitaryGroup (Fin (n - (k + 1))) 𝕜) :
    haarStepSub m k hk p gk Q_sub' = match m with
      | .direct => (tailHouseholderUnitary hk (vecTail k gk))⁻¹ * tailBlockOneUnitary hk Q_sub' *
          tailHouseholderUnitary hk (vecTail k p)
      | .adjoint => (tailHouseholderUnitary hk (vecTail k p))⁻¹ * tailBlockOneUnitary hk Q_sub' *
          tailHouseholderUnitary hk (vecTail k gk) := (rfl)

/-- Joint measurability of `haarRep`. -/
theorem measurable_haarRep {Ω 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [MeasurableSpace Ω] {n T d : ℕ} (hT : T ≤ n) (mode : Fin T → AccessMode)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t))) (k : ℕ) (hk : k ≤ T)
    {xInit : Ω → Fin (d + 1) → Fin n → 𝕜} (hxInit : Measurable xInit)
    {g : Ω → HaarStepVecs 𝕜 n k} (hg : Measurable g)
    {Q_sub : Ω → Matrix.unitaryGroup (Fin (n - k)) 𝕜} (hQ : Measurable Q_sub) :
    Measurable fun ω ↦ haarRep hT mode f k hk (xInit ω) (g ω) (Q_sub ω) := by
  have hst := measurable_haarHDState hT mode f hf xInit hxInit k hk g hg
  simp_rw [haarRep_def, haarRepMatrix_def]
  exact measurable_unitaryGroup_mul
    (measurable_unitaryGroup_mul
      (continuous_inv.measurable.comp (measurable_unitaryPrefixProdRight
        (fun j ω ↦ (haarHDState hT mode f (xInit ω) k hk (g ω)).L j) fun j _ ↦ hst.2.1 j))
      ((measurable_blockTailUnitary n k).comp hQ))
    (measurable_unitaryPrefixProdRight
      (fun j ω ↦ (haarHDState hT mode f (xInit ω) k hk (g ω)).R j) fun j _ ↦ hst.2.2 j)

/-- Base identity at `k = 0`: `haarRep 0 ... Q_sub = Q_sub`. -/
theorem haarRep_zero {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : T ≤ n)
    (mode : Fin T → AccessMode)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜) (g : HaarStepVecs 𝕜 n 0)
    (Q_sub : Matrix.unitaryGroup (Fin (n - 0)) 𝕜) :
    haarRep hT mode f 0 (Nat.zero_le T) xInit g Q_sub = Q_sub := by
  rw [haarRep_def, haarHDState_zero, haarRepMatrix_def]
  simp only [unitaryPrefixProdRight_zero, inv_one, one_mul, mul_one]
  apply Subtype.ext; ext i j
  rw [coe_blockTailUnitary, blockTailMatrix_apply_of_le 0 _ (Nat.zero_le i.1) (Nat.zero_le j.1)]
  rfl

/-- Algebraic step identity for `haarRep`: advancing from `k` to `k + 1` replaces `Q_sub` by
`haarStepSub` (``). -/
theorem haarRep_step {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : T ≤ n)
    (mode : Fin T → AccessMode)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (k : ℕ) (hk1 : k + 1 ≤ T) (xInit : Fin (d + 1) → Fin n → 𝕜)
    (g : HaarStepVecs 𝕜 n (k + 1)) (Q_sub' : Matrix.unitaryGroup (Fin (n - (k + 1))) 𝕜) :
    let gPrev : HaarStepVecs 𝕜 n k := fun j ↦ g j.castSucc
    let st := haarHDState hT mode f xInit k (Nat.le_of_succ_le hk1) gPrev
    let m := mode ⟨k, hk1⟩
    let hk_n : k < n := lt_of_lt_of_le hk1 hT
    let p := haarStepP m st.L st.R k (st.x ⟨d + k, by omega⟩)
    haarRep hT mode f (k + 1) hk1 xInit g Q_sub' =
      haarRep hT mode f k (Nat.le_of_succ_le hk1) xInit gPrev
        (haarStepSub m k hk_n p (g (Fin.last k)) Q_sub') := by
  dsimp only
  rw [haarRep_def, haarRep_def, haarHDState_succ, haarRepMatrix_def, haarRepMatrix_def]
  dsimp only
  set st := haarHDState hT mode f xInit k (Nat.le_of_succ_le hk1) (fun j ↦ g j.castSucc)
  set m := mode ⟨k, hk1⟩
  set hk_n : k < n := lt_of_lt_of_le hk1 hT
  set p := haarStepP m st.L st.R k (st.x ⟨d + k, by omega⟩)
  set gk := g (Fin.last k)
  set Lk := haarStepL m st.L st.R k hk_n (st.x ⟨d + k, by omega⟩) gk
  set Rk := haarStepR m st.L st.R k hk_n (st.x ⟨d + k, by omega⟩) gk
  rw [unitaryPrefixProdRight_update_self, unitaryPrefixProdRight_update_self, _root_.mul_inv_rev]
  have hbt : (blockTailUnitary (𝕜 := 𝕜) n k) (haarStepSub m k hk_n p gk Q_sub') =
      Lk⁻¹ * blockTailUnitary n (k + 1) Q_sub' * Rk := by
    cases hm : m <;> simp only [haarStepSub_def, map_mul, map_inv,
      blockTailUnitary_tailHouseholderUnitary ⟨k, hk_n⟩,
      blockTailUnitary_tailBlockOneUnitary hk_n Q_sub'] <;>
      simp only [Lk, Rk, p, haarStepL_def, haarStepR_def, hm]
  calc
    (unitaryPrefixProdRight st.L k)⁻¹ * Lk⁻¹ * blockTailUnitary n (k + 1) Q_sub' *
        (Rk * unitaryPrefixProdRight st.R k)
      = (unitaryPrefixProdRight st.L k)⁻¹ * (Lk⁻¹ * blockTailUnitary n (k + 1) Q_sub' * Rk) *
          unitaryPrefixProdRight st.R k := by simp only [mul_assoc]
    _ = (unitaryPrefixProdRight st.L k)⁻¹ *
          blockTailUnitary n k (haarStepSub m k hk_n p gk Q_sub') *
          unitaryPrefixProdRight st.R k := by rw [← hbt]

end InvariantRepresentation

end Papers.arxiv_2101_07464

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shima Sadat Mousavi, Somayeh Bahrami,
   Anastasios Kouvelas, "Synthesis of Output-Feedback Controllers for Mixed Traffic Systems in
   Presence of Disturbances and Uncertainties", arXiv:2107.13216v1,
   https://arxiv.org/abs/2107.13216. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Hautus

/-!
# Mixed Traffic LTI State-Space Model, Output Feedback, and PBH Spectral Criterion

This module formalizes the linearized time-invariant (LTI) dynamics of a mixed traffic platoon
consisting of one Connected and Automated Vehicle (CAV, index `0`) and `n - 1` heterogeneous
Human-Driven Vehicles (HDVs, indices `1, ..., n - 1`) on either a single-lane ring-road or a
single-lane open-road, together with disturbance inputs, performance outputs, dynamic
output-feedback controllers, and the Popov–Belevitch–Hautus (PBH) eigenvector test (`Property 1`):

1. **System parameters and road topology**: `RoadTopology` (`.ringRoad` or `.openRoad`),
   `MixedTrafficParams n` storing positive HDV car-following parameters
   `β_{i1}, β_{i2}, β_{i3} > 0`, and `PerfWeights` storing positive performance penalty weights
   `γ_s, γ_v, γ_u > 0`.
2. **State, input, and output matrices**: `2 × 2` blocks `cavDiagBlock` (`J₁`),
   `cavWrapBlock` (`J₂`), `hdvSubBlock` (`A_{i1}`), `hdvDiagBlock` (`A_{i2}`), assembled into
   `stateMatrix`, `inputMatrix`, `obsMatrix`, `cavObsMatrix`, `distMatrix`, `perfStateMatrix`,
   and `perfInputMatrix`, along with block row-action and column-action lemmas over commutative
   rings.
3. **Dynamic output-feedback controller and closed-loop interconnection**:
   `OutputFeedbackController`, `closedLoopA`, `closedLoopB`, and `closedLoopC`.
4. **PBH eigenvector characterization (`Property 1`)**: `IsControllableEigenvalue`,
   `IsObservableEigenvalue`, and their equivalences with `Matrix.IsControllable` and
   `Matrix.IsObservable` via `Matrix.isControllable_real_iff_pbh` and
   `Matrix.isObservable_real_iff_pbh`.

## Source correspondence

- `\label{beta}`, `\label{main}`, `\label{A}`, `\label{Ai}`, `\label{ringR}`, `\label{openR}`,
  `\label{main11}` (Section II-A): `RoadTopology`, `MixedTrafficParams`, `stateMatrix`,
  `inputMatrix`, `obsMatrix`, `cavObsMatrix`.
- `\label{cont}`, `\label{p}` (Section II-A, Property 1): `OutputFeedbackController`,
  `IsControllableEigenvalue`, `IsObservableEigenvalue`, `property1_controllable_iff`,
  `property1_observable_iff`.
- `\label{main1}`, `\label{z}`, `\label{cc}` (Section IV-A, IV-B): `distMatrix`, `PerfWeights`,
  `perfStateMatrix`, `perfInputMatrix`, `closedLoopA`, `closedLoopB`, `closedLoopC`.

## Formalization Notes

- In Section II-A (`IEEE_ITS.tex:312, 321`), the row dimension of `B` is written `ℝ^{n×1}` and
  `ℝ^{n×2}`; from `A ∈ ℝ^{2n×2n}` and `2 × 1` / `2 × 2` blocks `B₁, B₂` in `\label{A}`, `B` has `2n`
  rows (`(Fin n × Fin 2) × Fin (ctrlInputDim topo)`). Similarly, in `\label{cont}`
  (`IEEE_ITS.tex:352`), `C_k` multiplies `x_k ∈ ℝ^{2n}` in `B * C_k` and `D_z * C_k`, so `C_k` has
  `2n` columns rather than `2m`.
-/

@[expose] public section

namespace Papers.arxiv_2107_13216

open Matrix

/-! ### 1. Road Topologies and Mixed Traffic Parameters -/

/-- Single-lane road geometry for a mixed traffic platoon: closed circular ring-road or
open-ended road segment. -/
inductive RoadTopology : Type
  | ringRoad
  | openRoad
  deriving DecidableEq, Repr

/-- Car-following parameters `(β_{i1}, β_{i2}, β_{i3})` for a mixed traffic platoon of `n`
vehicles, where vehicle `0` is the CAV and vehicles `i` (`i.val ≠ 0`) are heterogeneous HDVs
with `β_{i1}, β_{i2}, β_{i3} > 0`. -/
@[ext]
structure MixedTrafficParams (n : ℕ) : Type where
  /-- Spacing sensitivity `β_{i1} = ∂H_i / ∂s_i > 0`. -/
  beta1 : Fin n → ℝ
  /-- Combined speed-and-relative-speed damping `β_{i2} = ∂H_i / ∂ṡ_i - ∂H_i / ∂v_i > 0`. -/
  beta2 : Fin n → ℝ
  /-- Relative-velocity sensitivity `β_{i3} = ∂H_i / ∂ṡ_i > 0`. -/
  beta3 : Fin n → ℝ
  /-- Strict positivity of `β_{i1}` for every HDV `i.val ≠ 0`. -/
  beta1_pos : ∀ i : Fin n, i.1 ≠ (0 : ℕ) → 0 < beta1 i
  /-- Strict positivity of `β_{i2}` for every HDV `i.val ≠ 0`. -/
  beta2_pos : ∀ i : Fin n, i.1 ≠ (0 : ℕ) → 0 < beta2 i
  /-- Strict positivity of `β_{i3}` for every HDV `i.val ≠ 0`. -/
  beta3_pos : ∀ i : Fin n, i.1 ≠ (0 : ℕ) → 0 < beta3 i

/-- Standard homogeneous HDV parameter profile (`β_{i1} = 1`, `β_{i2} = 2`, `β_{i3} = 1`),
confirming inhabitation of `MixedTrafficParams n` for all `n`. -/
def unitMixedTrafficParams (n : ℕ) : MixedTrafficParams n where
  beta1 _ := 1
  beta2 _ := 2
  beta3 _ := 1
  beta1_pos _ _ := zero_lt_one
  beta2_pos _ _ := zero_lt_two
  beta3_pos _ _ := zero_lt_one

@[simp] lemma unitMixedTrafficParams_beta1 (n : ℕ) (i : Fin n) :
    (unitMixedTrafficParams n).beta1 i = 1 := rfl
@[simp] lemma unitMixedTrafficParams_beta2 (n : ℕ) (i : Fin n) :
    (unitMixedTrafficParams n).beta2 i = 2 := rfl
@[simp] lemma unitMixedTrafficParams_beta3 (n : ℕ) (i : Fin n) :
    (unitMixedTrafficParams n).beta3 i = 1 := rfl

/-! ### 2. System Matrices `(A, B, C, B_d, C_z, D_z)` -/

/-- Upper-left `2 × 2` CAV state block `J₁ = [[0, -1], [0, 0]]`. -/
def cavDiagBlock : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦ if a = 0 ∧ b = 1 then -1 else 0

@[simp] lemma cavDiagBlock_apply (a b : Fin 2) :
    cavDiagBlock a b = if a = 0 ∧ b = 1 then -1 else 0 := rfl

/-- Upper-right `2 × 2` ring-closure coupling block `J₂`: `[[0, 1], [0, 0]]` on a ring-road and `0`
on an open-road. -/
def cavWrapBlock (topo : RoadTopology) : Matrix (Fin 2) (Fin 2) ℝ :=
  match topo with
  | .ringRoad => Matrix.of fun a b ↦ if a = 0 ∧ b = 1 then 1 else 0
  | .openRoad => 0

@[simp] lemma cavWrapBlock_ringRoad (a b : Fin 2) :
    cavWrapBlock .ringRoad a b = if a = 0 ∧ b = 1 then 1 else 0 := rfl

@[simp] lemma cavWrapBlock_openRoad : cavWrapBlock .openRoad = 0 := rfl

/-- Subdiagonal `2 × 2` HDV coupling block `A_{i1} = [[0, 1], [0, β_{i3}]]`. -/
def hdvSubBlock (b3 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦ if b = 1 then (if a = 0 then 1 else b3) else 0

@[simp] lemma hdvSubBlock_apply (b3 : ℝ) (a b : Fin 2) :
    hdvSubBlock b3 a b = if b = 1 then (if a = 0 then 1 else b3) else 0 := rfl

/-- Diagonal `2 × 2` HDV dynamics block `A_{i2} = [[0, -1], [β_{i1}, -β_{i2}]]`. -/
def hdvDiagBlock (b1 b2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦
    if a = 0 then (if b = 1 then -1 else 0) else (if b = 0 then b1 else -b2)

@[simp] lemma hdvDiagBlock_apply (b1 b2 : ℝ) (a b : Fin 2) :
    hdvDiagBlock b1 b2 a b =
      if a = 0 then (if b = 1 then -1 else 0) else (if b = 0 then b1 else -b2) := rfl

/-- `(i, j)`-th `2 × 2` block of the mixed-traffic state matrix `A` for `n` vehicles.
For `n ≥ 2`, row `0` has `J₁` at `(0, 0)` and `J₂` at `(0, n - 1)`, and row `i > 0` has `A_{i1}`
at `(i, i - 1)` and `A_{i2}` at `(i, i)`. For `n = 1`, `(0, 0)` receives `J₁ + J₂`. -/
def stateBlock (topo : RoadTopology) {n : ℕ} (p : MixedTrafficParams n) (i j : Fin n) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  if i.val = 0 then
    (if j.val = 0 then cavDiagBlock else 0) +
      (if j.val + 1 = n then cavWrapBlock topo else 0)
  else
    (if j.val + 1 = i.val then hdvSubBlock (p.beta3 i) else 0) +
      (if j = i then hdvDiagBlock (p.beta1 i) (p.beta2 i) else 0)

@[simp] lemma stateBlock_apply (topo : RoadTopology) {n : ℕ} (p : MixedTrafficParams n)
    (i j : Fin n) (a b : Fin 2) :
    stateBlock topo p i j a b =
      if i.val = 0 then
        ((if j.val = 0 then cavDiagBlock a b else 0) +
          (if j.val + 1 = n then cavWrapBlock topo a b else 0))
      else
        ((if j.val + 1 = i.val then hdvSubBlock (p.beta3 i) a b else 0) +
          (if j = i then hdvDiagBlock (p.beta1 i) (p.beta2 i) a b else 0)) := by
  unfold stateBlock
  split_ifs <;> simp

theorem stateBlock_def (topo : RoadTopology) {n : ℕ} (p : MixedTrafficParams n) (i j : Fin n) :
    stateBlock topo p i j =
      if i.val = 0 then
        (if j.val = 0 then cavDiagBlock else 0) +
          (if j.val + 1 = n then cavWrapBlock topo else 0)
      else
        (if j.val + 1 = i.val then hdvSubBlock (p.beta3 i) else 0) +
          (if j = i then hdvDiagBlock (p.beta1 i) (p.beta2 i) else 0) := rfl

/-- Full `2n × 2n` state matrix `A` of the linearized mixed-traffic system on index type
`Fin n × Fin 2`. -/
def stateMatrix (topo : RoadTopology) {n : ℕ} (p : MixedTrafficParams n) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
  Matrix.of fun ia jb ↦ stateBlock topo p ia.1 jb.1 ia.2 jb.2

@[simp] lemma stateMatrix_apply (topo : RoadTopology) {n : ℕ} (p : MixedTrafficParams n)
    (i j : Fin n) (a b : Fin 2) :
    stateMatrix topo p (i, a) (j, b) = stateBlock topo p i j a b := rfl

/-- Control input dimension: `1` scalar acceleration input on a ring-road, `2` inputs (velocity
and acceleration) on an open-road. -/
def ctrlInputDim (topo : RoadTopology) : ℕ :=
  match topo with
  | .ringRoad => 1
  | .openRoad => 2

/-- CAV `2 × ctrlInputDim` input block `B₁`: `[0, 1]ᵀ` on a ring-road and `I₂` on an open-road. -/
def cavInputBlock : (topo : RoadTopology) → Matrix (Fin 2) (Fin (ctrlInputDim topo)) ℝ
  | .ringRoad => Matrix.of fun a _ ↦ if a = 1 then 1 else 0
  | .openRoad => Matrix.of fun a b ↦ if a.val = b.val then 1 else 0

@[simp] lemma ctrlInputDim_ringRoad : ctrlInputDim .ringRoad = 1 := rfl
@[simp] lemma ctrlInputDim_openRoad : ctrlInputDim .openRoad = 2 := rfl

lemma cavInputBlock_ringRoad_apply (a : Fin 2) (c : Fin (ctrlInputDim .ringRoad)) :
    cavInputBlock .ringRoad a c = if a = 1 then 1 else 0 := rfl

lemma cavInputBlock_openRoad_apply (a : Fin 2) (c : Fin (ctrlInputDim .openRoad)) :
    cavInputBlock .openRoad a c = if a.val = c.val then 1 else 0 := rfl

@[simp] lemma cavInputBlock_apply (topo : RoadTopology) (a : Fin 2) (c : Fin (ctrlInputDim topo)) :
    cavInputBlock topo a c = match topo with
      | .ringRoad => if a = 1 then 1 else 0
      | .openRoad => if a.val = c.val then 1 else 0 := by
  cases topo <;> rfl

/-- Full `2n × ctrlInputDim` input matrix `B` with `B₁` in the CAV row block and `0` in all HDV
row blocks. -/
def inputMatrix (topo : RoadTopology) (n : ℕ) :
    Matrix (Fin n × Fin 2) (Fin (ctrlInputDim topo)) ℝ :=
  Matrix.of fun ia c ↦ if ia.1.val = 0 then cavInputBlock topo ia.2 c else 0

@[simp] lemma inputMatrix_apply (topo : RoadTopology) (n : ℕ) (i : Fin n) (a : Fin 2)
    (c : Fin (ctrlInputDim topo)) :
    inputMatrix topo n (i, a) c = if i.val = 0 then cavInputBlock topo a c else 0 := rfl

/-- Observation matrix `C : Matrix (Fin m × Fin 2) (Fin n × Fin 2) ℝ` measuring the full state
`(s̄_{j_k}, v̄_{j_k})` of vehicles indexed by `measured : Fin m → Fin n`. -/
def obsMatrix {n m : ℕ} (measured : Fin m → Fin n) :
    Matrix (Fin m × Fin 2) (Fin n × Fin 2) ℝ :=
  Matrix.of fun ka jb ↦ if jb.1 = measured ka.1 ∧ jb.2 = ka.2 then 1 else 0

@[simp] lemma obsMatrix_apply {n m : ℕ} (measured : Fin m → Fin n)
    (k : Fin m) (a : Fin 2) (j : Fin n) (b : Fin 2) :
    obsMatrix measured (k, a) (j, b) = if j = measured k ∧ b = a then 1 else 0 := rfl

/-- Minimal observation matrix `C_cav = [e₁ e₂]ᵀ` measuring only the single CAV's own spacing
and velocity errors `(s̄₁, v̄₁)`. -/
def cavObsMatrix (n : ℕ) [NeZero n] : Matrix (Fin 1 × Fin 2) (Fin n × Fin 2) ℝ :=
  obsMatrix (fun _ : Fin 1 ↦ (0 : Fin n))

lemma cavObsMatrix_def (n : ℕ) [NeZero n] :
    cavObsMatrix n = obsMatrix (fun _ : Fin 1 ↦ (0 : Fin n)) := rfl

@[simp] lemma cavObsMatrix_apply (n : ℕ) [NeZero n]
    (k : Fin 1) (a : Fin 2) (j : Fin n) (b : Fin 2) :
    cavObsMatrix n (k, a) (j, b) = if j = 0 ∧ b = a then 1 else 0 := rfl

/-- Acceleration disturbance input matrix `B_d : Matrix (Fin n × Fin 2) (Fin n) ℝ` injecting
scalar disturbance `d_i` into `v̄̇_i` for each vehicle `i`. -/
def distMatrix (n : ℕ) : Matrix (Fin n × Fin 2) (Fin n) ℝ :=
  Matrix.of fun ia j ↦ if ia.1 = j ∧ ia.2 = 1 then 1 else 0

@[simp] lemma distMatrix_apply (n : ℕ) (i j : Fin n) (a : Fin 2) :
    distMatrix n (i, a) j = if i = j ∧ a = 1 then 1 else 0 := rfl

/-- Positive penalty weights `(γ_s, γ_v, γ_u)` defining the $H_\infty$ performance output `z(t)`. -/
@[ext]
structure PerfWeights (topo : RoadTopology) : Type where
  /-- Spacing error penalty `γ_s > 0`. -/
  gammaS : ℝ
  /-- Velocity deviation penalty `γ_v > 0`. -/
  gammaV : ℝ
  /-- Control input penalties `γ_{u_c} > 0`. -/
  gammaU : Fin (ctrlInputDim topo) → ℝ
  /-- Strict positivity of `γ_s`. -/
  gammaS_pos : 0 < gammaS
  /-- Strict positivity of `γ_v`. -/
  gammaV_pos : 0 < gammaV
  /-- Strict positivity of `γ_u`. -/
  gammaU_pos : ∀ c, 0 < gammaU c

/-- Standard unit performance weights `γ_s = 1`, `γ_v = 1`, `γ_u = 1`. -/
def unitPerfWeights (topo : RoadTopology) : PerfWeights topo where
  gammaS := 1
  gammaV := 1
  gammaU _ := 1
  gammaS_pos := zero_lt_one
  gammaV_pos := zero_lt_one
  gammaU_pos _ := zero_lt_one

@[simp] lemma unitPerfWeights_gammaS (topo : RoadTopology) :
    (unitPerfWeights topo).gammaS = 1 := rfl
@[simp] lemma unitPerfWeights_gammaV (topo : RoadTopology) :
    (unitPerfWeights topo).gammaV = 1 := rfl
@[simp] lemma unitPerfWeights_gammaU (topo : RoadTopology) (c : Fin (ctrlInputDim topo)) :
    (unitPerfWeights topo).gammaU c = 1 := rfl

/-- Performance state output matrix `C_z = [T^{1/2}; 0]` with `T^{1/2} = diag(γ_s, γ_v, ...)`. -/
def perfStateMatrix (topo : RoadTopology) (n : ℕ) (w : PerfWeights topo) :
    Matrix ((Fin n × Fin 2) ⊕ Fin (ctrlInputDim topo)) (Fin n × Fin 2) ℝ :=
  fromRows (diagonal fun ia ↦ if ia.2 = 0 then w.gammaS else w.gammaV) 0

@[simp] lemma perfStateMatrix_inl (topo : RoadTopology) (n : ℕ) (w : PerfWeights topo)
    (ia jb : Fin n × Fin 2) :
    perfStateMatrix topo n w (Sum.inl ia) jb =
      if ia = jb then (if ia.2 = 0 then w.gammaS else w.gammaV) else 0 := by
  simp [perfStateMatrix, diagonal_apply]

@[simp] lemma perfStateMatrix_inr (topo : RoadTopology) (n : ℕ) (w : PerfWeights topo)
    (c : Fin (ctrlInputDim topo)) (jb : Fin n × Fin 2) :
    perfStateMatrix topo n w (Sum.inr c) jb = 0 := rfl

/-- Performance control output matrix `D_z = [0; Q^{1/2}]` with `Q^{1/2} = diag(γ_u)`. -/
def perfInputMatrix (topo : RoadTopology) (n : ℕ) (w : PerfWeights topo) :
    Matrix ((Fin n × Fin 2) ⊕ Fin (ctrlInputDim topo)) (Fin (ctrlInputDim topo)) ℝ :=
  fromRows 0 (diagonal w.gammaU)

@[simp] lemma perfInputMatrix_inl (topo : RoadTopology) (n : ℕ) (w : PerfWeights topo)
    (ia : Fin n × Fin 2) (c : Fin (ctrlInputDim topo)) :
    perfInputMatrix topo n w (Sum.inl ia) c = 0 := rfl

@[simp] lemma perfInputMatrix_inr (topo : RoadTopology) (n : ℕ) (w : PerfWeights topo)
    (c₁ c₂ : Fin (ctrlInputDim topo)) :
    perfInputMatrix topo n w (Sum.inr c₁) c₂ = if c₁ = c₂ then w.gammaU c₁ else 0 := by
  simp [perfInputMatrix, diagonal_apply]

/-! ### 3. Block-Action Lemmas Over Arbitrary Commutative Rings -/

section RingActions

variable {R : Type*} [CommRing R]

private lemma sum_prod_fin_two {n : ℕ} (f : Fin n × Fin 2 → R) :
    (∑ ia : Fin n × Fin 2, f ia) = ∑ i : Fin n, (f (i, 0) + f (i, 1)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Fin.sum_univ_two _

private lemma sum_fin_ite_eq {n : ℕ} (j₀ : Fin n) (f : Fin n → R) :
    (∑ j : Fin n, if j = j₀ then f j else 0) = f j₀ := by
  simp

private lemma sum_fin_ite_val_eq {n : ℕ} (k : ℕ) (hk : k < n) (f : Fin n → R) :
    (∑ j : Fin n, if j.val = k then f j else 0) = f ⟨k, hk⟩ := by
  simpa using (Finset.sum_eq_single (⟨k, hk⟩ : Fin n)
    (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hj)
    (fun h ↦ absurd (Finset.mem_univ _) h))

/-- Action of the complexified/scalar-extended observation matrix `obsMatrix measured` on a vector
`v : (Fin n × Fin 2) → R`: `(C *ᵥ v) (k, a) = v (measured k, a)`. -/
theorem obsMatrix_map_mulVec {n m : ℕ} (f : ℝ →+* R) (measured : Fin m → Fin n)
    (v : Fin n × Fin 2 → R) (k : Fin m) (a : Fin 2) :
    (((obsMatrix measured).map f) *ᵥ v) (k, a) = v (measured k, a) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ x : Fin n,
      (∑ y : Fin 2, f (obsMatrix measured (k, a) (x, y)) * v (x, y)) =
        if x = measured k then v (x, a) else 0 := by
    intro x
    by_cases hx : x = measured k
    · subst hx
      fin_cases a <;> simp [obsMatrix_apply]
    · simp [obsMatrix_apply, hx]
  rw [Finset.sum_congr rfl fun x _ ↦ h1 x]
  simp

private lemma stateBlock_row_zero {n : ℕ} (hn : 2 ≤ n) (topo : RoadTopology)
    (p : MixedTrafficParams n) (j : Fin n) :
    stateBlock topo p ⟨0, by omega⟩ j =
      (if j.val = 0 then cavDiagBlock else 0) +
        (if j.val = n - 1 then cavWrapBlock topo else 0) := by
  have hj_iff : (j.val + 1 = n) ↔ (j.val = n - 1) := by omega
  simp [stateBlock, hj_iff]

private lemma stateBlock_row_pos {n : ℕ} (topo : RoadTopology) (p : MixedTrafficParams n)
    {i : Fin n} (hi : 0 < i.val) (j : Fin n) :
    stateBlock topo p i j =
      (if j.val = i.val - 1 then hdvSubBlock (p.beta3 i) else 0) +
        (if j = i then hdvDiagBlock (p.beta1 i) (p.beta2 i) else 0) := by
  have hi0 : i.val ≠ 0 := by omega
  have hj_iff : (j.val + 1 = i.val) ↔ (j.val = i.val - 1) := by omega
  simp [stateBlock, hi0, hj_iff]

/-- Action of the scalar-extended state matrix `stateMatrix topo p` on a vector `v` at the CAV
row block `i = 0` (`n ≥ 2`). -/
theorem stateMatrix_map_mulVec_zero {n : ℕ} (hn : 2 ≤ n) (f : ℝ →+* R)
    (topo : RoadTopology) (p : MixedTrafficParams n) (v : Fin n × Fin 2 → R) (a : Fin 2) :
    (((stateMatrix topo p).map f) *ᵥ v) (⟨0, by omega⟩, a) =
      (((cavDiagBlock.map f) *ᵥ (fun b ↦ v (⟨0, by omega⟩, b))) a +
        (((cavWrapBlock topo).map f) *ᵥ (fun b ↦ v (⟨n - 1, by omega⟩, b))) a) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [sum_prod_fin_two]
  have hterm (j : Fin n) (b : Fin 2) :
      f (stateMatrix topo p (⟨0, by omega⟩, a) (j, b)) * v (j, b) =
        (if j.val = 0 then f (cavDiagBlock a b) * v (j, b) else 0) +
        (if j.val = n - 1 then f (cavWrapBlock topo a b) * v (j, b) else 0) := by
    rw [stateMatrix_apply, stateBlock_row_zero hn]
    simp only [Matrix.add_apply, map_add, add_mul]
    congr 1 <;> split_ifs <;> simp
  simp only [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [sum_fin_ite_val_eq 0 (by omega), sum_fin_ite_val_eq 0 (by omega),
    sum_fin_ite_val_eq (n - 1) (by omega), sum_fin_ite_val_eq (n - 1) (by omega),
    Fin.sum_univ_two, Fin.sum_univ_two]
  ring

/-- Action of the scalar-extended state matrix `stateMatrix topo p` on a vector `v` at an HDV row
block `i` (`0 < i.val`). -/
theorem stateMatrix_map_mulVec_pos {n : ℕ} (f : ℝ →+* R) (topo : RoadTopology)
    (p : MixedTrafficParams n) (v : Fin n × Fin 2 → R) {i : Fin n} (hi : 0 < i.val) (a : Fin 2) :
    (((stateMatrix topo p).map f) *ᵥ v) (i, a) =
      ((((hdvSubBlock (p.beta3 i)).map f) *ᵥ (fun b ↦ v (⟨i.val - 1, by omega⟩, b))) a +
        (((hdvDiagBlock (p.beta1 i) (p.beta2 i)).map f) *ᵥ (fun b ↦ v (i, b))) a) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [sum_prod_fin_two]
  have hterm (j : Fin n) (b : Fin 2) :
      f (stateMatrix topo p (i, a) (j, b)) * v (j, b) =
        (if j.val = i.val - 1 then f (hdvSubBlock (p.beta3 i) a b) * v (j, b) else 0) +
        (if j = i then f (hdvDiagBlock (p.beta1 i) (p.beta2 i) a b) * v (j, b) else 0) := by
    rw [stateMatrix_apply, stateBlock_row_pos topo p hi j]
    simp only [Matrix.add_apply, map_add, add_mul]
    congr 1 <;> split_ifs <;> simp
  simp only [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [sum_fin_ite_val_eq (i.val - 1) (by omega), sum_fin_ite_val_eq (i.val - 1) (by omega),
    sum_fin_ite_eq i, sum_fin_ite_eq i, Fin.sum_univ_two, Fin.sum_univ_two]
  ring

/-- Left eigenvector action `((stateMatrix topo p)ᵀ.map f) *ᵥ ρ` at column block `j = 0` (`n ≥ 2`).
-/
theorem transpose_stateMatrix_map_mulVec_zero {n : ℕ} (hn : 2 ≤ n) (f : ℝ →+* R)
    (topo : RoadTopology) (p : MixedTrafficParams n) (ρ : Fin n × Fin 2 → R) (b : Fin 2) :
    (((stateMatrix topo p)ᵀ.map f) *ᵥ ρ) (⟨0, by omega⟩, b) =
      (((cavDiagBlockᵀ.map f) *ᵥ (fun a ↦ ρ (⟨0, by omega⟩, a))) b +
        (((hdvSubBlock (p.beta3 ⟨1, by omega⟩))ᵀ.map f) *ᵥ (fun a ↦ ρ (⟨1, by omega⟩, a))) b) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply]
  rw [sum_prod_fin_two]
  have hterm (i : Fin n) (a : Fin 2) :
      f (stateMatrix topo p (i, a) (⟨0, by omega⟩, b)) * ρ (i, a) =
        (if i.val = 0 then f (cavDiagBlock a b) * ρ (i, a) else 0) +
        (if i.val = 1 then f (hdvSubBlock (p.beta3 ⟨1, by omega⟩) a b) * ρ (i, a) else 0) := by
    rw [stateMatrix_apply]
    by_cases h0 : i.val = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
      have hne01 : (0 : ℕ) ≠ 1 := by decide
      have hnew : ((⟨0, by omega⟩ : Fin n).val ≠ n - 1) := by simp; omega
      rw [hi0, stateBlock_row_zero hn]
      simp [hnew, hne01]
    · rw [stateBlock_row_pos topo p (by omega)]
      have hne : (⟨0, by omega⟩ : Fin n) ≠ i := fun h ↦ h0 (congrArg Fin.val h).symm
      by_cases h1 : i.val = 1
      · have hi1 : i = ⟨1, by omega⟩ := Fin.ext h1
        rw [hi1] at hne ⊢
        simp [hne]
      · have h01 : ((⟨0, by omega⟩ : Fin n).val ≠ i.val - 1) := by simp; omega
        simp [h0, h1, h01, hne]
  simp only [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [sum_fin_ite_val_eq 0 (by omega), sum_fin_ite_val_eq 0 (by omega),
    sum_fin_ite_val_eq 1 (by omega), sum_fin_ite_val_eq 1 (by omega),
    Fin.sum_univ_two, Fin.sum_univ_two]
  ring

/-- Left eigenvector action `((stateMatrix topo p)ᵀ.map f) *ᵥ ρ` at an interior column block
`0 < j.val` and `j.val + 1 < n`. -/
theorem transpose_stateMatrix_map_mulVec_mid {n : ℕ} (f : ℝ →+* R) (topo : RoadTopology)
    (p : MixedTrafficParams n) (ρ : Fin n × Fin 2 → R) {j : Fin n}
    (hj0 : 0 < j.val) (hjn : j.val + 1 < n) (b : Fin 2) :
    (((stateMatrix topo p)ᵀ.map f) *ᵥ ρ) (j, b) =
      ((((hdvDiagBlock (p.beta1 j) (p.beta2 j))ᵀ.map f) *ᵥ (fun a ↦ ρ (j, a))) b +
        (((hdvSubBlock (p.beta3 ⟨j.val + 1, hjn⟩))ᵀ.map f) *ᵥ
          (fun a ↦ ρ (⟨j.val + 1, hjn⟩, a))) b) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply]
  rw [sum_prod_fin_two]
  have hterm (i : Fin n) (a : Fin 2) :
      f (stateMatrix topo p (i, a) (j, b)) * ρ (i, a) =
        (if i = j then f (hdvDiagBlock (p.beta1 j) (p.beta2 j) a b) * ρ (i, a) else 0) +
        (if i.val = j.val + 1 then
          f (hdvSubBlock (p.beta3 ⟨j.val + 1, hjn⟩) a b) * ρ (i, a) else 0) := by
    rw [stateMatrix_apply]
    by_cases h0 : i.val = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
      have hne0 : j.val ≠ 0 := by omega
      have hneW : j.val ≠ n - 1 := by omega
      have hneij : (⟨0, by omega⟩ : Fin n) ≠ j := fun h ↦ hne0 (congrArg Fin.val h).symm
      rw [hi0, stateBlock_row_zero (by omega)]
      simp [hne0, hneW, hneij]
    · rw [stateBlock_row_pos topo p (by omega)]
      by_cases hij : i = j
      · subst hij
        have hneS : i.val ≠ i.val - 1 := by omega
        simp [hneS]
      · by_cases hi1 : i.val = j.val + 1
        · have hi1' : i = ⟨j.val + 1, hjn⟩ := Fin.ext hi1
          have hjne : j ≠ i := fun h ↦ hij h.symm
          have hjne' : j ≠ ⟨j.val + 1, hjn⟩ := by rwa [← hi1']
          have hS : j.val = (⟨j.val + 1, hjn⟩ : Fin n).val - 1 := by simp
          rw [hi1']
          have h1 : ((if j.val = (⟨j.val + 1, hjn⟩ : Fin n).val - 1 then
              hdvSubBlock (p.beta3 ⟨j.val + 1, hjn⟩) else 0) +
              if j = ⟨j.val + 1, hjn⟩ then
                hdvDiagBlock (p.beta1 ⟨j.val + 1, hjn⟩) (p.beta2 ⟨j.val + 1, hjn⟩)
              else 0) = hdvSubBlock (p.beta3 ⟨j.val + 1, hjn⟩) := by
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hS h),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hjne'), add_zero]
          have h2 : (if (⟨j.val + 1, hjn⟩ : Fin n) = j then
              f (hdvDiagBlock (p.beta1 j) (p.beta2 j) a b) * ρ (⟨j.val + 1, hjn⟩, a)
              else 0) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ absurd h.symm hjne'
          have h3 : (if (⟨j.val + 1, hjn⟩ : Fin n).val = j.val + 1 then
              f (hdvSubBlock (p.beta3 ⟨j.val + 1, hjn⟩) a b) * ρ (⟨j.val + 1, hjn⟩, a)
              else 0) =
              f (hdvSubBlock (p.beta3 ⟨j.val + 1, hjn⟩) a b) * ρ (⟨j.val + 1, hjn⟩, a) :=
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h
          rw [h1, h2, h3, zero_add]
        · have hneS : j.val ≠ i.val - 1 := by omega
          have hjne : j ≠ i := fun h ↦ hij h.symm
          simp [hneS, hjne, hij, hi1]
  simp only [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [sum_fin_ite_eq j, sum_fin_ite_eq j,
    sum_fin_ite_val_eq (j.val + 1) hjn, sum_fin_ite_val_eq (j.val + 1) hjn,
    Fin.sum_univ_two, Fin.sum_univ_two]
  ring

/-- Left eigenvector action `((stateMatrix topo p)ᵀ.map f) *ᵥ ρ` at the last column block
`j = n - 1` (`n ≥ 2`). -/
theorem transpose_stateMatrix_map_mulVec_last {n : ℕ} (hn : 2 ≤ n) (f : ℝ →+* R)
    (topo : RoadTopology) (p : MixedTrafficParams n) (ρ : Fin n × Fin 2 → R) (b : Fin 2) :
    (((stateMatrix topo p)ᵀ.map f) *ᵥ ρ) (⟨n - 1, by omega⟩, b) =
      ((((cavWrapBlock topo)ᵀ.map f) *ᵥ (fun a ↦ ρ (⟨0, by omega⟩, a))) b +
        (((hdvDiagBlock (p.beta1 ⟨n - 1, by omega⟩) (p.beta2 ⟨n - 1, by omega⟩))ᵀ.map f) *ᵥ
          (fun a ↦ ρ (⟨n - 1, by omega⟩, a))) b) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply]
  rw [sum_prod_fin_two]
  have hterm (i : Fin n) (a : Fin 2) :
      f (stateMatrix topo p (i, a) (⟨n - 1, by omega⟩, b)) * ρ (i, a) =
        (if i.val = 0 then f (cavWrapBlock topo a b) * ρ (i, a) else 0) +
        (if i.val = n - 1 then
          f (hdvDiagBlock (p.beta1 ⟨n - 1, by omega⟩)
            (p.beta2 ⟨n - 1, by omega⟩) a b) * ρ (i, a) else 0) := by
    rw [stateMatrix_apply]
    by_cases h0 : i.val = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
      have hne0 : (⟨n - 1, by omega⟩ : Fin n).val ≠ 0 := by simp; omega
      have hne_last : (⟨0, by omega⟩ : Fin n).val ≠ n - 1 := by simp; omega
      rw [hi0, stateBlock_row_zero hn]
      simp [hne0, hne_last]
    · rw [stateBlock_row_pos topo p (by omega)]
      by_cases h1 : i.val = n - 1
      · have hi1 : i = ⟨n - 1, by omega⟩ := Fin.ext h1
        have hneS : (⟨n - 1, by omega⟩ : Fin n).val ≠ (⟨n - 1, by omega⟩ : Fin n).val - 1 := by
          simp; omega
        have h0' : (⟨n - 1, by omega⟩ : Fin n).val ≠ 0 := by simp; omega
        rw [hi1]
        simp [hneS, h0']
      · have hneS : (⟨n - 1, by omega⟩ : Fin n).val ≠ i.val - 1 := by simp; omega
        have hnei : (⟨n - 1, by omega⟩ : Fin n) ≠ i := fun h ↦ h1 (congrArg Fin.val h).symm
        simp [hneS, hnei, h0, h1]
  simp only [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [sum_fin_ite_val_eq 0 (by omega), sum_fin_ite_val_eq 0 (by omega),
    sum_fin_ite_val_eq (n - 1) (by omega), sum_fin_ite_val_eq (n - 1) (by omega),
    Fin.sum_univ_two, Fin.sum_univ_two]
  ring

end RingActions

/-! ### 4. Dynamic Output-Feedback Controller and PBH Spectral Criterion (`Property 1`) -/

universe u v w

/-- Full-order dynamic output-feedback controller `(A_k, B_k, C_k)` with dynamics
`ẋ_k = A_k x_k + B_k y`, `u = C_k x_k`. -/
@[ext]
structure OutputFeedbackController (stateIdx : Type u) (measIdx : Type v) (ctrlIdx : Type w) :
    Type (max u v w) where
  /-- Controller state matrix `A_k`. -/
  Ak : Matrix stateIdx stateIdx ℝ
  /-- Controller input (observer) matrix `B_k`. -/
  Bk : Matrix stateIdx measIdx ℝ
  /-- Controller output (feedback) matrix `C_k`. -/
  Ck : Matrix ctrlIdx stateIdx ℝ

/-- Closed-loop state matrix `A_cl = [[A, B C_k], [B_k C, A_k]]` of the plant `(A, B, C)`
interconnected with controller `K = (A_k, B_k, C_k)`. -/
def closedLoopA {stateIdx measIdx ctrlIdx : Type*}
    [Fintype measIdx] [Fintype ctrlIdx]
    (A : Matrix stateIdx stateIdx ℝ) (B : Matrix stateIdx ctrlIdx ℝ) (C : Matrix measIdx stateIdx ℝ)
    (K : OutputFeedbackController stateIdx measIdx ctrlIdx) :
    Matrix (stateIdx ⊕ stateIdx) (stateIdx ⊕ stateIdx) ℝ :=
  fromBlocks A (B * K.Ck) (K.Bk * C) K.Ak

lemma closedLoopA_def {stateIdx measIdx ctrlIdx : Type*}
    [Fintype measIdx] [Fintype ctrlIdx]
    (A : Matrix stateIdx stateIdx ℝ) (B : Matrix stateIdx ctrlIdx ℝ) (C : Matrix measIdx stateIdx ℝ)
    (K : OutputFeedbackController stateIdx measIdx ctrlIdx) :
    closedLoopA A B C K = fromBlocks A (B * K.Ck) (K.Bk * C) K.Ak := rfl

/-- Closed-loop disturbance input matrix `B_cl = [B_d; 0]`. -/
def closedLoopB {stateIdx distIdx : Type*}
    (B_d : Matrix stateIdx distIdx ℝ) :
    Matrix (stateIdx ⊕ stateIdx) distIdx ℝ :=
  fromRows B_d 0

lemma closedLoopB_def {stateIdx distIdx : Type*}
    (B_d : Matrix stateIdx distIdx ℝ) :
    closedLoopB B_d = fromRows B_d 0 := rfl

/-- Closed-loop performance output matrix `C_cl = [C_z, D_z C_k]`. -/
def closedLoopC {stateIdx ctrlIdx perfIdx : Type*} [Fintype ctrlIdx]
    (C_z : Matrix perfIdx stateIdx ℝ) (D_z : Matrix perfIdx ctrlIdx ℝ)
    (Ck : Matrix ctrlIdx stateIdx ℝ) :
    Matrix perfIdx (stateIdx ⊕ stateIdx) ℝ :=
  fromCols C_z (D_z * Ck)

lemma closedLoopC_def {stateIdx ctrlIdx perfIdx : Type*} [Fintype ctrlIdx]
    (C_z : Matrix perfIdx stateIdx ℝ) (D_z : Matrix perfIdx ctrlIdx ℝ)
    (Ck : Matrix ctrlIdx stateIdx ℝ) :
    closedLoopC C_z D_z Ck = fromCols C_z (D_z * Ck) := rfl

/-- **PBH mode controllability predicate** (`Property 1`, left-eigenvector test): complex mode
`lam : ℂ` is controllable for `(A, B)` if no nonzero left eigenvector `ρ` of `A` satisfies
`ρᵀ B = 0`. -/
def IsControllableEigenvalue {ι m : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (B : Matrix ι m ℝ) (lam : ℂ) : Prop :=
  ∀ ρ : ι → ℂ, ρ ≠ 0 →
    (Aᵀ.map (algebraMap ℝ ℂ)) *ᵥ ρ = lam • ρ → (Bᵀ.map (algebraMap ℝ ℂ)) *ᵥ ρ ≠ 0

/-- **PBH mode observability predicate** (`Property 1`, right-eigenvector test): complex mode
`lam : ℂ` is observable for `(A, C)` if no nonzero right eigenvector `ρ` of `A` satisfies
`C ρ = 0`. -/
def IsObservableEigenvalue {ι p : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (C : Matrix p ι ℝ) (lam : ℂ) : Prop :=
  ∀ ρ : ι → ℂ, ρ ≠ 0 →
    (A.map (algebraMap ℝ ℂ)) *ᵥ ρ = lam • ρ → (C.map (algebraMap ℝ ℂ)) *ᵥ ρ ≠ 0

/-- **Property 1 (Controllability)** (`\label{p}`): A real LTI pair `(A, B)` is controllable in
the canonical Kalman sense (`Matrix.IsControllable A B`) if and only if every `lam : ℂ` satisfies
the PBH left-eigenvector test `IsControllableEigenvalue A B lam`. -/
theorem property1_controllable_iff {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]
    (A : Matrix ι ι ℝ) (B : Matrix ι m ℝ) :
    Matrix.IsControllable A B ↔ ∀ lam : ℂ, IsControllableEigenvalue A B lam :=
  Matrix.isControllable_real_iff_pbh

/-- **Property 1 (Observability)** (`\label{p}`): A real LTI pair `(A, C)` is observable in the
canonical Kalman sense (`Matrix.IsObservable A C`) if and only if every `lam : ℂ` satisfies the PBH
right-eigenvector test `IsObservableEigenvalue A C lam`. -/
theorem property1_observable_iff {ι p : Type*} [Fintype ι] [DecidableEq ι] [Finite p]
    (A : Matrix ι ι ℝ) (C : Matrix p ι ℝ) :
    Matrix.IsObservable A C ↔ ∀ lam : ℂ, IsObservableEigenvalue A C lam := by
  have : Fintype p := Fintype.ofFinite p
  exact Matrix.isObservable_real_iff_pbh

end Papers.arxiv_2107_13216

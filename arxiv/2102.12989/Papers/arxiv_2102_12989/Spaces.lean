module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyang Wu, He Wang, Jie Lu, "Distributed
   Optimization with Coupling Constraints", arXiv:2102.12989, https://arxiv.org/abs/2102.12989.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Euclidean Product Carriers, Coordinate Order, and Lifted Projections

Defines the finite-dimensional `ℓ₂` Euclidean spaces, coordinatewise inequality/maximum operations,
canonical projections/embeddings between `YSpace`, `XSpace`, and `TSpace`, and the stacking
operator `(1_n ⊗ I_{\tilde{m}+\tilde{p}})^T` for Wu, Wang, and Lu (`arXiv:2102.12989`).

## Main declarations

- `Papers.«arxiv-2102.12989».coordLE`, `Papers.«arxiv-2102.12989».coordLT`,
  `Papers.«arxiv-2102.12989».coordMax`, `Papers.«arxiv-2102.12989».onesVec`.
- `Papers.«arxiv-2102.12989».XSpace`, `Papers.«arxiv-2102.12989».TSpace`,
  `Papers.«arxiv-2102.12989».LocalY`, `Papers.«arxiv-2102.12989».YSpace`,
  `Papers.«arxiv-2102.12989».LocalU`, `Papers.«arxiv-2102.12989».USpace`,
  `Papers.«arxiv-2102.12989».qExtraDim`, `Papers.«arxiv-2102.12989».LocalQ`,
  `Papers.«arxiv-2102.12989».QSpace`, `Papers.«arxiv-2102.12989».sparseEqDim`,
  `Papers.«arxiv-2102.12989».VSeqSpace`.
- `Papers.«arxiv-2102.12989».yToX`, `Papers.«arxiv-2102.12989».yToT`,
  `Papers.«arxiv-2102.12989».mkY`, `Papers.«arxiv-2102.12989».kronOnesT`.
- `Papers.«arxiv-2102.12989».LocalQ.le`, `Papers.«arxiv-2102.12989».QSpace.le`,
  `Papers.«arxiv-2102.12989».QSpace.max`, `Papers.«arxiv-2102.12989».QSpace.ones`.

## Source correspondence

- Notation (`nonseparable_JL08_arxiv.tex:130-133`): `coordLE`, `coordLT`, `coordMax`, `onesVec`.
- Decision/dual variable spaces (`nonseparable_JL08_arxiv.tex:228-262,490-499`):
  `XSpace`, `TSpace`, `LocalY`, `YSpace`, `LocalU`, `USpace`, `LocalQ`, `QSpace`, `VSeqSpace`,
  `yToX`, `yToT`, `mkY`, `kronOnesT`.

## Formalization notes

None.
-/

public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2102_12989

/-! ### 1. Componentwise Order on `EuclideanSpace ℝ (Fin p)` -/

section CoordOrder

/-- Componentwise inequality `u ≤ v` on `EuclideanSpace ℝ (Fin p)`. -/
def coordLE {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ ℓ : Fin p, u.ofLp ℓ ≤ v.ofLp ℓ

/-- Componentwise strict inequality `u < v` on `EuclideanSpace ℝ (Fin p)`. -/
def coordLT {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ ℓ : Fin p, u.ofLp ℓ < v.ofLp ℓ

/-- Componentwise maximum on `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def coordMax {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun ℓ : Fin p ↦ max (u.ofLp ℓ) (v.ofLp ℓ))

/-- All-ones vector `1_p` in `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def onesVec (p : ℕ) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun _ : Fin p ↦ (1 : ℝ))

theorem coordLE_def {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) :
    coordLE u v = ∀ ℓ : Fin p, u.ofLp ℓ ≤ v.ofLp ℓ := by
  rw [coordLE]

@[simp, grind =]
theorem coordLE_iff {p : ℕ} {u v : EuclideanSpace ℝ (Fin p)} :
    coordLE u v ↔ ∀ ℓ : Fin p, u.ofLp ℓ ≤ v.ofLp ℓ := by
  rw [coordLE]

theorem coordLT_def {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) :
    coordLT u v = ∀ ℓ : Fin p, u.ofLp ℓ < v.ofLp ℓ := by
  rw [coordLT]

@[simp, grind =]
theorem coordLT_iff {p : ℕ} {u v : EuclideanSpace ℝ (Fin p)} :
    coordLT u v ↔ ∀ ℓ : Fin p, u.ofLp ℓ < v.ofLp ℓ := by
  rw [coordLT]

theorem coordMax_def {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) :
    coordMax u v = WithLp.toLp 2 (fun ℓ : Fin p ↦ max (u.ofLp ℓ) (v.ofLp ℓ)) := by
  rw [coordMax]

@[simp, grind =]
theorem coordMax_apply {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) (ℓ : Fin p) :
    (coordMax u v).ofLp ℓ = max (u.ofLp ℓ) (v.ofLp ℓ) := by
  rw [coordMax]

theorem onesVec_def (p : ℕ) :
    onesVec p = WithLp.toLp 2 (fun _ : Fin p ↦ (1 : ℝ)) := by
  rw [onesVec]

@[simp, grind =]
theorem onesVec_apply (p : ℕ) (ℓ : Fin p) : (onesVec p).ofLp ℓ = 1 := by
  rw [onesVec]

theorem coordLE.le_of_coordLT {p : ℕ} {u v : EuclideanSpace ℝ (Fin p)} (h : coordLT u v) :
    coordLE u v :=
  fun ℓ ↦ (coordLT_iff.1 h ℓ).le

theorem coordLE_refl {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) : coordLE u u :=
  coordLE_iff.2 fun _ ↦ le_rfl

theorem coordLE_trans {p : ℕ} {u v w : EuclideanSpace ℝ (Fin p)}
    (h1 : coordLE u v) (h2 : coordLE v w) : coordLE u w :=
  coordLE_iff.2 fun ℓ ↦ (coordLE_iff.1 h1 ℓ).trans (coordLE_iff.1 h2 ℓ)

theorem coordLE_add {p : ℕ} {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin p)}
    (h1 : coordLE u₁ v₁) (h2 : coordLE u₂ v₂) : coordLE (u₁ + u₂) (v₁ + v₂) :=
  coordLE_iff.2 fun ℓ ↦ add_le_add (coordLE_iff.1 h1 ℓ) (coordLE_iff.1 h2 ℓ)

theorem coordLE_smul {p : ℕ} {c : ℝ} (hc : 0 ≤ c) {u v : EuclideanSpace ℝ (Fin p)}
    (h : coordLE u v) : coordLE (c • u) (c • v) :=
  coordLE_iff.2 fun ℓ ↦ mul_le_mul_of_nonneg_left (coordLE_iff.1 h ℓ) hc

theorem inner_nonneg_of_coordLE {p : ℕ} {u v : EuclideanSpace ℝ (Fin p)}
    (hu : coordLE 0 u) (hv : coordLE 0 v) : 0 ≤ ⟪u, v⟫_ℝ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg ?_ ?_
  · simpa using coordLE_iff.1 hv ℓ
  · simpa using coordLE_iff.1 hu ℓ

theorem inner_le_inner_of_coordLE_left {p : ℕ} {w u v : EuclideanSpace ℝ (Fin p)}
    (hw : coordLE 0 w) (huv : coordLE u v) : ⟪w, u⟫_ℝ ≤ ⟪w, v⟫_ℝ := by
  rw [← sub_nonneg, ← inner_sub_right]
  refine inner_nonneg_of_coordLE hw (coordLE_iff.2 fun ℓ ↦ ?_)
  simpa [sub_nonneg] using coordLE_iff.1 huv ℓ

theorem coordLE_norm_smul_ones {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) :
    coordLE u (‖u‖ • onesVec p) :=
  coordLE_iff.2 fun ℓ ↦ by
    simp only [PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one]
    have hcomp : |u.ofLp ℓ| ≤ ‖u‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u ℓ
    exact (le_abs_self _).trans hcomp

theorem inner_onesVec_eq_sum {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) :
    ⟪onesVec p, u⟫_ℝ = ∑ ℓ : Fin p, u.ofLp ℓ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp

end CoordOrder

/-! ### 2. Stacked Euclidean Carriers -/

section Spaces

/-- Product decision space `∏_{i ∈ V} ℝ^{d_i}` equipped with the `ℓ₂` inner product. -/
abbrev XSpace (V : Type*) (d : V → ℕ) :=
  PiLp 2 (fun i : V ↦ EuclideanSpace ℝ (Fin (d i)))

/-- Auxiliary-variable space `∏_{i ∈ V} ℝ^{\tilde{p}}` equipped with the `ℓ₂` inner product. -/
abbrev TSpace (V : Type*) (pTilde : ℕ) :=
  PiLp 2 (fun _ : V ↦ EuclideanSpace ℝ (Fin pTilde))

/-- Local lifted agent space `ℝ^{d_i} × ℝ^{\tilde{p}}` with the `ℓ₂` inner product. -/
abbrev LocalY (di pTilde : ℕ) :=
  WithLp 2 (EuclideanSpace ℝ (Fin di) × EuclideanSpace ℝ (Fin pTilde))

/-- Global lifted decision space `∏_{i ∈ V} (ℝ^{d_i} × ℝ^{\tilde{p}})` (`ℝ^N`). -/
abbrev YSpace (V : Type*) (d : V → ℕ) (pTilde : ℕ) :=
  PiLp 2 (fun i : V ↦ LocalY (d i) pTilde)

/-- Local equality dual copy space `ℝ^{\tilde{m}} × ℝ^{\tilde{p}}` with `ℓ₂` inner product. -/
abbrev LocalU (mTilde pTilde : ℕ) :=
  WithLp 2 (EuclideanSpace ℝ (Fin mTilde) × EuclideanSpace ℝ (Fin pTilde))

/-- Global equality dual copy space `∏_{i ∈ V} (ℝ^{\tilde{m}} × ℝ^{\tilde{p}})`. -/
abbrev USpace (V : Type*) (mTilde pTilde : ℕ) :=
  PiLp 2 (fun _ : V ↦ LocalU mTilde pTilde)

/-- Local sparse-inequality dimension `p_i` if `i ∈ V_in` and `0` otherwise. -/
@[expose] def qExtraDim {V : Type*} (V_in : Finset V) (pS : V → ℕ) [DecidablePred (· ∈ V_in)]
    (i : V) : ℕ :=
  if i ∈ V_in then pS i else 0

@[simp]
theorem qExtraDim_of_mem {V : Type*} {V_in : Finset V} {pS : V → ℕ} [DecidablePred (· ∈ V_in)]
    {i : V} (hi : i ∈ V_in) : qExtraDim V_in pS i = pS i := by
  simp [qExtraDim, hi]

@[simp]
theorem qExtraDim_of_notMem {V : Type*} {V_in : Finset V} {pS : V → ℕ} [DecidablePred (· ∈ V_in)]
    {i : V} (hi : i ∉ V_in) : qExtraDim V_in pS i = 0 := by
  simp [qExtraDim, hi]

/-- Local virtual-queue space `ℝ^{\tilde{p}} × ℝ^{qExtraDim i}`. -/
abbrev LocalQ {V : Type*} (V_in : Finset V) (pTilde : ℕ) (pS : V → ℕ)
    [DecidablePred (· ∈ V_in)] (i : V) :=
  WithLp 2 (EuclideanSpace ℝ (Fin pTilde) × EuclideanSpace ℝ (Fin (qExtraDim V_in pS i)))

/-- Global virtual-queue space `∏_{i ∈ V} LocalQ i`. -/
abbrev QSpace (V : Type*) (V_in : Finset V) (pTilde : ℕ) (pS : V → ℕ)
    [DecidablePred (· ∈ V_in)] :=
  PiLp 2 (fun i : V ↦ LocalQ V_in pTilde pS i)

/-- Local sparse-equality residual dimension `m_i` (`0` if `i ∉ V_eq`). -/
@[expose] def sparseEqDim {V : Type*} (V_eq : Finset V) (mS : V → ℕ) [DecidablePred (· ∈ V_eq)]
    (i : V) : ℕ :=
  if i ∈ V_eq then mS i else 0

@[simp]
theorem sparseEqDim_of_mem {V : Type*} {V_eq : Finset V} {mS : V → ℕ} [DecidablePred (· ∈ V_eq)]
    {i : V} (hi : i ∈ V_eq) : sparseEqDim V_eq mS i = mS i := by
  simp [sparseEqDim, hi]

@[simp]
theorem sparseEqDim_of_notMem {V : Type*} {V_eq : Finset V} {mS : V → ℕ} [DecidablePred (· ∈ V_eq)]
    {i : V} (hi : i ∉ V_eq) : sparseEqDim V_eq mS i = 0 := by
  simp [sparseEqDim, hi]

/-- Global sparse-equality multiplier space `∏_{i ∈ V} ℝ^{sparseEqDim i}`. -/
abbrev VSeqSpace (V : Type*) (V_eq : Finset V) (mS : V → ℕ)
    [DecidablePred (· ∈ V_eq)] :=
  PiLp 2 (fun i : V ↦ EuclideanSpace ℝ (Fin (sparseEqDim V_eq mS i)))

end Spaces

/-! ### 3. Projections and Embeddings on `YSpace` and `USpace` -/

section YMaps

variable {V : Type*} {d : V → ℕ} {pTilde : ℕ}

/-- Continuous linear projection extracting `x : XSpace V d` from `y : YSpace V d pTilde`. -/
noncomputable def yToX : YSpace V d pTilde →L[ℝ] XSpace V d where
  toFun y := WithLp.toLp 2 (fun i ↦ (y i).fst)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

/-- Continuous linear projection extracting `t : TSpace V pTilde` from `y : YSpace V d pTilde`. -/
noncomputable def yToT : YSpace V d pTilde →L[ℝ] TSpace V pTilde where
  toFun y := WithLp.toLp 2 (fun i ↦ (y i).snd)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

/-- Continuous linear pairing combining `(x, t)` into `y : YSpace V d pTilde`. -/
noncomputable def mkY : XSpace V d × TSpace V pTilde →L[ℝ] YSpace V d pTilde where
  toFun p := WithLp.toLp 2 (fun i ↦ WithLp.toLp 2 (p.1 i, p.2 i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

@[simp, grind =]
theorem yToX_apply (y : YSpace V d pTilde) (i : V) :
    yToX y i = (y i).fst := by
  rw [yToX]; rfl

@[simp, grind =]
theorem yToT_apply (y : YSpace V d pTilde) (i : V) :
    yToT y i = (y i).snd := by
  rw [yToT]; rfl

@[simp, grind =]
theorem mkY_apply (x : XSpace V d) (t : TSpace V pTilde) (i : V) :
    mkY (x, t) i = WithLp.toLp 2 (x i, t i) := by
  rw [mkY]; rfl

@[simp, grind =]
theorem yToX_mkY (x : XSpace V d) (t : TSpace V pTilde) :
    yToX (mkY (x, t)) = x := by
  ext i; simp

@[simp, grind =]
theorem yToT_mkY (x : XSpace V d) (t : TSpace V pTilde) :
    yToT (mkY (x, t)) = t := by
  ext i; simp

@[simp, grind =]
theorem mkY_yToX_yToT (y : YSpace V d pTilde) :
    mkY (yToX y, yToT y) = y := by
  ext i
  exact WithLp.ofLp_injective 2 (Prod.ext (by simp [WithLp.ofLp_fst]) (by simp [WithLp.ofLp_snd]))

theorem ySpace_norm_sq [Fintype V] (y : YSpace V d pTilde) :
    ‖y‖ ^ 2 = ‖yToX y‖ ^ 2 + ‖yToT y‖ ^ 2 := by
  have hL : ‖y‖ ^ 2 = ∑ i : V, ‖y i‖ ^ 2 := PiLp.norm_sq_eq_of_L2 (x := y)
  have hX : ‖yToX y‖ ^ 2 = ∑ i : V, ‖yToX y i‖ ^ 2 := PiLp.norm_sq_eq_of_L2 (x := yToX y)
  have hT : ‖yToT y‖ ^ 2 = ∑ i : V, ‖yToT y i‖ ^ 2 := PiLp.norm_sq_eq_of_L2 (x := yToT y)
  rw [hL, hX, hT, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa using WithLp.prod_norm_sq_eq_of_L2 (y i)

theorem ySpace_inner_eq [Fintype V] (y y' : YSpace V d pTilde) :
    ⟪y, y'⟫_ℝ = ⟪yToX y, yToX y'⟫_ℝ + ⟪yToT y, yToT y'⟫_ℝ := by
  have hL : ⟪y, y'⟫_ℝ = ∑ i : V, ⟪y i, y' i⟫_ℝ := PiLp.inner_apply y y'
  have hX : ⟪yToX y, yToX y'⟫_ℝ = ∑ i : V, ⟪yToX y i, yToX y' i⟫_ℝ :=
    PiLp.inner_apply (yToX y) (yToX y')
  have hT : ⟪yToT y, yToT y'⟫_ℝ = ∑ i : V, ⟪yToT y i, yToT y' i⟫_ℝ :=
    PiLp.inner_apply (yToT y) (yToT y')
  rw [hL, hX, hT, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [WithLp.ofLp_fst, WithLp.ofLp_snd]

theorem yToX_adjoint_apply [Fintype V] (x : XSpace V d) :
    (yToX (V := V) (d := d) (pTilde := pTilde)).adjoint x = mkY (x, (0 : TSpace V pTilde)) := by
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ySpace_inner_eq, yToX_mkY, yToT_mkY,
    inner_zero_left, add_zero]

end YMaps

/-- Operator `(1_n ⊗ I_{\tilde{m}+\tilde{p}})^T : USpace →L[ℝ] LocalU` sending `w ↦ ∑_{i ∈ V} w_i`.
-/
noncomputable def kronOnesT (V : Type*) [Fintype V] (mTilde pTilde : ℕ) :
    USpace V mTilde pTilde →L[ℝ] LocalU mTilde pTilde where
  toFun w := ∑ i : V, w i
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp [Finset.smul_sum]
  cont := by fun_prop

@[simp, grind =]
theorem kronOnesT_apply (V : Type*) [Fintype V] (mTilde pTilde : ℕ)
    (w : USpace V mTilde pTilde) : kronOnesT V mTilde pTilde w = ∑ i : V, w i := by
  rw [kronOnesT]; rfl

theorem kronOnesT_adjoint_apply (V : Type*) [Fintype V] (mTilde pTilde : ℕ)
    (u : LocalU mTilde pTilde) :
    (kronOnesT V mTilde pTilde).adjoint u = WithLp.toLp 2 (fun _ : V ↦ u) := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, kronOnesT_apply, inner_sum]

/-! ### 4. Coordinatewise Order and Operations on `QSpace` -/

/-- All-ones vector `1` in `QSpace`. -/
noncomputable def QSpace.ones (V : Type*) (V_in : Finset V) (pTilde : ℕ)
    (pS : V → ℕ) [DecidablePred (· ∈ V_in)] : QSpace V V_in pTilde pS :=
  WithLp.toLp 2 (fun i : V ↦ WithLp.toLp 2 (onesVec pTilde, onesVec (qExtraDim V_in pS i)))

@[simp, grind =]
theorem QSpace.ones_apply {V : Type*} (V_in : Finset V) (pTilde : ℕ)
    (pS : V → ℕ) [DecidablePred (· ∈ V_in)] (i : V) :
    QSpace.ones V V_in pTilde pS i =
      WithLp.toLp 2 (onesVec pTilde, onesVec (qExtraDim V_in pS i)) := by
  rw [QSpace.ones]

section QSpaceOps

variable {V : Type*} {V_in : Finset V} {pTilde : ℕ} {pS : V → ℕ}
  [DecidablePred (· ∈ V_in)]

/-- Componentwise `q₁ ≤ q₂` in `LocalQ i`. -/
def LocalQ.le {i : V} (q₁ q₂ : LocalQ V_in pTilde pS i) : Prop :=
  coordLE q₁.fst q₂.fst ∧ coordLE q₁.snd q₂.snd

/-- Componentwise strict `q₁ < q₂` in `LocalQ i`. -/
def LocalQ.lt {i : V} (q₁ q₂ : LocalQ V_in pTilde pS i) : Prop :=
  coordLT q₁.fst q₂.fst ∧ coordLT q₁.snd q₂.snd

/-- Componentwise `q₁ ≤ q₂` in `QSpace`. -/
def QSpace.le (q₁ q₂ : QSpace V V_in pTilde pS) : Prop :=
  ∀ i : V, LocalQ.le (q₁ i) (q₂ i)

/-- Componentwise strict `q₁ < q₂` in `QSpace`. -/
def QSpace.lt (q₁ q₂ : QSpace V V_in pTilde pS) : Prop :=
  ∀ i : V, LocalQ.lt (q₁ i) (q₂ i)

/-- Componentwise maximum `max q₁ q₂` in `QSpace`. -/
noncomputable def QSpace.max (q₁ q₂ : QSpace V V_in pTilde pS) :
    QSpace V V_in pTilde pS :=
  WithLp.toLp 2 (fun i : V ↦ WithLp.toLp 2 (coordMax (q₁ i).fst (q₂ i).fst,
    coordMax (q₁ i).snd (q₂ i).snd))

@[simp, grind =]
theorem LocalQ.le_iff {i : V} {q₁ q₂ : LocalQ V_in pTilde pS i} :
    LocalQ.le q₁ q₂ ↔ coordLE q₁.fst q₂.fst ∧ coordLE q₁.snd q₂.snd := by
  rw [LocalQ.le]

@[simp, grind =]
theorem LocalQ.lt_iff {i : V} {q₁ q₂ : LocalQ V_in pTilde pS i} :
    LocalQ.lt q₁ q₂ ↔ coordLT q₁.fst q₂.fst ∧ coordLT q₁.snd q₂.snd := by
  rw [LocalQ.lt]

@[simp, grind =]
theorem QSpace.le_iff {q₁ q₂ : QSpace V V_in pTilde pS} :
    QSpace.le q₁ q₂ ↔ ∀ i : V, coordLE (q₁ i).fst (q₂ i).fst ∧ coordLE (q₁ i).snd (q₂ i).snd := by
  simp [QSpace.le]

@[simp, grind =]
theorem QSpace.lt_iff {q₁ q₂ : QSpace V V_in pTilde pS} :
    QSpace.lt q₁ q₂ ↔ ∀ i : V, coordLT (q₁ i).fst (q₂ i).fst ∧ coordLT (q₁ i).snd (q₂ i).snd := by
  simp [QSpace.lt]

@[simp, grind =]
theorem QSpace.max_apply (q₁ q₂ : QSpace V V_in pTilde pS) (i : V) :
    QSpace.max q₁ q₂ i = WithLp.toLp 2 (coordMax (q₁ i).fst (q₂ i).fst,
      coordMax (q₁ i).snd (q₂ i).snd) := by
  rw [QSpace.max]

theorem QSpace.le_of_lt {q₁ q₂ : QSpace V V_in pTilde pS} (h : QSpace.lt q₁ q₂) :
    QSpace.le q₁ q₂ :=
  QSpace.le_iff.2 fun i ↦
    ⟨coordLE_iff.2 fun ℓ ↦ ((QSpace.lt_iff.1 h i).1 ℓ).le,
      coordLE_iff.2 fun ℓ ↦ ((QSpace.lt_iff.1 h i).2 ℓ).le⟩

theorem QSpace.le_refl (q : QSpace V V_in pTilde pS) : QSpace.le q q :=
  QSpace.le_iff.2 fun _ ↦ ⟨coordLE_refl _, coordLE_refl _⟩

theorem QSpace.le_trans {q₁ q₂ q₃ : QSpace V V_in pTilde pS}
    (h1 : QSpace.le q₁ q₂) (h2 : QSpace.le q₂ q₃) : QSpace.le q₁ q₃ :=
  QSpace.le_iff.2 fun i ↦
    ⟨coordLE_trans (QSpace.le_iff.1 h1 i).1 (QSpace.le_iff.1 h2 i).1,
      coordLE_trans (QSpace.le_iff.1 h1 i).2 (QSpace.le_iff.1 h2 i).2⟩

theorem QSpace.le_add {a₁ b₁ a₂ b₂ : QSpace V V_in pTilde pS}
    (h1 : QSpace.le a₁ b₁) (h2 : QSpace.le a₂ b₂) : QSpace.le (a₁ + a₂) (b₁ + b₂) :=
  QSpace.le_iff.2 fun i ↦
    ⟨by simpa using coordLE_add (QSpace.le_iff.1 h1 i).1 (QSpace.le_iff.1 h2 i).1,
      by simpa using coordLE_add (QSpace.le_iff.1 h1 i).2 (QSpace.le_iff.1 h2 i).2⟩

theorem QSpace.le_smul {c : ℝ} (hc : 0 ≤ c) {q₁ q₂ : QSpace V V_in pTilde pS}
    (h : QSpace.le q₁ q₂) : QSpace.le (c • q₁) (c • q₂) :=
  QSpace.le_iff.2 fun i ↦
    ⟨by simpa using coordLE_smul hc (QSpace.le_iff.1 h i).1,
      by simpa using coordLE_smul hc (QSpace.le_iff.1 h i).2⟩

theorem QSpace.inner_nonneg_of_le [Fintype V] {q₁ q₂ : QSpace V V_in pTilde pS}
    (hq₁ : QSpace.le 0 q₁) (hq₂ : QSpace.le 0 q₂) : 0 ≤ ⟪q₁, q₂⟫_ℝ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.ofLp_snd]
  exact add_nonneg
    (inner_nonneg_of_coordLE (by simpa using (QSpace.le_iff.1 hq₁ i).1)
      (by simpa using (QSpace.le_iff.1 hq₂ i).1))
    (inner_nonneg_of_coordLE (by simpa using (QSpace.le_iff.1 hq₁ i).2)
      (by simpa using (QSpace.le_iff.1 hq₂ i).2))

theorem QSpace.inner_le_inner_of_le_right [Fintype V] {w q₁ q₂ : QSpace V V_in pTilde pS}
    (hw : QSpace.le 0 w) (hq : QSpace.le q₁ q₂) : ⟪w, q₁⟫_ℝ ≤ ⟪w, q₂⟫_ℝ := by
  rw [← sub_nonneg, ← inner_sub_right]
  refine QSpace.inner_nonneg_of_le hw (QSpace.le_iff.2 fun i ↦ ?_)
  refine ⟨coordLE_iff.2 fun ℓ ↦ ?_, coordLE_iff.2 fun ℓ ↦ ?_⟩
  · simpa [sub_nonneg] using coordLE_iff.1 (QSpace.le_iff.1 hq i).1 ℓ
  · simpa [sub_nonneg] using coordLE_iff.1 (QSpace.le_iff.1 hq i).2 ℓ

theorem QSpace.le_norm_smul_ones [Fintype V] (q : QSpace V V_in pTilde pS) :
    QSpace.le q (‖q‖ • QSpace.ones V V_in pTilde pS) :=
  QSpace.le_iff.2 fun i ↦ by
    have hnorm_i : ‖q i‖ ≤ ‖q‖ := PiLp.norm_apply_le q i
    have h1 : ‖(q i).fst‖ ≤ ‖q i‖ := by
      have hle : ‖(q i).fst‖ ^ 2 ≤ ‖q i‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2 (q i)]
        linarith [sq_nonneg ‖(q i).snd‖]
      exact le_of_sq_le_sq hle (norm_nonneg _)
    have h2 : ‖(q i).snd‖ ≤ ‖q i‖ := by
      have hle : ‖(q i).snd‖ ^ 2 ≤ ‖q i‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2 (q i)]
        linarith [sq_nonneg ‖(q i).fst‖]
      exact le_of_sq_le_sq hle (norm_nonneg _)
    refine ⟨coordLE_iff.2 fun ℓ ↦ ?_, coordLE_iff.2 fun ℓ ↦ ?_⟩
    · have hcomp : |(q i).fst.ofLp ℓ| ≤ ‖(q i).fst‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (q i).fst ℓ
      simpa using (le_abs_self _).trans (hcomp.trans (h1.trans hnorm_i))
    · have hcomp : |(q i).snd.ofLp ℓ| ≤ ‖(q i).snd‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (q i).snd ℓ
      simpa using (le_abs_self _).trans (hcomp.trans (h2.trans hnorm_i))

end QSpaceOps

end Papers.arxiv_2102_12989

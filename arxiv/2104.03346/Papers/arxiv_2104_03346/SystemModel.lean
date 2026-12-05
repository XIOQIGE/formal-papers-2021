module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongfang Xu, Vahid Jamali, Xianghao Yu,
   Derrick Wing Kwan Ng, Robert Schober, "Optimal Resource Allocation Design for Large
   IRS-Assisted SWIPT Systems: A Scalable Optimization Framework", arXiv:2104.03346 (v1),
   https://arxiv.org/abs/2104.03346. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# System, Channel, and Pre-selection Model (`arXiv:2104.03346v1`, Sections II–III-B)

Core mathematical definitions and API lemmas for Sections II–III-B of *Optimal Resource Allocation
Design for Large IRS-Assisted SWIPT Systems: A Scalable Optimization Framework*
(`arXiv:2104.03346v1`):

- **Non-linear energy harvesting model** (`Large_IRS_SWIPT.tex:179-185`, Eqs. (4)–(5)):
  `EhCircuit`, `EhCircuit.zeroOffset`, `EhCircuit.logistic`, `EhCircuit.harvestedPower`,
  `EhCircuit.thresholdConst`, zero-input/zero-output response, monotonicity, and `C2 ↔ Ĉ2`.
- **TT and physics-based IRS channel models** (`Large_IRS_SWIPT.tex:190-226`, Eqs. (6)–(9),
  Remark 1): `extChannel`, `effectiveChannel`, `effectiveChannel_extChannel_eq`,
  `physicsReflectedChannel`, `physicsDirectChannel`, `physicsReflectedChannel_single_scatterer`,
  and `effectiveChannel_single_scatterer_elementwise`.
- **Transmission mode pre-selection criteria** (`Large_IRS_SWIPT.tex:269-303`, Eqs. (10)–(13)):
  `preselectCrit1`, `preselectCrit2IR`, `preselectCrit2ER`, `preselectCrit2`,
  `weightedChannelGainIR`, `weightedChannelGainER`, `preselectCrit3`, and inclusion lemmas.
- **Hermitian outer products and quadratic forms**: `outerProd`, `quadForm`,
  `trace_outer_mul_eq_quadForm`, `isHermitian_outerProd`, `posSemidef_outerProd`,
  `trace_outerProd_re`, `quadForm_outerProd_re`, `quadForm_self_re_nonneg`, and
  `trace_re_nonneg_of_posSemidef`.
-/

public section

namespace Papers.arxiv_2104_03346

open scoped BigOperators ComplexConjugate ComplexOrder Matrix

/-! ## Section II-B: Non-linear Energy Harvesting Model -/

/-- Circuit parameters `(a_j, ϱ_j, c_j)` of the logistic non-linear energy harvesting (EH) model
in Section II-B, Eqs. (4)–(5) of `arXiv:2104.03346v1`. -/
@[ext]
structure EhCircuit where
  /-- Maximum harvested power parameter `a_j`. -/
  maxPower : ℝ
  /-- Logistic slope parameter `ϱ_j`. -/
  sensitivity : ℝ
  /-- Logistic shift parameter `c_j`. -/
  shift : ℝ

namespace EhCircuit

/-- Zero-input normalization constant `Ξ_j = 1 / (1 + exp(ϱ_j c_j))` in Eq. (4). -/
noncomputable def zeroOffset (e : EhCircuit) : ℝ :=
  1 / (1 + Real.exp (e.sensitivity * e.shift))

lemma zeroOffset_def (e : EhCircuit) :
    e.zeroOffset = 1 / (1 + Real.exp (e.sensitivity * e.shift)) := by rfl

/-- Logistic EH response `Λ_j(P) = a_j / (1 + exp(-ϱ_j (P - c_j)))` in Eq. (5). -/
noncomputable def logistic (e : EhCircuit) (p : ℝ) : ℝ :=
  e.maxPower / (1 + Real.exp (-e.sensitivity * (p - e.shift)))

lemma logistic_def (e : EhCircuit) (p : ℝ) :
    e.logistic p = e.maxPower / (1 + Real.exp (-e.sensitivity * (p - e.shift))) := by rfl

/-- Harvested power `Υ_j^{EH}(P) = (Λ_j(P) - a_j Ξ_j) / (1 - Ξ_j)` in Eq. (4). -/
noncomputable def harvestedPower (e : EhCircuit) (p : ℝ) : ℝ :=
  (e.logistic p - e.maxPower * e.zeroOffset) / (1 - e.zeroOffset)

lemma harvestedPower_def (e : EhCircuit) (p : ℝ) :
    e.harvestedPower p = (e.logistic p - e.maxPower * e.zeroOffset) / (1 - e.zeroOffset) := by rfl

/-- Transformed EH threshold constant
`C_{req_j} = (a_j / (E_{req_j} (1 - Ξ_j) + a_j Ξ_j) - 1) exp(-ϱ_j c_j)` in Eq. (26). -/
noncomputable def thresholdConst (e : EhCircuit) (eReq : ℝ) : ℝ :=
  (e.maxPower / (eReq * (1 - e.zeroOffset) + e.maxPower * e.zeroOffset) - 1) *
    Real.exp (-e.sensitivity * e.shift)

lemma thresholdConst_def (e : EhCircuit) (eReq : ℝ) :
    e.thresholdConst eReq =
      (e.maxPower / (eReq * (1 - e.zeroOffset) + e.maxPower * e.zeroOffset) - 1) *
        Real.exp (-e.sensitivity * e.shift) := by rfl

/-- `0 < Ξ_j` for all circuit parameters. -/
theorem zeroOffset_pos (e : EhCircuit) : 0 < e.zeroOffset := by
  rw [zeroOffset_def]
  positivity

/-- `Ξ_j < 1` for all circuit parameters. -/
theorem zeroOffset_lt_one (e : EhCircuit) : e.zeroOffset < 1 := by
  rw [zeroOffset_def, div_lt_one (by positivity)]
  linarith [Real.exp_pos (e.sensitivity * e.shift)]

/-- `0 < 1 - Ξ_j` for all circuit parameters. -/
theorem one_sub_zeroOffset_pos (e : EhCircuit) : 0 < 1 - e.zeroOffset :=
  sub_pos.mpr e.zeroOffset_lt_one

/-- Zero-input/zero-output property `Υ_j^{EH}(0) = 0` stated in Section II-B. -/
@[simp]
theorem harvestedPower_zero (e : EhCircuit) : e.harvestedPower 0 = 0 := by
  rw [harvestedPower_def, logistic_def, zeroOffset_def]
  have h1 : -e.sensitivity * (0 - e.shift) = e.sensitivity * e.shift := by ring
  rw [h1]
  have hden : 1 + Real.exp (e.sensitivity * e.shift) ≠ 0 := by positivity
  have hnum : e.maxPower / (1 + Real.exp (e.sensitivity * e.shift)) -
      e.maxPower * (1 / (1 + Real.exp (e.sensitivity * e.shift))) = 0 := by
    field_simp
    ring
  rw [hnum, zero_div]

/-- For `a_j > 0` and `ϱ_j > 0`, the harvested power `Υ_j^{EH}` is strictly increasing. -/
theorem harvestedPower_strictMono (e : EhCircuit) (ha : 0 < e.maxPower) (hϱ : 0 < e.sensitivity) :
    StrictMono e.harvestedPower := by
  intro p₁ p₂ hp
  rw [harvestedPower_def, harvestedPower_def]
  apply div_lt_div_of_pos_right _ e.one_sub_zeroOffset_pos
  apply sub_lt_sub_right
  rw [logistic_def, logistic_def]
  have hd1 : 0 < 1 + Real.exp (-e.sensitivity * (p₁ - e.shift)) := by positivity
  have hd2 : 0 < 1 + Real.exp (-e.sensitivity * (p₂ - e.shift)) := by positivity
  rw [div_lt_div_iff₀ hd1 hd2]
  have hexp : Real.exp (-e.sensitivity * (p₂ - e.shift)) <
      Real.exp (-e.sensitivity * (p₁ - e.shift)) := by
    apply Real.exp_lt_exp.mpr
    nlinarith
  nlinarith

/-- For `a_j > 0`, harvested power is strictly bounded above by `a_j`. -/
theorem harvestedPower_lt_maxPower (e : EhCircuit) (ha : 0 < e.maxPower) (p : ℝ) :
    e.harvestedPower p < e.maxPower := by
  rw [harvestedPower_def, div_lt_iff₀ e.one_sub_zeroOffset_pos]
  have hlog : e.logistic p < e.maxPower := by
    rw [logistic_def, div_lt_iff₀ (by positivity)]
    have hexp : 0 < Real.exp (-e.sensitivity * (p - e.shift)) := Real.exp_pos _
    nlinarith
  linarith

/-- Evaluating `thresholdConst` at `harvestedPower p` cancels to `exp(-ϱ_j p)` whenever `a_j ≠ 0`.
-/
theorem thresholdConst_harvestedPower (e : EhCircuit) (ha : e.maxPower ≠ 0) (p : ℝ) :
    e.thresholdConst (e.harvestedPower p) = Real.exp (-e.sensitivity * p) := by
  rw [thresholdConst_def, harvestedPower_def, logistic_def]
  have h1Ξ : 1 - e.zeroOffset ≠ 0 := ne_of_gt e.one_sub_zeroOffset_pos
  have hd : 1 + Real.exp (-e.sensitivity * (p - e.shift)) ≠ 0 := by positivity
  have hden : (e.maxPower / (1 + Real.exp (-e.sensitivity * (p - e.shift))) -
      e.maxPower * e.zeroOffset) / (1 - e.zeroOffset) * (1 - e.zeroOffset) +
      e.maxPower * e.zeroOffset =
      e.maxPower / (1 + Real.exp (-e.sensitivity * (p - e.shift))) := by
    rw [div_mul_cancel₀ _ h1Ξ]; ring
  rw [hden, div_div_eq_mul_div, mul_div_cancel_left₀ _ ha, add_sub_cancel_left, ← Real.exp_add]
  congr 1; ring

/-- Exact equivalence between the non-linear EH constraint `C2` (`Υ_j^{EH}(P) ≥ E_{req_j}`) and
its convex exponential reformulation `Ĉ2` (`exp(-ϱ_j P) ≤ C_{req_j}`), Section IV-A Eq. (26). -/
theorem harvestedPower_ge_iff_exp_le (e : EhCircuit) (ha : 0 < e.maxPower)
    {eReq : ℝ} (heReq0 : 0 ≤ eReq) (heReqLt : eReq < e.maxPower) (p : ℝ) :
    eReq ≤ e.harvestedPower p ↔ Real.exp (-e.sensitivity * p) ≤ e.thresholdConst eReq := by
  have h1Ξ : 0 < 1 - e.zeroOffset := e.one_sub_zeroOffset_pos
  have hΞ0 : 0 < e.zeroOffset := e.zeroOffset_pos
  set y : ℝ := eReq * (1 - e.zeroOffset) + e.maxPower * e.zeroOffset
  have hy_pos : 0 < y := by nlinarith
  have hy_lt : y < e.maxPower := by nlinarith
  have hd_pos : 0 < 1 + Real.exp (-e.sensitivity * (p - e.shift)) := by positivity
  have hexp_split : Real.exp (-e.sensitivity * (p - e.shift)) =
      Real.exp (-e.sensitivity * p) * Real.exp (e.sensitivity * e.shift) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hC : e.thresholdConst eReq = (e.maxPower / y - 1) * Real.exp (-e.sensitivity * e.shift) :=
    rfl
  rw [harvestedPower_def, le_div_iff₀ h1Ξ, hC]
  constructor
  · intro h
    have hlog : y ≤ e.logistic p := by
      dsimp only [y]
      linarith
    rw [logistic_def, le_div_iff₀ hd_pos] at hlog
    have h1 : 1 + Real.exp (-e.sensitivity * (p - e.shift)) ≤ e.maxPower / y := by
      rw [le_div_iff₀ hy_pos]
      linarith
    have h2 : Real.exp (-e.sensitivity * p) * Real.exp (e.sensitivity * e.shift) ≤
        e.maxPower / y - 1 := by
      linarith [hexp_split]
    calc Real.exp (-e.sensitivity * p)
        = (Real.exp (-e.sensitivity * p) * Real.exp (e.sensitivity * e.shift)) *
            Real.exp (-e.sensitivity * e.shift) := by
          rw [mul_assoc, ← Real.exp_add]
          have : e.sensitivity * e.shift + -e.sensitivity * e.shift = 0 := by ring
          rw [this, Real.exp_zero, mul_one]
      _ ≤ (e.maxPower / y - 1) * Real.exp (-e.sensitivity * e.shift) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
  · intro h
    have h2 : Real.exp (-e.sensitivity * p) * Real.exp (e.sensitivity * e.shift) ≤
        e.maxPower / y - 1 := by
      calc Real.exp (-e.sensitivity * p) * Real.exp (e.sensitivity * e.shift)
          ≤ ((e.maxPower / y - 1) * Real.exp (-e.sensitivity * e.shift)) *
              Real.exp (e.sensitivity * e.shift) :=
            mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
        _ = e.maxPower / y - 1 := by
            rw [mul_assoc, ← Real.exp_add]
            have : -e.sensitivity * e.shift + e.sensitivity * e.shift = 0 := by ring
            rw [this, Real.exp_zero, mul_one]
    have h1 : 1 + Real.exp (-e.sensitivity * (p - e.shift)) ≤ e.maxPower / y := by
      linarith [hexp_split]
    have hlog : y ≤ e.logistic p := by
      rw [logistic_def, le_div_iff₀ hd_pos]
      rw [le_div_iff₀ hy_pos] at h1
      linarith
    dsimp only [y] at hlog
    linarith

/-- Positivity of `C_{req_j}` when `0 ≤ E_{req_j} < a_j`. -/
theorem thresholdConst_pos (e : EhCircuit) (ha : 0 < e.maxPower)
    {eReq : ℝ} (heReq0 : 0 ≤ eReq) (heReqLt : eReq < e.maxPower) :
    0 < e.thresholdConst eReq := by
  rw [thresholdConst_def]
  have h1Ξ : 0 < 1 - e.zeroOffset := e.one_sub_zeroOffset_pos
  have hΞ0 : 0 < e.zeroOffset := e.zeroOffset_pos
  set y : ℝ := eReq * (1 - e.zeroOffset) + e.maxPower * e.zeroOffset
  have hy_pos : 0 < y := by nlinarith
  have hy_lt : y < e.maxPower := by nlinarith
  have hgt : 1 < e.maxPower / y := (one_lt_div hy_pos).mpr hy_lt
  exact mul_pos (sub_pos.mpr hgt) (Real.exp_pos _)

end EhCircuit

/-! ## Section III-A: TT Framework and Physics-Based Channel Model -/

/-- Extended channel family indexing the direct link by virtual tile `none` (`t = 0`) and
physical tiles by `some t` (`t ∈ T`), Section III-A Eq. (7). -/
def extChannel {ιA ιS ιT : Type*}
    (hDirect : EuclideanSpace ℂ ιA) (hReflected : ιS → ιT → EuclideanSpace ℂ ιA) :
    ιS → Option ιT → EuclideanSpace ℂ ιA
  | _, none => hDirect
  | s, some t => hReflected s t

@[simp]
lemma extChannel_none {ιA ιS ιT : Type*}
    (hDirect : EuclideanSpace ℂ ιA) (hReflected : ιS → ιT → EuclideanSpace ℂ ιA) (s : ιS) :
    extChannel hDirect hReflected s none = hDirect := by rfl

@[simp]
lemma extChannel_some {ιA ιS ιT : Type*}
    (hDirect : EuclideanSpace ℂ ιA) (hReflected : ιS → ιT → EuclideanSpace ℂ ιA)
    (s : ιS) (t : ιT) :
    extChannel hDirect hReflected s (some t) = hReflected s t := by rfl

/-- Effective end-to-end channel `h = ∑_{s ∈ S, t ∈ T̂} b_{s,t} h_{s,t}` in Eq. (7). -/
noncomputable def effectiveChannel {ιA ιS ιT : Type*} [Fintype ιS] [Fintype ιT]
    (h : ιS → Option ιT → EuclideanSpace ℂ ιA) (b : ιS → Option ιT → ℝ) :
    EuclideanSpace ℂ ιA :=
  ∑ s : ιS, ∑ t : Option ιT, (b s t : ℂ) • h s t

lemma effectiveChannel_def {ιA ιS ιT : Type*} [Fintype ιS] [Fintype ιT]
    (h : ιS → Option ιT → EuclideanSpace ℂ ιA) (b : ιS → Option ιT → ℝ) :
    effectiveChannel h b = ∑ s : ιS, ∑ t : Option ιT, (b s t : ℂ) • h s t := by rfl

/-- Virtual-tile equivalence (Section III-A, Eqs. (3), (6), and (7)): when `∑_s b_{s,0} = 1`,
the extended sum over `T̂ = T ∪ {0}` equals the direct link plus the reflected IRS sum. -/
theorem effectiveChannel_extChannel_eq {ιA ιS ιT : Type*} [Fintype ιS] [Fintype ιT]
    (hDirect : EuclideanSpace ℂ ιA) (hReflected : ιS → ιT → EuclideanSpace ℂ ιA)
    (b : ιS → Option ιT → ℝ) (hb0 : ∑ s : ιS, b s none = 1) :
    effectiveChannel (extChannel hDirect hReflected) b =
      hDirect + ∑ s : ιS, ∑ t : ιT, (b s (some t) : ℂ) • hReflected s t := by
  rw [effectiveChannel_def]
  have hsplit : ∀ s : ιS, ∑ t : Option ιT, (b s t : ℂ) • extChannel hDirect hReflected s t =
      (b s none : ℂ) • hDirect + ∑ t : ιT, (b s (some t) : ℂ) • hReflected s t := by
    intro s
    rw [Fintype.sum_option]
    rfl
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_smul]
  have hsum : (∑ s : ιS, (b s none : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum, hb0, Complex.ofReal_one]
  rw [hsum, one_smul]

/-- Physics-based reflected tile channel `h_{r,i,s,t}` defined by
`h^H = 1^H C_R R_{s,t} C_T D_T` in Section III-A Eq. (8). -/
noncomputable def physicsReflectedChannel {ιA ιLT ιLR : Type*}
    [Fintype ιLT] [Fintype ιLR] [DecidableEq ιLT] [DecidableEq ιLR]
    (cR : ιLR → ℂ) (R : Matrix ιLR ιLT ℂ) (cT : ιLT → ℂ) (D_T : Matrix ιLT ιA ℂ) :
    EuclideanSpace ℂ ιA :=
  WithLp.toLp 2 (star (Matrix.vecMul (fun _ : ιLR ↦ (1 : ℂ))
    (Matrix.diagonal cR * R * Matrix.diagonal cT * D_T)))

lemma physicsReflectedChannel_apply {ιA ιLT ιLR : Type*}
    [Fintype ιLT] [Fintype ιLR] [DecidableEq ιLT] [DecidableEq ιLR]
    (cR : ιLR → ℂ) (R : Matrix ιLR ιLT ℂ) (cT : ιLT → ℂ) (D_T : Matrix ιLT ιA ℂ) :
    (physicsReflectedChannel cR R cT D_T).ofLp =
      star (Matrix.vecMul (fun _ : ιLR ↦ (1 : ℂ))
        (Matrix.diagonal cR * R * Matrix.diagonal cT * D_T)) := by rfl

/-- Physics-based direct-link channel `h_{r,i,0}` defined by
`h_0^H = 1^H C_D D_D` in Section III-A Eq. (9). -/
noncomputable def physicsDirectChannel {ιA ιLD : Type*} [Fintype ιLD] [DecidableEq ιLD]
    (cD : ιLD → ℂ) (D_D : Matrix ιLD ιA ℂ) : EuclideanSpace ℂ ιA :=
  WithLp.toLp 2 (star (Matrix.vecMul (fun _ : ιLD ↦ (1 : ℂ)) (Matrix.diagonal cD * D_D)))

lemma physicsDirectChannel_apply {ιA ιLD : Type*} [Fintype ιLD] [DecidableEq ιLD]
    (cD : ιLD → ℂ) (D_D : Matrix ιLD ιA ℂ) :
    (physicsDirectChannel cD D_D).ofLp =
      star (Matrix.vecMul (fun _ : ιLD ↦ (1 : ℂ)) (Matrix.diagonal cD * D_D)) := by rfl

/-- Remark 1 (Section III-A): in the single-scatterer single-element specialization
`L_T = L_R = 1`, the physics-based channel reduces to a scalar-modulated cascaded array vector
`conj(c_R · r · c_T · d_T)`. -/
theorem physicsReflectedChannel_single_scatterer {ιA : Type*}
    (cR r cT : ℂ) (dT : ιA → ℂ) :
    (physicsReflectedChannel (fun _ : Fin 1 ↦ cR) (Matrix.of fun _ _ : Fin 1 ↦ r)
      (fun _ : Fin 1 ↦ cT) (Matrix.of fun (_ : Fin 1) (a : ιA) ↦ dT a)).ofLp =
      fun a ↦ conj (cR * r * cT * dT a) := by
  ext a
  simp [physicsReflectedChannel_apply, Matrix.vecMul, Matrix.mul_apply, dotProduct]

/-- Remark 1 element-wise specialization (Section III-A, L216): setting `T = M` single-element
tiles (`L_T = L_R = 1`) with binary selector `b_{s,t} = 1_{s = sOf t}` recovers the conventional
direct-plus-reflected element-wise phase-shifted channel sum. -/
theorem effectiveChannel_single_scatterer_elementwise {ιA ιS ιM : Type*}
    [Fintype ιS] [Fintype ιM] [DecidableEq ιS]
    (hDirect : EuclideanSpace ℂ ιA)
    (cR : ιM → ℂ) (r : ιS → ιM → ℂ) (cT : ιM → ℂ) (dT : ιM → ιA → ℂ)
    (sOf : Option ιM → ιS) :
    let hRefl : ιS → ιM → EuclideanSpace ℂ ιA := fun s t ↦
      physicsReflectedChannel (fun _ : Fin 1 ↦ cR t) (Matrix.of fun _ _ : Fin 1 ↦ r s t)
        (fun _ : Fin 1 ↦ cT t) (Matrix.of fun (_ : Fin 1) (a : ιA) ↦ dT t a)
    let b : ιS → Option ιM → ℝ := fun s t ↦ if s = sOf t then 1 else 0
    effectiveChannel (extChannel hDirect hRefl) b =
      hDirect + ∑ t : ιM, WithLp.toLp 2
        (fun a ↦ conj (cR t * r (sOf (some t)) t * cT t * dT t a)) := by
  intro hRefl b
  have hb0 : ∑ s : ιS, b s none = 1 := by simp [b]
  rw [effectiveChannel_extChannel_eq hDirect hRefl b hb0]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hterm : (∑ s : ιS, (b s (some t) : ℂ) • hRefl s t) = hRefl (sOf (some t)) t := by
    simp [b]
  rw [hterm]
  apply WithLp.equiv 2 (ιA → ℂ) |>.injective
  change (hRefl (sOf (some t)) t).ofLp =
    fun a ↦ conj (cR t * r (sOf (some t)) t * cT t * dT t a)
  exact physicsReflectedChannel_single_scatterer (cR t) (r (sOf (some t)) t) (cT t) (dT t)

/-! ## Section III-B: Transmission Mode Pre-selection Criteria -/

/-- Criterion 1 (Eq. (10)): transmission modes whose effective Euclidean channel norm exceeds
`δ₁` for at least one receiver (IR or ER) and physical tile `t ∈ T`. -/
def preselectCrit1 {ιA ιI ιE ιS ιT : Type*} [Fintype ιA]
    (hI : ιI → ιS → ιT → EuclideanSpace ℂ ιA) (hE : ιE → ιS → ιT → EuclideanSpace ℂ ιA)
    (δ₁ : ℝ) : Set ιS :=
  {s | (∃ k t, δ₁ ≤ ‖hI k s t‖) ∨ (∃ j t, δ₁ ≤ ‖hE j s t‖)}

@[simp]
lemma mem_preselectCrit1_iff {ιA ιI ιE ιS ιT : Type*} [Fintype ιA]
    {hI : ιI → ιS → ιT → EuclideanSpace ℂ ιA} {hE : ιE → ιS → ιT → EuclideanSpace ℂ ιA}
    {δ₁ : ℝ} {s : ιS} :
    s ∈ preselectCrit1 hI hE δ₁ ↔ (∃ k t, δ₁ ≤ ‖hI k s t‖) ∨ (∃ j t, δ₁ ≤ ‖hE j s t‖) := by
  rfl

/-- Criterion 2 per-IR refined set `S_{I,k}` in Eq. (11). -/
def preselectCrit2IR {ιA ιI ιS ιT : Type*} [Fintype ιA]
    (hI : ιI → ιS → ιT → EuclideanSpace ℂ ιA) (δ₂I : ιI → ℝ) (k : ιI) : Set ιS :=
  {s | ∃ t, δ₂I k ≤ ‖hI k s t‖}

@[simp]
lemma mem_preselectCrit2IR_iff {ιA ιI ιS ιT : Type*} [Fintype ιA]
    {hI : ιI → ιS → ιT → EuclideanSpace ℂ ιA} {δ₂I : ιI → ℝ} {k : ιI} {s : ιS} :
    s ∈ preselectCrit2IR hI δ₂I k ↔ ∃ t, δ₂I k ≤ ‖hI k s t‖ := by rfl

/-- Criterion 2 per-ER refined set `S_{E,j}` in Eq. (11). -/
def preselectCrit2ER {ιA ιE ιS ιT : Type*} [Fintype ιA]
    (hE : ιE → ιS → ιT → EuclideanSpace ℂ ιA) (δ₂E : ιE → ℝ) (j : ιE) : Set ιS :=
  {s | ∃ t, δ₂E j ≤ ‖hE j s t‖}

@[simp]
lemma mem_preselectCrit2ER_iff {ιA ιE ιS ιT : Type*} [Fintype ιA]
    {hE : ιE → ιS → ιT → EuclideanSpace ℂ ιA} {δ₂E : ιE → ℝ} {j : ιE} {s : ιS} :
    s ∈ preselectCrit2ER hE δ₂E j ↔ ∃ t, δ₂E j ≤ ‖hE j s t‖ := by rfl

/-- Criterion 2 union set `S = ⋃_{r,i} S_{r,i}` in Eq. (11). -/
def preselectCrit2 {ιA ιI ιE ιS ιT : Type*} [Fintype ιA]
    (hI : ιI → ιS → ιT → EuclideanSpace ℂ ιA) (hE : ιE → ιS → ιT → EuclideanSpace ℂ ιA)
    (δ₂I : ιI → ℝ) (δ₂E : ιE → ℝ) : Set ιS :=
  (⋃ k, preselectCrit2IR hI δ₂I k) ∪ (⋃ j, preselectCrit2ER hE δ₂E j)

@[simp]
lemma mem_preselectCrit2_iff {ιA ιI ιE ιS ιT : Type*} [Fintype ιA]
    {hI : ιI → ιS → ιT → EuclideanSpace ℂ ιA} {hE : ιE → ιS → ιT → EuclideanSpace ℂ ιA}
    {δ₂I : ιI → ℝ} {δ₂E : ιE → ℝ} {s : ιS} :
    s ∈ preselectCrit2 hI hE δ₂I δ₂E ↔
      (∃ k t, δ₂I k ≤ ‖hI k s t‖) ∨ (∃ j t, δ₂E j ≤ ‖hE j s t‖) := by
  simp [preselectCrit2, preselectCrit2IR, preselectCrit2ER]

/-- Weighted channel gain `p_{r,i,s,t}` for IRs (weight `1`) in Eq. (13). -/
noncomputable def weightedChannelGainIR {ιA ιI ιS ιT : Type*} [Fintype ιA]
    (hI : ιI → ιS → ιT → EuclideanSpace ℂ ιA) (k : ιI) (s : ιS) (t : ιT) : ℝ :=
  ‖hI k s t‖

lemma weightedChannelGainIR_def {ιA ιI ιS ιT : Type*} [Fintype ιA]
    (hI : ιI → ιS → ιT → EuclideanSpace ℂ ιA) (k : ιI) (s : ιS) (t : ιT) :
    weightedChannelGainIR hI k s t = ‖hI k s t‖ := by rfl

/-- Weighted channel gain `p_{r,i,s,t}` for ERs (weight `ω ≥ 1`) in Eq. (13). -/
noncomputable def weightedChannelGainER {ιA ιE ιS ιT : Type*} [Fintype ιA]
    (hE : ιE → ιS → ιT → EuclideanSpace ℂ ιA) (ω : ℝ) (j : ιE) (s : ιS) (t : ιT) : ℝ :=
  ω * ‖hE j s t‖

lemma weightedChannelGainER_def {ιA ιE ιS ιT : Type*} [Fintype ιA]
    (hE : ιE → ιS → ιT → EuclideanSpace ℂ ιA) (ω : ℝ) (j : ιE) (s : ιS) (t : ιT) :
    weightedChannelGainER hE ω j s t = ω * ‖hE j s t‖ := by rfl

/-- Criterion 3 (Eqs. (12)–(13)): weighted pre-selection prioritizing ERs by weight `ω ≥ 1`. -/
def preselectCrit3 {ιA ιI ιE ιS ιT : Type*} [Fintype ιA]
    (hI : ιI → ιS → ιT → EuclideanSpace ℂ ιA) (hE : ιE → ιS → ιT → EuclideanSpace ℂ ιA)
    (ω δ₁ : ℝ) : Set ιS :=
  {s | (∃ k t, δ₁ ≤ weightedChannelGainIR hI k s t) ∨
       (∃ j t, δ₁ ≤ weightedChannelGainER hE ω j s t)}

@[simp]
lemma mem_preselectCrit3_iff {ιA ιI ιE ιS ιT : Type*} [Fintype ιA]
    {hI : ιI → ιS → ιT → EuclideanSpace ℂ ιA} {hE : ιE → ιS → ιT → EuclideanSpace ℂ ιA}
    {ω δ₁ : ℝ} {s : ιS} :
    s ∈ preselectCrit3 hI hE ω δ₁ ↔
      (∃ k t, δ₁ ≤ ‖hI k s t‖) ∨ (∃ j t, δ₁ ≤ ω * ‖hE j s t‖) := by
  rfl

/-- Criterion 3 with unit weight `ω = 1` coincides with Criterion 1. -/
theorem preselectCrit3_one_eq_crit1 {ιA ιI ιE ιS ιT : Type*} [Fintype ιA]
    (hI : ιI → ιS → ιT → EuclideanSpace ℂ ιA) (hE : ιE → ιS → ιT → EuclideanSpace ℂ ιA)
    (δ₁ : ℝ) :
    preselectCrit3 hI hE 1 δ₁ = preselectCrit1 hI hE δ₁ := by
  ext s
  simp

/-- Criterion 2 with uniform threshold `δ₂I = δ₂E = δ₁` coincides with Criterion 1. -/
theorem preselectCrit2_const_eq_crit1 {ιA ιI ιE ιS ιT : Type*} [Fintype ιA]
    (hI : ιI → ιS → ιT → EuclideanSpace ℂ ιA) (hE : ιE → ιS → ιT → EuclideanSpace ℂ ιA)
    (δ₁ : ℝ) :
    preselectCrit2 hI hE (fun _ ↦ δ₁) (fun _ ↦ δ₁) = preselectCrit1 hI hE δ₁ := by
  ext s
  simp

/-- Increasing ER weight `ω₁ ≤ ω₂` enlarges the Criterion 3 refined transmission mode set. -/
theorem preselectCrit3_mono_weight {ιA ιI ιE ιS ιT : Type*} [Fintype ιA]
    (hI : ιI → ιS → ιT → EuclideanSpace ℂ ιA) (hE : ιE → ιS → ιT → EuclideanSpace ℂ ιA)
    {ω₁ ω₂ : ℝ} (hω : ω₁ ≤ ω₂) (δ₁ : ℝ) :
    preselectCrit3 hI hE ω₁ δ₁ ⊆ preselectCrit3 hI hE ω₂ δ₁ := by
  intro s hs
  rcases hs with h | ⟨j, t, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨j, t, h.trans (mul_le_mul_of_nonneg_right hω (norm_nonneg _))⟩

/-- For `1 ≤ ω`, Criterion 1 is a subset of Criterion 3 at the same threshold `δ₁`. -/
theorem preselectCrit1_subset_crit3 {ιA ιI ιE ιS ιT : Type*} [Fintype ιA]
    (hI : ιI → ιS → ιT → EuclideanSpace ℂ ιA) (hE : ιE → ιS → ιT → EuclideanSpace ℂ ιA)
    {ω : ℝ} (hω : 1 ≤ ω) (δ₁ : ℝ) :
    preselectCrit1 hI hE δ₁ ⊆ preselectCrit3 hI hE ω δ₁ := by
  rw [← preselectCrit3_one_eq_crit1]
  exact preselectCrit3_mono_weight hI hE hω δ₁

/-- Raising threshold `δ₁ ≤ δ₂` shrinks Criterion 1. -/
theorem preselectCrit1_anti_threshold {ιA ιI ιE ιS ιT : Type*} [Fintype ιA]
    (hI : ιI → ιS → ιT → EuclideanSpace ℂ ιA) (hE : ιE → ιS → ιT → EuclideanSpace ℂ ιA)
    {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    preselectCrit1 hI hE δ₂ ⊆ preselectCrit1 hI hE δ₁ := by
  intro s hs
  rcases hs with ⟨k, t, h⟩ | ⟨j, t, h⟩
  · exact Or.inl ⟨k, t, hδ.trans h⟩
  · exact Or.inr ⟨j, t, hδ.trans h⟩

/-! ## Hermitian Quadratic Forms and Outer Products -/

/-- Rank-one Hermitian outer product `w w^H` of a beamforming vector `w ∈ ℂ^{N_T}`. -/
def outerProd {ιA : Type*} (w : EuclideanSpace ℂ ιA) : Matrix ιA ιA ℂ :=
  Matrix.vecMulVec w.ofLp (star w.ofLp)

lemma outerProd_def {ιA : Type*} (w : EuclideanSpace ℂ ιA) :
    outerProd w = Matrix.vecMulVec w.ofLp (star w.ofLp) := by rfl

@[simp]
lemma outerProd_apply {ιA : Type*} (w : EuclideanSpace ℂ ιA) (i j : ιA) :
    outerProd w i j = w.ofLp i * conj (w.ofLp j) := by rfl

/-- Complex sesquilinear quadratic form `h₁^H W h₂` for `h₁, h₂ ∈ ℂ^{N_T}` and `W ∈ ℂ^{N_T×N_T}`. -/
def quadForm {ιA : Type*} [Fintype ιA]
    (h₁ h₂ : EuclideanSpace ℂ ιA) (W : Matrix ιA ιA ℂ) : ℂ :=
  star h₁.ofLp ⬝ᵥ W.mulVec h₂.ofLp

lemma quadForm_def {ιA : Type*} [Fintype ιA]
    (h₁ h₂ : EuclideanSpace ℂ ιA) (W : Matrix ιA ιA ℂ) :
    quadForm h₁ h₂ W = star h₁.ofLp ⬝ᵥ W.mulVec h₂.ofLp := by rfl

lemma quadForm_add {ιA : Type*} [Fintype ιA]
    (h₁ h₂ : EuclideanSpace ℂ ιA) (A B : Matrix ιA ιA ℂ) :
    quadForm h₁ h₂ (A + B) = quadForm h₁ h₂ A + quadForm h₁ h₂ B := by
  simp [quadForm_def, Matrix.add_mulVec, dotProduct_add]

lemma quadForm_sub {ιA : Type*} [Fintype ιA]
    (h₁ h₂ : EuclideanSpace ℂ ιA) (A B : Matrix ιA ιA ℂ) :
    quadForm h₁ h₂ (A - B) = quadForm h₁ h₂ A - quadForm h₁ h₂ B := by
  simp [quadForm_def, Matrix.sub_mulVec, dotProduct_sub]

lemma quadForm_sum_right_matrix {ιA κ : Type*} [Fintype ιA]
    (h₁ h₂ : EuclideanSpace ℂ ιA) (s : Finset κ) (f : κ → Matrix ιA ιA ℂ) :
    quadForm h₁ h₂ (∑ i ∈ s, f i) = ∑ i ∈ s, quadForm h₁ h₂ (f i) := by
  simp only [quadForm_def, Matrix.sum_mulVec, dotProduct_sum]

lemma quadForm_ofReal_smul {ιA : Type*} [Fintype ιA]
    (h₁ h₂ : EuclideanSpace ℂ ιA) (a : ℝ) (A : Matrix ιA ιA ℂ) :
    quadForm h₁ h₂ ((a : ℂ) • A) = (a : ℂ) * quadForm h₁ h₂ A := by
  simp [quadForm_def, Matrix.smul_mulVec, dotProduct_smul]

/-- Trace identity `Tr(h₂ h₁^H W) = h₁^H W h₂` used throughout Section IV-A. -/
theorem trace_outer_mul_eq_quadForm {ιA : Type*} [Fintype ιA]
    (h₁ h₂ : EuclideanSpace ℂ ιA) (W : Matrix ιA ιA ℂ) :
    (Matrix.vecMulVec h₂.ofLp (star h₁.ofLp) * W).trace = quadForm h₁ h₂ W := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    quadForm_def, dotProduct, Matrix.mulVec, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- `outerProd w` is always Hermitian. -/
theorem isHermitian_outerProd {ιA : Type*} (w : EuclideanSpace ℂ ιA) :
    (outerProd w).IsHermitian := by
  ext i j
  simp [outerProd_apply, mul_comm]

/-- `outerProd w` is always positive semidefinite. -/
theorem posSemidef_outerProd {ιA : Type*} [Finite ιA] (w : EuclideanSpace ℂ ιA) :
    (outerProd w).PosSemidef := by
  have := Fintype.ofFinite ιA
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_outerProd w, fun x ↦ ?_⟩
  have hval : star x ⬝ᵥ (outerProd w).mulVec x =
      (∑ i, conj (x i) * w.ofLp i) * conj (∑ i, conj (x i) * w.ofLp i) := by
    simp only [dotProduct, Matrix.mulVec, outerProd_apply, Pi.star_apply, map_sum, map_mul,
      starRingEnd_self_apply, Complex.star_def]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hval, Complex.mul_conj]
  exact Complex.nonneg_iff.mpr ⟨Complex.normSq_nonneg _, rfl⟩

/-- `Tr(w w^H) = ‖w‖₂²`. -/
theorem trace_outerProd_re {ιA : Type*} [Fintype ιA] (w : EuclideanSpace ℂ ιA) :
    ((outerProd w).trace).re = ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Matrix.trace, Matrix.diag, outerProd_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : w.ofLp i * conj (w.ofLp i) = (Complex.normSq (w.ofLp i) : ℂ) :=
    Complex.mul_conj (w.ofLp i)
  rw [h, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- `h^H (w w^H) h = |h^H w|²`. -/
theorem quadForm_outerProd_re {ιA : Type*} [Fintype ιA]
    (h w : EuclideanSpace ℂ ιA) :
    (quadForm h h (outerProd w)).re = ‖inner ℂ h w‖ ^ 2 := by
  have hinner : inner ℂ h w = ∑ i, conj (h.ofLp i) * w.ofLp i := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hval : quadForm h h (outerProd w) =
      (inner ℂ h w) * conj (inner ℂ h w) := by
    rw [quadForm_def, hinner]
    simp only [dotProduct, Matrix.mulVec, outerProd_apply, Pi.star_apply, map_sum, map_mul,
      starRingEnd_self_apply, Complex.star_def]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hval, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- For a PSD matrix `W`, `Re(h^H W h) ≥ 0`. -/
theorem quadForm_self_re_nonneg {ιA : Type*} [Fintype ιA]
    (h : EuclideanSpace ℂ ιA) {W : Matrix ιA ιA ℂ} (hW : W.PosSemidef) :
    0 ≤ (quadForm h h W).re := by
  rw [quadForm_def]
  exact (Complex.nonneg_iff.mp (hW.dotProduct_mulVec_nonneg h.ofLp)).1

/-- `Re(Tr(W)) ≥ 0` for any PSD matrix `W`. -/
theorem trace_re_nonneg_of_posSemidef {ιA : Type*} [Fintype ιA]
    {W : Matrix ιA ιA ℂ} (hW : W.PosSemidef) :
    0 ≤ (W.trace).re := by
  classical
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hi := hW.diag_nonneg (i := i)
  exact (Complex.nonneg_iff.mp hi).1

end Papers.arxiv_2104_03346

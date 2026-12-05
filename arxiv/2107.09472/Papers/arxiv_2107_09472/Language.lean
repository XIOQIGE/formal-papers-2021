module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Franceschino, David Pichardie,
   Jean-Pierre Talpin, "Verified Functional Programming of an Abstract Interpreter",
   arXiv:2107.09472, https://arxiv.org/abs/2107.09472, DOI:
   https://doi.org/10.1007/978-3-030-88806-0_6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.NeZero
public import Mathlib.Data.Set.Image
public import Mathlib.Logic.Relation
public import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Data.Int.ModEq

/-!
# IMP Language, Bounded Machine Integers, and Operational Semantics

Formalizes Sections 2 and 3 of Lucas Franceschino, David Pichardie, and Jean-Pierre Talpin,
*Verified Functional Programming of an Abstract Interpreter* (`arXiv:2107.09472`,
`main.tex:323-508`, plus `main.tex:842-844, 889-897, 947-948, 1530-1532`).

## Main definitions

* `Papers.arxiv_2107_09472.IntM`: Bounded signed machine integers on the symmetric interval
  `[-M, M]` with wrapping arithmetic `nAdd`, `nSub`, `nMul` and numeric booleans `eqM`, `ltM`,
  `andM`, `orM`.
* `Papers.arxiv_2107_09472.VarName`, `Mem`, `BinOp`, `Expr`, `Stmt`: Syntax of IMP.
* `Papers.arxiv_2107_09472.liftBinOp`, `concreteBinOp`, `liftOp`, `osemExpr`, `osemStmt`:
  Set-based operational semantics of IMP expressions and statements using `Relation.ReflTransGen`.

## Main results

* `Papers.arxiv_2107_09472.IntM.addOverflows_iff` and `IntM.mulOverflows_iff`: Exact overflow
  characterizations matching `main.tex:842-844` and `main.tex:947-948`.
* `Papers.arxiv_2107_09472.lemma_inv`: Set subtraction is contained in addition with set inverse
  (`main.tex:890-897`).
* `Papers.arxiv_2107_09472.stable_on_closure`: Stability under reflexive-transitive closure
  (`main.tex:1530-1532`).
-/

public section

namespace Papers.arxiv_2107_09472

universe u

/-- Signed machine integer in the symmetric range `[-M, M]` (`int_m`, `main.tex:360-369`). -/
@[ext]
structure IntM (M : ℕ) where
  /-- Underlying integer value. -/
  val : ℤ
  /-- Lower bound `-M ≤ val`. -/
  lower_le : -(M : ℤ) ≤ val
  /-- Upper bound `val ≤ M`. -/
  le_upper : val ≤ (M : ℤ)
  deriving DecidableEq

namespace IntM

/-- Predicate asserting that an integer fits in the machine bounds `[-M, M]`
(`inbounds`, `main.tex:746`). -/
def inbounds (M : ℕ) (x : ℤ) : Prop :=
  -(M : ℤ) ≤ x ∧ x ≤ (M : ℤ)

instance instDecidableInbounds (M : ℕ) (x : ℤ) : Decidable (inbounds M x) :=
  inferInstanceAs (Decidable (-(M : ℤ) ≤ x ∧ x ≤ (M : ℤ)))

theorem inbounds_iff {M : ℕ} {x : ℤ} : inbounds M x ↔ -(M : ℤ) ≤ x ∧ x ≤ (M : ℤ) := by
  rfl

/-- Construct an `IntM M` from an integer satisfying `inbounds M x`. -/
def ofInbounds {M : ℕ} (x : ℤ) (hx : inbounds M x) : IntM M :=
  ⟨x, (inbounds_iff.mp hx).1, (inbounds_iff.mp hx).2⟩

@[simp]
theorem val_ofInbounds {M : ℕ} (x : ℤ) (hx : inbounds M x) : (ofInbounds x hx).val = x := by
  rfl

theorem val_inbounds {M : ℕ} (x : IntM M) : inbounds M x.val :=
  ⟨x.lower_le, x.le_upper⟩

theorem inbounds_zero (M : ℕ) : inbounds M 0 := by
  rw [inbounds_iff]; omega

theorem inbounds_one (M : ℕ) [NeZero M] : inbounds M 1 := by
  rw [inbounds_iff]; have := NeZero.ne M; omega

/-- Linear order on `IntM M` induced by the underlying integer value. -/
instance instLinearOrder (M : ℕ) : LinearOrder (IntM M) :=
  LinearOrder.lift' IntM.val (fun _ _ h ↦ IntM.ext h)

@[simp]
theorem le_iff {M : ℕ} {a b : IntM M} : a ≤ b ↔ a.val ≤ b.val := by
  rfl

@[simp]
theorem lt_iff {M : ℕ} {a b : IntM M} : a < b ↔ a.val < b.val := by
  rfl

/-- Minimal machine integer `-M` (`min_int_m`, `main.tex:778`). -/
def minIntM (M : ℕ) : IntM M :=
  ⟨-(M : ℤ), le_rfl, by omega⟩

/-- Maximal machine integer `M` (`max_int_m`, `main.tex:778`). -/
def maxIntM (M : ℕ) : IntM M :=
  ⟨(M : ℤ), by omega, le_rfl⟩

/-- Strict upper bound `2 * M + 2` on interval cardinalities (`size_int_m`, `main.tex:817`). -/
def sizeIntM (M : ℕ) : ℕ :=
  2 * M + 2

@[simp]
theorem val_minIntM (M : ℕ) : (minIntM M).val = -(M : ℤ) := by
  rfl

@[simp]
theorem val_maxIntM (M : ℕ) : (maxIntM M).val = (M : ℤ) := by
  rfl

theorem sizeIntM_eq (M : ℕ) : sizeIntM M = 2 * M + 2 := by
  rfl

instance instBoundedOrder (M : ℕ) : BoundedOrder (IntM M) where
  top := maxIntM M
  le_top x := by rw [le_iff, val_maxIntM]; exact x.le_upper
  bot := minIntM M
  bot_le x := by rw [le_iff, val_minIntM]; exact x.lower_le

@[simp]
theorem bot_eq (M : ℕ) : (⊥ : IntM M) = minIntM M := by
  rfl

@[simp]
theorem top_eq (M : ℕ) : (⊤ : IntM M) = maxIntM M := by
  rfl

/-- Zero machine integer `0`. -/
def zero (M : ℕ) : IntM M :=
  ⟨0, by omega, by omega⟩

instance instZero (M : ℕ) : Zero (IntM M) := ⟨zero M⟩

instance instInhabited (M : ℕ) : Inhabited (IntM M) := ⟨0⟩

@[simp]
theorem val_zero (M : ℕ) : (0 : IntM M).val = 0 := by
  rfl

/-- Unit machine integer `1` (available whenever `M ≠ 0`, i.e., `1 ≤ M`). -/
def one (M : ℕ) [NeZero M] : IntM M :=
  ⟨1, by have := NeZero.ne M; omega, by have := NeZero.ne M; omega⟩

instance instOne (M : ℕ) [NeZero M] : One (IntM M) := ⟨one M⟩

@[simp]
theorem val_one (M : ℕ) [NeZero M] : (1 : IntM M).val = 1 := by
  rfl

theorem one_ne_zero (M : ℕ) [NeZero M] : (1 : IntM M) ≠ 0 := by
  intro h
  have := congrArg IntM.val h
  simp at this

/-- Wrapping reduction of an integer into `[-M, M]` modulo `2M + 1`. -/
def wrapVal (M : ℕ) (z : ℤ) : ℤ :=
  (z + (M : ℤ)) % (2 * (M : ℤ) + 1) - (M : ℤ)

theorem wrapVal_lower_le (M : ℕ) (z : ℤ) : -(M : ℤ) ≤ wrapVal M z := by
  unfold wrapVal
  have hpos : (0 : ℤ) < 2 * (M : ℤ) + 1 := by omega
  have hnn := Int.emod_nonneg (z + (M : ℤ)) (ne_of_gt hpos)
  omega

theorem wrapVal_le_upper (M : ℕ) (z : ℤ) : wrapVal M z ≤ (M : ℤ) := by
  unfold wrapVal
  have hpos : (0 : ℤ) < 2 * (M : ℤ) + 1 := by omega
  have hlt := Int.emod_lt_of_pos (z + (M : ℤ)) hpos
  omega

theorem wrapVal_eq_self {M : ℕ} {z : ℤ} (hz : inbounds M z) : wrapVal M z = z := by
  unfold wrapVal
  rcases hz with ⟨h1, h2⟩
  have hmod : (z + (M : ℤ)) % (2 * (M : ℤ) + 1) = z + (M : ℤ) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  omega

private theorem wrapVal_modEq (M : ℕ) (z : ℤ) : wrapVal M z ≡ z [ZMOD (2 * (M : ℤ) + 1)] := by
  unfold wrapVal
  have h1 : (z + (M : ℤ)) % (2 * (M : ℤ) + 1) ≡ z + (M : ℤ) [ZMOD (2 * (M : ℤ) + 1)] :=
    Int.mod_modEq (z + (M : ℤ)) (2 * (M : ℤ) + 1)
  simpa using h1.sub_right (M : ℤ)

private theorem eq_of_inbounds_of_modEq {M : ℕ} {a b : ℤ} (ha : inbounds M a) (hb : inbounds M b)
    (hmod : a ≡ b [ZMOD (2 * (M : ℤ) + 1)]) : a = b := by
  rcases ha with ⟨ha1, ha2⟩
  rcases hb with ⟨hb1, hb2⟩
  have hdvd : (2 * (M : ℤ) + 1) ∣ (b - a) := Int.modEq_iff_dvd.mp hmod
  rcases hdvd with ⟨k, hk⟩
  by_contra hne
  have hk0 : k ≠ 0 := by
    intro h
    subst h
    omega
  have hkabs : 1 ≤ k ∨ k ≤ -1 := by omega
  rcases hkabs with hk1 | hk1
  · have : (2 * (M : ℤ) + 1) * 1 ≤ (2 * (M : ℤ) + 1) * k :=
      Int.mul_le_mul_of_nonneg_left hk1 (by omega)
    omega
  · have : (2 * (M : ℤ) + 1) * k ≤ (2 * (M : ℤ) + 1) * (-1) :=
      Int.mul_le_mul_of_nonneg_left hk1 (by omega)
    omega

theorem wrapVal_eq_iff_inbounds {M : ℕ} {z : ℤ} : wrapVal M z = z ↔ inbounds M z := by
  constructor
  · intro h
    rw [← h]
    exact ⟨wrapVal_lower_le M z, wrapVal_le_upper M z⟩
  · exact wrapVal_eq_self

/-- Construct an `IntM M` by wrapping an arbitrary integer into `[-M, M]`. -/
def wrap (M : ℕ) (z : ℤ) : IntM M :=
  ⟨wrapVal M z, wrapVal_lower_le M z, wrapVal_le_upper M z⟩

@[simp]
theorem val_wrap (M : ℕ) (z : ℤ) : (wrap M z).val = wrapVal M z := by
  rfl

theorem wrap_val {M : ℕ} (x : IntM M) : wrap M x.val = x := by
  ext
  exact wrapVal_eq_self x.val_inbounds

/-- Exact negation on `IntM M` (never overflows on symmetric bounds `[-M, M]`). -/
def negM {M : ℕ} (x : IntM M) : IntM M :=
  ⟨-x.val, by have := x.le_upper; omega, by have := x.lower_le; omega⟩

@[simp]
theorem val_negM {M : ℕ} (x : IntM M) : (negM x).val = -x.val := by
  rfl

@[simp]
theorem negM_negM {M : ℕ} (x : IntM M) : negM (negM x) = x := by
  ext
  simp

/-- Exact absolute value on `IntM M`. -/
def absM {M : ℕ} (x : IntM M) : IntM M :=
  ⟨(x.val.natAbs : ℤ), by omega, by have := x.lower_le; have := x.le_upper; omega⟩

@[simp]
theorem val_absM {M : ℕ} (x : IntM M) : (absM x).val = (x.val.natAbs : ℤ) := by
  rfl

/-- Integer division on `IntM M` (wrapping if out of bounds, exact for nonnegative dividend
and positive divisor). -/
def divM {M : ℕ} (a b : IntM M) : IntM M :=
  wrap M (a.val / b.val)

/-- Wrapping machine addition (`n_add`, `main.tex:365-367, 441`). -/
def nAdd {M : ℕ} (a b : IntM M) : IntM M :=
  wrap M (a.val + b.val)

/-- Wrapping machine subtraction (`n_sub`, `main.tex:365-367`). -/
def nSub {M : ℕ} (a b : IntM M) : IntM M :=
  wrap M (a.val - b.val)

/-- Wrapping machine multiplication (`n_mul`, `main.tex:365-367`). -/
def nMul {M : ℕ} (a b : IntM M) : IntM M :=
  wrap M (a.val * b.val)

@[simp]
theorem val_nAdd {M : ℕ} (a b : IntM M) : (nAdd a b).val = wrapVal M (a.val + b.val) := by
  rfl

@[simp]
theorem val_nSub {M : ℕ} (a b : IntM M) : (nSub a b).val = wrapVal M (a.val - b.val) := by
  rfl

@[simp]
theorem val_nMul {M : ℕ} (a b : IntM M) : (nMul a b).val = wrapVal M (a.val * b.val) := by
  rfl

theorem nAdd_maxIntM_one (M : ℕ) [NeZero M] : nAdd (maxIntM M) 1 = minIntM M := by
  ext
  simp only [val_nAdd, val_maxIntM, val_one, val_minIntM, wrapVal]
  have h : (M : ℤ) + 1 + (M : ℤ) = 2 * (M : ℤ) + 1 := by omega
  rw [h, Int.emod_self]
  omega

theorem nAdd_comm {M : ℕ} (a b : IntM M) : nAdd a b = nAdd b a := by
  ext
  simp [add_comm]

theorem nMul_comm {M : ℕ} (a b : IntM M) : nMul a b = nMul b a := by
  ext
  simp [mul_comm]

theorem nAdd_negM_eq_nSub {M : ℕ} (a b : IntM M) : nAdd a (negM b) = nSub a b := by
  ext
  simp [sub_eq_add_neg]

theorem nSub_nAdd_cancel {M : ℕ} (a b : IntM M) : nSub (nAdd a b) b = a := by
  ext
  apply eq_of_inbounds_of_modEq (nSub (nAdd a b) b).val_inbounds a.val_inbounds
  have h1 := wrapVal_modEq M ((nAdd a b).val - b.val)
  have h2 := (wrapVal_modEq M (a.val + b.val)).sub_right b.val
  simpa using h1.trans h2

theorem nAdd_nSub_cancel {M : ℕ} (a b : IntM M) : nAdd (nSub a b) b = a := by
  ext
  apply eq_of_inbounds_of_modEq (nAdd (nSub a b) b).val_inbounds a.val_inbounds
  have h1 := wrapVal_modEq M ((nSub a b).val + b.val)
  have h2 := (wrapVal_modEq M (a.val - b.val)).add_right b.val
  simpa using h1.trans h2

theorem nSub_self_nSub {M : ℕ} (a b : IntM M) : nSub a (nSub a b) = b := by
  ext
  apply eq_of_inbounds_of_modEq (nSub a (nSub a b)).val_inbounds b.val_inbounds
  have h1 := wrapVal_modEq M (a.val - (nSub a b).val)
  have h2 := (wrapVal_modEq M (a.val - b.val)).sub_left a.val
  simpa using h1.trans h2

theorem nMul_one {M : ℕ} [NeZero M] (a : IntM M) : nMul a 1 = a := by
  ext
  simpa using wrapVal_eq_self a.val_inbounds

theorem one_nMul {M : ℕ} [NeZero M] (a : IntM M) : nMul 1 a = a := by
  rw [nMul_comm, nMul_one]

/-- Machine equality returning numeric boolean `1` or `0` (`eq_m`, `main.tex:340-341, 441`). -/
def eqM {M : ℕ} [NeZero M] (a b : IntM M) : IntM M :=
  if a = b then 1 else 0

/-- Machine strict less-than returning numeric boolean `1` or `0` (`lt_m`, `main.tex:441`). -/
def ltM {M : ℕ} [NeZero M] (a b : IntM M) : IntM M :=
  if a < b then 1 else 0

/-- Machine numeric conjunction (`andi_m`, `main.tex:340-341, 441`). -/
def andM {M : ℕ} [NeZero M] (a b : IntM M) : IntM M :=
  if a ≠ 0 ∧ b ≠ 0 then 1 else 0

/-- Machine numeric disjunction (`ori_m`, `main.tex:340-341, 441`). -/
def orM {M : ℕ} [NeZero M] (a b : IntM M) : IntM M :=
  if a ≠ 0 ∨ b ≠ 0 then 1 else 0

theorem eqM_eq_zero_iff {M : ℕ} [NeZero M] {a b : IntM M} : eqM a b = 0 ↔ a ≠ b := by
  unfold eqM
  split_ifs with h
  · simp [h, one_ne_zero]
  · simp [h]

theorem eqM_of_eq {M : ℕ} [NeZero M] {a b : IntM M} (h : a = b) : eqM a b = 1 := by
  unfold eqM
  simp [h]

theorem eqM_of_ne {M : ℕ} [NeZero M] {a b : IntM M} (h : a ≠ b) : eqM a b = 0 :=
  eqM_eq_zero_iff.mpr h

theorem eqM_val_bounds {M : ℕ} [NeZero M] (a b : IntM M) :
    0 ≤ (eqM a b).val ∧ (eqM a b).val ≤ 1 := by
  unfold eqM
  split_ifs <;> simp

theorem ltM_eq_zero_iff {M : ℕ} [NeZero M] {a b : IntM M} : ltM a b = 0 ↔ ¬ a < b := by
  unfold ltM
  split_ifs with h
  · simp [h, one_ne_zero]
  · simp [h]

theorem ltM_of_lt {M : ℕ} [NeZero M] {a b : IntM M} (h : a < b) : ltM a b = 1 := by
  unfold ltM
  simp [h]

theorem ltM_of_not_lt {M : ℕ} [NeZero M] {a b : IntM M} (h : ¬ a < b) : ltM a b = 0 :=
  ltM_eq_zero_iff.mpr h

theorem ltM_val_bounds {M : ℕ} [NeZero M] (a b : IntM M) :
    0 ≤ (ltM a b).val ∧ (ltM a b).val ≤ 1 := by
  unfold ltM
  split_ifs <;> simp

theorem andM_eq_zero_iff {M : ℕ} [NeZero M] {a b : IntM M} :
    andM a b = 0 ↔ a = 0 ∨ b = 0 := by
  unfold andM
  split_ifs with h
  · simp [h.1, h.2, one_ne_zero]
  · simp only [true_iff]
    by_contra hne
    push Not at hne
    exact h hne

theorem andM_of_ne_zero {M : ℕ} [NeZero M] {a b : IntM M} (ha : a ≠ 0) (hb : b ≠ 0) :
    andM a b = 1 := by
  unfold andM
  simp [ha, hb]

theorem andM_val_bounds {M : ℕ} [NeZero M] (a b : IntM M) :
    0 ≤ (andM a b).val ∧ (andM a b).val ≤ 1 := by
  unfold andM
  split_ifs <;> simp

theorem orM_eq_zero_iff {M : ℕ} [NeZero M] {a b : IntM M} :
    orM a b = 0 ↔ a = 0 ∧ b = 0 := by
  unfold orM
  split_ifs with h
  · constructor
    · intro h1; exact absurd h1 (one_ne_zero M)
    · rintro ⟨ha, hb⟩; rcases h with h | h <;> contradiction
  · push Not at h
    simp [h.1, h.2]

theorem orM_of_ne_zero_left {M : ℕ} [NeZero M] {a b : IntM M} (ha : a ≠ 0) :
    orM a b = 1 := by
  unfold orM
  simp [ha]

theorem orM_of_ne_zero_right {M : ℕ} [NeZero M] {a b : IntM M} (hb : b ≠ 0) :
    orM a b = 1 := by
  unfold orM
  simp [hb]

theorem orM_val_bounds {M : ℕ} [NeZero M] (a b : IntM M) :
    0 ≤ (orM a b).val ∧ (orM a b).val ≤ 1 := by
  unfold orM
  split_ifs <;> simp

/-- Boolean overflow detector for addition using only machine operations
(`add_overflows`, `main.tex:842-844`). -/
def addOverflows {M : ℕ} (a b : IntM M) : Bool :=
  decide ((b < 0) = (a < 0)) && decide (absM a > nSub (maxIntM M) (absM b))

/-- Exact specification of `addOverflows` (`main.tex:842-844`): returns `true` iff unbounded
integer addition differs from machine wrapping addition. -/
theorem addOverflows_iff {M : ℕ} (a b : IntM M) :
    addOverflows a b = true ↔ a.val + b.val ≠ (nAdd a b).val := by
  unfold addOverflows
  have ha1 := a.lower_le
  have ha2 := a.le_upper
  have hb1 := b.lower_le
  have hb2 := b.le_upper
  have hsub : (nSub (maxIntM M) (absM b)).val = (M : ℤ) - (b.val.natAbs : ℤ) := by
    simp only [val_nSub, val_maxIntM, val_absM]
    apply wrapVal_eq_self
    rw [inbounds_iff]
    omega
  have hlt_iff : absM a > nSub (maxIntM M) (absM b) ↔
      (M : ℤ) - (b.val.natAbs : ℤ) < (a.val.natAbs : ℤ) := by
    change (nSub (maxIntM M) (absM b)).val < (absM a).val ↔ _
    rw [hsub, val_absM]
  simp only [Bool.and_eq_true, decide_eq_true_eq, lt_iff, val_zero, hlt_iff, val_nAdd, ne_eq,
    eq_comm (a := a.val + b.val), wrapVal_eq_iff_inbounds, inbounds_iff]
  by_cases ha : a.val < 0 <;> by_cases hb : b.val < 0 <;>
    simp only [ha, hb, eq_iff_iff, true_iff, false_iff, not_true_eq_false, false_and, true_and] <;>
    omega

/-- Boolean overflow detector for multiplication using only machine operations
(`mul_overflows`, `main.tex:947-948`). -/
def mulOverflows {M : ℕ} (a b : IntM M) : Bool :=
  decide (a ≠ 0) && decide (absM b > divM (maxIntM M) (absM a))

/-- Exact specification of `mulOverflows` (`main.tex:947-948`): returns `true` iff the exact
integer product `a * b` falls outside machine bounds `[-M, M]`. -/
theorem mulOverflows_iff {M : ℕ} (a b : IntM M) :
    mulOverflows a b = true ↔ ¬ inbounds M (a.val * b.val) := by
  unfold mulOverflows
  simp only [Bool.and_eq_true, decide_eq_true_eq, inbounds_iff]
  by_cases ha0 : a = 0
  · subst ha0
    simp
  · have haval : a.val ≠ 0 := fun h ↦ ha0 (IntM.ext h)
    have hpos : 0 < a.val.natAbs := Int.natAbs_pos.mpr haval
    have hdiv_in : inbounds M ((M : ℤ) / (a.val.natAbs : ℤ)) := by
      rw [inbounds_iff]
      have h1 : 0 ≤ (M : ℤ) / (a.val.natAbs : ℤ) :=
        Int.ediv_nonneg (by omega) (by omega)
      have h2 : (M : ℤ) / (a.val.natAbs : ℤ) ≤ (M : ℤ) :=
        Int.ediv_le_self (a.val.natAbs : ℤ) (by omega)
      omega
    have hdiv : (divM (maxIntM M) (absM a)).val = (M : ℤ) / (a.val.natAbs : ℤ) := by
      simp only [divM, val_wrap, val_maxIntM, val_absM]
      exact wrapVal_eq_self hdiv_in
    have hgt : absM b > divM (maxIntM M) (absM a) ↔
        (M : ℤ) / (a.val.natAbs : ℤ) < (b.val.natAbs : ℤ) := by
      change (divM (maxIntM M) (absM a)).val < (absM b).val ↔ _
      rw [hdiv, val_absM]
    rw [hgt]
    simp only [ha0, not_false_eq_true, ne_eq, true_and]
    have hcast : (M : ℤ) / (a.val.natAbs : ℤ) = ((M / a.val.natAbs : ℕ) : ℤ) := rfl
    rw [hcast]
    have hle_iff : b.val.natAbs ≤ M / a.val.natAbs ↔ a.val.natAbs * b.val.natAbs ≤ M := by
      rw [Nat.le_div_iff_mul_le hpos, mul_comm]
    have hmul_abs : -(M : ℤ) ≤ a.val * b.val ∧ a.val * b.val ≤ (M : ℤ) ↔
        a.val.natAbs * b.val.natAbs ≤ M := by
      have hnat : (a.val * b.val).natAbs = a.val.natAbs * b.val.natAbs :=
        Int.natAbs_mul a.val b.val
      omega
    rw [hmul_abs, ← hle_iff]
    omega

end IntM

/-- Fixed four-variable store identifiers of IMP (`varname`, `main.tex:351`). -/
inductive VarName : Type where
  | VA : VarName
  | VB : VarName
  | VC : VarName
  | VD : VarName
  deriving DecidableEq

/-- Memory mapping variable names to values of type `α` (`mem 'a`, `main.tex:351`). -/
abbrev Mem (α : Type u) : Type u :=
  VarName → α

/-- Decidable universal quantification over the 4 IMP variables. -/
instance instDecidableForallVarName {P : VarName → Prop} [∀ v, Decidable (P v)] :
    Decidable (∀ v : VarName, P v) :=
  decidable_of_iff (P .VA ∧ P .VB ∧ P .VC ∧ P .VD)
    ⟨fun ⟨hA, hB, hC, hD⟩ v ↦ by cases v <;> assumption,
     fun h ↦ ⟨h .VA, h .VB, h .VC, h .VD⟩⟩

/-- Decidable existential quantification over the 4 IMP variables. -/
instance instDecidableExistsVarName {P : VarName → Prop} [∀ v, Decidable (P v)] :
    Decidable (∃ v : VarName, P v) :=
  decidable_of_iff (P .VA ∨ P .VB ∨ P .VC ∨ P .VD)
    ⟨fun h ↦ by
      rcases h with h | h | h | h
      · exact ⟨.VA, h⟩
      · exact ⟨.VB, h⟩
      · exact ⟨.VC, h⟩
      · exact ⟨.VD, h⟩,
     fun ⟨v, hv⟩ ↦ by cases v <;> simp [hv]⟩

/-- Syntactic binary operators of IMP (`binop`, `main.tex:352`). -/
inductive BinOp : Type where
  | plus : BinOp
  | minus : BinOp
  | mult : BinOp
  | eq : BinOp
  | lt : BinOp
  | and : BinOp
  | or : BinOp
  deriving DecidableEq

/-- IMP expressions (`expr`, `main.tex:353-354`). -/
inductive Expr (M : ℕ) : Type where
  | const : IntM M → Expr M
  | var : VarName → Expr M
  | binOp : BinOp → Expr M → Expr M → Expr M
  | unknown : Expr M
  deriving DecidableEq

/-- IMP statements (`stmt`, `main.tex:355-357`). -/
inductive Stmt (M : ℕ) : Type where
  | assign : VarName → Expr M → Stmt M
  | assume : Expr M → Stmt M
  | seq : Stmt M → Stmt M → Stmt M
  | loop : Stmt M → Stmt M
  | choice : Stmt M → Stmt M → Stmt M
  deriving DecidableEq

/-- Pointwise additive inverse of a set of machine integers (`set_inverse`, `main.tex:411, 889`). -/
def setInverse {M : ℕ} (s : Set (IntM M)) : Set (IntM M) :=
  { i : IntM M | IntM.negM i ∈ s }

@[simp]
theorem mem_setInverse {M : ℕ} {s : Set (IntM M)} {i : IntM M} :
    i ∈ setInverse s ↔ IntM.negM i ∈ s := by
  rfl

/-- Lifting a binary operation to sets (`lift_binop`, `main.tex:426-427`), reusing Mathlib's
`Set.image2`. -/
abbrev liftBinOp {α : Type u} (op : α → α → α) (a b : Set α) : Set α :=
  Set.image2 op a b

/-- Concrete machine-integer semantics of each syntactic `BinOp` (`concrete_binop`,
`main.tex:440-441`). -/
def concreteBinOp {M : ℕ} [NeZero M] : BinOp → IntM M → IntM M → IntM M
  | .plus => IntM.nAdd
  | .minus => IntM.nSub
  | .mult => IntM.nMul
  | .eq => IntM.eqM
  | .lt => IntM.ltM
  | .and => IntM.andM
  | .or => IntM.orM

@[simp]
theorem concreteBinOp_plus {M : ℕ} [NeZero M] :
    concreteBinOp (M := M) .plus = IntM.nAdd := by rfl

@[simp]
theorem concreteBinOp_minus {M : ℕ} [NeZero M] :
    concreteBinOp (M := M) .minus = IntM.nSub := by rfl

@[simp]
theorem concreteBinOp_mult {M : ℕ} [NeZero M] :
    concreteBinOp (M := M) .mult = IntM.nMul := by rfl

@[simp]
theorem concreteBinOp_eq {M : ℕ} [NeZero M] :
    concreteBinOp (M := M) .eq = IntM.eqM := by rfl

@[simp]
theorem concreteBinOp_lt {M : ℕ} [NeZero M] :
    concreteBinOp (M := M) .lt = IntM.ltM := by rfl

@[simp]
theorem concreteBinOp_and {M : ℕ} [NeZero M] :
    concreteBinOp (M := M) .and = IntM.andM := by rfl

@[simp]
theorem concreteBinOp_or {M : ℕ} [NeZero M] :
    concreteBinOp (M := M) .or = IntM.orM := by rfl

/-- Set-lifted semantics of a syntactic `BinOp` (`lift`, `main.tex:428`). -/
abbrev liftOp {M : ℕ} [NeZero M] (op : BinOp) (a b : Set (IntM M)) : Set (IntM M) :=
  liftBinOp (concreteBinOp (M := M) op) a b

/-- Subtracting two sets of machine integers is contained in adding the first set to the
inverse of the second (`lemma_inv`, `main.tex:890-897`). -/
theorem lemma_inv {M : ℕ} (a b : Set (IntM M)) :
    liftBinOp IntM.nSub a b ⊆ liftBinOp IntM.nAdd a (setInverse b) := by
  rintro r ⟨va, hva, vb, hvb, rfl⟩
  refine ⟨va, hva, IntM.negM vb, ?_, IntM.nAdd_negM_eq_nSub va vb⟩
  simpa using hvb

/-- Set-valued operational semantics of IMP expressions (`osem_expr`, `main.tex:460-463`). -/
def osemExpr {M : ℕ} [NeZero M] (m : Mem (IntM M)) : Expr M → Set (IntM M)
  | .const x => {x}
  | .var v => {m v}
  | .unknown => Set.univ
  | .binOp op x y => liftOp op (osemExpr m x) (osemExpr m y)

@[simp]
theorem osemExpr_const {M : ℕ} [NeZero M] (m : Mem (IntM M)) (x : IntM M) :
    osemExpr m (.const x) = {x} := by
  rfl

@[simp]
theorem osemExpr_var {M : ℕ} [NeZero M] (m : Mem (IntM M)) (v : VarName) :
    osemExpr m (.var v) = {m v} := by
  rfl

@[simp]
theorem osemExpr_unknown {M : ℕ} [NeZero M] (m : Mem (IntM M)) :
    osemExpr m .unknown = Set.univ := by
  rfl

@[simp]
theorem osemExpr_binOp {M : ℕ} [NeZero M] (m : Mem (IntM M)) (op : BinOp) (x y : Expr M) :
    osemExpr m (.binOp op x y) = liftOp op (osemExpr m x) (osemExpr m y) := by
  rfl

/-- Set-valued big-step operational semantics of IMP statements (`osem_stmt`, `main.tex:475-484`),
using Mathlib's `Relation.ReflTransGen` for `Loop`. -/
def osemStmt {M : ℕ} [NeZero M] : Stmt M → Mem (IntM M) → Set (Mem (IntM M))
  | .assign v e, m0 =>
      { mf | mf v ∈ osemExpr m0 e ∧ ∀ w, w ≠ v → mf w = m0 w }
  | .seq a b, m0 =>
      { mf | ∃ m1, m1 ∈ osemStmt a m0 ∧ mf ∈ osemStmt b m1 }
  | .choice a b, m0 =>
      osemStmt a m0 ∪ osemStmt b m0
  | .assume e, m0 =>
      { mf | m0 = mf ∧ ∃ x : IntM M, x ≠ 0 ∧ x ∈ osemExpr m0 e }
  | .loop a, m0 =>
      { mf | Relation.ReflTransGen (fun m1 m2 ↦ m2 ∈ osemStmt a m1) m0 mf }

theorem mem_osemStmt_assign {M : ℕ} [NeZero M] {v : VarName} {e : Expr M}
    {m0 mf : Mem (IntM M)} :
    mf ∈ osemStmt (.assign v e) m0 ↔ mf v ∈ osemExpr m0 e ∧ ∀ w, w ≠ v → mf w = m0 w := by
  rfl

theorem mem_osemStmt_seq {M : ℕ} [NeZero M] {a b : Stmt M} {m0 mf : Mem (IntM M)} :
    mf ∈ osemStmt (.seq a b) m0 ↔ ∃ m1, m1 ∈ osemStmt a m0 ∧ mf ∈ osemStmt b m1 := by
  rfl

theorem mem_osemStmt_choice {M : ℕ} [NeZero M] {a b : Stmt M} {m0 mf : Mem (IntM M)} :
    mf ∈ osemStmt (.choice a b) m0 ↔ mf ∈ osemStmt a m0 ∨ mf ∈ osemStmt b m0 := by
  rfl

theorem mem_osemStmt_assume {M : ℕ} [NeZero M] {e : Expr M} {m0 mf : Mem (IntM M)} :
    mf ∈ osemStmt (.assume e) m0 ↔ m0 = mf ∧ ∃ x : IntM M, x ≠ 0 ∧ x ∈ osemExpr m0 e := by
  rfl

theorem mem_osemStmt_loop {M : ℕ} [NeZero M] {a : Stmt M} {m0 mf : Mem (IntM M)} :
    mf ∈ osemStmt (.loop a) m0 ↔
      Relation.ReflTransGen (fun m1 m2 ↦ m2 ∈ osemStmt a m1) m0 mf := by
  rfl

/-- Stability of a predicate under reflexive-transitive closure (`simplified_stable_on_closure`,
`main.tex:1530-1532`). -/
theorem stable_on_closure {α : Type u} (r : α → α → Prop) (p : Set α)
    (hstep : ∀ ⦃x y : α⦄, x ∈ p → r x y → y ∈ p) :
    ∀ ⦃x y : α⦄, x ∈ p → Relation.ReflTransGen r x y → y ∈ p := by
  intro x y hx hxy
  induction hxy with
  | refl => exact hx
  | tail _ hstep' ih => exact hstep ih hstep'

end Papers.arxiv_2107_09472

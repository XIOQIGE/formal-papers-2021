module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Fedor V. Fomin, Petr
   A. Golovach, Nidhi Purohit, Kirill Simonov, "FPT Approximation for Fair Minimum-Load
   Clustering", arXiv:2107.09481, https://arxiv.org/abs/2107.09481. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09481.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distance Rounding and Costly-Point Profiles

Formalizes the geometric distance rounding, cheap/costly classification, and
costly-point profile counting from Section 3 (`sec:assignment`, Observations 1–4,
including `obs:z-values`) of `arXiv:2107.09481`.

## Main definitions

* `DistClass`: distance class index (`none` for zero distance, `some t` for
  $d_t = (1 + \epsilon)^t \epsilon^2 B$).
* `classDist`, `roundExp`, `distClassOf`, `roundedDist`: rounded distance $\hat{d}$.
* `roundedAssignLoad`, `roundedAssignCost`: load and cost under $\hat{d}$.
* `IsCostly`, `IsCheap`: costly ($\hat{d} \ge \epsilon^2 B$) and cheap
  ($\hat{d} < \epsilon^2 B$) predicates.
* `maxCostlyClass`, `costlyCap`, `CostlyProfile`: upper bound $\Delta$, per-center
  costly-point capacity, and the finite space of costly-count guesses $z_{i,t,g}$.

## Main results

* `dist_le_roundedDist_and_le_mul` (Observation 1, `main.tex:562–564`):
  $d(p, c) \le \hat{d}(p, c) \le (1 + \epsilon) d(p, c)$ for all $p, c$ (including $d = 0$).
* `roundedAssignCost_le_of_assignCost_le` and `assignCost_le_of_roundedAssignCost_le`
  (Observation 2, `main.tex:568–570`): feasibility transfer between $I$ and $I'$.
* `isCheap_classDist_iff` and `isCostly_classDist_iff` (Observation 3, `main.tex:576–578`):
  $t < 0 \iff$ cheap and $t \ge 0 \iff$ costly.
* `card_costlyProfile_eq` and `card_costlyProfile_le_rpow`
  (Observation 4 / `obs:z-values`, `main.tex:582–584`): exact and asymptotic
  $(1/\epsilon)^{O((k\ell/\epsilon)\log(1/\epsilon))}$ bound on distinct $z$-choices.
-/

public section

namespace Papers.arxiv_2107_09481

/-- Distance class label: `none` represents zero distance ($d(p, c) = 0$), and `some t`
represents positive distance class $t \in \mathbb{Z}$ with value $d_t = (1 + \epsilon)^t
\epsilon^2 B$. -/
abbrev DistClass : Type := Option ℤ

/-- Value of positive distance class `t`: $d_t = (1 + \epsilon)^t \epsilon^2 B$. -/
noncomputable def classDist (ε B : ℝ) (t : ℤ) : ℝ :=
  (1 + ε) ^ t * ε ^ 2 * B

/-- Explicit formula for `classDist`. -/
theorem classDist_eq (ε B : ℝ) (t : ℤ) :
    classDist ε B t = (1 + ε) ^ t * ε ^ 2 * B := by rfl

/-- `classDist ε B t` is strictly positive whenever `0 < ε` and `0 < B`. -/
theorem classDist_pos {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B) (t : ℤ) :
    0 < classDist ε B t := by
  unfold classDist
  have h1 : 0 < 1 + ε := by linarith
  positivity

/-- `classDist ε B t` is nonnegative whenever `0 ≤ ε` and `0 ≤ B`. -/
theorem classDist_nonneg {ε B : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B) (t : ℤ) :
    0 ≤ classDist ε B t := by
  unfold classDist
  have h1 : 0 ≤ 1 + ε := by linarith
  positivity

/-- Real value associated to a `DistClass` label (`0` for `none`, `classDist ε B t` for
`some t`). -/
noncomputable def distClassVal (ε B : ℝ) : DistClass → ℝ
  | none => 0
  | some t => classDist ε B t

/-- Equation lemma for `distClassVal` on `none`. -/
@[simp]
theorem distClassVal_none (ε B : ℝ) : distClassVal ε B none = 0 := by rfl

/-- Equation lemma for `distClassVal` on `some t`. -/
@[simp]
theorem distClassVal_some (ε B : ℝ) (t : ℤ) : distClassVal ε B (some t) = classDist ε B t := by
  rfl

/-- `distClassVal ε B` is nonnegative whenever `0 ≤ ε` and `0 ≤ B`. -/
theorem distClassVal_nonneg {ε B : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B) (d : DistClass) :
    0 ≤ distClassVal ε B d := by
  cases d with
  | none => exact le_rfl
  | some t => exact classDist_nonneg hε hB t

/-- Rounding exponent $t = \lceil \log_{1+\epsilon}(x / (\epsilon^2 B)) \rceil$ for positive
distance `x > 0`. -/
noncomputable def roundExp (ε B x : ℝ) : ℤ :=
  ⌈Real.log (x / (ε ^ 2 * B)) / Real.log (1 + ε)⌉

/-- Distance class assigned to a nonnegative real distance `x`: `none` if `x ≤ 0`, else
`some (roundExp ε B x)`. -/
noncomputable def distClassOf (ε B x : ℝ) : DistClass :=
  if x ≤ 0 then none else some (roundExp ε B x)

/-- Rounded distance $\hat{d}(x)$ associated to `x`, equal to `0` when `x ≤ 0` and
$d_{\lceil \log_{1+\epsilon}(x / (\epsilon^2 B)) \rceil}$ when `x > 0`. -/
noncomputable def roundedDist (ε B x : ℝ) : ℝ :=
  distClassVal ε B (distClassOf ε B x)

/-- Explicit relation between `roundedDist`, `distClassVal`, and `distClassOf`. -/
theorem roundedDist_eq_distClassVal (ε B x : ℝ) :
    roundedDist ε B x = distClassVal ε B (distClassOf ε B x) := by rfl

/-- Rounded distance is zero at `0`. -/
@[simp]
theorem roundedDist_zero (ε B : ℝ) : roundedDist ε B 0 = 0 := by
  simp [roundedDist, distClassOf, distClassVal]

/-- Rounded distance is nonnegative whenever `0 ≤ ε` and `0 ≤ B`. -/
theorem roundedDist_nonneg {ε B : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B) (x : ℝ) :
    0 ≤ roundedDist ε B x :=
  distClassVal_nonneg hε hB _

private theorem exp_mul_log_eq_zpow {a : ℝ} (ha : 0 < a) (t : ℤ) :
    Real.exp ((t : ℝ) * Real.log a) = a ^ t := by
  rw [mul_comm, ← Real.rpow_def_of_pos ha, Real.rpow_intCast]

/-- **Observation 1, lower bound (`main.tex:562–564`)**: for `0 < ε`, `0 < B`, and `0 ≤ x`,
$x \le \hat{d}(x)$. -/
theorem le_roundedDist {ε B x : ℝ} (hε : 0 < ε) (hB : 0 < B) (hx : 0 ≤ x) :
    x ≤ roundedDist ε B x := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp
  · have hnot : ¬ x ≤ 0 := not_le.mpr hxpos
    simp only [roundedDist, distClassOf, hnot, ↓reduceIte, distClassVal, classDist, roundExp]
    have h1 : (1 : ℝ) < 1 + ε := by linarith
    have hlog : 0 < Real.log (1 + ε) := Real.log_pos h1
    have hden : 0 < ε ^ 2 * B := by positivity
    have hq : 0 < x / (ε ^ 2 * B) := div_pos hxpos hden
    set r : ℝ := Real.log (x / (ε ^ 2 * B)) / Real.log (1 + ε)
    have hceil : r ≤ (⌈r⌉ : ℝ) := Int.le_ceil r
    have hmul : Real.log (x / (ε ^ 2 * B)) ≤ (⌈r⌉ : ℝ) * Real.log (1 + ε) := by
      have := mul_le_mul_of_nonneg_right hceil hlog.le
      rwa [div_mul_cancel₀ _ hlog.ne'] at this
    have hexp : x / (ε ^ 2 * B) ≤ (1 + ε) ^ (⌈r⌉ : ℤ) := by
      have := Real.exp_le_exp.mpr hmul
      rwa [Real.exp_log hq, exp_mul_log_eq_zpow (by linarith : 0 < 1 + ε)] at this
    have := (div_le_iff₀ hden).mp hexp
    linarith

/-- **Observation 1, upper bound (`main.tex:562–564`)**: for `0 < ε`, `0 < B`, and `0 ≤ x`,
$\hat{d}(x) \le (1 + \epsilon) x$. -/
theorem roundedDist_le_mul {ε B x : ℝ} (hε : 0 < ε) (hB : 0 < B) (hx : 0 ≤ x) :
    roundedDist ε B x ≤ (1 + ε) * x := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp
  · have hnot : ¬ x ≤ 0 := not_le.mpr hxpos
    simp only [roundedDist, distClassOf, hnot, ↓reduceIte, distClassVal, classDist, roundExp]
    have h1 : (1 : ℝ) < 1 + ε := by linarith
    have h1pos : 0 < 1 + ε := by linarith
    have hlog : 0 < Real.log (1 + ε) := Real.log_pos h1
    have hden : 0 < ε ^ 2 * B := by positivity
    have hq : 0 < x / (ε ^ 2 * B) := div_pos hxpos hden
    set r : ℝ := Real.log (x / (ε ^ 2 * B)) / Real.log (1 + ε)
    have hlt : (⌈r⌉ : ℝ) < r + 1 := Int.ceil_lt_add_one r
    have hmul : (⌈r⌉ : ℝ) * Real.log (1 + ε) <
        Real.log (x / (ε ^ 2 * B)) + Real.log (1 + ε) := by
      have := mul_lt_mul_of_pos_right hlt hlog
      rwa [add_mul, one_mul, div_mul_cancel₀ _ hlog.ne'] at this
    have hexp : (1 + ε) ^ (⌈r⌉ : ℤ) < (x / (ε ^ 2 * B)) * (1 + ε) := by
      have := Real.exp_lt_exp.mpr hmul
      rw [Real.exp_add, Real.exp_log hq, Real.exp_log h1pos,
        exp_mul_log_eq_zpow h1pos] at this
      exact this
    have hfin := mul_lt_mul_of_pos_right hexp hden
    rw [mul_right_comm, div_mul_cancel₀ _ hden.ne'] at hfin
    nlinarith

section RoundedAssignments

variable {X : Type*} [PseudoMetricSpace X]

/-- **Observation 1 (`main.tex:562–564`)**: for every `p, c` in a metric space,
$d(p, c) \le \hat{d}(p, c) \le (1 + \epsilon) d(p, c)$. -/
theorem dist_le_roundedDist_and_le_mul {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B) (p c : X) :
    dist p c ≤ roundedDist ε B (dist p c) ∧
      roundedDist ε B (dist p c) ≤ (1 + ε) * dist p c :=
  ⟨le_roundedDist hε hB dist_nonneg, roundedDist_le_mul hε hB dist_nonneg⟩

/-- Center load under the rounded distance $\hat{d}$. -/
noncomputable def roundedAssignLoad [DecidableEq X] (ε B : ℝ) (P : Finset X) (φ : X → X)
    (c : X) : ℝ :=
  ∑ x ∈ assignedPoints P φ c, roundedDist ε B (dist x c)

/-- Explicit sum formula for `roundedAssignLoad`. -/
theorem roundedAssignLoad_eq_sum [DecidableEq X] (ε B : ℝ) (P : Finset X) (φ : X → X) (c : X) :
    roundedAssignLoad ε B P φ c =
      ∑ x ∈ assignedPoints P φ c, roundedDist ε B (dist x c) := by rfl

/-- `roundedAssignLoad` is nonnegative. -/
theorem roundedAssignLoad_nonneg [DecidableEq X] {ε B : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (P : Finset X) (φ : X → X) (c : X) :
    0 ≤ roundedAssignLoad ε B P φ c :=
  Finset.sum_nonneg fun _ _ ↦ roundedDist_nonneg hε hB _

/-- Minimum-load cost of an assignment `φ` under the rounded distance $\hat{d}$. -/
noncomputable def roundedAssignCost [DecidableEq X] (ε B : ℝ) (P C : Finset X) (φ : X → X) : ℝ :=
  if h : C.Nonempty then C.sup' h (roundedAssignLoad ε B P φ) else 0

/-- For nonempty `C`, `roundedAssignCost ≤ R` iff every center's rounded load is at most `R`. -/
theorem roundedAssignCost_le_iff [DecidableEq X] {ε B : ℝ} {P C : Finset X} (hC : C.Nonempty)
    (φ : X → X) {R : ℝ} :
    roundedAssignCost ε B P C φ ≤ R ↔ ∀ c ∈ C, roundedAssignLoad ε B P φ c ≤ R := by
  simp only [roundedAssignCost, hC, ↓reduceDIte, Finset.sup'_le_iff]

/-- Original load is bounded by rounded load. -/
theorem assignLoad_le_roundedAssignLoad [DecidableEq X] {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B)
    (P : Finset X) (φ : X → X) (c : X) :
    assignLoad P φ c ≤ roundedAssignLoad ε B P φ c := by
  rw [assignLoad_eq_sum, roundedAssignLoad_eq_sum]
  exact Finset.sum_le_sum fun x _ ↦ le_roundedDist hε hB dist_nonneg

/-- Rounded load is at most `(1 + ε)` times original load. -/
theorem roundedAssignLoad_le_mul_assignLoad [DecidableEq X] {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B)
    (P : Finset X) (φ : X → X) (c : X) :
    roundedAssignLoad ε B P φ c ≤ (1 + ε) * assignLoad P φ c := by
  rw [roundedAssignLoad_eq_sum, assignLoad_eq_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ ↦ roundedDist_le_mul hε hB dist_nonneg

/-- **Observation 2, part 1 (`main.tex:568–570`)**: a budget-`B` assignment for `I` has rounded
cost at most `(1 + ε) B` in `I'`. -/
theorem roundedAssignCost_le_of_assignCost_le [DecidableEq X] {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B)
    {P C : Finset X} {φ : X → X} (h : assignCost P C φ ≤ B) :
    roundedAssignCost ε B P C φ ≤ (1 + ε) * B := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp only [roundedAssignCost, Finset.not_nonempty_empty, ↓reduceDIte]
    positivity
  · rw [roundedAssignCost_le_iff hC]
    intro c hc
    have hload : assignLoad P φ c ≤ B := le_trans (assignLoad_le_assignCost P C φ hc) h
    exact le_trans (roundedAssignLoad_le_mul_assignLoad hε hB P φ c)
      (mul_le_mul_of_nonneg_left hload (by linarith))

/-- **Observation 2, part 2 (`main.tex:568–570`)**: an assignment of cost at most `(1 + ε) B` in
`I'` has original cost at most `(1 + ε) B` in `I`. -/
theorem assignCost_le_of_roundedAssignCost_le [DecidableEq X] {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B)
    {P C : Finset X} {φ : X → X} (h : roundedAssignCost ε B P C φ ≤ (1 + ε) * B) :
    assignCost P C φ ≤ (1 + ε) * B := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · rw [assignCost_empty]
    positivity
  · rw [assignCost_le_iff hC]
    intro c hc
    have hr : roundedAssignLoad ε B P φ c ≤ (1 + ε) * B :=
      (roundedAssignCost_le_iff hC φ).mp h c hc
    exact le_trans (assignLoad_le_roundedAssignLoad hε hB P φ c) hr

end RoundedAssignments

section CheapCostly

/-- A rounded distance value `dhat` is *costly* if $\hat{d} \ge \epsilon^2 B$. -/
def IsCostly (ε B dhat : ℝ) : Prop :=
  ε ^ 2 * B ≤ dhat

/-- A rounded distance value `dhat` is *cheap* if $\hat{d} < \epsilon^2 B$. -/
def IsCheap (ε B dhat : ℝ) : Prop :=
  dhat < ε ^ 2 * B

/-- Zero distance is always cheap when `0 < ε` and `0 < B`. -/
theorem isCheap_zero {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B) : IsCheap ε B 0 := by
  unfold IsCheap
  positivity

/-- **Observation 3, cheap direction (`main.tex:576–578`)**: a positive distance class `t` is
cheap iff `t < 0`. -/
theorem isCheap_classDist_iff {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B) (t : ℤ) :
    IsCheap ε B (classDist ε B t) ↔ t < 0 := by
  unfold IsCheap classDist
  have hden : 0 < ε ^ 2 * B := by positivity
  have h1 : (1 : ℝ) < 1 + ε := by linarith
  rw [mul_assoc, mul_lt_iff_lt_one_left hden]
  constructor
  · intro h
    by_contra hge
    have h0 : (0 : ℤ) ≤ t := not_lt.mp hge
    have hge1 : (1 : ℝ) ≤ (1 + ε) ^ t := one_le_zpow₀ h1.le h0
    linarith
  · intro ht
    have hlt : (1 + ε) ^ t < (1 + ε) ^ (0 : ℤ) := zpow_lt_zpow_right₀ h1 ht
    simpa using hlt

/-- **Observation 3, costly direction (`main.tex:576–578`)**: a positive distance class `t` is
costly iff `0 ≤ t`. -/
theorem isCostly_classDist_iff {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B) (t : ℤ) :
    IsCostly ε B (classDist ε B t) ↔ 0 ≤ t := by
  have hneg : IsCostly ε B (classDist ε B t) ↔ ¬ IsCheap ε B (classDist ε B t) := by
    unfold IsCostly IsCheap; exact not_lt.symm
  rw [hneg, isCheap_classDist_iff hε hB, not_lt]

/-- Maximum number of costly points assignable to any single center in a budget-`(1 + ε) B`
solution: $\lfloor (1 + \epsilon) / \epsilon^2 \rfloor$. -/
noncomputable def costlyCap (ε : ℝ) : ℕ :=
  ⌊(1 + ε) / ε ^ 2⌋₊

/-- Upper bound $\Delta(\epsilon) = \lceil \log_{1+\epsilon}((1 + \epsilon)/\epsilon^2) \rceil$ on
the maximum costly distance class index `t` with $d_t \le (1 + \epsilon) B$. -/
noncomputable def maxCostlyClass (ε : ℝ) : ℕ :=
  ⌈Real.log ((1 + ε) / ε ^ 2) / Real.log (1 + ε)⌉₊

/-- Every positive distance class `t` with $d_t \le (1 + \epsilon) B$ satisfies
`t ≤ maxCostlyClass ε`. -/
theorem le_maxCostlyClass_of_classDist_le {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B) {t : ℤ}
    (hle : classDist ε B t ≤ (1 + ε) * B) :
    t ≤ (maxCostlyClass ε : ℤ) := by
  have h1 : (1 : ℝ) < 1 + ε := by linarith
  have h1pos : 0 < 1 + ε := by linarith
  have hlog : 0 < Real.log (1 + ε) := Real.log_pos h1
  have hden : 0 < ε ^ 2 * B := by positivity
  have hzpow : (1 + ε) ^ t ≤ (1 + ε) / ε ^ 2 := by
    unfold classDist at hle
    have hmul : (1 + ε) ^ t * (ε ^ 2 * B) ≤ (1 + ε) * B := by linarith
    have hdiv : (1 + ε) ^ t ≤ ((1 + ε) * B) / (ε ^ 2 * B) := (le_div_iff₀ hden).mpr hmul
    rwa [mul_div_mul_right _ _ hB.ne'] at hdiv
  have hlogle : (t : ℝ) * Real.log (1 + ε) ≤ Real.log ((1 + ε) / ε ^ 2) := by
    have hpos : 0 < (1 + ε) ^ t := by positivity
    have := Real.log_le_log hpos hzpow
    rwa [Real.log_zpow] at this
  have hreal : (t : ℝ) ≤ Real.log ((1 + ε) / ε ^ 2) / Real.log (1 + ε) :=
    (le_div_iff₀ hlog).mpr hlogle
  have hnat : (t : ℝ) ≤ (maxCostlyClass ε : ℝ) := le_trans hreal (Nat.le_ceil _)
  exact_mod_cast hnat

/-- For `0 < ε` and `0 < B`, if a center has rounded load at most `(1 + ε) B`, then any subset `S`
of costly points assigned to it has cardinality at most `costlyCap ε`. -/
theorem card_costly_subset_le {X : Type*} [PseudoMetricSpace X] [DecidableEq X] {ε B : ℝ}
    (hε : 0 < ε) (hB : 0 < B) {P S : Finset X} {φ : X → X} {c : X}
    (hS : S ⊆ assignedPoints P φ c)
    (hcostly : ∀ p ∈ S, IsCostly ε B (roundedDist ε B (dist p c)))
    (hload : roundedAssignLoad ε B P φ c ≤ (1 + ε) * B) :
    S.card ≤ costlyCap ε := by
  have hsum : (S.card : ℝ) * (ε ^ 2 * B) ≤ roundedAssignLoad ε B P φ c := by
    rw [roundedAssignLoad_eq_sum]
    calc (S.card : ℝ) * (ε ^ 2 * B)
        = ∑ _p ∈ S, (ε ^ 2 * B) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S, roundedDist ε B (dist p c) :=
          Finset.sum_le_sum fun p hp ↦ hcostly p hp
      _ ≤ ∑ p ∈ assignedPoints P φ c, roundedDist ε B (dist p c) :=
          Finset.sum_le_sum_of_subset_of_nonneg hS
            fun _ _ _ ↦ roundedDist_nonneg hε.le hB.le _
  have hmul : (S.card : ℝ) * (ε ^ 2 * B) ≤ (1 + ε) * B := le_trans hsum hload
  have hden : 0 < ε ^ 2 * B := by positivity
  have hle : (S.card : ℝ) ≤ (1 + ε) / ε ^ 2 := by
    have hdiv : (S.card : ℝ) ≤ ((1 + ε) * B) / (ε ^ 2 * B) := (le_div_iff₀ hden).mpr hmul
    rwa [mul_div_mul_right _ _ hB.ne'] at hdiv
  exact Nat.le_floor hle

/-- For `0 < ε ≤ 1`, `(1 + ε) / ε^2 ≤ 2 / ε^2` (as stated in `main.tex:574`). -/
theorem costlyCap_le_two_div_sq {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (costlyCap ε : ℝ) ≤ 2 / ε ^ 2 := by
  have hpos : (0 : ℝ) ≤ (1 + ε) / ε ^ 2 := by positivity
  have h1 : (costlyCap ε : ℝ) ≤ (1 + ε) / ε ^ 2 := Nat.floor_le hpos
  have h2 : (1 + ε) / ε ^ 2 ≤ 2 / ε ^ 2 := by
    gcongr
    linarith
  exact le_trans h1 h2

/-- Finite guessing space of costly-point count profiles
$\{z_{i,t,g} : c_i \in C,\; 0 \le t \le \Delta,\; g \in [\ell]\}$ with
$0 \le z_{i,t,g} \le \lfloor (1 + \epsilon) / \epsilon^2 \rfloor$. -/
abbrev CostlyProfile {X : Type*} (C : Finset X) (ℓ : ℕ) (ε : ℝ) : Type _ :=
  C → Fin (maxCostlyClass ε + 1) → Fin ℓ → Fin (costlyCap ε + 1)

/-- Exact cardinality of `CostlyProfile C ℓ ε`. -/
theorem card_costlyProfile_eq {X : Type*} [DecidableEq X] (C : Finset X) (ℓ : ℕ) (ε : ℝ) :
    Fintype.card (CostlyProfile C ℓ ε) =
      (costlyCap ε + 1) ^ (C.card * (maxCostlyClass ε + 1) * ℓ) := by
  simp only [CostlyProfile, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  rw [← pow_mul, ← pow_mul]
  congr 1
  ring

/-- Upper bound `maxCostlyClass ε + 1 ≤ (8 / ε) * Real.log (1 / ε)` for `0 < ε ≤ 1 / 2`. -/
theorem maxCostlyClass_add_one_le {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    (maxCostlyClass ε + 1 : ℝ) ≤ (8 / ε) * Real.log (1 / ε) := by
  have hinv2 : (2 : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ hε]
    linarith
  have hlog2_le : Real.log 2 ≤ Real.log (1 / ε) := Real.log_le_log (by norm_num) hinv2
  have hlog2_pos : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog_inv_ge : (1 / 2 : ℝ) ≤ Real.log (1 / ε) := le_trans hlog2_pos hlog2_le
  have hlog_eps : ε / 2 ≤ Real.log (1 + ε) := by
    have hpos : 0 < 1 + ε := by linarith
    have h1 := Real.one_sub_inv_le_log_of_pos hpos
    have hsub : 1 - (1 + ε)⁻¹ = ε / (1 + ε) := by
      field_simp
      ring
    have h2 : ε / 2 ≤ ε / (1 + ε) := by
      rw [div_le_div_iff₀ (by norm_num) hpos]
      nlinarith
    linarith
  have hnum : Real.log ((1 + ε) / ε ^ 2) ≤ 3 * Real.log (1 / ε) := by
    have hle : (1 + ε) / ε ^ 2 ≤ 2 * (1 / ε) ^ 2 := by
      rw [one_div, inv_pow, ← div_eq_mul_inv]
      gcongr
      linarith
    have hpos1 : 0 < (1 + ε) / ε ^ 2 := by positivity
    calc Real.log ((1 + ε) / ε ^ 2)
        ≤ Real.log (2 * (1 / ε) ^ 2) := Real.log_le_log hpos1 hle
      _ = Real.log 2 + 2 * Real.log (1 / ε) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          ring
      _ ≤ 3 * Real.log (1 / ε) := by linarith
  have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hquot : Real.log ((1 + ε) / ε ^ 2) / Real.log (1 + ε) ≤ (6 / ε) * Real.log (1 / ε) := by
    rw [div_le_iff₀ hlog_pos]
    calc Real.log ((1 + ε) / ε ^ 2)
        ≤ 3 * Real.log (1 / ε) := hnum
      _ = (6 / ε) * Real.log (1 / ε) * (ε / 2) := by field_simp; ring
      _ ≤ (6 / ε) * Real.log (1 / ε) * Real.log (1 + ε) := by
          gcongr
  have hceil : (maxCostlyClass ε : ℝ) ≤ (6 / ε) * Real.log (1 / ε) + 1 := by
    unfold maxCostlyClass
    by_cases hnn : 0 ≤ Real.log ((1 + ε) / ε ^ 2) / Real.log (1 + ε)
    · have hlt := Nat.ceil_lt_add_one hnn
      linarith
    · have h0 : ⌈Real.log ((1 + ε) / ε ^ 2) / Real.log (1 + ε)⌉₊ = 0 :=
        Nat.ceil_eq_zero.mpr (le_of_not_ge hnn)
      rw [h0]
      simp only [Nat.cast_zero]
      have : 0 ≤ (6 / ε) * Real.log (1 / ε) := by positivity
      linarith
  have h2le : (2 : ℝ) ≤ (2 / ε) * Real.log (1 / ε) := by
    have h2e : (4 : ℝ) ≤ 2 / ε := by
      rw [le_div_iff₀ hε]
      linarith
    nlinarith
  have hsplit : (6 / ε) * Real.log (1 / ε) + (2 / ε) * Real.log (1 / ε) =
      (8 / ε) * Real.log (1 / ε) := by ring
  linarith

/-- **Observation 4 (`obs:z-values`, `main.tex:582–584`)**: for `0 < ε ≤ 1 / 2`, the number of
distinct choices for the costly-point count variables $\{z_{i,t,g}\}$ is at most
$(1/\epsilon)^{32 (k \ell / \epsilon) \log(1/\epsilon)} =
(1/\epsilon)^{O((k\ell/\epsilon)\log(1/\epsilon))}$. -/
theorem card_costlyProfile_le_rpow {X : Type*} [DecidableEq X] (C : Finset X) (ℓ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    (Fintype.card (CostlyProfile C ℓ ε) : ℝ) ≤
      (1 / ε) ^ (32 * ((C.card : ℝ) * (ℓ : ℝ) / ε) * Real.log (1 / ε)) := by
  rw [card_costlyProfile_eq, Nat.cast_pow]
  have hinv_ge : (2 : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ hε]
    linarith
  have hinv_pos : (0 : ℝ) < 1 / ε := by positivity
  have hbase : (costlyCap ε + 1 : ℝ) ≤ (1 / ε) ^ (4 : ℕ) := by
    have hc : (costlyCap ε : ℝ) ≤ 2 / ε ^ 2 := costlyCap_le_two_div_sq hε (by linarith)
    have hsq : (1 : ℝ) ≤ 1 / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have h3 : (3 : ℝ) / ε ^ 2 ≤ (1 / ε) ^ (4 : ℕ) := by
      have h4 : (4 : ℝ) ≤ (1 / ε) ^ (2 : ℕ) := by nlinarith
      calc (3 : ℝ) / ε ^ 2 = 3 * (1 / ε) ^ (2 : ℕ) := by field_simp
        _ ≤ (1 / ε) ^ (2 : ℕ) * (1 / ε) ^ (2 : ℕ) := by nlinarith
        _ = (1 / ε) ^ (4 : ℕ) := by ring
    have hadd : (2 : ℝ) / ε ^ 2 + 1 / ε ^ 2 = 3 / ε ^ 2 := by ring
    linarith
  have hexp_le : (4 : ℝ) * ((C.card * (maxCostlyClass ε + 1) * ℓ : ℕ) : ℝ) ≤
      32 * ((C.card : ℝ) * (ℓ : ℝ) / ε) * Real.log (1 / ε) := by
    have hΔ := maxCostlyClass_add_one_le hε hε2
    push_cast
    calc (4 : ℝ) * ((C.card : ℝ) * ((maxCostlyClass ε : ℝ) + 1) * (ℓ : ℝ))
        = 4 * ((C.card : ℝ) * (ℓ : ℝ)) * ((maxCostlyClass ε : ℝ) + 1) := by ring
      _ ≤ 4 * ((C.card : ℝ) * (ℓ : ℝ)) * ((8 / ε) * Real.log (1 / ε)) :=
          mul_le_mul_of_nonneg_left hΔ (by positivity)
      _ = 32 * ((C.card : ℝ) * (ℓ : ℝ) / ε) * Real.log (1 / ε) := by ring
  calc ((costlyCap ε + 1 : ℕ) : ℝ) ^ (C.card * (maxCostlyClass ε + 1) * ℓ)
      ≤ ((1 / ε) ^ (4 : ℕ)) ^ (C.card * (maxCostlyClass ε + 1) * ℓ) := by
        gcongr
        exact_mod_cast hbase
    _ = (1 / ε) ^ (4 * (C.card * (maxCostlyClass ε + 1) * ℓ)) := by rw [← pow_mul]
    _ = (1 / ε) ^ ((4 * (C.card * (maxCostlyClass ε + 1) * ℓ) : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
    _ ≤ (1 / ε) ^ (32 * ((C.card : ℝ) * (ℓ : ℝ) / ε) * Real.log (1 / ε)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by linarith)
        exact_mod_cast hexp_le

end CheapCostly

end Papers.arxiv_2107_09481

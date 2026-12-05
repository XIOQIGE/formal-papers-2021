/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz H. Bauschke, Shambhavi Singh, Xianfu
   Wang, "Finding best approximation pairs for two intersections of closed convex sets",
   arXiv:2102.13194, https://arxiv.org/abs/2102.13194. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13194.Operators
public import Papers.arxiv_2102_13194.Problem

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.PSeries

/-!
# Algorithms for Best Approximation Pairs of Intersections of Closed Convex Sets

This module formalizes all five algorithmic frameworks studied in Section 3 of Bauschke, Singh,
and Wang, *Finding best approximation pairs for two intersections of closed convex sets*
(`arXiv:2102.13194`), together with their parameter conditions, canonical schedules, and exact
connections to the closed-form proximal and subgradient operators derived in Section 4.

## Main declarations

* **Section 3.1 (Aharoni--Censor--Jiang, ACJ)**: `Papers.«arxiv-2102.13194».IsACJStepSize`,
  `Papers.«arxiv-2102.13194».IsACJCountSeq`,
  `Papers.«arxiv-2102.13194».isACJStepSize_one_div_add_one`,
  `Papers.«arxiv-2102.13194».acjDefaultCount`, `Papers.«arxiv-2102.13194».acjInnerOp`,
  `Papers.«arxiv-2102.13194».acjStep`, `Papers.«arxiv-2102.13194».acjSeq`,
  `Papers.«arxiv-2102.13194».acjFixedAnchor`, and `Papers.«arxiv-2102.13194».acjDynamicSeq`.
* **Section 3.2 (Douglas--Rachford, DR)**: `Papers.«arxiv-2102.13194».drMean`,
  `Papers.«arxiv-2102.13194».drProxStep`, `Papers.«arxiv-2102.13194».drStep`,
  `Papers.«arxiv-2102.13194».drSeq`, `Papers.«arxiv-2102.13194».drProxStep_some`,
  `Papers.«arxiv-2102.13194».drProxStep_none_one`, and
  `Papers.«arxiv-2102.13194».drProxStep_none_two`.
* **Section 3.3 (Dual Proximal Gradient & Fast DPG, DPG / FDPG)**:
  `Papers.«arxiv-2102.13194».dpgSum`, `Papers.«arxiv-2102.13194».dpgPrimal`,
  `Papers.«arxiv-2102.13194».dpgStep`, `Papers.«arxiv-2102.13194».dpgSeq`,
  `Papers.«arxiv-2102.13194».dpgPrimalSeq`, `Papers.«arxiv-2102.13194».fistaCoeff`,
  `Papers.«arxiv-2102.13194».fdpgStep`, `Papers.«arxiv-2102.13194».fdpgSeq`, and
  `Papers.«arxiv-2102.13194».fdpgPrimalSeq`.
* **Section 3.4 (Proximal Distance Algorithm & Accelerated PDA, PDA / accPDA)**:
  `Papers.«arxiv-2102.13194».pdaSchedule`, `Papers.«arxiv-2102.13194».pdaAvgProj`,
  `Papers.«arxiv-2102.13194».pdaStep`, `Papers.«arxiv-2102.13194».pdaStep_eq_proximalMap`,
  `Papers.«arxiv-2102.13194».pdaSeq`, `Papers.«arxiv-2102.13194».accPdaStep`, and
  `Papers.«arxiv-2102.13194».accPdaSeq`.
* **Section 3.5 (Stochastic Subgradient Descent, SSD)**:
  `Papers.«arxiv-2102.13194».ssdObj`, `Papers.«arxiv-2102.13194».ssdSubgrad`,
  `Papers.«arxiv-2102.13194».ssdSubgrad_mem_subdifferential`,
  `Papers.«arxiv-2102.13194».ssdStep`, `Papers.«arxiv-2102.13194».ssdDefaultStepSize`, and
  `Papers.«arxiv-2102.13194».ssdSeq`.

## Source correspondence

Read against `arxiv_final.tex` (`arXiv:2102.13194`):

* Section 3.1 (`\label{ss:ACJ}`, Eqs. `(3.1)`–`(3.5)`, lines 813–900): `IsACJStepSize`,
  `IsACJCountSeq`, `isACJStepSize_one_div_add_one`, `acjDefaultCount`,
  `monotone_acjDefaultCount`, `tendsto_acjDefaultCount`, `cyclicSeq`, `acjInnerSeq`, `acjInnerOp`,
  `acjStep`, `acjSeq`, `acjFixedAnchor`, `acjDynamicSeq`.
* Section 3.2 (`\label{ss:DR}`, Eqs. `(3.6a)`–`(3.7)`, lines 902–965): `drFunc`, `drMean`,
  `drProxStep`, `drStep`, `drSeq`, `drProxStep_some`, `drProxStep_none_one`,
  `drProxStep_none_two`, `drMean_step_eq_of_lam_one`.
* Section 3.3 (`\label{ss:DPG}`, Eqs. `(3.9a)`–`(3.17)`, lines 967–1085): `dpgSum`, `dpgPrimal`,
  `isMaxOn_dpgPrimal`, `dpgStep`, `dpgSeq`, `dpgPrimalSeq`, `fistaCoeff`, `one_le_fistaCoeff`,
  `fistaCoeff_sq_sub`, `fistaCoeff_strictMono`, `fdpgStep`, `fdpgSeq`, `fdpgPrimalSeq`.
* Section 3.4 (`\label{ss:PDA}`, Eqs. `(3.18)`–`(3.20b)`, lines 1086–1151): `pdaSchedule`,
  `pdaAvgProj`, `pdaStep`, `pdaStep_eq_proximalMap`, `pdaSeq`, `accPdaStep`, `accPdaSeq`.
* Section 3.5 (`\label{ss:SSD}`, Eqs. `(3.21)`–`(3.24)`, lines 1152–1204): `ssdObj`,
  `ssdSubgrad`, `ssdSubgrad_mem_subdifferential`, `ssdStep`, `ssdDefaultStepSize`, `ssdSeq`.

## Formalization notes

In Equation `(3.16e)` (`arxiv_final.tex`, line 1058), the source preprint prints
$w_{k+1,i} := z_{k,i+1} + \left(\frac{t_k - 1}{t_{k+1}}\right)(z_{k,i+1} - z_{k,i})$
with transposed indices on $z_{k+1,i}$; `fdpgStep` uses the mathematically intended iterate
$z_{k+1,i}$. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace BigOperators

namespace Papers.arxiv_2102_13194

/-! ### Section 3.1: The Aharoni--Censor--Jiang (ACJ) Algorithm -/

section ACJParameters

/-- Step-size admissibility condition Equation `(3.1)` (`\label{e:210210a}`) for ACJ with
period `m`: $\lambda_k > 0$, $\lambda_k \to 0$, $\sum_{k=0}^\infty \lambda_k = \infty$, and
$\sum_{k=0}^\infty |\lambda_k - \lambda_{k+m}| < \infty$. -/
def IsACJStepSize (m : ℕ) (lam : ℕ → ℝ) : Prop :=
  (∀ k, 0 < lam k) ∧
    Tendsto lam atTop (nhds 0) ∧
    ¬Summable lam ∧
    Summable (fun k ↦ |lam k - lam (k + m)|)

/-- Inner-loop iteration count admissibility condition Equation `(3.2)` (`\label{e:210210b}`) for
ACJ: $(n_k)_{k \in \mathbb{N}}$ is monotone, $n_k \to \infty$, and
$\sup_{k_0 \in \mathbb{N}} \sum_{k > k_0} \prod_{j > n_{k_0}}^{n_k} (1 - \lambda_j) < \infty$. -/
def IsACJCountSeq (lam : ℕ → ℝ) (n : ℕ → ℕ) : Prop :=
  Monotone n ∧
    Tendsto n atTop atTop ∧
    (∀ k₀, Summable (fun k : {k : ℕ // k₀ < k} ↦
      ∏ j ∈ Finset.Ioc (n k₀) (n k.1), (1 - lam j))) ∧
    BddAbove (Set.range (fun k₀ ↦
      ∑' k : {k : ℕ // k₀ < k}, ∏ j ∈ Finset.Ioc (n k₀) (n k.1), (1 - lam j)))

/-- Canonical ACJ step-size choice $\lambda_k = \frac{1}{k + 1}$ from Section 3.1 (line 852). -/
def acjDefaultStepSize (k : ℕ) : ℝ :=
  1 / ((k : ℝ) + 1)

/-- Canonical ACJ inner-loop count $n_k = \lfloor 1.1^k \rfloor$ from Section 3.1 (line 853). -/
def acjDefaultCount (k : ℕ) : ℕ :=
  Nat.floor ((11 / 10 : ℝ) ^ k)

/-- Verification that $\lambda_k = \frac{1}{k + 1}$ satisfies Equation `(3.1)` (`IsACJStepSize m`)
for every period `m : ℕ` (Section 3.1, line 852). -/
theorem isACJStepSize_one_div_add_one (m : ℕ) : IsACJStepSize m acjDefaultStepSize := by
  refine ⟨fun k ↦ by unfold acjDefaultStepSize; positivity, ?_, ?_, ?_⟩
  · unfold acjDefaultStepSize
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  · intro hsum
    have hshift : Summable (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) := by
      rw [← summable_nat_add_iff 1]
      convert hsum using 1
      ext k
      unfold acjDefaultStepSize
      push_cast
      ring
    exact Real.not_summable_one_div_natCast (by simpa [one_div] using hshift)
  · have hbound : ∀ k : ℕ,
        |acjDefaultStepSize k - acjDefaultStepSize (k + m)| ≤
          (m : ℝ) * (1 / ((k : ℝ) + 1) ^ 2) := by
      intro k
      unfold acjDefaultStepSize
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hkm1 : (0 : ℝ) < ((k + m : ℕ) : ℝ) + 1 := by positivity
      have hdiff : (1 : ℝ) / ((k : ℝ) + 1) - 1 / (((k + m : ℕ) : ℝ) + 1) =
          (m : ℝ) / (((k : ℝ) + 1) * (((k + m : ℕ) : ℝ) + 1)) := by
        push_cast
        field_simp
        ring
      rw [hdiff, abs_of_nonneg (by positivity)]
      have hprod : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) * (((k + m : ℕ) : ℝ) + 1) := by
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      calc (m : ℝ) / (((k : ℝ) + 1) * (((k + m : ℕ) : ℝ) + 1))
          ≤ (m : ℝ) / ((k : ℝ) + 1) ^ 2 :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg m) (sq_pos_of_pos hk1) hprod
        _ = (m : ℝ) * (1 / ((k : ℝ) + 1) ^ 2) := by ring
    have hsq : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
      have hp : Summable (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ (2 : ℕ)) :=
        Real.summable_one_div_nat_pow.mpr (by norm_num)
      rw [← summable_nat_add_iff 1] at hp
      convert hp using 1
      ext k
      push_cast
      ring
    exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hbound (hsq.mul_left _)

/-- `acjDefaultCount` ($n_k = \lfloor 1.1^k \rfloor$) is monotone. -/
theorem monotone_acjDefaultCount : Monotone acjDefaultCount := by
  intro a b hab
  unfold acjDefaultCount
  exact Nat.floor_mono (pow_le_pow_right₀ (by norm_num) hab)

/-- `acjDefaultCount` ($n_k = \lfloor 1.1^k \rfloor$) tends to `∞`. -/
theorem tendsto_acjDefaultCount : Tendsto acjDefaultCount atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 11 / 10)) (b : ℝ)
  refine ⟨N, fun k hk ↦ ?_⟩
  unfold acjDefaultCount
  exact Nat.le_floor (hN k hk)

/-- Cyclic enumeration of a finite family `A : Fin m → Set Y` (`0 < m`) indexed from `1` so
that `cyclicSeq A hm (i + 1) = A ⟨i % m, Nat.mod_lt i hm⟩`. -/
def cyclicSeq {Y : Type*} {m : ℕ} (A : Fin m → Set Y) (hm : 0 < m) (j : ℕ) : Set Y :=
  A ⟨(j - 1) % m, Nat.mod_lt _ hm⟩

/-- At step `i + 1`, `cyclicSeq` selects `A ⟨i % m, _⟩`. -/
theorem cyclicSeq_succ {Y : Type*} {m : ℕ} (A : Fin m → Set Y) (hm : 0 < m) (i : ℕ) :
    cyclicSeq A hm (i + 1) = A ⟨i % m, Nat.mod_lt i hm⟩ := by
  unfold cyclicSeq
  rfl

end ACJParameters

section ACJOperators

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Inner Halpern-type sequence `(w_i)_{i ∈ ℕ}` from Equation `(3.4)` defining $Q_{A,n}(w, w')$:
$w_0 = w'$ and $w_{i+1} = \lambda_{i+1} w + (1 - \lambda_{i+1}) P_{A_{i+1}}(w_i)$. -/
def acjInnerSeq (Aseq : ℕ → Set Y) (lam : ℕ → ℝ) (w w' : Y) : ℕ → Y
  | 0 => w'
  | i + 1 =>
      lam (i + 1) • w +
        (1 - lam (i + 1)) • convexProj (Aseq (i + 1)) (acjInnerSeq Aseq lam w w' i)

/-- Inner ACJ operator $Q_{A,n} : Y \times Y \to Y$, $(w, w') \mapsto w_n$ from Equation `(3.3)`. -/
def acjInnerOp (Aseq : ℕ → Set Y) (lam : ℕ → ℝ) (n : ℕ) (w w' : Y) : Y :=
  acjInnerSeq Aseq lam w w' n

/-- Zero-step evaluation $Q_{A,0}(w, w') = w'$. -/
theorem acjInnerOp_zero (Aseq : ℕ → Set Y) (lam : ℕ → ℝ) (w w' : Y) :
    acjInnerOp Aseq lam 0 w w' = w' := by
  unfold acjInnerOp acjInnerSeq
  rfl

/-- Successor evaluation of $Q_{A,n+1}(w, w')$. -/
theorem acjInnerOp_succ (Aseq : ℕ → Set Y) (lam : ℕ → ℝ) (n : ℕ) (w w' : Y) :
    acjInnerOp Aseq lam (n + 1) w w' =
      lam (n + 1) • w +
        (1 - lam (n + 1)) • convexProj (Aseq (n + 1)) (acjInnerOp Aseq lam n w w') := by
  unfold acjInnerOp
  rfl

/-- One outer step of the ACJ algorithm from Equation `(3.5)`:
updates $y_{k+1} = Q_{A, n_k}(x_k, x'_k)$ when $k$ is even and
$x_{k+1} = Q_{B, n_k}(y_k, y'_k)$ when $k$ is odd. -/
def acjStep (Aseq Bseq : ℕ → Set Y) (lam : ℕ → ℝ) (n : ℕ → ℕ)
    (anchor : ℕ → WithLp 2 (Y × Y)) (k : ℕ) (z : WithLp 2 (Y × Y)) : WithLp 2 (Y × Y) :=
  if Even k then
    WithLp.toLp 2 (z.ofLp.1, acjInnerOp Aseq lam (n k) z.ofLp.1 (anchor k).ofLp.1)
  else
    WithLp.toLp 2 (acjInnerOp Bseq lam (n k) z.ofLp.2 (anchor k).ofLp.2, z.ofLp.2)

/-- Even-step evaluation of `acjStep`. -/
theorem acjStep_even (Aseq Bseq : ℕ → Set Y) (lam : ℕ → ℝ) (n : ℕ → ℕ)
    (anchor : ℕ → WithLp 2 (Y × Y)) {k : ℕ} (hk : Even k) (z : WithLp 2 (Y × Y)) :
    acjStep Aseq Bseq lam n anchor k z =
      WithLp.toLp 2 (z.ofLp.1, acjInnerOp Aseq lam (n k) z.ofLp.1 (anchor k).ofLp.1) := by
  unfold acjStep
  split_ifs
  rfl

/-- Odd-step evaluation of `acjStep`. -/
theorem acjStep_odd (Aseq Bseq : ℕ → Set Y) (lam : ℕ → ℝ) (n : ℕ → ℕ)
    (anchor : ℕ → WithLp 2 (Y × Y)) {k : ℕ} (hk : ¬Even k) (z : WithLp 2 (Y × Y)) :
    acjStep Aseq Bseq lam n anchor k z =
      WithLp.toLp 2 (acjInnerOp Bseq lam (n k) z.ofLp.2 (anchor k).ofLp.2, z.ofLp.2) := by
  unfold acjStep
  split_ifs
  rfl

/-- Full ACJ iterate sequence $(x_k, y_k)_{k \in \mathbb{N}}$ generated from initial point `z₀`
and bounded anchor sequence `anchor k = (x'_k, y'_k)` (Equation `(3.5)`). -/
def acjSeq (Aseq Bseq : ℕ → Set Y) (lam : ℕ → ℝ) (n : ℕ → ℕ)
    (anchor : ℕ → WithLp 2 (Y × Y)) (z₀ : WithLp 2 (Y × Y)) : ℕ → WithLp 2 (Y × Y)
  | 0 => z₀
  | k + 1 => acjStep Aseq Bseq lam n anchor k (acjSeq Aseq Bseq lam n anchor z₀ k)

/-- Fixed anchor sequence $(x'_k, y'_k) = (y_0, x_0)$ from Section 3.1 (line 879). -/
def acjFixedAnchor (z₀ : WithLp 2 (Y × Y)) (_k : ℕ) : WithLp 2 (Y × Y) :=
  WithLp.toLp 2 (z₀.ofLp.2, z₀.ofLp.1)

/-- Coupled state sequence `(z_k, anchor_k)` for ACJ with dynamic anchors
$(x'_0, y'_0) = (y_0, x_0)$ and $(x'_k, y'_k) = (y_{k-1}, x_{k-1})$ for $k \ge 1$
(Section 3.1, line 880). -/
def acjDynamicState (Aseq Bseq : ℕ → Set Y) (lam : ℕ → ℝ) (n : ℕ → ℕ)
    (z₀ : WithLp 2 (Y × Y)) : ℕ → WithLp 2 (Y × Y) × WithLp 2 (Y × Y)
  | 0 => (z₀, WithLp.toLp 2 (z₀.ofLp.2, z₀.ofLp.1))
  | k + 1 =>
      let st := acjDynamicState Aseq Bseq lam n z₀ k
      let zNext := acjStep Aseq Bseq lam n (fun _ ↦ st.2) k st.1
      (zNext, WithLp.toLp 2 (st.1.ofLp.2, st.1.ofLp.1))

/-- Dynamic-anchor ACJ iterate sequence $(x_k, y_k)_{k \in \mathbb{N}}$ from Section 3.1
(line 880). -/
def acjDynamicSeq (Aseq Bseq : ℕ → Set Y) (lam : ℕ → ℝ) (n : ℕ → ℕ)
    (z₀ : WithLp 2 (Y × Y)) (k : ℕ) : WithLp 2 (Y × Y) :=
  (acjDynamicState Aseq Bseq lam n z₀ k).1

end ACJOperators

/-! ### Section 3.2: Douglas--Rachford (DR) Algorithm -/

section DouglasRachford

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Extended-real objective family $(f_i)_{i \in I_0}$ for Douglas--Rachford where
$I_0 = \{0\} \cup I$ is represented by `Option (Fin m)`, $f_0$ is the distance objective, and
$f_i = \iota_{C_i}$ for $i \in I$ (Section 3.2, lines 912–915). -/
def drFunc {m : ℕ} (f₀ : WithLp 2 (Y × Y) → EReal)
    (C : Fin m → Set (WithLp 2 (Y × Y))) : Option (Fin m) → WithLp 2 (Y × Y) → EReal
  | none => f₀
  | some i => indicatorEReal (C i)

/-- Mean iterate $\bar{z}_k := \frac{1}{m + 1} \sum_{i \in I_0} z_{k,i}$ from Equation `(3.6a)`. -/
def drMean {m : ℕ} (z : Option (Fin m) → WithLp 2 (Y × Y)) : WithLp 2 (Y × Y) :=
  (1 / ((m : ℝ) + 1)) • ∑ i : Option (Fin m), z i

/-- Reflected proximal step $x_{k,i} := \mathrm{prox}_{f_i}(2\bar{z}_k - z_{k,i})$ from
Equation `(3.6b)`. -/
def drProxStep {m : ℕ} (f₀ : WithLp 2 (Y × Y) → EReal)
    (C : Fin m → Set (WithLp 2 (Y × Y)))
    (z : Option (Fin m) → WithLp 2 (Y × Y)) (i : Option (Fin m)) : WithLp 2 (Y × Y) :=
  TauCeti.proximalMap (drFunc f₀ C i) 1 ((2 : ℝ) • drMean z - z i)

/-- Douglas--Rachford update $z_{k+1,i} := z_{k,i} + \lambda (x_{k,i} - \bar{z}_k)$ from
Equation `(3.6c)`. -/
def drStep {m : ℕ} (f₀ : WithLp 2 (Y × Y) → EReal)
    (C : Fin m → Set (WithLp 2 (Y × Y))) (lam : ℝ)
    (z : Option (Fin m) → WithLp 2 (Y × Y)) (i : Option (Fin m)) : WithLp 2 (Y × Y) :=
  z i + lam • (drProxStep f₀ C z i - drMean z)

/-- Douglas--Rachford iterate sequence $(\mathbf{z}_k)_{k \in \mathbb{N}}$ in $X^{m+1}$
(Section 3.2, lines 918–932). -/
def drSeq {m : ℕ} (f₀ : WithLp 2 (Y × Y) → EReal)
    (C : Fin m → Set (WithLp 2 (Y × Y))) (lam : ℝ)
    (z₀ : Option (Fin m) → WithLp 2 (Y × Y)) : ℕ → Option (Fin m) → WithLp 2 (Y × Y)
  | 0 => z₀
  | k + 1 => drStep f₀ C lam (drSeq f₀ C lam z₀ k)

/-- For $i \in I$, `drProxStep` evaluates to the orthogonal projector
$P_{C_i}(2\bar{z}_k - z_{k,i})$ (Section 3.2, line 934). -/
theorem drProxStep_some {m : ℕ} (f₀ : WithLp 2 (Y × Y) → EReal)
    (C : Fin m → Set (WithLp 2 (Y × Y)))
    (z : Option (Fin m) → WithLp 2 (Y × Y)) (i : Fin m) :
    drProxStep f₀ C z (some i) = convexProj (C i) ((2 : ℝ) • drMean z - z (some i)) := by
  unfold drProxStep drFunc
  exact (convexProj_eq_proximalMap (C i) ((2 : ℝ) • drMean z - z (some i))).symm

/-- For $f_0(x, y) = \alpha \|x - y\|$ ($p = 1$, $\alpha > 0$), `drProxStep` at index `0` (`none`)
is given by the closed-form formula `normDiffProx α` from Equation `(3.7)`. -/
theorem drProxStep_none_one [CompleteSpace Y] {m : ℕ} {α : ℝ} (hα : 0 < α)
    (C : Fin m → Set (WithLp 2 (Y × Y))) (z : Option (Fin m) → WithLp 2 (Y × Y)) :
    drProxStep (fun w ↦ (normDiffObj α w : EReal)) C z none =
      normDiffProx α ((2 : ℝ) • drMean z - z none) := by
  unfold drProxStep drFunc
  exact proximalMap_normDiffObj hα ((2 : ℝ) • drMean z - z none)

/-- For $f_0(x, y) = \frac{\alpha}{2} \|x - y\|^2$ ($p = 2$, $\alpha > 0$), `drProxStep` at
index `0` (`none`) is given by `quadDiffProx α` (Section 3.2, line 941). -/
theorem drProxStep_none_two [CompleteSpace Y] {m : ℕ} {α : ℝ} (hα : 0 < α)
    (C : Fin m → Set (WithLp 2 (Y × Y))) (z : Option (Fin m) → WithLp 2 (Y × Y)) :
    drProxStep (fun w ↦ (quadDiffObj α w : EReal)) C z none =
      quadDiffProx α ((2 : ℝ) • drMean z - z none) := by
  unfold drProxStep drFunc
  exact proximalMap_quadDiffObj hα ((2 : ℝ) • drMean z - z none)

/-- For the default parameter $\lambda = 1$, the updated mean $\bar{z}_{k+1}$ equals the mean of
the reflected proximal iterates $\frac{1}{m + 1} \sum_{i \in I_0} x_{k,i}$. -/
theorem drMean_step_eq_of_lam_one {m : ℕ} (f₀ : WithLp 2 (Y × Y) → EReal)
    (C : Fin m → Set (WithLp 2 (Y × Y))) (z : Option (Fin m) → WithLp 2 (Y × Y)) :
    drMean (drStep f₀ C 1 z) = (1 / ((m : ℝ) + 1)) • ∑ i : Option (Fin m), drProxStep f₀ C z i := by
  unfold drMean drStep
  unfold drMean
  congr 1
  simp only [one_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_option, Fintype.card_fin]
  have hden : (m : ℝ) + 1 ≠ 0 := by positivity
  have hcancel : (((m : ℝ) + 1) • ((1 / ((m : ℝ) + 1)) • ∑ i : Option (Fin m), z i)) =
      ∑ i : Option (Fin m), z i := by
    rw [smul_smul, mul_one_div_cancel hden, one_smul]
  rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one, hcancel]
  module

end DouglasRachford

/-! ### Section 3.3: Dual Proximal Gradient (DPG) and Fast DPG (FDPG) -/

section DualProximalGradient

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Dual sum $s_k := \sum_{i \in I} z_{k,i}$ from Equation `(3.9a)`. -/
def dpgSum {m : ℕ} (z : Fin m → WithLp 2 (Y × Y)) : WithLp 2 (Y × Y) :=
  ∑ i : Fin m, z i

/-- Primal argmax update $x_k := \mathrm{argmax}_{w \in X} [\langle w, s_k \rangle - f_0(w)]$
from Equation `(3.9b)` and Equation `(3.10)`. -/
def dpgPrimal {m : ℕ} (α ε : ℝ) (z : Fin m → WithLp 2 (Y × Y)) : WithLp 2 (Y × Y) :=
  perturbedQuadMax α ε (dpgSum z)

/-- `dpgPrimal α ε z` maximizes $w \mapsto \langle s_k, w \rangle - f_0(w)$ over $X$
(Equation `(3.9b)`). -/
theorem isMaxOn_dpgPrimal {m : ℕ} {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (z : Fin m → WithLp 2 (Y × Y)) :
    IsMaxOn (fun w ↦ ⟪dpgSum z, w⟫_ℝ - perturbedQuadObj α ε w) Set.univ (dpgPrimal α ε z) :=
  isMaxOn_perturbedQuadMax hα hε (dpgSum z)

/-- One dual step of DPG from Equation `(3.9c)`:
$z_{k+1,i} := z_{k,i} - \frac{1}{L} x_k + \frac{1}{L} P_{C_i}(x_k - L z_{k,i})$. -/
def dpgStep {m : ℕ} (C : Fin m → Set (WithLp 2 (Y × Y))) (α ε L : ℝ)
    (z : Fin m → WithLp 2 (Y × Y)) (i : Fin m) : WithLp 2 (Y × Y) :=
  let x := dpgPrimal α ε z
  z i - (1 / L) • x + (1 / L) • convexProj (C i) (x - L • z i)

/-- DPG dual iterate sequence $(\mathbf{z}_k)_{k \in \mathbb{N}}$ in $X^m$ (Section 3.3). -/
def dpgSeq {m : ℕ} (C : Fin m → Set (WithLp 2 (Y × Y))) (α ε L : ℝ)
    (z₀ : Fin m → WithLp 2 (Y × Y)) : ℕ → Fin m → WithLp 2 (Y × Y)
  | 0 => z₀
  | k + 1 => dpgStep C α ε L (dpgSeq C α ε L z₀ k)

/-- DPG primal iterate sequence $(x_k)_{k \in \mathbb{N}}$ in $X$ (Equation `(3.9b)`). -/
def dpgPrimalSeq {m : ℕ} (C : Fin m → Set (WithLp 2 (Y × Y))) (α ε L : ℝ)
    (z₀ : Fin m → WithLp 2 (Y × Y)) (k : ℕ) : WithLp 2 (Y × Y) :=
  dpgPrimal α ε (dpgSeq C α ε L z₀ k)

/-- FISTA inertial sequence $t_0 := 1$, $t_{k+1} := \frac{1 + \sqrt{1 + 4 t_k^2}}{2}$ from
Equation `(3.16d)`. -/
def fistaCoeff : ℕ → ℝ
  | 0 => 1
  | k + 1 => (1 + Real.sqrt (1 + 4 * fistaCoeff k ^ 2)) / 2

/-- Every FISTA coefficient satisfies $t_k \ge 1$. -/
theorem one_le_fistaCoeff (k : ℕ) : 1 ≤ fistaCoeff k := by
  induction k with
  | zero =>
      rw [fistaCoeff]
  | succ k _ =>
      rw [fistaCoeff]
      have hsq : (1 : ℝ) ≤ Real.sqrt (1 + 4 * fistaCoeff k ^ 2) := by
        conv_lhs => rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (fistaCoeff k)])
      linarith

/-- Every FISTA coefficient is strictly positive ($t_k > 0$). -/
theorem fistaCoeff_pos (k : ℕ) : 0 < fistaCoeff k :=
  lt_of_lt_of_le zero_lt_one (one_le_fistaCoeff k)

/-- Fundamental FISTA quadratic recurrence $t_{k+1}^2 - t_{k+1} = t_k^2$. -/
theorem fistaCoeff_sq_sub (k : ℕ) :
    fistaCoeff (k + 1) ^ 2 - fistaCoeff (k + 1) = fistaCoeff k ^ 2 := by
  conv_lhs => rw [fistaCoeff.eq_2]
  have hnonneg : 0 ≤ 1 + 4 * fistaCoeff k ^ 2 := by positivity
  have hsq : Real.sqrt (1 + 4 * fistaCoeff k ^ 2) ^ 2 = 1 + 4 * fistaCoeff k ^ 2 :=
    Real.sq_sqrt hnonneg
  calc ((1 + Real.sqrt (1 + 4 * fistaCoeff k ^ 2)) / 2) ^ 2 -
        (1 + Real.sqrt (1 + 4 * fistaCoeff k ^ 2)) / 2
      = (Real.sqrt (1 + 4 * fistaCoeff k ^ 2) ^ 2 - 1) / 4 := by ring
    _ = ((1 + 4 * fistaCoeff k ^ 2) - 1) / 4 := by rw [hsq]
    _ = fistaCoeff k ^ 2 := by ring

/-- The FISTA sequence $(t_k)_{k \in \mathbb{N}}$ is strictly increasing. -/
theorem fistaCoeff_strictMono : StrictMono fistaCoeff := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  conv_rhs => rw [fistaCoeff]
  have hk : 1 ≤ fistaCoeff k := one_le_fistaCoeff k
  have hlt : 2 * fistaCoeff k - 1 < Real.sqrt (1 + 4 * fistaCoeff k ^ 2) := by
    rw [Real.lt_sqrt (by linarith)]
    nlinarith
  linarith

/-- One step of Fast Dual Proximal Gradient (FDPG) updating `(z_k, w_k) ↦ (z_{k+1}, w_{k+1})`
from Equations `(3.16a)`–`(3.16e)` (using the intended iterate $z_{k+1,i}$ in `(3.16e)`). -/
def fdpgStep {m : ℕ} (C : Fin m → Set (WithLp 2 (Y × Y))) (α ε L : ℝ) (k : ℕ)
    (state : (Fin m → WithLp 2 (Y × Y)) × (Fin m → WithLp 2 (Y × Y))) :
    (Fin m → WithLp 2 (Y × Y)) × (Fin m → WithLp 2 (Y × Y)) :=
  let zNext := dpgStep C α ε L state.2
  let β := (fistaCoeff k - 1) / fistaCoeff (k + 1)
  let wNext := fun i ↦ zNext i + β • (zNext i - state.1 i)
  (zNext, wNext)

/-- FDPG coupled state sequence `(z_k, w_k)_{k \in \mathbb{N}}` initialized at `(z₀, z₀)`. -/
def fdpgStateSeq {m : ℕ} (C : Fin m → Set (WithLp 2 (Y × Y))) (α ε L : ℝ)
    (z₀ : Fin m → WithLp 2 (Y × Y)) :
    ℕ → (Fin m → WithLp 2 (Y × Y)) × (Fin m → WithLp 2 (Y × Y))
  | 0 => (z₀, z₀)
  | k + 1 => fdpgStep C α ε L k (fdpgStateSeq C α ε L z₀ k)

/-- FDPG dual iterate sequence $(\mathbf{z}_k)_{k \in \mathbb{N}}$. -/
def fdpgSeq {m : ℕ} (C : Fin m → Set (WithLp 2 (Y × Y))) (α ε L : ℝ)
    (z₀ : Fin m → WithLp 2 (Y × Y)) (k : ℕ) : Fin m → WithLp 2 (Y × Y) :=
  (fdpgStateSeq C α ε L z₀ k).1

/-- FDPG primal iterate sequence $(x_k)_{k \in \mathbb{N}}$ from Equation `(3.17)`:
$x_k = \mathrm{argmax}_{v \in X} [\langle v, s_k \rangle - f_0(v)]$. -/
def fdpgPrimalSeq {m : ℕ} (C : Fin m → Set (WithLp 2 (Y × Y))) (α ε L : ℝ)
    (z₀ : Fin m → WithLp 2 (Y × Y)) (k : ℕ) : WithLp 2 (Y × Y) :=
  dpgPrimal α ε (fdpgSeq C α ε L z₀ k)

end DualProximalGradient

/-! ### Section 3.4: Proximal Distance Algorithm (PDA and accPDA) -/

section ProximalDistance

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Lange--Keys geometric penalty schedule $\rho_k = \min\{(1.2)^k \rho_0, \rho_{\max}\}$ from
Section 3.4 (line 1133). -/
def pdaSchedule (ρ₀ ρmax : ℝ) (k : ℕ) : ℝ :=
  min ((6 / 5 : ℝ) ^ k * ρ₀) ρmax

/-- Positivity of `pdaSchedule` whenever $\rho_0 > 0$ and $\rho_{\max} > 0$. -/
theorem pdaSchedule_pos {ρ₀ ρmax : ℝ} (h₀ : 0 < ρ₀) (hmax : 0 < ρmax) (k : ℕ) :
    0 < pdaSchedule ρ₀ ρmax k := by
  unfold pdaSchedule
  exact lt_min (mul_pos (pow_pos (by norm_num) k) h₀) hmax

/-- Upper bound $\rho_k \le \rho_{\max}$ for `pdaSchedule`. -/
theorem pdaSchedule_le_max (ρ₀ ρmax : ℝ) (k : ℕ) : pdaSchedule ρ₀ ρmax k ≤ ρmax :=
  min_le_right _ _

/-- Average projection operator $\bar{P}(z) := \sum_{i=1}^m \frac{1}{m} P_{C_i} z$ from
Equation `(3.18)`. -/
def pdaAvgProj {m : ℕ} (C : Fin m → Set (WithLp 2 (Y × Y)))
    (z : WithLp 2 (Y × Y)) : WithLp 2 (Y × Y) :=
  ∑ i : Fin m, (1 / (m : ℝ)) • convexProj (C i) z

/-- One step of the Proximal Distance Algorithm (PDA) from Equations `(3.18)`–`(3.19)`:
$z_{k+1} := \mathrm{prox}_{\rho_k^{-1} h}\!\left(\sum_{i=1}^m \frac{1}{m} P_{C_i} z_k\right) =
\mathrm{normDiffProx}(\alpha / \rho_k)(\bar{P}(z_k))$. -/
def pdaStep {m : ℕ} (C : Fin m → Set (WithLp 2 (Y × Y))) (α ρ : ℝ)
    (z : WithLp 2 (Y × Y)) : WithLp 2 (Y × Y) :=
  normDiffProx (α / ρ) (pdaAvgProj C z)

/-- Verification of Equation `(3.19)`: for $\alpha > 0$ and $\rho > 0$, `pdaStep C α ρ z` equals
the Moreau--Yosida proximal operator $\mathrm{prox}_{\rho^{-1} h}(\bar{P}(z))$ where
$h(x, y) = \alpha \|x - y\|$. -/
theorem pdaStep_eq_proximalMap [CompleteSpace Y] {m : ℕ} {α ρ : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    (C : Fin m → Set (WithLp 2 (Y × Y))) (z : WithLp 2 (Y × Y)) :
    pdaStep C α ρ z =
      TauCeti.proximalMap (fun w ↦ ((ρ⁻¹ * normDiffObj α w : ℝ) : EReal)) 1 (pdaAvgProj C z) := by
  unfold pdaStep
  have heq : (fun w : WithLp 2 (Y × Y) ↦ ((ρ⁻¹ * normDiffObj α w : ℝ) : EReal)) =
      (fun w : WithLp 2 (Y × Y) ↦ (normDiffObj (α / ρ) w : EReal)) := by
    ext w
    congr 1
    rw [normDiffObj_def, normDiffObj_def]
    ring
  rw [heq]
  exact (proximalMap_normDiffObj (div_pos hα hρ) (pdaAvgProj C z)).symm

/-- PDA iterate sequence $(z_k)_{k \in \mathbb{N}}$ generated from $z_0$ and penalty schedule
$(\rho_k)_{k \in \mathbb{N}}$ (Equation `(3.18)`). -/
def pdaSeq {m : ℕ} (C : Fin m → Set (WithLp 2 (Y × Y))) (α : ℝ) (ρ : ℕ → ℝ)
    (z₀ : WithLp 2 (Y × Y)) : ℕ → WithLp 2 (Y × Y)
  | 0 => z₀
  | k + 1 => pdaStep C α (ρ k) (pdaSeq C α ρ z₀ k)

/-- One step of Nesterov-accelerated PDA (`accPDA`) from Equations `(3.20a)`–`(3.20b)`
tracked via consecutive pairs `(z_{k-1}, z_k) ↦ (z_k, z_{k+1})`. -/
def accPdaStep {m : ℕ} (C : Fin m → Set (WithLp 2 (Y × Y))) (α ρ : ℝ) (k : ℕ)
    (pair : WithLp 2 (Y × Y) × WithLp 2 (Y × Y)) : WithLp 2 (Y × Y) × WithLp 2 (Y × Y) :=
  let w := pair.2 + (((k : ℝ) - 1) / ((k : ℝ) + 2)) • (pair.2 - pair.1)
  (pair.2, pdaStep C α ρ w)

/-- Coupled state sequence `(z_{k-1}, z_k)_{k \in \mathbb{N}}` for `accPDA` initialized at
`(z₀, z₀)` (so $w_0 = z_0$). -/
def accPdaStateSeq {m : ℕ} (C : Fin m → Set (WithLp 2 (Y × Y))) (α : ℝ) (ρ : ℕ → ℝ)
    (z₀ : WithLp 2 (Y × Y)) : ℕ → WithLp 2 (Y × Y) × WithLp 2 (Y × Y)
  | 0 => (z₀, z₀)
  | k + 1 => accPdaStep C α (ρ k) k (accPdaStateSeq C α ρ z₀ k)

/-- Accelerated PDA (`accPDA`) iterate sequence $(z_k)_{k \in \mathbb{N}}$ from
Equations `(3.20a)`–`(3.20b)`. -/
def accPdaSeq {m : ℕ} (C : Fin m → Set (WithLp 2 (Y × Y))) (α : ℝ) (ρ : ℕ → ℝ)
    (z₀ : WithLp 2 (Y × Y)) (k : ℕ) : WithLp 2 (Y × Y) :=
  (accPdaStateSeq C α ρ z₀ k).2

end ProximalDistance

/-! ### Section 3.5: Stochastic Subgradient Descent (SSD) -/

section StochasticSubgradient

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Component objective family $(f_i)_{i \in I_0}$ for SSD where $f_0(x, y) = \alpha \|x - y\|$
and $f_i(z) = L d_{C_i}(z)$ for $i \in I$ (Section 3.5, lines 1165–1167). -/
def ssdObj {m : ℕ} (C : Fin m → Set (WithLp 2 (Y × Y))) (α L : ℝ) :
    Option (Fin m) → WithLp 2 (Y × Y) → ℝ
  | none => normDiffObj α
  | some i => fun z ↦ L * Metric.infDist z (C i)

/-- Subgradient selection $f'_i(z)$ for SSD from Equations `(3.22)`–`(3.23)`:
$f'_0(x, y) = \alpha (\mathrm{sign}(x - y), -\mathrm{sign}(x - y))$ and
$f'_i(z) = L \mathrm{sign}(z - P_{C_i} z)$ for $i \in I$. -/
def ssdSubgrad {m : ℕ} (C : Fin m → Set (WithLp 2 (Y × Y))) (α L : ℝ) :
    Option (Fin m) → WithLp 2 (Y × Y) → WithLp 2 (Y × Y)
  | none => normDiffSubgrad α
  | some i => fun z ↦ L • genSign (z - convexProj (C i) z)

/-- Verification of Equations `(3.22)`–`(3.23)`: for every $i \in I_0$, `ssdSubgrad C α L i z`
belongs to the convex subdifferential $\partial f_i(z)$. -/
theorem ssdSubgrad_mem_subdifferential [CompleteSpace Y] {m : ℕ} {α L : ℝ}
    (hα : 0 < α) (hL : 0 ≤ L) (C : Fin m → Set (WithLp 2 (Y × Y)))
    (hC : ∀ i, IsClosed (C i) ∧ Convex ℝ (C i) ∧ (C i).Nonempty)
    (i : Option (Fin m)) (z : WithLp 2 (Y × Y)) :
    ssdSubgrad C α L i z ∈
      TauCeti.subdifferential (innerₗ (WithLp 2 (Y × Y)))
        (fun w ↦ (ssdObj C α L i w : EReal)) z := by
  cases i with
  | none =>
      unfold ssdSubgrad ssdObj
      exact normDiffSubgrad_mem_subdifferential hα z
  | some i =>
      unfold ssdSubgrad ssdObj
      obtain ⟨hclosed, hconv, hne⟩ := hC i
      exact smul_genSign_sub_convexProj_mem_subdifferential hne hclosed hconv hL z

/-- Canonical diminishing SSD step size $\eta_k = \frac{1}{\sqrt{k + 1}}$ from Section 3.5
(line 1193). -/
def ssdDefaultStepSize (k : ℕ) : ℝ :=
  1 / Real.sqrt ((k : ℝ) + 1)

/-- Positivity of `ssdDefaultStepSize`. -/
theorem ssdDefaultStepSize_pos (k : ℕ) : 0 < ssdDefaultStepSize k := by
  unfold ssdDefaultStepSize
  positivity

/-- One step of Stochastic Subgradient Descent (SSD) from Equation `(3.24)`:
$z_{k+1} := z_k - \eta_k f'_{i_k}(z_k)$. -/
def ssdStep {m : ℕ} (C : Fin m → Set (WithLp 2 (Y × Y))) (α L η : ℝ)
    (i : Option (Fin m)) (z : WithLp 2 (Y × Y)) : WithLp 2 (Y × Y) :=
  z - η • ssdSubgrad C α L i z

/-- SSD iterate sequence $(z_k)_{k \in \mathbb{N}}$ generated from $z_0$, step sizes
$(\eta_k)_{k \in \mathbb{N}}$, and index sequence $(i_k)_{k \in \mathbb{N}}$ in $I_0$
(Equation `(3.24)`). -/
def ssdSeq {m : ℕ} (C : Fin m → Set (WithLp 2 (Y × Y))) (α L : ℝ)
    (eta : ℕ → ℝ) (idx : ℕ → Option (Fin m))
    (z₀ : WithLp 2 (Y × Y)) : ℕ → WithLp 2 (Y × Y)
  | 0 => z₀
  | k + 1 => ssdStep C α L (eta k) (idx k) (ssdSeq C α L eta idx z₀ k)

end StochasticSubgradient

end Papers.arxiv_2102_13194

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing-Yu Ma, Quan-Lin Li, "Sensitivity-Based
   Optimization for Blockchain Selfish Mining", arXiv:2111.07070 (v1),
   https://arxiv.org/abs/2111.07070. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.Unichain
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import PaperLib.Probability.MarkovProcess.ReverseDuality

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blockchain Selfish Mining Model: Parameters, State Space, and Generator

Formalization of Sections 2 and 3.1 (and Figures 1–2) of Jing-Yu Ma and Quan-Lin Li,
*Sensitivity-Based Optimization for Blockchain Selfish Mining*, `arXiv:2111.07070v1`:

1. **System parameters and mining/cost rates** (Section 2, Figure 1):
   - `Papers.arxiv_2111_07070.SelfishMiningParams`: system parameters `(m, α₁, α̃₂, τ, γ, μ, r_B,
     r_F, c_P, c_A)` with `5 ≤ m`, positive mining/pegging rates, `γ < α₁`, and nonnegative
     rewards and unit costs.
   - Derived effective block-generating rates `alpha2`, real mining rates `lambda1`, `lambda2`,
     power and administrative cost rates, block reward `rewardPerBlock`, total dishonest cost rate
     `costRate`, and honest-majority condition `IsHonestMajority`.
   - Concrete intended-domain witness `intendedDomainParams` with `m = 5` and verified honest
     majority.
2. **Fork-attack state space and region partition** (Section 3.1, Figure 2):
   - `Papers.arxiv_2111_07070.OmegaState m`: finite state space
     $\bm{\Omega} = \bigcup_{k=0}^{m+2} \bm{\Omega}_k$, equipped with computable `DecidableEq`,
     computable `Fintype`, `rootState m` (`(0, 0)`), level slices `OmegaLevel m k`, and sigma
     decomposition `omegaSigmaEquiv m`.
   - Region predicates `inPartA1`, `inPartA2`, and `inPartB`, mutual disjointness, root
     non-membership, and honest/dishonest transition steps `downStep` and `rightStep`.
3. **Blockchain-pegged policy and infinitesimal generator** (Section 3.1, Eqs. (1)–(2), Figure 2):
   - `Papers.arxiv_2111_07070.peggingProb`: state-dependent pegging probability under policy
     `p ∈ [0, 1]`.
   - `Papers.arxiv_2111_07070.offDiagRate` and `Papers.arxiv_2111_07070.generator`: conservative
     infinitesimal generator $\mathbf{Q}^{(p)}$, explicit off-diagonal and diagonal formulas,
     `Matrix.IsMarkovGenerator` certification for all `p ∈ [0, 1]`, exact affine slope formula
     `generator_sub_generator` and `generatorSlope_mulVec_apply`, off-diagonal irreducibility for
     `p ∈ [0, 1)`, and uniformized-chain unichainness for all `p ∈ [0, 1]` (including `p = 1`).

## Main declarations

* `Papers.arxiv_2111_07070.SelfishMiningParams`, `Papers.arxiv_2111_07070.intendedDomainParams`,
  `Papers.arxiv_2111_07070.isHonestMajority_intendedDomainParams`.
* `Papers.arxiv_2111_07070.OmegaState`, `Papers.arxiv_2111_07070.rootState`,
  `Papers.arxiv_2111_07070.OmegaLevel`, `Papers.arxiv_2111_07070.omegaSigmaEquiv`,
  `Papers.arxiv_2111_07070.inPartA1`, `Papers.arxiv_2111_07070.inPartA2`,
  `Papers.arxiv_2111_07070.inPartB`, `Papers.arxiv_2111_07070.downStep`,
  `Papers.arxiv_2111_07070.rightStep`.
* `Papers.arxiv_2111_07070.peggingProb`, `Papers.arxiv_2111_07070.offDiagRate`,
  `Papers.arxiv_2111_07070.generator`, `Papers.arxiv_2111_07070.isMarkovGenerator_generator`,
  `Papers.arxiv_2111_07070.generator_sub_generator`,
  `Papers.arxiv_2111_07070.generatorSlope_mulVec_apply`,
  `Papers.arxiv_2111_07070.isIrreducible_offDiagPart_generator`,
  `Papers.arxiv_2111_07070.isUnichain_uniformizedChain_generator`.

## Source correspondence

* `LiQL-OptimizationBlockchain.tex` (`arXiv:2111.07070v1`):
  * Section 2 (Problem Description) and Figure 1: `SelfishMiningParams` and its derived rate,
    cost, reward, and honest-majority definitions.
  * Section 3.1 (The states and policies), Eqs. (1)–(2), and Figure 2: `OmegaState`,
    `OmegaLevel`, `omegaSigmaEquiv`, `inPartA1`, `inPartA2`, `inPartB`, `peggingProb`,
    `offDiagRate`, and `generator`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2111_07070

/-! ### 1. System parameters and mining/cost rates -/

/-- System parameters for the two-pool blockchain selfish mining model with maximum dishonest
branch length `m ≥ 5`, honest mining rate `alpha1`, baseline dishonest mining rate `alpha2Tilde`,
efficiency-increased ratio `tau`, net jumping rate `gamma`, pegging rate `mu`, block reward `rB`,
transaction fee `rF`, power cost price `cP`, and administrative cost price `cA`. -/
@[ext]
structure SelfishMiningParams where
  /-- Maximum dishonest chain length `m ≥ 5`. -/
  m : ℕ
  hm : 5 ≤ m
  /-- Honest mining pool block-generating rate `α₁ > 0`. -/
  alpha1 : ℝ
  /-- Baseline dishonest mining pool rate `α̃₂ > 0` before efficiency multiplier `1 + τ`. -/
  alpha2Tilde : ℝ
  /-- Dishonest mining pool efficiency-increased ratio `τ ≥ 0`. -/
  tau : ℝ
  /-- Net jumping mining rate `γ ≥ 0` from the honest pool to the dishonest pool (`γ < α₁`). -/
  gamma : ℝ
  /-- Main-chain blockchain-pegging rate `μ > 0`. -/
  mu : ℝ
  /-- Block reward `r_B ≥ 0` per pegged main-chain block. -/
  rB : ℝ
  /-- Average total transaction fee `r_F ≥ 0` per pegged main-chain block. -/
  rF : ℝ
  /-- Power consumption cost price `c_P ≥ 0` per unit net mining rate and unit time. -/
  cP : ℝ
  /-- Administrative cost price `c_A ≥ 0` per unit real mining rate and unit time. -/
  cA : ℝ
  halpha1 : 0 < alpha1
  halpha2Tilde : 0 < alpha2Tilde
  htau : 0 ≤ tau
  hgamma_nonneg : 0 ≤ gamma
  hgamma_lt : gamma < alpha1
  hmu : 0 < mu
  hrB : 0 ≤ rB
  hrF : 0 ≤ rF
  hcP : 0 ≤ cP
  hcA : 0 ≤ cA

namespace SelfishMiningParams

/-- Effective block-generating rate `α₂ = α̃₂ (1 + τ)` of the dishonest mining pool. -/
noncomputable def alpha2 (P : SelfishMiningParams) : ℝ :=
  P.alpha2Tilde * (1 + P.tau)

/-- Definitional expansion of `SelfishMiningParams.alpha2`. -/
@[simp, grind =]
theorem alpha2_def (P : SelfishMiningParams) :
    P.alpha2 = P.alpha2Tilde * (1 + P.tau) := rfl

/-- The effective block-generating rate `P.alpha2` is strictly positive. -/
theorem alpha2_pos (P : SelfishMiningParams) : 0 < P.alpha2 :=
  mul_pos P.halpha2Tilde (by linarith [P.htau])

/-- Real mining rate `λ₁ = α₁ - γ` of the honest mining pool. -/
noncomputable def lambda1 (P : SelfishMiningParams) : ℝ :=
  P.alpha1 - P.gamma

/-- Definitional expansion of `SelfishMiningParams.lambda1`. -/
@[simp, grind =]
theorem lambda1_def (P : SelfishMiningParams) :
    P.lambda1 = P.alpha1 - P.gamma := rfl

/-- The honest real mining rate `P.lambda1` is strictly positive. -/
theorem lambda1_pos (P : SelfishMiningParams) : 0 < P.lambda1 :=
  sub_pos.mpr P.hgamma_lt

/-- Real mining rate `λ₂ = (α̃₂ + γ)(1 + τ)` of the dishonest mining pool. -/
noncomputable def lambda2 (P : SelfishMiningParams) : ℝ :=
  (P.alpha2Tilde + P.gamma) * (1 + P.tau)

/-- Definitional expansion of `SelfishMiningParams.lambda2`. -/
@[simp, grind =]
theorem lambda2_def (P : SelfishMiningParams) :
    P.lambda2 = (P.alpha2Tilde + P.gamma) * (1 + P.tau) := rfl

/-- The dishonest real mining rate `P.lambda2` is strictly positive. -/
theorem lambda2_pos (P : SelfishMiningParams) : 0 < P.lambda2 :=
  mul_pos (by linarith [P.halpha2Tilde, P.hgamma_nonneg]) (by linarith [P.htau])

/-- Power consumption cost per unit of time `c_P (α₁ - γ)` for the honest mining pool. -/
noncomputable def honestPowerCost (P : SelfishMiningParams) : ℝ :=
  P.cP * (P.alpha1 - P.gamma)

/-- Definitional expansion of `SelfishMiningParams.honestPowerCost`. -/
@[simp, grind =]
theorem honestPowerCost_def (P : SelfishMiningParams) :
    P.honestPowerCost = P.cP * (P.alpha1 - P.gamma) := rfl

/-- Power consumption cost per unit of time `c_P (α̃₂ + γ)` for the dishonest mining pool. -/
noncomputable def dishonestPowerCost (P : SelfishMiningParams) : ℝ :=
  P.cP * (P.alpha2Tilde + P.gamma)

/-- Definitional expansion of `SelfishMiningParams.dishonestPowerCost`. -/
@[simp, grind =]
theorem dishonestPowerCost_def (P : SelfishMiningParams) :
    P.dishonestPowerCost = P.cP * (P.alpha2Tilde + P.gamma) := rfl

/-- Administrative cost per unit of time `c_A (α₁ - γ)` for the honest mining pool. -/
noncomputable def honestAdminCost (P : SelfishMiningParams) : ℝ :=
  P.cA * (P.alpha1 - P.gamma)

/-- Definitional expansion of `SelfishMiningParams.honestAdminCost`. -/
@[simp, grind =]
theorem honestAdminCost_def (P : SelfishMiningParams) :
    P.honestAdminCost = P.cA * (P.alpha1 - P.gamma) := rfl

/-- Administrative cost per unit of time `c_A (α̃₂ + γ)(1 + τ)` for the dishonest pool. -/
noncomputable def dishonestAdminCost (P : SelfishMiningParams) : ℝ :=
  P.cA * (P.alpha2Tilde + P.gamma) * (1 + P.tau)

/-- Definitional expansion of `SelfishMiningParams.dishonestAdminCost`. -/
@[simp, grind =]
theorem dishonestAdminCost_def (P : SelfishMiningParams) :
    P.dishonestAdminCost = P.cA * (P.alpha2Tilde + P.gamma) * (1 + P.tau) := rfl

/-- Total reward per pegged block `R = r_B + r_F` (block reward plus transaction fee). -/
noncomputable def rewardPerBlock (P : SelfishMiningParams) : ℝ :=
  P.rB + P.rF

/-- Definitional expansion of `SelfishMiningParams.rewardPerBlock`. -/
@[simp, grind =]
theorem rewardPerBlock_def (P : SelfishMiningParams) :
    P.rewardPerBlock = P.rB + P.rF := rfl

/-- The total reward per pegged block `P.rewardPerBlock` is nonnegative. -/
theorem rewardPerBlock_nonneg (P : SelfishMiningParams) : 0 ≤ P.rewardPerBlock :=
  add_nonneg P.hrB P.hrF

/-- Total mining cost rate `C = (α̃₂ + γ)(c_P + c_A (1 + τ))` of the dishonest mining pool. -/
noncomputable def costRate (P : SelfishMiningParams) : ℝ :=
  (P.alpha2Tilde + P.gamma) * (P.cP + P.cA * (1 + P.tau))

/-- Definitional expansion of `SelfishMiningParams.costRate`. -/
@[simp, grind =]
theorem costRate_def (P : SelfishMiningParams) :
    P.costRate = (P.alpha2Tilde + P.gamma) * (P.cP + P.cA * (1 + P.tau)) := rfl

/-- The dishonest mining cost rate `P.costRate` is nonnegative. -/
theorem costRate_nonneg (P : SelfishMiningParams) : 0 ≤ P.costRate := by
  rw [costRate_def]
  exact mul_nonneg (by linarith [P.halpha2Tilde, P.hgamma_nonneg])
    (add_nonneg P.hcP (mul_nonneg P.hcA (by linarith [P.htau])))

/-- Decomposition of the dishonest cost rate into power consumption and administrative costs. -/
theorem costRate_eq_add (P : SelfishMiningParams) :
    P.costRate = P.dishonestPowerCost + P.dishonestAdminCost := by
  simp only [costRate_def, dishonestPowerCost_def, dishonestAdminCost_def]
  ring

/-- Honest-majority condition requiring both effective block-generating rate dominance `α₂ < α₁`
and real mining rate dominance `λ₂ < λ₁`. -/
def IsHonestMajority (P : SelfishMiningParams) : Prop :=
  P.alpha2 < P.alpha1 ∧ P.lambda2 < P.lambda1

/-- Definitional expansion of `SelfishMiningParams.IsHonestMajority`. -/
theorem isHonestMajority_def (P : SelfishMiningParams) :
    P.IsHonestMajority = (P.alpha2 < P.alpha1 ∧ P.lambda2 < P.lambda1) := rfl

/-- Equivalence characterization of `SelfishMiningParams.IsHonestMajority`. -/
@[simp, grind =]
theorem isHonestMajority_iff (P : SelfishMiningParams) :
    P.IsHonestMajority ↔ P.alpha2 < P.alpha1 ∧ P.lambda2 < P.lambda1 := Iff.rfl

end SelfishMiningParams

/-- Concrete non-degenerate intended-domain witness with `m = 5`, honest rate `6/5`, baseline
dishonest rate `4/5`, efficiency ratio `1/9`, jumping rate `1/10`, and pegging rate `1/2`. -/
noncomputable def intendedDomainParams : SelfishMiningParams where
  m := 5
  hm := by decide
  alpha1 := 6 / 5
  alpha2Tilde := 4 / 5
  tau := 1 / 9
  gamma := 1 / 10
  mu := 1 / 2
  rB := 25 / 2
  rF := 0
  cP := 1 / 2
  cA := 1 / 2
  halpha1 := by norm_num
  halpha2Tilde := by norm_num
  htau := by norm_num
  hgamma_nonneg := by norm_num
  hgamma_lt := by norm_num
  hmu := by norm_num
  hrB := by norm_num
  hrF := by norm_num
  hcP := by norm_num
  hcA := by norm_num

instance : Nonempty SelfishMiningParams := ⟨intendedDomainParams⟩

/-- The benchmark parameter tuple `intendedDomainParams` satisfies the honest-majority condition. -/
theorem isHonestMajority_intendedDomainParams : intendedDomainParams.IsHonestMajority := by
  simp only [SelfishMiningParams.isHonestMajority_iff, SelfishMiningParams.alpha2_def,
    SelfishMiningParams.lambda1_def, SelfishMiningParams.lambda2_def, intendedDomainParams]
  norm_num

/-! ### 2. Fork-attack state space and region partition -/

/-- State `(n₁, n₂)` of the two-branch fork-attack process with maximum dishonest chain bound `m`:
`n₁ ≤ m + 2` honest blocks, `n₂ ≤ m` dishonest blocks, and `n₁ - 2 ≤ n₂` whenever `2 ≤ n₁`. -/
@[ext]
structure OmegaState (m : ℕ) where
  /-- Number `n₁` of honest-pool blocks in the current fork branch (`n₁ ≤ m + 2`). -/
  n1 : ℕ
  /-- Number `n₂` of dishonest-pool blocks in the current fork branch (`n₂ ≤ m`). -/
  n2 : ℕ
  hn1 : n1 ≤ m + 2
  hn2_lower : 2 ≤ n1 → n1 - 2 ≤ n2
  hn2_upper : n2 ≤ m

instance instDecidableEqOmegaState (m : ℕ) : DecidableEq (OmegaState m) :=
  fun s t ↦
    if h1 : s.n1 = t.n1 then
      if h2 : s.n2 = t.n2 then isTrue (OmegaState.ext h1 h2)
      else isFalse fun h ↦ h2 (congrArg OmegaState.n2 h)
    else isFalse fun h ↦ h1 (congrArg OmegaState.n1 h)

/-- Subtype of `Fin (m + 3) × Fin (m + 1)` encoding valid fork-attack coordinates. -/
abbrev OmegaSub (m : ℕ) : Type :=
  { p : Fin (m + 3) × Fin (m + 1) // 2 ≤ p.1.val → p.1.val - 2 ≤ p.2.val }

/-- Equivalence between `OmegaState m` and its bounded `Fin`-pair subtype `OmegaSub m`. -/
def omegaSubEquiv (m : ℕ) : OmegaState m ≃ OmegaSub m where
  toFun s :=
    ⟨(⟨s.n1, Nat.lt_succ_of_le s.hn1⟩, ⟨s.n2, Nat.lt_succ_of_le s.hn2_upper⟩), s.hn2_lower⟩
  invFun p :=
    { n1 := p.1.1.val
      n2 := p.1.2.val
      hn1 := Nat.lt_succ_iff.mp p.1.1.isLt
      hn2_lower := p.2
      hn2_upper := Nat.lt_succ_iff.mp p.1.2.isLt }
  left_inv s := by ext <;> rfl
  right_inv p := by ext <;> rfl

instance instFintypeOmegaState (m : ℕ) : Fintype (OmegaState m) :=
  Fintype.ofEquiv (OmegaSub m) (omegaSubEquiv m).symm

/-- Root state `(0, 0)` representing the genesis/fork starting point before any branch growth. -/
def rootState (m : ℕ) : OmegaState m where
  n1 := 0
  n2 := 0
  hn1 := Nat.zero_le (m + 2)
  hn2_lower h := absurd h (by decide)
  hn2_upper := Nat.zero_le m

/-- Honest block count of `rootState m` is `0`. -/
@[simp, grind =]
theorem rootState_n1 (m : ℕ) : (rootState m).n1 = 0 := rfl

/-- Dishonest block count of `rootState m` is `0`. -/
@[simp, grind =]
theorem rootState_n2 (m : ℕ) : (rootState m).n2 = 0 := rfl

instance instNonemptyOmegaState (m : ℕ) : Nonempty (OmegaState m) :=
  ⟨rootState m⟩

/-- Level slice of states with fixed honest block count `n₁ = k`. -/
def OmegaLevel (m : ℕ) (k : Fin (m + 3)) : Type :=
  { s : OmegaState m // s.n1 = k.val }

instance instDecidableEqOmegaLevel (m : ℕ) (k : Fin (m + 3)) : DecidableEq (OmegaLevel m k) :=
  Subtype.instDecidableEq

instance instFintypeOmegaLevel (m : ℕ) (k : Fin (m + 3)) : Fintype (OmegaLevel m k) :=
  Subtype.fintype (fun s : OmegaState m ↦ s.n1 = k.val)

instance instNonemptyOmegaLevel (m : ℕ) (k : Fin (m + 3)) : Nonempty (OmegaLevel m k) :=
  ⟨⟨{ n1 := k.val
      n2 := k.val - 2
      hn1 := Nat.lt_succ_iff.mp k.isLt
      hn2_lower := fun _ ↦ le_rfl
      hn2_upper := Nat.sub_le_of_le_add (Nat.lt_succ_iff.mp k.isLt) }, rfl⟩⟩

/-- Sigma-type decomposition of `OmegaState m` into level slices `OmegaLevel m k`. -/
def omegaSigmaEquiv (m : ℕ) : OmegaState m ≃ Σ k : Fin (m + 3), OmegaLevel m k where
  toFun s := ⟨⟨s.n1, Nat.lt_succ_of_le s.hn1⟩, ⟨s, rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, ⟨s, hs⟩⟩
    change s.n1 = k at hs
    subst k
    rfl

/-- Boolean indicator of Part A-1: dishonest chain leads by at least two blocks (`n₁ + 2 ≤ n₂`)
and has not yet reached the upper bound `m` (`n₁ ≤ m - 3`, `n₂ ≤ m - 1`). -/
def inPartA1 (m : ℕ) (s : OmegaState m) : Bool :=
  decide (s.n1 ≤ m - 3 ∧ s.n1 + 2 ≤ s.n2 ∧ s.n2 ≤ m - 1)

/-- Characterization of `inPartA1 m s = true`. -/
@[simp, grind =]
theorem inPartA1_eq_true_iff (m : ℕ) (s : OmegaState m) :
    inPartA1 m s = true ↔ s.n1 ≤ m - 3 ∧ s.n1 + 2 ≤ s.n2 ∧ s.n2 ≤ m - 1 := by
  simp [inPartA1]

/-- Boolean indicator of Part A-2: dishonest chain reaches maximum length `n₂ = m` (`n₁ ≤ m - 2`),
forcing immediate blockchain pegging. -/
def inPartA2 (m : ℕ) (s : OmegaState m) : Bool :=
  decide (s.n1 ≤ m - 2 ∧ s.n2 = m)

/-- Characterization of `inPartA2 m s = true`. -/
@[simp, grind =]
theorem inPartA2_eq_true_iff (m : ℕ) (s : OmegaState m) :
    inPartA2 m s = true ↔ s.n1 ≤ m - 2 ∧ s.n2 = m := by
  simp [inPartA2]

/-- Boolean indicator of Part B: honest chain leads by two blocks (`2 ≤ n₁` and `n₂ + 2 = n₁`),
winning the fork competition. -/
def inPartB {m : ℕ} (s : OmegaState m) : Bool :=
  decide (2 ≤ s.n1 ∧ s.n2 + 2 = s.n1)

/-- Characterization of `inPartB s = true`. -/
@[simp, grind =]
theorem inPartB_eq_true_iff {m : ℕ} (s : OmegaState m) :
    inPartB s = true ↔ 2 ≤ s.n1 ∧ s.n2 + 2 = s.n1 := by
  simp [inPartB]

/-- Part A-1 and Part A-2 are disjoint for `5 ≤ m`. -/
theorem inPartA2_eq_false_of_inPartA1 {m : ℕ} (hm : 5 ≤ m) {s : OmegaState m}
    (h : inPartA1 m s = true) : inPartA2 m s = false := by
  rw [inPartA1_eq_true_iff] at h
  rw [Bool.eq_false_iff, ne_eq, inPartA2_eq_true_iff]
  omega

/-- Part A-1 and Part B are disjoint. -/
theorem inPartB_eq_false_of_inPartA1 {m : ℕ} {s : OmegaState m}
    (h : inPartA1 m s = true) : inPartB s = false := by
  rw [inPartA1_eq_true_iff] at h
  rw [Bool.eq_false_iff, ne_eq, inPartB_eq_true_iff]
  omega

/-- Part A-2 and Part B are disjoint for `5 ≤ m`. -/
theorem inPartB_eq_false_of_inPartA2 {m : ℕ} (hm : 5 ≤ m) {s : OmegaState m}
    (h : inPartA2 m s = true) : inPartB s = false := by
  rw [inPartA2_eq_true_iff] at h
  rw [Bool.eq_false_iff, ne_eq, inPartB_eq_true_iff]
  omega

/-- Mutual non-membership of Part A-1 and Part A-2 for `5 ≤ m`. -/
theorem not_inPartA1_and_inPartA2 {m : ℕ} (hm : 5 ≤ m) (s : OmegaState m) :
    ¬ (inPartA1 m s = true ∧ inPartA2 m s = true) := by
  rintro ⟨h1, h2⟩
  have hfalse := inPartA2_eq_false_of_inPartA1 hm h1
  rw [h2] at hfalse
  contradiction

/-- Mutual non-membership of Part A-1 and Part B. -/
theorem not_inPartA1_and_inPartB {m : ℕ} (s : OmegaState m) :
    ¬ (inPartA1 m s = true ∧ inPartB s = true) := by
  rintro ⟨h1, h2⟩
  have hfalse := inPartB_eq_false_of_inPartA1 h1
  rw [h2] at hfalse
  contradiction

/-- Mutual non-membership of Part A-2 and Part B for `5 ≤ m`. -/
theorem not_inPartA2_and_inPartB {m : ℕ} (hm : 5 ≤ m) (s : OmegaState m) :
    ¬ (inPartA2 m s = true ∧ inPartB s = true) := by
  rintro ⟨h1, h2⟩
  have hfalse := inPartB_eq_false_of_inPartA2 hm h1
  rw [h2] at hfalse
  contradiction

/-- The root state `(0, 0)` does not lie in Part A-1. -/
theorem inPartA1_rootState (m : ℕ) : inPartA1 m (rootState m) = false := by
  rw [Bool.eq_false_iff, ne_eq, inPartA1_eq_true_iff]
  simp

/-- The root state `(0, 0)` does not lie in Part A-2 when `5 ≤ m`. -/
theorem inPartA2_rootState {m : ℕ} (hm : 5 ≤ m) : inPartA2 m (rootState m) = false := by
  rw [Bool.eq_false_iff, ne_eq, inPartA2_eq_true_iff]
  simp only [rootState_n1, rootState_n2]
  omega

/-- The root state `(0, 0)` does not lie in Part B. -/
theorem inPartB_rootState (m : ℕ) : inPartB (rootState m) = false := by
  rw [Bool.eq_false_iff, ne_eq, inPartB_eq_true_iff]
  simp

/-- Any state in Part A-1 is distinct from `rootState m`. -/
theorem ne_rootState_of_inPartA1 {m : ℕ} {s : OmegaState m}
    (h : inPartA1 m s = true) : s ≠ rootState m := by
  rintro rfl
  rw [inPartA1_rootState m] at h
  contradiction

/-- Any state in Part A-2 is distinct from `rootState m` when `5 ≤ m`. -/
theorem ne_rootState_of_inPartA2 {m : ℕ} (hm : 5 ≤ m) {s : OmegaState m}
    (h : inPartA2 m s = true) : s ≠ rootState m := by
  rintro rfl
  rw [inPartA2_rootState hm] at h
  contradiction

/-- Any state in Part B is distinct from `rootState m`. -/
theorem ne_rootState_of_inPartB {m : ℕ} {s : OmegaState m}
    (h : inPartB s = true) : s ≠ rootState m := by
  rintro rfl
  rw [inPartB_rootState m] at h
  contradiction

/-- Necessary and sufficient condition for `(s.n1 + 1, s.n2)` to be a valid state. -/
theorem honestStep_cond_iff {m : ℕ} (s : OmegaState m) :
    (s.n1 + 1 ≤ m + 2 ∧ (2 ≤ s.n1 + 1 → s.n1 + 1 - 2 ≤ s.n2)) ↔ inPartB s = false := by
  have h1 := s.hn1
  have h2 := s.hn2_lower
  have h3 := s.hn2_upper
  rw [Bool.eq_false_iff, ne_eq, inPartB_eq_true_iff]
  omega

/-- Honest mining transition `(n₁, n₂) ↦ (n₁ + 1, n₂)` available whenever `s` is not in Part B. -/
def downStep {m : ℕ} (s : OmegaState m) (h : inPartB s = false) : OmegaState m where
  n1 := s.n1 + 1
  n2 := s.n2
  hn1 := ((honestStep_cond_iff s).mpr h).1
  hn2_lower := ((honestStep_cond_iff s).mpr h).2
  hn2_upper := s.hn2_upper

/-- First coordinate of `downStep s h` is `s.n1 + 1`. -/
@[simp, grind =]
theorem downStep_n1 {m : ℕ} (s : OmegaState m) (h : inPartB s = false) :
    (downStep s h).n1 = s.n1 + 1 := rfl

/-- Second coordinate of `downStep s h` is `s.n2`. -/
@[simp, grind =]
theorem downStep_n2 {m : ℕ} (s : OmegaState m) (h : inPartB s = false) :
    (downStep s h).n2 = s.n2 := rfl

/-- An honest mining transition moves to a strictly distinct state. -/
theorem downStep_ne_self {m : ℕ} (s : OmegaState m) (h : inPartB s = false) :
    downStep s h ≠ s := by
  intro heq
  have h1 := congrArg OmegaState.n1 heq
  simp at h1

/-- Dishonest mining transition `(n₁, n₂) ↦ (n₁, n₂ + 1)` available whenever `s.n2 < m`. -/
def rightStep {m : ℕ} (s : OmegaState m) (h : s.n2 < m) : OmegaState m where
  n1 := s.n1
  n2 := s.n2 + 1
  hn1 := s.hn1
  hn2_lower h2 := le_trans (s.hn2_lower h2) (Nat.le_succ s.n2)
  hn2_upper := h

/-- First coordinate of `rightStep s h` is `s.n1`. -/
@[simp, grind =]
theorem rightStep_n1 {m : ℕ} (s : OmegaState m) (h : s.n2 < m) :
    (rightStep s h).n1 = s.n1 := rfl

/-- Second coordinate of `rightStep s h` is `s.n2 + 1`. -/
@[simp, grind =]
theorem rightStep_n2 {m : ℕ} (s : OmegaState m) (h : s.n2 < m) :
    (rightStep s h).n2 = s.n2 + 1 := rfl

/-- A dishonest mining transition moves to a strictly distinct state. -/
theorem rightStep_ne_self {m : ℕ} (s : OmegaState m) (h : s.n2 < m) :
    rightStep s h ≠ s := by
  intro heq
  have h2 := congrArg OmegaState.n2 heq
  simp at h2

/-- Every state in Part A-1 satisfies `s.n2 < m`. -/
theorem lt_of_inPartA1 {m : ℕ} {s : OmegaState m} (h : inPartA1 m s = true) : s.n2 < m := by
  rw [inPartA1_eq_true_iff] at h
  omega

/-! ### 3. Blockchain-pegged policy and infinitesimal generator -/

/-- State-dependent blockchain-pegged probability under threshold policy `p`: equals `p` on
Part A-1, `1` on Part A-2, and `0` elsewhere. -/
noncomputable def peggingProb (m : ℕ) (p : ℝ) (s : OmegaState m) : ℝ :=
  if inPartA1 m s then p else if inPartA2 m s then 1 else 0

/-- Definitional expansion of `peggingProb`. -/
theorem peggingProb_def (m : ℕ) (p : ℝ) (s : OmegaState m) :
    peggingProb m p s = if inPartA1 m s then p else if inPartA2 m s then 1 else 0 := rfl

/-- On Part A-1, `peggingProb m p s` evaluates to `p`. -/
@[simp, grind =]
theorem peggingProb_of_inPartA1 {m : ℕ} (p : ℝ) {s : OmegaState m} (h : inPartA1 m s = true) :
    peggingProb m p s = p := by
  simp [peggingProb_def, h]

/-- On Part A-2 (when `5 ≤ m`), `peggingProb m p s` evaluates to `1`. -/
@[simp, grind =]
theorem peggingProb_of_inPartA2 {m : ℕ} (hm : 5 ≤ m) (p : ℝ) {s : OmegaState m}
    (h : inPartA2 m s = true) : peggingProb m p s = 1 := by
  have h1 : inPartA1 m s = false := by
    cases hb : inPartA1 m s
    · rfl
    · exact absurd ⟨hb, h⟩ (not_inPartA1_and_inPartA2 hm s)
  simp [peggingProb_def, h1, h]

/-- Outside Part A-1 and Part A-2, `peggingProb m p s` evaluates to `0`. -/
@[simp, grind =]
theorem peggingProb_of_not_inPartA {m : ℕ} (p : ℝ) {s : OmegaState m}
    (h1 : inPartA1 m s = false) (h2 : inPartA2 m s = false) :
    peggingProb m p s = 0 := by
  simp [peggingProb_def, h1, h2]

/-- Whenever `p ∈ [0, 1]`, `peggingProb m p s` lies in `[0, 1]` at every state `s`. -/
theorem peggingProb_mem_Icc {m : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (s : OmegaState m) :
    peggingProb m p s ∈ Set.Icc (0 : ℝ) 1 := by
  rw [peggingProb_def]
  split_ifs
  · exact hp
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Off-diagonal transition rate from `s` to `t` under blockchain-pegged policy `p`:
- honest block step `(n₁, n₂) ↦ (n₁ + 1, n₂)` at rate `λ₁`,
- dishonest block step `(n₁, n₂) ↦ (n₁, n₂ + 1)` at rate `(1 - p)λ₂` on Part A-1 and `λ₂`
  elsewhere,
- pegging reset `s ↦ (0, 0)` (`s ≠ (0, 0)`) at rate `μ p` on Part A-1 and `μ` on Part A-2 ∪ Part B.
-/
noncomputable def offDiagRate (P : SelfishMiningParams) (p : ℝ) (s t : OmegaState P.m) : ℝ :=
  if t.n1 = s.n1 + 1 ∧ t.n2 = s.n2 then
    P.lambda1
  else if t.n1 = s.n1 ∧ t.n2 = s.n2 + 1 then
    if inPartA1 P.m s then (1 - p) * P.lambda2 else P.lambda2
  else if s ≠ rootState P.m ∧ t = rootState P.m then
    if inPartA1 P.m s then P.mu * p
    else if inPartA2 P.m s || inPartB s then P.mu
    else 0
  else 0

/-- Definitional expansion of `offDiagRate`. -/
theorem offDiagRate_def (P : SelfishMiningParams) (p : ℝ) (s t : OmegaState P.m) :
    offDiagRate P p s t =
      if t.n1 = s.n1 + 1 ∧ t.n2 = s.n2 then
        P.lambda1
      else if t.n1 = s.n1 ∧ t.n2 = s.n2 + 1 then
        if inPartA1 P.m s then (1 - p) * P.lambda2 else P.lambda2
      else if s ≠ rootState P.m ∧ t = rootState P.m then
        if inPartA1 P.m s then P.mu * p
        else if inPartA2 P.m s || inPartB s then P.mu
        else 0
      else 0 := rfl

/-- Diagonal evaluation `offDiagRate P p s s = 0`. -/
@[simp, grind =]
theorem offDiagRate_self (P : SelfishMiningParams) (p : ℝ) (s : OmegaState P.m) :
    offDiagRate P p s s = 0 := by
  simp [offDiagRate_def]

/-- Honest-step off-diagonal rate `offDiagRate P p s (downStep s h) = P.lambda1`. -/
@[simp, grind =]
theorem offDiagRate_downStep (P : SelfishMiningParams) (p : ℝ) (s : OmegaState P.m)
    (h : inPartB s = false) : offDiagRate P p s (downStep s h) = P.lambda1 := by
  simp [offDiagRate_def]

/-- Dishonest-step off-diagonal rate `offDiagRate P p s (rightStep s h)`. -/
@[simp, grind =]
theorem offDiagRate_rightStep (P : SelfishMiningParams) (p : ℝ) (s : OmegaState P.m)
    (h : s.n2 < P.m) :
    offDiagRate P p s (rightStep s h) =
      if inPartA1 P.m s then (1 - p) * P.lambda2 else P.lambda2 := by
  simp [offDiagRate_def]

/-- Reset transition rate `offDiagRate P p s (rootState P.m)` when `s ≠ rootState P.m`. -/
theorem offDiagRate_rootState (P : SelfishMiningParams) (p : ℝ) {s : OmegaState P.m}
    (hs : s ≠ rootState P.m) :
    offDiagRate P p s (rootState P.m) =
      if inPartA1 P.m s then P.mu * p
      else if inPartA2 P.m s || inPartB s then P.mu
      else 0 := by
  have h1 : ¬ ((rootState P.m).n1 = s.n1 + 1 ∧ (rootState P.m).n2 = s.n2) := by simp
  have h2 : ¬ ((rootState P.m).n1 = s.n1 ∧ (rootState P.m).n2 = s.n2 + 1) := by simp
  simp only [offDiagRate_def, ne_eq, h1, ↓reduceIte, h2, hs, not_false_eq_true, and_self]

/-- All off-diagonal rates are nonnegative whenever `p ∈ [0, 1]`. -/
theorem offDiagRate_nonneg (P : SelfishMiningParams) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (s t : OmegaState P.m) : 0 ≤ offDiagRate P p s t := by
  rw [offDiagRate_def]
  split_ifs
  · exact P.lambda1_pos.le
  · exact mul_nonneg (sub_nonneg.mpr hp.2) P.lambda2_pos.le
  · exact P.lambda2_pos.le
  · exact mul_nonneg P.hmu.le hp.1
  · exact P.hmu.le
  · exact le_rfl
  · exact le_rfl

/-- `offDiagRate P p` has nonnegative off-diagonal entries whenever `p ∈ [0, 1]`. -/
theorem hasNonnegOffDiag_offDiagRate (P : SelfishMiningParams) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.HasNonnegOffDiag (offDiagRate P p) :=
  fun _ _ _ ↦ offDiagRate_nonneg P hp _ _

/-- Conservative infinitesimal generator `Q^(p)` of the policy-controlled fork-attack process. -/
noncomputable def generator (P : SelfishMiningParams) (p : ℝ) :
    Matrix (OmegaState P.m) (OmegaState P.m) ℝ :=
  ProbabilityTheory.jumpRateMatrix (offDiagRate P p)

/-- Definitional expansion of `generator`. -/
theorem generator_def (P : SelfishMiningParams) (p : ℝ) :
    generator P p = ProbabilityTheory.jumpRateMatrix (offDiagRate P p) := rfl

/-- Off-diagonal entry evaluation of `generator P p`. -/
@[simp, grind =]
theorem generator_apply_of_ne (P : SelfishMiningParams) (p : ℝ) {s t : OmegaState P.m}
    (hst : s ≠ t) : generator P p s t = offDiagRate P p s t :=
  ProbabilityTheory.jumpRateMatrix_of_ne (offDiagRate P p) hst

private noncomputable def honestTerm (P : SelfishMiningParams)
    (s t : OmegaState P.m) : ℝ :=
  if hH : inPartB s = false then
    if t = downStep s hH then P.lambda1 else 0
  else 0

private noncomputable def dishonestTerm (P : SelfishMiningParams) (p : ℝ)
    (s t : OmegaState P.m) : ℝ :=
  if hD : s.n2 < P.m then
    if t = rightStep s hD then
      if inPartA1 P.m s then (1 - p) * P.lambda2 else P.lambda2
    else 0
  else 0

private noncomputable def resetTerm (P : SelfishMiningParams) (p : ℝ)
    (s t : OmegaState P.m) : ℝ :=
  if s ≠ rootState P.m then
    if t = rootState P.m then
      if inPartA1 P.m s then P.mu * p
      else if inPartA2 P.m s || inPartB s then P.mu
      else 0
    else 0
  else 0

private lemma honestTerm_eq (P : SelfishMiningParams) (s t : OmegaState P.m) :
    honestTerm P s t =
      if t.n1 = s.n1 + 1 ∧ t.n2 = s.n2 then P.lambda1 else 0 := by
  cases hB : inPartB s
  · have heq : (t = downStep s hB) ↔ (t.n1 = s.n1 + 1 ∧ t.n2 = s.n2) :=
      ⟨fun h ↦ ⟨by simp [h], by simp [h]⟩, fun h ↦ OmegaState.ext h.1 h.2⟩
    simp only [honestTerm, hB, ↓reduceDIte, heq]
  · have hnot : ¬ (t.n1 = s.n1 + 1 ∧ t.n2 = s.n2) := fun h1 ↦ by
      have h1_1 : s.n1 + 1 ≤ P.m + 2 := by have := t.hn1; omega
      have h1_2 : 2 ≤ s.n1 + 1 → s.n1 + 1 - 2 ≤ s.n2 := fun h2 ↦ by
        have := t.hn2_lower (by omega)
        omega
      have hf : inPartB s = false := (honestStep_cond_iff s).mp ⟨h1_1, h1_2⟩
      rw [hB] at hf
      contradiction
    simp [honestTerm, hB, hnot]

private lemma dishonestTerm_eq (P : SelfishMiningParams) (p : ℝ) (s t : OmegaState P.m) :
    dishonestTerm P p s t =
      if t.n1 = s.n1 ∧ t.n2 = s.n2 + 1 then
        if inPartA1 P.m s then (1 - p) * P.lambda2 else P.lambda2
      else 0 := by
  by_cases hD : s.n2 < P.m
  · have heq : (t = rightStep s hD) ↔ (t.n1 = s.n1 ∧ t.n2 = s.n2 + 1) :=
      ⟨fun h ↦ ⟨by simp [h], by simp [h]⟩, fun h ↦ OmegaState.ext h.1 h.2⟩
    simp only [dishonestTerm, hD, ↓reduceDIte, heq]
  · have hnot : ¬ (t.n1 = s.n1 ∧ t.n2 = s.n2 + 1) := fun h2 ↦ by
      have := t.hn2_upper
      omega
    simp only [dishonestTerm, hD, ↓reduceDIte, hnot, ↓reduceIte]

private lemma resetTerm_eq (P : SelfishMiningParams) (p : ℝ) (s t : OmegaState P.m) :
    resetTerm P p s t =
      if s ≠ rootState P.m ∧ t = rootState P.m then
        if inPartA1 P.m s then P.mu * p
        else if inPartA2 P.m s || inPartB s then P.mu
        else 0
      else 0 := by
  by_cases hs : s ≠ rootState P.m <;> by_cases ht : t = rootState P.m <;>
    simp [resetTerm, hs, ht]

private lemma offDiagRate_eq_add (P : SelfishMiningParams) (p : ℝ) (s t : OmegaState P.m) :
    offDiagRate P p s t =
      honestTerm P s t + dishonestTerm P p s t + resetTerm P p s t := by
  rw [offDiagRate_def, honestTerm_eq, dishonestTerm_eq, resetTerm_eq]
  by_cases h1 : t.n1 = s.n1 + 1 ∧ t.n2 = s.n2
  · have h2' : ¬ (s.n1 + 1 = s.n1 ∧ s.n2 = s.n2 + 1) := by omega
    have h3 : ¬ (s ≠ rootState P.m ∧ t = rootState P.m) := fun h ↦ by
      have hn : t.n1 = 0 := by rw [h.2]; rfl
      omega
    simp only [h1.1, h1.2, and_self, ↓reduceIte, h2', h3, add_zero]
  · by_cases h2 : t.n1 = s.n1 ∧ t.n2 = s.n2 + 1
    · have h1' : ¬ (s.n1 = s.n1 + 1 ∧ s.n2 + 1 = s.n2) := by omega
      have h3 : ¬ (s ≠ rootState P.m ∧ t = rootState P.m) := fun h ↦ by
        have hn : t.n2 = 0 := by rw [h.2]; rfl
        omega
      simp only [h2.1, h2.2, and_self, ↓reduceIte, h1', h3, zero_add, add_zero]
    · by_cases h3 : s ≠ rootState P.m ∧ t = rootState P.m
      · have h1' : ¬ ((rootState P.m).n1 = s.n1 + 1 ∧ (rootState P.m).n2 = s.n2) := by simp
        have h2' : ¬ ((rootState P.m).n1 = s.n1 ∧ (rootState P.m).n2 = s.n2 + 1) := by simp
        simp only [ne_eq, h3.1, not_false_eq_true, h3.2, and_self, ↓reduceIte, h1', h2', zero_add]
      · simp only [h1, ↓reduceIte, h2, h3, add_zero]

private lemma sum_honestTerm (P : SelfishMiningParams) (s : OmegaState P.m) :
    ∑ t ∈ Finset.univ.erase s, honestTerm P s t =
      if inPartB s = false then P.lambda1 else 0 := by
  by_cases hH : inPartB s = false
  · have hmem : downStep s hH ∈ Finset.univ.erase s :=
      Finset.mem_erase.mpr ⟨downStep_ne_self s hH, Finset.mem_univ _⟩
    simp [honestTerm, hH, Finset.sum_ite_eq', hmem]
  · simp [honestTerm, hH]

private lemma sum_dishonestTerm (P : SelfishMiningParams) (p : ℝ) (s : OmegaState P.m) :
    ∑ t ∈ Finset.univ.erase s, dishonestTerm P p s t =
      if s.n2 < P.m then
        if inPartA1 P.m s then (1 - p) * P.lambda2 else P.lambda2
      else 0 := by
  by_cases hD : s.n2 < P.m
  · have hmem : rightStep s hD ∈ Finset.univ.erase s :=
      Finset.mem_erase.mpr ⟨rightStep_ne_self s hD, Finset.mem_univ _⟩
    simp [dishonestTerm, hD, Finset.sum_ite_eq', hmem]
  · simp [dishonestTerm, hD]

private lemma sum_resetTerm (P : SelfishMiningParams) (p : ℝ) (s : OmegaState P.m) :
    ∑ t ∈ Finset.univ.erase s, resetTerm P p s t =
      if s ≠ rootState P.m then
        if inPartA1 P.m s then P.mu * p
        else if inPartA2 P.m s || inPartB s then P.mu
        else 0
      else 0 := by
  by_cases hs : s ≠ rootState P.m
  · have hmem : rootState P.m ∈ Finset.univ.erase s :=
      Finset.mem_erase.mpr ⟨hs.symm, Finset.mem_univ _⟩
    simp [resetTerm, hs, Finset.sum_ite_eq', hmem]
  · simp [resetTerm, hs]

/-- Explicit formula for the diagonal entry `generator P p s s` as the negated total outgoing
rate from `s`. -/
theorem generator_diag_eq (P : SelfishMiningParams) (p : ℝ) (s : OmegaState P.m) :
    generator P p s s =
      -((if inPartB s = false then P.lambda1 else 0) +
        (if s.n2 < P.m then
          if inPartA1 P.m s then (1 - p) * P.lambda2 else P.lambda2
        else 0) +
        (if s ≠ rootState P.m then
          if inPartA1 P.m s then P.mu * p
          else if inPartA2 P.m s || inPartB s then P.mu
          else 0
        else 0)) := by
  rw [generator_def, ProbabilityTheory.jumpRateMatrix_diag]
  simp_rw [offDiagRate_eq_add, Finset.sum_add_distrib, sum_honestTerm, sum_dishonestTerm,
    sum_resetTerm]

/-- Diagonal entry of `generator P p` on Part A-1: `-(λ₁ + (1 - p)λ₂ + μ p)`. -/
theorem generator_diag_of_inPartA1 (P : SelfishMiningParams) (p : ℝ) {s : OmegaState P.m}
    (h : inPartA1 P.m s = true) :
    generator P p s s = -(P.lambda1 + (1 - p) * P.lambda2 + P.mu * p) := by
  have hB : inPartB s = false := inPartB_eq_false_of_inPartA1 h
  have hlt : s.n2 < P.m := lt_of_inPartA1 h
  have hne : s ≠ rootState P.m := ne_rootState_of_inPartA1 h
  simp only [generator_diag_eq, ne_eq, hB, ↓reduceIte, hlt, h, hne, not_false_eq_true]

/-- Diagonal entry of `generator P p` on Part A-2: `-(λ₁ + μ)`. -/
theorem generator_diag_of_inPartA2 (P : SelfishMiningParams) (p : ℝ) {s : OmegaState P.m}
    (h : inPartA2 P.m s = true) :
    generator P p s s = -(P.lambda1 + P.mu) := by
  have h1 : inPartA1 P.m s = false := by
    cases hb : inPartA1 P.m s
    · rfl
    · exact absurd ⟨hb, h⟩ (not_inPartA1_and_inPartA2 P.hm s)
  have hB : inPartB s = false := inPartB_eq_false_of_inPartA2 P.hm h
  have hnlt : ¬ s.n2 < P.m := by
    rw [inPartA2_eq_true_iff] at h
    omega
  have hne : s ≠ rootState P.m := ne_rootState_of_inPartA2 P.hm h
  simp only [generator_diag_eq, ne_eq, hB, ↓reduceIte, hnlt, add_zero, hne, not_false_eq_true, h1,
    Bool.false_eq_true, h, Bool.true_or]

/-- Diagonal entry of `generator P p` on Part B when `s.n2 < P.m`: `-(λ₂ + μ)`. -/
theorem generator_diag_of_inPartB_of_lt (P : SelfishMiningParams) (p : ℝ) {s : OmegaState P.m}
    (h : inPartB s = true) (hlt : s.n2 < P.m) :
    generator P p s s = -(P.lambda2 + P.mu) := by
  have h1 : inPartA1 P.m s = false := by
    cases hb : inPartA1 P.m s
    · rfl
    · exact absurd ⟨hb, h⟩ (not_inPartA1_and_inPartB s)
  have hne : s ≠ rootState P.m := ne_rootState_of_inPartB h
  simp only [generator_diag_eq, ne_eq, h, Bool.true_eq_false, ↓reduceIte, zero_add, hlt, h1,
    Bool.false_eq_true, hne, not_false_eq_true, Bool.or_true]

/-- Diagonal entry of `generator P p` at the corner state `(m + 2, m)` of Part B: `-μ`. -/
theorem generator_diag_of_inPartB_of_eq (P : SelfishMiningParams) (p : ℝ) {s : OmegaState P.m}
    (h : inPartB s = true) (heq : s.n2 = P.m) :
    generator P p s s = -P.mu := by
  have h1 : inPartA1 P.m s = false := by
    cases hb : inPartA1 P.m s
    · rfl
    · exact absurd ⟨hb, h⟩ (not_inPartA1_and_inPartB s)
  have hnlt : ¬ s.n2 < P.m := by omega
  have hne : s ≠ rootState P.m := ne_rootState_of_inPartB h
  simp only [generator_diag_eq, ne_eq, h, Bool.true_eq_false, ↓reduceIte, zero_add, hnlt, add_zero,
    hne, not_false_eq_true, h1, Bool.false_eq_true, Bool.or_true]

/-- Diagonal entry of `generator P p` in the competitive region when `s.n2 < P.m`:
`-(λ₁ + λ₂)`. -/
theorem generator_diag_of_competitive_of_lt (P : SelfishMiningParams) (p : ℝ)
    {s : OmegaState P.m} (h1 : inPartA1 P.m s = false) (h2 : inPartA2 P.m s = false)
    (hB : inPartB s = false) (hlt : s.n2 < P.m) :
    generator P p s s = -(P.lambda1 + P.lambda2) := by
  simp only [generator_diag_eq, hB, ↓reduceIte, hlt, h1, Bool.false_eq_true, h2, Bool.or_self,
    ite_self, add_zero]

/-- Diagonal entry of `generator P p` in the competitive region when `s.n2 = P.m`: `-λ₁`. -/
theorem generator_diag_of_competitive_of_eq (P : SelfishMiningParams) (p : ℝ)
    {s : OmegaState P.m} (h1 : inPartA1 P.m s = false) (h2 : inPartA2 P.m s = false)
    (hB : inPartB s = false) (heq : s.n2 = P.m) :
    generator P p s s = -P.lambda1 := by
  have hnlt : ¬ s.n2 < P.m := by omega
  simp only [generator_diag_eq, hB, ↓reduceIte, hnlt, add_zero, h1, Bool.false_eq_true, h2,
    Bool.or_self, ite_self]

/-- For every `p ∈ [0, 1]`, `generator P p` is a conservative Markov generator. -/
theorem isMarkovGenerator_generator (P : SelfishMiningParams) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (generator P p).IsMarkovGenerator :=
  (Matrix.isMarkovGenerator_jumpRateMatrix_iff (offDiagRate P p)).mpr
    (hasNonnegOffDiag_offDiagRate P hp)

private lemma jumpRateMatrix_sub {S : Type*} [Fintype S] (q₁ q₂ : S → S → ℝ) :
    ProbabilityTheory.jumpRateMatrix q₁ - ProbabilityTheory.jumpRateMatrix q₂ =
      ProbabilityTheory.jumpRateMatrix (fun s t ↦ q₁ s t - q₂ s t) := by
  classical
  ext s t
  by_cases hst : s = t
  · subst hst
    simp only [Matrix.sub_apply, ProbabilityTheory.jumpRateMatrix_diag, Finset.sum_sub_distrib]
    ring
  · simp [ProbabilityTheory.jumpRateMatrix_of_ne, hst]

private lemma smul_jumpRateMatrix {S : Type*} [Fintype S] (c : ℝ) (q : S → S → ℝ) :
    c • ProbabilityTheory.jumpRateMatrix q =
      ProbabilityTheory.jumpRateMatrix (fun s t ↦ c * q s t) := by
  classical
  ext s t
  by_cases hst : s = t
  · subst hst
    simp only [Matrix.smul_apply, smul_eq_mul, ProbabilityTheory.jumpRateMatrix_diag]
    rw [mul_neg, Finset.mul_sum]
  · simp [ProbabilityTheory.jumpRateMatrix_of_ne, hst]

/-- Exact affine policy dependence of the infinitesimal generator:
`Q^(p) - Q^(q) = (p - q) • (Q^(1) - Q^(0))`. -/
theorem generator_sub_generator (P : SelfishMiningParams) (p q : ℝ) :
    generator P p - generator P q = (p - q) • (generator P 1 - generator P 0) := by
  rw [generator_def, generator_def, generator_def, generator_def, jumpRateMatrix_sub,
    jumpRateMatrix_sub, smul_jumpRateMatrix]
  congr 1
  ext s t
  rw [offDiagRate_def, offDiagRate_def, offDiagRate_def, offDiagRate_def]
  split_ifs <;> ring

/-- Action of the generator slope `Q^(1) - Q^(0)` on an observable `g` at a state `s` in
Part A-1. -/
theorem generatorSlope_mulVec_apply_of_inPartA1 (P : SelfishMiningParams)
    (g : OmegaState P.m → ℝ) {s : OmegaState P.m} (hs : inPartA1 P.m s = true) :
    ((generator P 1 - generator P 0) *ᵥ g) s =
      P.mu * g (rootState P.m) - (P.mu - P.lambda2) * g s -
        P.lambda2 * g (rightStep s (lt_of_inPartA1 hs)) := by
  rw [Matrix.sub_mulVec, Pi.sub_apply, generator_def, generator_def,
    ProbabilityTheory.jumpRateMatrix_mulVec_apply, ProbabilityTheory.jumpRateMatrix_mulVec_apply,
    ProbabilityTheory.jumpGenerator_eq_sum_erase, ProbabilityTheory.jumpGenerator_eq_sum_erase,
    ← Finset.sum_sub_distrib]
  have hD : s.n2 < P.m := lt_of_inPartA1 hs
  have hne : s ≠ rootState P.m := ne_rootState_of_inPartA1 hs
  have hdiff (t : OmegaState P.m) :
      offDiagRate P 1 s t * (g t - g s) - offDiagRate P 0 s t * (g t - g s) =
        (if t = rightStep s hD then -P.lambda2 * (g t - g s) else 0) +
          (if t = rootState P.m then P.mu * (g t - g s) else 0) := by
    rw [offDiagRate_eq_add P 1 s t, offDiagRate_eq_add P 0 s t]
    simp only [dishonestTerm, resetTerm, hD, ↓reduceDIte, hs, ↓reduceIte, hne, ne_eq,
      not_false_eq_true]
    split_ifs <;> ring
  simp_rw [hdiff, Finset.sum_add_distrib]
  have hmemR : rightStep s hD ∈ Finset.univ.erase s :=
    Finset.mem_erase.mpr ⟨rightStep_ne_self s hD, Finset.mem_univ _⟩
  have hmem0 : rootState P.m ∈ Finset.univ.erase s :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  simp only [Finset.sum_ite_eq', hmemR, ↓reduceIte, hmem0]
  ring

/-- Action of the generator slope `Q^(1) - Q^(0)` on an observable `g` vanishes outside
Part A-1. -/
theorem generatorSlope_mulVec_apply_of_not_inPartA1 (P : SelfishMiningParams)
    (g : OmegaState P.m → ℝ) {s : OmegaState P.m} (hs : inPartA1 P.m s = false) :
    ((generator P 1 - generator P 0) *ᵥ g) s = 0 := by
  rw [Matrix.sub_mulVec, Pi.sub_apply, generator_def, generator_def,
    ProbabilityTheory.jumpRateMatrix_mulVec_apply, ProbabilityTheory.jumpRateMatrix_mulVec_apply,
    ProbabilityTheory.jumpGenerator_eq_sum_erase, ProbabilityTheory.jumpGenerator_eq_sum_erase,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  have heq : offDiagRate P 1 s t = offDiagRate P 0 s t := by
    simp [offDiagRate_def, hs]
  rw [heq, sub_self]

/-- Complete pointwise evaluation of `(Q^(1) - Q^(0)) *ᵥ g` across all states `s`. -/
theorem generatorSlope_mulVec_apply (P : SelfishMiningParams) (g : OmegaState P.m → ℝ)
    (s : OmegaState P.m) :
    ((generator P 1 - generator P 0) *ᵥ g) s =
      if hs : inPartA1 P.m s = true then
        P.mu * g (rootState P.m) - (P.mu - P.lambda2) * g s -
          P.lambda2 * g (rightStep s (lt_of_inPartA1 hs))
      else 0 := by
  by_cases hs : inPartA1 P.m s = true
  · simp only [hs, ↓reduceDIte]
    exact generatorSlope_mulVec_apply_of_inPartA1 P g hs
  · have hfalse : inPartA1 P.m s = false := Bool.eq_false_iff.mpr hs
    simp only [hs]
    exact generatorSlope_mulVec_apply_of_not_inPartA1 P g hfalse

/-! ### 4. Irreducibility and uniformized-chain unichainness -/

private lemma pow_apply_pos_mul {S : Type*} [Fintype S] [DecidableEq S]
    {A : Matrix S S ℝ} (hA : ∀ u v, 0 ≤ A u v) {k₁ k₂ : ℕ} {u v w : S}
    (h1 : 0 < (A ^ k₁) u v) (h2 : 0 < (A ^ k₂) v w) :
    0 < (A ^ (k₁ + k₂)) u w := by
  rw [pow_add, Matrix.mul_apply]
  exact Finset.sum_pos'
    (fun x _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hA k₁ u x) (Matrix.pow_apply_nonneg hA k₂ x w))
    ⟨v, Finset.mem_univ v, mul_pos h1 h2⟩

private lemma exists_pow_pos_to_partB {m : ℕ} (A : Matrix (OmegaState m) (OmegaState m) ℝ)
    (hA : ∀ u v, 0 ≤ A u v)
    (hdown : ∀ u (h : inPartB u = false), 0 < A u (downStep u h)) :
    ∀ d : ℕ, ∀ s : OmegaState m, s.n2 + 2 - s.n1 = d →
      ∃ k : ℕ, ∃ t : OmegaState m, inPartB t = true ∧ 0 < (A ^ k) s t := by
  intro d
  induction d with
  | zero =>
    intro s hd
    have hle : s.n1 ≤ s.n2 + 2 := by
      have := s.hn2_lower
      omega
    have heq : s.n2 + 2 = s.n1 := by omega
    have hB : inPartB s = true := (inPartB_eq_true_iff s).mpr ⟨by omega, heq⟩
    exact ⟨0, s, hB, by simp⟩
  | succ d ih =>
    intro s hd
    have hlt : s.n1 < s.n2 + 2 := by omega
    have hnotB : inPartB s = false := by
      rw [Bool.eq_false_iff, ne_eq, inPartB_eq_true_iff]
      omega
    let s' := downStep s hnotB
    have hd' : s'.n2 + 2 - s'.n1 = d := by
      simp only [s', downStep_n1, downStep_n2]
      omega
    obtain ⟨k, t, htB, hk⟩ := ih s' hd'
    have h1 : 0 < (A ^ 1) s s' := by
      simpa using hdown s hnotB
    exact ⟨1 + k, t, htB, pow_apply_pos_mul hA h1 hk⟩

private lemma exists_pow_pos_to_root {m : ℕ} (A : Matrix (OmegaState m) (OmegaState m) ℝ)
    (hA : ∀ u v, 0 ≤ A u v)
    (hdown : ∀ u (h : inPartB u = false), 0 < A u (downStep u h))
    (hreset : ∀ u, inPartB u = true → 0 < A u (rootState m))
    (s : OmegaState m) :
    ∃ k > 0, 0 < (A ^ k) s (rootState m) := by
  obtain ⟨k, t, htB, hk⟩ :=
    exists_pow_pos_to_partB A hA hdown (s.n2 + 2 - s.n1) s rfl
  have h1 : 0 < (A ^ 1) t (rootState m) := by
    simpa using hreset t htB
  exact ⟨k + 1, Nat.succ_pos k, pow_apply_pos_mul hA hk h1⟩

private def rowZeroState (m j : ℕ) (hj : j ≤ m) : OmegaState m where
  n1 := 0
  n2 := j
  hn1 := Nat.zero_le (m + 2)
  hn2_lower h := absurd h (by decide)
  hn2_upper := hj

private lemma exists_pow_pos_root_to_rowZero {m : ℕ}
    (A : Matrix (OmegaState m) (OmegaState m) ℝ) (hA : ∀ u v, 0 ≤ A u v)
    (hright : ∀ u (h : u.n2 < m), 0 < A u (rightStep u h)) :
    ∀ j : ℕ, ∀ hj : j ≤ m, ∃ k : ℕ, 0 < (A ^ k) (rootState m) (rowZeroState m j hj) := by
  intro j
  induction j with
  | zero =>
    intro hj
    have heq : rootState m = rowZeroState m 0 hj := by ext <;> rfl
    exact ⟨0, by rw [← heq]; simp⟩
  | succ j ih =>
    intro hj
    have hj_le : j ≤ m := Nat.le_of_succ_le hj
    obtain ⟨k, hk⟩ := ih hj_le
    let u := rowZeroState m j hj_le
    have hu_lt : u.n2 < m := hj
    have hstep : rightStep u hu_lt = rowZeroState m (j + 1) hj := by ext <;> rfl
    have h1 : 0 < (A ^ 1) u (rowZeroState m (j + 1) hj) := by
      rw [← hstep]
      simpa using hright u hu_lt
    exact ⟨k + 1, pow_apply_pos_mul hA hk h1⟩

private def colState {m : ℕ} (t : OmegaState m) (i : ℕ) (hi : i ≤ t.n1) : OmegaState m where
  n1 := i
  n2 := t.n2
  hn1 := le_trans hi t.hn1
  hn2_lower h2 := le_trans (Nat.sub_le_sub_right hi 2) (t.hn2_lower (le_trans h2 hi))
  hn2_upper := t.hn2_upper

private lemma exists_pow_pos_from_root {m : ℕ} (A : Matrix (OmegaState m) (OmegaState m) ℝ)
    (hA : ∀ u v, 0 ≤ A u v)
    (hdown : ∀ u (h : inPartB u = false), 0 < A u (downStep u h))
    (hright : ∀ u (h : u.n2 < m), 0 < A u (rightStep u h))
    (t : OmegaState m) :
    ∃ k : ℕ, 0 < (A ^ k) (rootState m) t := by
  have hcol : ∀ i : ℕ, ∀ hi : i ≤ t.n1,
      ∃ k : ℕ, 0 < (A ^ k) (rootState m) (colState t i hi) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have heq : rowZeroState m t.n2 t.hn2_upper = colState t 0 hi := by ext <;> rfl
      obtain ⟨k, hk⟩ := exists_pow_pos_root_to_rowZero A hA hright t.n2 t.hn2_upper
      exact ⟨k, heq ▸ hk⟩
    | succ i ih =>
      intro hi
      have hi_le : i ≤ t.n1 := Nat.le_of_succ_le hi
      obtain ⟨k, hk⟩ := ih hi_le
      let u := colState t i hi_le
      have hnotB : inPartB u = false := by
        rw [Bool.eq_false_iff, ne_eq, inPartB_eq_true_iff]
        rintro ⟨h2i, heq⟩
        have hu1 : u.n1 = i := rfl
        have hu2 : u.n2 = t.n2 := rfl
        have h2t : 2 ≤ t.n1 := by omega
        have hlow := t.hn2_lower h2t
        omega
      have hstep : downStep u hnotB = colState t (i + 1) hi := by ext <;> rfl
      have h1 : 0 < (A ^ 1) u (colState t (i + 1) hi) := by
        rw [← hstep]
        simpa using hdown u hnotB
      exact ⟨k + 1, pow_apply_pos_mul hA hk h1⟩
  obtain ⟨k, hk⟩ := hcol t.n1 le_rfl
  have heq : colState t t.n1 le_rfl = t := by ext <;> rfl
  exact ⟨k, heq ▸ hk⟩

/-- For every `p ∈ [0, 1)`, the off-diagonal rate matrix `(generator P p).offDiagPart` is
irreducible. -/
theorem isIrreducible_offDiagPart_generator (P : SelfishMiningParams) {p : ℝ}
    (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    (generator P p).offDiagPart.IsIrreducible := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.le⟩
  have hQ : (generator P p).IsMarkovGenerator := isMarkovGenerator_generator P hpIcc
  let A : Matrix (OmegaState P.m) (OmegaState P.m) ℝ := (generator P p).offDiagPart
  have hA : ∀ u v, 0 ≤ A u v := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; simp [A]
    · simp only [A, Matrix.offDiagPart_apply_of_ne _ huv]
      exact hQ.offDiag huv
  have hdown : ∀ u (h : inPartB u = false), 0 < A u (downStep u h) := fun u h ↦ by
    have hne : u ≠ downStep u h := (downStep_ne_self u h).symm
    simp only [A, Matrix.offDiagPart_apply_of_ne _ hne, generator_apply_of_ne P p hne,
      offDiagRate_downStep]
    exact P.lambda1_pos
  have hright : ∀ u (h : u.n2 < P.m), 0 < A u (rightStep u h) := fun u h ↦ by
    have hne : u ≠ rightStep u h := (rightStep_ne_self u h).symm
    simp only [A, Matrix.offDiagPart_apply_of_ne _ hne, generator_apply_of_ne P p hne,
      offDiagRate_rightStep]
    split_ifs
    · exact mul_pos (sub_pos.mpr hp.2) P.lambda2_pos
    · exact P.lambda2_pos
  have hreset : ∀ u, inPartB u = true → 0 < A u (rootState P.m) := fun u h ↦ by
    have hne : u ≠ rootState P.m := ne_rootState_of_inPartB h
    have hnotA1 : inPartA1 P.m u = false := by
      cases hb : inPartA1 P.m u
      · rfl
      · exact absurd ⟨hb, h⟩ (not_inPartA1_and_inPartB u)
    simp only [A, Matrix.offDiagPart_apply_of_ne _ hne, generator_apply_of_ne P p hne,
      offDiagRate_rootState P p hne, hnotA1, Bool.false_eq_true, ↓reduceIte, h, Bool.or_true]
    exact P.hmu
  rw [Matrix.isIrreducible_iff_exists_pow_pos hA]
  intro s t
  obtain ⟨k₁, hk₁_pos, hk₁⟩ := exists_pow_pos_to_root A hA hdown hreset s
  obtain ⟨k₂, hk₂⟩ := exists_pow_pos_from_root A hA hdown hright t
  exact ⟨k₁ + k₂, Nat.add_pos_left hk₁_pos k₂, pow_apply_pos_mul hA hk₁ hk₂⟩

/-- For every `p ∈ [0, 1]` (including `p = 1`), the uniformized discrete-time Markov chain of
`generator P p` at clock rate `Λ = (generator P p).maxDepartureRate + 1` is unichain, since
`rootState P.m` is reachable with positive probability from every state. -/
theorem isUnichain_uniformizedChain_generator (P : SelfishMiningParams) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ((generator P p).uniformizedChain ((generator P p).maxDepartureRate + 1)).IsUnichain := by
  have hQ : (generator P p).IsMarkovGenerator := isMarkovGenerator_generator P hp
  set Λ : ℝ := (generator P p).maxDepartureRate + 1
  have hΛpos : 0 < Λ := by
    linarith [Matrix.maxDepartureRate_nonneg hQ.isMetzler (S := OmegaState P.m)]
  have hbound : ∀ s, Matrix.departureRate (generator P p) s ≤ Λ := fun s ↦ by
    linarith [Matrix.departureRate_le_maxDepartureRate (generator P p) s]
  let U : Matrix (OmegaState P.m) (OmegaState P.m) ℝ := (generator P p).uniformizedChain Λ
  have hU : ProbabilityTheory.IsStochasticMatrix U :=
    Matrix.isStochasticMatrix_uniformizedChain hQ hΛpos hbound
  have hdown : ∀ u (h : inPartB u = false), 0 < U u (downStep u h) := fun u h ↦ by
    have hne : u ≠ downStep u h := (downStep_ne_self u h).symm
    simp only [U, Matrix.uniformizedChain_of_ne _ _ hne, generator_apply_of_ne P p hne,
      offDiagRate_downStep]
    exact mul_pos (inv_pos.mpr hΛpos) P.lambda1_pos
  have hreset : ∀ u, inPartB u = true → 0 < U u (rootState P.m) := fun u h ↦ by
    have hne : u ≠ rootState P.m := ne_rootState_of_inPartB h
    have hnotA1 : inPartA1 P.m u = false := by
      cases hb : inPartA1 P.m u
      · rfl
      · exact absurd ⟨hb, h⟩ (not_inPartA1_and_inPartB u)
    simp only [U, Matrix.uniformizedChain_of_ne _ _ hne, generator_apply_of_ne P p hne,
      offDiagRate_rootState P p hne, hnotA1, Bool.false_eq_true, ↓reduceIte, h, Bool.or_true]
    exact mul_pos (inv_pos.mpr hΛpos) P.hmu
  have hiff : U.IsUnichain ↔
      ∃ y : OmegaState P.m, ∀ x : OmegaState P.m, ∃ n : ℕ, 0 < (U ^ n) x y :=
    (Matrix.tfae_isUnichain U hU).out 1 2
  rw [hiff]
  refine ⟨rootState P.m, fun s ↦ ?_⟩
  obtain ⟨k, _, hk⟩ := exists_pow_pos_to_root U hU.nonneg hdown hreset s
  exact ⟨k, hk⟩

end Papers.arxiv_2111_07070

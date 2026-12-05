module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Mardare, Prakash Panangaden, Gordon
   Plotkin, "Fixed-Points for Quantitative Equational Logics", arXiv:2106.15932,
   https://arxiv.org/abs/2106.15932. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Papers.arxiv_2106_15932.FixedPointSemantics

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.ENNReal.Real
import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.Pi

/-!
# Markov Decision Processes and the Bellman Equation

Formalization of Section 8 (`Markov Decision Processes and the Bellman equation`,
`main.tex:1642-1875`) of Radu Mardare, Prakash Panangaden, and Gordon Plotkin,
*"Fixed-Points for Quantitative Equational Logics"* (`arXiv:2106.15932`).

## Main definitions

* `Papers.arxiv_2106_15932.MDP`, `ValueFun`, `Policy`, `constPolicy`, `convexPolicy`,
  `expectedReward`, `bellmanOp`: finite Markov decision processes, `[0, 1]^S` value functions with
  supremum metric, stochastic policies, expected immediate reward `R^π`, and discounted Bellman
  operator `T^π` (`main.tex:1656-1697`).
* `Papers.arxiv_2106_15932.RbaOp`, `rbaSig`, `rbaAxioms`, `rbaTheory`: the Reward Barycentric
  Algebra (RBA) Banach signature `Σ` and Banach theory `B` (`main.tex:1715-1738`).
* `Papers.arxiv_2106_15932.valueAlgebra`: the `1`-bounded complete Banach algebra `V = [0, 1]^S`
  of value functions (`main.tex:1741-1755`).
* `Papers.arxiv_2106_15932.bellmanTerm`: the derived syntactic Bellman operator
  `O^π x = |π| ⟨π⟩ x` for every policy `π ∈ Π`.

## Main results

* `Papers.arxiv_2106_15932.ba_literal_typo_counterexample`: counterexample to the literal
  swapped-variable typo in `(BA)` at `main.tex:1730` (repaired to the standard barycentric axiom
  `{x =_p x', y =_q y'} ⊢ x +_ε y =_{εp+(1-ε)q} x' +_ε y'`).
* `Papers.arxiv_2106_15932.valueAlgebra_models_rbaTheory` (**Theorem**, `main.tex:1758-1760`):
  `V ⊨ B` (and hence `V ⊨ B^μ`).
* `Papers.arxiv_2106_15932.stateDependent_policy_not_convexComb_const`: counterexample to
  the claim at `main.tex:1800-1803` that every policy `π : S → Δ A` is a convex combination of
  constant policies `â` (repaired by defining `O^π t := |π| ⟨π⟩ t` directly for all `π ∈ Π`).
* `Papers.arxiv_2106_15932.evalMu_bellmanTerm_eq_bellmanOp` (**Theorem `Bellman-op`**,
  `main.tex:1808-1810`): `⟦O^π t⟧ = T^π ⟦t⟧` for every `π ∈ Π`.
* `Papers.arxiv_2106_15932.termPattern_bellmanTerm_eq`, `bellmanTerm_isContractive`
  (**Lemma `Bellman-pattern`**, `main.tex:1833-1835`): `O^π : 1 : {⟨γ⟩}`.
* `Papers.arxiv_2106_15932.bellman_iterates_converge`, `bellman_fixedPoint_unique`
  (**Theorem `Bellman-eq`**, `main.tex:1863-1869`): syntactic convergence of `([O^π]^k(s))` to
  `μ x. O^π x` in `B^μ`, semantic uniqueness of `⟦μ x. O^π x⟧` as the solution of `X = T^π X`.
* `Papers.arxiv_2106_15932.bellman_nonvacuity_witness`: explicit 2-state, 2-action MDP with
  discount factor `γ = 1/2` computing the exact non-constant Bellman fixed point.
-/

open scoped NNReal ENNReal

namespace Papers.arxiv_2106_15932

universe u v w

public section

/-! ### Finite `PMF` helpers -/

private theorem pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have h1 : ∑ a : α, p a = 1 := by
    simpa [tsum_fintype] using p.tsum_coe
  rw [← ENNReal.toReal_sum (fun a _ ↦ p.apply_ne_top a), h1]
  simp

/-- A `PMF`-weighted expectation of a `[0, 1]`-valued function lies in `[0, 1]`. -/
public theorem sum_pmf_mul_mem_Icc {α : Type*} [Fintype α] (p : PMF α)
    (f : α → Set.Icc (0 : ℝ) 1) :
    (∑ a : α, (p a).toReal * (f a).1) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (f a).2.1
  · calc
      ∑ a : α, (p a).toReal * (f a).1 ≤ ∑ a : α, (p a).toReal * 1 :=
        Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (f a).2.2 ENNReal.toReal_nonneg
      _ = ∑ a : α, (p a).toReal := by simp
      _ = 1 := pmf_sum_toReal_eq_one p

private theorem abs_sum_pmf_sub_le {α : Type*} [Fintype α] (p : PMF α)
    (f g : α → ℝ) {c : ℝ} (hfg : ∀ a : α, |f a - g a| ≤ c) :
    |(∑ a : α, (p a).toReal * f a) - (∑ a : α, (p a).toReal * g a)| ≤ c := by
  have hEq : (∑ a : α, (p a).toReal * f a) - (∑ a : α, (p a).toReal * g a) =
      ∑ a : α, (p a).toReal * (f a - g a) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [hEq]
  calc
    |∑ a : α, (p a).toReal * (f a - g a)|
        ≤ ∑ a : α, |(p a).toReal * (f a - g a)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : α, (p a).toReal * |f a - g a| := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ a : α, (p a).toReal * c :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hfg a) ENNReal.toReal_nonneg
    _ = (∑ a : α, (p a).toReal) * c := (Finset.sum_mul _ _ _).symm
    _ = c := by rw [pmf_sum_toReal_eq_one p, one_mul]

/-- Convex combination `ε p + (1 - ε) q` of two probability mass functions. -/
public noncomputable def pmfConvex {α : Type*} (ε : Set.Icc (0 : ℝ) 1) (p q : PMF α) : PMF α :=
  ⟨fun a ↦ ENNReal.ofReal ε.1 * p a + ENNReal.ofReal (1 - ε.1) * q a, by
    have hsum : HasSum (fun a ↦ ENNReal.ofReal ε.1 * p a + ENNReal.ofReal (1 - ε.1) * q a)
        (∑' a, (ENNReal.ofReal ε.1 * p a + ENNReal.ofReal (1 - ε.1) * q a)) :=
      CompleteLattice.summable.hasSum
    have htsum : ∑' a, (ENNReal.ofReal ε.1 * p a + ENNReal.ofReal (1 - ε.1) * q a) = 1 := by
      rw [CompleteLattice.summable.tsum_add CompleteLattice.summable,
        ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
        p.tsum_coe, q.tsum_coe, mul_one, mul_one,
        ← ENNReal.ofReal_add ε.2.1 (sub_nonneg.2 ε.2.2), add_sub_cancel, ENNReal.ofReal_one]
    rwa [htsum] at hsum⟩

/-- Evaluation of `pmfConvex ε p q` in `ℝ`. -/
public theorem pmfConvex_apply_toReal {α : Type*} (ε : Set.Icc (0 : ℝ) 1) (p q : PMF α) (a : α) :
    (pmfConvex ε p q a).toReal = ε.1 * (p a).toReal + (1 - ε.1) * (q a).toReal := by
  have hdef : pmfConvex ε p q a = ENNReal.ofReal ε.1 * p a + ENNReal.ofReal (1 - ε.1) * q a := rfl
  rw [hdef, ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (p.apply_ne_top a))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (q.apply_ne_top a)),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ε.2.1, ENNReal.toReal_ofReal (sub_nonneg.2 ε.2.2)]

/-! ### Section 8.1: Markov decision processes (`main.tex:1655-1698`) -/

/-- A finite Markov decision process `M = (S, A, (P^a)_{a ∈ A}, (R^a)_{a ∈ A})`
(`main.tex:1656-1667`). -/
public structure MDP (S : Type u) (A : Type v) [Fintype S] [Fintype A] where
  /-- Labelled probabilistic transitions `P^a : S → Δ S`. -/
  trans : A → S → PMF S
  /-- Bounded reward functions `R^a : S → [0, 1]`. -/
  reward : A → S → Set.Icc (0 : ℝ) 1

/-- The metric space `V = [0, 1]^S` of value functions with supremum distance
`d(f, g) = max_{s ∈ S} |f(s) - g(s)|` (`main.tex:1676-1678`). -/
public abbrev ValueFun (S : Type u) : Type u :=
  S → Set.Icc (0 : ℝ) 1

/-- The space `Π = (Δ A)^S` of stationary randomized policies `π : S → Δ A`
(`main.tex:1678-1680`). -/
public abbrev Policy (S : Type u) (A : Type v) : Type (max u v) :=
  S → PMF A

/-- Constant deterministic policy `â` choosing action `a` in every state (`main.tex:1681-1682`). -/
@[expose]
public noncomputable def constPolicy (S : Type u) {A : Type v} (a : A) : Policy S A :=
  fun _ ↦ PMF.pure a

/-- Statewise convex combination `ε π + (1 - ε) π'` of two policies. -/
@[expose]
public noncomputable def convexPolicy {S : Type u} {A : Type v}
    (ε : Set.Icc (0 : ℝ) 1) (π₁ π₂ : Policy S A) : Policy S A :=
  fun s ↦ pmfConvex ε (π₁ s) (π₂ s)

/-- Expected immediate reward `R^π(s) = ∑_{a ∈ A} π(s)(a) R^a(s)` (`main.tex:1684-1686`). -/
@[expose]
public noncomputable def expectedReward {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (M : MDP S A) (π : Policy S A) : ValueFun S :=
  fun s ↦ ⟨∑ a : A, (π s a).toReal * (M.reward a s).1,
    sum_pmf_mul_mem_Icc (π s) (fun a ↦ M.reward a s)⟩

/-- Transition operator `(⟨π⟩ f)^V(s) = ∑_a π(s)(a) ∑_{s'} P^a(s)(s') f(s')` (`main.tex:1747`). -/
@[expose]
public noncomputable def transitionOp {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (M : MDP S A) (π : Policy S A) (f : ValueFun S) : ValueFun S :=
  fun s ↦
    ⟨∑ a : A, (π s a).toReal * ∑ s' : S, (M.trans a s s').toReal * (f s').1,
     sum_pmf_mul_mem_Icc (π s) fun a ↦
       ⟨∑ s' : S, (M.trans a s s').toReal * (f s').1, sum_pmf_mul_mem_Icc (M.trans a s) f⟩⟩

/-- Discounted reward operator `(|π| f)^V = (1 - γ) R^π + γ f` (`main.tex:1748`). -/
@[expose]
public noncomputable def rewardOp {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (M : MDP S A) (γ : Set.Ioo (0 : ℝ) 1) (π : Policy S A) (f : ValueFun S) : ValueFun S :=
  fun s ↦
    ⟨(1 - γ.1) * (expectedReward M π s).1 + γ.1 * (f s).1,
     ⟨by nlinarith [γ.2.1, γ.2.2, (expectedReward M π s).2.1, (f s).2.1],
      by nlinarith [γ.2.1, γ.2.2, (expectedReward M π s).2.2, (f s).2.2]⟩⟩

/-- Barycentric convex combination `(f +_ε g)^V = ε f + (1 - ε) g` (`main.tex:1746`). -/
@[expose]
public def baryOp {S : Type u} (ε : Set.Icc (0 : ℝ) 1) (f g : ValueFun S) : ValueFun S :=
  fun s ↦
    ⟨ε.1 * (f s).1 + (1 - ε.1) * (g s).1,
     ⟨by nlinarith [ε.2.1, ε.2.2, (f s).2.1, (g s).2.1],
      by nlinarith [ε.2.1, ε.2.2, (f s).2.2, (g s).2.2]⟩⟩

/-- The discounted Bellman operator `T^π : V → V` (`main.tex:1688-1692`). -/
@[expose]
public noncomputable def bellmanOp {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (M : MDP S A) (γ : Set.Ioo (0 : ℝ) 1) (π : Policy S A) (f : ValueFun S) : ValueFun S :=
  rewardOp M γ π (transitionOp M π f)

/-- Explicit formula for the Bellman operator matching `main.tex:1691-1692`. -/
public theorem bellmanOp_apply {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (M : MDP S A) (γ : Set.Ioo (0 : ℝ) 1) (π : Policy S A) (f : ValueFun S) (s : S) :
    (bellmanOp M γ π f s).1 =
      (1 - γ.1) * (expectedReward M π s).1 +
        γ.1 * ∑ a : A, ∑ s' : S, (π s a).toReal * (M.trans a s s').toReal * (f s').1 := by
  change (1 - γ.1) * (expectedReward M π s).1 +
      γ.1 * ∑ a : A, (π s a).toReal * ∑ s' : S, (M.trans a s s').toReal * (f s').1 = _
  congr 2
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  ring

/-! ### Section 8.2: Reward Barycentric Algebra (`main.tex:1704-1787`) -/

/-- Operators of the Reward Barycentric Algebra signature `Σ` (`main.tex:1715-1720`). -/
public inductive RbaOp (S : Type u) (A : Type v) : ℕ → Type (max u v)
  /-- Barycentric combination `+_ε : 2 : {⟨ε, 1 - ε⟩}` for `ε ∈ [0, 1]`. -/
  | bary : Set.Icc (0 : ℝ) 1 → RbaOp S A 2
  /-- Transition operator `⟨π⟩ : 1 : {⟨1⟩}` for `π ∈ Π`. -/
  | trans : Policy S A → RbaOp S A 1
  /-- Reward operator `|π| : 1 : {⟨γ⟩}` for `π ∈ Π`. -/
  | rew : Policy S A → RbaOp S A 1

/-- Sub-probability tuple `⟨ε, 1 - ε⟩ ∈ 𝕌_2`. -/
@[expose]
public def baryTuple (ε : Set.Icc (0 : ℝ) 1) : SubProbTuple 2 where
  val := ![ε.1, 1 - ε.1]
  nonneg := fun i ↦ by fin_cases i <;> simp [ε.2.1, sub_nonneg.2 ε.2.2]
  sum_le_one := by simp [Fin.sum_univ_two]

/-- Sub-probability tuple `⟨1⟩ ∈ 𝕌_1`. -/
@[expose]
public def unitTuple1 : SubProbTuple 1 where
  val := ![1]
  nonneg := fun i ↦ by fin_cases i; norm_num
  sum_le_one := by simp

/-- Sub-probability tuple `⟨γ⟩ ∈ 𝕌_1` for `γ ∈ (0, 1)`. -/
@[expose]
public def gammaTuple (γ : Set.Ioo (0 : ℝ) 1) : SubProbTuple 1 where
  val := ![γ.1]
  nonneg := fun i ↦ by fin_cases i; exact γ.2.1.le
  sum_le_one := by simp [γ.2.2.le]

/-- The Reward Barycentric Algebra Banach signature `Σ` (`main.tex:1715-1720`). -/
@[expose]
public def rbaSig (S : Type u) (A : Type v) (γ : Set.Ioo (0 : ℝ) 1) :
    BanachSignature.{max u v} where
  Op := RbaOp S A
  pattern {_} op :=
    match op with
    | .bary ε => BanachPattern.singleton (baryTuple ε)
    | .trans _ => BanachPattern.singleton unitTuple1
    | .rew _ => BanachPattern.singleton (gammaTuple γ)

/-- Skew-associativity ratio `(ε' - ε ε') / (1 - ε ε') ∈ [0, 1]` for `ε ε' < 1`
(`main.tex:1729`). -/
@[expose]
public noncomputable def skewRatio (ε ε' : Set.Icc (0 : ℝ) 1) (h : ε.1 * ε'.1 < 1) :
    Set.Icc (0 : ℝ) 1 :=
  ⟨(ε'.1 - ε.1 * ε'.1) / (1 - ε.1 * ε'.1),
   div_nonneg (by nlinarith [ε.2.1, ε.2.2, ε'.2.1]) (by linarith),
   (div_le_one (by linarith)).2 (by linarith [ε'.2.2])⟩

/-- Generating axioms of the Reward Barycentric Algebra theory `B` (`main.tex:1722-1738`), with
`(BA)` using the standard barycentric form `{x =_p x', y =_q y'} ⊢ x +_ε y =_{εp+(1-ε)q} x' +_ε y'`
(see `ba_literal_typo_counterexample` for the literal swapped-variable typo in `main.tex:1730`). -/
@[expose]
public def rbaAxioms (S : Type u) (A : Type v) (γ : Set.Ioo (0 : ℝ) 1) (X : Type w) :
    Set (Judgement (Term (rbaSig S A γ).toSignature X)) :=
  let bary (ε : Set.Icc (0 : ℝ) 1) (t₁ t₂ : Term (rbaSig S A γ).toSignature X) :=
    Term.app (Ω := (rbaSig S A γ).toSignature) (RbaOp.bary ε) ![t₁, t₂]
  let tr (π : Policy S A) (t : Term (rbaSig S A γ).toSignature X) :=
    Term.app (Ω := (rbaSig S A γ).toSignature) (RbaOp.trans π) ![t]
  let rwOp (π : Policy S A) (t : Term (rbaSig S A γ).toSignature X) :=
    Term.app (Ω := (rbaSig S A γ).toSignature) (RbaOp.rew π) ![t]
  -- (B1): ⊢ x +_1 x' =_0 x
  { J | ∃ x x' : X,
      J = Judgement.uncond ⟨bary ⟨1, zero_le_one, le_rfl⟩ (.var x) (.var x'), .var x, 0⟩ } ∪
  -- (B2): ⊢ x +_ε x =_0 x
  { J | ∃ (ε : Set.Icc (0 : ℝ) 1) (x : X),
      J = Judgement.uncond ⟨bary ε (.var x) (.var x), .var x, 0⟩ } ∪
  -- (SC): ⊢ x +_ε x' =_0 x' +_{1 - ε} x
  { J | ∃ (ε : Set.Icc (0 : ℝ) 1) (x x' : X),
      J = Judgement.uncond
        ⟨bary ε (.var x) (.var x'),
         bary ⟨1 - ε.1, sub_nonneg.2 ε.2.2, by linarith [ε.2.1]⟩ (.var x') (.var x), 0⟩ } ∪
  -- (SA): ⊢ (x +_ε x') +_{ε'} y =_0 x +_{ε ε'} (x' +_{(ε' - ε ε') / (1 - ε ε')} y) for ε ε' < 1
  { J | ∃ (ε ε' : Set.Icc (0 : ℝ) 1) (h : ε.1 * ε'.1 < 1) (x x' y : X),
      J = Judgement.uncond
        ⟨bary ε' (bary ε (.var x) (.var x')) (.var y),
         bary ⟨ε.1 * ε'.1, mul_nonneg ε.2.1 ε'.2.1, h.le⟩ (.var x)
           (bary (skewRatio ε ε' h) (.var x') (.var y)), 0⟩ } ∪
  -- (BA): {x =_p x', y =_q y'} ⊢ x +_ε y =_{ε p + (1 - ε) q} x' +_ε y'
  { J | ∃ (ε : Set.Icc (0 : ℝ) 1) (p q : ℝ≥0) (x x' y y' : X),
      J = Judgement.ofFin
        (![⟨.var x, .var x', p⟩, ⟨.var y, .var y', q⟩] : Fin 2 → _)
        ⟨bary ε (.var x) (.var y), bary ε (.var x') (.var y'),
         ⟨ε.1 * (p : ℝ) + (1 - ε.1) * (q : ℝ),
          add_nonneg (mul_nonneg ε.2.1 p.coe_nonneg)
            (mul_nonneg (sub_nonneg.2 ε.2.2) q.coe_nonneg)⟩⟩ } ∪
  -- (R1): ⊢ ⟨ε π + (1 - ε) π'⟩ x =_0 ⟨π⟩ x +_ε ⟨π'⟩ x
  { J | ∃ (ε : Set.Icc (0 : ℝ) 1) (π π' : Policy S A) (x : X),
      J = Judgement.uncond
        ⟨tr (convexPolicy ε π π') (.var x), bary ε (tr π (.var x)) (tr π' (.var x)), 0⟩ } ∪
  -- (R2): ⊢ |ε π + (1 - ε) π'| x =_0 |π| x +_ε |π'| x
  { J | ∃ (ε : Set.Icc (0 : ℝ) 1) (π π' : Policy S A) (x : X),
      J = Judgement.uncond
        ⟨rwOp (convexPolicy ε π π') (.var x), bary ε (rwOp π (.var x)) (rwOp π' (.var x)), 0⟩ } ∪
  -- (R3): {x =_ε y} ⊢ |π| x =_{γ ε} |π| y
  { J | ∃ (ε : ℝ≥0) (π : Policy S A) (x y : X),
      J = Judgement.single ⟨.var x, .var y, ε⟩
        ⟨rwOp π (.var x), rwOp π (.var y),
         ⟨γ.1 * (ε : ℝ), mul_nonneg γ.2.1.le ε.coe_nonneg⟩⟩ }

/-- The Reward Barycentric Algebra Banach theory `B` (`main.tex:1722`). -/
@[expose]
public def rbaTheory (S : Type u) (A : Type v) (γ : Set.Ioo (0 : ℝ) 1) (X : Type w) :
    Set (Judgement (Term (rbaSig S A γ).toSignature X)) :=
  banachClosure (rbaAxioms S A γ X)

/-- The supremum metric on `ValueFun S` is `1`-bounded. -/
public theorem valueFun_dist_le_one {S : Type u} [Fintype S] (f g : ValueFun S) :
    dist f g ≤ 1 := by
  rw [dist_pi_le_iff zero_le_one]
  intro s
  change |(f s).1 - (g s).1| ≤ 1
  rw [abs_le]
  constructor <;> linarith [(f s).2.1, (f s).2.2, (g s).2.1, (g s).2.2]

/-- The barycentric operator `baryOp ε` admits the Banach pattern `{⟨ε, 1 - ε⟩}`. -/
public theorem baryOp_admitsPattern {S : Type u} [Fintype S] (ε : Set.Icc (0 : ℝ) 1) :
    AdmitsBanachPattern (fun a : Fin 2 → ValueFun S ↦ baryOp ε (a 0) (a 1))
      (BanachPattern.singleton (baryTuple ε)) := by
  intro a b
  rw [BanachPattern.eval_singleton, Fin.sum_univ_two]
  change dist (baryOp ε (a 0) (a 1)) (baryOp ε (b 0) (b 1)) ≤
    ε.1 * dist (a 0) (b 0) + (1 - ε.1) * dist (a 1) (b 1)
  have hnonneg : 0 ≤ ε.1 * dist (a 0) (b 0) + (1 - ε.1) * dist (a 1) (b 1) :=
    add_nonneg (mul_nonneg ε.2.1 dist_nonneg) (mul_nonneg (sub_nonneg.2 ε.2.2) dist_nonneg)
  rw [dist_pi_le_iff hnonneg]
  intro s
  change |(ε.1 * (a 0 s).1 + (1 - ε.1) * (a 1 s).1) -
      (ε.1 * (b 0 s).1 + (1 - ε.1) * (b 1 s).1)| ≤ _
  have hEq : (ε.1 * (a 0 s).1 + (1 - ε.1) * (a 1 s).1) -
        (ε.1 * (b 0 s).1 + (1 - ε.1) * (b 1 s).1) =
      ε.1 * ((a 0 s).1 - (b 0 s).1) + (1 - ε.1) * ((a 1 s).1 - (b 1 s).1) := by ring
  rw [hEq]
  have hd0 : |(a 0 s).1 - (b 0 s).1| ≤ dist (a 0) (b 0) := dist_le_pi_dist (a 0) (b 0) s
  have hd1 : |(a 1 s).1 - (b 1 s).1| ≤ dist (a 1) (b 1) := dist_le_pi_dist (a 1) (b 1) s
  calc
    |ε.1 * ((a 0 s).1 - (b 0 s).1) + (1 - ε.1) * ((a 1 s).1 - (b 1 s).1)|
        ≤ |ε.1 * ((a 0 s).1 - (b 0 s).1)| + |(1 - ε.1) * ((a 1 s).1 - (b 1 s).1)| :=
          abs_add_le _ _
    _ = ε.1 * |(a 0 s).1 - (b 0 s).1| + (1 - ε.1) * |(a 1 s).1 - (b 1 s).1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ε.2.1, abs_of_nonneg (sub_nonneg.2 ε.2.2)]
    _ ≤ ε.1 * dist (a 0) (b 0) + (1 - ε.1) * dist (a 1) (b 1) :=
          add_le_add (mul_le_mul_of_nonneg_left hd0 ε.2.1)
            (mul_le_mul_of_nonneg_left hd1 (sub_nonneg.2 ε.2.2))

/-- The transition operator `transitionOp M π` admits the Banach pattern `{⟨1⟩}`. -/
public theorem transitionOp_admitsPattern {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (M : MDP S A) (π : Policy S A) :
    AdmitsBanachPattern (fun a : Fin 1 → ValueFun S ↦ transitionOp M π (a 0))
      (BanachPattern.singleton unitTuple1) := by
  intro a b
  rw [BanachPattern.eval_singleton, Fin.sum_univ_one]
  change dist (transitionOp M π (a 0)) (transitionOp M π (b 0)) ≤ 1 * dist (a 0) (b 0)
  rw [one_mul, dist_pi_le_iff dist_nonneg]
  intro s
  change |(∑ act : A, (π s act).toReal * ∑ s' : S, (M.trans act s s').toReal * (a 0 s').1) -
      (∑ act : A, (π s act).toReal * ∑ s' : S, (M.trans act s s').toReal * (b 0 s').1)| ≤
    dist (a 0) (b 0)
  refine abs_sum_pmf_sub_le (π s) _ _ fun act ↦ ?_
  exact abs_sum_pmf_sub_le (M.trans act s) (fun s' ↦ (a 0 s').1) (fun s' ↦ (b 0 s').1)
    fun s' ↦ dist_le_pi_dist (a 0) (b 0) s'

/-- The reward operator `rewardOp M γ π` admits the Banach pattern `{⟨γ⟩}`. -/
public theorem rewardOp_admitsPattern {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (M : MDP S A) (γ : Set.Ioo (0 : ℝ) 1) (π : Policy S A) :
    AdmitsBanachPattern (fun a : Fin 1 → ValueFun S ↦ rewardOp M γ π (a 0))
      (BanachPattern.singleton (gammaTuple γ)) := by
  intro a b
  rw [BanachPattern.eval_singleton, Fin.sum_univ_one]
  change dist (rewardOp M γ π (a 0)) (rewardOp M γ π (b 0)) ≤ γ.1 * dist (a 0) (b 0)
  rw [dist_pi_le_iff (mul_nonneg γ.2.1.le dist_nonneg)]
  intro s
  change |((1 - γ.1) * (expectedReward M π s).1 + γ.1 * (a 0 s).1) -
      ((1 - γ.1) * (expectedReward M π s).1 + γ.1 * (b 0 s).1)| ≤ γ.1 * dist (a 0) (b 0)
  have hEq : ((1 - γ.1) * (expectedReward M π s).1 + γ.1 * (a 0 s).1) -
        ((1 - γ.1) * (expectedReward M π s).1 + γ.1 * (b 0 s).1) =
      γ.1 * ((a 0 s).1 - (b 0 s).1) := by ring
  rw [hEq, abs_mul, abs_of_nonneg γ.2.1.le]
  exact mul_le_mul_of_nonneg_left (dist_le_pi_dist (a 0) (b 0) s) γ.2.1.le

/-- The complete `1`-bounded Banach algebra `V = [0, 1]^S` of value functions of `M`
(`main.tex:1741-1755`). -/
@[expose]
public noncomputable def valueAlgebra {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (M : MDP S A) (γ : Set.Ioo (0 : ℝ) 1) :
    CompleteBanachAlgebra.{max u v, u} (rbaSig S A γ) := by
  have _ : Nonempty (ValueFun S) := ⟨fun _ ↦ ⟨0, le_rfl, zero_le_one⟩⟩
  have _ : CompleteSpace (Set.Icc (0 : ℝ) 1) := isClosed_Icc.completeSpace_coe
  have _ : CompleteSpace (ValueFun S) := Pi.complete _
  let interp : ∀ {n : ℕ}, (rbaSig S A γ).Op n → (Fin n → ValueFun S) → ValueFun S
    | _, .bary ε, a => baryOp ε (a 0) (a 1)
    | _, .trans π, a => transitionOp M π (a 0)
    | _, .rew π, a => rewardOp M γ π (a 0)
  have hPat : ∀ {n : ℕ} (op : (rbaSig S A γ).Op n),
      AdmitsBanachPattern (interp op) ((rbaSig S A γ).pattern op) := by
    intro n op
    cases op with
    | bary ε => exact baryOp_admitsPattern ε
    | trans π => exact transitionOp_admitsPattern M π
    | rew π => exact rewardOp_admitsPattern M γ π
  exact CompleteBanachAlgebra.ofPattern (ValueFun S) valueFun_dist_le_one interp hPat

/-- **Counterexample to the literal `(BA)` typo (`main.tex:1730`)**:
the literal formula `{x =_p x', y =_q y'} ⊢ x +_ε x' =_{εp+(1-ε)q} y +_ε y'` (swapping `x'` and
`y`) fails in `valueAlgebra M γ` for every nonempty state space `S` (take `x = x' = 0`,
`y = y' = 1`, `p = q = 0`, `ε = 1/2`). -/
public theorem ba_literal_typo_counterexample {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    [Nonempty S] (M : MDP S A) (γ : Set.Ioo (0 : ℝ) 1) :
    let ε : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    let bary (t₁ t₂ : Term (rbaSig S A γ).toSignature (Fin 4)) :=
      Term.app (Ω := (rbaSig S A γ).toSignature) (RbaOp.bary ε) ![t₁, t₂]
    let literalBA : Judgement (Term (rbaSig S A γ).toSignature (Fin 4)) :=
      Judgement.ofFin (![⟨.var 0, .var 1, 0⟩, ⟨.var 2, .var 3, 0⟩] : Fin 2 → _)
        ⟨bary (.var 0) (.var 1), bary (.var 2) (.var 3), 0⟩
    ¬ (valueAlgebra M γ).toQuantAlgebra.Satisfies literalBA := by
  intro ε bary literalBA hsat
  let z0 : ValueFun S := fun _ ↦ ⟨0, le_rfl, zero_le_one⟩
  let z1 : ValueFun S := fun _ ↦ ⟨1, zero_le_one, le_rfl⟩
  let α : Fin 4 → ValueFun S := ![z0, z0, z1, z1]
  have hhyps : ∀ e ∈ literalBA.hyps,
      (valueAlgebra M γ).toQuantAlgebra.distA
        ((valueAlgebra M γ).toQuantAlgebra.eval α e.lhs)
        ((valueAlgebra M γ).toQuantAlgebra.eval α e.rhs) ≤ (e.eps : ℝ) := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change dist z0 z0 ≤ 0; simp
    · change dist z1 z1 ≤ 0; simp
  have hconcl := hsat α hhyps
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hle : dist (baryOp ε z0 z0 s₀) (baryOp ε z1 z1 s₀) ≤ 0 :=
    le_trans (dist_le_pi_dist (baryOp ε z0 z0) (baryOp ε z1 z1) s₀) hconcl
  change |((1 / 2 : ℝ) * 0 + (1 - 1 / 2) * 0) - ((1 / 2 : ℝ) * 1 + (1 - 1 / 2) * 1)| ≤ 0 at hle
  norm_num at hle

/-- **Theorem (`main.tex:1758-1760`)**: the value-function algebra `V` is a model of the Reward
Barycentric Algebra theory `B`, i.e., `V ⊨ B`. -/
public theorem valueAlgebra_models_rbaTheory {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (M : MDP S A) (γ : Set.Ioo (0 : ℝ) 1) (X : Type w) :
    (valueAlgebra M γ).ModelsBase (rbaTheory S A γ X) := by
  refine QuantAlgebra.models_qeClosure (A := (valueAlgebra M γ).toQuantAlgebra) ?_
  rintro J (hAx | (⟨s, t, rfl⟩ | ⟨n, op, s, t, ε, rfl⟩))
  · rcases hAx with (((((((⟨x, x', rfl⟩ | ⟨ε, x, rfl⟩) | ⟨ε, x, x', rfl⟩) |
        ⟨ε, ε', hlt, x, x', y, rfl⟩) | ⟨ε, p, q, x, x', y, y', rfl⟩) |
        ⟨ε, π, π', x, rfl⟩) | ⟨ε, π, π', x, rfl⟩) | ⟨ε, π, x, y, rfl⟩)
    · -- (B1)
      intro α _
      let α' : X → ValueFun S := α
      have hEq : baryOp ⟨1, zero_le_one, le_rfl⟩ (α' x) (α' x') = α' x := by
        funext s; apply Subtype.ext
        change (1 : ℝ) * (α' x s).1 + (1 - 1) * (α' x' s).1 = (α' x s).1
        ring
      change dist (baryOp ⟨1, zero_le_one, le_rfl⟩ (α' x) (α' x')) (α' x) ≤ 0
      rw [hEq, dist_self]
    · -- (B2)
      intro α _
      let α' : X → ValueFun S := α
      have hEq : baryOp ε (α' x) (α' x) = α' x := by
        funext s; apply Subtype.ext
        change ε.1 * (α' x s).1 + (1 - ε.1) * (α' x s).1 = (α' x s).1
        ring
      change dist (baryOp ε (α' x) (α' x)) (α' x) ≤ 0
      rw [hEq, dist_self]
    · -- (SC)
      intro α _
      let α' : X → ValueFun S := α
      have hEq : baryOp ε (α' x) (α' x') =
          baryOp ⟨1 - ε.1, sub_nonneg.2 ε.2.2, by linarith [ε.2.1]⟩ (α' x') (α' x) := by
        funext s; apply Subtype.ext
        change ε.1 * (α' x s).1 + (1 - ε.1) * (α' x' s).1 =
          (1 - ε.1) * (α' x' s).1 + (1 - (1 - ε.1)) * (α' x s).1
        ring
      change dist (baryOp ε (α' x) (α' x'))
        (baryOp ⟨1 - ε.1, sub_nonneg.2 ε.2.2, by linarith [ε.2.1]⟩ (α' x') (α' x)) ≤ 0
      rw [hEq, dist_self]
    · -- (SA)
      intro α _
      let α' : X → ValueFun S := α
      have hEq : baryOp ε' (baryOp ε (α' x) (α' x')) (α' y) =
          baryOp ⟨ε.1 * ε'.1, mul_nonneg ε.2.1 ε'.2.1, hlt.le⟩ (α' x)
            (baryOp (skewRatio ε ε' hlt) (α' x') (α' y)) := by
        funext s; apply Subtype.ext
        change ε'.1 * (ε.1 * (α' x s).1 + (1 - ε.1) * (α' x' s).1) + (1 - ε'.1) * (α' y s).1 =
          (ε.1 * ε'.1) * (α' x s).1 + (1 - ε.1 * ε'.1) *
            (((ε'.1 - ε.1 * ε'.1) / (1 - ε.1 * ε'.1)) * (α' x' s).1 +
              (1 - (ε'.1 - ε.1 * ε'.1) / (1 - ε.1 * ε'.1)) * (α' y s).1)
        have hne : 1 - ε.1 * ε'.1 ≠ 0 := by linarith
        have h1 : (1 - ε.1 * ε'.1) * ((ε'.1 - ε.1 * ε'.1) / (1 - ε.1 * ε'.1)) =
            ε'.1 - ε.1 * ε'.1 := mul_div_cancel₀ _ hne
        have h2 : (1 - ε.1 * ε'.1) * (1 - (ε'.1 - ε.1 * ε'.1) / (1 - ε.1 * ε'.1)) =
            1 - ε'.1 := by
          rw [mul_sub, mul_one, h1]; ring
        conv_rhs => rw [mul_add, ← mul_assoc, h1, ← mul_assoc, h2]
        ring
      change dist (baryOp ε' (baryOp ε (α' x) (α' x')) (α' y))
        (baryOp ⟨ε.1 * ε'.1, mul_nonneg ε.2.1 ε'.2.1, hlt.le⟩ (α' x)
          (baryOp (skewRatio ε ε' hlt) (α' x') (α' y))) ≤ 0
      rw [hEq, dist_self]
    · -- (BA)
      intro α hhyps
      let α' : X → ValueFun S := α
      have hx : dist (α' x) (α' x') ≤ (p : ℝ) := hhyps _ ⟨0, rfl⟩
      have hy : dist (α' y) (α' y') ≤ (q : ℝ) := hhyps _ ⟨1, rfl⟩
      have hpat := baryOp_admitsPattern ε ![α' x, α' y] ![α' x', α' y']
      rw [BanachPattern.eval_singleton, Fin.sum_univ_two] at hpat
      change dist (baryOp ε (α' x) (α' y)) (baryOp ε (α' x') (α' y')) ≤
        ε.1 * (p : ℝ) + (1 - ε.1) * (q : ℝ)
      exact le_trans hpat (add_le_add (mul_le_mul_of_nonneg_left hx ε.2.1)
        (mul_le_mul_of_nonneg_left hy (sub_nonneg.2 ε.2.2)))
    · -- (R1)
      intro α _
      let α' : X → ValueFun S := α
      have hEq : transitionOp M (convexPolicy ε π π') (α' x) =
          baryOp ε (transitionOp M π (α' x)) (transitionOp M π' (α' x)) := by
        funext s; apply Subtype.ext
        change ∑ a : A, (pmfConvex ε (π s) (π' s) a).toReal *
            ∑ s' : S, (M.trans a s s').toReal * (α' x s').1 =
          ε.1 * (∑ a : A, (π s a).toReal * ∑ s' : S, (M.trans a s s').toReal * (α' x s').1) +
            (1 - ε.1) *
              (∑ a : A, (π' s a).toReal * ∑ s' : S, (M.trans a s s').toReal * (α' x s').1)
        simp_rw [pmfConvex_apply_toReal, add_mul, Finset.sum_add_distrib, mul_assoc,
          ← Finset.mul_sum]
      change dist (transitionOp M (convexPolicy ε π π') (α' x))
        (baryOp ε (transitionOp M π (α' x)) (transitionOp M π' (α' x))) ≤ 0
      rw [hEq, dist_self]
    · -- (R2)
      intro α _
      let α' : X → ValueFun S := α
      have hEq : rewardOp M γ (convexPolicy ε π π') (α' x) =
          baryOp ε (rewardOp M γ π (α' x)) (rewardOp M γ π' (α' x)) := by
        funext s; apply Subtype.ext
        change (1 - γ.1) * (∑ a : A, (pmfConvex ε (π s) (π' s) a).toReal * (M.reward a s).1) +
            γ.1 * (α' x s).1 =
          ε.1 * ((1 - γ.1) * (∑ a : A, (π s a).toReal * (M.reward a s).1) + γ.1 * (α' x s).1) +
            (1 - ε.1) *
              ((1 - γ.1) * (∑ a : A, (π' s a).toReal * (M.reward a s).1) + γ.1 * (α' x s).1)
        simp_rw [pmfConvex_apply_toReal, add_mul, Finset.sum_add_distrib, mul_assoc,
          ← Finset.mul_sum]
        ring
      change dist (rewardOp M γ (convexPolicy ε π π') (α' x))
        (baryOp ε (rewardOp M γ π (α' x)) (rewardOp M γ π' (α' x))) ≤ 0
      rw [hEq, dist_self]
    · -- (R3)
      intro α hhyps
      let α' : X → ValueFun S := α
      have hxy : dist (α' x) (α' y) ≤ (ε : ℝ) := hhyps _ (Set.mem_singleton _)
      have hpat := rewardOp_admitsPattern M γ π ![α' x] ![α' y]
      rw [BanachPattern.eval_singleton, Fin.sum_univ_one] at hpat
      change dist (rewardOp M γ π (α' x)) (rewardOp M γ π (α' y)) ≤ γ.1 * (ε : ℝ)
      exact le_trans hpat (mul_le_mul_of_nonneg_left hxy γ.2.1.le)
  · intro _ _
    exact (valueAlgebra M γ).dist_le_one _ _
  · intro α hhyps
    let _ : MetricSpace (valueAlgebra M γ).carrier := (valueAlgebra M γ).metricSpace
    have hpat := (valueAlgebra M γ).admitsPattern op
      (fun i ↦ (valueAlgebra M γ).toQuantAlgebra.eval α (s i))
      (fun i ↦ (valueAlgebra M γ).toQuantAlgebra.eval α (t i))
    have hle : ∀ i : Fin n,
        dist ((valueAlgebra M γ).toQuantAlgebra.eval α (s i))
          ((valueAlgebra M γ).toQuantAlgebra.eval α (t i)) ≤ (ε i : ℝ) :=
      fun i ↦ hhyps _ ⟨i, rfl⟩
    change dist ((valueAlgebra M γ).interp op _) ((valueAlgebra M γ).interp op _) ≤
      (banachBound ((rbaSig S A γ).pattern op) ε : ℝ)
    rw [coe_banachBound]
    exact le_trans hpat (((rbaSig S A γ).pattern op).eval_mono hle)

/-- By `Theorem t1`, `V` models the entire fixed-point extension `B^μ`. -/
public theorem valueAlgebra_modelsMu_fixedPointClosure {S : Type u} {A : Type v}
    [Fintype S] [Fintype A] (M : MDP S A) (γ : Set.Ioo (0 : ℝ) 1) (X : Type w) :
    (valueAlgebra M γ).ModelsMu (fixedPointClosure (rbaTheory S A γ X)) :=
  ((valueAlgebra M γ).modelsBase_iff_modelsMu_fixedPointClosure _).1
    (valueAlgebra_models_rbaTheory M γ X)

/-! ### Section 8.3: Solving the Bellman equation iteratively (`main.tex:1792-1875`) -/

/-- **Counterexample (`main.tex:1800-1803`)**:
for `S = Bool` and `A = Bool`, the state-dependent policy `π(s) = pure s` cannot be expressed as
any finite convex combination of constant policies `â`, because every convex combination of
constant policies is state-independent. -/
public theorem stateDependent_policy_not_convexComb_const :
    let π : Policy Bool Bool := fun s ↦ PMF.pure s
    ¬ ∃ (k : ℕ) (w : Fin k → ℝ) (a : Fin k → Bool),
        (∀ i, 0 ≤ w i) ∧ (∑ i : Fin k, w i = 1) ∧
        ∀ (s b : Bool),
          (π s b).toReal = ∑ i : Fin k, w i * (constPolicy Bool (a i) s b).toReal := by
  intro π ⟨k, w, a, _, _, heq⟩
  have hfalse := heq false false
  have htrue := heq true false
  have hrhs : (∑ i : Fin k, w i * (constPolicy Bool (a i) false false).toReal) =
      ∑ i : Fin k, w i * (constPolicy Bool (a i) true false).toReal := rfl
  have h1 : (π false false).toReal = (π true false).toReal := by
    rw [hfalse, hrhs, ← htrue]
  simp [π] at h1

/-- Derived unary Bellman term `O^π(x) := |π| ⟨π⟩ x` in `Term (MuSig (rbaSig S A γ)) (Fin 1)`,
valid for ALL policies `π : Policy S A` (coinciding identically with `main.tex:1796` on constant
policies `â` and avoiding the invalid constant-policy convex-combination induction at
`main.tex:1800-1803`). -/
@[expose]
public noncomputable def bellmanTerm {S : Type u} {A : Type v} {γ : Set.Ioo (0 : ℝ) 1}
    (π : Policy S A) : Term (MuSig (rbaSig S A γ)).toSignature (Fin 1) :=
  Term.app (liftBaseOp (Ω := rbaSig S A γ) (RbaOp.rew π))
    ![Term.app (liftBaseOp (Ω := rbaSig S A γ) (RbaOp.trans π)) ![Term.var 0]]

private theorem bellmanTerm_eq_liftBase {S : Type u} {A : Type v} {γ : Set.Ioo (0 : ℝ) 1}
    (π : Policy S A) :
    bellmanTerm (γ := γ) π =
      liftBase (Ω := rbaSig S A γ)
        (Term.app (Ω := (rbaSig S A γ).toSignature) (RbaOp.rew π)
          ![Term.app (Ω := (rbaSig S A γ).toSignature) (RbaOp.trans π) ![Term.var 0]]) := by
  change Term.app (liftBaseOp (Ω := rbaSig S A γ) (RbaOp.rew π)) _ =
    Term.app (liftBaseOp (Ω := rbaSig S A γ) (RbaOp.rew π)) _
  congr 1; funext i; fin_cases i
  change Term.app (liftBaseOp (Ω := rbaSig S A γ) (RbaOp.trans π)) _ =
    Term.app (liftBaseOp (Ω := rbaSig S A γ) (RbaOp.trans π)) _
  congr 1; funext j; fin_cases j; rfl

/-- **Theorem `Bellman-op`** (`main.tex:1808-1810`): for every policy `π ∈ Π` and every fixed-point
term `t`, `⟦O^π t⟧ = T^π ⟦t⟧` in `V`. -/
public theorem evalMu_bellmanTerm_eq_bellmanOp {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (M : MDP S A) (γ : Set.Ioo (0 : ℝ) 1) {X : Type w}
    (π : Policy S A) (α : X → ValueFun S)
    (t : Term (MuSig (rbaSig S A γ)).toSignature X) :
    (valueAlgebra M γ).evalMu α ((bellmanTerm π).subst ![t]) =
      bellmanOp M γ π ((valueAlgebra M γ).evalMu α t) := by
  let α' : X → (valueAlgebra M γ).carrier := α
  have hBase : ∀ (x : (valueAlgebra M γ).carrier),
      (valueAlgebra M γ).evalMu ![x] (bellmanTerm π) = bellmanOp M γ π x := by
    intro x
    rw [bellmanTerm_eq_liftBase, (valueAlgebra M γ).evalMu_liftBase]
    rfl
  change ((bellmanTerm π).subst ![t]).eval (valueAlgebra M γ).interpMu α' = _
  rw [Term.eval_subst]
  have hArg : (fun i : Fin 1 ↦ (![t] i).eval (valueAlgebra M γ).interpMu α') =
      ![(valueAlgebra M γ).evalMu α' t] := by
    funext i; fin_cases i; rfl
  rw [hArg]
  exact hBase ((valueAlgebra M γ).evalMu α' t)

/-- Semantic convexity of `O^π` (`main.tex:1797`):
`⟦O^{ε π + (1 - ε) π'} t⟧ = ⟦O^π t +_ε O^{π'} t⟧` in `V`. -/
public theorem evalMu_bellmanTerm_convexPolicy {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (M : MDP S A) (γ : Set.Ioo (0 : ℝ) 1) {X : Type w}
    (ε : Set.Icc (0 : ℝ) 1) (π π' : Policy S A) (α : X → ValueFun S)
    (t : Term (MuSig (rbaSig S A γ)).toSignature X) :
    (valueAlgebra M γ).evalMu α ((bellmanTerm (convexPolicy ε π π')).subst ![t]) =
      baryOp ε ((valueAlgebra M γ).evalMu α ((bellmanTerm π).subst ![t]))
        ((valueAlgebra M γ).evalMu α ((bellmanTerm π').subst ![t])) := by
  rw [evalMu_bellmanTerm_eq_bellmanOp, evalMu_bellmanTerm_eq_bellmanOp,
    evalMu_bellmanTerm_eq_bellmanOp]
  funext s
  apply Subtype.ext
  let f := (valueAlgebra M γ).evalMu α t
  change (1 - γ.1) * (∑ a : A, (pmfConvex ε (π s) (π' s) a).toReal * (M.reward a s).1) +
      γ.1 * (∑ a : A, (pmfConvex ε (π s) (π' s) a).toReal *
        ∑ s' : S, (M.trans a s s').toReal * (f s').1) =
    ε.1 * ((1 - γ.1) * (∑ a : A, (π s a).toReal * (M.reward a s).1) +
        γ.1 * (∑ a : A, (π s a).toReal * ∑ s' : S, (M.trans a s s').toReal * (f s').1)) +
      (1 - ε.1) * ((1 - γ.1) * (∑ a : A, (π' s a).toReal * (M.reward a s).1) +
        γ.1 * (∑ a : A, (π' s a).toReal * ∑ s' : S, (M.trans a s s').toReal * (f s').1))
  simp_rw [pmfConvex_apply_toReal, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

/-- Evaluation of the Banach pattern of `O^π`: `(termPattern (bellmanTerm π)).eval ε = γ * ε 0`. -/
public theorem termPattern_bellmanTerm_eval {S : Type u} {A : Type v} {γ : Set.Ioo (0 : ℝ) 1}
    (π : Policy S A) (ε : Fin 1 → ℝ) :
    (termPattern (bellmanTerm (γ := γ) π)).eval ε = γ.1 * ε 0 := by
  simp only [bellmanTerm, termPattern_app, BanachPattern.eval_comp]
  change (BanachPattern.singleton (gammaTuple γ)).eval
      (fun i ↦ (termPattern
        (![Term.app (liftBaseOp (Ω := rbaSig S A γ) (RbaOp.trans π)) ![Term.var 0]] i)).eval ε) =
    γ.1 * ε 0
  rw [BanachPattern.eval_singleton, Fin.sum_univ_one]
  simp only [Matrix.cons_val_fin_one, termPattern_app, BanachPattern.eval_comp, termPattern_var,
    BanachPattern.eval_singleUnit]
  change γ.1 * (BanachPattern.singleton unitTuple1).eval (fun _ ↦ ε 0) = γ.1 * ε 0
  rw [BanachPattern.eval_singleton, Fin.sum_univ_one]
  change γ.1 * (1 * ε 0) = γ.1 * ε 0
  ring

private theorem eq_singleton_of_eval_fin1 {θ : BanachPattern 1} {β : SubProbTuple 1}
    (heval : ∀ ε : Fin 1 → ℝ, θ.eval ε = β.val 0 * ε 0) :
    θ = BanachPattern.singleton β := by
  have huniq : ∀ (η : BanachPattern 1), (∀ ε : Fin 1 → ℝ, η.eval ε = β.val 0 * ε 0) →
      ∀ α : SubProbTuple 1, α ∈ η.tuples ↔ α = β := by
    intro η hη α
    constructor
    · intro hα
      have h1 := η.le_eval ![1] hα
      have h2 := η.le_eval ![-1] hα
      rw [hη ![1], Fin.sum_univ_one] at h1
      rw [hη ![-1], Fin.sum_univ_one] at h2
      simp only [Matrix.cons_val_fin_one, mul_one, mul_neg] at h1 h2
      apply SubProbTuple.ext
      funext i; fin_cases i
      change α.val 0 = β.val 0
      linarith
    · rintro rfl
      rcases η.nonempty with ⟨α₀, hα₀⟩
      have h1 := η.le_eval ![1] hα₀
      have h2 := η.le_eval ![-1] hα₀
      rw [hη ![1], Fin.sum_univ_one] at h1
      rw [hη ![-1], Fin.sum_univ_one] at h2
      simp only [Matrix.cons_val_fin_one, mul_one, mul_neg] at h1 h2
      have hEq : α₀ = α := by
        apply SubProbTuple.ext
        funext i; fin_cases i
        change α₀.val 0 = α.val 0
        linarith
      rwa [← hEq]
  ext α
  rw [huniq θ heval α, huniq (BanachPattern.singleton β)
    (fun ε ↦ by rw [BanachPattern.eval_singleton, Fin.sum_univ_one]) α]

/-- **Lemma `Bellman-pattern`** (`main.tex:1833-1835`): `O^π` has exact Banach pattern `{⟨γ⟩}`. -/
public theorem termPattern_bellmanTerm_eq {S : Type u} {A : Type v} {γ : Set.Ioo (0 : ℝ) 1}
    (π : Policy S A) :
    termPattern (bellmanTerm (γ := γ) π) = BanachPattern.singleton (gammaTuple γ) :=
  eq_singleton_of_eval_fin1 (termPattern_bellmanTerm_eval π)

/-- **Lemma `Bellman-pattern`** (contractiveness, `main.tex:1833-1853`): since `γ < 1`, `O^π` is
contractive in its argument `0`. -/
public theorem bellmanTerm_isContractive {S : Type u} {A : Type v} {γ : Set.Ioo (0 : ℝ) 1}
    (π : Policy S A) :
    (termPattern (bellmanTerm (γ := γ) π)).IsContractive 0 := by
  rw [BanachPattern.isContractive_iff_coeffMax_lt_one, BanachPattern.coeffMax_eq_eval_single,
    termPattern_bellmanTerm_eval]
  simpa using γ.2.2

/-- Syntactic contraction rule for `O^π` in `B^μ` (`main.tex:1838`):
`{x =_ε y} ⊢ O^π x =_{γ ε} O^π y ∈ B^μ`. -/
public theorem bellmanTerm_contractive_rule {S : Type u} {A : Type v} {γ : Set.Ioo (0 : ℝ) 1}
    {X : Type w} (π : Policy S A) (x y : Term (MuSig (rbaSig S A γ)).toSignature X) (ε : ℝ≥0) :
    Judgement.single ⟨x, y, ε⟩
      ⟨(bellmanTerm π).subst ![x], (bellmanTerm π).subst ![y],
       ⟨γ.1 * (ε : ℝ), mul_nonneg γ.2.1.le ε.coe_nonneg⟩⟩ ∈
      fixedPointClosure (rbaTheory S A γ X) := by
  have hban := banach_muTerm_mem (rbaTheory S A γ X) (bellmanTerm π)
    (Γ := {⟨x, y, ε⟩}) (hΓ := Set.countable_singleton _) (a := ![x]) (b := ![y]) (ε := ![ε])
    (fun j ↦ by
      fin_cases j
      exact (isQETheory_fixedPointClosure _).assumpt _ _ _ (Set.mem_singleton _))
  have hEq : banachBound (termPattern (bellmanTerm (γ := γ) π)) ![ε] =
      ⟨γ.1 * (ε : ℝ), mul_nonneg γ.2.1.le ε.coe_nonneg⟩ := by
    apply NNReal.eq
    rw [coe_banachBound, termPattern_bellmanTerm_eval]
    rfl
  change ⟨{⟨x, y, ε⟩}, Set.countable_singleton _, _⟩ ∈ fixedPointClosure (rbaTheory S A γ X)
  rwa [← hEq]

/-- **Theorem `Bellman-eq` (syntactic convergence)** (`main.tex:1863-1867`):
for any policy `π ∈ Π` and any initial term `s`, the iteration sequence `([O^π]^k(s))_{k ≥ 1}`
converges in `B^μ` to `μ x. O^π x`. -/
public theorem bellman_iterates_converge {S : Type u} {A : Type v} {γ : Set.Ioo (0 : ℝ) 1}
    {X : Type w} (π : Policy S A) (s : Term (MuSig (rbaSig S A γ)).toSignature X) :
    IsLimit (fixedPointClosure (rbaTheory S A γ X))
      (fun k ↦ iterSlot (bellmanTerm π) 0 Fin.elim0 s (k + 1))
      (muTerm 0 (bellmanTerm π) (bellmanTerm_isContractive π) Fin.elim0) ∧
    ∀ ε : ℝ≥0, 0 < ε → ∃ n : ℕ, ∀ m : ℕ,
      Judgement.uncond
        ⟨iterSlot (bellmanTerm π) 0 Fin.elim0 s (m + n + 1),
         muTerm 0 (bellmanTerm π) (bellmanTerm_isContractive π) Fin.elim0, ε⟩ ∈
        fixedPointClosure (rbaTheory S A γ X) := by
  have hlim := (mu_is_limit (rbaTheory S A γ X) (bellmanTerm π) 0
    (bellmanTerm_isContractive π) Fin.elim0 s).1
  refine ⟨hlim, fun ε hε ↦ ?_⟩
  rcases hlim ε hε with ⟨n, hn⟩
  refine ⟨n, fun m ↦ ?_⟩
  exact hn (m + n) (Nat.le_add_left n m)

/-- **Theorem `Bellman-eq` (semantic uniqueness)** (`main.tex:1867-1869`):
in the value-function algebra `V`, `V^π := ⟦μ x. O^π x⟧` is the unique solution of the Bellman
equation `X = T^π X`. -/
public theorem bellman_fixedPoint_unique {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (M : MDP S A) (γ : Set.Ioo (0 : ℝ) 1) {X : Type w}
    (π : Policy S A) (α : X → ValueFun S) :
    let vPi : ValueFun S :=
      (valueAlgebra M γ).evalMu α (muTerm 0 (bellmanTerm π) (bellmanTerm_isContractive π) Fin.elim0)
    bellmanOp M γ π vPi = vPi ∧ ∀ V : ValueFun S, bellmanOp M γ π V = V → V = vPi := by
  intro vPi
  have hEval : ∀ (x : (valueAlgebra M γ).carrier),
      (bellmanTerm π).eval (valueAlgebra M γ).interpMu
        (Fin.insertNth (α := fun _ ↦ (valueAlgebra M γ).carrier) 0 x
          (fun r ↦ (valueAlgebra M γ).evalMu α (Fin.elim0 r))) =
      bellmanOp M γ π x := by
    intro x
    have hIns : Fin.insertNth (α := fun _ ↦ (valueAlgebra M γ).carrier) 0 x
        (fun r ↦ (valueAlgebra M γ).evalMu α (Fin.elim0 r)) = ![x] := by
      funext k; fin_cases k; rfl
    rw [hIns]
    change (valueAlgebra M γ).evalMu ![x] (bellmanTerm π) = bellmanOp M γ π x
    rw [bellmanTerm_eq_liftBase, (valueAlgebra M γ).evalMu_liftBase]
    rfl
  constructor
  · have hunf := (valueAlgebra M γ).evalMu_muTerm_eq α 0 (bellmanTerm π)
      (bellmanTerm_isContractive π) Fin.elim0
    have hIns : Fin.insertNth (α := fun _ ↦ Term (MuSig (rbaSig S A γ)).toSignature X) 0
        (muTerm 0 (bellmanTerm π) (bellmanTerm_isContractive π) Fin.elim0) Fin.elim0 =
        ![muTerm 0 (bellmanTerm π) (bellmanTerm_isContractive π) Fin.elim0] := by
      funext k; fin_cases k; rfl
    rw [hIns] at hunf
    rw [evalMu_bellmanTerm_eq_bellmanOp] at hunf
    exact hunf
  · intro V hV
    refine (valueAlgebra M γ).evalMu_muTerm_unique α 0 (bellmanTerm π)
      (bellmanTerm_isContractive π) Fin.elim0 ?_
    exact (hEval V).trans hV

/-! ### Concrete intended-domain joint non-vacuity witness -/

/-- Explicit 2-state, 2-action MDP (`S = Bool`, `A = Bool`, `γ = 1/2`) witnessing joint
non-vacuity of the RBA and Bellman equation theorems: `valueAlgebra M γ` models `rbaTheory` and
`fixedPointClosure (rbaTheory)`, has diameter `1`, and under the state-dependent policy
`π(s) = pure s` its unique Bellman fixed point is the non-constant value function
`V^π(false) = 1/2`, `V^π(true) = 1`. -/
public theorem bellman_nonvacuity_witness :
    let γ : Set.Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    let M : MDP Bool Bool :=
      { trans := fun a s ↦ if a then PMF.pure s else PMF.pure (!s)
        reward := fun _ s ↦ if s then ⟨1, zero_le_one, le_rfl⟩ else ⟨0, le_rfl, zero_le_one⟩ }
    let π : Policy Bool Bool := fun s ↦ PMF.pure s
    let z0 : ValueFun Bool := fun _ ↦ ⟨0, le_rfl, zero_le_one⟩
    let z1 : ValueFun Bool := fun _ ↦ ⟨1, zero_le_one, le_rfl⟩
    let vPi : ValueFun Bool :=
      (valueAlgebra M γ).evalMu (fun _ : ℕ ↦ z0)
        (muTerm 0 (bellmanTerm π) (bellmanTerm_isContractive π) Fin.elim0)
    (valueAlgebra M γ).ModelsBase (rbaTheory Bool Bool γ ℕ) ∧
    (valueAlgebra M γ).ModelsMu (fixedPointClosure (rbaTheory Bool Bool γ ℕ)) ∧
    dist z0 z1 = 1 ∧
    (vPi false).1 = 1 / 2 ∧ (vPi true).1 = 1 := by
  intro γ M π z0 z1 vPi
  refine ⟨valueAlgebra_models_rbaTheory M γ ℕ, valueAlgebra_modelsMu_fixedPointClosure M γ ℕ,
    ?_, ?_⟩
  · apply le_antisymm (valueFun_dist_le_one z0 z1)
    have h := dist_le_pi_dist z0 z1 false
    change |(0 : ℝ) - 1| ≤ dist z0 z1 at h
    linarith [show |(0 : ℝ) - 1| = 1 by norm_num]
  · let vStar : ValueFun Bool := fun s ↦
      if s then ⟨1, zero_le_one, le_rfl⟩ else ⟨1 / 2, by norm_num, by norm_num⟩
    have hfix : bellmanOp M γ π vStar = vStar := by
      funext s
      apply Subtype.ext
      rw [bellmanOp_apply]
      cases s
      · simp [M, π, γ, vStar, expectedReward]
      · simp [M, π, γ, vStar, expectedReward]
    have hEq : vStar = vPi := (bellman_fixedPoint_unique M γ π (fun _ : ℕ ↦ z0)).2 vStar hfix
    rw [← hEq]
    exact ⟨rfl, rfl⟩

end

end Papers.arxiv_2106_15932

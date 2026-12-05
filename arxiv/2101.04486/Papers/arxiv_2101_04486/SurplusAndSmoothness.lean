module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Müller, Yurii Nesterov, and Vladimir Shikhman, "Dynamic pricing under nested logit demand",
arXiv:2101.04486 (arXiv:2101.04486v1), https://arxiv.org/abs/2101.04486.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2101_04486.SimplexNorms

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Nested Logit Surplus, Generalized Entropy Conjugate, and Strong Smoothness

Formalization of Section 2 of Müller–Nesterov–Shikhman (`arXiv:2101.04486v1`):
the nested logit consumer surplus $E(v)$, its choice probability gradient $\nabla E(v)$ and
coordinate partial derivatives, its generalized-entropy convex conjugate $E^\star(q)$ on the
probability simplex $\triangle$, exact extended-real Fenchel–Legendre conjugate duality between $E$
and $E^\star$, $\beta$-strong convexity of $E^\star$ with respect to $\|\cdot\|_1$
($\beta = \min_\ell \mu_\ell$), $(1/\beta)$-strong smoothness of $E$ with respect to
$\|\cdot\|_\infty$ and $\|\cdot\|_2$, and exact modulus characterizations via `exactModulus`.

## Main declarations

* `Papers.«arxiv-2101.04486».NestedLogitModel`: nested partition of finite alternatives into
  nonempty nests $N_\ell$ with nest parameters $\mu_\ell \in (0, 1]$.
* `Papers.«arxiv-2101.04486».NestedLogitModel.surplus`: nested logit surplus $E(v)$.
* `Papers.«arxiv-2101.04486».NestedLogitModel.choiceProb`: nested logit choice probability
  $\mathbb{P}^{(i)}(v)$ and inclusive-value factorization.
* `Papers.«arxiv-2101.04486».NestedLogitModel.genEntropy`: generalized entropy $E^\star(q)$ on the
  simplex.
* `Papers.«arxiv-2101.04486».NestedLogitModel.hasGradientAt_surplus`,
  `Papers.«arxiv-2101.04486».NestedLogitModel.hasDerivAt_surplus_coord`: gradient identity
  $\nabla E(v) = \mathbb{P}(v)$ and coordinate partial derivatives (Williams–Daly–Zachary
  formula for nested logit).
* `Papers.«arxiv-2101.04486».NestedLogitModel.surplus_eq_isGreatest`,
  `Papers.«arxiv-2101.04486».NestedLogitModel.genEntropy_eq_isLUB`,
  `Papers.«arxiv-2101.04486».NestedLogitModel.fenchelConjugate_surplus_eq`: convex conjugate
  duality between $E$ and $E^\star$ on $\triangle$ and extended-real domain $\mathrm{dom}\,E^\star
  = \triangle$.
* `Papers.«arxiv-2101.04486».NestedLogitModel.strongConvexOn_genEntropy`: $\beta$-strong convexity
  of $E^\star$ on the simplex with respect to $\|\cdot\|_1$, where $\beta = \min_\ell \mu_\ell$.
* `Papers.«arxiv-2101.04486».NestedLogitModel.strongSmooth_surplus_linf`,
  `Papers.«arxiv-2101.04486».NestedLogitModel.norm_gradient_surplus_sub_le`: strong smoothness of
  $E$ with parameter $B = 1 / \beta$ with respect to $\|\cdot\|_\infty$ and $\|\cdot\|_2$.
* `Papers.«arxiv-2101.04486».NestedLogitModel.effMu`,
  `Papers.«arxiv-2101.04486».NestedLogitModel.exactModulus`,
  `Papers.«arxiv-2101.04486».NestedLogitModel.strongConvexOn_exactModulus_genEntropy`,
  `Papers.«arxiv-2101.04486».NestedLogitModel.strongSmooth_exactModulus_surplus_linf`,
  `Papers.«arxiv-2101.04486».NestedLogitModel.isModulusOfStrongConvexityL1_genEntropy`,
  `Papers.«arxiv-2101.04486».NestedLogitModel.isModulusOfSmoothnessLinf_surplus`,
  `Papers.«arxiv-2101.04486».NestedLogitModel.isModulusOfStrongConvexityL1_beta_iff`,
  `Papers.«arxiv-2101.04486».NestedLogitModel.isModulusOfSmoothnessLinf_inv_beta_iff`: exact
  moduli of strong convexity and smoothness for all nested logit models (`2 ≤ n`).
* `Papers.«arxiv-2101.04486».NestedLogitModel.canonicalTwoNest`,
  `Papers.«arxiv-2101.04486».NestedLogitModel.canonicalTwoNest_sharpness`: concrete 3-alternative,
  2-nest model witness and sharpness of the strong convexity and smoothness moduli.
* `Papers.«arxiv-2101.04486».gnl_estimator_lt_two_mul_bound`: comparison bound $2 B - 1 < 2 B$ for
  the generalized nested logit smoothness estimator.

## Source correspondence

From `main.tex` (`arXiv:2101.04486v1`), Section 2:

* Eqs. (2.4) and (2.2):
  `Papers.«arxiv-2101.04486».NestedLogitModel.surplus`,
  `Papers.«arxiv-2101.04486».NestedLogitModel.choiceProb`,
  `Papers.«arxiv-2101.04486».NestedLogitModel.choiceProb_eq_inclusiveValue`,
  `Papers.«arxiv-2101.04486».NestedLogitModel.hasGradientAt_surplus`,
  `Papers.«arxiv-2101.04486».NestedLogitModel.hasDerivAt_surplus_coord`.
* Conjugate formula and duality:
  `Papers.«arxiv-2101.04486».NestedLogitModel.surplus_eq_isGreatest`,
  `Papers.«arxiv-2101.04486».NestedLogitModel.genEntropy_eq_isLUB`,
  `Papers.«arxiv-2101.04486».NestedLogitModel.fenchelConjugate_surplus_eq`.
* Lemma 2.5:
  `Papers.«arxiv-2101.04486».NestedLogitModel.strongConvexOn_genEntropy`,
  `Papers.«arxiv-2101.04486».NestedLogitModel.isModulusOfStrongConvexityL1_genEntropy`,
  `Papers.«arxiv-2101.04486».NestedLogitModel.isModulusOfStrongConvexityL1_beta_iff`,
  `Papers.«arxiv-2101.04486».NestedLogitModel.canonicalTwoNest_sharpness`.
* Corollary 2.6:
  `Papers.«arxiv-2101.04486».NestedLogitModel.strongSmooth_surplus_linf`,
  `Papers.«arxiv-2101.04486».NestedLogitModel.norm_gradient_surplus_sub_le`,
  `Papers.«arxiv-2101.04486».NestedLogitModel.isModulusOfSmoothnessLinf_surplus`,
  `Papers.«arxiv-2101.04486».NestedLogitModel.isModulusOfSmoothnessLinf_inv_beta_iff`.
* Remark 2.7 (Generalized Nested Logit, `main.tex` line 305):
  `Papers.«arxiv-2101.04486».gnl_estimator_lt_two_mul_bound`.

## Source notes

Lemma 2.5 and Corollary 2.6 establish valid
$\beta$-strong convexity and $(1/\beta)$-strong smoothness bounds for all nested logit models
(which equal the exact moduli `exactModulus` and `1 / exactModulus` iff $\beta = 1$ or some
$\beta$-attaining nest has at least two alternatives, as characterized in
`isModulusOfStrongConvexityL1_beta_iff`, `isModulusOfSmoothnessLinf_inv_beta_iff`, and
`canonicalTwoNest_sharpness`); when every minimizing nest is a singleton with $\mu_\ell < 1$, the
exact moduli strictly improve to `exactModulus` and `1 / exactModulus` (equaling $1$ when all
non-singleton nests also have $\mu_\ell = 1$, as in
`singletonTwoNestModel_modulus_counterexample` in `Dynamics.lean`; see
`Papers/arxiv-2101.04486/README.md`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2101_04486

open Finset Real
open scoped BigOperators RealInnerProductSpace

section NestedLogitStructure

/-- Parameters of a finite nested logit discrete choice model over `n` alternatives partitioned
into `L` nonempty nests, with nest scale parameters $\mu_\ell \in (0, 1]$. -/
structure NestedLogitModel (n L : ℕ) where
  /-- Assignment of each alternative $i \in \{0, \ldots, n - 1\}$ to a nest index
  $\ell \in \{0, \ldots, L - 1\}$. -/
  nest : Fin n → Fin L
  /-- Scale / dissimilarity parameter $\mu_\ell \in (0, 1]$ of nest $\ell$. -/
  mu : Fin L → ℝ
  /-- Every nest $\ell$ contains at least one alternative. -/
  nest_surjective : Function.Surjective nest
  /-- Positivity of every nest parameter $\mu_\ell > 0$. -/
  mu_pos : ∀ ℓ : Fin L, 0 < mu ℓ
  /-- Correlation-nonnegativity upper bound $\mu_\ell \le 1$. -/
  mu_le_one : ∀ ℓ : Fin L, mu ℓ ≤ 1

namespace NestedLogitModel

variable {n L : ℕ} (M : NestedLogitModel n L)

/-- The finite set $N_\ell = \{i : \mathrm{Fin}\ n \mid \mathrm{nest}(i) = \ell\}$ of alternatives
in nest $\ell$. -/
def nestSet (ℓ : Fin L) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ M.nest i = ℓ)

/-- Definitional unfolding of `nestSet`. -/
theorem nestSet_def (ℓ : Fin L) :
    M.nestSet ℓ = Finset.univ.filter (fun i ↦ M.nest i = ℓ) := rfl

/-- Membership characterization for `nestSet`. -/
@[simp, grind =]
theorem mem_nestSet_iff {ℓ : Fin L} {i : Fin n} : i ∈ M.nestSet ℓ ↔ M.nest i = ℓ := by
  simp [nestSet_def]

/-- Every nest $N_\ell$ is nonempty. -/
theorem nestSet_nonempty (ℓ : Fin L) : (M.nestSet ℓ).Nonempty := by
  obtain ⟨i, hi⟩ := M.nest_surjective ℓ
  exact ⟨i, M.mem_nestSet_iff.mpr hi⟩

/-- Whenever `0 < n`, there exists at least one nest (`0 < L`). -/
theorem l_pos_of_n_pos (M : NestedLogitModel n L) (hn : 0 < n) : 0 < L := by
  have i₀ : Fin n := ⟨0, hn⟩
  exact Fin.pos (M.nest i₀)

/-- Whenever `0 < L`, there exists at least one alternative (`0 < n`). -/
theorem n_pos_of_l_pos (M : NestedLogitModel n L) (hl : 0 < L) : 0 < n := by
  obtain ⟨i, _⟩ := M.nestSet_nonempty ⟨0, hl⟩
  exact Fin.pos i

/-- Partition sum identity over the nests $N_\ell$:
$\sum_{\ell} \sum_{i \in N_\ell} f(i) = \sum_{i} f(i)$. -/
theorem sum_nestSet_eq {α : Type*} [AddCommMonoid α] (f : Fin n → α) :
    ∑ ℓ : Fin L, ∑ i ∈ M.nestSet ℓ, f i = ∑ i : Fin n, f i := by
  have h := Finset.sum_fiberwise (Finset.univ : Finset (Fin n)) M.nest f
  simpa only [nestSet_def] using h

/-- Minimum nest parameter $\beta = \min_{1 \le \ell \le L} \mu_\ell$ (defined when `0 < L`,
returning `1` if `L = 0`). -/
def beta : ℝ :=
  if hL : 0 < L then
    Finset.univ.inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ M.mu
  else 1

/-- Definitional unfolding of `beta` when `0 < L`. -/
theorem beta_eq_inf' [NeZero L] :
    M.beta = Finset.univ.inf' Finset.univ_nonempty M.mu := by
  have hL : 0 < L := NeZero.pos L
  simp only [beta]
  split_ifs
  rfl

/-- Positivity `0 < M.beta`. -/
theorem beta_pos : 0 < M.beta := by
  by_cases hL : 0 < L
  · have : NeZero L := ⟨hL.ne'⟩
    rw [beta_eq_inf']
    exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun ℓ _ ↦ M.mu_pos ℓ
  · simp [beta, hL]

/-- Lower bound `M.beta ≤ M.mu ℓ` for every nest $\ell$. -/
theorem beta_le_mu (ℓ : Fin L) : M.beta ≤ M.mu ℓ := by
  have hL : 0 < L := Fin.pos ℓ
  have : NeZero L := ⟨hL.ne'⟩
  rw [beta_eq_inf']
  exact Finset.inf'_le M.mu (Finset.mem_univ ℓ)

/-- Upper bound `M.beta ≤ 1`. -/
theorem beta_le_one : M.beta ≤ 1 := by
  by_cases hL : 0 < L
  · exact (M.beta_le_mu ⟨0, hL⟩).trans (M.mu_le_one ⟨0, hL⟩)
  · simp [beta, hL]

/-- Within-nest log-sum-exp inclusive value
$I_\ell(v) = \mu_\ell \ln \sum_{i \in N_\ell} e^{v_i / \mu_\ell}$. -/
def inclusiveValue (v : EuclideanSpace ℝ (Fin n)) (ℓ : Fin L) : ℝ :=
  M.mu ℓ * Real.log (∑ i ∈ M.nestSet ℓ, Real.exp (v i / M.mu ℓ))

/-- Definitional unfolding of `inclusiveValue`. -/
theorem inclusiveValue_def (v : EuclideanSpace ℝ (Fin n)) (ℓ : Fin L) :
    M.inclusiveValue v ℓ = M.mu ℓ * Real.log (∑ i ∈ M.nestSet ℓ, Real.exp (v i / M.mu ℓ)) := rfl

/-- Within-nest exponential sum $\sum_{i \in N_\ell} e^{v_i / \mu_\ell}$ is strictly positive. -/
theorem nestExpSum_pos (v : EuclideanSpace ℝ (Fin n)) (ℓ : Fin L) :
    0 < ∑ i ∈ M.nestSet ℓ, Real.exp (v i / M.mu ℓ) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) (M.nestSet_nonempty ℓ)

/-- Exponential of `inclusiveValue`:
$e^{I_\ell(v)} = \left(\sum_{i \in N_\ell} e^{v_i / \mu_\ell}\right)^{\mu_\ell}$. -/
theorem exp_inclusiveValue (v : EuclideanSpace ℝ (Fin n)) (ℓ : Fin L) :
    Real.exp (M.inclusiveValue v ℓ) =
      (∑ i ∈ M.nestSet ℓ, Real.exp (v i / M.mu ℓ)) ^ M.mu ℓ := by
  rw [inclusiveValue_def, Real.rpow_def_of_pos (M.nestExpSum_pos v ℓ), mul_comm]

/-- Nested logit consumer surplus function
$E(v) = \ln \sum_{\ell = 1}^L \left(\sum_{i \in N_\ell} e^{v_i / \mu_\ell}\right)^{\mu_\ell}$. -/
def surplus (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.log (∑ ℓ : Fin L, (∑ i ∈ M.nestSet ℓ, Real.exp (v i / M.mu ℓ)) ^ M.mu ℓ)

/-- Definitional unfolding of `surplus`. -/
theorem surplus_def (v : EuclideanSpace ℝ (Fin n)) :
    M.surplus v =
      Real.log (∑ ℓ : Fin L, (∑ i ∈ M.nestSet ℓ, Real.exp (v i / M.mu ℓ)) ^ M.mu ℓ) := rfl

/-- Inclusive-value log-sum-exp identity:
`M.surplus v = Finset.univ.logSumExp (M.inclusiveValue v)`. -/
theorem surplus_eq_logSumExp (v : EuclideanSpace ℝ (Fin n)) :
    M.surplus v = Finset.univ.logSumExp (M.inclusiveValue v) := by
  rw [surplus_def, Finset.logSumExp_def]
  congr 1
  exact Finset.sum_congr rfl fun ℓ _ ↦ (M.exp_inclusiveValue v ℓ).symm

/-- Outer denominator $\sum_{\ell = 1}^L \left(\sum_{i \in N_\ell}
e^{v_i / \mu_\ell}\right)^{\mu_\ell}$ is strictly positive whenever `0 < L`. -/
theorem totalExpSum_pos [NeZero L] (v : EuclideanSpace ℝ (Fin n)) :
    0 < ∑ ℓ : Fin L, (∑ i ∈ M.nestSet ℓ, Real.exp (v i / M.mu ℓ)) ^ M.mu ℓ :=
  Finset.sum_pos (fun ℓ _ ↦ Real.rpow_pos_of_pos (M.nestExpSum_pos v ℓ) _) Finset.univ_nonempty

/-- Exponential of `surplus`:
$e^{E(v)} = \sum_{\ell=1}^L \left(\sum_{i \in N_\ell} e^{v_i / \mu_\ell}\right)^{\mu_\ell}$. -/
theorem exp_surplus [NeZero L] (v : EuclideanSpace ℝ (Fin n)) :
    Real.exp (M.surplus v) =
      ∑ ℓ : Fin L, (∑ i ∈ M.nestSet ℓ, Real.exp (v i / M.mu ℓ)) ^ M.mu ℓ := by
  rw [surplus_def, Real.exp_log (M.totalExpSum_pos v)]

/-- Choice probability of alternative $i$ (belonging to nest $\ell = \mathrm{nest}(i)$):
$$\mathbb{P}^{(i)}(v) = \frac{e^{v_i/\mu_\ell}
\left(\sum_{j \in N_\ell} e^{v_j/\mu_\ell}\right)^{\mu_\ell - 1}}
{\sum_{k = 1}^L \left(\sum_{j \in N_k} e^{v_j/\mu_k}\right)^{\mu_k}}.$$ -/
def choiceProb (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    let ℓ := M.nest i
    (Real.exp (v i / M.mu ℓ) *
        (∑ j ∈ M.nestSet ℓ, Real.exp (v j / M.mu ℓ)) ^ (M.mu ℓ - 1)) /
      ∑ k : Fin L, (∑ j ∈ M.nestSet k, Real.exp (v j / M.mu k)) ^ M.mu k

/-- Coordinate evaluation of `choiceProb`. -/
@[simp, grind =]
theorem choiceProb_apply (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    M.choiceProb v i =
      (Real.exp (v i / M.mu (M.nest i)) *
          (∑ j ∈ M.nestSet (M.nest i), Real.exp (v j / M.mu (M.nest i))) ^
            (M.mu (M.nest i) - 1)) /
        ∑ k : Fin L, (∑ j ∈ M.nestSet k, Real.exp (v j / M.mu k)) ^ M.mu k := rfl

/-- Inclusive-value two-stage factorization of `choiceProb`:
$\mathbb{P}^{(i)}(v) = \mathbb{P}(N_\ell \mid v) \cdot \mathbb{P}(i \mid N_\ell, v)$. -/
theorem choiceProb_eq_inclusiveValue [NeZero L] (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    M.choiceProb v i =
      Finset.univ.softmax (M.inclusiveValue v) (M.nest i) *
        (M.nestSet (M.nest i)).softmax (fun j ↦ v j / M.mu (M.nest i)) i := by
  let ℓ := M.nest i
  have hS_pos : 0 < ∑ j ∈ M.nestSet ℓ, Real.exp (v j / M.mu ℓ) := M.nestExpSum_pos v ℓ
  have hD_pos : 0 < ∑ k : Fin L, Real.exp (M.inclusiveValue v k) :=
    Finset.sum_pos (fun k _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hdenom_eq :
      ∑ k : Fin L, (∑ j ∈ M.nestSet k, Real.exp (v j / M.mu k)) ^ M.mu k =
        ∑ k : Fin L, Real.exp (M.inclusiveValue v k) :=
    Finset.sum_congr rfl fun k _ ↦ (M.exp_inclusiveValue v k).symm
  rw [choiceProb_apply, hdenom_eq, Finset.softmax_apply, Finset.softmax_apply,
    M.exp_inclusiveValue v ℓ]
  have hrpow :
      (∑ j ∈ M.nestSet ℓ, Real.exp (v j / M.mu ℓ)) ^ (M.mu ℓ - 1) =
        (∑ j ∈ M.nestSet ℓ, Real.exp (v j / M.mu ℓ)) ^ M.mu ℓ /
          ∑ j ∈ M.nestSet ℓ, Real.exp (v j / M.mu ℓ) := by
    rw [Real.rpow_sub hS_pos, Real.rpow_one]
  change (Real.exp (v i / M.mu ℓ) *
      (∑ j ∈ M.nestSet ℓ, Real.exp (v j / M.mu ℓ)) ^ (M.mu ℓ - 1)) /
      ∑ k : Fin L, Real.exp (M.inclusiveValue v k) =
    ((∑ j ∈ M.nestSet ℓ, Real.exp (v j / M.mu ℓ)) ^ M.mu ℓ /
        ∑ k : Fin L, Real.exp (M.inclusiveValue v k)) *
      (Real.exp (v i / M.mu ℓ) / ∑ j ∈ M.nestSet ℓ, Real.exp (v j / M.mu ℓ))
  rw [hrpow]
  field_simp [hS_pos.ne', hD_pos.ne']

/-- Strict positivity of every nested logit choice probability. -/
theorem choiceProb_pos [NeZero L] (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    0 < M.choiceProb v i := by
  rw [M.choiceProb_eq_inclusiveValue v i]
  exact mul_pos (Finset.softmax_pos Finset.univ_nonempty _ _)
    (Finset.softmax_pos (M.nestSet_nonempty (M.nest i)) _ _)

/-- Nonnegativity of every nested logit choice probability. -/
theorem choiceProb_nonneg (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    0 ≤ M.choiceProb v i := by
  by_cases hL : 0 < L
  · have : NeZero L := ⟨hL.ne'⟩
    exact (M.choiceProb_pos v i).le
  · exfalso
    have : (M.nest i).val < L := (M.nest i).isLt
    omega

/-- Within each nest $N_\ell$, choice probabilities sum to the nest softmax probability. -/
theorem sum_nestSet_choiceProb [NeZero L] (v : EuclideanSpace ℝ (Fin n)) (ℓ : Fin L) :
    ∑ i ∈ M.nestSet ℓ, M.choiceProb v i =
      Finset.univ.softmax (M.inclusiveValue v) ℓ := by
  have hterm : ∀ i ∈ M.nestSet ℓ,
      M.choiceProb v i = Finset.univ.softmax (M.inclusiveValue v) ℓ *
        (M.nestSet ℓ).softmax (fun j ↦ v j / M.mu ℓ) i := fun i hi ↦ by
    have hni : M.nest i = ℓ := M.mem_nestSet_iff.mp hi
    rw [M.choiceProb_eq_inclusiveValue v i, hni]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    Finset.sum_softmax (M.nestSet_nonempty ℓ), mul_one]

/-- Every nested logit choice probability vector lies in the probability simplex $\triangle$. -/
theorem choiceProb_mem_probSimplex [NeZero L] (v : EuclideanSpace ℝ (Fin n)) :
    M.choiceProb v ∈ probSimplex n := by
  refine mem_probSimplex_iff.2 ⟨M.choiceProb_nonneg v, ?_⟩
  rw [← M.sum_nestSet_eq (fun i ↦ M.choiceProb v i)]
  simp_rw [M.sum_nestSet_choiceProb v]
  exact Finset.sum_softmax Finset.univ_nonempty (M.inclusiveValue v)

end NestedLogitModel

end NestedLogitStructure

section SmoothnessDeriv

variable {n L : ℕ} (M : NestedLogitModel n L)

private lemma hasFDerivAt_nestExpSum (ℓ : Fin L) (v : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦
        ∑ i ∈ M.nestSet ℓ, Real.exp (w i / M.mu ℓ))
      (∑ i ∈ M.nestSet ℓ,
        ((Real.exp (v i / M.mu ℓ) / M.mu ℓ) • EuclideanSpace.proj (𝕜 := ℝ) i)) v := by
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ w i / M.mu ℓ)
      ((M.mu ℓ)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) i) v := by
    have h0 := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := v)).const_smul (M.mu ℓ)⁻¹
    refine h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
    simp [div_eq_inv_mul]
  have hexp := (Real.hasDerivAt_exp (v i / M.mu ℓ)).comp_hasFDerivAt v hlin
  refine hexp.congr_fderiv ?_
  ext h
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, PiLp.proj_apply]
  ring

private lemma hasFDerivAt_rpow_nestExpSum (ℓ : Fin L) (v : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦
        (∑ i ∈ M.nestSet ℓ, Real.exp (w i / M.mu ℓ)) ^ M.mu ℓ)
      (∑ i ∈ M.nestSet ℓ,
        (Real.exp (v i / M.mu ℓ) *
          (∑ j ∈ M.nestSet ℓ, Real.exp (v j / M.mu ℓ)) ^ (M.mu ℓ - 1)) •
          EuclideanSpace.proj (𝕜 := ℝ) i) v := by
  have hS_pos : 0 < ∑ i ∈ M.nestSet ℓ, Real.exp (v i / M.mu ℓ) := M.nestExpSum_pos v ℓ
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ M.mu ℓ)
      (M.mu ℓ * (∑ i ∈ M.nestSet ℓ, Real.exp (v i / M.mu ℓ)) ^ (M.mu ℓ - 1))
      (∑ i ∈ M.nestSet ℓ, Real.exp (v i / M.mu ℓ)) := by
    simpa using (Real.hasDerivAt_rpow_const (p := M.mu ℓ) (Or.inl hS_pos.ne'))
  have hcomp := hpow.comp_hasFDerivAt v (hasFDerivAt_nestExpSum M ℓ v)
  refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  ext h
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, PiLp.proj_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmu : M.mu ℓ ≠ 0 := (M.mu_pos ℓ).ne'
  field_simp [hmu]

/-- **Williams–Daly–Zachary gradient identity for nested logit**: the Fréchet gradient of
`M.surplus` at `v` equals `M.choiceProb v` (when `0 < L`, or equivalently `0 < n`). -/
theorem NestedLogitModel.hasGradientAt_surplus [NeZero L] (v : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt M.surplus (M.choiceProb v) v := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hD_pos := M.totalExpSum_pos v
  have hsum : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin n) ↦
        ∑ ℓ : Fin L, (∑ i ∈ M.nestSet ℓ, Real.exp (w i / M.mu ℓ)) ^ M.mu ℓ)
      (∑ ℓ : Fin L, ∑ i ∈ M.nestSet ℓ,
        (Real.exp (v i / M.mu ℓ) *
          (∑ j ∈ M.nestSet ℓ, Real.exp (v j / M.mu ℓ)) ^ (M.mu ℓ - 1)) •
          EuclideanSpace.proj (𝕜 := ℝ) i) v :=
    HasFDerivAt.fun_sum fun ℓ _ ↦ hasFDerivAt_rpow_nestExpSum M ℓ v
  have hlog := (Real.hasDerivAt_log hD_pos.ne').comp_hasFDerivAt v hsum
  refine (hlog.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  ext h
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, PiLp.proj_apply, Finset.mul_sum]
  have hcomm : (∑ i : Fin n, h i * M.choiceProb v i) = ∑ i : Fin n, M.choiceProb v i * h i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  change (∑ ℓ : Fin L, ∑ i ∈ M.nestSet ℓ, _) = ∑ i : Fin n, h i * M.choiceProb v i
  rw [hcomm, ← M.sum_nestSet_eq (fun i ↦ M.choiceProb v i * h i)]
  refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  have hni : M.nest i = ℓ := M.mem_nestSet_iff.mp hi
  rw [NestedLogitModel.choiceProb_apply, hni]
  ring

/-- `M.surplus` is differentiable everywhere when `0 < L`. -/
theorem NestedLogitModel.differentiable_surplus [NeZero L] : Differentiable ℝ M.surplus := fun v ↦
  (M.hasGradientAt_surplus v).differentiableAt

/-- Exact gradient formula `gradient M.surplus v = M.choiceProb v`. -/
theorem NestedLogitModel.gradient_surplus [NeZero L] (v : EuclideanSpace ℝ (Fin n)) :
    gradient M.surplus v = M.choiceProb v :=
  (M.hasGradientAt_surplus v).gradient

/-- Explicit coordinate partial derivative $\partial E(v)/\partial v^{(i)} = \mathbb{P}^{(i)}(v)$
(Eq. (2.2)). -/
theorem NestedLogitModel.hasDerivAt_surplus_coord [NeZero L] (v : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ M.surplus (v + t • EuclideanSpace.single i 1))
      (M.choiceProb v i) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ v + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) (0 : ℝ) := by
    convert ((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add v
      using 1
    simp
  have hf : HasFDerivAt M.surplus
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (M.choiceProb v))
      (v + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
    simpa only [zero_smul, add_zero] using (M.hasGradientAt_surplus v).hasFDerivAt
  refine (hf.comp_hasDerivAt (0 : ℝ) hline).congr_deriv ?_
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]

end SmoothnessDeriv

section GenEntropyAndDuality

variable {n L : ℕ} (M : NestedLogitModel n L)

/-- Generalized entropy (convex conjugate of the nested logit surplus on the simplex):
$$E^\star(q) = \sum_{\ell=1}^L \mu_\ell \sum_{i \in N_\ell} q^{(i)} \ln q^{(i)}
  + \sum_{\ell=1}^L (1 - \mu_\ell) \left(\sum_{i \in N_\ell} q^{(i)}\right)
    \ln \left(\sum_{i \in N_\ell} q^{(i)}\right).$$ -/
def NestedLogitModel.genEntropy (q : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ ℓ : Fin L, M.mu ℓ * ∑ i ∈ M.nestSet ℓ, q i * Real.log (q i) +
    ∑ ℓ : Fin L, (1 - M.mu ℓ) * (∑ i ∈ M.nestSet ℓ, q i) *
      Real.log (∑ i ∈ M.nestSet ℓ, q i)

/-- Definitional unfolding of `NestedLogitModel.genEntropy`. -/
theorem NestedLogitModel.genEntropy_def (q : EuclideanSpace ℝ (Fin n)) :
    M.genEntropy q =
      ∑ ℓ : Fin L, M.mu ℓ * ∑ i ∈ M.nestSet ℓ, q i * Real.log (q i) +
        ∑ ℓ : Fin L, (1 - M.mu ℓ) * (∑ i ∈ M.nestSet ℓ, q i) *
          Real.log (∑ i ∈ M.nestSet ℓ, q i) := rfl

/-- Evaluation formula for `NestedLogitModel.genEntropy`. -/
@[simp, grind =]
theorem NestedLogitModel.genEntropy_apply (q : EuclideanSpace ℝ (Fin n)) :
    M.genEntropy q =
      ∑ ℓ : Fin L, M.mu ℓ * ∑ i ∈ M.nestSet ℓ, q i * Real.log (q i) +
        ∑ ℓ : Fin L, (1 - M.mu ℓ) * (∑ i ∈ M.nestSet ℓ, q i) *
          Real.log (∑ i ∈ M.nestSet ℓ, q i) := rfl

/-- Nest marginal probability mass $Q_\ell(q) = \sum_{i \in N_\ell} q^{(i)}$. -/
def NestedLogitModel.nestMass (q : EuclideanSpace ℝ (Fin n)) (ℓ : Fin L) : ℝ :=
  ∑ i ∈ M.nestSet ℓ, q i

/-- Definitional unfolding of `NestedLogitModel.nestMass`. -/
theorem NestedLogitModel.nestMass_def (q : EuclideanSpace ℝ (Fin n)) (ℓ : Fin L) :
    M.nestMass q ℓ = ∑ i ∈ M.nestSet ℓ, q i := rfl

/-- Evaluation formula for `NestedLogitModel.nestMass`. -/
@[simp, grind =]
theorem NestedLogitModel.nestMass_apply (q : EuclideanSpace ℝ (Fin n)) (ℓ : Fin L) :
    M.nestMass q ℓ = ∑ i ∈ M.nestSet ℓ, q i := rfl

/-- Every nest mass of a simplex vector is nonnegative. -/
theorem NestedLogitModel.nestMass_nonneg {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ probSimplex n)
    (ℓ : Fin L) : 0 ≤ M.nestMass q ℓ :=
  Finset.sum_nonneg fun i _ ↦ (mem_probSimplex_iff.1 hq).1 i

/-- Total nest mass of a simplex vector sums to `1`. -/
theorem NestedLogitModel.sum_nestMass {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ probSimplex n) :
    ∑ ℓ : Fin L, M.nestMass q ℓ = 1 := by
  simp_rw [NestedLogitModel.nestMass_apply]
  rw [M.sum_nestSet_eq]
  exact (mem_probSimplex_iff.1 hq).2

/-- **Strong convexity of the generalized entropy `E^⋆`**:
with $\beta = \min_{1 \le \ell \le L} \mu_\ell$, $E^\star$ is $\beta$-strongly convex on the
probability simplex $\triangle$ with respect to $\|\cdot\|_1$. -/
theorem NestedLogitModel.strongConvexOn_genEntropy :
    IsStronglyConvexL1 (probSimplex n) M.beta M.genEntropy := by
  rw [isStronglyConvexL1_iff]
  refine ⟨M.beta_pos, convex_probSimplex n, fun q hq r hr a b ha hb hab ↦ ?_⟩
  have hf_sc := weighted_negEntropy_strongConvex_l1_apply (fun i : Fin n ↦ M.mu (M.nest i))
    M.beta_pos (fun i ↦ M.beta_le_mu (M.nest i)) ⟨hq, hr⟩ ⟨ha, hb, hab⟩
  have hge (x : EuclideanSpace ℝ (Fin n)) :
      M.genEntropy x = (∑ i : Fin n, M.mu (M.nest i) * (x i * Real.log (x i))) +
        ∑ ℓ : Fin L, (1 - M.mu ℓ) * (∑ i ∈ M.nestSet ℓ, x i) *
          Real.log (∑ i ∈ M.nestSet ℓ, x i) := by
    rw [NestedLogitModel.genEntropy_apply,
      ← M.sum_nestSet_eq (fun i ↦ M.mu (M.nest i) * (x i * Real.log (x i)))]
    congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by rw [M.mem_nestSet_iff.mp hi]
  have hg_conv : ∑ ℓ : Fin L, (1 - M.mu ℓ) * (∑ i ∈ M.nestSet ℓ, (a • q + b • r) i) *
        Real.log (∑ i ∈ M.nestSet ℓ, (a • q + b • r) i) ≤
      a * (∑ ℓ : Fin L, (1 - M.mu ℓ) * (∑ i ∈ M.nestSet ℓ, q i) *
          Real.log (∑ i ∈ M.nestSet ℓ, q i)) +
        b * (∑ ℓ : Fin L, (1 - M.mu ℓ) * (∑ i ∈ M.nestSet ℓ, r i) *
          Real.log (∑ i ∈ M.nestSet ℓ, r i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    have hq_nn : 0 ≤ ∑ i ∈ M.nestSet ℓ, q i :=
      Finset.sum_nonneg fun i _ ↦ (mem_probSimplex_iff.1 hq).1 i
    have hr_nn : 0 ≤ ∑ i ∈ M.nestSet ℓ, r i :=
      Finset.sum_nonneg fun i _ ↦ (mem_probSimplex_iff.1 hr).1 i
    have hsum : ∑ i ∈ M.nestSet ℓ, (a • q + b • r) i =
        a * (∑ i ∈ M.nestSet ℓ, q i) + b * (∑ i ∈ M.nestSet ℓ, r i) := by
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hconv := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr hq_nn) (Set.mem_Ici.mpr hr_nn) ha hb hab
    simp only [smul_eq_mul] at hconv
    rw [hsum]; linarith [mul_le_mul_of_nonneg_left hconv (sub_nonneg.mpr (M.mu_le_one ℓ))]
  rw [hge (a • q + b • r), hge q, hge r]
  have hf_eq : ∑ i : Fin n, M.mu (M.nest i) * ((a • q + b • r) i * Real.log ((a • q + b • r) i)) =
      ∑ i : Fin n, M.mu (M.nest i) * ((a * q i + b * r i) * Real.log (a * q i + b * r i)) :=
    Finset.sum_congr rfl fun i _ ↦ by simp [PiLp.add_apply, PiLp.smul_apply]
  rw [hf_eq]; linarith

/-- Euclidean strong convexity corollary: `M.genEntropy` is `M.beta`-strongly convex on
`probSimplex n` in the Euclidean `‖·‖₂` norm as well. -/
theorem NestedLogitModel.strongConvexOn_l2_genEntropy :
    StrongConvexOn (probSimplex n) M.beta M.genEntropy :=
  M.strongConvexOn_genEntropy.strongConvexOn

end GenEntropyAndDuality

section ConjugateDualityAndSmoothness

variable {n L : ℕ} (M : NestedLogitModel n L)

private lemma log_choiceProb_eq [NeZero L] (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    v i = M.mu (M.nest i) * Real.log (M.choiceProb v i) +
      (1 - M.mu (M.nest i)) * Real.log (M.nestMass (M.choiceProb v) (M.nest i)) + M.surplus v := by
  let ℓ := M.nest i
  have hfact := M.choiceProb_eq_inclusiveValue v i
  have hPℓ_pos : 0 < Finset.univ.softmax (M.inclusiveValue v) ℓ :=
    Finset.softmax_pos Finset.univ_nonempty _ ℓ
  have hPiℓ_pos : 0 < (M.nestSet ℓ).softmax (fun j ↦ v j / M.mu ℓ) i :=
    Finset.softmax_pos (M.nestSet_nonempty ℓ) _ i
  have hlog_fact :
      Real.log (M.choiceProb v i) = Real.log (Finset.univ.softmax (M.inclusiveValue v) ℓ) +
        Real.log ((M.nestSet ℓ).softmax (fun j ↦ v j / M.mu ℓ) i) := by
    rw [hfact, Real.log_mul hPℓ_pos.ne' hPiℓ_pos.ne']
  have hlog_outer :
      Real.log (Finset.univ.softmax (M.inclusiveValue v) ℓ) =
        M.inclusiveValue v ℓ - M.surplus v := by
    rw [Finset.log_softmax Finset.univ_nonempty (M.inclusiveValue v) ℓ, M.surplus_eq_logSumExp]
  have hlog_inner :
      Real.log ((M.nestSet ℓ).softmax (fun j ↦ v j / M.mu ℓ) i) =
        v i / M.mu ℓ - (M.nestSet ℓ).logSumExp (fun j ↦ v j / M.mu ℓ) :=
    Finset.log_softmax (M.nestSet_nonempty ℓ) (fun j ↦ v j / M.mu ℓ) i
  have hinc : M.inclusiveValue v ℓ =
      M.mu ℓ * (M.nestSet ℓ).logSumExp (fun j ↦ v j / M.mu ℓ) := by
    rw [M.inclusiveValue_def, Finset.logSumExp_def]
  have hmu : M.mu ℓ ≠ 0 := (M.mu_pos ℓ).ne'
  have hnm : M.nestMass (M.choiceProb v) ℓ = Finset.univ.softmax (M.inclusiveValue v) ℓ :=
    M.sum_nestSet_choiceProb v ℓ
  dsimp [ℓ] at *
  rw [hnm, hlog_fact, hlog_outer, hlog_inner, hinc]
  field_simp [hmu]
  ring

private lemma inner_sub_genEntropy_eq_surplus_sub_kl [NeZero L]
    (v : EuclideanSpace ℝ (Fin n)) {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ probSimplex n) :
    ⟪q, v⟫ - M.genEntropy q =
      M.surplus v - (∑ ℓ : Fin L, M.mu ℓ * ∑ i ∈ M.nestSet ℓ,
          M.choiceProb v i * InformationTheory.klFun (q i / M.choiceProb v i)) -
        ∑ ℓ : Fin L, (1 - M.mu ℓ) * (M.nestMass (M.choiceProb v) ℓ *
          InformationTheory.klFun (M.nestMass q ℓ / M.nestMass (M.choiceProb v) ℓ)) := by
  let p : EuclideanSpace ℝ (Fin n) := M.choiceProb v
  have hp_pos : ∀ i, 0 < p i := M.choiceProb_pos v
  have hp_mem : p ∈ probSimplex n := M.choiceProb_mem_probSimplex v
  have hp_nm_pos : ∀ ℓ : Fin L, 0 < M.nestMass p ℓ := fun ℓ ↦ by
    rw [NestedLogitModel.nestMass_apply, M.sum_nestSet_choiceProb v ℓ]
    exact Finset.softmax_pos Finset.univ_nonempty _ ℓ
  have hqv : ⟪q, v⟫ = (∑ ℓ : Fin L, M.mu ℓ * ∑ i ∈ M.nestSet ℓ, q i * Real.log (p i)) +
      (∑ ℓ : Fin L, (1 - M.mu ℓ) * M.nestMass q ℓ * Real.log (M.nestMass p ℓ)) +
      M.surplus v := by
    rw [PiLp.inner_apply, ← M.sum_nestSet_eq (fun i ↦ ⟪q i, v i⟫)]
    have hterm : ∑ ℓ : Fin L, ∑ i ∈ M.nestSet ℓ, ⟪q i, v i⟫ =
        ∑ ℓ : Fin L, ∑ i ∈ M.nestSet ℓ, (M.mu ℓ * (q i * Real.log (p i)) +
          (1 - M.mu ℓ) * (q i * Real.log (M.nestMass p ℓ)) + q i * M.surplus v) := by
      refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
      have hv := log_choiceProb_eq M v i
      change v i = _ at hv
      rw [M.mem_nestSet_iff.mp hi] at hv
      simp only [RCLike.inner_apply, conj_trivial]; rw [hv]; ring
    rw [hterm]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      ← NestedLogitModel.nestMass_apply, M.sum_nestMass hq, one_mul]
    congr 1; congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; ring
  have hkl_in : ∑ ℓ : Fin L, M.mu ℓ * ∑ i ∈ M.nestSet ℓ,
      p i * InformationTheory.klFun (q i / p i) =
      (∑ ℓ : Fin L, M.mu ℓ * ∑ i ∈ M.nestSet ℓ, q i * Real.log (q i)) -
        (∑ ℓ : Fin L, M.mu ℓ * ∑ i ∈ M.nestSet ℓ, q i * Real.log (p i)) +
        ∑ ℓ : Fin L, M.mu ℓ * (M.nestMass p ℓ - M.nestMass q ℓ) := by
    have hin (i : Fin n) : p i * InformationTheory.klFun (q i / p i) =
        (q i * Real.log (q i) - q i * Real.log (p i)) + (p i - q i) := by
      have hpi : p i ≠ 0 := (hp_pos i).ne'
      rw [InformationTheory.klFun_apply]
      by_cases hqi : q i = 0
      · simp [hqi]
      · rw [Real.log_div hqi hpi]; field_simp [hpi]; ring
    have hterm (ℓ : Fin L) : M.mu ℓ * ∑ i ∈ M.nestSet ℓ, p i * InformationTheory.klFun (q i / p i) =
        (M.mu ℓ * ∑ i ∈ M.nestSet ℓ, q i * Real.log (q i) -
          M.mu ℓ * ∑ i ∈ M.nestSet ℓ, q i * Real.log (p i)) +
          M.mu ℓ * (M.nestMass p ℓ - M.nestMass q ℓ) := by
      simp_rw [hin, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← NestedLogitModel.nestMass_apply]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hkl_out : ∑ ℓ : Fin L, (1 - M.mu ℓ) * (M.nestMass p ℓ *
      InformationTheory.klFun (M.nestMass q ℓ / M.nestMass p ℓ)) =
      (∑ ℓ : Fin L, (1 - M.mu ℓ) * M.nestMass q ℓ * Real.log (M.nestMass q ℓ)) -
        (∑ ℓ : Fin L, (1 - M.mu ℓ) * M.nestMass q ℓ * Real.log (M.nestMass p ℓ)) +
        ∑ ℓ : Fin L, (1 - M.mu ℓ) * (M.nestMass p ℓ - M.nestMass q ℓ) := by
    have hterm (ℓ : Fin L) : (1 - M.mu ℓ) *
        (M.nestMass p ℓ * InformationTheory.klFun (M.nestMass q ℓ / M.nestMass p ℓ)) =
        ((1 - M.mu ℓ) * M.nestMass q ℓ * Real.log (M.nestMass q ℓ) -
          (1 - M.mu ℓ) * M.nestMass q ℓ * Real.log (M.nestMass p ℓ)) +
          (1 - M.mu ℓ) * (M.nestMass p ℓ - M.nestMass q ℓ) := by
      have hP : M.nestMass p ℓ ≠ 0 := (hp_nm_pos ℓ).ne'
      rw [InformationTheory.klFun_apply]
      by_cases hQ : M.nestMass q ℓ = 0
      · have hQs : ∑ x ∈ M.nestSet ℓ, q x = 0 := hQ
        simp [hQs]
      · rw [Real.log_div hQ hP]; field_simp [hP]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hmass : (∑ ℓ : Fin L, M.mu ℓ * (M.nestMass p ℓ - M.nestMass q ℓ)) +
      ∑ ℓ : Fin L, (1 - M.mu ℓ) * (M.nestMass p ℓ - M.nestMass q ℓ) = 0 := by
    rw [← Finset.sum_add_distrib]
    have h0 : ∀ ℓ : Fin L, M.mu ℓ * (M.nestMass p ℓ - M.nestMass q ℓ) +
        (1 - M.mu ℓ) * (M.nestMass p ℓ - M.nestMass q ℓ) = M.nestMass p ℓ - M.nestMass q ℓ :=
      fun ℓ ↦ by ring
    simp_rw [h0, Finset.sum_sub_distrib, M.sum_nestMass hp_mem, M.sum_nestMass hq, sub_self]
  rw [hqv, hkl_in, hkl_out, NestedLogitModel.genEntropy_apply]
  simp_rw [← NestedLogitModel.nestMass_apply]
  linarith [hmass]

/-- **Pointwise Gibbs–Shannon / Fenchel–Young bound for nested logit**:
for every utility vector `v` and every simplex probability `q ∈ probSimplex n`,
$\langle q, v \rangle - E^\star(q) \le E(v)$, with equality at $q = \nabla E(v) = \mathbb{P}(v)$. -/
theorem NestedLogitModel.inner_sub_genEntropy_le_surplus [NeZero L]
    (v : EuclideanSpace ℝ (Fin n)) {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ probSimplex n) :
    ⟪q, v⟫ - M.genEntropy q ≤ M.surplus v := by
  rw [inner_sub_genEntropy_eq_surplus_sub_kl M v hq]
  have hp_pos : ∀ i, 0 < M.choiceProb v i := M.choiceProb_pos v
  have hp_nm_pos : ∀ ℓ : Fin L, 0 < M.nestMass (M.choiceProb v) ℓ := fun ℓ ↦ by
    rw [NestedLogitModel.nestMass_apply, M.sum_nestSet_choiceProb v ℓ]
    exact Finset.softmax_pos Finset.univ_nonempty _ ℓ
  have h1 : 0 ≤ ∑ ℓ : Fin L, M.mu ℓ * ∑ i ∈ M.nestSet ℓ,
      M.choiceProb v i * InformationTheory.klFun (q i / M.choiceProb v i) :=
    Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (M.mu_pos ℓ).le <| Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hp_pos i).le
        (InformationTheory.klFun_nonneg (div_nonneg ((mem_probSimplex_iff.1 hq).1 i) (hp_pos i).le))
  have h2 : 0 ≤ ∑ ℓ : Fin L, (1 - M.mu ℓ) * (M.nestMass (M.choiceProb v) ℓ *
      InformationTheory.klFun (M.nestMass q ℓ / M.nestMass (M.choiceProb v) ℓ)) :=
    Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (sub_nonneg.mpr (M.mu_le_one ℓ)) <|
      mul_nonneg (hp_nm_pos ℓ).le
        (InformationTheory.klFun_nonneg (div_nonneg (M.nestMass_nonneg hq ℓ) (hp_nm_pos ℓ).le))
  linarith

/-- Exact Fenchel–Young attainment at `q = M.choiceProb v`:
$\langle \mathbb{P}(v), v \rangle - E^\star(\mathbb{P}(v)) = E(v)$. -/
theorem NestedLogitModel.inner_choiceProb_sub_genEntropy_eq_surplus [NeZero L]
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪M.choiceProb v, v⟫ - M.genEntropy (M.choiceProb v) = M.surplus v := by
  rw [inner_sub_genEntropy_eq_surplus_sub_kl M v (M.choiceProb_mem_probSimplex v)]
  have hp_pos : ∀ i, 0 < M.choiceProb v i := M.choiceProb_pos v
  have hp_nm_pos : ∀ ℓ : Fin L, 0 < M.nestMass (M.choiceProb v) ℓ := fun ℓ ↦ by
    rw [NestedLogitModel.nestMass_apply, M.sum_nestSet_choiceProb v ℓ]
    exact Finset.softmax_pos Finset.univ_nonempty _ ℓ
  have h1 : ∑ ℓ : Fin L, M.mu ℓ * ∑ i ∈ M.nestSet ℓ,
      M.choiceProb v i * InformationTheory.klFun (M.choiceProb v i / M.choiceProb v i) = 0 :=
    Finset.sum_eq_zero fun ℓ _ ↦ mul_eq_zero_of_right _ <| Finset.sum_eq_zero fun i _ ↦ by
      rw [div_self (hp_pos i).ne']; simp [InformationTheory.klFun_apply]
  have h2 : ∑ ℓ : Fin L, (1 - M.mu ℓ) * (M.nestMass (M.choiceProb v) ℓ *
      InformationTheory.klFun (M.nestMass (M.choiceProb v) ℓ /
        M.nestMass (M.choiceProb v) ℓ)) = 0 :=
    Finset.sum_eq_zero fun ℓ _ ↦ by
      rw [div_self (hp_nm_pos ℓ).ne']; simp [InformationTheory.klFun_apply]
  rw [h1, h2, sub_zero, sub_zero]

/-- **Convex conjugate duality for nested logit surplus**:
$E(v) = \max_{q \in \triangle} \left(\langle q, v \rangle - E^\star(q)\right)$. -/
theorem NestedLogitModel.surplus_eq_isGreatest [NeZero L] (v : EuclideanSpace ℝ (Fin n)) :
    IsGreatest ((fun q : EuclideanSpace ℝ (Fin n) ↦ ⟪q, v⟫ - M.genEntropy q) '' probSimplex n)
      (M.surplus v) := by
  refine ⟨⟨M.choiceProb v, M.choiceProb_mem_probSimplex v,
    M.inner_choiceProb_sub_genEntropy_eq_surplus v⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact M.inner_sub_genEntropy_le_surplus v hq

/-- **Fenchel–Legendre conjugate of `E` on the simplex**:
$E^\star(q) = \sup_{v \in \mathbb{R}^n} (\langle q, v \rangle - E(v))$ for every $q \in \triangle$.
-/
theorem NestedLogitModel.genEntropy_eq_isLUB [NeZero L] {q : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ probSimplex n) :
    IsLUB (Set.range fun v : EuclideanSpace ℝ (Fin n) ↦ ⟪q, v⟫ - M.surplus v)
      (M.genEntropy q) := by
  refine ⟨by rintro _ ⟨v, rfl⟩; linarith [M.inner_sub_genEntropy_le_surplus v hq], fun u hu ↦ ?_⟩
  rw [mem_upperBounds] at hu
  by_contra hlt
  push Not at hlt
  have hn_pos : 0 < n := M.n_pos_of_l_pos (NeZero.pos L)
  have : NeZero n := ⟨hn_pos.ne'⟩
  let bary : EuclideanSpace ℝ (Fin n) := simplexBarycenter n
  have hbary_mem : bary ∈ probSimplex n := simplexBarycenter_mem_probSimplex
  let qMix : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (1 - t) • q + t • bary
  have hqMix_mem : ∀ t ∈ Set.Ioo (0 : ℝ) 1, qMix t ∈ probSimplex n := fun t ht ↦
    convex_probSimplex n hq hbary_mem (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  have hqMix_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i : Fin n, 0 < qMix t i := fun t ht i ↦ by
    have h1 : 0 ≤ (1 - t) * q i :=
      mul_nonneg (sub_nonneg.mpr ht.2.le) ((mem_probSimplex_iff.1 hq).1 i)
    have h2 : 0 < t * (n : ℝ)⁻¹ := mul_pos ht.1 (inv_pos.mpr (Nat.cast_pos.mpr hn_pos))
    simpa [qMix, bary, simplexBarycenter_apply] using add_pos_of_nonneg_of_pos h1 h2
  have hqMix_nm_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ ℓ : Fin L, 0 < M.nestMass (qMix t) ℓ :=
    fun t ht ℓ ↦ by
      obtain ⟨i₀, hi₀⟩ := M.nestSet_nonempty ℓ
      exact Finset.sum_pos' (fun i _ ↦ (hqMix_pos t ht i).le) ⟨i₀, hi₀, hqMix_pos t ht i₀⟩
  let vMix : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ WithLp.toLp 2 fun i : Fin n ↦
    M.mu (M.nest i) * Real.log (qMix t i) +
      (1 - M.mu (M.nest i)) * Real.log (M.nestMass (qMix t) (M.nest i))
  have hchoose : ∀ t ∈ Set.Ioo (0 : ℝ) 1, M.choiceProb (vMix t) = qMix t := fun t ht ↦ by
    ext i
    have hexp_j (k : Fin L) {j : Fin n} (hj : M.nest j = k) :
        Real.exp (vMix t j / M.mu k) =
          (M.nestMass (qMix t) k) ^ ((1 - M.mu k) / M.mu k) * qMix t j := by
      have hmu : M.mu k ≠ 0 := (M.mu_pos k).ne'
      have hvj : vMix t j / M.mu k =
          Real.log (qMix t j) + ((1 - M.mu k) / M.mu k) * Real.log (M.nestMass (qMix t) k) := by
        change (M.mu (M.nest j) * Real.log (qMix t j) +
          (1 - M.mu (M.nest j)) * Real.log (M.nestMass (qMix t) (M.nest j))) / M.mu k = _
        rw [hj]; field_simp [hmu]
      rw [hvj, Real.exp_add, Real.exp_log (hqMix_pos t ht j),
        Real.rpow_def_of_pos (hqMix_nm_pos t ht k), mul_comm (Real.log _), mul_comm (qMix t j)]
    have hnest_sum (k : Fin L) : ∑ j ∈ M.nestSet k, Real.exp (vMix t j / M.mu k) =
        M.nestMass (qMix t) k ^ (M.mu k)⁻¹ := by
      have hQpos := hqMix_nm_pos t ht k
      have hmu : M.mu k ≠ 0 := (M.mu_pos k).ne'
      rw [Finset.sum_congr rfl fun j hj ↦ hexp_j k (M.mem_nestSet_iff.mp hj), ← Finset.mul_sum,
        ← NestedLogitModel.nestMass_apply, ← Real.rpow_add_one hQpos.ne']
      congr 1; field_simp [hmu]; ring
    have hdenom : ∑ k : Fin L, (∑ j ∈ M.nestSet k, Real.exp (vMix t j / M.mu k)) ^ M.mu k = 1 := by
      have hterm (k : Fin L) :
          (∑ j ∈ M.nestSet k, Real.exp (vMix t j / M.mu k)) ^ M.mu k = M.nestMass (qMix t) k := by
        rw [hnest_sum k, ← Real.rpow_mul (hqMix_nm_pos t ht k).le,
          inv_mul_cancel₀ (M.mu_pos k).ne', Real.rpow_one]
      simp_rw [hterm]
      exact M.sum_nestMass (hqMix_mem t ht)
    have hQpos := hqMix_nm_pos t ht (M.nest i)
    have hmu : M.mu (M.nest i) ≠ 0 := (M.mu_pos (M.nest i)).ne'
    rw [NestedLogitModel.choiceProb_apply, hdenom, div_one, hnest_sum, hexp_j (M.nest i) rfl,
      ← Real.rpow_mul hQpos.le, mul_comm (M.nestMass (qMix t) (M.nest i) ^ _), mul_assoc,
      ← Real.rpow_add hQpos]
    have hexp0 : (1 - M.mu (M.nest i)) / M.mu (M.nest i) +
        (M.mu (M.nest i))⁻¹ * (M.mu (M.nest i) - 1) = 0 := by field_simp [hmu]; ring
    rw [hexp0, Real.rpow_zero, mul_one]
  have hcont : Continuous M.genEntropy := by
    unfold NestedLogitModel.genEntropy
    refine Continuous.add (continuous_finsetSum _ fun _ _ ↦ continuous_const.mul <|
      continuous_finsetSum _ fun i _ ↦
        Real.continuous_mul_log.comp (EuclideanSpace.proj i).continuous) ?_
    refine continuous_finsetSum _ fun ℓ _ ↦ ?_
    have hmul : (fun x : EuclideanSpace ℝ (Fin n) ↦
          (1 - M.mu ℓ) * (∑ i ∈ M.nestSet ℓ, x i) * Real.log (∑ i ∈ M.nestSet ℓ, x i)) =
        fun x ↦ (1 - M.mu ℓ) *
          ((∑ i ∈ M.nestSet ℓ, x i) * Real.log (∑ i ∈ M.nestSet ℓ, x i)) := by ext x; ring
    rw [hmul]
    exact continuous_const.mul (Real.continuous_mul_log.comp
      (continuous_finsetSum _ fun i _ ↦ (EuclideanSpace.proj i).continuous))
  have htend_val : Filter.Tendsto (fun t : ℝ ↦ M.genEntropy (qMix t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (M.genEntropy q)) :=
    (hcont.tendsto q).comp <| by
      have hc : Continuous qMix :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have h0 : qMix 0 = q := by simp [qMix]
      exact h0 ▸ hc.continuousWithinAt
  have hlower' : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (M.genEntropy (qMix t) - t * M.genEntropy bary) / (1 - t) ≤ u := fun t ht ↦ by
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hFY_t := M.inner_choiceProb_sub_genEntropy_eq_surplus (vMix t)
    rw [hchoose t ht] at hFY_t
    have hub_bary := M.inner_sub_genEntropy_le_surplus (vMix t) hbary_mem
    have hub_q : ⟪q, vMix t⟫ - M.surplus (vMix t) ≤ u := hu _ ⟨vMix t, rfl⟩
    have hqMix_in : ⟪qMix t, vMix t⟫ = (1 - t) * ⟪q, vMix t⟫ + t * ⟪bary, vMix t⟫ := by
      simp [qMix, inner_add_left, real_inner_smul_left]
    rw [div_le_iff₀ h1t]
    nlinarith [mul_le_mul_of_nonneg_left hub_q h1t.le, mul_le_mul_of_nonneg_left hub_bary ht.1.le]
  have htend_lhs :
      Filter.Tendsto (fun t : ℝ ↦ (M.genEntropy (qMix t) - t * M.genEntropy bary) / (1 - t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (M.genEntropy q)) := by
    have ht1 : Filter.Tendsto (fun t : ℝ ↦ M.genEntropy (qMix t) - t * M.genEntropy bary)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (M.genEntropy q - 0 * M.genEntropy bary)) :=
      htend_val.sub (Filter.Tendsto.mul continuousWithinAt_id tendsto_const_nhds)
    have ht2 : Filter.Tendsto (fun t : ℝ ↦ 1 - t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - 0)) :=
      (by fun_prop : Continuous fun t : ℝ ↦ 1 - t).continuousWithinAt
    convert ht1.div ht2 (by norm_num) using 1
    simp
  have hle_u : M.genEntropy q ≤ u := le_of_tendsto htend_lhs
    (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht; exact hlower' t ht)
  linarith

/-- Exact extended-real Fenchel conjugate of `M.surplus` on $\mathbb{R}^n$, showing
$\mathrm{dom}\,E^\star = \triangle$ and $E^\star(q) = E^\star_{\mathrm{gen}}(q)$ on $\triangle$.
-/
theorem NestedLogitModel.fenchelConjugate_surplus_eq [NeZero L]
    (q : EuclideanSpace ℝ (Fin n)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun v ↦ (M.surplus v : EReal)) q =
      @ite EReal (q ∈ probSimplex n) (Classical.propDecidable _)
        (M.genEntropy q : EReal) ⊤ := by
  let fc := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
    (fun v ↦ (M.surplus v : EReal)) q
  split_ifs with hq
  · have hle : fc ≤ (M.genEntropy q : EReal) :=
      TauCeti.fenchelConjugate_le (innerₗ (EuclideanSpace ℝ (Fin n))) fun v ↦ by
        rw [innerₗ_apply_apply, real_inner_comm, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith [M.inner_sub_genEntropy_le_surplus v hq]
    have hge : (M.genEntropy q : EReal) ≤ fc := by
      have hne_bot : fc ≠ ⊥ := TauCeti.fenchelConjugate_ne_bot
        (innerₗ (EuclideanSpace ℝ (Fin n))) (EReal.coe_ne_top (M.surplus 0)) q
      have heq : fc = (fc.toReal : EReal) :=
        (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hle) hne_bot).symm
      rw [heq, EReal.coe_le_coe_iff]
      refine (M.genEntropy_eq_isLUB hq).2 ?_
      rintro _ ⟨v, rfl⟩
      have hsub := TauCeti.sub_le_fenchelConjugate
        (innerₗ (EuclideanSpace ℝ (Fin n))) (fun w ↦ (M.surplus w : EReal)) v q
      change (⟪v, q⟫ : EReal) - (M.surplus v : EReal) ≤ fc at hsub
      rwa [real_inner_comm, ← EReal.coe_sub, heq, EReal.coe_le_coe_iff] at hsub
    exact le_antisymm hle hge
  · have hunbounded : ∀ R : ℝ, ∃ v : EuclideanSpace ℝ (Fin n), R < ⟪q, v⟫ - M.surplus v := by
      intro R
      let C₀ : ℝ := Real.log (∑ ℓ : Fin L, ((M.nestSet ℓ).card : ℝ) ^ M.mu ℓ)
      have hC_pos : 0 < ∑ ℓ : Fin L, ((M.nestSet ℓ).card : ℝ) ^ M.mu ℓ :=
        Finset.sum_pos (fun ℓ _ ↦ Real.rpow_pos_of_pos
          (Nat.cast_pos.mpr (M.nestSet_nonempty ℓ).card_pos) _) Finset.univ_nonempty
      rw [mem_probSimplex_iff, not_and_or] at hq
      rcases hq with hneg | hsum
      · push Not at hneg
        obtain ⟨i₀, hi₀⟩ := hneg
        let t : ℝ := max 0 ((R + C₀ + 1) / (-q i₀))
        have ht_nn : 0 ≤ t := le_max_left _ _
        refine ⟨(-t) • EuclideanSpace.single i₀ (1 : ℝ), ?_⟩
        have hsurp : M.surplus ((-t) • EuclideanSpace.single i₀ (1 : ℝ)) ≤ C₀ := by
          rw [M.surplus_def]
          refine Real.log_le_log (M.totalExpSum_pos _) (Finset.sum_le_sum fun ℓ _ ↦
            Real.rpow_le_rpow (M.nestExpSum_pos _ ℓ).le ?_ (M.mu_pos ℓ).le)
          have hle1 : ∑ i ∈ M.nestSet ℓ,
              Real.exp (((-t) • EuclideanSpace.single i₀ (1 : ℝ)) i / M.mu ℓ) ≤
              ∑ _i ∈ M.nestSet ℓ, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            refine Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg ?_ (M.mu_pos ℓ).le)
            simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
            split_ifs <;> linarith
          simpa using hle1
        have hinner : ⟪q, (-t) • EuclideanSpace.single i₀ (1 : ℝ)⟫ = t * (-q i₀) := by
          rw [real_inner_smul_right, EuclideanSpace.inner_single_right]; simp
        have h2 : R + C₀ + 1 ≤ t * (-q i₀) :=
          (div_le_iff₀ (neg_pos.mpr hi₀)).1 (le_max_right _ _)
        linarith
      · let ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
        let c : ℝ := (R + C₀ + 1) / ((∑ i : Fin n, q i) - 1)
        refine ⟨c • ones, ?_⟩
        have hsurp_eq : M.surplus (c • ones) = c + C₀ := by
          rw [M.surplus_def]
          have hterm : ∀ ℓ : Fin L,
              (∑ i ∈ M.nestSet ℓ, Real.exp ((c • ones) i / M.mu ℓ)) ^ M.mu ℓ =
                Real.exp c * ((M.nestSet ℓ).card : ℝ) ^ M.mu ℓ := fun ℓ ↦ by
            have hsum_ℓ : ∑ i ∈ M.nestSet ℓ, Real.exp ((c • ones) i / M.mu ℓ) =
                ((M.nestSet ℓ).card : ℝ) * Real.exp (c / M.mu ℓ) := by
              simp [ones, PiLp.smul_apply, smul_eq_mul, mul_comm]
            rw [hsum_ℓ, Real.mul_rpow (Nat.cast_nonneg _) (Real.exp_pos _).le,
              ← Real.exp_mul (c / M.mu ℓ) (M.mu ℓ), div_mul_cancel₀ _ (M.mu_pos ℓ).ne', mul_comm]
          simp_rw [hterm, ← Finset.mul_sum]
          rw [Real.log_mul (Real.exp_pos _).ne' hC_pos.ne', Real.log_exp]
        have hinner : ⟪q, c • ones⟫ = c * ∑ i : Fin n, q i := by
          rw [real_inner_smul_right, PiLp.inner_apply]; simp [ones]
        have hdiff : c * ((∑ i : Fin n, q i) - 1) = R + C₀ + 1 :=
          div_mul_cancel₀ _ (sub_ne_zero.mpr hsum)
        linarith
    cases hfc : fc with
    | bot =>
      exfalso
      exact TauCeti.fenchelConjugate_ne_bot (innerₗ (EuclideanSpace ℝ (Fin n)))
        (EReal.coe_ne_top (M.surplus 0)) q hfc
    | coe r =>
      exfalso
      obtain ⟨v, hv⟩ := hunbounded r
      have hsub := TauCeti.sub_le_fenchelConjugate
        (innerₗ (EuclideanSpace ℝ (Fin n))) (fun w ↦ (M.surplus w : EReal)) v q
      change (⟪v, q⟫ : EReal) - (M.surplus v : EReal) ≤ fc at hsub
      rw [hfc, real_inner_comm, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hsub
      linarith
    | top => exact hfc

/-- **Dual characterization of strong smoothness of `E` from strong convexity of `E^⋆`**:
for a nested logit model, `M.surplus` is strongly smooth with parameter `B = 1 / M.beta` with
respect to `linfNorm`, i.e., `l1Norm (gradient M.surplus v - gradient M.surplus w) ≤
(1 / M.beta) * linfNorm (v - w)`. -/
theorem NestedLogitModel.strongSmooth_surplus_linf [NeZero L] :
    IsStronglySmoothLinf (1 / M.beta) M.surplus := by
  rw [isStronglySmoothLinf_iff]
  refine ⟨div_nonneg zero_le_one M.beta_pos.le, M.differentiable_surplus, fun v w ↦ ?_⟩
  rw [M.gradient_surplus v, M.gradient_surplus w]
  let q := M.choiceProb v; let r := M.choiceProb w
  have hq : q ∈ probSimplex n := M.choiceProb_mem_probSimplex v
  have hr : r ∈ probSimplex n := M.choiceProb_mem_probSimplex w
  have hsc := (isStronglyConvexL1_iff.1 M.strongConvexOn_genEntropy).2.2
  have hbound : ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
      M.beta * (1 - lam) * l1Norm (q - r) ^ 2 ≤ l1Norm (q - r) * linfNorm (v - w) := by
    intro lam hlam
    have h0 : 0 ≤ lam := hlam.1.le; have h1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2.le
    have hm1 := convex_probSimplex n hq hr h1 h0 (sub_add_cancel 1 lam)
    have hm2 := convex_probSimplex n hq hr h0 h1 (by linarith)
    have hsc1 := hsc q hq r hr (1 - lam) lam h1 h0 (sub_add_cancel 1 lam)
    have hsc2 := hsc q hq r hr lam (1 - lam) h0 h1 (by linarith)
    have hfy1 : ⟪(1 - lam) • q + lam • r, v⟫ - M.genEntropy ((1 - lam) • q + lam • r) ≤
        ⟪q, v⟫ - M.genEntropy q :=
      (M.inner_sub_genEntropy_le_surplus v hm1).trans_eq
        (M.inner_choiceProb_sub_genEntropy_eq_surplus v).symm
    have hfy2 : ⟪lam • q + (1 - lam) • r, w⟫ - M.genEntropy (lam • q + (1 - lam) • r) ≤
        ⟪r, w⟫ - M.genEntropy r :=
      (M.inner_sub_genEntropy_le_surplus w hm2).trans_eq
        (M.inner_choiceProb_sub_genEntropy_eq_surplus w).symm
    have hi1 : ⟪(1 - lam) • q + lam • r, v⟫ - ⟪q, v⟫ = lam * ⟪r - q, v⟫ := by
      simp [inner_add_left, real_inner_smul_left, inner_sub_left]; ring
    have hi2 : ⟪lam • q + (1 - lam) • r, w⟫ - ⟪r, w⟫ = lam * ⟪q - r, w⟫ := by
      simp [inner_add_left, real_inner_smul_left, inner_sub_left]; ring
    have hdiff : ⟪q - r, v - w⟫ = -(⟪r - q, v⟫ + ⟪q - r, w⟫) := by
      rw [inner_sub_right, ← neg_sub r q, inner_neg_left]; ring
    have hmul : lam * (M.beta * (1 - lam) * l1Norm (q - r) ^ 2) ≤ lam * ⟪q - r, v - w⟫ := by
      rw [hdiff]; linarith
    exact (le_of_mul_le_mul_left hmul hlam.1).trans
      ((le_abs_self _).trans (abs_inner_le_l1Norm_mul_linfNorm (q - r) (v - w)))
  have hmain : M.beta * l1Norm (q - r) ^ 2 ≤ l1Norm (q - r) * linfNorm (v - w) := by
    have htend : Filter.Tendsto (fun lam : ℝ ↦ M.beta * (1 - lam) * l1Norm (q - r) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (M.beta * (1 - 0) * l1Norm (q - r) ^ 2)) :=
      (by fun_prop : Continuous _).continuousWithinAt
    simpa using le_of_tendsto htend
      (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with lam hlam; exact hbound lam hlam)
  by_cases hqr0 : l1Norm (q - r) = 0
  · rw [hqr0]; exact mul_nonneg (div_nonneg zero_le_one M.beta_pos.le) (linfNorm_nonneg _)
  · have hqr_pos : 0 < l1Norm (q - r) := lt_of_le_of_ne (l1Norm_nonneg _) (Ne.symm hqr0)
    have hcancel : M.beta * l1Norm (q - r) ≤ linfNorm (v - w) := by nlinarith
    rw [one_div, inv_mul_eq_div, le_div_iff₀ M.beta_pos]; linarith

/-- Euclidean strong smoothness of `M.surplus` (used in Section 3 for $TER$):
$\|\nabla E(v) - \nabla E(w)\|_2 \le (1 / \beta) \|v - w\|_2$. -/
theorem NestedLogitModel.norm_gradient_surplus_sub_le [NeZero L]
    (v w : EuclideanSpace ℝ (Fin n)) :
    ‖gradient M.surplus v - gradient M.surplus w‖ ≤ (1 / M.beta) * ‖v - w‖ := by
  have hlinf := (isStronglySmoothLinf_iff.1 M.strongSmooth_surplus_linf).2.2 v w
  calc
    ‖gradient M.surplus v - gradient M.surplus w‖ ≤
        l1Norm (gradient M.surplus v - gradient M.surplus w) :=
      norm_le_l1Norm _
    _ ≤ (1 / M.beta) * linfNorm (v - w) := hlinf
    _ ≤ (1 / M.beta) * ‖v - w‖ :=
      mul_le_mul_of_nonneg_left (linfNorm_le_norm (v - w)) (div_nonneg zero_le_one M.beta_pos.le)

/-- Convexity of `M.surplus` on `Set.univ` (from its representation as the pointwise maximum of
affine functionals `v ↦ ⟪q, v⟫ - M.genEntropy q` over `q ∈ probSimplex n`). -/
theorem NestedLogitModel.convexOn_surplus [NeZero L] :
    ConvexOn ℝ Set.univ M.surplus := by
  refine ⟨convex_univ, fun v _ w _ a b ha hb hab ↦ ?_⟩
  have heq := M.inner_choiceProb_sub_genEntropy_eq_surplus (a • v + b • w)
  let q := M.choiceProb (a • v + b • w)
  have hq : q ∈ probSimplex n := M.choiceProb_mem_probSimplex _
  have h1 : ⟪q, v⟫ - M.genEntropy q ≤ M.surplus v := M.inner_sub_genEntropy_le_surplus v hq
  have h2 : ⟪q, w⟫ - M.genEntropy q ≤ M.surplus w := M.inner_sub_genEntropy_le_surplus w hq
  have hcomb : ⟪q, a • v + b • w⟫ = a * ⟪q, v⟫ + b * ⟪q, w⟫ := by
    simp only [inner_add_right, real_inner_smul_right]
  have ha_le := mul_le_mul_of_nonneg_left h1 ha
  have hb_le := mul_le_mul_of_nonneg_left h2 hb
  simp only [smul_eq_mul]
  linarith [show a * M.genEntropy q + b * M.genEntropy q = M.genEntropy q by
    rw [← add_mul, hab, one_mul]]

end ConjugateDualityAndSmoothness

section ExactModulusAndSharpness

variable {n L : ℕ} (M : NestedLogitModel n L)

/-- Effective nest scale parameter $\tilde\mu_\ell$: equals $1$ when nest $N_\ell$ is a
singleton (`card = 1`), and $\mu_\ell$ otherwise. -/
def NestedLogitModel.effMu (ℓ : Fin L) : ℝ :=
  if (M.nestSet ℓ).card = 1 then 1 else M.mu ℓ

/-- Definitional unfolding of `NestedLogitModel.effMu`. -/
theorem NestedLogitModel.effMu_def (ℓ : Fin L) :
    M.effMu ℓ = if (M.nestSet ℓ).card = 1 then 1 else M.mu ℓ := rfl

/-- Evaluation formula for `NestedLogitModel.effMu`. -/
@[simp, grind =]
theorem NestedLogitModel.effMu_apply (ℓ : Fin L) :
    M.effMu ℓ = if (M.nestSet ℓ).card = 1 then 1 else M.mu ℓ := rfl

private lemma effMu_pos (ℓ : Fin L) : 0 < M.effMu ℓ := by
  rw [NestedLogitModel.effMu_apply]; split_ifs <;> [exact zero_lt_one; exact M.mu_pos ℓ]

private lemma effMu_le_one (ℓ : Fin L) : M.effMu ℓ ≤ 1 := by
  rw [NestedLogitModel.effMu_apply]; split_ifs <;> [exact le_rfl; exact M.mu_le_one ℓ]

private lemma mu_le_effMu (ℓ : Fin L) : M.mu ℓ ≤ M.effMu ℓ := by
  rw [NestedLogitModel.effMu_apply]; split_ifs <;> [exact M.mu_le_one ℓ; exact le_rfl]

/-- Exact modulus of $\|\cdot\|_1$-strong convexity of $E^\star$, equal to
$\min_{1 \le \ell \le L} \tilde\mu_\ell$ (returning `1` if `L = 0`). -/
def NestedLogitModel.exactModulus : ℝ :=
  if hL : 0 < L then Finset.univ.inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ M.effMu else 1

/-- Definitional unfolding of `NestedLogitModel.exactModulus`. -/
theorem NestedLogitModel.exactModulus_def :
    M.exactModulus =
      if hL : 0 < L then Finset.univ.inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ M.effMu else 1 := rfl

private lemma exactModulus_eq_inf' [NeZero L] :
    M.exactModulus = Finset.univ.inf' Finset.univ_nonempty M.effMu := by
  have hL : 0 < L := NeZero.pos L
  simp only [NestedLogitModel.exactModulus_def, hL, dite_true]

/-- Positivity `0 < M.exactModulus`. -/
theorem NestedLogitModel.exactModulus_pos : 0 < M.exactModulus := by
  by_cases hL : 0 < L
  · have : NeZero L := ⟨hL.ne'⟩
    rw [exactModulus_eq_inf' M]
    exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun ℓ _ ↦ effMu_pos M ℓ
  · simp [NestedLogitModel.exactModulus_def, hL]

private lemma exactModulus_le_effMu (ℓ : Fin L) : M.exactModulus ≤ M.effMu ℓ := by
  have : NeZero L := ⟨(Fin.pos ℓ).ne'⟩
  rw [exactModulus_eq_inf' M]
  exact Finset.inf'_le M.effMu (Finset.mem_univ ℓ)

/-- Lower bound `M.beta ≤ M.exactModulus`. -/
theorem NestedLogitModel.beta_le_exactModulus : M.beta ≤ M.exactModulus := by
  by_cases hL : 0 < L
  · have : NeZero L := ⟨hL.ne'⟩
    rw [exactModulus_eq_inf' M, Finset.le_inf'_iff]
    exact fun ℓ _ ↦ (M.beta_le_mu ℓ).trans (mu_le_effMu M ℓ)
  · simp [NestedLogitModel.beta, NestedLogitModel.exactModulus_def, hL]

/-- Upper bound `M.exactModulus ≤ 1`. -/
theorem NestedLogitModel.exactModulus_le_one : M.exactModulus ≤ 1 := by
  by_cases hL : 0 < L
  · exact (exactModulus_le_effMu M ⟨0, hL⟩).trans (effMu_le_one M ⟨0, hL⟩)
  · simp [NestedLogitModel.exactModulus_def, hL]

private def effModel : NestedLogitModel n L where
  nest := M.nest
  mu := M.effMu
  nest_surjective := M.nest_surjective
  mu_pos := effMu_pos M
  mu_le_one := effMu_le_one M

private lemma effModel_beta : (effModel M).beta = M.exactModulus := rfl

private lemma effModel_genEntropy : (effModel M).genEntropy = M.genEntropy := by
  ext q; simp only [NestedLogitModel.genEntropy_apply]
  have hnest : ∀ ℓ : Fin L, (effModel M).nestSet ℓ = M.nestSet ℓ := fun _ ↦ rfl
  simp_rw [hnest, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  change M.effMu ℓ * ∑ i ∈ M.nestSet ℓ, q i * Real.log (q i) +
      (1 - M.effMu ℓ) * (∑ i ∈ M.nestSet ℓ, q i) * Real.log (∑ i ∈ M.nestSet ℓ, q i) =
    M.mu ℓ * ∑ i ∈ M.nestSet ℓ, q i * Real.log (q i) +
      (1 - M.mu ℓ) * (∑ i ∈ M.nestSet ℓ, q i) * Real.log (∑ i ∈ M.nestSet ℓ, q i)
  rw [NestedLogitModel.effMu_apply]; split_ifs with hcard
  · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
    simp_rw [hi₀, Finset.sum_singleton]; ring
  · rfl

private lemma effModel_surplus : (effModel M).surplus = M.surplus := by
  ext v; simp only [NestedLogitModel.surplus_def]; congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  change (∑ i ∈ M.nestSet ℓ, Real.exp (v i / M.effMu ℓ)) ^ M.effMu ℓ =
    (∑ i ∈ M.nestSet ℓ, Real.exp (v i / M.mu ℓ)) ^ M.mu ℓ
  rw [NestedLogitModel.effMu_apply]; split_ifs with hcard
  · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
    rw [hi₀, Finset.sum_singleton, Finset.sum_singleton, div_one, Real.rpow_one,
      ← Real.exp_mul, div_mul_cancel₀ _ (M.mu_pos ℓ).ne']
  · rfl

/-- Exact $\|\cdot\|_1$-strong convexity of $E^\star$ with parameter `M.exactModulus`. -/
theorem NestedLogitModel.strongConvexOn_exactModulus_genEntropy :
    IsStronglyConvexL1 (probSimplex n) M.exactModulus M.genEntropy := by
  rw [← effModel_beta M, ← effModel_genEntropy M]; exact (effModel M).strongConvexOn_genEntropy

/-- Exact $\|\cdot\|_\infty$-strong smoothness of $E$ with parameter `1 / M.exactModulus`. -/
theorem NestedLogitModel.strongSmooth_exactModulus_surplus_linf [NeZero L] :
    IsStronglySmoothLinf (1 / M.exactModulus) M.surplus := by
  rw [← effModel_beta M, ← effModel_surplus M]; exact (effModel M).strongSmooth_surplus_linf

private lemma exists_delta_neg_entropy_quad {c beta' : ℝ} (hcb : c < beta') :
    ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      c * ((1 / 2 + δ) * Real.log (1 / 2 + δ) + (1 / 2 - δ) * Real.log (1 / 2 - δ)) -
        c * Real.log (1 / 2) - 2 * beta' * δ ^ 2 < 0 := by
  let φ' : ℝ → ℝ := fun s ↦ c * (Real.log (1 / 2 + s) - Real.log (1 / 2 - s)) - 4 * beta' * s
  let φ : ℝ → ℝ := fun t ↦
    c * ((1 / 2 + t) * Real.log (1 / 2 + t) + (1 / 2 - t) * Real.log (1 / 2 - t)) -
      c * Real.log (1 / 2) - 2 * beta' * t ^ 2
  have hφ0 : φ 0 = 0 := by simp [φ]; ring
  have hφ_deriv : ∀ t ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hd1 : HasDerivAt (fun s ↦ (1 / 2 + s) * Real.log (1 / 2 + s))
        (Real.log (1 / 2 + t) + 1) t := by
      have hc := (Real.hasDerivAt_mul_log (by linarith [ht.1] : 1 / 2 + t ≠ 0)).comp t
        ((hasDerivAt_id t).const_add (1 / 2 : ℝ))
      exact (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by ring)
    have hd2 : HasDerivAt (fun s ↦ (1 / 2 - s) * Real.log (1 / 2 - s))
        (-(Real.log (1 / 2 - t) + 1)) t := by
      have hc := (Real.hasDerivAt_mul_log (by linarith [ht.2] : 1 / 2 - t ≠ 0)).comp t
        ((hasDerivAt_id t).const_sub (1 / 2 : ℝ))
      exact (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by ring)
    have hd3 : HasDerivAt (fun s ↦ 2 * beta' * s ^ 2) (4 * beta' * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (2 * beta') using 1; ring
    exact ((((hd1.add hd2).const_mul c).sub_const (c * Real.log (1 / 2))).sub hd3).congr_deriv
      (by simp only [φ']; ring)
  have hφ_deriv2 : HasDerivAt φ' (4 * c - 4 * beta') 0 := by
    have h1 : HasDerivAt (fun s ↦ Real.log (1 / 2 + s)) 2 0 := by
      have hc := (Real.hasDerivAt_log (by norm_num : (1 / 2 + (0 : ℝ)) ≠ 0)).comp 0
        ((hasDerivAt_id (0 : ℝ)).const_add (1 / 2 : ℝ))
      exact (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by norm_num)
    have h2 : HasDerivAt (fun s ↦ Real.log (1 / 2 - s)) (-2) 0 := by
      have hc := (Real.hasDerivAt_log (by norm_num : (1 / 2 - (0 : ℝ)) ≠ 0)).comp 0
        ((hasDerivAt_id (0 : ℝ)).const_sub (1 / 2 : ℝ))
      exact (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by norm_num)
    have h3 : HasDerivAt (fun s ↦ 4 * beta' * s) (4 * beta') 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (4 * beta')
    exact (((h1.sub h2).const_mul c).sub h3).congr_deriv (by ring)
  have hev : ∀ᶠ s in nhdsWithin 0 ({0}ᶜ), (φ' s - φ' 0) / s < 0 :=
    ((hasDerivAt_iff_tendsto_slope.mp hφ_deriv2).congr fun s ↦ by
      simp [slope_def_field]).eventually (Iio_mem_nhds (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r₀, hr₀, hball⟩ := hev
  let δ : ℝ := min (r₀ / 2) (1 / 4)
  have hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨lt_min (half_pos hr₀) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope φ φ' hδ.1
    (fun s hs ↦ (hφ_deriv s ⟨by linarith [hs.1], by linarith [hs.2, hδ.2]⟩).continuousAt
      |>.continuousWithinAt)
    (fun s hs ↦ hφ_deriv s ⟨by linarith [hs.1], by linarith [hs.2, hδ.2]⟩)
  have hratio := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]
    exact lt_trans hξ.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀))) hξ.1.ne'
  rw [show φ' 0 = 0 by simp [φ'], sub_zero] at hratio
  have hcf : φ' ξ < 0 := by
    have := mul_neg_of_neg_of_pos hratio hξ.1; rwa [div_mul_cancel₀ _ hξ.1.ne'] at this
  rw [hmv, hφ0, sub_zero, sub_zero] at hcf
  have hφ_neg : φ δ < 0 := by
    have := mul_neg_of_neg_of_pos hcf hδ.1; rwa [div_mul_cancel₀ _ hδ.1.ne'] at this
  exact ⟨δ, hδ, hφ_neg⟩

/-- For any nested logit model with at least two alternatives (`2 ≤ n`), `M.exactModulus` is the
exact modulus of $\|\cdot\|_1$-strong convexity of `M.genEntropy` on `probSimplex n`. -/
theorem NestedLogitModel.isModulusOfStrongConvexityL1_genEntropy (hn : 2 ≤ n) :
    IsModulusOfStrongConvexityL1 (probSimplex n) M.exactModulus M.genEntropy := by
  rw [isModulusOfStrongConvexityL1_iff]
  refine ⟨M.strongConvexOn_exactModulus_genEntropy, fun beta' hsc ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hL : 0 < L := M.l_pos_of_n_pos (by omega)
  have : NeZero L := ⟨hL.ne'⟩
  obtain ⟨ℓ₀, _, hℓ₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty M.effMu
  have hexact_eq : M.exactModulus = M.effMu ℓ₀ := by rw [exactModulus_eq_inf' M]; exact hℓ₀
  have hex_pair : ∃ i₀ i₁ : Fin n, i₀ ≠ i₁ ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        (∀ j, j ≠ i₀ → j ≠ i₁ → x j = 0) → x i₀ + x i₁ = 1 →
        M.genEntropy x = M.exactModulus * (x i₀ * Real.log (x i₀) + x i₁ * Real.log (x i₁)) := by
    by_cases hcard : 2 ≤ (M.nestSet ℓ₀).card
    · obtain ⟨i₀, hi₀, i₁, hi₁, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (M.nestSet ℓ₀).card)
      have hmu_eq : M.mu ℓ₀ = M.exactModulus := by
        rw [hexact_eq, NestedLogitModel.effMu_apply]; split_ifs with hc <;> [omega; rfl]
      refine ⟨i₀, i₁, hne, fun x hsupp hsum1 ↦ ?_⟩
      rw [NestedLogitModel.genEntropy_apply, ← hmu_eq]
      have hzero : ∀ ℓ ≠ ℓ₀, ∀ j ∈ M.nestSet ℓ, x j = 0 := fun ℓ hℓ j hj ↦
        hsupp j (fun h ↦ hℓ (M.mem_nestSet_iff.mp hj ▸ h ▸ M.mem_nestSet_iff.mp hi₀))
          (fun h ↦ hℓ (M.mem_nestSet_iff.mp hj ▸ h ▸ M.mem_nestSet_iff.mp hi₁))
      have hs1 : ∑ ℓ : Fin L, M.mu ℓ * ∑ j ∈ M.nestSet ℓ, x j * Real.log (x j) =
          M.mu ℓ₀ * (x i₀ * Real.log (x i₀) + x i₁ * Real.log (x i₁)) := by
        rw [Finset.sum_eq_single ℓ₀ (fun ℓ _ hℓ ↦ by
          rw [Finset.sum_eq_zero fun j hj ↦ by simp [hzero ℓ hℓ j hj], mul_zero])
          (fun h ↦ absurd (Finset.mem_univ ℓ₀) h)]
        congr 1; exact Finset.sum_eq_add i₀ i₁ hne (fun j _ hj ↦ by simp [hsupp j hj.1 hj.2])
          (fun h ↦ absurd hi₀ h) (fun h ↦ absurd hi₁ h)
      have hs2 : ∑ ℓ : Fin L, (1 - M.mu ℓ) * (∑ j ∈ M.nestSet ℓ, x j) *
          Real.log (∑ j ∈ M.nestSet ℓ, x j) = 0 := Finset.sum_eq_zero fun ℓ _ ↦ by
        by_cases hℓ : ℓ = ℓ₀
        · have h1 : ∑ j ∈ M.nestSet ℓ, x j = 1 := by
            rw [hℓ, Finset.sum_eq_add i₀ i₁ hne (fun j _ hj ↦ hsupp j hj.1 hj.2)
              (fun h ↦ absurd hi₀ h) (fun h ↦ absurd hi₁ h)]
            exact hsum1
          rw [h1, Real.log_one, mul_zero]
        · rw [Finset.sum_eq_zero fun j hj ↦ hzero ℓ hℓ j hj, mul_zero, zero_mul]
      rw [hs1, hs2, add_zero]
    · have hcard1 : (M.nestSet ℓ₀).card = 1 := by
        have := (M.nestSet_nonempty ℓ₀).card_pos; omega
      have hex1 : M.exactModulus = 1 := by
        rw [hexact_eq, NestedLogitModel.effMu_apply]; split_ifs; rfl
      have hall1 : ∀ ℓ : Fin L, M.effMu ℓ = 1 := fun ℓ ↦
        le_antisymm (effMu_le_one M ℓ) (hex1 ▸ exactModulus_le_effMu M ℓ)
      let a₀ : Fin n := ⟨0, by omega⟩; let a₁ : Fin n := ⟨1, by omega⟩
      have ha_ne : a₀ ≠ a₁ := by simp [a₀, a₁, Fin.ext_iff]
      refine ⟨a₀, a₁, ha_ne, fun x hsupp _ ↦ ?_⟩
      rw [← effModel_genEntropy M, NestedLogitModel.genEntropy_apply, hex1, one_mul]
      have hs1 : ∑ ℓ : Fin L, (effModel M).mu ℓ *
          ∑ j ∈ (effModel M).nestSet ℓ, x j * Real.log (x j) =
          ∑ j : Fin n, x j * Real.log (x j) := by
        have hterm : ∀ ℓ : Fin L, (effModel M).mu ℓ *
            ∑ j ∈ (effModel M).nestSet ℓ, x j * Real.log (x j) =
            ∑ j ∈ M.nestSet ℓ, x j * Real.log (x j) := fun ℓ ↦ by
          change M.effMu ℓ * ∑ j ∈ M.nestSet ℓ, x j * Real.log (x j) = _
          rw [hall1 ℓ, one_mul]
        simp_rw [hterm, M.sum_nestSet_eq]
      have hs2 : ∑ ℓ : Fin L, (1 - (effModel M).mu ℓ) *
          (∑ j ∈ (effModel M).nestSet ℓ, x j) * Real.log (∑ j ∈ (effModel M).nestSet ℓ, x j) = 0 :=
        Finset.sum_eq_zero fun ℓ _ ↦ by
          change (1 - M.effMu ℓ) * _ * _ = 0; rw [hall1 ℓ, sub_self, zero_mul, zero_mul]
      rw [hs1, hs2, add_zero]
      exact Finset.sum_eq_add a₀ a₁ ha_ne (fun j _ hj ↦ by simp [hsupp j hj.1 hj.2])
        (fun h ↦ absurd (Finset.mem_univ a₀) h) (fun h ↦ absurd (Finset.mem_univ a₁) h)
  obtain ⟨i₀, i₁, hne, hEnt⟩ := hex_pair
  obtain ⟨δ, hδ, hφ_neg⟩ := exists_delta_neg_entropy_quad hlt
  let pair (a b : ℝ) : EuclideanSpace ℝ (Fin n) :=
    a • EuclideanSpace.single i₀ (1 : ℝ) + b • EuclideanSpace.single i₁ (1 : ℝ)
  have hpair_apply (a b : ℝ) (j : Fin n) :
      pair a b j = (if j = i₀ then a else 0) + (if j = i₁ then b else 0) := by
    simp only [pair, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
      PiLp.single_apply]
    split_ifs <;> ring
  have hpair_mem {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      pair a b ∈ probSimplex n := mem_probSimplex_iff.2 ⟨fun j ↦ by
    rw [hpair_apply]; split_ifs <;> linarith, by
    simpa [hpair_apply, Finset.sum_add_distrib] using hab⟩
  have hpair_ent {a b : ℝ} (hab : a + b = 1) :
      M.genEntropy (pair a b) = M.exactModulus * (a * Real.log a + b * Real.log b) := by
    have ha0 : pair a b i₀ = a := by simp [hpair_apply, hne]
    have hb1 : pair a b i₁ = b := by simp [hpair_apply, hne.symm]
    rw [hEnt _ (fun j hj0 hj1 ↦ by simp [hpair_apply, hj0, hj1]) (by linarith [ha0, hb1]),
      ha0, hb1]
  let q := pair (1 / 2 + δ) (1 / 2 - δ)
  let r := pair (1 / 2 - δ) (1 / 2 + δ)
  have hmid : (1 / 2 : ℝ) • q + (1 / 2 : ℝ) • r = pair (1 / 2) (1 / 2) := by
    ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q, r, hpair_apply]
    split_ifs <;> ring
  have hl1 : l1Norm (q - r) = 4 * δ := by
    rw [l1Norm_def, Finset.sum_eq_add i₀ i₁ hne
      (fun j _ hj ↦ by simp [PiLp.sub_apply, q, r, hpair_apply, hj.1, hj.2])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hq0 : q i₀ = 1 / 2 + δ := by simp [q, hpair_apply, hne]
    have hq1 : q i₁ = 1 / 2 - δ := by simp [q, hpair_apply, hne.symm]
    have hr0 : r i₀ = 1 / 2 - δ := by simp [r, hpair_apply, hne]
    have hr1 : r i₁ = 1 / 2 + δ := by simp [r, hpair_apply, hne.symm]
    rw [PiLp.sub_apply, PiLp.sub_apply, hq0, hr0, hq1, hr1,
      show (1 / 2 + δ) - (1 / 2 - δ) = 2 * δ by ring,
      show (1 / 2 - δ) - (1 / 2 + δ) = -(2 * δ) by ring, abs_neg, abs_of_pos (by linarith [hδ.1])]
    ring
  have hsc_apply := (isStronglyConvexL1_iff.1 hsc).2.2 q
    (hpair_mem (by linarith [hδ.1]) (by linarith [hδ.2]) (by ring)) r
    (hpair_mem (by linarith [hδ.2]) (by linarith [hδ.1]) (by ring))
    (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [hmid, hpair_ent (by ring), hpair_ent (by ring), hpair_ent (by ring), hl1] at hsc_apply
  linarith

/-- For any nested logit model with at least two alternatives (`2 ≤ n`), `1 / M.exactModulus` is
the exact modulus of $\|\cdot\|_\infty$-strong smoothness of `M.surplus`. -/
theorem NestedLogitModel.isModulusOfSmoothnessLinf_surplus (hn : 2 ≤ n) :
    IsModulusOfSmoothnessLinf (1 / M.exactModulus) M.surplus := by
  have hL : 0 < L := M.l_pos_of_n_pos (by omega)
  have : NeZero L := ⟨hL.ne'⟩
  have hex_pos : 0 < M.exactModulus := M.exactModulus_pos
  rw [isModulusOfSmoothnessLinf_iff]
  refine ⟨M.strongSmooth_exactModulus_surplus_linf, fun B' hB' ↦ ?_⟩
  have hsc_inv : ∀ L_sm : ℝ, 0 < L_sm → TauCeti.IsSmoothWrt Set.univ linfNorm L_sm M.surplus →
      1 / M.exactModulus ≤ L_sm := fun L_sm hL_sm hsm ↦ by
    have hsc_wrt := TauCeti.isStronglyConvexWrt_fenchelConjugate_of_isSmoothWrt (g := M.genEntropy)
      (convex_probSimplex n) isDualNormPair_l1Norm_linfNorm hL_sm hsm
      fun q hq ↦ by rw [M.fenchelConjugate_surplus_eq q]; simp only [hq, ↓reduceIte]
    have hsc1 : IsStronglyConvexL1 (probSimplex n) (1 / L_sm) M.genEntropy := by
      rw [isStronglyConvexL1_def]; exact ⟨one_div_pos.mpr hL_sm, hsc_wrt⟩
    have hle := (isModulusOfStrongConvexityL1_iff.1
      (M.isModulusOfStrongConvexityL1_genEntropy hn)).2 (1 / L_sm) hsc1
    rw [one_div, inv_le_comm₀ hL_sm hex_pos] at hle
    simpa only [one_div] using hle
  rcases (isStronglySmoothLinf_iff.1 hB').1.eq_or_lt with rfl | hB'_pos
  · have hex1_pos : 0 < M.exactModulus + 1 := by linarith
    have hbad := hsc_inv (1 / (M.exactModulus + 1)) (by positivity)
      (hB'.isSmoothWrt.mono_modulus (by positivity))
    rw [one_div, one_div] at hbad; rw [inv_le_inv₀ hex_pos hex1_pos] at hbad; linarith
  · exact hsc_inv B' hB'_pos hB'.isSmoothWrt

private lemma beta_eq_exactModulus_iff [NeZero L] :
    M.beta = M.exactModulus ↔
      M.beta = 1 ∨ ∃ ℓ : Fin L, M.mu ℓ = M.beta ∧ 2 ≤ (M.nestSet ℓ).card := by
  constructor
  · intro h
    by_cases hb1 : M.beta = 1
    · exact Or.inl hb1
    · right
      have hblt : M.beta < 1 := lt_of_le_of_ne M.beta_le_one hb1
      obtain ⟨ℓ, _, hℓ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty M.effMu
      have heff : M.effMu ℓ = M.beta := by rw [← hℓ, ← exactModulus_eq_inf' M, ← h]
      rw [NestedLogitModel.effMu_apply] at heff
      split_ifs at heff with hcard
      · linarith
      · exact ⟨ℓ, heff, by have := (M.nestSet_nonempty ℓ).card_pos; omega⟩
  · rintro (hb1 | ⟨ℓ, hmu, hcard⟩)
    · exact le_antisymm M.beta_le_exactModulus (hb1 ▸ M.exactModulus_le_one)
    · refine le_antisymm M.beta_le_exactModulus ?_
      calc
        M.exactModulus ≤ M.effMu ℓ := exactModulus_le_effMu M ℓ
        _ = M.mu ℓ := by rw [NestedLogitModel.effMu_apply]; split_ifs <;> [omega; rfl]
        _ = M.beta := hmu

/-- Characterization of when $\beta = \min_\ell \mu_\ell$ is the exact modulus of
$\|\cdot\|_1$-strong convexity of `M.genEntropy` on `probSimplex n` (`2 ≤ n`). -/
theorem NestedLogitModel.isModulusOfStrongConvexityL1_beta_iff (hn : 2 ≤ n) :
    IsModulusOfStrongConvexityL1 (probSimplex n) M.beta M.genEntropy ↔
      M.beta = 1 ∨ ∃ ℓ : Fin L, M.mu ℓ = M.beta ∧ 2 ≤ (M.nestSet ℓ).card := by
  have : NeZero L := ⟨(M.l_pos_of_n_pos (by omega)).ne'⟩
  rw [← beta_eq_exactModulus_iff M]
  refine ⟨fun h ↦ le_antisymm M.beta_le_exactModulus ((isModulusOfStrongConvexityL1_iff.1 h).2
    M.exactModulus M.strongConvexOn_exactModulus_genEntropy), fun h ↦ ?_⟩
  rw [h]; exact M.isModulusOfStrongConvexityL1_genEntropy hn

/-- Characterization of when `1 / M.beta` is the exact modulus of $\|\cdot\|_\infty$-strong
smoothness of `M.surplus` (`2 ≤ n`). -/
theorem NestedLogitModel.isModulusOfSmoothnessLinf_inv_beta_iff (hn : 2 ≤ n) :
    IsModulusOfSmoothnessLinf (1 / M.beta) M.surplus ↔
      M.beta = 1 ∨ ∃ ℓ : Fin L, M.mu ℓ = M.beta ∧ 2 ≤ (M.nestSet ℓ).card := by
  have : NeZero L := ⟨(M.l_pos_of_n_pos (by omega)).ne'⟩
  rw [← beta_eq_exactModulus_iff M]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; exact M.isModulusOfSmoothnessLinf_surplus hn⟩
  have h1 := (isModulusOfSmoothnessLinf_iff.1 h).2
    (1 / M.exactModulus) M.strongSmooth_exactModulus_surplus_linf
  rw [one_div, one_div, inv_le_inv₀ M.beta_pos M.exactModulus_pos] at h1
  exact le_antisymm M.beta_le_exactModulus h1

end ExactModulusAndSharpness

section WitnessAndSharpness

/-- Concrete non-degenerate 3-alternative, 2-nest nested logit model witness: nest `0 = {0, 1}` with
$\mu_0 = 1/2$ and nest `1 = {2}` with $\mu_1 = 1$, so $\beta = 1/2$ and smoothness modulus
$B = 2$. -/
def NestedLogitModel.canonicalTwoNest : NestedLogitModel 3 2 where
  nest := fun i ↦ if i.val < 2 then 0 else 1
  mu := fun ℓ ↦ if ℓ = 0 then (1 / 2 : ℝ) else 1
  nest_surjective := by
    intro ℓ; fin_cases ℓ
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
  mu_pos := fun ℓ ↦ by fin_cases ℓ <;> norm_num
  mu_le_one := fun ℓ ↦ by fin_cases ℓ <;> norm_num

/-- On `NestedLogitModel.canonicalTwoNest`, $\beta = 1/2$, $E^\star$ is $(1/2)$-strongly convex in
`l1Norm`, and $E$ is $2$-strongly smooth in `linfNorm`, while `E^\star` fails $\beta'$-strong
convexity in `l1Norm` for every $\beta' > 1/2$ (establishing exact moduli `1 / 2` and `2`). -/
theorem NestedLogitModel.canonicalTwoNest_sharpness :
    let M := NestedLogitModel.canonicalTwoNest
    M.beta = 1 / 2 ∧
      IsStronglyConvexL1 (probSimplex 3) (1 / 2) M.genEntropy ∧
      IsStronglySmoothLinf 2 M.surplus ∧
      (∀ beta' > (1 / 2 : ℝ), ¬ IsStronglyConvexL1 (probSimplex 3) beta' M.genEntropy) ∧
      IsModulusOfStrongConvexityL1 (probSimplex 3) (1 / 2) M.genEntropy ∧
      IsModulusOfSmoothnessLinf 2 M.surplus := by
  intro M
  have hbeta : M.beta = 1 / 2 := by
    rw [M.beta_eq_inf']
    refine le_antisymm (Finset.inf'_le M.mu (Finset.mem_univ (0 : Fin 2))) ?_
    rw [Finset.le_inf'_iff]; intro ℓ _; fin_cases ℓ <;> norm_num [M,
      NestedLogitModel.canonicalTwoNest]
  have hcard0 : (M.nestSet 0).card = 2 := by decide
  have hcard1 : (M.nestSet 1).card = 1 := by decide
  have hexact : M.exactModulus = 1 / 2 := by
    rw [exactModulus_eq_inf' M]
    refine le_antisymm ?_ ?_
    · refine (Finset.inf'_le M.effMu (Finset.mem_univ (0 : Fin 2))).trans_eq ?_
      rw [NestedLogitModel.effMu_apply, hcard0]
      norm_num [M, NestedLogitModel.canonicalTwoNest]
    · rw [Finset.le_inf'_iff]; intro ℓ _
      fin_cases ℓ <;> dsimp
      · rw [hcard0]; norm_num [M, NestedLogitModel.canonicalTwoNest]
      · rw [hcard1]; norm_num
  have hmod_sc : IsModulusOfStrongConvexityL1 (probSimplex 3) (1 / 2) M.genEntropy := by
    simpa only [hexact] using M.isModulusOfStrongConvexityL1_genEntropy (by decide : 2 ≤ 3)
  have hmod_sm : IsModulusOfSmoothnessLinf 2 M.surplus := by
    have h := M.isModulusOfSmoothnessLinf_surplus (by decide : 2 ≤ 3)
    rwa [hexact, one_div_one_div] at h
  refine ⟨hbeta, (isModulusOfStrongConvexityL1_iff.1 hmod_sc).1,
    (isModulusOfSmoothnessLinf_iff.1 hmod_sm).1, ?_, hmod_sc, hmod_sm⟩
  intro beta' hbeta' hsc
  exact absurd ((isModulusOfStrongConvexityL1_iff.1 hmod_sc).2 beta' hsc) (not_le.mpr hbeta')

/-- Comparison bound for the generalized nested logit smoothness estimator (`main.tex` line 305):
$\hat M = 2 B - 1 < 2 B$. -/
theorem gnl_estimator_lt_two_mul_bound {B : ℝ} (hB : 0 < B) : 2 * B - 1 < 2 * B := by
  have : 0 < 2 * B := mul_pos two_pos hB
  linarith

end WitnessAndSharpness

end Papers.arxiv_2101_04486

end

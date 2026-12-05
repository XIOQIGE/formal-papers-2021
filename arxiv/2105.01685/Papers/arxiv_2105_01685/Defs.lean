module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Morris, Lukas J. Fiderer, Ben
   Lang, Daniel Goldwater, "Witnessing Bell violations through probabilistic negativity",
   arXiv:2105.01685 (v1), https://arxiv.org/abs/2105.01685, DOI:
   https://doi.org/10.1103/PhysRevA.105.032202. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Convex.Basic

/-!
# Foundations for Quasiprobabilistic Bell Inequalities and Negativity Witnesses

Core definitions and basic algebraic properties for bipartite Bell experiments with binary
outcomes, quasiprobability distributions, negativity witnesses, chained Bell scores, and
quasiprobabilistic local hidden-variable correlation decompositions.

## Main declarations

* `Papers.arxiv_2105_01685.spinVal`, `Papers.arxiv_2105_01685.boolEquivSpinSet`: binary
  measurement outcomes $\{-1, +1\}$ indexed by `Bool` and their bijection onto
  `{y : ℝ // y = -1 ∨ y = 1}`.
* `Papers.arxiv_2105_01685.IsCondProbDist`, `Papers.arxiv_2105_01685.IsQuasiprobability`,
  `Papers.arxiv_2105_01685.ProductDomain`, `Papers.arxiv_2105_01685.quasiprobabilitySet`,
  `Papers.arxiv_2105_01685.probabilitySet`: conditional probability tables
  $P(y_A, y_B \mid x_A, x_B)$, quasiprobability distributions $\tilde{\mathcal{P}}$ on finite
  sample spaces and finite Cartesian products $\Lambda_1 \times \dots \times \Lambda_N$
  ($\Lambda_i \subset \mathbb{R}$), convexity of $\tilde{\mathcal{P}}$ and $\mathcal{P}$, and
  strict inclusion $\mathcal{P} \subset \tilde{\mathcal{P}}$.
* `Papers.arxiv_2105_01685.IsNegativityWitness`,
  `Papers.arxiv_2105_01685.IsFaithfulNegativityWitness`: negativity witnesses vanishing on
  $\mathcal{P}$ and faithful witnesses strictly positive on $\tilde{\mathcal{P}} \setminus
  \mathcal{P}$.
* `Papers.arxiv_2105_01685.bellCorrelation`, `Papers.arxiv_2105_01685.chshExpr`,
  `Papers.arxiv_2105_01685.chshScore`, `Papers.arxiv_2105_01685.ObeysBellInequality`,
  `Papers.arxiv_2105_01685.chainedBellScore`: bipartite correlations $E(x_A, x_B)$, CHSH
  scores, Bell inequality predicate, and $n$-setting chained Bell scores.
* `Papers.arxiv_2105_01685.quasiHVProb`, `Papers.arxiv_2105_01685.localExpectation`,
  `Papers.arxiv_2105_01685.bellCorrelation_quasiHVProb`, `Papers.arxiv_2105_01685.diagQuasiHV`:
  quasiprobabilistic hidden-variable correlation tables, $\lambda$-local expectation values
  $\langle k \rangle_{\lambda_k}^{x_k}$, correlation factorization, and shared-hidden-variable
  diagonal embedding.

## Source correspondence

Corresponds to Sections 2 and 3 of Benjamin Morris, Lukas J. Fiderer, Ben Lang, and Daniel
Goldwater, *Witnessing Bell violations through probabilistic negativity* (`arXiv:2105.01685v1`),
verified under standard Lean axioms:
* Section 2: Definition 1 (``, `\eqref{equ:all_bell}`).
* Section 3: Definition 2 (``), Definition 3 (``),
  and Equations `\eqref{eq:quasi_hidden}`, `\eqref{eq:local_exp}`, `\eqref{eq:correlation}`.
* Appendix B & C: chained score decomposition (`\eqref{eq:CHSH_break_N}`, ``,
  ``).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_01685

open ProbabilityTheory
open scoped BigOperators

/-! ### Binary Outcomes $\{-1, +1\}$ -/

/-- Spin outcome map sending `false ↦ -1` and `true ↦ 1` for binary measurement outcomes
$y_k \in \{-1, +1\}$. -/
def spinVal (b : Bool) : ℝ := if b then 1 else -1

/-- Definitional unfolding of `spinVal`. -/
lemma spinVal_def (b : Bool) : spinVal b = if b then 1 else -1 := by rfl

@[simp]
lemma spinVal_true : spinVal true = 1 := by rfl

@[simp]
lemma spinVal_false : spinVal false = -1 := by rfl

@[simp]
lemma spinVal_sq (b : Bool) : spinVal b ^ 2 = 1 := by
  cases b <;> simp [spinVal]

@[simp]
lemma spinVal_mul_self (b : Bool) : spinVal b * spinVal b = 1 := by
  cases b <;> simp [spinVal]

@[simp]
lemma abs_spinVal (b : Bool) : |spinVal b| = 1 := by
  cases b <;> simp [spinVal]

lemma neg_one_le_spinVal (b : Bool) : -1 ≤ spinVal b := by
  cases b <;> norm_num [spinVal]

lemma spinVal_le_one (b : Bool) : spinVal b ≤ 1 := by
  cases b <;> norm_num [spinVal]

lemma abs_spinVal_le_one (b : Bool) : |spinVal b| ≤ 1 := by
  simp

/-- Canonical equivalence between `Bool` and the two-point outcome set
$\{-1, +1\} \subset \mathbb{R}$. -/
noncomputable def boolEquivSpinSet : Bool ≃ {y : ℝ // y = -1 ∨ y = 1} where
  toFun b := ⟨spinVal b, by cases b <;> simp [spinVal]⟩
  invFun y := decide (y.1 = 1)
  left_inv b := by
    cases b
    · simp [spinVal]
      norm_num
    · simp [spinVal]
  right_inv y := by
    ext
    rcases y with ⟨r, rfl | rfl⟩
    · simp [spinVal]
      norm_num
    · simp [spinVal]

@[simp]
lemma boolEquivSpinSet_apply (b : Bool) :
    (boolEquivSpinSet b : ℝ) = spinVal b := by rfl

@[simp]
lemma boolEquivSpinSet_symm_apply (y : {y : ℝ // y = -1 ∨ y = 1}) :
    boolEquivSpinSet.symm y = decide (y.1 = 1) := by rfl

/-! ### Conditional Probability and Quasiprobability Distributions -/

/-- Weighted averages of bounded observables ($\lvert f(\omega) \rvert \le 1$) against a finite
probability distribution lie in $[-1, 1]$. -/
lemma abs_sum_mul_le_one_of_isProbDist {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : IsProbDist p) {f : Ω → ℝ} (hf : ∀ ω, |f ω| ≤ 1) :
    |∑ ω, f ω * p ω| ≤ 1 := by
  calc |∑ ω, f ω * p ω|
      ≤ ∑ ω, |f ω * p ω| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ω, |f ω| * p ω := by
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hp.nonneg ω)]
    _ ≤ ∑ ω, 1 * p ω := by
        refine Finset.sum_le_sum fun ω _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (hf ω) (hp.nonneg ω)
    _ = 1 := by simp [hp.sum_eq_one]

/-- A bipartite conditional probability distribution $P(y_A, y_B \mid x_A, x_B)$ assigns a finite
probability distribution over $(y_A, y_B)$ to every pair of measurement settings $(x_A, x_B)$. -/
def IsCondProbDist {XA XB YA YB : Type*} [Fintype YA] [Fintype YB]
    (P : XA → XB → YA → YB → ℝ) : Prop :=
  ∀ xA xB, IsProbDist (fun y : YA × YB ↦ P xA xB y.1 y.2)

/-- Definitional unfolding of `IsCondProbDist`. -/
lemma isCondProbDist_def {XA XB YA YB : Type*} [Fintype YA] [Fintype YB]
    (P : XA → XB → YA → YB → ℝ) :
    IsCondProbDist P = ∀ xA xB, IsProbDist (fun y : YA × YB ↦ P xA xB y.1 y.2) := by rfl

/-- Entrywise nonnegativity and unit-normalization characterization of `IsCondProbDist`. -/
@[grind =]
lemma isCondProbDist_iff {XA XB YA YB : Type*} [Fintype YA] [Fintype YB]
    (P : XA → XB → YA → YB → ℝ) :
    IsCondProbDist P ↔
      (∀ xA xB yA yB, 0 ≤ P xA xB yA yB) ∧
        ∀ xA xB, ∑ yA : YA, ∑ yB : YB, P xA xB yA yB = 1 := by
  simp only [IsCondProbDist, isProbDist_iff, Prod.forall, Fintype.sum_prod_type, forall_and]

lemma IsCondProbDist.nonneg {XA XB YA YB : Type*} [Fintype YA] [Fintype YB]
    {P : XA → XB → YA → YB → ℝ} (hP : IsCondProbDist P)
    (xA : XA) (xB : XB) (yA : YA) (yB : YB) : 0 ≤ P xA xB yA yB :=
  (hP xA xB).nonneg (yA, yB)

lemma IsCondProbDist.le_one {XA XB YA YB : Type*} [Fintype YA] [Fintype YB]
    {P : XA → XB → YA → YB → ℝ} (hP : IsCondProbDist P)
    (xA : XA) (xB : XB) (yA : YA) (yB : YB) : P xA xB yA yB ≤ 1 :=
  (hP xA xB).le_one (yA, yB)

lemma IsCondProbDist.mem_Icc {XA XB YA YB : Type*} [Fintype YA] [Fintype YB]
    {P : XA → XB → YA → YB → ℝ} (hP : IsCondProbDist P)
    (xA : XA) (xB : XB) (yA : YA) (yB : YB) : P xA xB yA yB ∈ Set.Icc 0 1 :=
  ⟨hP.nonneg xA xB yA yB, hP.le_one xA xB yA yB⟩

lemma IsCondProbDist.sum_eq_one {XA XB YA YB : Type*} [Fintype YA] [Fintype YB]
    {P : XA → XB → YA → YB → ℝ} (hP : IsCondProbDist P) (xA : XA) (xB : XB) :
    ∑ yA : YA, ∑ yB : YB, P xA xB yA yB = 1 := by
  simpa [Fintype.sum_prod_type] using (hP xA xB).sum_eq_one

/-- A quasiprobability distribution $\tilde{P}_\Lambda : \Omega \to \mathbb{R}$ on a finite sample
space is a real-valued function normalized to unit total sum
$\sum_{\omega} \tilde{P}_\Lambda(\omega) = 1$, without restricting its values to be nonnegative. -/
def IsQuasiprobability {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) : Prop :=
  ∑ ω, p ω = 1

/-- Definitional unfolding of `IsQuasiprobability`. -/
lemma isQuasiprobability_def {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) :
    IsQuasiprobability p = (∑ ω, p ω = 1) := by rfl

/-- Unit-sum characterization of `IsQuasiprobability`. -/
@[grind =]
lemma isQuasiprobability_iff {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) :
    IsQuasiprobability p ↔ ∑ ω, p ω = 1 := by rfl

lemma IsQuasiprobability.sum_eq_one {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : IsQuasiprobability p) : ∑ ω, p ω = 1 :=
  hp

lemma isQuasiprobability_of_isProbDist {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : IsProbDist p) : IsQuasiprobability p :=
  hp.sum_eq_one

/-- Finite Cartesian product $\Lambda_1 \times \dots \times \Lambda_N$ of finite subsets
$\Lambda_i \subset \mathbb{R}$ ($\lvert \Lambda_i \rvert < \infty$), representing the finite
product domain of a multipartite hidden-variable quasiprobability distribution
$\tilde{P}_\Lambda : \Lambda_1 \times \dots \times \Lambda_N \to \mathbb{R}$. -/
abbrev ProductDomain {N : ℕ} (Λ : Fin N → Finset ℝ) : Type :=
  ∀ i : Fin N, ↥(Λ i)

/-- Normalization of a quasiprobability distribution over the finite product domain
$\Lambda_1 \times \dots \times \Lambda_N$. -/
lemma isQuasiprobability_productDomain_iff {N : ℕ} (Λ : Fin N → Finset ℝ)
    (p : ProductDomain Λ → ℝ) :
    IsQuasiprobability p ↔ ∑ l : ProductDomain Λ, p l = 1 := by rfl

/-- The set $\tilde{\mathcal{P}}$ of all quasiprobability distributions on $\Omega$. -/
def quasiprobabilitySet (Ω : Type*) [Fintype Ω] : Set (Ω → ℝ) :=
  {p | IsQuasiprobability p}

/-- Definitional unfolding of `quasiprobabilitySet`. -/
lemma quasiprobabilitySet_def (Ω : Type*) [Fintype Ω] :
    quasiprobabilitySet Ω = {p | IsQuasiprobability p} := by rfl

@[simp]
lemma mem_quasiprobabilitySet_iff {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} :
    p ∈ quasiprobabilitySet Ω ↔ IsQuasiprobability p := by rfl

/-- The set $\mathcal{P}$ of all nonnegative probability distributions on $\Omega$. -/
def probabilitySet (Ω : Type*) [Fintype Ω] : Set (Ω → ℝ) :=
  {p | IsProbDist p}

/-- Definitional unfolding of `probabilitySet`. -/
lemma probabilitySet_def (Ω : Type*) [Fintype Ω] :
    probabilitySet Ω = {p | IsProbDist p} := by rfl

@[simp]
lemma mem_probabilitySet_iff {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} :
    p ∈ probabilitySet Ω ↔ IsProbDist p := by rfl

/-- The set $\tilde{\mathcal{P}}$ of quasiprobability distributions is convex. -/
theorem convex_quasiprobabilitySet (Ω : Type*) [Fintype Ω] :
    Convex ℝ (quasiprobabilitySet Ω) := by
  intro p hp q hq a b _ _ hab
  simp only [mem_quasiprobabilitySet_iff, isQuasiprobability_iff] at hp hq ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hp, hq, mul_one, hab]

/-- The set $\mathcal{P}$ of nonnegative probability distributions is convex. -/
theorem convex_probabilitySet (Ω : Type*) [Fintype Ω] :
    Convex ℝ (probabilitySet Ω) := by
  intro p hp q hq a b ha hb hab
  rw [mem_probabilitySet_iff, isProbDist_iff] at hp hq ⊢
  refine ⟨fun ω ↦ add_nonneg (mul_nonneg ha (hp.1 ω)) (mul_nonneg hb (hq.1 ω)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hp.2, hq.2, mul_one, hab]

/-- Every probability distribution is a quasiprobability distribution:
$\mathcal{P} \subseteq \tilde{\mathcal{P}}$. -/
theorem probabilitySet_subset_quasiprobabilitySet (Ω : Type*) [Fintype Ω] :
    probabilitySet Ω ⊆ quasiprobabilitySet Ω :=
  fun _ hp ↦ isQuasiprobability_of_isProbDist hp

/-- Whenever $\lvert \Omega \rvert \ge 2$, $\mathcal{P}$ is a strict subset of
$\tilde{\mathcal{P}}$: $\mathcal{P} \subsetneq \tilde{\mathcal{P}}$. -/
theorem probabilitySet_ssubset_quasiprobabilitySet {Ω : Type*} [Fintype Ω]
    (hΩ : 2 ≤ Fintype.card Ω) :
    probabilitySet Ω ⊂ quasiprobabilitySet Ω := by
  classical
  refine ssubset_iff_subset_ne.mpr ⟨probabilitySet_subset_quasiprobabilitySet Ω, ?_⟩
  have hnt : Nontrivial Ω := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨ω₁, ω₂, hne⟩ := exists_pair_ne Ω
  let p : Ω → ℝ := fun ω ↦ if ω = ω₁ then 2 else if ω = ω₂ then -1 else 0
  have hp_quasi : p ∈ quasiprobabilitySet Ω := by
    rw [mem_quasiprobabilitySet_iff, isQuasiprobability_iff]
    have hmem₂ : ω₂ ∈ Finset.univ.erase ω₁ :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ ω₂⟩
    have hrest : ∑ ω ∈ (Finset.univ.erase ω₁).erase ω₂, p ω = 0 := by
      refine Finset.sum_eq_zero fun ω hω ↦ ?_
      have h1 : ω ≠ ω₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hω).2).1
      have h2 : ω ≠ ω₂ := (Finset.mem_erase.mp hω).1
      simp [p, h1, h2]
    rw [← Finset.add_sum_erase _ p (Finset.mem_univ ω₁),
      ← Finset.add_sum_erase _ p hmem₂, hrest]
    simp [p, hne.symm]
    norm_num
  have hp_not_prob : p ∉ probabilitySet Ω := by
    rw [mem_probabilitySet_iff]
    intro hp
    have hneg : 0 ≤ p ω₂ := hp.nonneg ω₂
    simp [p, hne.symm] at hneg
    linarith
  intro heq
  exact hp_not_prob (heq ▸ hp_quasi)

/-! ### Negativity Witnesses -/

/-- A functional $\mathcal{N} : (\Omega \to \mathbb{R}) \to \mathbb{R}$ is a negativity witness if
$\mathcal{N}(P) = 0$ for every nonnegative probability distribution $P \in \mathcal{P}$. -/
def IsNegativityWitness {Ω : Type*} [Fintype Ω] (N : (Ω → ℝ) → ℝ) : Prop :=
  ∀ p, IsProbDist p → N p = 0

/-- Definitional unfolding of `IsNegativityWitness`. -/
lemma isNegativityWitness_def {Ω : Type*} [Fintype Ω] (N : (Ω → ℝ) → ℝ) :
    IsNegativityWitness N = ∀ p, IsProbDist p → N p = 0 := by rfl

/-- Characterization of `IsNegativityWitness`. -/
@[grind =]
lemma isNegativityWitness_iff {Ω : Type*} [Fintype Ω] (N : (Ω → ℝ) → ℝ) :
    IsNegativityWitness N ↔ ∀ p, IsProbDist p → N p = 0 := by rfl

/-- A negativity witness $\mathcal{N}$ faithfully detects negativity if $\mathcal{N}(P) = 0$ for
all $P \in \mathcal{P}$ and $\mathcal{N}(P) > 0$ for every strictly quasiprobabilistic distribution
$P \in \tilde{\mathcal{P}} \setminus \mathcal{P}$. -/
def IsFaithfulNegativityWitness {Ω : Type*} [Fintype Ω] (N : (Ω → ℝ) → ℝ) : Prop :=
  IsNegativityWitness N ∧ ∀ p, IsQuasiprobability p → ¬ IsProbDist p → 0 < N p

/-- Definitional unfolding of `IsFaithfulNegativityWitness`. -/
lemma isFaithfulNegativityWitness_def {Ω : Type*} [Fintype Ω] (N : (Ω → ℝ) → ℝ) :
    IsFaithfulNegativityWitness N =
      (IsNegativityWitness N ∧ ∀ p, IsQuasiprobability p → ¬ IsProbDist p → 0 < N p) := by rfl

/-- Characterization of `IsFaithfulNegativityWitness`. -/
@[grind =]
lemma isFaithfulNegativityWitness_iff {Ω : Type*} [Fintype Ω] (N : (Ω → ℝ) → ℝ) :
    IsFaithfulNegativityWitness N ↔
      IsNegativityWitness N ∧ ∀ p, IsQuasiprobability p → ¬ IsProbDist p → 0 < N p := by rfl

/-- Set-theoretic formulation of `IsFaithfulNegativityWitness` on $\mathcal{P}$ and
$\tilde{\mathcal{P}} \setminus \mathcal{P}$. -/
lemma isFaithfulNegativityWitness_iff_sdiff {Ω : Type*} [Fintype Ω] (N : (Ω → ℝ) → ℝ) :
    IsFaithfulNegativityWitness N ↔
      (∀ p ∈ probabilitySet Ω, N p = 0) ∧
        ∀ p ∈ quasiprobabilitySet Ω \ probabilitySet Ω, 0 < N p := by
  simp [isFaithfulNegativityWitness_iff, isNegativityWitness_iff]

/-! ### Bell Correlations, CHSH Score, and $n$-Setting Chained Score -/

/-- Bipartite correlation function $E(x_A, x_B) = \sum_{y_A, y_B} y_A y_B P(y_A, y_B \mid x_A, x_B)$
for binary outcomes $y_A, y_B \in \{-1, +1\}$. -/
def bellCorrelation {XA XB : Type*} (P : XA → XB → Bool → Bool → ℝ)
    (xA : XA) (xB : XB) : ℝ :=
  ∑ yA : Bool, ∑ yB : Bool, spinVal yA * spinVal yB * P xA xB yA yB

/-- Definitional unfolding of `bellCorrelation`. -/
lemma bellCorrelation_def {XA XB : Type*} (P : XA → XB → Bool → Bool → ℝ)
    (xA : XA) (xB : XB) :
    bellCorrelation P xA xB =
      ∑ yA : Bool, ∑ yB : Bool, spinVal yA * spinVal yB * P xA xB yA yB := by rfl

/-- Explicit four-outcome expansion of $E(x_A, x_B)$. -/
lemma bellCorrelation_eq {XA XB : Type*} (P : XA → XB → Bool → Bool → ℝ)
    (xA : XA) (xB : XB) :
    bellCorrelation P xA xB =
      P xA xB true true - P xA xB true false - P xA xB false true + P xA xB false false := by
  simp [bellCorrelation]
  ring

/-- Every valid conditional probability distribution has correlations bounded by $1$ in magnitude.
-/
lemma abs_bellCorrelation_le_one {XA XB : Type*} {P : XA → XB → Bool → Bool → ℝ}
    (hP : IsCondProbDist P) (xA : XA) (xB : XB) :
    |bellCorrelation P xA xB| ≤ 1 := by
  rw [bellCorrelation_def]
  have hsum :
      (∑ yA : Bool, ∑ yB : Bool, spinVal yA * spinVal yB * P xA xB yA yB) =
        ∑ y : Bool × Bool, (spinVal y.1 * spinVal y.2) * P xA xB y.1 y.2 :=
    (Fintype.sum_prod_type
      (fun y : Bool × Bool ↦ spinVal y.1 * spinVal y.2 * P xA xB y.1 y.2)).symm
  rw [hsum]
  refine abs_sum_mul_le_one_of_isProbDist (hP xA xB) fun y ↦ ?_
  rw [abs_mul, abs_spinVal, abs_spinVal, mul_one]

/-- Four-setting CHSH correlation combination
$E(a_0, b_0) - E(a_0, b_1) + E(a_1, b_0) + E(a_1, b_1)$. -/
def chshExpr {XA XB : Type*} (E : XA → XB → ℝ) (a₀ a₁ : XA) (b₀ b₁ : XB) : ℝ :=
  E a₀ b₀ - E a₀ b₁ + E a₁ b₀ + E a₁ b₁

/-- Definitional unfolding of `chshExpr`. -/
lemma chshExpr_def {XA XB : Type*} (E : XA → XB → ℝ) (a₀ a₁ : XA) (b₀ b₁ : XB) :
    chshExpr E a₀ a₁ b₀ b₁ = E a₀ b₀ - E a₀ b₁ + E a₁ b₀ + E a₁ b₁ := by rfl

/-- Standard two-setting CHSH combination
$E(0_A, 0_B) - E(0_A, 1_B) + E(1_A, 0_B) + E(1_A, 1_B)$. -/
def chshScore (E : Fin 2 → Fin 2 → ℝ) : ℝ :=
  chshExpr E 0 1 0 1

/-- Expressing `chshScore` via `chshExpr`. -/
lemma chshScore_eq_chshExpr (E : Fin 2 → Fin 2 → ℝ) :
    chshScore E = chshExpr E 0 1 0 1 := by rfl

/-- Definitional unfolding of `chshScore`. -/
lemma chshScore_def (E : Fin 2 → Fin 2 → ℝ) :
    chshScore E = E 0 0 - E 0 1 + E 1 0 + E 1 1 := by rfl

/-- Bell inequality predicate with positive bound $X \in \mathbb{R}^+$:
$\lvert E(0_A, 0_B) - E(0_A, 1_B) + E(1_A, 0_B) + E(1_A, 1_B) \rvert \le X$ with $X > 0$. -/
def ObeysBellInequality (P : Fin 2 → Fin 2 → Bool → Bool → ℝ) (X : ℝ) : Prop :=
  0 < X ∧ |chshScore (bellCorrelation P)| ≤ X

/-- Definitional unfolding of `ObeysBellInequality`. -/
lemma obeysBellInequality_def (P : Fin 2 → Fin 2 → Bool → Bool → ℝ) (X : ℝ) :
    ObeysBellInequality P X = (0 < X ∧ |chshScore (bellCorrelation P)| ≤ X) := by rfl

/-- Characterization of `ObeysBellInequality`. -/
@[grind =]
lemma obeysBellInequality_iff (P : Fin 2 → Fin 2 → Bool → Bool → ℝ) (X : ℝ) :
    ObeysBellInequality P X ↔ 0 < X ∧ |chshScore (bellCorrelation P)| ≤ X := by rfl

/-- $n$-setting chained Bell combination
$\sum_{i=0}^{n-1} E(i_A, i_B) + \sum_{i=1}^{n-1} E(i_A, (i-1)_B) - E(0_A, (n-1)_B)$ for $n \ge 1$.
-/
def chainedBellScore (n : ℕ) (E : Fin n → Fin n → ℝ) : ℝ :=
  if hn : 0 < n then
    (∑ i : Fin n, E i i) +
      (∑ i : Fin (n - 1), E ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩) -
      E ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  else 0

/-- Definitional unfolding of `chainedBellScore` for $n \ge 1$. -/
lemma chainedBellScore_def {n : ℕ} (hn : 0 < n) (E : Fin n → Fin n → ℝ) :
    chainedBellScore n E =
      (∑ i : Fin n, E i i) +
        (∑ i : Fin (n - 1), E ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩) -
        E ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  simp only [chainedBellScore, hn, ↓reduceDIte]

/-- For $n = 2$, the chained Bell score equals the standard CHSH score. -/
theorem chainedBellScore_two (E : Fin 2 → Fin 2 → ℝ) :
    chainedBellScore 2 E = chshScore E := by
  rw [chainedBellScore_def (by decide), chshScore_def]
  simp [Fin.sum_univ_two]
  ring

/-- Recursive decomposition of the $(k + 1)$-setting chained Bell score into the $k$-setting
chained Bell score on the first $k$ settings plus a four-setting CHSH expression on
$(0_A, k_A)$ and $((k-1)_B, k_B)$. -/
theorem chainedBellScore_succ {k : ℕ} (hk : 1 ≤ k) (E : Fin (k + 1) → Fin (k + 1) → ℝ) :
    chainedBellScore (k + 1) E =
      chainedBellScore k (fun i j ↦ E i.castSucc j.castSucc) +
        chshExpr E ⟨0, by omega⟩ ⟨k, by omega⟩ ⟨k - 1, by omega⟩ ⟨k, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hk0 : 0 < m + 1 := by omega
  have hk1 : 0 < m + 1 + 1 := by omega
  rw [chainedBellScore_def hk1, chainedBellScore_def hk0, chshExpr_def]
  have h1 : (∑ i : Fin (m + 1 + 1), E i i) =
      (∑ i : Fin (m + 1), E i.castSucc i.castSucc) + E ⟨m + 1, by omega⟩ ⟨m + 1, by omega⟩ :=
    Fin.sum_univ_castSucc _
  have h2 : (∑ i : Fin (m + 1), E ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩) =
      (∑ i : Fin m, E ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩) +
        E ⟨m + 1, by omega⟩ ⟨m, by omega⟩ :=
    Fin.sum_univ_castSucc _
  have hsum :
      (∑ i : Fin m,
        E (Fin.castSucc ⟨i.1 + 1, by omega⟩) (Fin.castSucc ⟨i.1, by omega⟩)) =
        ∑ i : Fin m, E ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ :=
    Finset.sum_congr rfl fun _ _ ↦ rfl
  have h0 : (Fin.castSucc (⟨0, hk0⟩ : Fin (m + 1))) = ⟨0, by omega⟩ := rfl
  have hm : (Fin.castSucc (⟨m, Nat.sub_lt hk0 Nat.one_pos⟩ : Fin (m + 1))) =
      ⟨m, by omega⟩ := rfl
  dsimp at *
  rw [h1, h2, hsum, h0, hm]
  ring

/-! ### Quasiprobabilistic Hidden-Variable Models and Local Expectations -/

private lemma sum_prod_factor {YA YB Λ : Type*} [Fintype YA] [Fintype YB] [Fintype Λ]
    (f : Λ → YA → ℝ) (g : Λ → YB → ℝ) (w : Λ → ℝ) :
    (∑ yA : YA, ∑ yB : YB, ∑ l : Λ, f l yA * g l yB * w l) =
      ∑ l : Λ, (∑ yA : YA, f l yA) * (∑ yB : YB, g l yB) * w l := by
  have h1 :
      (∑ yA : YA, ∑ yB : YB, ∑ l : Λ, f l yA * g l yB * w l) =
        ∑ yA : YA, ∑ l : Λ, ∑ yB : YB, f l yA * g l yB * w l :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [h1, Finset.sum_comm]
  calc ∑ l : Λ, ∑ yA : YA, ∑ yB : YB, f l yA * g l yB * w l
      = ∑ l : Λ, ∑ yA : YA, f l yA * (∑ yB : YB, g l yB) * w l := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        refine Finset.sum_congr rfl fun yA _ ↦ ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = ∑ l : Λ, (∑ yA : YA, f l yA) * (∑ yB : YB, g l yB) * w l := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← Finset.sum_mul, ← Finset.sum_mul]

/-- Conditional table induced by a quasiprobability distribution $\tilde{P}_\Lambda$ and
$\lambda_k$-local probability distributions $P_A, P_B$. -/
def quasiHVProb {XA XB YA YB ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    (PA : XA → ΛA → YA → ℝ) (PB : XB → ΛB → YB → ℝ) (pΛ : ΛA × ΛB → ℝ) :
    XA → XB → YA → YB → ℝ :=
  fun xA xB yA yB ↦ ∑ l : ΛA × ΛB, PA xA l.1 yA * PB xB l.2 yB * pΛ l

/-- Definitional unfolding of `quasiHVProb`. -/
lemma quasiHVProb_def {XA XB YA YB ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    (PA : XA → ΛA → YA → ℝ) (PB : XB → ΛB → YB → ℝ) (pΛ : ΛA × ΛB → ℝ) :
    quasiHVProb PA PB pΛ =
      fun xA xB yA yB ↦ ∑ l : ΛA × ΛB, PA xA l.1 yA * PB xB l.2 yB * pΛ l := by rfl

@[simp]
lemma quasiHVProb_apply {XA XB YA YB ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    (PA : XA → ΛA → YA → ℝ) (PB : XB → ΛB → YB → ℝ) (pΛ : ΛA × ΛB → ℝ)
    (xA : XA) (xB : XB) (yA : YA) (yB : YB) :
    quasiHVProb PA PB pΛ xA xB yA yB =
      ∑ l : ΛA × ΛB, PA xA l.1 yA * PB xB l.2 yB * pΛ l := by rfl

/-- Normalization of `quasiHVProb` holds automatically whenever $\tilde{P}_\Lambda$ is normalized
and $P_A, P_B$ are $\lambda$-local probability distributions. -/
theorem quasiHVProb_sum_eq_one {XA XB YA YB ΛA ΛB : Type*}
    [Fintype YA] [Fintype YB] [Fintype ΛA] [Fintype ΛB]
    {PA : XA → ΛA → YA → ℝ} {PB : XB → ΛB → YB → ℝ} {pΛ : ΛA × ΛB → ℝ}
    (hPA : ∀ xA lA, IsProbDist (PA xA lA)) (hPB : ∀ xB lB, IsProbDist (PB xB lB))
    (hpΛ : IsQuasiprobability pΛ) (xA : XA) (xB : XB) :
    ∑ yA : YA, ∑ yB : YB, quasiHVProb PA PB pΛ xA xB yA yB = 1 := by
  simp only [quasiHVProb_apply]
  rw [sum_prod_factor (fun l yA ↦ PA xA l.1 yA) (fun l yB ↦ PB xB l.2 yB) pΛ]
  calc ∑ l : ΛA × ΛB, (∑ yA : YA, PA xA l.1 yA) * (∑ yB : YB, PB xB l.2 yB) * pΛ l
      = ∑ l : ΛA × ΛB, pΛ l := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [(hPA xA l.1).sum_eq_one, (hPB xB l.2).sum_eq_one, one_mul, one_mul]
    _ = 1 := hpΛ.sum_eq_one

/-- A quasiprobabilistic hidden-variable table is a valid conditional probability distribution
if and only if all of its entries are nonnegative. -/
theorem quasiHVProb_isCondProbDist_iff {XA XB YA YB ΛA ΛB : Type*}
    [Fintype YA] [Fintype YB] [Fintype ΛA] [Fintype ΛB]
    {PA : XA → ΛA → YA → ℝ} {PB : XB → ΛB → YB → ℝ} {pΛ : ΛA × ΛB → ℝ}
    (hPA : ∀ xA lA, IsProbDist (PA xA lA)) (hPB : ∀ xB lB, IsProbDist (PB xB lB))
    (hpΛ : IsQuasiprobability pΛ) :
    IsCondProbDist (quasiHVProb PA PB pΛ) ↔
      ∀ xA xB yA yB, 0 ≤ quasiHVProb PA PB pΛ xA xB yA yB := by
  rw [isCondProbDist_iff]
  exact and_iff_left (fun xA xB ↦ quasiHVProb_sum_eq_one hPA hPB hpΛ xA xB)

/-- The $\lambda_k$-local expectation value
$\langle k \rangle_{\lambda_k}^{x_k} := \sum_{y_k} y_k P_k(y_k \mid x_k, \lambda_k)$. -/
def localExpectation {X Λ : Type*} (P : X → Λ → Bool → ℝ) (x : X) (l : Λ) : ℝ :=
  ∑ y : Bool, spinVal y * P x l y

/-- Definitional unfolding of `localExpectation`. -/
lemma localExpectation_def {X Λ : Type*} (P : X → Λ → Bool → ℝ) (x : X) (l : Λ) :
    localExpectation P x l = ∑ y : Bool, spinVal y * P x l y := by rfl

@[simp]
lemma localExpectation_apply {X Λ : Type*} (P : X → Λ → Bool → ℝ) (x : X) (l : Λ) :
    localExpectation P x l = P x l true - P x l false := by
  simp [localExpectation]
  ring

/-- Every $\lambda_k$-local expectation value satisfies
$\lvert \langle k \rangle_{\lambda_k}^{x_k} \rvert \le 1$. -/
lemma abs_localExpectation_le_one {X Λ : Type*} {P : X → Λ → Bool → ℝ}
    (hP : ∀ x l, IsProbDist (P x l)) (x : X) (l : Λ) :
    |localExpectation P x l| ≤ 1 := by
  rw [localExpectation_def]
  exact abs_sum_mul_le_one_of_isProbDist (hP x l) abs_spinVal_le_one

/-- Factorization of bipartite correlations into $\lambda$-local expectations:
$E(x_A, x_B) = \sum_{\lambda_A, \lambda_B} \langle A \rangle_{\lambda_A}^{x_A}
\langle B \rangle_{\lambda_B}^{x_B} \tilde{P}_\Lambda(\lambda_A, \lambda_B)$. -/
theorem bellCorrelation_quasiHVProb {XA XB ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    (PA : XA → ΛA → Bool → ℝ) (PB : XB → ΛB → Bool → ℝ) (pΛ : ΛA × ΛB → ℝ)
    (xA : XA) (xB : XB) :
    bellCorrelation (quasiHVProb PA PB pΛ) xA xB =
      ∑ l : ΛA × ΛB, localExpectation PA xA l.1 * localExpectation PB xB l.2 * pΛ l := by
  simp only [bellCorrelation_def, quasiHVProb_apply, localExpectation_apply, Fintype.sum_bool,
    spinVal_true, spinVal_false, one_mul, neg_one_mul]
  have hneg : ∀ g : ΛA × ΛB → ℝ, -∑ l, g l = ∑ l, -g l := fun g ↦
    (Finset.sum_neg_distrib (s := Finset.univ) (f := g)).symm
  have hadd : ∀ f g : ΛA × ΛB → ℝ, (∑ l, f l) + ∑ l, g l = ∑ l, (f l + g l) := fun f g ↦
    (Finset.sum_add_distrib (s := Finset.univ) (f := f) (g := g)).symm
  rw [neg_neg, one_mul, hneg, hneg, hadd, hadd, hadd]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Diagonal embedding of a single-hidden-variable distribution $q : \Lambda \to \mathbb{R}$ into
a bipartite distribution on $\Lambda \times \Lambda$ supported on $\{(\lambda, \lambda)\}$, used
when Alice and Bob share a common hidden variable $\lambda$. -/
noncomputable def diagQuasiHV {Λ : Type*} (q : Λ → ℝ) : Λ × Λ → ℝ :=
  fun l ↦ @ite ℝ (l.1 = l.2) (Classical.propDecidable _) (q l.1) 0

/-- Definitional unfolding of `diagQuasiHV`. -/
lemma diagQuasiHV_def {Λ : Type*} [DecidableEq Λ] (q : Λ → ℝ) (l : Λ × Λ) :
    diagQuasiHV q l = if l.1 = l.2 then q l.1 else 0 := by
  simp [diagQuasiHV]

@[simp]
lemma diagQuasiHV_same {Λ : Type*} (q : Λ → ℝ) (l : Λ) :
    diagQuasiHV q (l, l) = q l := by
  simp [diagQuasiHV]

lemma diagQuasiHV_of_ne {Λ : Type*} (q : Λ → ℝ) {l₁ l₂ : Λ} (hne : l₁ ≠ l₂) :
    diagQuasiHV q (l₁, l₂) = 0 := by
  simp [diagQuasiHV, hne]

/-- Summing a function weighted by `diagQuasiHV q` over $\Lambda \times \Lambda$ reduces to a
single sum over $\Lambda$. -/
lemma sum_mul_diagQuasiHV {Λ : Type*} [Fintype Λ] (f : Λ × Λ → ℝ) (q : Λ → ℝ) :
    (∑ l : Λ × Λ, f l * diagQuasiHV q l) = ∑ a : Λ, f (a, a) * q a := by
  classical
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single a
    (fun b _ hba ↦ by rw [diagQuasiHV_of_ne q hba.symm, mul_zero])
    (fun ha ↦ False.elim (ha (Finset.mem_univ a))), diagQuasiHV_same]

/-- Summing a function weighted by $\lvert \mathrm{diagQuasiHV}\,q \rvert - \mathrm{diagQuasiHV}\,q$
over $\Lambda \times \Lambda$ reduces to a single sum over $\Lambda$. -/
lemma sum_mul_abs_sub_diagQuasiHV {Λ : Type*} [Fintype Λ] (f : Λ × Λ → ℝ) (q : Λ → ℝ) :
    (∑ l : Λ × Λ, f l * (|diagQuasiHV q l| - diagQuasiHV q l)) =
      ∑ a : Λ, f (a, a) * (|q a| - q a) := by
  classical
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single a
    (fun b _ hba ↦ by rw [diagQuasiHV_of_ne q hba.symm]; simp)
    (fun ha ↦ False.elim (ha (Finset.mem_univ a))), diagQuasiHV_same]

@[simp]
lemma isQuasiprobability_diagQuasiHV_iff {Λ : Type*} [Fintype Λ] {q : Λ → ℝ} :
    IsQuasiprobability (diagQuasiHV q) ↔ IsQuasiprobability q := by
  rw [isQuasiprobability_iff, isQuasiprobability_iff]
  have h : (∑ x : Λ × Λ, diagQuasiHV q x) = ∑ x : Λ, q x := by
    simpa using sum_mul_diagQuasiHV (fun _ ↦ (1 : ℝ)) q
  rw [h]

lemma isProbDist_diagQuasiHV_iff {Λ : Type*} [Fintype Λ] {q : Λ → ℝ} :
    IsProbDist (diagQuasiHV q) ↔ IsProbDist q := by
  classical
  rw [isProbDist_iff, isProbDist_iff, ← isQuasiprobability_iff,
    isQuasiprobability_diagQuasiHV_iff, isQuasiprobability_iff]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h a
    simpa using h (a, a)
  · rintro h ⟨a, b⟩
    by_cases hab : a = b
    · subst hab
      simpa using h a
    · simp [diagQuasiHV_of_ne q hab]

lemma quasiHVProb_diagQuasiHV_apply {XA XB YA YB Λ : Type*} [Fintype Λ]
    (PA : XA → Λ → YA → ℝ) (PB : XB → Λ → YB → ℝ) (q : Λ → ℝ)
    (xA : XA) (xB : XB) (yA : YA) (yB : YB) :
    quasiHVProb PA PB (diagQuasiHV q) xA xB yA yB =
      ∑ l : Λ, PA xA l yA * PB xB l yB * q l := by
  rw [quasiHVProb_apply]
  exact sum_mul_diagQuasiHV (fun l ↦ PA xA l.1 yA * PB xB l.2 yB) q

end Papers.arxiv_2105_01685

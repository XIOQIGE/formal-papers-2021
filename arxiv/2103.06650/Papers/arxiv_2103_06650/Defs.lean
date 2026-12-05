module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laigang Guo, Chun-Ming Yuan, Xiao-Shan Gao,
   "A Generalization of the Concavity of R\'{e}nyi Entropy Power", arXiv:2103.06650 (v1),
   https://arxiv.org/abs/2103.06650, DOI: https://doi.org/10.3390/e23121593. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_06650.Basic
public import PaperLib.InformationTheory.Entropy.HeatFlow

import Mathlib.Tactic

/-!
# Differential Homogeneity, Fourth-Order Jet Decay, and Regular Solution Predicate

Core differential-algebraic and analytic regularity definitions for `arXiv:2103.06650v1`:
- Derivative order `jetVarOrder` on the 15 fourth-order jet variables and differentially
  homogeneous jet polynomials `IsDiffHomogeneous` (`k`-th order differential forms, Section 2.1).
- Fourth-order boundary-flux and integrand decay predicate `HasFourthOrderJetDecay`
  (corresponding to `Property \ref{lemma4}` / `\eqref{lem4}`, Section 2.3), together with
  integrability of arbitrary `(3, 3)` and `(4, 4)` differentially homogeneous jet polynomials.
- Standing PDE regularity, positivity, probability-density, second-order integration-by-parts, and
  dominated-differentiation bundle `IsRegularNonlinearHeatSolution` for smooth positive solutions
  of `InformationTheory.IsPorousMediumSolution p u` on `(0, ∞) × ℝⁿ`.

## Main declarations

- `Papers.arxiv_2103_06650.jetVarOrder`
- `Papers.arxiv_2103_06650.IsDiffHomogeneous`
- `Papers.arxiv_2103_06650.HasFourthOrderJetDecay`
- `Papers.arxiv_2103_06650.IsRegularNonlinearHeatSolution`

## Source correspondence

- `arXiv:2103.06650v1`, Section 2.1 (`main.tex` lines 310--328): `jetVarOrder`,
  `IsDiffHomogeneous`.
- `arXiv:2103.06650v1`, Section 2.3, `Property \ref{lemma4}` (`\eqref{lem4}`):
  `HasFourthOrderJetDecay`.
- `arXiv:2103.06650v1`, Section 1 (`\eqref{HeatEqu2}`) and Section 2.4:
  `IsRegularNonlinearHeatSolution`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open InformationTheory InnerProductSpace Laplacian MeasureTheory Real Set
open scoped ContDiff

namespace Papers.arxiv_2103_06650

section DiffHomogeneous

/-- Total derivative order `ord(v_i)` of each of the 15 fourth-order coordinate jet variables
`(u, u_{1,0}, u_{0,1}, ..., u_{0,4})`. -/
def jetVarOrder : Fin 15 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => 3
  | ⟨7, _⟩ => 3
  | ⟨8, _⟩ => 3
  | ⟨9, _⟩ => 3
  | ⟨10, _⟩ => 4
  | ⟨11, _⟩ => 4
  | ⟨12, _⟩ => 4
  | ⟨13, _⟩ => 4
  | ⟨14, _⟩ => 4

theorem jetVarOrder_def (k : Fin 15) :
    jetVarOrder k = match k with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => 1
      | ⟨2, _⟩ => 1
      | ⟨3, _⟩ => 2
      | ⟨4, _⟩ => 2
      | ⟨5, _⟩ => 2
      | ⟨6, _⟩ => 3
      | ⟨7, _⟩ => 3
      | ⟨8, _⟩ => 3
      | ⟨9, _⟩ => 3
      | ⟨10, _⟩ => 4
      | ⟨11, _⟩ => 4
      | ⟨12, _⟩ => 4
      | ⟨13, _⟩ => 4
      | ⟨14, _⟩ => 4 := by rfl

@[simp] theorem jetVarOrder_0 : jetVarOrder 0 = 0 := by rfl
@[simp] theorem jetVarOrder_1 : jetVarOrder 1 = 1 := by rfl
@[simp] theorem jetVarOrder_2 : jetVarOrder 2 = 1 := by rfl
@[simp] theorem jetVarOrder_3 : jetVarOrder 3 = 2 := by rfl
@[simp] theorem jetVarOrder_4 : jetVarOrder 4 = 2 := by rfl
@[simp] theorem jetVarOrder_5 : jetVarOrder 5 = 2 := by rfl
@[simp] theorem jetVarOrder_6 : jetVarOrder 6 = 3 := by rfl
@[simp] theorem jetVarOrder_7 : jetVarOrder 7 = 3 := by rfl
@[simp] theorem jetVarOrder_8 : jetVarOrder 8 = 3 := by rfl
@[simp] theorem jetVarOrder_9 : jetVarOrder 9 = 3 := by rfl
@[simp] theorem jetVarOrder_10 : jetVarOrder 10 = 4 := by rfl
@[simp] theorem jetVarOrder_11 : jetVarOrder 11 = 4 := by rfl
@[simp] theorem jetVarOrder_12 : jetVarOrder 12 = 4 := by rfl
@[simp] theorem jetVarOrder_13 : jetVarOrder 13 = 4 := by rfl
@[simp] theorem jetVarOrder_14 : jetVarOrder 14 = 4 := by rfl
@[simp] theorem jetVarOrder_swapJetIdx (k : Fin 15) :
    jetVarOrder (swapJetIdx k) = jetVarOrder k := by
  fin_cases k <;> rfl

/-- A 15-variable jet polynomial `P` is differentially homogeneous of algebraic degree `deg` and
total derivative order `totOrd` if every monomial in `P.support` has total degree `deg` and
weighted derivative order `totOrd` (`main.tex` lines 320--325). -/
def IsDiffHomogeneous (deg totOrd : ℕ) (P : MvPolynomial (Fin 15) ℝ) : Prop :=
  ∀ m ∈ P.support,
    (∑ i : Fin 15, m i) = deg ∧ (∑ i : Fin 15, m i * jetVarOrder i) = totOrd

theorem isDiffHomogeneous_def (deg totOrd : ℕ) (P : MvPolynomial (Fin 15) ℝ) :
    IsDiffHomogeneous deg totOrd P =
      (∀ m ∈ P.support,
        (∑ i : Fin 15, m i) = deg ∧ (∑ i : Fin 15, m i * jetVarOrder i) = totOrd) := by rfl

@[simp, grind =] theorem isDiffHomogeneous_iff {deg totOrd : ℕ}
    {P : MvPolynomial (Fin 15) ℝ} :
    IsDiffHomogeneous deg totOrd P ↔
      ∀ m ∈ P.support,
        (∑ i : Fin 15, m i) = deg ∧ (∑ i : Fin 15, m i * jetVarOrder i) = totOrd := by rfl

theorem isDiffHomogeneous_zero (deg totOrd : ℕ) :
    IsDiffHomogeneous deg totOrd (0 : MvPolynomial (Fin 15) ℝ) := by
  simp [IsDiffHomogeneous]

theorem isDiffHomogeneous_C (c : ℝ) :
    IsDiffHomogeneous 0 0 (MvPolynomial.C c) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
  split_ifs at hm with hm0
  · subst hm0
    simp
  · exact absurd rfl hm

theorem isDiffHomogeneous_ofNat (k : ℕ) [k.AtLeastTwo] :
    IsDiffHomogeneous 0 0 (OfNat.ofNat k : MvPolynomial (Fin 15) ℝ) := by
  change IsDiffHomogeneous 0 0 (MvPolynomial.C (OfNat.ofNat k : ℝ))
  exact isDiffHomogeneous_C _

theorem isDiffHomogeneous_one :
    IsDiffHomogeneous 0 0 (1 : MvPolynomial (Fin 15) ℝ) :=
  isDiffHomogeneous_C 1

theorem isDiffHomogeneous_X (k : Fin 15) :
    IsDiffHomogeneous 1 (jetVarOrder k) (MvPolynomial.X k) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hm
  split_ifs at hm with hmk
  · subst hmk
    simp [Finsupp.single_apply]
  · exact absurd rfl hm

theorem IsDiffHomogeneous.add {deg totOrd : ℕ} {P Q : MvPolynomial (Fin 15) ℝ}
    (hP : IsDiffHomogeneous deg totOrd P) (hQ : IsDiffHomogeneous deg totOrd Q) :
    IsDiffHomogeneous deg totOrd (P + Q) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hmP | hmQ
  · exact hP m hmP
  · exact hQ m hmQ

theorem IsDiffHomogeneous.neg {deg totOrd : ℕ} {P : MvPolynomial (Fin 15) ℝ}
    (hP : IsDiffHomogeneous deg totOrd P) :
    IsDiffHomogeneous deg totOrd (-P) := by
  intro m hm
  rw [MvPolynomial.support_neg] at hm
  exact hP m hm

theorem IsDiffHomogeneous.sub {deg totOrd : ℕ} {P Q : MvPolynomial (Fin 15) ℝ}
    (hP : IsDiffHomogeneous deg totOrd P) (hQ : IsDiffHomogeneous deg totOrd Q) :
    IsDiffHomogeneous deg totOrd (P - Q) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.neg

theorem IsDiffHomogeneous.mul {d₁ o₁ d₂ o₂ : ℕ} {P Q : MvPolynomial (Fin 15) ℝ}
    (hP : IsDiffHomogeneous d₁ o₁ P) (hQ : IsDiffHomogeneous d₂ o₂ Q) :
    IsDiffHomogeneous (d₁ + d₂) (o₁ + o₂) (P * Q) := by
  intro m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul P Q hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  obtain ⟨hd₁, ho₁⟩ := hP m₁ hm₁
  obtain ⟨hd₂, ho₂⟩ := hQ m₂ hm₂
  refine ⟨?_, ?_⟩
  · simp_rw [Finsupp.add_apply, Finset.sum_add_distrib, hd₁, hd₂]
  · simp_rw [Finsupp.add_apply, add_mul, Finset.sum_add_distrib, ho₁, ho₂]

theorem IsDiffHomogeneous.C_mul {deg totOrd : ℕ} (c : ℝ) {P : MvPolynomial (Fin 15) ℝ}
    (hP : IsDiffHomogeneous deg totOrd P) :
    IsDiffHomogeneous deg totOrd (MvPolynomial.C c * P) := by
  simpa using (isDiffHomogeneous_C c).mul hP

theorem IsDiffHomogeneous.smul {deg totOrd : ℕ} (c : ℝ) {P : MvPolynomial (Fin 15) ℝ}
    (hP : IsDiffHomogeneous deg totOrd P) :
    IsDiffHomogeneous deg totOrd (c • P) := by
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  exact hP.C_mul c

theorem IsDiffHomogeneous.pow {deg totOrd : ℕ} {P : MvPolynomial (Fin 15) ℝ}
    (hP : IsDiffHomogeneous deg totOrd P) (k : ℕ) :
    IsDiffHomogeneous (k * deg) (k * totOrd) (P ^ k) := by
  induction k with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul, pow_zero]
    exact isDiffHomogeneous_one
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact ih.mul hP

theorem isDiffHomogeneous_ju : IsDiffHomogeneous 1 0 ju := by
  simpa [ju_def] using isDiffHomogeneous_X 0
theorem isDiffHomogeneous_ju10 : IsDiffHomogeneous 1 1 ju10 := by
  simpa [ju10_def] using isDiffHomogeneous_X 1
theorem isDiffHomogeneous_ju01 : IsDiffHomogeneous 1 1 ju01 := by
  simpa [ju01_def] using isDiffHomogeneous_X 2
theorem isDiffHomogeneous_ju20 : IsDiffHomogeneous 1 2 ju20 := by
  simpa [ju20_def] using isDiffHomogeneous_X 3
theorem isDiffHomogeneous_ju11 : IsDiffHomogeneous 1 2 ju11 := by
  simpa [ju11_def] using isDiffHomogeneous_X 4
theorem isDiffHomogeneous_ju02 : IsDiffHomogeneous 1 2 ju02 := by
  simpa [ju02_def] using isDiffHomogeneous_X 5
theorem isDiffHomogeneous_ju30 : IsDiffHomogeneous 1 3 ju30 := by
  simpa [ju30_def] using isDiffHomogeneous_X 6
theorem isDiffHomogeneous_ju21 : IsDiffHomogeneous 1 3 ju21 := by
  simpa [ju21_def] using isDiffHomogeneous_X 7
theorem isDiffHomogeneous_ju12 : IsDiffHomogeneous 1 3 ju12 := by
  simpa [ju12_def] using isDiffHomogeneous_X 8
theorem isDiffHomogeneous_ju03 : IsDiffHomogeneous 1 3 ju03 := by
  simpa [ju03_def] using isDiffHomogeneous_X 9
theorem isDiffHomogeneous_ju40 : IsDiffHomogeneous 1 4 ju40 := by
  simpa [ju40_def] using isDiffHomogeneous_X 10
theorem isDiffHomogeneous_ju31 : IsDiffHomogeneous 1 4 ju31 := by
  simpa [ju31_def] using isDiffHomogeneous_X 11
theorem isDiffHomogeneous_ju22 : IsDiffHomogeneous 1 4 ju22 := by
  simpa [ju22_def] using isDiffHomogeneous_X 12
theorem isDiffHomogeneous_ju13 : IsDiffHomogeneous 1 4 ju13 := by
  simpa [ju13_def] using isDiffHomogeneous_X 13
theorem isDiffHomogeneous_ju04 : IsDiffHomogeneous 1 4 ju04 := by
  simpa [ju04_def] using isDiffHomogeneous_X 14

theorem isDiffHomogeneous_jm1 : IsDiffHomogeneous 2 2 jm1 := by
  rw [jm1_def]; exact isDiffHomogeneous_ju.mul isDiffHomogeneous_ju02
theorem isDiffHomogeneous_jm2 : IsDiffHomogeneous 2 2 jm2 := by
  rw [jm2_def]; exact isDiffHomogeneous_ju.mul isDiffHomogeneous_ju11
theorem isDiffHomogeneous_jm3 : IsDiffHomogeneous 2 2 jm3 := by
  rw [jm3_def]; exact isDiffHomogeneous_ju.mul isDiffHomogeneous_ju20
theorem isDiffHomogeneous_jm4 : IsDiffHomogeneous 2 2 jm4 := by
  rw [jm4_def]; exact isDiffHomogeneous_ju01.pow 2
theorem isDiffHomogeneous_jm5 : IsDiffHomogeneous 2 2 jm5 := by
  rw [jm5_def]; exact isDiffHomogeneous_ju10.mul isDiffHomogeneous_ju01
theorem isDiffHomogeneous_jm6 : IsDiffHomogeneous 2 2 jm6 := by
  rw [jm6_def]; exact isDiffHomogeneous_ju10.pow 2

end DiffHomogeneous

section FourthOrderJetDecay

/-- Rapid fourth-order jet decay condition (`Property \ref{lemma4}` / `\eqref{lem4}`): for all
coordinate pairs `(a, b)`, every `(3, 3)` jet monomial weighted by `f ^ (3p - 5)` (boundary
antiderivative) and every `(4, 4)` jet monomial weighted by `f ^ (3p - 6)` (fourth-order
differential form) is Lebesgue integrable on `ℝⁿ`. -/
def HasFourthOrderJetDecay {n : ℕ} (p : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ (a b : Fin n) (m : Fin 15 →₀ ℕ),
    ((∑ i : Fin 15, m i) = 3 ∧ (∑ i : Fin 15, m i * jetVarOrder i) = 3 →
      Integrable
        (fun x ↦ (f x) ^ (3 * p - 5) * evalJet a b f x (MvPolynomial.monomial m 1))
        volume) ∧
    ((∑ i : Fin 15, m i) = 4 ∧ (∑ i : Fin 15, m i * jetVarOrder i) = 4 →
      Integrable
        (fun x ↦ (f x) ^ (3 * p - 6) * evalJet a b f x (MvPolynomial.monomial m 1))
        volume)

theorem hasFourthOrderJetDecay_def {n : ℕ} (p : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasFourthOrderJetDecay p f =
      (∀ (a b : Fin n) (m : Fin 15 →₀ ℕ),
        ((∑ i : Fin 15, m i) = 3 ∧ (∑ i : Fin 15, m i * jetVarOrder i) = 3 →
          Integrable
            (fun x ↦ (f x) ^ (3 * p - 5) * evalJet a b f x (MvPolynomial.monomial m 1))
            volume) ∧
        ((∑ i : Fin 15, m i) = 4 ∧ (∑ i : Fin 15, m i * jetVarOrder i) = 4 →
          Integrable
            (fun x ↦ (f x) ^ (3 * p - 6) * evalJet a b f x (MvPolynomial.monomial m 1))
            volume)) := by rfl

@[simp, grind =] theorem hasFourthOrderJetDecay_iff {n : ℕ} {p : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    HasFourthOrderJetDecay p f ↔
      ∀ (a b : Fin n) (m : Fin 15 →₀ ℕ),
        ((∑ i : Fin 15, m i) = 3 ∧ (∑ i : Fin 15, m i * jetVarOrder i) = 3 →
          Integrable
            (fun x ↦ (f x) ^ (3 * p - 5) * evalJet a b f x (MvPolynomial.monomial m 1))
            volume) ∧
        ((∑ i : Fin 15, m i) = 4 ∧ (∑ i : Fin 15, m i * jetVarOrder i) = 4 →
          Integrable
            (fun x ↦ (f x) ^ (3 * p - 6) * evalJet a b f x (MvPolynomial.monomial m 1))
            volume) := by rfl

@[simp] theorem evalJet_monomial_one {n : ℕ} (a b : Fin n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (m : Fin 15 →₀ ℕ) :
    evalJet a b f x (MvPolynomial.monomial m 1) =
      ∏ i : Fin 15, jetVar a b f x i ^ m i := by
  rw [evalJet_def, MvPolynomial.eval_monomial, one_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]

private lemma evalJet_eq_sum_monomial {n : ℕ} (a b : Fin n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (P : MvPolynomial (Fin 15) ℝ) :
    evalJet a b f x P =
      ∑ m ∈ P.support, P.coeff m * evalJet a b f x (MvPolynomial.monomial m 1) := by
  rw [evalJet_def, MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [evalJet_monomial_one]

private lemma integrable_finset_sum_aux {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (g : ι → α → ℝ) (hg : ∀ k ∈ s, Integrable (g k) μ) :
    Integrable (fun x ↦ ∑ k ∈ s, g k x) μ := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero α ℝ μ
  | insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (hg k (Finset.mem_insert_self k s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- Under `HasFourthOrderJetDecay p f`, every `(3, 3)` differentially homogeneous jet polynomial
is integrable against `(f x) ^ (3p - 5)`. -/
theorem HasFourthOrderJetDecay.integrable_three {n : ℕ} {p : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : HasFourthOrderJetDecay p f)
    (a b : Fin n) {Q : MvPolynomial (Fin 15) ℝ} (hQ : IsDiffHomogeneous 3 3 Q) :
    Integrable (fun x ↦ (f x) ^ (3 * p - 5) * evalJet a b f x Q) volume := by
  have hrew : (fun x ↦ (f x) ^ (3 * p - 5) * evalJet a b f x Q) =
      fun x ↦ ∑ m ∈ Q.support,
        Q.coeff m * ((f x) ^ (3 * p - 5) * evalJet a b f x (MvPolynomial.monomial m 1)) := by
    funext x
    rw [evalJet_eq_sum_monomial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hrew]
  exact integrable_finset_sum_aux Q.support _ fun m hm ↦
    ((hf a b m).1 (hQ m hm)).const_mul (Q.coeff m)

/-- Under `HasFourthOrderJetDecay p f`, every `(4, 4)` differentially homogeneous jet polynomial
is integrable against `(f x) ^ (3p - 6)`. -/
theorem HasFourthOrderJetDecay.integrable_four {n : ℕ} {p : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : HasFourthOrderJetDecay p f)
    (a b : Fin n) {P : MvPolynomial (Fin 15) ℝ} (hP : IsDiffHomogeneous 4 4 P) :
    Integrable (fun x ↦ (f x) ^ (3 * p - 6) * evalJet a b f x P) volume := by
  have hrew : (fun x ↦ (f x) ^ (3 * p - 6) * evalJet a b f x P) =
      fun x ↦ ∑ m ∈ P.support,
        P.coeff m * ((f x) ^ (3 * p - 6) * evalJet a b f x (MvPolynomial.monomial m 1)) := by
    funext x
    rw [evalJet_eq_sum_monomial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hrew]
  exact integrable_finset_sum_aux P.support _ fun m hm ↦
    ((hf a b m).2 (hP m hm)).const_mul (P.coeff m)

end FourthOrderJetDecay

section RegularSolution

/-- Standing analytic regularity, strict positivity, probability-density, second-order spatial
integration-by-parts, and dominated-differentiation hypotheses for a smooth solution
`u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ` of `InformationTheory.IsPorousMediumSolution p u` on
`(0, ∞) × ℝⁿ`. -/
structure IsRegularNonlinearHeatSolution (n : ℕ) (p : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  /-- `u` solves the nonlinear heat equation `∂_t u = Δ(u^p)` for `t > 0`. -/
  isSolution : IsPorousMediumSolution p u
  /-- `u` is jointly `C^4` on `(0, ∞) × ℝⁿ`. -/
  contDiffOn : ContDiffOn ℝ 4 (Function.uncurry u) (Ioi (0 : ℝ) ×ˢ univ)
  /-- `u(t, x) > 0` for all `t > 0` and `x ∈ ℝⁿ`. -/
  pos : ∀ t > 0, ∀ x, 0 < u t x
  /-- `u(t, ·)` is a Lebesgue probability density for all `t > 0`. -/
  isDensity : ∀ t > 0, IsProbabilityDensity (u t)
  /-- `x ↦ u(t, x)^p` is integrable for all `t > 0`. -/
  integrableRpow : ∀ t > 0, Integrable (fun x ↦ (u t x) ^ p) volume
  /-- `x ↦ u(t, x)^{p-1} ∂_t u(t, x)` is integrable for all `t > 0`. -/
  integrableScoreTime : ∀ t > 0,
    Integrable (fun x ↦ (u t x) ^ (p - 1) * deriv (fun s ↦ u s x) t) volume
  /-- `x ↦ ∂_t (u(t, x)^{p-1} ∂_t u(t, x))` is integrable for all `t > 0`. -/
  integrableSecondScoreTime : ∀ t > 0,
    Integrable (fun x ↦ deriv (fun s ↦ (u s x) ^ (p - 1) * deriv (fun r ↦ u r x) s) t) volume
  /-- `x ↦ (Δ(u(t)^{p-1})(x))^2 u(t, x)^p` is integrable for all `t > 0`. -/
  integrableLaplacianRpowSq : ∀ t > 0,
    Integrable (fun x ↦ (Δ (fun y ↦ (u t y) ^ (p - 1)) x) ^ 2 * (u t x) ^ p) volume
  /-- Second-order spatial integrability conditions justifying integration by parts between
  `u(t)^{p-1}` and `u(t)^p` (`\eqref{T1}`). -/
  integrableSecondOrderIBP : ∀ t > 0, ∀ i : Fin n,
    Integrable (fun x ↦
      fderiv ℝ (fun y ↦ (u t y) ^ (p - 1)) x (EuclideanSpace.single i 1) *
        fderiv ℝ (fun y ↦ (u t y) ^ p) x (EuclideanSpace.single i 1)) volume ∧
    Integrable (fun x ↦
      (u t x) ^ (p - 1) *
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ (u t z) ^ p) y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1)) volume ∧
    Integrable (fun x ↦
      (u t x) ^ (p - 1) * fderiv ℝ (fun y ↦ (u t y) ^ p) x (EuclideanSpace.single i 1)) volume ∧
    Integrable (fun x ↦
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ (u t z) ^ (p - 1)) y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1) * (u t x) ^ p) volume ∧
    Integrable (fun x ↦
      fderiv ℝ (fun y ↦ (u t y) ^ (p - 1)) x (EuclideanSpace.single i 1) * (u t x) ^ p) volume
  /-- Local integrable domination around every `t > 0` justifying differentiation under the
  integral sign for `∫ u(t, x)^p dx` and `∫ u(t, x)^{p-1} ∂_t u(t, x) dx`. -/
  dominatedDeriv : ∀ t > 0, ∃ (ε : ℝ) (B₁ B₂ : EuclideanSpace ℝ (Fin n) → ℝ),
    0 < ε ∧ ε < t ∧ Integrable B₁ volume ∧ Integrable B₂ volume ∧
    ∀ s ∈ Metric.ball t ε, ∀ x,
      ‖p * (u s x) ^ (p - 1) * deriv (fun r ↦ u r x) s‖ ≤ B₁ x ∧
      ‖deriv (fun r ↦ (u r x) ^ (p - 1) * deriv (fun q ↦ u q x) r) s‖ ≤ B₂ x

end RegularSolution

end Papers.arxiv_2103_06650

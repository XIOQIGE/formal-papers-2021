module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingzhai Fan, Xiaochun Fang, "Comparison
   properties of asymptotically tracially approximation C*-algebras", arXiv:2101.09881v1,
   https://arxiv.org/abs/2101.09881v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09881.MoritaCuntz
public import Papers.arxiv_2101_09881.PurelyPositive

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Functional Cut-Down Approximation under Approximate Embeddings and Asymptotic Morphisms

Quantitative polynomial approximation for continuous functional calculus $\mathrm{cfc}_n(f, x)$
and functional cut-downs $(x - \mu)_+$ under contractive completely positive approximate
embeddings $\alpha : A \to_{\mathrm{CP}} B$ and asymptotically multiplicative sequences
$\beta_n : B \to_{\mathrm{CP}} A$, together with Cuntz comparison pushforward/pullback lemmas
and hereditary corner membership under scalar domination, formalized in Lean with standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2101.09881».npowPos`,
  `Papers.«arxiv-2101.09881».polyEvalₙ`,
  `Papers.«arxiv-2101.09881».cfcₙ_poly_eq_polyEvalₙ`: non-unital polynomial evaluation and its
  agreement with $\mathrm{cfc}_n(p, a)$ when $p(0) = 0$.
- `Papers.«arxiv-2101.09881».exists_approxEmbedding_cfcₙ_data`,
  `Papers.«arxiv-2101.09881».exists_approxEmbedding_cutDown_data`: finitary approximate
  commutation $\|\alpha(f(x)) - f(\alpha(x))\| < \delta$ and
  $\|\alpha((x - \mu)_+) - (\alpha(x) - \mu)_+\| < \delta$.
- `Papers.«arxiv-2101.09881».tendsto_cfcₙ_sub_map_cfcₙ`,
  `Papers.«arxiv-2101.09881».tendsto_cutDown_sub_map_cutDown`,
  `Papers.«arxiv-2101.09881».eventually_cutDown_map_sub_lt`: asymptotic commutation
  $\lim_{n\to\infty}\|\beta_n(f(y)) - f(\beta_n(y))\| = 0$.
- `Papers.«arxiv-2101.09881».mem_corner_of_nonneg_le_smul`,
  `Papers.«arxiv-2101.09881».ofLevelOne_le_of_le_smul`,
  `Papers.«arxiv-2101.09881».map_cutDown_of_nonneg`,
  `Papers.«arxiv-2101.09881».exists_cstarMatrix_compression_of_sum_ofLevelOne_le`,
  `Papers.«arxiv-2101.09881».eventually_sum_ofLevelOne_cutDown_map_le`,
  `Papers.«arxiv-2101.09881».eventually_sum_ofLevelOne_cutDown_map_le_sum_cutDown`: corner
  domination and Cuntz semigroup pullback helpers for Theorems 3.1 and 3.2.

## Source correspondence

Source: Qingzhai Fan and Xiaochun Fang, `arXiv:2101.09881v1`.
- Section 3, Theorems 3.1 and 3.2 (`\label{thm:3.1}`, `\label{thm:3.2}`, lines 187--1115):
  functional cut-down commutation with $\alpha$ and $\beta_n$.
-/

public section
noncomputable section

open Filter Polynomial
open scoped CStarAlgebra ComplexOrder Matrix Topology

namespace Papers.arxiv_2101_09881

/-! ### Part 1: Non-Unital Polynomial Calculus and Approximate Commutation -/

section NonUnitalPoly

/-- Positive-exponent power $x^{k+1}$ in any multiplicative type, avoiding the need for a
multiplicative identity $1$. -/
@[expose] def npowPos {A : Type*} [Mul A] (x : A) : ℕ → A
  | 0 => x
  | k + 1 => npowPos x k * x

@[simp] lemma npowPos_zero {A : Type*} [Mul A] (x : A) : npowPos x 0 = x := rfl

@[simp] lemma npowPos_succ {A : Type*} [Mul A] (x : A) (k : ℕ) :
    npowPos x (k + 1) = npowPos x k * x := rfl

/-- Norm bound $\|x^{k+1}\| \le K^{k+1}$ when $\|x\| \le K$ and $1 \le K$. -/
lemma norm_npowPos_le {A : Type*} [NonUnitalSeminormedRing A] {x : A} {K : ℝ}
    (hx : ‖x‖ ≤ K) (k : ℕ) : ‖npowPos x k‖ ≤ K ^ (k + 1) := by
  have hK0 : 0 ≤ K := (norm_nonneg x).trans hx
  induction k with
  | zero => simpa [npowPos] using hx
  | succ k ih =>
    rw [npowPos_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul ih hx (norm_nonneg x) (pow_nonneg hK0 _))

/-- Quantitative multiplicative defect bound for $\varphi(x^{k+1}) - \varphi(x)^{k+1}$ under a
contractive completely positive map $\varphi$. -/
lemma norm_map_npowPos_sub_le {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : A →CP B) (hφc : IsContractiveCP φ) {x : A} {K : ℝ} (hK1 : 1 ≤ K) (hx : ‖x‖ ≤ K)
    {d : ℕ} {η : ℝ} (hη0 : 0 ≤ η)
    (hmul : ∀ j < d, ‖φ (npowPos x j * x) - φ (npowPos x j) * φ x‖ ≤ η) :
    ∀ k ≤ d, ‖φ (npowPos x k) - npowPos (φ x) k‖ ≤ (k : ℝ) * K ^ k * η := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hφx : ‖φ x‖ ≤ K := (hφc x).trans hx
  intro k hk
  induction k with
  | zero => simp [npowPos]
  | succ k ih =>
    have hkd : k < d := Nat.lt_of_succ_le hk
    have ih' := ih (Nat.le_of_succ_le hk)
    have hsplit : φ (npowPos x (k + 1)) - npowPos (φ x) (k + 1) =
        (φ (npowPos x k * x) - φ (npowPos x k) * φ x) +
        (φ (npowPos x k) - npowPos (φ x) k) * φ x := by
      rw [npowPos_succ, npowPos_succ]; noncomm_ring
    rw [hsplit]
    calc ‖(φ (npowPos x k * x) - φ (npowPos x k) * φ x) +
            (φ (npowPos x k) - npowPos (φ x) k) * φ x‖
        ≤ ‖φ (npowPos x k * x) - φ (npowPos x k) * φ x‖ +
            ‖φ (npowPos x k) - npowPos (φ x) k‖ * ‖φ x‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
      _ ≤ η + ((k : ℝ) * K ^ k * η) * K :=
          add_le_add (hmul k hkd) (mul_le_mul ih' hφx (norm_nonneg _) (by positivity))
      _ = (1 + (k : ℝ) * K ^ (k + 1)) * η := by rw [pow_succ]; ring
      _ ≤ ((k + 1 : ℕ) : ℝ) * K ^ (k + 1) * η := by
          have h1K : (1 : ℝ) ≤ K ^ (k + 1) := one_le_pow₀ hK1
          push_cast
          nlinarith

/-- Asymptotic preservation of positive powers under an asymptotically multiplicative sequence. -/
lemma tendsto_map_npowPos_sub {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (β : ℕ → B →CP A) (hβc : ∀ n, IsContractiveCP (β n))
    (hβmul : ∀ u v : B, Tendsto (fun n ↦ ‖β n (u * v) - β n u * β n v‖) atTop (𝓝 0))
    (y : B) (k : ℕ) :
    Tendsto (fun n ↦ ‖β n (npowPos y k) - npowPos (β n y) k‖) atTop (𝓝 0) := by
  induction k with
  | zero => simp [npowPos]
  | succ k ih =>
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using (hβmul (npowPos y k) y).add (ih.const_mul ‖y‖))
    have hsplit : β n (npowPos y (k + 1)) - npowPos (β n y) (k + 1) =
        (β n (npowPos y k * y) - β n (npowPos y k) * β n y) +
        (β n (npowPos y k) - npowPos (β n y) k) * β n y := by
      rw [npowPos_succ, npowPos_succ]; noncomm_ring
    rw [hsplit]
    calc ‖(β n (npowPos y k * y) - β n (npowPos y k) * β n y) +
            (β n (npowPos y k) - npowPos (β n y) k) * β n y‖
        ≤ ‖β n (npowPos y k * y) - β n (npowPos y k) * β n y‖ +
            ‖β n (npowPos y k) - npowPos (β n y) k‖ * ‖β n y‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
      _ ≤ ‖β n (npowPos y k * y) - β n (npowPos y k) * β n y‖ +
            ‖β n (npowPos y k) - npowPos (β n y) k‖ * ‖y‖ := by
          gcongr; exact hβc n y
      _ = _ := by ring

/-- Non-unital evaluation of a real polynomial $p \in \mathbb{R}[X]$ (dropping its constant
term) at $x \in A$. -/
@[expose] def polyEvalₙ {A : Type*} [NonUnitalRing A] [Module ℝ A] (p : ℝ[X]) (x : A) : A :=
  ∑ k ∈ Finset.range p.natDegree, p.coeff (k + 1) • npowPos x k

private lemma cfcₙ_npowPos {A : Type*} [NonUnitalCStarAlgebra A]
    {a : A} (ha : IsSelfAdjoint a) (k : ℕ) :
    cfcₙ (fun t : ℝ ↦ t ^ (k + 1)) a = npowPos a k := by
  induction k with
  | zero =>
    calc cfcₙ (fun t : ℝ ↦ t ^ 1) a = cfcₙ (fun t : ℝ ↦ t) a := cfcₙ_congr fun t _ ↦ pow_one t
      _ = a := cfcₙ_id' ℝ a ha
  | succ k ih =>
    calc cfcₙ (fun t : ℝ ↦ t ^ (k + 2)) a
        = cfcₙ (fun t : ℝ ↦ t ^ (k + 1) * t) a := cfcₙ_congr fun t _ ↦ pow_succ t (k + 1)
      _ = cfcₙ (fun t : ℝ ↦ t ^ (k + 1)) a * cfcₙ (fun t : ℝ ↦ t) a :=
          cfcₙ_mul (fun t : ℝ ↦ t ^ (k + 1)) (fun t : ℝ ↦ t) a (by fun_prop) (by simp)
            continuousOn_id rfl
      _ = npowPos a k * a := by rw [ih, cfcₙ_id' ℝ a ha]

private lemma cfcₙ_sum_range_npowPos {A : Type*} [NonUnitalCStarAlgebra A]
    {a : A} (ha : IsSelfAdjoint a) (c : ℕ → ℝ) (n : ℕ) :
    cfcₙ (fun t : ℝ ↦ ∑ k ∈ Finset.range n, c (k + 1) * t ^ (k + 1)) a =
      ∑ k ∈ Finset.range n, c (k + 1) • npowPos a k := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact cfcₙ_zero ℝ a
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    have hterm : cfcₙ (fun t : ℝ ↦ c (n + 1) * t ^ (n + 1)) a = c (n + 1) • npowPos a n := by
      have hsmul : (fun t : ℝ ↦ c (n + 1) * t ^ (n + 1)) =
          fun t : ℝ ↦ c (n + 1) • t ^ (n + 1) := rfl
      rw [hsmul, cfcₙ_smul (c (n + 1)) (fun t : ℝ ↦ t ^ (n + 1)) a (by fun_prop) (by simp),
        cfcₙ_npowPos ha n]
    rw [cfcₙ_add (fun t : ℝ ↦ ∑ k ∈ Finset.range n, c (k + 1) * t ^ (k + 1))
      (fun t : ℝ ↦ c (n + 1) * t ^ (n + 1)) a (by fun_prop)
      (by simp) (by fun_prop) (by simp), ih, hterm]

/-- For any self-adjoint $a \in A$ and $p \in \mathbb{R}[X]$ with $p(0) = 0$,
$\mathrm{cfc}_n(p, a) = \mathrm{polyEval}_n(p, a)$. -/
theorem cfcₙ_poly_eq_polyEvalₙ {A : Type*} [NonUnitalCStarAlgebra A]
    {a : A} (ha : IsSelfAdjoint a) (p : ℝ[X]) (hp0 : p.eval 0 = 0) :
    cfcₙ (fun t : ℝ ↦ p.eval t) a = polyEvalₙ p a := by
  have hc0 : p.coeff 0 = 0 := Polynomial.coeff_zero_eq_eval_zero p ▸ hp0
  have heval (t : ℝ) : p.eval t =
      ∑ k ∈ Finset.range p.natDegree, p.coeff (k + 1) * t ^ (k + 1) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self p.natDegree) t, Finset.sum_range_succ',
      hc0, zero_mul, add_zero]
  rw [cfcₙ_congr (fun t _ ↦ heval t)]
  exact cfcₙ_sum_range_npowPos ha (fun k ↦ p.coeff k) p.natDegree

/-- Uniform bound $\|\mathrm{cfc}_n(f, a) - \mathrm{polyEval}_n(p, a)\| \le \varepsilon$ when
$0 \le a$, $\|a\| \le K$, $p(0) = 0$, and $|p(t) - f(t)| \le \varepsilon$ on $[0, K]$. -/
lemma norm_cfcₙ_sub_polyEvalₙ_le {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a : A} (ha : 0 ≤ a) {K ε : ℝ} (haK : ‖a‖ ≤ K)
    {f : ℝ → ℝ} (hf : Continuous f) (hf0 : f 0 = 0)
    (p : ℝ[X]) (hp0 : p.eval 0 = 0) (hp : ∀ t ∈ Set.Icc (0 : ℝ) K, |p.eval t - f t| ≤ ε) :
    ‖cfcₙ f a - polyEvalₙ p a‖ ≤ ε := by
  have ha_sa : IsSelfAdjoint a := ha.isSelfAdjoint
  rw [← cfcₙ_poly_eq_polyEvalₙ ha_sa p hp0,
    ← cfcₙ_sub f (fun t : ℝ ↦ p.eval t) a hf.continuousOn hf0 (by fun_prop) hp0]
  refine norm_cfcₙ_le fun t ht ↦ ?_
  have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg a ha t ht
  have htK : t ≤ K := by
    have h1 := NonUnitalIsometricContinuousFunctionalCalculus.norm_quasispectrum_le a ht ha_sa
    rw [Real.norm_of_nonneg ht0] at h1
    exact h1.trans haK
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact hp t ⟨ht0, htK⟩

/-- Quantitative finitary approximate-commutation data for $\mathrm{cfc}_n(f, \cdot)$: given
continuous $f : \mathbb{R} \to \mathbb{R}$ with $f(0) = 0$, bound $K \ge 1$, and tolerance
$\delta > 0$, produces $d \in \mathbb{N}$ and $\eta > 0$ depending only on $(f, K, \delta)$ such
that $\|\alpha(\mathrm{cfc}_n(f, x)) - \mathrm{cfc}_n(f, \alpha(x))\| < \delta$ whenever
$0 \le x$, $\|x\| \le K$, and $\alpha$ is contractive CP with multiplicative defect $\le \eta$ on
the powers $x^{j+1} \cdot x$ ($j < d$). -/
theorem exists_approxEmbedding_cfcₙ_data {f : ℝ → ℝ} (hf : Continuous f) (hf0 : f 0 = 0)
    {K δ : ℝ} (hK1 : 1 ≤ K) (hδ : 0 < δ) :
    ∃ (d : ℕ) (η : ℝ), 0 < η ∧
      ∀ {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
        [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
        {x : A}, 0 ≤ x → ‖x‖ ≤ K → ∀ (α : A →CP B), IsContractiveCP α →
        (∀ j < d, ‖α (npowPos x j * x) - α (npowPos x j) * α x‖ ≤ η) →
        ‖α (cfcₙ f x) - cfcₙ f (α x)‖ < δ := by
  obtain ⟨p₀, hp₀⟩ :=
    exists_polynomial_near_of_continuousOn 0 K f hf.continuousOn (δ / 8) (by positivity)
  let p : ℝ[X] := p₀ - Polynomial.C (p₀.eval 0)
  have hp0 : p.eval 0 = 0 := by simp [p]
  have hp_approx : ∀ t ∈ Set.Icc (0 : ℝ) K, |p.eval t - f t| < δ / 4 := by
    intro t ht
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) K := ⟨le_rfl, zero_le_one.trans hK1⟩
    have h0 : |p₀.eval 0| < δ / 8 := by simpa [hf0] using hp₀ 0 h0_mem
    have ht' : |p₀.eval t - f t| < δ / 8 := hp₀ t ht
    have heq : p.eval t - f t = (p₀.eval t - f t) - p₀.eval 0 := by
      dsimp [p]; rw [Polynomial.eval_sub, Polynomial.eval_C, sub_right_comm]
    rw [heq]
    calc |(p₀.eval t - f t) - p₀.eval 0|
        ≤ |p₀.eval t - f t| + |p₀.eval 0| := abs_sub _ _
      _ < δ / 8 + δ / 8 := add_lt_add ht' h0
      _ = δ / 4 := by ring
  let d : ℕ := p.natDegree
  let Cp : ℝ := ∑ k ∈ Finset.range d, |p.coeff (k + 1)| * ((k : ℝ) * K ^ k)
  have hCp_nn : 0 ≤ Cp := Finset.sum_nonneg fun k _ ↦ by positivity
  let η : ℝ := δ / (4 * (Cp + 1))
  have hη : 0 < η := div_pos hδ (by positivity)
  refine ⟨d, η, hη, fun {A B} _ _ _ _ _ _ {x} hx hxK α hαc hmul ↦ ?_⟩
  have h1 : ‖cfcₙ f x - polyEvalₙ p x‖ ≤ δ / 4 :=
    norm_cfcₙ_sub_polyEvalₙ_le hx hxK hf hf0 p hp0 (fun t ht ↦ (hp_approx t ht).le)
  have h2 : ‖α (cfcₙ f x) - α (polyEvalₙ p x)‖ ≤ δ / 4 := by
    rw [← map_sub]; exact (hαc _).trans h1
  have h3 : ‖cfcₙ f (α x) - polyEvalₙ p (α x)‖ ≤ δ / 4 :=
    norm_cfcₙ_sub_polyEvalₙ_le (map_nonneg α hx) ((hαc x).trans hxK)
      hf hf0 p hp0 (fun t ht ↦ (hp_approx t ht).le)
  have hpow := norm_map_npowPos_sub_le α hαc hK1 hxK hη.le hmul
  have h4 : ‖α (polyEvalₙ p x) - polyEvalₙ p (α x)‖ ≤ δ / 4 := by
    have heq : α (polyEvalₙ p x) - polyEvalₙ p (α x) =
        ∑ k ∈ Finset.range d, p.coeff (k + 1) • (α (npowPos x k) - npowPos (α x) k) := by
      simp only [polyEvalₙ, d, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← IsScalarTower.algebraMap_smul (R := ℝ) (A := ℂ) (M := A), map_smul, smul_sub,
        IsScalarTower.algebraMap_smul (R := ℝ) (A := ℂ) (M := B)]
    rw [heq]
    calc ‖∑ k ∈ Finset.range d, p.coeff (k + 1) • (α (npowPos x k) - npowPos (α x) k)‖
        ≤ ∑ k ∈ Finset.range d, ‖p.coeff (k + 1) • (α (npowPos x k) - npowPos (α x) k)‖ :=
          norm_sum_le _ _
      _ = ∑ k ∈ Finset.range d, |p.coeff (k + 1)| * ‖α (npowPos x k) - npowPos (α x) k‖ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ k ∈ Finset.range d, |p.coeff (k + 1)| * ((k : ℝ) * K ^ k * η) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          exact mul_le_mul_of_nonneg_left (hpow k (Finset.mem_range.mp hk).le) (abs_nonneg _)
      _ = Cp * η := by
          dsimp [Cp]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ (Cp + 1) * η := mul_le_mul_of_nonneg_right (by linarith) hη.le
      _ = δ / 4 := by dsimp [η]; field_simp
  have hsplit : α (cfcₙ f x) - cfcₙ f (α x) =
      (α (cfcₙ f x) - α (polyEvalₙ p x)) + (α (polyEvalₙ p x) - polyEvalₙ p (α x)) -
      (cfcₙ f (α x) - polyEvalₙ p (α x)) := by abel
  rw [hsplit]
  calc ‖(α (cfcₙ f x) - α (polyEvalₙ p x)) + (α (polyEvalₙ p x) - polyEvalₙ p (α x)) -
          (cfcₙ f (α x) - polyEvalₙ p (α x))‖
      ≤ ‖α (cfcₙ f x) - α (polyEvalₙ p x)‖ + ‖α (polyEvalₙ p x) - polyEvalₙ p (α x)‖ +
          ‖cfcₙ f (α x) - polyEvalₙ p (α x)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < δ := by linarith

/-- Finitary approximate-commutation data specialized to functional cut-downs $(x - \mu)_+$. -/
theorem exists_approxEmbedding_cutDown_data {μ K δ : ℝ} (hμ : 0 ≤ μ) (hK1 : 1 ≤ K) (hδ : 0 < δ) :
    ∃ (d : ℕ) (η : ℝ), 0 < η ∧
      ∀ {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
        [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
        {x : A}, 0 ≤ x → ‖x‖ ≤ K → ∀ (α : A →CP B), IsContractiveCP α →
        (∀ j < d, ‖α (npowPos x j * x) - α (npowPos x j) * α x‖ ≤ η) →
        ‖α (CStarAlgebra.cutDown μ x) - CStarAlgebra.cutDown μ (α x)‖ < δ := by
  obtain ⟨d, η, hη, hbound⟩ := exists_approxEmbedding_cfcₙ_data (CStarAlgebra.continuous_cutFun μ)
    (CStarAlgebra.cutFun_zero_of_nonneg hμ) hK1 hδ
  exact ⟨d, η, hη, fun hx hxK α hαc hmul ↦ hbound hx hxK α hαc hmul⟩

/-- Asymptotic commutation $\lim_{n\to\infty}\|\beta_n(\mathrm{cfc}_n(f, y)) -
\mathrm{cfc}_n(f, \beta_n(y))\| = 0$ for continuous $f$ with $f(0) = 0$. -/
theorem tendsto_cfcₙ_sub_map_cfcₙ {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (β : ℕ → B →CP A) (hβc : ∀ n, IsContractiveCP (β n))
    (hβmul : ∀ u v : B, Tendsto (fun n ↦ ‖β n (u * v) - β n u * β n v‖) atTop (𝓝 0))
    {y : B} (hy : 0 ≤ y) {f : ℝ → ℝ} (hf : Continuous f) (hf0 : f 0 = 0) :
    Tendsto (fun n ↦ ‖β n (cfcₙ f y) - cfcₙ f (β n y)‖) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨d, η, hη, hbound⟩ :=
    exists_approxEmbedding_cfcₙ_data hf hf0 (le_max_left 1 ‖y‖) hε
  have hev : ∀ᶠ n in atTop, ∀ j ∈ Finset.range d,
      ‖β n (npowPos y j * y) - β n (npowPos y j) * β n y‖ < η :=
    (eventually_all_finset (Finset.range d)).mpr fun j _ ↦
      (tendsto_order.mp (hβmul (npowPos y j) y)).2 η hη
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact hbound hy (le_max_right 1 ‖y‖) (β n) (hβc n) fun j hj ↦
    (hN n hn j (Finset.mem_range.mpr hj)).le

/-- Asymptotic commutation
$\lim_{n\to\infty}\|\beta_n((y - \mu)_+) - (\beta_n(y) - \mu)_+\| = 0$. -/
theorem tendsto_cutDown_sub_map_cutDown {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (β : ℕ → B →CP A) (hβc : ∀ n, IsContractiveCP (β n))
    (hβmul : ∀ u v : B, Tendsto (fun n ↦ ‖β n (u * v) - β n u * β n v‖) atTop (𝓝 0))
    {y : B} (hy : 0 ≤ y) {μ : ℝ} (hμ : 0 ≤ μ) :
    Tendsto (fun n ↦ ‖β n (CStarAlgebra.cutDown μ y) - CStarAlgebra.cutDown μ (β n y)‖)
      atTop (𝓝 0) :=
  tendsto_cfcₙ_sub_map_cfcₙ β hβc hβmul hy (CStarAlgebra.continuous_cutFun μ)
    (CStarAlgebra.cutFun_zero_of_nonneg hμ)

/-- Eventual norm bound $\|\beta_n((y - \mu)_+) - (\beta_n(y) - \mu)_+\| < \theta$. -/
theorem eventually_cutDown_map_sub_lt {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (β : ℕ → B →CP A) (hβc : ∀ n, IsContractiveCP (β n))
    (hβmul : ∀ u v : B, Tendsto (fun n ↦ ‖β n (u * v) - β n u * β n v‖) atTop (𝓝 0))
    {y : B} (hy : 0 ≤ y) {μ θ : ℝ} (hμ : 0 ≤ μ) (hθ : 0 < θ) :
    ∀ᶠ n in atTop, ‖β n (CStarAlgebra.cutDown μ y) - CStarAlgebra.cutDown μ (β n y)‖ < θ :=
  (tendsto_order.mp (tendsto_cutDown_sub_map_cutDown β hβc hβmul hy hμ)).2 θ hθ

end NonUnitalPoly

/-! ### Part 2: Hereditary Corner Domination and Cuntz Semigroup Pullback Helpers -/

section CornerAndCuntzHelpers

/-- If $p \in A$ is a $*$-projection, $0 \le y$, and $y \le c \cdot p$ ($0 \le c$), then
$y \in p A p$. -/
theorem mem_corner_of_nonneg_le_smul {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {p : A} (hp : IsStarProjection p) {y : A} (hy : 0 ≤ y) {c : ℝ}
    (_hc : 0 ≤ c) (hyc : y ≤ c • p) : y ∈ hp.corner := by
  have h1mp_sa : IsSelfAdjoint (1 - p) := hp.one_sub.isSelfAdjoint
  have hconj1 : (1 - p) * y * (1 - p) ≤ (1 - p) * (c • p) * (1 - p) :=
    h1mp_sa.conjugate_le_conjugate hyc
  have hrhs0 : (1 - p) * (c • p) * (1 - p) = 0 := by
    rw [mul_smul_comm, smul_mul_assoc, hp.one_sub_mul_self, zero_mul, smul_zero]
  have h1y1 : (1 - p) * y * (1 - p) = 0 :=
    le_antisymm (hrhs0 ▸ hconj1) (h1mp_sa.conjugate_nonneg hy)
  have hy_le_norm : y ≤ ‖y‖ • (1 : A) := by
    have h := hy.isSelfAdjoint.le_algebraMap_norm_self
    rwa [Algebra.algebraMap_eq_smul_one] at h
  have hy2_le : y * y ≤ ‖y‖ • y := by
    have hconj_s := (CFC.sqrt_nonneg y).isSelfAdjoint.conjugate_le_conjugate hy_le_norm
    have hsz := CFC.sqrt_mul_sqrt_self y hy
    have h1 : CFC.sqrt y * y * CFC.sqrt y = y * y := by
      nth_rw 2 [← hsz]
      calc CFC.sqrt y * (CFC.sqrt y * CFC.sqrt y) * CFC.sqrt y
          = (CFC.sqrt y * CFC.sqrt y) * (CFC.sqrt y * CFC.sqrt y) := by noncomm_ring
        _ = y * y := by rw [hsz]
    have h2 : CFC.sqrt y * (‖y‖ • (1 : A)) * CFC.sqrt y = ‖y‖ • y := by
      rw [mul_smul_comm, smul_mul_assoc, mul_one, hsz]
    rw [h1, h2] at hconj_s
    exact hconj_s
  have h1y21 : (1 - p) * (y * y) * (1 - p) = 0 := by
    refine le_antisymm ?_ (h1mp_sa.conjugate_nonneg (by
      simpa only [hy.isSelfAdjoint.star_eq] using star_mul_self_nonneg y))
    calc (1 - p) * (y * y) * (1 - p)
        ≤ (1 - p) * (‖y‖ • y) * (1 - p) := h1mp_sa.conjugate_le_conjugate hy2_le
      _ = ‖y‖ • ((1 - p) * y * (1 - p)) := by rw [mul_smul_comm, smul_mul_assoc]
      _ = 0 := by rw [h1y1, smul_zero]
  have hy_1mp : y * (1 - p) = 0 := by
    rw [← norm_le_zero_iff]
    have hsq : ‖y * (1 - p)‖ ^ 2 = 0 := by
      rw [sq, ← CStarRing.norm_star_mul_self, star_mul, hy.isSelfAdjoint.star_eq,
        hp.one_sub.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc (1 - p) y y, h1y21, norm_zero]
    nlinarith [norm_nonneg (y * (1 - p))]
  have hyp : y * p = y := (sub_eq_zero.mp (by simpa [mul_sub] using hy_1mp)).symm
  have hpy : p * y = y := by
    simpa only [star_mul, hy.isSelfAdjoint.star_eq, hp.isSelfAdjoint.star_eq]
      using congrArg star hyp
  rw [hp.mem_corner_iff, hpy, hyp]

/-- Scalar domination $0 \le y \le c \cdot z$ with $0 < c$ implies $\langle y \rangle \le
\langle z \rangle$ in $\mathrm{W}(A)$. -/
theorem ofLevelOne_le_of_le_smul {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {y z : A} (hy : 0 ≤ y) {c : ℝ} (hc : 0 < c) (hyz : y ≤ c • z) :
    CuntzSemigroup.ofLevelOne y hy ≤ CuntzSemigroup.ofLevelOne z (by
      have h0 : (0 : A) ≤ c • z := hy.trans hyz
      have h1 := smul_le_smul_of_nonneg_left h0 (inv_nonneg.mpr hc.le)
      rwa [smul_zero, inv_smul_smul₀ hc.ne'] at h1) := by
  have hz : 0 ≤ z := by
    have h0 : (0 : A) ≤ c • z := hy.trans hyz
    have h1 := smul_le_smul_of_nonneg_left h0 (inv_nonneg.mpr hc.le)
    rwa [smul_zero, inv_smul_smul₀ hc.ne'] at h1
  rw [CuntzSemigroup.ofLevelOne_le_ofLevelOne_iff hy hz]
  refine (CStarAlgebra.CuntzSubequiv.of_le hy hyz).trans ?_
  have heq : star (Real.sqrt c • (1 : A)) * z * (Real.sqrt c • (1 : A)) = c • z := by
    simp [star_smul, smul_smul, Real.mul_self_sqrt hc.le]
  exact heq ▸ CStarAlgebra.cuntzSubequiv_star_mul_mul z (Real.sqrt c • (1 : A))

/-- Functional cut-downs commute with any non-unital $*$-algebra homomorphism. -/
theorem map_cutDown_of_nonneg {D A : Type*} [NonUnitalCStarAlgebra D] [PartialOrder D]
    [StarOrderedRing D] [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : D →⋆ₙₐ[ℂ] A) {x : D} (hx : 0 ≤ x) {μ : ℝ} (hμ : 0 ≤ μ) :
    φ (CStarAlgebra.cutDown μ x) = CStarAlgebra.cutDown μ (φ x) := by
  rw [CStarAlgebra.cutDown_def, CStarAlgebra.cutDown_def]
  exact NonUnitalStarAlgHom.map_cfcₙ φ (CStarAlgebra.cutFun μ) x
    (hf₀ := CStarAlgebra.cutFun_zero_of_nonneg hμ)

/-- Unpacks a finite sum inequality $\sum_{i < r} \langle u_i \rangle \le \sum_{j < s} \langle v_j
\rangle$ in $\mathrm{W}(B)$ into a rectangular matrix witness $W \in \mathrm{M}_{r, s}(B)$ with
$\|W \mathrm{diag}(v) W^* - \mathrm{diag}(u)\| < \theta$. -/
theorem exists_cstarMatrix_compression_of_sum_ofLevelOne_le {B : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {r s : ℕ} {u : Fin r → B} (hu : ∀ i, 0 ≤ u i)
    {v : Fin s → B} (hv : ∀ j, 0 ≤ v j)
    (hle : ∑ i : Fin r, CuntzSemigroup.ofLevelOne (u i) (hu i) ≤
      ∑ j : Fin s, CuntzSemigroup.ofLevelOne (v j) (hv j))
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ W : CStarMatrix (Fin r) (Fin s) B,
      ‖W * CStarMatrix.ofMatrix (Matrix.diagonal v) * W.conjTranspose -
        CStarMatrix.ofMatrix (Matrix.diagonal u)‖ < θ := by
  rw [CuntzSemigroup.sum_ofLevelOne, CuntzSemigroup.sum_ofLevelOne,
    CuntzSemigroup.ofMatrixPos_def, CuntzSemigroup.ofMatrixPos_def,
    CuntzSemigroup.mk_le_mk_iff] at hle
  obtain ⟨W, hW⟩ := hle θ hθ
  exact ⟨W, hW⟩

/-- Eventual Cuntz semigroup pullback of a diagonal matrix compression along an asymptotically
multiplicative sequence $\beta_n : B \to_{\mathrm{CP}} A$. -/
theorem eventually_sum_ofLevelOne_cutDown_map_le {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (β : ℕ → B →CP A) (hβc : ∀ n, IsContractiveCP (β n))
    (hβmul : ∀ x y : B, Tendsto (fun n ↦ ‖β n (x * y) - β n x * β n y‖) atTop (𝓝 0))
    {r s : ℕ} (W : CStarMatrix (Fin r) (Fin s) B)
    {u : Fin r → B} (hu : ∀ i, 0 ≤ u i) {v : Fin s → B} (hv : ∀ j, 0 ≤ v j)
    {θ : ℝ} (hθ : 0 < θ)
    (hW : ‖W * CStarMatrix.ofMatrix (Matrix.diagonal v) * W.conjTranspose -
      CStarMatrix.ofMatrix (Matrix.diagonal u)‖ < θ) :
    ∀ᶠ n in atTop,
      ∑ i : Fin r, CuntzSemigroup.ofLevelOne
        (CStarAlgebra.cutDown (2 * θ) (β n (u i)))
        (CStarAlgebra.cutDown_nonneg (2 * θ) (β n (u i))) ≤
      ∑ j : Fin s, CuntzSemigroup.ofLevelOne (β n (v j)) (map_nonneg (β n) (hv j)) := by
  classical
  let M : ℝ := (r : ℝ) ^ 2 * (s : ℝ) * (‖W‖ + 1) + 1
  have hM : 0 < M := by positivity
  let η : ℝ := θ / M
  have hη : 0 < η := div_pos hθ hM
  have hev1 : ∀ᶠ n in atTop, ∀ p ∈ Finset.univ ×ˢ Finset.univ,
      ‖β n (W p.1 p.2 * v p.2) - β n (W p.1 p.2) * β n (v p.2)‖ < η :=
    (eventually_all_finset (Finset.univ ×ˢ Finset.univ)).mpr fun p _ ↦
      (tendsto_order.mp (hβmul (W p.1 p.2) (v p.2))).2 η hη
  have hev2 : ∀ᶠ n in atTop, ∀ t ∈ (Finset.univ ×ˢ Finset.univ) ×ˢ Finset.univ,
      ‖β n ((W t.1.1 t.2 * v t.2) * star (W t.1.2 t.2)) -
        β n (W t.1.1 t.2 * v t.2) * β n (star (W t.1.2 t.2))‖ < η :=
    (eventually_all_finset ((Finset.univ ×ˢ Finset.univ) ×ˢ Finset.univ)).mpr fun t _ ↦
      (tendsto_order.mp (hβmul (W t.1.1 t.2 * v t.2) (star (W t.1.2 t.2)))).2 η hη
  filter_upwards [hev1, hev2] with n h1 h2
  refine sum_ofLevelOne_cutDown_map_le_of_diag_compression (β n) (hβc n) W hu hv hθ hW
    (fun i j ↦ (h1 (i, j) (Finset.mem_univ _)).le)
    (fun i i' j ↦ (h2 ((i, i'), j) (Finset.mem_univ _)).le) ?_
  calc (r : ℝ) ^ 2 * (s : ℝ) * (‖W‖ + 1) * η ≤ M * η :=
        mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) hη.le
    _ = θ := by dsimp [η]; field_simp

/-- Eventual Cuntz semigroup pullback of a diagonal matrix compression with simultaneous cut-down
$\tau \ge 0$ on the target entries. -/
theorem eventually_sum_ofLevelOne_cutDown_map_le_sum_cutDown {A B : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (β : ℕ → B →CP A) (hβc : ∀ n, IsContractiveCP (β n))
    (hβmul : ∀ x y : B, Tendsto (fun n ↦ ‖β n (x * y) - β n x * β n y‖) atTop (𝓝 0))
    {r s : ℕ} (W : CStarMatrix (Fin r) (Fin s) B)
    {u : Fin r → B} (hu : ∀ i, 0 ≤ u i) {v : Fin s → B} (hv : ∀ j, 0 ≤ v j)
    {θ τ : ℝ} (hθ : 0 < θ) (hτ : 0 ≤ τ)
    (hW : ‖W * CStarMatrix.ofMatrix (Matrix.diagonal v) * W.conjTranspose -
      CStarMatrix.ofMatrix (Matrix.diagonal u)‖ < θ)
    (hτ_small : ((r : ℝ) * (s : ℝ) * ‖W‖) ^ 2 * (s : ℝ) * τ ≤ θ) :
    ∀ᶠ n in atTop,
      ∑ i : Fin r, CuntzSemigroup.ofLevelOne
        (CStarAlgebra.cutDown (3 * θ) (β n (u i)))
        (CStarAlgebra.cutDown_nonneg (3 * θ) (β n (u i))) ≤
      ∑ j : Fin s, CuntzSemigroup.ofLevelOne
        (CStarAlgebra.cutDown τ (β n (v j)))
        (CStarAlgebra.cutDown_nonneg τ (β n (v j))) := by
  classical
  let M : ℝ := (r : ℝ) ^ 2 * (s : ℝ) * (‖W‖ + 1) + 1
  have hM : 0 < M := by positivity
  let η : ℝ := θ / M
  have hη : 0 < η := div_pos hθ hM
  have hev1 : ∀ᶠ n in atTop, ∀ p ∈ Finset.univ ×ˢ Finset.univ,
      ‖β n (W p.1 p.2 * v p.2) - β n (W p.1 p.2) * β n (v p.2)‖ < η :=
    (eventually_all_finset (Finset.univ ×ˢ Finset.univ)).mpr fun p _ ↦
      (tendsto_order.mp (hβmul (W p.1 p.2) (v p.2))).2 η hη
  have hev2 : ∀ᶠ n in atTop, ∀ t ∈ (Finset.univ ×ˢ Finset.univ) ×ˢ Finset.univ,
      ‖β n ((W t.1.1 t.2 * v t.2) * star (W t.1.2 t.2)) -
        β n (W t.1.1 t.2 * v t.2) * β n (star (W t.1.2 t.2))‖ < η :=
    (eventually_all_finset ((Finset.univ ×ˢ Finset.univ) ×ˢ Finset.univ)).mpr fun t _ ↦
      (tendsto_order.mp (hβmul (W t.1.1 t.2 * v t.2) (star (W t.1.2 t.2)))).2 η hη
  filter_upwards [hev1, hev2] with n h1 h2
  refine sum_ofLevelOne_cutDown_map_le_sum_cutDown_of_diag_compression (β n) (hβc n) W hu hv hθ hτ
    hW (fun i j ↦ (h1 (i, j) (Finset.mem_univ _)).le)
    (fun i i' j ↦ (h2 ((i, i'), j) (Finset.mem_univ _)).le) ?_ hτ_small
  calc (r : ℝ) ^ 2 * (s : ℝ) * (‖W‖ + 1) * η ≤ M * η :=
        mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) hη.le
    _ = θ := by dsimp [η]; field_simp

end CornerAndCuntzHelpers

end Papers.arxiv_2101_09881

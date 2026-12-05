module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabdolla Akishev, "On exact estimates of
   the order of approximation of functions of several variables in the anisotropic
   Lorentz-Zygmund space", arXiv:2106.07188, https://arxiv.org/abs/2106.07188, DOI:
   https://doi.org/10.62918/hjma.v4i1.51. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2106_07188.DiscreteSums
public import Papers.arxiv_2106_07188.MixedSequenceSpace

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Hyperbolic-Cross Index Sets and 1D Sequence-Norm Building Blocks

This helper module defines the hyperbolic-cross complement, boundary hyperplane, boundary slab,
active coordinate set, polynomial growth exponent, and admissible exponent predicate from
Section 1 of Gabdolla Akishev, *"On exact estimates of the order of approximation of functions of
several variables in the anisotropic Lorentz-Zygmund space"*, `arXiv:2106.07188v2`, together with
the one-dimensional tail, uniform splitting, and head-sum `eSeqNorm1D` estimates used in the
inductive proofs of Lemmas 3 and 4 under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_07188.hypCrossComplement`, `Papers.arxiv_2106_07188.hypCrossBoundary`,
  `Papers.arxiv_2106_07188.hypCrossBoundarySlab`, `Papers.arxiv_2106_07188.minRatio`,
  `Papers.arxiv_2106_07188.activeCoords`, `Papers.arxiv_2106_07188.setExponent`,
  `Papers.arxiv_2106_07188.IsAdmissibleExponent`.
* `Papers.arxiv_2106_07188.tail_eSeqNorm1D_le`,
  `Papers.arxiv_2106_07188.eSeqNorm1D_split_uniform`,
  `Papers.arxiv_2106_07188.eSeqNorm1D_head_growth_le`,
  `Papers.arxiv_2106_07188.eSeqNorm1D_head_equal_le`,
  `Papers.arxiv_2106_07188.eSeqNorm1D_head_decay_le`.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2106_07188

/-- Step hyperbolic-cross complement index set
$Y^m(n, \bar{\gamma}') = \{s \in \mathbb{Z}_+^m : \sum_j s_j \gamma'_j \ge n\}$
(real threshold). -/
def hypCrossComplement {m : ℕ} (n : ℝ) (γ' : Fin m → ℝ) : Set (Fin m → ℕ) :=
  { s | n ≤ ∑ j, (s j : ℝ) * γ' j }

/-- Membership characterization for `hypCrossComplement`. -/
@[simp, grind =]
theorem mem_hypCrossComplement {m : ℕ} {n : ℝ} {γ' : Fin m → ℝ} {s : Fin m → ℕ} :
    s ∈ hypCrossComplement n γ' ↔ n ≤ ∑ j, (s j : ℝ) * γ' j :=
  Iff.rfl

/-- Exact hyperbolic-cross boundary hyperplane
$\kappa^m(n, \bar{\gamma}) = \{s \in \mathbb{Z}_+^m : \sum_j s_j \gamma_j = n\}$. -/
def hypCrossBoundary {m : ℕ} (n : ℝ) (γ : Fin m → ℝ) : Set (Fin m → ℕ) :=
  { s | ∑ j, (s j : ℝ) * γ j = n }

/-- Membership characterization for `hypCrossBoundary`. -/
@[simp, grind =]
theorem mem_hypCrossBoundary {m : ℕ} {n : ℝ} {γ : Fin m → ℝ} {s : Fin m → ℕ} :
    s ∈ hypCrossBoundary n γ ↔ ∑ j, (s j : ℝ) * γ j = n :=
  Iff.rfl

/-- Hyperbolic-cross boundary slab
$\{s \in \mathbb{Z}_+^m : n \le \sum_j s_j \gamma_j < n + \gamma_0\}$ for `m ≥ 1`. -/
def hypCrossBoundarySlab {m : ℕ} (n : ℝ) (γ : Fin (m + 1) → ℝ) : Set (Fin (m + 1) → ℕ) :=
  { s | n ≤ ∑ j, (s j : ℝ) * γ j ∧ ∑ j, (s j : ℝ) * γ j < n + γ 0 }

/-- Membership characterization for `hypCrossBoundarySlab`. -/
@[simp, grind =]
theorem mem_hypCrossBoundarySlab {m : ℕ} {n : ℝ} {γ : Fin (m + 1) → ℝ}
    {s : Fin (m + 1) → ℕ} :
    s ∈ hypCrossBoundarySlab n γ ↔
      n ≤ ∑ j, (s j : ℝ) * γ j ∧ ∑ j, (s j : ℝ) * γ j < n + γ 0 :=
  Iff.rfl

/-- Minimal ratio $\delta = \min_j \gamma_j / \gamma'_j$ for `m ≥ 1`. -/
@[expose] noncomputable def minRatio {m : ℕ} (γ' γ : Fin (m + 1) → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j ↦ γ j / γ' j)

/-- Unfolding lemma for `minRatio`. -/
theorem minRatio_def {m : ℕ} (γ' γ : Fin (m + 1) → ℝ) :
    minRatio γ' γ = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ γ j / γ' j) :=
  rfl

/-- Every coordinate ratio `γ j / γ' j` is at least `minRatio γ' γ`. -/
theorem minRatio_le {m : ℕ} (γ' γ : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    minRatio γ' γ ≤ γ j / γ' j :=
  Finset.inf'_le (f := fun i ↦ γ i / γ' i) (Finset.mem_univ j)

/-- Set of active coordinates $A = \{j : \gamma_j / \gamma'_j = \minRatio(\gamma', \gamma)\}$. -/
@[expose] noncomputable def activeCoords {m : ℕ} (γ' γ : Fin (m + 1) → ℝ) :
    Finset (Fin (m + 1)) := by
  classical
  exact Finset.univ.filter fun j ↦ γ j / γ' j = minRatio γ' γ

/-- `activeCoords` is nonempty whenever `m + 1 ≥ 1`. -/
theorem activeCoords_nonempty {m : ℕ} (γ' γ : Fin (m + 1) → ℝ) :
    (activeCoords γ' γ).Nonempty := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ γ j / γ' j)
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm⟩⟩

/-- Membership characterization for `activeCoords`. -/
@[simp, grind =]
theorem mem_activeCoords {m : ℕ} {γ' γ : Fin (m + 1) → ℝ} {j : Fin (m + 1)} :
    j ∈ activeCoords γ' γ ↔ γ j / γ' j = minRatio γ' γ := by
  classical
  simp [activeCoords]

/-- The polynomial growth exponent
$\sum_{j \in A} \lambda_j + \sum_{j \in A \setminus \{j_1\}} \theta_j^{-1}$, where
$j_1 = \min A$. -/
@[expose] noncomputable def setExponent {m : ℕ} (A : Finset (Fin m)) (hA : A.Nonempty)
    (θ : Fin m → ℝ≥0∞) (lam : Fin m → ℝ) : ℝ :=
  ∑ j ∈ A, lam j + ∑ j ∈ A.erase (A.min' hA), (θ j)⁻¹.toReal

/-- Unfolding lemma for `setExponent`. -/
theorem setExponent_def {m : ℕ} (A : Finset (Fin m)) (hA : A.Nonempty)
    (θ : Fin m → ℝ≥0∞) (lam : Fin m → ℝ) :
    setExponent A hA θ lam =
      ∑ j ∈ A, lam j + ∑ j ∈ A.erase (A.min' hA), (θ j)⁻¹.toReal :=
  rfl

/-- When `A = {j₀}` is a singleton, `setExponent A hA θ lam = lam j₀`. -/
@[simp, grind =]
theorem setExponent_singleton {m : ℕ} (j₀ : Fin m) (θ : Fin m → ℝ≥0∞) (lam : Fin m → ℝ) :
    setExponent {j₀} (Finset.singleton_nonempty j₀) θ lam = lam j₀ := by
  have hmin : ({j₀} : Finset (Fin m)).min' (Finset.singleton_nonempty j₀) = j₀ := by simp
  rw [setExponent_def, hmin, Finset.sum_singleton, Finset.erase_singleton, Finset.sum_empty,
    add_zero]

/-- Sharp prefix admissibility condition for Lemma 3: for every active coordinate
$k \in A \setminus \{\min A\}$, when $\theta_k = \infty$ both $E(A_{< k}) \ge 0$ and
$\lambda_k \ge 0$ hold, and when $\theta_k < \infty$ both $E(A_{< k}) + \theta_k^{-1} > 0$ and
$\lambda_k + \theta_k^{-1} > 0$ hold. -/
def IsAdmissibleExponent {m : ℕ} (A : Finset (Fin m)) (hA : A.Nonempty)
    (θ : Fin m → ℝ≥0∞) (lam : Fin m → ℝ) : Prop :=
  ∀ k ∈ A.erase (A.min' hA),
    if θ k = ∞ then
      0 ≤ ∑ j ∈ A.filter (· < k), lam j +
            ∑ j ∈ (A.filter (· < k)).erase (A.min' hA), (θ j)⁻¹.toReal ∧
      0 ≤ lam k
    else
      0 < ∑ j ∈ A.filter (· < k), lam j +
            ∑ j ∈ (A.filter (· < k)).erase (A.min' hA), (θ j)⁻¹.toReal + (θ k)⁻¹.toReal ∧
      0 < lam k + (θ k)⁻¹.toReal

/-- Unfolding equivalence for `IsAdmissibleExponent`. -/
theorem isAdmissibleExponent_iff {m : ℕ} (A : Finset (Fin m)) (hA : A.Nonempty)
    (θ : Fin m → ℝ≥0∞) (lam : Fin m → ℝ) :
    IsAdmissibleExponent A hA θ lam ↔
      ∀ k ∈ A.erase (A.min' hA),
        if θ k = ∞ then
          0 ≤ ∑ j ∈ A.filter (· < k), lam j +
                ∑ j ∈ (A.filter (· < k)).erase (A.min' hA), (θ j)⁻¹.toReal ∧
          0 ≤ lam k
        else
          0 < ∑ j ∈ A.filter (· < k), lam j +
                ∑ j ∈ (A.filter (· < k)).erase (A.min' hA), (θ j)⁻¹.toReal + (θ k)⁻¹.toReal ∧
          0 < lam k + (θ k)⁻¹.toReal :=
  Iff.rfl

/-- When $|A| = 1$, `IsAdmissibleExponent` holds vacuously for every $\bar{\lambda}$. -/
theorem isAdmissibleExponent_of_card_one {m : ℕ} {A : Finset (Fin m)} {hA : A.Nonempty}
    (h1 : A.card = 1) (θ : Fin m → ℝ≥0∞) (lam : Fin m → ℝ) :
    IsAdmissibleExponent A hA θ lam := by
  intro k hk
  obtain ⟨j₀, rfl⟩ := Finset.card_eq_one.mp h1
  simp at hk

/-- When $|A| = 2$ with $A = \{j_1, j'\}$ and $j_1 < j'$, `IsAdmissibleExponent` reduces to
$\lambda_{j_1} \ge 0 \land \lambda_{j'} \ge 0$ when $\theta_{j'} = \infty$, and to
$\lambda_{j_1} + \theta_{j'}^{-1} > 0 \land \lambda_{j'} + \theta_{j'}^{-1} > 0$ when
$\theta_{j'} < \infty$. -/
theorem isAdmissibleExponent_iff_pair {m : ℕ} {A : Finset (Fin m)} {hA : A.Nonempty}
    {j₁ j' : Fin m} (h12 : j₁ < j') (hAeq : A = {j₁, j'})
    (θ : Fin m → ℝ≥0∞) (lam : Fin m → ℝ) :
    IsAdmissibleExponent A hA θ lam ↔
      if θ j' = ∞ then
        0 ≤ lam j₁ ∧ 0 ≤ lam j'
      else
        0 < lam j₁ + (θ j')⁻¹.toReal ∧ 0 < lam j' + (θ j')⁻¹.toReal := by
  subst hAeq
  have hmin : ({j₁, j'} : Finset (Fin m)).min' hA = j₁ := by
    rw [Finset.min'_eq_iff]
    refine ⟨by simp, fun y hy ↦ ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact le_rfl
    · rw [Finset.mem_singleton.mp hy']
      exact h12.le
  have herase : ({j₁, j'} : Finset (Fin m)).erase j₁ = {j'} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl⟩
      · exact absurd rfl hne
      · rfl
    · rintro rfl
      exact ⟨h12.ne', Or.inr rfl⟩
  have hfilt : ({j₁, j'} : Finset (Fin m)).filter (· < j') = {j₁} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hx⟩
      · rfl
      · exact absurd hx (lt_irrefl _)
    · rintro rfl
      exact ⟨Or.inl rfl, h12⟩
  have hfilt_erase : ({j₁} : Finset (Fin m)).erase j₁ = ∅ := by simp
  constructor
  · intro h
    have hk := h j' (by rw [hmin, herase]; simp)
    rw [hfilt, hmin, hfilt_erase] at hk
    simp only [Finset.sum_singleton, Finset.sum_empty, add_zero] at hk
    exact hk
  · intro h k hk
    rw [hmin, herase, Finset.mem_singleton] at hk
    subst hk
    rw [hfilt, hmin, hfilt_erase]
    simp only [Finset.sum_singleton, Finset.sum_empty, add_zero]
    exact h

/-- When $|A| = 2$ with $A = \{j_1, j'\}$ ($j_1 < j'$) and finite $\theta_{j'} < \infty$,
`IsAdmissibleExponent` is equivalent to
$\lambda_{j_1} + \theta_{j'}^{-1} > 0 \land \lambda_{j'} + \theta_{j'}^{-1} > 0$. -/
theorem isAdmissibleExponent_iff_pair_of_ne_top {m : ℕ} {A : Finset (Fin m)} {hA : A.Nonempty}
    {j₁ j' : Fin m} (h12 : j₁ < j') (hAeq : A = {j₁, j'})
    {θ : Fin m → ℝ≥0∞} (hθ' : θ j' ≠ ∞) (lam : Fin m → ℝ) :
    IsAdmissibleExponent A hA θ lam ↔
      0 < lam j₁ + (θ j')⁻¹.toReal ∧ 0 < lam j' + (θ j')⁻¹.toReal := by
  rw [isAdmissibleExponent_iff_pair h12 hAeq θ lam]
  simp [hθ']

/-- The zero exponent vector $\bar{\lambda} = 0$ is admissible for every nonempty active set $A$
and every $0 < \theta_j \le \infty$. -/
theorem isAdmissibleExponent_zero_lam {m : ℕ} (A : Finset (Fin m)) (hA : A.Nonempty)
    {θ : Fin m → ℝ≥0∞} (hθ : ∀ j, 0 < θ j) :
    IsAdmissibleExponent A hA θ (fun _ ↦ 0) := by
  intro k _
  split_ifs with htop
  · refine ⟨?_, le_rfl⟩
    simp only [Finset.sum_const_zero, zero_add]
    exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  · have hpos : 0 < (θ k)⁻¹.toReal := by
      rw [ENNReal.toReal_inv]
      exact inv_pos.mpr (ENNReal.toReal_pos (hθ k).ne' htop)
    refine ⟨?_, by linarith⟩
    simp only [Finset.sum_const_zero, zero_add]
    have hnn : 0 ≤ ∑ j ∈ (A.filter (· < k)).erase (A.min' hA), (θ j)⁻¹.toReal :=
      Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    linarith

/-- Two-sided bound for `(t + 1) ^ q * 2 ^ (-d * t)` on `[0, ∞)` when `0 < d`. -/
theorem two_rpow_neg_mul_rpow_le {d : ℝ} (hd : 0 < d) (q : ℝ) :
    ∃ M > 0, ∀ t : ℝ, 0 ≤ t → (2 : ℝ) ^ (-d * t) * (t + 1) ^ q ≤ M := by
  let N : ℕ := ⌈max q 0⌉₊
  let c : ℝ := d * Real.log 2
  have hc : 0 < c := mul_pos hd (Real.log_pos one_lt_two)
  refine ⟨(N.factorial : ℝ) / c ^ N * Real.exp c, by positivity, fun t ht ↦ ?_⟩
  have h1t : 1 ≤ t + 1 := by linarith
  have hqN : q ≤ (N : ℝ) := (le_max_left q 0).trans (Nat.le_ceil _)
  have hpowN : (t + 1) ^ q ≤ (t + 1) ^ N := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1t hqN
  have hexp := Real.pow_div_factorial_le_exp (x := c * (t + 1)) (by positivity) N
  rw [mul_pow, div_le_iff₀ (by positivity : (0 : ℝ) < N.factorial)] at hexp
  have htN : (t + 1) ^ N ≤ ((N.factorial : ℝ) / c ^ N * Real.exp c) * (2 : ℝ) ^ (d * t) := by
    have hct : Real.exp (c * (t + 1)) = Real.exp c * (2 : ℝ) ^ (d * t) := by
      have h1 : c * t = Real.log 2 * (d * t) := by dsimp [c]; ring
      rw [mul_add, mul_one, add_comm (c * t) c, Real.exp_add, h1, Real.rpow_def_of_pos two_pos]
    rw [hct] at hexp
    have hdiv : (t + 1) ^ N ≤ Real.exp c * (2 : ℝ) ^ (d * t) * (N.factorial : ℝ) / c ^ N := by
      rwa [le_div_iff₀' (by positivity : 0 < c ^ N)]
    calc (t + 1) ^ N
        ≤ Real.exp c * (2 : ℝ) ^ (d * t) * (N.factorial : ℝ) / c ^ N := hdiv
      _ = ((N.factorial : ℝ) / c ^ N * Real.exp c) * (2 : ℝ) ^ (d * t) := by ring
  calc (2 : ℝ) ^ (-d * t) * (t + 1) ^ q
      ≤ (2 : ℝ) ^ (-d * t) * (t + 1) ^ N := by gcongr
    _ ≤ (2 : ℝ) ^ (-d * t) * (((N.factorial : ℝ) / c ^ N * Real.exp c) * (2 : ℝ) ^ (d * t)) := by
        gcongr
    _ = ((N.factorial : ℝ) / c ^ N * Real.exp c) * ((2 : ℝ) ^ (-d * t) * (2 : ℝ) ^ (d * t)) := by
        ring
    _ = (N.factorial : ℝ) / c ^ N * Real.exp c := by
        rw [← Real.rpow_add two_pos]
        simp

/-- One-dimensional tail bound: for $\alpha > 0$, $\gamma', \gamma > 0$, $\lambda \in \mathbb{R}$,
$\theta \in (0, \infty]$, there exists $C > 0$ such that for all $t \ge 0$,
$\|(2^{-s\gamma\alpha}(s+1)^\lambda)_{s \ge t/\gamma'}\|_{\ell_\theta} \le
C 2^{-t(\gamma/\gamma')\alpha}(t+1)^\lambda$. -/
theorem tail_eSeqNorm1D_le {γ' γ α : ℝ} (hγ' : 0 < γ') (hγ : 0 < γ) (hα : 0 < α)
    {θ : ℝ≥0∞} (hθ : 0 < θ) (lam : ℝ) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      eSeqNorm1D θ (fun s ↦
        if t ≤ (s : ℝ) * γ' then
          ENNReal.ofReal ((2 : ℝ) ^ (-(s : ℝ) * γ * α) * ((s : ℝ) + 1) ^ lam)
        else 0) ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (-t * (γ / γ') * α) * (t + 1) ^ lam) := by
  let δ := γ * α
  have hδ : 0 < δ := mul_pos hγ hα
  let a₀ : ℝ := min (1 / γ') 1
  let b₁ : ℝ := 1 / γ' + 2
  let K₁ : ℝ := max (a₀ ^ lam) (b₁ ^ lam)
  have ha₀ : 0 < a₀ := lt_min (by positivity) zero_lt_one
  have hb₁ : 0 < b₁ := by positivity
  have hK₁ : 0 < K₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hpow_step : ∀ (t : ℝ) (ht : 0 ≤ t) (k : ℕ),
      (((⌈t / γ'⌉₊ + k : ℕ) : ℝ) + 1) ^ lam ≤
        K₁ * (t + 1) ^ lam * ((k : ℝ) + 1) ^ |lam| := by
    intro t ht k
    let n₀ := ⌈t / γ'⌉₊
    have hn₀_ge : t / γ' ≤ (n₀ : ℝ) := Nat.le_ceil _
    have hn₀_lt : (n₀ : ℝ) < t / γ' + 1 := Nat.ceil_lt_add_one (by positivity)
    have hs_lo : a₀ * (t + 1) ≤ ((n₀ + k : ℕ) : ℝ) + 1 := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1 : a₀ ≤ 1 / γ' := min_le_left _ _
      have h2 : a₀ ≤ 1 := min_le_right _ _
      have hmul : a₀ * t ≤ t / γ' := by
        calc a₀ * t ≤ (1 / γ') * t := mul_le_mul_of_nonneg_right h1 ht
          _ = t / γ' := by ring
      push_cast
      linarith
    have hs_hi_base : (n₀ : ℝ) + 1 ≤ b₁ * (t + 1) := by
      have h1 : 1 / γ' ≤ b₁ := by dsimp [b₁]; linarith
      have h2 : 2 ≤ b₁ := by dsimp [b₁]; linarith [(show 0 ≤ 1 / γ' by positivity)]
      have hmul : t / γ' ≤ b₁ * t := by
        calc t / γ' = (1 / γ') * t := by ring
          _ ≤ b₁ * t := mul_le_mul_of_nonneg_right h1 ht
      linarith
    have hs_hi : ((n₀ + k : ℕ) : ℝ) + 1 ≤ (b₁ * (t + 1)) * ((k : ℝ) + 1) := by
      push_cast
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1 : (n₀ : ℝ) + (k : ℝ) + 1 ≤ ((n₀ : ℝ) + 1) * ((k : ℝ) + 1) := by
        nlinarith [(Nat.cast_nonneg n₀ : (0 : ℝ) ≤ n₀)]
      exact h1.trans (mul_le_mul_of_nonneg_right hs_hi_base (by positivity))
    rcases le_or_gt 0 lam with hlam | hlam
    · calc (((n₀ + k : ℕ) : ℝ) + 1) ^ lam
          ≤ ((b₁ * (t + 1)) * ((k : ℝ) + 1)) ^ lam :=
            Real.rpow_le_rpow (by positivity) hs_hi hlam
        _ = (b₁ ^ lam * (t + 1) ^ lam) * ((k : ℝ) + 1) ^ lam := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow hb₁.le (by positivity)]
        _ ≤ (K₁ * (t + 1) ^ lam) * ((k : ℝ) + 1) ^ |lam| := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
              (Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
                (le_abs_self lam)) (by positivity) (by positivity)
    · have hlam0 : lam ≤ 0 := hlam.le
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      calc (((n₀ + k : ℕ) : ℝ) + 1) ^ lam
          ≤ (a₀ * (t + 1)) ^ lam :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hs_lo hlam0
        _ = a₀ ^ lam * (t + 1) ^ lam := Real.mul_rpow ha₀.le (by positivity)
        _ ≤ (K₁ * (t + 1) ^ lam) * 1 := by
            rw [mul_one]
            gcongr
            exact le_max_left _ _
        _ ≤ (K₁ * (t + 1) ^ lam) * ((k : ℝ) + 1) ^ |lam| := by
            gcongr
            exact Real.one_le_rpow hk1 (abs_nonneg lam)
  rcases le_or_gt 1 θ with h1θ | hθ1
  · have hsum_k : Summable (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℝ) * δ) * ((k : ℝ) + 1) ^ |lam|) :=
      summable_two_rpow_neg_mul_rpow hδ |lam|
    let S₁ := ∑' k : ℕ, (2 : ℝ) ^ (-(k : ℝ) * δ) * ((k : ℝ) + 1) ^ |lam|
    have hS₁ : 0 < S₁ := by
      have h0 := hsum_k.le_tsum 0 fun _ _ ↦ by positivity
      simp only [Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, zero_add, Real.one_rpow,
        mul_one] at h0
      linarith
    refine ⟨K₁ * S₁, by positivity, fun t ht ↦ ?_⟩
    refine (eSeqNorm1D_le_of_le zero_lt_one h1θ _).trans ?_
    rw [eSeqNorm1D_one]
    let n₀ := ⌈t / γ'⌉₊
    have hsplit_tsum :
        (∑' s : ℕ, if t ≤ (s : ℝ) * γ' then
            ENNReal.ofReal ((2 : ℝ) ^ (-(s : ℝ) * γ * α) * ((s : ℝ) + 1) ^ lam) else 0) ≤
        ∑' k : ℕ, ENNReal.ofReal ((K₁ * (2 : ℝ) ^ (-t * (γ / γ') * α) * (t + 1) ^ lam) *
          ((2 : ℝ) ^ (-(k : ℝ) * δ) * ((k : ℝ) + 1) ^ |lam|)) := by
      have hle : (∑' s : ℕ, if t ≤ (s : ℝ) * γ' then
            ENNReal.ofReal ((2 : ℝ) ^ (-(s : ℝ) * γ * α) * ((s : ℝ) + 1) ^ lam) else 0) ≤
          ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((n₀ + k : ℕ) : ℝ) * γ * α) *
            (((n₀ + k : ℕ) : ℝ) + 1) ^ lam) := by
        refine CompleteLattice.summable.tsum_le_of_sum_le fun S ↦ ?_
        let g : ℕ → ℝ≥0∞ := fun s ↦
          ENNReal.ofReal ((2 : ℝ) ^ (-(s : ℝ) * γ * α) * ((s : ℝ) + 1) ^ lam)
        have hS1 : ∑ s ∈ S, (if t ≤ (s : ℝ) * γ' then g s else 0) ≤
            ∑ s ∈ S.filter (fun s ↦ n₀ ≤ s), g s := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun s _ ↦ ?_
          by_cases hs : t ≤ (s : ℝ) * γ'
          · have hns : n₀ ≤ s := Nat.ceil_le.mpr ((div_le_iff₀ hγ').mpr hs)
            simp [hs, hns]
          · simp [hs]
        have hS2 : ∑ s ∈ S.filter (fun s ↦ n₀ ≤ s), g s =
            ∑ k ∈ (S.filter (fun s ↦ n₀ ≤ s)).image (fun s ↦ s - n₀), g (n₀ + k) := by
          rw [Finset.sum_image (fun a ha b hb hab ↦ by
            simp only [Finset.mem_coe, Finset.mem_filter] at ha hb; omega)]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          simp only [Finset.mem_filter] at hs
          congr 1; omega
        refine hS1.trans (hS2 ▸ sum_le_tsum _)
      refine hle.trans (tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal ?_)
      have hexp : (2 : ℝ) ^ (-((n₀ + k : ℕ) : ℝ) * γ * α) ≤
          (2 : ℝ) ^ (-t * (γ / γ') * α) * (2 : ℝ) ^ (-(k : ℝ) * δ) := by
        rw [← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        push_cast
        have hn₀_div : t / γ' ≤ (n₀ : ℝ) := Nat.le_ceil _
        have h1 : -((n₀ : ℝ) + (k : ℝ)) * γ * α ≤ -(t / γ' + (k : ℝ)) * γ * α := by
          nlinarith [mul_pos hγ hα]
        have h2 : -(t / γ' + (k : ℝ)) * γ * α = -t * (γ / γ') * α + -(k : ℝ) * δ := by
          dsimp [δ]; field_simp [hγ'.ne']; ring
        linarith
      have hk_pow := hpow_step t ht k
      calc (2 : ℝ) ^ (-((n₀ + k : ℕ) : ℝ) * γ * α) * (((n₀ + k : ℕ) : ℝ) + 1) ^ lam
          ≤ ((2 : ℝ) ^ (-t * (γ / γ') * α) * (2 : ℝ) ^ (-(k : ℝ) * δ)) *
              (K₁ * (t + 1) ^ lam * ((k : ℝ) + 1) ^ |lam|) :=
            mul_le_mul hexp hk_pow (by positivity) (by positivity)
        _ = (K₁ * (2 : ℝ) ^ (-t * (γ / γ') * α) * (t + 1) ^ lam) *
              ((2 : ℝ) ^ (-(k : ℝ) * δ) * ((k : ℝ) + 1) ^ |lam|) := by ring
    refine hsplit_tsum.trans ?_
    have hconst_nn : 0 ≤ K₁ * (2 : ℝ) ^ (-t * (γ / γ') * α) * (t + 1) ^ lam := by positivity
    simp_rw [ENNReal.ofReal_mul hconst_nn]
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum_k,
      ← ENNReal.ofReal_mul hconst_nn]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by dsimp [S₁]; ring))
  · have hθtop : θ ≠ ∞ := hθ1.ne_top
    have hp : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hθtop
    have hsum_k : Summable (fun k : ℕ ↦
        (2 : ℝ) ^ (-(k : ℝ) * (δ * θ.toReal)) * ((k : ℝ) + 1) ^ (|lam| * θ.toReal)) :=
      summable_two_rpow_neg_mul_rpow (mul_pos hδ hp) (|lam| * θ.toReal)
    let S_p := ∑' k : ℕ,
      (2 : ℝ) ^ (-(k : ℝ) * (δ * θ.toReal)) * ((k : ℝ) + 1) ^ (|lam| * θ.toReal)
    have hSp : 0 < S_p := by
      have h0 := hsum_k.le_tsum 0 fun _ _ ↦ by positivity
      simp only [Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, zero_add, Real.one_rpow,
        mul_one] at h0
      linarith
    refine ⟨K₁ * S_p ^ (1 / θ.toReal), by positivity, fun t ht ↦ ?_⟩
    rw [eSeqNorm1D_eq_tsum_rpow hθ.ne' hθtop]
    let n₀ := ⌈t / γ'⌉₊
    have hshift : (∑' s : ℕ, (if t ≤ (s : ℝ) * γ' then
          ENNReal.ofReal ((2 : ℝ) ^ (-(s : ℝ) * γ * α) * ((s : ℝ) + 1) ^ lam) else 0) ^ θ.toReal) ≤
        ∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (-((n₀ + k : ℕ) : ℝ) * γ * α) *
          (((n₀ + k : ℕ) : ℝ) + 1) ^ lam)) ^ θ.toReal := by
      refine CompleteLattice.summable.tsum_le_of_sum_le fun S ↦ ?_
      let g : ℕ → ℝ≥0∞ := fun s ↦
        (ENNReal.ofReal ((2 : ℝ) ^ (-(s : ℝ) * γ * α) * ((s : ℝ) + 1) ^ lam)) ^ θ.toReal
      have hS1 : ∑ s ∈ S, (if t ≤ (s : ℝ) * γ' then
            ENNReal.ofReal ((2 : ℝ) ^ (-(s : ℝ) * γ * α) * ((s : ℝ) + 1) ^ lam) else 0) ^
              θ.toReal ≤
          ∑ s ∈ S.filter (fun s ↦ n₀ ≤ s), g s := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun s _ ↦ ?_
        by_cases hs : t ≤ (s : ℝ) * γ'
        · have hns : n₀ ≤ s := Nat.ceil_le.mpr ((div_le_iff₀ hγ').mpr hs)
          simp [g, hs, hns]
        · simp [hs, ENNReal.zero_rpow_of_pos hp]
      have hS2 : ∑ s ∈ S.filter (fun s ↦ n₀ ≤ s), g s =
          ∑ k ∈ (S.filter (fun s ↦ n₀ ≤ s)).image (fun s ↦ s - n₀), g (n₀ + k) := by
        rw [Finset.sum_image (fun a ha b hb hab ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter] at ha hb; omega)]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        simp only [Finset.mem_filter] at hs
        congr 1; omega
      refine hS1.trans (hS2 ▸ sum_le_tsum _)
    have hterm_le : ∀ k : ℕ,
        (ENNReal.ofReal ((2 : ℝ) ^ (-((n₀ + k : ℕ) : ℝ) * γ * α) *
          (((n₀ + k : ℕ) : ℝ) + 1) ^ lam)) ^ θ.toReal ≤
        ENNReal.ofReal ((K₁ * (2 : ℝ) ^ (-t * (γ / γ') * α) * (t + 1) ^ lam) ^ θ.toReal) *
          ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * (δ * θ.toReal)) *
            ((k : ℝ) + 1) ^ (|lam| * θ.toReal)) := fun k ↦ by
      have hexp : (2 : ℝ) ^ (-((n₀ + k : ℕ) : ℝ) * γ * α) ≤
          (2 : ℝ) ^ (-t * (γ / γ') * α) * (2 : ℝ) ^ (-(k : ℝ) * δ) := by
        rw [← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        push_cast
        have hn₀_div : t / γ' ≤ (n₀ : ℝ) := Nat.le_ceil _
        have h1 : -((n₀ : ℝ) + (k : ℝ)) * γ * α ≤ -(t / γ' + (k : ℝ)) * γ * α := by
          nlinarith [mul_pos hγ hα]
        have h2 : -(t / γ' + (k : ℝ)) * γ * α = -t * (γ / γ') * α + -(k : ℝ) * δ := by
          dsimp [δ]; field_simp [hγ'.ne']; ring
        linarith
      have hbase_le : (2 : ℝ) ^ (-((n₀ + k : ℕ) : ℝ) * γ * α) * (((n₀ + k : ℕ) : ℝ) + 1) ^ lam ≤
          (K₁ * (2 : ℝ) ^ (-t * (γ / γ') * α) * (t + 1) ^ lam) *
            ((2 : ℝ) ^ (-(k : ℝ) * δ) * ((k : ℝ) + 1) ^ |lam|) := by
        calc (2 : ℝ) ^ (-((n₀ + k : ℕ) : ℝ) * γ * α) * (((n₀ + k : ℕ) : ℝ) + 1) ^ lam
            ≤ ((2 : ℝ) ^ (-t * (γ / γ') * α) * (2 : ℝ) ^ (-(k : ℝ) * δ)) *
                (K₁ * (t + 1) ^ lam * ((k : ℝ) + 1) ^ |lam|) :=
              mul_le_mul hexp (hpow_step t ht k) (by positivity) (by positivity)
          _ = (K₁ * (2 : ℝ) ^ (-t * (γ / γ') * α) * (t + 1) ^ lam) *
                ((2 : ℝ) ^ (-(k : ℝ) * δ) * ((k : ℝ) + 1) ^ |lam|) := by ring
      have hrpow := Real.rpow_le_rpow (by positivity) hbase_le hp.le
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (hrpow.trans_eq ?_)
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul two_pos.le, ← Real.rpow_mul (by positivity)]
      ring_nf
    have htsum_bound :
        (∑' s : ℕ, (if t ≤ (s : ℝ) * γ' then
          ENNReal.ofReal ((2 : ℝ) ^ (-(s : ℝ) * γ * α) * ((s : ℝ) + 1) ^ lam) else 0) ^
            θ.toReal) ≤
        ENNReal.ofReal ((K₁ * (2 : ℝ) ^ (-t * (γ / γ') * α) * (t + 1) ^ lam) ^ θ.toReal *
          S_p) := by
      refine hshift.trans ((tsum_le_tsum hterm_le).trans ?_)
      rw [ENNReal.tsum_mul_left,
        ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum_k,
        ← ENNReal.ofReal_mul (by positivity)]
    calc (∑' s : ℕ, (if t ≤ (s : ℝ) * γ' then
            ENNReal.ofReal ((2 : ℝ) ^ (-(s : ℝ) * γ * α) * ((s : ℝ) + 1) ^ lam) else 0) ^
              θ.toReal) ^
            (1 / θ.toReal)
        ≤ (ENNReal.ofReal ((K₁ * (2 : ℝ) ^ (-t * (γ / γ') * α) * (t + 1) ^ lam) ^ θ.toReal *
            S_p)) ^ (1 / θ.toReal) :=
          ENNReal.rpow_le_rpow htsum_bound (by positivity)
      _ = ENNReal.ofReal (((K₁ * (2 : ℝ) ^ (-t * (γ / γ') * α) * (t + 1) ^ lam) ^ θ.toReal *
            S_p) ^ (1 / θ.toReal)) :=
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)
      _ = ENNReal.ofReal (K₁ * S_p ^ (1 / θ.toReal) * (2 : ℝ) ^ (-t * (γ / γ') * α) *
            (t + 1) ^ lam) := by
          rw [Real.mul_rpow (by positivity) hSp.le, ← Real.rpow_mul (by positivity),
            mul_one_div_cancel hp.ne', Real.rpow_one]
          ring_nf

/-- Explicit-constant 2-piece split for `eSeqNorm1D θ`. -/
theorem eSeqNorm1D_split_uniform {θ : ℝ≥0∞} (hθ : 0 < θ) :
    ∃ K > 0, ∀ (u v : ℕ → ℝ≥0∞) (N : ℕ),
      (∀ s, N ≤ s → u s = 0) → (∀ s, s < N → v s = 0) →
      eSeqNorm1D θ (fun s ↦ if s < N then u s else v s) ≤
        ENNReal.ofReal K * (eSeqNorm1D θ u + eSeqNorm1D θ v) := by
  rcases le_or_gt 1 θ with h1θ | hθ1
  · refine ⟨1, zero_lt_one, fun u v N hu hv ↦ ?_⟩
    have huv : (fun s ↦ if s < N then u s else v s) = u + v := by
      ext s
      by_cases hs : s < N
      · simp [hs, hv s hs]
      · push Not at hs; simp [not_lt.mpr hs, hu s hs]
    rw [huv, ENNReal.ofReal_one, one_mul, eSeqNorm1D_def, eSeqNorm1D_def, eSeqNorm1D_def]
    exact MeasureTheory.eLpNorm_add_le h1θ
  · have hθtop : θ ≠ ∞ := hθ1.ne_top
    have hp : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hθtop
    refine ⟨2 ^ (1 / θ.toReal), by positivity, fun u v N hu hv ↦ ?_⟩
    have huv : (fun s ↦ if s < N then u s else v s) = fun s ↦ u s + v s := by
      ext s
      by_cases hs : s < N
      · simp [hs, hv s hs]
      · push Not at hs; simp [not_lt.mpr hs, hu s hs]
    rw [huv, eSeqNorm1D_eq_tsum_rpow hθ.ne' hθtop, eSeqNorm1D_eq_tsum_rpow hθ.ne' hθtop,
      eSeqNorm1D_eq_tsum_rpow hθ.ne' hθtop]
    have hterm : ∀ s : ℕ, (u s + v s) ^ θ.toReal = u s ^ θ.toReal + v s ^ θ.toReal := fun s ↦ by
      by_cases hs : s < N
      · simp [hv s hs, ENNReal.zero_rpow_of_pos hp]
      · push Not at hs; simp [hu s hs, ENNReal.zero_rpow_of_pos hp]
    simp_rw [hterm]
    rw [tsum_add]
    have hsum_le : ∑' s, u s ^ θ.toReal + ∑' s, v s ^ θ.toReal ≤
        2 * max (∑' s, u s ^ θ.toReal) (∑' s, v s ^ θ.toReal) := by
      calc ∑' s, u s ^ θ.toReal + ∑' s, v s ^ θ.toReal
          ≤ max (∑' s, u s ^ θ.toReal) (∑' s, v s ^ θ.toReal) +
              max (∑' s, u s ^ θ.toReal) (∑' s, v s ^ θ.toReal) :=
            add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * max (∑' s, u s ^ θ.toReal) (∑' s, v s ^ θ.toReal) := (two_mul _).symm
    calc (∑' s, u s ^ θ.toReal + ∑' s, v s ^ θ.toReal) ^ (1 / θ.toReal)
        ≤ (2 * max (∑' s, u s ^ θ.toReal) (∑' s, v s ^ θ.toReal)) ^ (1 / θ.toReal) :=
          ENNReal.rpow_le_rpow hsum_le (by positivity)
      _ = (2 : ℝ≥0∞) ^ (1 / θ.toReal) *
            (max (∑' s, u s ^ θ.toReal) (∑' s, v s ^ θ.toReal)) ^ (1 / θ.toReal) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = ENNReal.ofReal (2 ^ (1 / θ.toReal)) *
            max ((∑' s, u s ^ θ.toReal) ^ (1 / θ.toReal))
              ((∑' s, v s ^ θ.toReal) ^ (1 / θ.toReal)) := by
          have h2eq : (2 : ℝ≥0∞) ^ (1 / θ.toReal) = ENNReal.ofReal (2 ^ (1 / θ.toReal)) := by
            rw [← ENNReal.ofReal_rpow_of_nonneg zero_le_two (by positivity)]
            simp
          rw [h2eq]
          congr 1
          rcases le_total (∑' s, u s ^ θ.toReal) (∑' s, v s ^ θ.toReal) with h | h
          · rw [max_eq_right h, max_eq_right (ENNReal.rpow_le_rpow h (by positivity))]
          · rw [max_eq_left h, max_eq_left (ENNReal.rpow_le_rpow h (by positivity))]
      _ ≤ ENNReal.ofReal (2 ^ (1 / θ.toReal)) *
            ((∑' s, u s ^ θ.toReal) ^ (1 / θ.toReal) +
              (∑' s, v s ^ θ.toReal) ^ (1 / θ.toReal)) := by
          gcongr
          exact max_le le_self_add le_add_self

private lemma tsum_ite_lt_rpow_eq_sum_range {N : ℕ} {f : ℕ → ℝ≥0∞} {r : ℝ} (hr : 0 < r) :
    (∑' s : ℕ, (if s < N then f s else 0) ^ r) = ∑ s ∈ Finset.range N, f s ^ r := by
  rw [tsum_eq_sum (s := Finset.range N)]
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_range] at hs
    simp [hs]
  · intro s hs
    rw [Finset.mem_range] at hs
    simp [hs, ENNReal.zero_rpow_of_pos hr]

/-- Abstract 1D head-sum bound in the growth regime (`β > 0`): if for `s < ⌈t / γ'⌉₊`,
`f t s ≤ ENNReal.ofReal (A t * (2 ^ (s * γ' * β) * (s + 1) ^ q * (t - s * γ' + 1) ^ p))`,
then `eSeqNorm1D θ (fun s ↦ if s < ⌈t / γ'⌉₊ then f t s else 0)` is bounded by
`ENNReal.ofReal (C * A t * 2 ^ (t * β) * (t + 1) ^ q)` when `0 ≤ A t`. -/
theorem eSeqNorm1D_head_growth_le {γ' β : ℝ} (hγ' : 0 < γ') (hβ : 0 < β)
    {θ : ℝ≥0∞} (hθ : 0 < θ) (p q : ℝ) :
    ∃ C > 0, ∀ (t A : ℝ) (_ht : 0 ≤ t) (_hA : 0 ≤ A) (f : ℕ → ℝ≥0∞),
      (∀ s, s < ⌈t / γ'⌉₊ → f s ≤ ENNReal.ofReal (A *
        ((2 : ℝ) ^ ((s : ℝ) * γ' * β) * ((s : ℝ) + 1) ^ q *
          (t - (s : ℝ) * γ' + 1) ^ p))) →
      eSeqNorm1D θ (fun s ↦ if s < ⌈t / γ'⌉₊ then f s else 0) ≤
        ENNReal.ofReal (C * A * (2 : ℝ) ^ (t * β) * (t + 1) ^ q) := by
  rcases eq_or_ne θ ∞ with rfl | hntop
  · obtain ⟨C_g, hC_g, hgrow⟩ := sum_lt_real_growth hγ' hβ p q
    refine ⟨C_g, hC_g, fun t A ht hA f hf ↦ ?_⟩
    rw [eSeqNorm1D_top]
    refine iSup_le fun s ↦ ?_
    by_cases hs : s < ⌈t / γ'⌉₊
    · rw [ite_eq_left hs]
      have hnonneg : ∀ s' ∈ Finset.range ⌈t / γ'⌉₊,
          0 ≤ (2 : ℝ) ^ ((s' : ℝ) * γ' * β) * ((s' : ℝ) + 1) ^ q *
            (t - (s' : ℝ) * γ' + 1) ^ p := fun s' hs' ↦ by
        rw [Finset.mem_range, Nat.lt_ceil, lt_div_iff₀ hγ'] at hs'
        have hpos : 0 ≤ t - (s' : ℝ) * γ' + 1 := by linarith
        positivity
      refine (hf s hs).trans (ENNReal.ofReal_le_ofReal ?_)
      calc A * ((2 : ℝ) ^ ((s : ℝ) * γ' * β) * ((s : ℝ) + 1) ^ q *
              (t - (s : ℝ) * γ' + 1) ^ p)
          ≤ A * (∑ s' ∈ Finset.range ⌈t / γ'⌉₊,
              (2 : ℝ) ^ ((s' : ℝ) * γ' * β) * ((s' : ℝ) + 1) ^ q *
                (t - (s' : ℝ) * γ' + 1) ^ p) :=
            mul_le_mul_of_nonneg_left
              (Finset.single_le_sum hnonneg (Finset.mem_range.mpr hs)) hA
        _ ≤ A * (C_g * (2 : ℝ) ^ (t * β) * (t + 1) ^ q) :=
            mul_le_mul_of_nonneg_left (hgrow t ht) hA
        _ = C_g * A * (2 : ℝ) ^ (t * β) * (t + 1) ^ q := by ring
    · simp [hs]
  · have hp : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hntop
    obtain ⟨C_g, hC_g, hgrow⟩ := sum_lt_real_growth hγ' (mul_pos hβ hp)
      (p * θ.toReal) (q * θ.toReal)
    refine ⟨C_g ^ (1 / θ.toReal), by positivity, fun t A ht hA f hf ↦ ?_⟩
    rw [eSeqNorm1D_eq_tsum_rpow hθ.ne' hntop]
    have hfin := tsum_ite_lt_rpow_eq_sum_range (N := ⌈t / γ'⌉₊) (f := f) hp
    have hsum_le : (∑' s : ℕ, (if s < ⌈t / γ'⌉₊ then f s else 0) ^ θ.toReal) ≤
        ENNReal.ofReal (A ^ θ.toReal *
          (C_g * (2 : ℝ) ^ (t * (β * θ.toReal)) * (t + 1) ^ (q * θ.toReal))) := by
      rw [hfin]
      have hterm : ∀ s ∈ Finset.range ⌈t / γ'⌉₊,
          f s ^ θ.toReal ≤ ENNReal.ofReal (A ^ θ.toReal *
            ((2 : ℝ) ^ ((s : ℝ) * γ' * (β * θ.toReal)) * ((s : ℝ) + 1) ^ (q * θ.toReal) *
              (t - (s : ℝ) * γ' + 1) ^ (p * θ.toReal))) := by
        intro s hs
        have hs' := Finset.mem_range.mp hs
        have ht'_nn : 0 ≤ t - (s : ℝ) * γ' := by
          rw [Nat.lt_ceil, lt_div_iff₀ hγ'] at hs'
          linarith
        calc f s ^ θ.toReal
            ≤ (ENNReal.ofReal (A * ((2 : ℝ) ^ ((s : ℝ) * γ' * β) * ((s : ℝ) + 1) ^ q *
                  (t - (s : ℝ) * γ' + 1) ^ p))) ^ θ.toReal :=
                ENNReal.rpow_le_rpow (hf s hs') hp.le
          _ = ENNReal.ofReal ((A * ((2 : ℝ) ^ ((s : ℝ) * γ' * β) * ((s : ℝ) + 1) ^ q *
                  (t - (s : ℝ) * γ' + 1) ^ p)) ^ θ.toReal) :=
                ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le
          _ = ENNReal.ofReal (A ^ θ.toReal *
                ((2 : ℝ) ^ ((s : ℝ) * γ' * (β * θ.toReal)) * ((s : ℝ) + 1) ^ (q * θ.toReal) *
                  (t - (s : ℝ) * γ' + 1) ^ (p * θ.toReal))) := by
                congr 1
                rw [Real.mul_rpow hA (by positivity),
                  Real.mul_rpow (by positivity) (by positivity),
                  Real.mul_rpow (by positivity) (by positivity),
                  ← Real.rpow_mul two_pos.le, ← Real.rpow_mul (by positivity),
                  ← Real.rpow_mul (by positivity)]
                congr 1; congr 1
                · congr 1; congr 1; ring
      calc ∑ s ∈ Finset.range ⌈t / γ'⌉₊, f s ^ θ.toReal
          ≤ ∑ s ∈ Finset.range ⌈t / γ'⌉₊, ENNReal.ofReal (A ^ θ.toReal *
              ((2 : ℝ) ^ ((s : ℝ) * γ' * (β * θ.toReal)) * ((s : ℝ) + 1) ^ (q * θ.toReal) *
                (t - (s : ℝ) * γ' + 1) ^ (p * θ.toReal))) :=
            Finset.sum_le_sum hterm
        _ = ENNReal.ofReal (A ^ θ.toReal *
              ∑ s ∈ Finset.range ⌈t / γ'⌉₊,
                (2 : ℝ) ^ ((s : ℝ) * γ' * (β * θ.toReal)) * ((s : ℝ) + 1) ^ (q * θ.toReal) *
                  (t - (s : ℝ) * γ' + 1) ^ (p * θ.toReal)) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun s hs ↦ by
              rw [Finset.mem_range, Nat.lt_ceil, lt_div_iff₀ hγ'] at hs
              have hpos : 0 ≤ t - (s : ℝ) * γ' + 1 := by linarith
              positivity), ← Finset.mul_sum]
        _ ≤ ENNReal.ofReal (A ^ θ.toReal *
              (C_g * (2 : ℝ) ^ (t * (β * θ.toReal)) * (t + 1) ^ (q * θ.toReal))) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hgrow t ht) (by positivity))
    calc (∑' s : ℕ, (if s < ⌈t / γ'⌉₊ then f s else 0) ^ θ.toReal) ^ (1 / θ.toReal)
        ≤ (ENNReal.ofReal (A ^ θ.toReal *
            (C_g * (2 : ℝ) ^ (t * (β * θ.toReal)) * (t + 1) ^ (q * θ.toReal)))) ^
              (1 / θ.toReal) :=
          ENNReal.rpow_le_rpow hsum_le (by positivity)
      _ = ENNReal.ofReal ((A ^ θ.toReal *
            (C_g * (2 : ℝ) ^ (t * (β * θ.toReal)) * (t + 1) ^ (q * θ.toReal))) ^
              (1 / θ.toReal)) :=
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)
      _ = ENNReal.ofReal (C_g ^ (1 / θ.toReal) * A * (2 : ℝ) ^ (t * β) * (t + 1) ^ q) := by
          congr 1
          rw [Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul hA,
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow hC_g.le (by positivity),
            ← Real.rpow_mul two_pos.le,
            ← Real.rpow_mul (by positivity),
            mul_one_div_cancel hp.ne', Real.rpow_one]
          have h2p : t * (β * θ.toReal) * (1 / θ.toReal) = t * β := by field_simp [hp.ne']
          have htp : q * θ.toReal * (1 / θ.toReal) = q := by field_simp [hp.ne']
          rw [h2p, htp]
          ring

/-- Abstract 1D head-sum bound in the equal-ratio regime (`δ₀ = rLast`): when
`0 ≤ p ∧ 0 ≤ q` (if `θ = ∞`) or `0 < p + θ⁻¹.toReal ∧ 0 < q + θ⁻¹.toReal` (if `θ < ∞`),
`eSeqNorm1D θ (fun s ↦ if s < ⌈t / γ'⌉₊ then f s else 0)` is bounded by
`ENNReal.ofReal (C * A * (t + 1) ^ (p + q + θ⁻¹.toReal))`. -/
theorem eSeqNorm1D_head_equal_le {γ' : ℝ} (hγ' : 0 < γ') {θ : ℝ≥0∞} (hθ : 0 < θ) {p q : ℝ}
    (hcond : if θ = ∞ then 0 ≤ p ∧ 0 ≤ q else 0 < p + θ⁻¹.toReal ∧ 0 < q + θ⁻¹.toReal) :
    ∃ C > 0, ∀ (t A : ℝ) (_ht : 0 ≤ t) (_hA : 0 ≤ A) (f : ℕ → ℝ≥0∞),
      (∀ s, s < ⌈t / γ'⌉₊ → f s ≤ ENNReal.ofReal (A *
        (((s : ℝ) + 1) ^ q * (t - (s : ℝ) * γ' + 1) ^ p))) →
      eSeqNorm1D θ (fun s ↦ if s < ⌈t / γ'⌉₊ then f s else 0) ≤
        ENNReal.ofReal (C * A * (t + 1) ^ (p + q + θ⁻¹.toReal)) := by
  rcases eq_or_ne θ ∞ with rfl | hntop
  · simp only [↓reduceIte] at hcond
    obtain ⟨hp0, hq0⟩ := hcond
    let b_last : ℝ := 1 / γ' + 1
    have hb_last : 0 < b_last := by positivity
    refine ⟨b_last ^ q, by positivity, fun t A ht hA f hf ↦ ?_⟩
    rw [eSeqNorm1D_top, ENNReal.inv_top, ENNReal.toReal_zero, add_zero]
    refine iSup_le fun s ↦ ?_
    by_cases hs : s < ⌈t / γ'⌉₊
    · rw [ite_eq_left hs]
      have hs_lt : (s : ℝ) * γ' < t := by rwa [Nat.lt_ceil, lt_div_iff₀ hγ'] at hs
      have hs1_le : (s : ℝ) + 1 ≤ b_last * (t + 1) := by
        have h1 : (s : ℝ) ≤ t / γ' := (le_div_iff₀ hγ').mpr hs_lt.le
        have h2 : t / γ' ≤ b_last * t := by
          have : 1 / γ' ≤ b_last := by dsimp [b_last]; linarith
          calc t / γ' = (1 / γ') * t := by ring
            _ ≤ b_last * t := mul_le_mul_of_nonneg_right this ht
        have h3 : 1 ≤ b_last := by dsimp [b_last]; linarith [div_pos one_pos hγ']
        linarith
      have ht'_le : t - (s : ℝ) * γ' + 1 ≤ t + 1 := by
        have : 0 ≤ (s : ℝ) * γ' := mul_nonneg (Nat.cast_nonneg _) hγ'.le
        linarith
      refine (hf s hs).trans (ENNReal.ofReal_le_ofReal ?_)
      have hpow1 : ((s : ℝ) + 1) ^ q ≤ b_last ^ q * (t + 1) ^ q := by
        rw [← Real.mul_rpow hb_last.le (by positivity)]
        exact Real.rpow_le_rpow (by positivity) hs1_le hq0
      have hpow2 : (t - (s : ℝ) * γ' + 1) ^ p ≤ (t + 1) ^ p :=
        Real.rpow_le_rpow (by linarith) ht'_le hp0
      calc A * (((s : ℝ) + 1) ^ q * (t - (s : ℝ) * γ' + 1) ^ p)
          ≤ A * ((b_last ^ q * (t + 1) ^ q) * (t + 1) ^ p) := by gcongr
        _ = b_last ^ q * A * ((t + 1) ^ p * (t + 1) ^ q) := by ring
        _ = b_last ^ q * A * (t + 1) ^ (p + q) := by rw [← Real.rpow_add (by positivity)]
    · simp [hs]
  · simp only [hntop, ↓reduceIte] at hcond
    obtain ⟨hp_pos, hq_pos⟩ := hcond
    have hr : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hntop
    have hinv : θ⁻¹.toReal = 1 / θ.toReal := by rw [ENNReal.toReal_inv, one_div]
    have ha_gt : -1 < q * θ.toReal := by
      rw [hinv] at hq_pos
      have := mul_pos hq_pos hr
      rw [add_mul, one_div_mul_cancel hr.ne'] at this
      linarith
    have hb_gt : -1 < p * θ.toReal := by
      rw [hinv] at hp_pos
      have := mul_pos hp_pos hr
      rw [add_mul, one_div_mul_cancel hr.ne'] at this
      linarith
    obtain ⟨C_eq, hC_eq, heq_sum⟩ := sum_lt_real_equal hγ' ha_gt hb_gt
    refine ⟨C_eq ^ (1 / θ.toReal), by positivity, fun t A ht hA f hf ↦ ?_⟩
    rw [eSeqNorm1D_eq_tsum_rpow hθ.ne' hntop, hinv]
    have hfin := tsum_ite_lt_rpow_eq_sum_range (N := ⌈t / γ'⌉₊) (f := f) hr
    have hsum_le : (∑' s : ℕ, (if s < ⌈t / γ'⌉₊ then f s else 0) ^ θ.toReal) ≤
        ENNReal.ofReal (A ^ θ.toReal *
          (C_eq * (t + 1) ^ (1 + q * θ.toReal + p * θ.toReal))) := by
      rw [hfin]
      have hterm : ∀ s ∈ Finset.range ⌈t / γ'⌉₊,
          f s ^ θ.toReal ≤ ENNReal.ofReal (A ^ θ.toReal *
            (((s : ℝ) + 1) ^ (q * θ.toReal) * (t - (s : ℝ) * γ' + 1) ^ (p * θ.toReal))) := by
        intro s hs
        have hs' := Finset.mem_range.mp hs
        have ht'_nn : 0 ≤ t - (s : ℝ) * γ' := by
          rw [Nat.lt_ceil, lt_div_iff₀ hγ'] at hs'
          linarith
        calc f s ^ θ.toReal
            ≤ (ENNReal.ofReal (A * (((s : ℝ) + 1) ^ q *
                  (t - (s : ℝ) * γ' + 1) ^ p))) ^ θ.toReal :=
                ENNReal.rpow_le_rpow (hf s hs') hr.le
          _ = ENNReal.ofReal ((A * (((s : ℝ) + 1) ^ q *
                  (t - (s : ℝ) * γ' + 1) ^ p)) ^ θ.toReal) :=
                ENNReal.ofReal_rpow_of_nonneg (by positivity) hr.le
          _ = ENNReal.ofReal (A ^ θ.toReal *
                (((s : ℝ) + 1) ^ (q * θ.toReal) * (t - (s : ℝ) * γ' + 1) ^ (p * θ.toReal))) := by
                congr 1
                rw [Real.mul_rpow hA (by positivity),
                  Real.mul_rpow (by positivity) (by positivity),
                  ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      calc ∑ s ∈ Finset.range ⌈t / γ'⌉₊, f s ^ θ.toReal
          ≤ ∑ s ∈ Finset.range ⌈t / γ'⌉₊, ENNReal.ofReal (A ^ θ.toReal *
              (((s : ℝ) + 1) ^ (q * θ.toReal) * (t - (s : ℝ) * γ' + 1) ^ (p * θ.toReal))) :=
            Finset.sum_le_sum hterm
        _ = ENNReal.ofReal (A ^ θ.toReal *
              ∑ s ∈ Finset.range ⌈t / γ'⌉₊,
                ((s : ℝ) + 1) ^ (q * θ.toReal) * (t - (s : ℝ) * γ' + 1) ^ (p * θ.toReal)) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun s hs ↦ by
              rw [Finset.mem_range, Nat.lt_ceil, lt_div_iff₀ hγ'] at hs
              have hpos : 0 ≤ t - (s : ℝ) * γ' + 1 := by linarith
              positivity), ← Finset.mul_sum]
        _ ≤ ENNReal.ofReal (A ^ θ.toReal *
              (C_eq * (t + 1) ^ (1 + q * θ.toReal + p * θ.toReal))) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (heq_sum t ht) (by positivity))
    calc (∑' s : ℕ, (if s < ⌈t / γ'⌉₊ then f s else 0) ^ θ.toReal) ^ (1 / θ.toReal)
        ≤ (ENNReal.ofReal (A ^ θ.toReal *
            (C_eq * (t + 1) ^ (1 + q * θ.toReal + p * θ.toReal)))) ^ (1 / θ.toReal) :=
          ENNReal.rpow_le_rpow hsum_le (by positivity)
      _ = ENNReal.ofReal ((A ^ θ.toReal *
            (C_eq * (t + 1) ^ (1 + q * θ.toReal + p * θ.toReal))) ^ (1 / θ.toReal)) :=
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)
      _ = ENNReal.ofReal (C_eq ^ (1 / θ.toReal) * A * (t + 1) ^ (p + q + 1 / θ.toReal)) := by
          congr 1
          rw [Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul hA,
            Real.mul_rpow hC_eq.le (by positivity),
            ← Real.rpow_mul (by positivity),
            mul_one_div_cancel hr.ne', Real.rpow_one]
          have hexp : (1 + q * θ.toReal + p * θ.toReal) * (1 / θ.toReal) =
              p + q + 1 / θ.toReal := by
            field_simp [hr.ne']; ring
          rw [hexp]
          ring

/-- Abstract 1D head-sum bound in the decay regime (`β > 0`): if for `s < ⌈t / γ'⌉₊`,
`f s ≤ ENNReal.ofReal (A * (2 ^ (-s * (γ' * β)) * (s + 1) ^ q * (t - s * γ' + 1) ^ p))`,
then `eSeqNorm1D θ (fun s ↦ if s < ⌈t / γ'⌉₊ then f s else 0)` is bounded by
`ENNReal.ofReal (C * A * (t + 1) ^ p)` when `0 ≤ A`. -/
theorem eSeqNorm1D_head_decay_le {γ' β : ℝ} (hγ' : 0 < γ') (hβ : 0 < β)
    {θ : ℝ≥0∞} (hθ : 0 < θ) (p q : ℝ) :
    ∃ C > 0, ∀ (t A : ℝ) (_ht : 0 ≤ t) (_hA : 0 ≤ A) (f : ℕ → ℝ≥0∞),
      (∀ s, s < ⌈t / γ'⌉₊ → f s ≤ ENNReal.ofReal (A *
        ((2 : ℝ) ^ (-(s : ℝ) * (γ' * β)) * ((s : ℝ) + 1) ^ q *
          (t - (s : ℝ) * γ' + 1) ^ p))) →
      eSeqNorm1D θ (fun s ↦ if s < ⌈t / γ'⌉₊ then f s else 0) ≤
        ENNReal.ofReal (C * A * (t + 1) ^ p) := by
  rcases eq_or_ne θ ∞ with rfl | hntop
  · obtain ⟨C_dec, hC_dec, hdec⟩ := sum_lt_real_decay hγ' (mul_pos hγ' hβ) p q
    refine ⟨C_dec, hC_dec, fun t A ht hA f hf ↦ ?_⟩
    rw [eSeqNorm1D_top]
    refine iSup_le fun s ↦ ?_
    by_cases hs : s < ⌈t / γ'⌉₊
    · rw [ite_eq_left hs]
      have hnonneg : ∀ s' ∈ Finset.range ⌈t / γ'⌉₊,
          0 ≤ (2 : ℝ) ^ (-(s' : ℝ) * (γ' * β)) * ((s' : ℝ) + 1) ^ q *
            (t - (s' : ℝ) * γ' + 1) ^ p := fun s' hs' ↦ by
        rw [Finset.mem_range, Nat.lt_ceil, lt_div_iff₀ hγ'] at hs'
        have hpos : 0 ≤ t - (s' : ℝ) * γ' + 1 := by linarith
        positivity
      refine (hf s hs).trans (ENNReal.ofReal_le_ofReal ?_)
      calc A * ((2 : ℝ) ^ (-(s : ℝ) * (γ' * β)) * ((s : ℝ) + 1) ^ q *
              (t - (s : ℝ) * γ' + 1) ^ p)
          ≤ A * ∑ s' ∈ Finset.range ⌈t / γ'⌉₊,
              (2 : ℝ) ^ (-(s' : ℝ) * (γ' * β)) * ((s' : ℝ) + 1) ^ q *
                (t - (s' : ℝ) * γ' + 1) ^ p :=
            mul_le_mul_of_nonneg_left
              (Finset.single_le_sum hnonneg (Finset.mem_range.mpr hs)) hA
        _ ≤ A * (C_dec * (t + 1) ^ p) := mul_le_mul_of_nonneg_left (hdec t ht) hA
        _ = C_dec * A * (t + 1) ^ p := by ring
    · simp [hs]
  · have hr : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hntop
    obtain ⟨C_dec, hC_dec, hdec⟩ := sum_lt_real_decay hγ'
      (mul_pos (mul_pos hγ' hβ) hr) (p * θ.toReal) (q * θ.toReal)
    refine ⟨C_dec ^ (1 / θ.toReal), by positivity, fun t A ht hA f hf ↦ ?_⟩
    rw [eSeqNorm1D_eq_tsum_rpow hθ.ne' hntop]
    have hfin := tsum_ite_lt_rpow_eq_sum_range (N := ⌈t / γ'⌉₊) (f := f) hr
    have hsum_le : (∑' s : ℕ, (if s < ⌈t / γ'⌉₊ then f s else 0) ^ θ.toReal) ≤
        ENNReal.ofReal (A ^ θ.toReal * (C_dec * (t + 1) ^ (p * θ.toReal))) := by
      rw [hfin]
      have hterm : ∀ s ∈ Finset.range ⌈t / γ'⌉₊,
          f s ^ θ.toReal ≤ ENNReal.ofReal (A ^ θ.toReal *
            ((2 : ℝ) ^ (-(s : ℝ) * (γ' * β * θ.toReal)) * ((s : ℝ) + 1) ^ (q * θ.toReal) *
              (t - (s : ℝ) * γ' + 1) ^ (p * θ.toReal))) := by
        intro s hs
        have hs' := Finset.mem_range.mp hs
        have ht'_nn : 0 ≤ t - (s : ℝ) * γ' := by
          rw [Nat.lt_ceil, lt_div_iff₀ hγ'] at hs'
          linarith
        calc f s ^ θ.toReal
            ≤ (ENNReal.ofReal (A * ((2 : ℝ) ^ (-(s : ℝ) * (γ' * β)) * ((s : ℝ) + 1) ^ q *
                  (t - (s : ℝ) * γ' + 1) ^ p))) ^ θ.toReal :=
                ENNReal.rpow_le_rpow (hf s hs') hr.le
          _ = ENNReal.ofReal ((A * ((2 : ℝ) ^ (-(s : ℝ) * (γ' * β)) * ((s : ℝ) + 1) ^ q *
                  (t - (s : ℝ) * γ' + 1) ^ p)) ^ θ.toReal) :=
                ENNReal.ofReal_rpow_of_nonneg (by positivity) hr.le
          _ = ENNReal.ofReal (A ^ θ.toReal *
                ((2 : ℝ) ^ (-(s : ℝ) * (γ' * β * θ.toReal)) * ((s : ℝ) + 1) ^ (q * θ.toReal) *
                  (t - (s : ℝ) * γ' + 1) ^ (p * θ.toReal))) := by
                congr 1
                rw [Real.mul_rpow hA (by positivity),
                  Real.mul_rpow (by positivity) (by positivity),
                  Real.mul_rpow (by positivity) (by positivity),
                  ← Real.rpow_mul two_pos.le, ← Real.rpow_mul (by positivity),
                  ← Real.rpow_mul (by positivity)]
                congr 1; congr 1; congr 1; congr 1; ring
      calc ∑ s ∈ Finset.range ⌈t / γ'⌉₊, f s ^ θ.toReal
          ≤ ∑ s ∈ Finset.range ⌈t / γ'⌉₊, ENNReal.ofReal (A ^ θ.toReal *
              ((2 : ℝ) ^ (-(s : ℝ) * (γ' * β * θ.toReal)) * ((s : ℝ) + 1) ^ (q * θ.toReal) *
                (t - (s : ℝ) * γ' + 1) ^ (p * θ.toReal))) :=
            Finset.sum_le_sum hterm
        _ = ENNReal.ofReal (A ^ θ.toReal *
              ∑ s ∈ Finset.range ⌈t / γ'⌉₊,
                (2 : ℝ) ^ (-(s : ℝ) * (γ' * β * θ.toReal)) * ((s : ℝ) + 1) ^ (q * θ.toReal) *
                  (t - (s : ℝ) * γ' + 1) ^ (p * θ.toReal)) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun s hs ↦ by
              rw [Finset.mem_range, Nat.lt_ceil, lt_div_iff₀ hγ'] at hs
              have hpos : 0 ≤ t - (s : ℝ) * γ' + 1 := by linarith
              positivity), ← Finset.mul_sum]
        _ ≤ ENNReal.ofReal (A ^ θ.toReal * (C_dec * (t + 1) ^ (p * θ.toReal))) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hdec t ht) (by positivity))
    calc (∑' s : ℕ, (if s < ⌈t / γ'⌉₊ then f s else 0) ^ θ.toReal) ^ (1 / θ.toReal)
        ≤ (ENNReal.ofReal (A ^ θ.toReal * (C_dec * (t + 1) ^ (p * θ.toReal)))) ^
            (1 / θ.toReal) :=
          ENNReal.rpow_le_rpow hsum_le (by positivity)
      _ = ENNReal.ofReal ((A ^ θ.toReal * (C_dec * (t + 1) ^ (p * θ.toReal))) ^
            (1 / θ.toReal)) :=
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)
      _ = ENNReal.ofReal (C_dec ^ (1 / θ.toReal) * A * (t + 1) ^ p) := by
          congr 1
          rw [Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul hA,
            Real.mul_rpow hC_dec.le (by positivity),
            ← Real.rpow_mul (by positivity),
            mul_one_div_cancel hr.ne', Real.rpow_one]
          have htp : p * θ.toReal * (1 / θ.toReal) = p := by field_simp [hr.ne']
          rw [htp]
          ring

end Papers.arxiv_2106_07188

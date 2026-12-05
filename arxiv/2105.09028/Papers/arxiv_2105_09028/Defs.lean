module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sven Klaassen, "A Note on High-Dimensional Confidence Regions", arXiv:2105.09028 (2021-05-19,
manuscript version August 2020), https://arxiv.org/abs/2105.09028. Original paper copyright (c)
2021 Sven Klaassen, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Quantile

import TauCeti.Probability.Distributions.Affine

/-!
# Core Definitions for High-Dimensional Confidence Regions

Core definitions and foundational properties for high-dimensional $s$-sparsely convex sets on
`EuclideanSpace ℝ (Fin d)`, finite-dimensional vector $\ell_p$ norms, induced $(q, p)$ matrix
operator norms, block coordinate partitions, and random-variable quantiles.

## Main declarations

- `Papers.arxiv_2105_09028.IsSparselyConvex`: $s$-sparsely convex sets in
  `EuclideanSpace ℝ (Fin d)` (`isSparselyConvex_def`, `isSparselyConvex_mono`,
  `isSparselyConvex_inter`, `isSparselyConvex_iff_card_eq`).
- `Papers.arxiv_2105_09028.lpNorm`: finite-dimensional $\ell_p$ vector norm (`lpNorm_def`,
  `lpNorm_nonneg`, `lpNorm_zero`, `lpNorm_neg`, `lpNorm_smul`, `lpNorm_eq_piLp_norm`,
  `lpNorm_add_le`, `lpNorm_sub_le`, `abs_apply_le_lpNorm`, `sup_abs_le_lpNorm`,
  `lpNorm_le_card_rpow_mul_sup`, `lpNorm_le_l2_norm`, `lipschitzWith_lpNorm_l2`).
- `Papers.arxiv_2105_09028.matrixLpOpNorm`: induced $(q, p)$ operator norm on real matrices
  (`matrixLpOpNorm_def`, `matrixLpOpNorm_nonneg`, `matrixLpOpNorm_two_two_eq_opNorm`,
  `lpNorm_mulVec_le_matrixLpOpNorm`, `lpNorm_toReal_mulVec_le_matrixLpOpNorm`,
  `matrixLpOpNorm_eq_sSup`, `matrixLpOpNorm_ofReal_eq_sSup`).
- `Papers.arxiv_2105_09028.blockEquiv`, `Papers.arxiv_2105_09028.blockIdx`,
  `Papers.arxiv_2105_09028.blockSubvec`, `Papers.arxiv_2105_09028.blockMaxLpNorm`: block
  partition of `Fin (s * l)` and blockwise max-$\ell_p$ norm (`blockEquiv_apply`,
  `blockIdx_def`, `blockIdx_val`, `blockIdx_injective`, `blockSubvec_def`, `blockSubvec_apply`,
  `blockMaxLpNorm_def`, `blockMaxLpNorm_eq_sup'`, `lpNorm_blockSubvec_le_blockMaxLpNorm`,
  `blockMaxLpNorm_le_iff`, `blockMaxLpNorm_nonneg`, `sup_abs_le_blockMaxLpNorm`,
  `blockMaxLpNorm_le_rpow_mul_sup_abs`, `lipschitzWith_blockSubvec_lpNorm`,
  `measurable_blockMaxLpNorm`).
- `Papers.arxiv_2105_09028.quantileRV`: $(1 - \alpha)$-quantile of a real-valued random
  variable (`quantileRV_def`, `quantileRV_le_iff`, `lt_quantileRV_iff`,
  `quantileRV_nonneg_of_nonneg`, `quantileRV_mono_of_le`, `quantileRV_const_mul_of_pos`).

## Source correspondence

Corresponds to `HDCR/notation.tex` and the notation setup of
`HDCR/main_section.tex` (lines 1–35). Minor index slips in
`HDCR/notation.tex` (line 14) and `HDCR/main_section.tex` (line 17) are interpreted in their
intended sense.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_09028

open ProbabilityTheory Matrix Filter Finset Function Real Set
open MeasureTheory (IsProbabilityMeasure Measure ae_map_iff ae_of_all measureReal_mono)

/-! ### $s$-Sparsely convex sets -/

/-- A subset `A` of `EuclideanSpace ℝ (Fin d)` is `s`-sparsely convex if it is a finite nonempty
intersection of convex sets `F q` each depending on at most `s` coordinates. -/
@[expose] def IsSparselyConvex {d : ℕ} (s : ℕ) (A : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ Q : ℕ, 0 < Q ∧ ∃ F : Fin Q → Set (EuclideanSpace ℝ (Fin d)),
    (A = ⋂ q, F q) ∧ (∀ q, Convex ℝ (F q)) ∧
      (∀ q, ∃ S : Finset (Fin d), S.card ≤ s ∧
        ∀ x y : EuclideanSpace ℝ (Fin d), (∀ i ∈ S, x i = y i) → (x ∈ F q ↔ y ∈ F q))

/-- Unfolding identity for `IsSparselyConvex`. -/
lemma isSparselyConvex_def {d : ℕ} (s : ℕ) (A : Set (EuclideanSpace ℝ (Fin d))) :
    IsSparselyConvex s A =
      (∃ Q : ℕ, 0 < Q ∧ ∃ F : Fin Q → Set (EuclideanSpace ℝ (Fin d)),
        (A = ⋂ q, F q) ∧ (∀ q, Convex ℝ (F q)) ∧
          (∀ q, ∃ S : Finset (Fin d), S.card ≤ s ∧
            ∀ x y : EuclideanSpace ℝ (Fin d), (∀ i ∈ S, x i = y i) → (x ∈ F q ↔ y ∈ F q))) :=
  rfl

/-- Sparse convexity is monotone in the sparsity parameter `s`. -/
theorem isSparselyConvex_mono {d s t : ℕ} (hst : s ≤ t) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsSparselyConvex s A) : IsSparselyConvex t A := by
  rcases hA with ⟨Q, hQ, F, hA_eq, hconv, hdep⟩
  refine ⟨Q, hQ, F, hA_eq, hconv, fun q ↦ ?_⟩
  rcases hdep q with ⟨S, hScard, hS⟩
  exact ⟨S, hScard.trans hst, hS⟩

/-- The intersection of two `s`-sparsely convex sets is `s`-sparsely convex. -/
theorem isSparselyConvex_inter {d s : ℕ} {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsSparselyConvex s A) (hB : IsSparselyConvex s B) :
    IsSparselyConvex s (A ∩ B) := by
  rcases hA with ⟨Q₁, hQ₁, F₁, hA_eq, hconv₁, hdep₁⟩
  rcases hB with ⟨Q₂, hQ₂, F₂, hB_eq, hconv₂, hdep₂⟩
  let F : Fin (Q₁ + Q₂) → Set (EuclideanSpace ℝ (Fin d)) := fun q ↦
    if h : q.1 < Q₁ then F₁ ⟨q.1, h⟩ else F₂ ⟨q.1 - Q₁, by omega⟩
  refine ⟨Q₁ + Q₂, Nat.add_pos_left hQ₁ Q₂, F, ?_, ?_, ?_⟩
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, hA_eq, hB_eq]
    constructor
    · rintro ⟨hx₁, hx₂⟩ q
      dsimp only [F]
      split_ifs with h
      · exact hx₁ ⟨q.1, h⟩
      · exact hx₂ ⟨q.1 - Q₁, by omega⟩
    · intro hx
      refine ⟨fun q₁ ↦ ?_, fun q₂ ↦ ?_⟩
      · have hq := hx ⟨q₁.1, by omega⟩
        dsimp only [F] at hq
        rw [dite_eq_left q₁.2] at hq
        exact hq
      · have hq := hx ⟨Q₁ + q₂.1, by omega⟩
        dsimp only [F] at hq
        have hnot : ¬ Q₁ + q₂.1 < Q₁ := by omega
        rw [dite_eq_right hnot] at hq
        simpa [Nat.add_sub_cancel_left] using hq
  · intro q
    dsimp only [F]
    split_ifs with h
    · exact hconv₁ ⟨q.1, h⟩
    · exact hconv₂ ⟨q.1 - Q₁, by omega⟩
  · intro q
    dsimp only [F]
    split_ifs with h
    · exact hdep₁ ⟨q.1, h⟩
    · exact hdep₂ ⟨q.1 - Q₁, by omega⟩

/-- When `s ≤ d`, `s`-sparse convexity is equivalent to requiring each factor to depend on a set
of coordinates of exact cardinality `s`. -/
theorem isSparselyConvex_iff_card_eq {d s : ℕ} (hsd : s ≤ d)
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    IsSparselyConvex s A ↔
      ∃ Q : ℕ, 0 < Q ∧ ∃ F : Fin Q → Set (EuclideanSpace ℝ (Fin d)),
        (A = ⋂ q, F q) ∧ (∀ q, Convex ℝ (F q)) ∧
          (∀ q, ∃ S : Finset (Fin d), S.card = s ∧
            ∀ x y : EuclideanSpace ℝ (Fin d), (∀ i ∈ S, x i = y i) → (x ∈ F q ↔ y ∈ F q)) := by
  constructor
  · rintro ⟨Q, hQ, F, hA_eq, hconv, hdep⟩
    refine ⟨Q, hQ, F, hA_eq, hconv, fun q ↦ ?_⟩
    rcases hdep q with ⟨S, hScard, hS⟩
    have huniv : s ≤ (Finset.univ : Finset (Fin d)).card := by simpa using hsd
    obtain ⟨S', hSS', -, hS'card⟩ :=
      Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hScard huniv
    exact ⟨S', hS'card, fun x y hxy ↦ hS x y fun i hi ↦ hxy i (hSS' hi)⟩
  · rintro ⟨Q, hQ, F, hA_eq, hconv, hdep⟩
    refine ⟨Q, hQ, F, hA_eq, hconv, fun q ↦ ?_⟩
    rcases hdep q with ⟨S, hScard, hS⟩
    exact ⟨S, hScard.le, hS⟩

/-! ### Vector $\ell_p$ norms -/

/-- The finite-dimensional $\ell_p$ norm `(\sum_i |v i| ^ p) ^ (1 / p)` on `ι → ℝ`. -/
@[expose] def lpNorm {ι : Type*} [Fintype ι] (p : ℝ) (v : ι → ℝ) : ℝ :=
  (∑ i : ι, |v i| ^ p) ^ (1 / p)

/-- Unfolding identity for `lpNorm`. -/
lemma lpNorm_def {ι : Type*} [Fintype ι] (p : ℝ) (v : ι → ℝ) :
    lpNorm p v = (∑ i : ι, |v i| ^ p) ^ (1 / p) :=
  rfl

@[simp]
lemma lpNorm_nonneg {ι : Type*} [Fintype ι] (p : ℝ) (v : ι → ℝ) : 0 ≤ lpNorm p v := by
  rw [lpNorm_def]
  exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (1 / p)

@[simp]
lemma lpNorm_zero {ι : Type*} [Fintype ι] {p : ℝ} (hp : 0 < p) :
    lpNorm p (0 : ι → ℝ) = 0 := by
  rw [lpNorm_def]
  simp [one_div, Real.zero_rpow hp.ne', Real.zero_rpow (inv_pos.mpr hp).ne']

@[simp]
lemma lpNorm_neg {ι : Type*} [Fintype ι] (p : ℝ) (v : ι → ℝ) :
    lpNorm p (-v) = lpNorm p v := by
  simp [lpNorm_def, abs_neg]

/-- Positive homogeneity of `lpNorm p` under scalar multiplication for `1 ≤ p`. -/
lemma lpNorm_smul {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1 ≤ p) (c : ℝ) (v : ι → ℝ) :
    lpNorm p (c • v) = |c| * lpNorm p v := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hS : 0 ≤ ∑ i : ι, |v i| ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  rw [lpNorm_def, lpNorm_def]
  calc (∑ i : ι, |(c • v) i| ^ p) ^ (1 / p)
      = (∑ i : ι, |c| ^ p * |v i| ^ p) ^ (1 / p) := by
        refine congrArg (· ^ (1 / p)) (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [Pi.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (v i))]
    _ = (|c| ^ p * ∑ i : ι, |v i| ^ p) ^ (1 / p) := by rw [← Finset.mul_sum]
    _ = (|c| ^ p) ^ (1 / p) * (∑ i : ι, |v i| ^ p) ^ (1 / p) :=
        Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p) hS
    _ = |c| * (∑ i : ι, |v i| ^ p) ^ (1 / p) := by
        rw [one_div, Real.rpow_rpow_inv (abs_nonneg c) hp0.ne']

/-- Identification of `lpNorm p v` with the Mathlib `PiLp` norm for `1 ≤ p`. -/
theorem lpNorm_eq_piLp_norm {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1 ≤ p) (v : ι → ℝ) :
    lpNorm p v = ‖WithLp.toLp (ENNReal.ofReal p) v‖ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  rw [lpNorm_def, PiLp.norm_eq_sum (by simpa [htoReal] using hp0)]
  simp [htoReal, Real.norm_eq_abs]

/-- Minkowski's triangle inequality for `lpNorm` when `1 ≤ p`. -/
theorem lpNorm_add_le {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1 ≤ p) (u v : ι → ℝ) :
    lpNorm p (u + v) ≤ lpNorm p u + lpNorm p v := by
  simpa only [lpNorm_def, Pi.add_apply] using Real.Lp_add_le Finset.univ u v hp

/-- Triangle inequality for the difference `lpNorm p (u - v)` when `1 ≤ p`. -/
theorem lpNorm_sub_le {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1 ≤ p) (u v : ι → ℝ) :
    lpNorm p (u - v) ≤ lpNorm p u + lpNorm p v := by
  rw [sub_eq_add_neg, ← lpNorm_neg p v]
  exact lpNorm_add_le hp u (-v)

/-- Each coordinate magnitude `|v i|` is bounded above by `lpNorm p v` for `0 < p`. -/
theorem abs_apply_le_lpNorm {ι : Type*} [Fintype ι] {p : ℝ} (hp : 0 < p) (v : ι → ℝ) (i : ι) :
    |v i| ≤ lpNorm p v := by
  rw [lpNorm_def]
  calc |v i| = (|v i| ^ p) ^ (1 / p) := by rw [one_div, Real.rpow_rpow_inv (abs_nonneg _) hp.ne']
    _ ≤ (∑ j : ι, |v j| ^ p) ^ (1 / p) := by
        refine Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) ?_ (one_div_nonneg.mpr hp.le)
        exact Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (v j)) p)
          (Finset.mem_univ i)

/-- The $\ell_\infty$ norm on `ι → ℝ` is bounded above by `lpNorm p` for `0 < p`. -/
theorem sup_abs_le_lpNorm {ι : Type*} [Fintype ι] {p : ℝ} (hp : 0 < p) (v : ι → ℝ) :
    ‖v‖ ≤ lpNorm p v := by
  refine (pi_norm_le_iff_of_nonneg (lpNorm_nonneg p v)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_apply_le_lpNorm hp v i

/-- Reverse $\ell_p$–$\ell_\infty$ bound: `lpNorm p v ≤ (card ι) ^ (1 / p) * ‖v‖` for `1 ≤ p`. -/
theorem lpNorm_le_card_rpow_mul_sup {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1 ≤ p) (v : ι → ℝ) :
    lpNorm p v ≤ (Fintype.card ι : ℝ) ^ (1 / p) * ‖v‖ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [lpNorm_def]
  have hsum : ∑ i : ι, |v i| ^ p ≤ (Fintype.card ι : ℝ) * ‖v‖ ^ p := by
    calc ∑ i : ι, |v i| ^ p
        ≤ ∑ _ : ι, ‖v‖ ^ p := by
          refine Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i
      _ = (Fintype.card ι : ℝ) * ‖v‖ ^ p := by simp
  calc (∑ i : ι, |v i| ^ p) ^ (1 / p)
      ≤ ((Fintype.card ι : ℝ) * ‖v‖ ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hsum
          (one_div_nonneg.mpr hp0.le)
    _ = (Fintype.card ι : ℝ) ^ (1 / p) * (‖v‖ ^ p) ^ (1 / p) :=
        Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) p)
    _ = (Fintype.card ι : ℝ) ^ (1 / p) * ‖v‖ := by
        rw [one_div, Real.rpow_rpow_inv (norm_nonneg _) hp0.ne']

private lemma finset_sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) {r : ℝ} (hr : 1 ≤ r) :
    ∑ i ∈ s, a i ^ r ≤ (∑ i ∈ s, a i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Real.zero_rpow (zero_lt_one.trans_le hr).ne']
  | @insert x s hx ih =>
    have hx0 : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
    have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hsum0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg hs0
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (add_le_add_right (ih hs0) _).trans (Real.add_rpow_le_rpow_add hx0 hsum0 hr)

/-- Monotonicity between `lpNorm p` and the Euclidean norm `‖WithLp.toLp 2 v‖` for `2 ≤ p`. -/
theorem lpNorm_le_l2_norm {ι : Type*} [Fintype ι] {p : ℝ} (hp : 2 ≤ p) (v : ι → ℝ) :
    lpNorm p v ≤ ‖WithLp.toLp 2 v‖ := by
  have hp0 : 0 < p := by linarith
  have hr : 1 ≤ p / 2 := by linarith
  have hsum_sq : ∑ i : ι, |v i| ^ p = ∑ i : ι, (|v i| ^ (2 : ℝ)) ^ (p / 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ two_ne_zero]
  have hpow : ∑ i : ι, |v i| ^ p ≤ (∑ i : ι, |v i| ^ (2 : ℝ)) ^ (p / 2) := by
    rw [hsum_sq]
    exact finset_sum_rpow_le_rpow_sum Finset.univ (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hr
  have hsum2_nonneg : 0 ≤ ∑ i : ι, |v i| ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [lpNorm_def, PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow]
  calc (∑ i : ι, |v i| ^ p) ^ (1 / p)
      ≤ ((∑ i : ι, |v i| ^ (2 : ℝ)) ^ (p / 2)) ^ (1 / p) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hpow
          (one_div_nonneg.mpr hp0.le)
    _ = (∑ i : ι, |v i| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        rw [← Real.rpow_mul hsum2_nonneg, show p / 2 * (1 / p) = 1 / 2 by field_simp]
    _ = (∑ i : ι, ‖WithLp.toLp 2 v i‖ ^ 2) ^ (1 / (2 : ℝ)) := by
        refine congrArg (· ^ (1 / (2 : ℝ))) (Finset.sum_congr rfl fun i _ ↦ ?_)
        simp [Real.norm_eq_abs]

/-- On `EuclideanSpace ℝ ι`, `x ↦ lpNorm p x.ofLp` is `1`-Lipschitz for `2 ≤ p`. -/
theorem lipschitzWith_lpNorm_l2 {ι : Type*} [Fintype ι] {p : ℝ} (hp : 2 ≤ p) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ ι ↦ lpNorm p x.ofLp) := by
  have hp1 : 1 ≤ p := by linarith
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  have hxy : lpNorm p x.ofLp - lpNorm p y.ofLp ≤ lpNorm p (x - y).ofLp := by
    have h := lpNorm_add_le hp1 (x - y).ofLp y.ofLp
    have heq : (x - y).ofLp + y.ofLp = x.ofLp := by ext i; simp
    rw [heq] at h
    linarith
  have hyx : lpNorm p y.ofLp - lpNorm p x.ofLp ≤ lpNorm p (x - y).ofLp := by
    have h := lpNorm_add_le hp1 (y - x).ofLp x.ofLp
    have heq : (y - x).ofLp + x.ofLp = y.ofLp := by ext i; simp
    have hneg : (y - x).ofLp = -(x - y).ofLp := by ext i; simp
    rw [heq, hneg, lpNorm_neg] at h
    linarith
  calc |lpNorm p x.ofLp - lpNorm p y.ofLp|
      ≤ lpNorm p (x - y).ofLp := abs_le.mpr ⟨by linarith, hxy⟩
    _ ≤ ‖WithLp.toLp 2 (x - y).ofLp‖ := lpNorm_le_l2_norm hp _
    _ = ‖x - y‖ := by rw [WithLp.toLp_ofLp]

/-! ### Matrix $(q, p)$ operator norm -/

/-- The induced $(q, p)$ operator norm `‖A‖_{q,p}` of a real matrix `A : Matrix m n ℝ`, defined
for `1 ≤ q, p` as the operator norm of `Matrix.toLpLin q p A`. -/
def matrixLpOpNorm {m n : Type*} [Fintype m] [Fintype n] (q p : ENNReal) (A : Matrix m n ℝ) :
    ℝ :=
  if h : 1 ≤ q ∧ 1 ≤ p then
    let _ : DecidableEq n := Classical.decEq n
    let _ : Fact (1 ≤ q) := ⟨h.1⟩
    let _ : Fact (1 ≤ p) := ⟨h.2⟩
    ‖(Matrix.toLpLin q p A).toContinuousLinearMap‖
  else 0

/-- Unfolding identity for `matrixLpOpNorm q p A` when `1 ≤ q` and `1 ≤ p`. -/
theorem matrixLpOpNorm_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (q p : ENNReal) [Fact (1 ≤ q)] [Fact (1 ≤ p)] (A : Matrix m n ℝ) :
    matrixLpOpNorm q p A = ‖(Matrix.toLpLin q p A).toContinuousLinearMap‖ := by
  classical
  have h : 1 ≤ q ∧ 1 ≤ p := ⟨Fact.out, Fact.out⟩
  rw [matrixLpOpNorm, dite_eq_left h]
  congr 1

@[simp]
lemma matrixLpOpNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (q p : ENNReal)
    (A : Matrix m n ℝ) : 0 ≤ matrixLpOpNorm q p A := by
  by_cases h : 1 ≤ q ∧ 1 ≤ p
  · classical
    have _ : Fact (1 ≤ q) := ⟨h.1⟩
    have _ : Fact (1 ≤ p) := ⟨h.2⟩
    rw [matrixLpOpNorm_def]
    exact norm_nonneg _
  · rw [matrixLpOpNorm, dite_eq_right h]

open scoped Matrix.Norms.L2Operator in
/-- For `q = p = 2`, `matrixLpOpNorm 2 2 A` coincides with the `Matrix.Norms.L2Operator` norm. -/
theorem matrixLpOpNorm_two_two_eq_opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : matrixLpOpNorm 2 2 A = ‖A‖ := by
  rw [matrixLpOpNorm_def, Matrix.l2_opNorm_def]
  rfl

/-- Operator-norm bound `‖A *ᵥ v‖_p ≤ ‖A‖_{q, p} * ‖v‖_q` for finite real exponents `1 ≤ q, p`. -/
theorem lpNorm_mulVec_le_matrixLpOpNorm {m n : Type*} [Fintype m] [Fintype n]
    {q p : ℝ} (hq : 1 ≤ q) (hp : 1 ≤ p) (A : Matrix m n ℝ) (v : n → ℝ) :
    lpNorm p (A *ᵥ v) ≤ matrixLpOpNorm (ENNReal.ofReal q) (ENNReal.ofReal p) A * lpNorm q v := by
  classical
  have hq_le : (1 : ENNReal) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
  have hp_le : (1 : ENNReal) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨hq_le⟩
  have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp_le⟩
  rw [lpNorm_eq_piLp_norm hp, lpNorm_eq_piLp_norm hq, matrixLpOpNorm_def]
  have happly :
      (Matrix.toLpLin (ENNReal.ofReal q) (ENNReal.ofReal p) A).toContinuousLinearMap
          (WithLp.toLp (ENNReal.ofReal q) v) =
        WithLp.toLp (ENNReal.ofReal p) (A *ᵥ v) := by
    simp [Matrix.toLpLin_apply]
  rw [← happly]
  exact ContinuousLinearMap.le_opNorm _ _

/-- Operator-norm bound `‖A *ᵥ v‖_{p.toReal} ≤ ‖A‖_{q, p} * ‖v‖_{q.toReal}` for finite
`1 ≤ q, p`. -/
theorem lpNorm_toReal_mulVec_le_matrixLpOpNorm {m n : Type*} [Fintype m] [Fintype n]
    {q p : ENNReal} (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤) (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (A : Matrix m n ℝ) (v : n → ℝ) :
    lpNorm p.toReal (A *ᵥ v) ≤ matrixLpOpNorm q p A * lpNorm q.toReal v := by
  have hq_real : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hq1
  have hp_real : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1
  simpa [ENNReal.ofReal_toReal hq_top, ENNReal.ofReal_toReal hp_top] using
    lpNorm_mulVec_le_matrixLpOpNorm hq_real hp_real A v

/-- Characterization of `matrixLpOpNorm q p A` as a supremum over unit-norm vectors for finite
`1 ≤ q, p` and nonempty `n`. -/
theorem matrixLpOpNorm_eq_sSup {m n : Type*} [Fintype m] [Fintype n] [Nonempty n]
    {q p : ENNReal} (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤) (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (A : Matrix m n ℝ) :
    matrixLpOpNorm q p A =
      sSup {lpNorm p.toReal (A *ᵥ v) | (v : n → ℝ) (_ : lpNorm q.toReal v = 1)} := by
  classical
  have hq_real : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hq1
  have hp_real : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1
  have hq_pos : 0 < q.toReal := zero_lt_one.trans_le hq_real
  have _ : Fact (1 ≤ q) := ⟨hq1⟩
  have _ : Fact (1 ≤ p) := ⟨hp1⟩
  have hv₀ : lpNorm q.toReal (Pi.single (Classical.arbitrary n) (1 : ℝ)) = 1 := by
    rw [lpNorm_def, Finset.sum_eq_single (Classical.arbitrary n)]
    · simp [Real.one_rpow]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj, Real.zero_rpow hq_pos.ne']
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  let S_set : Set ℝ := {lpNorm p.toReal (A *ᵥ v) | (v : n → ℝ) (_ : lpNorm q.toReal v = 1)}
  have hS_ne : S_set.Nonempty := ⟨lpNorm p.toReal (A *ᵥ Pi.single (Classical.arbitrary n) 1),
    ⟨Pi.single (Classical.arbitrary n) 1, hv₀, rfl⟩⟩
  refine (csSup_eq_of_forall_le_of_forall_lt_exists_gt hS_ne ?_ ?_).symm
  · rintro _ ⟨v, hv, rfl⟩
    simpa [hv, mul_one] using lpNorm_toReal_mulVec_le_matrixLpOpNorm hq1 hq_top hp1 hp_top A v
  · intro b hb
    set T := (Matrix.toLpLin q p A).toContinuousLinearMap
    rw [matrixLpOpNorm_def, ← T.sSup_sphere_eq_norm] at hb
    have h_sph_ne : ((fun x ↦ ‖T x‖) '' Metric.sphere (0 : WithLp q (n → ℝ)) 1).Nonempty := by
      have hnt : Nontrivial (WithLp q (n → ℝ)) := by
        refine ⟨⟨WithLp.toLp q (Pi.single (Classical.arbitrary n) 1), 0, fun h ↦ ?_⟩⟩
        have h0 := congrArg (fun z : WithLp q (n → ℝ) ↦ z (Classical.arbitrary n)) h
        simp at h0
      exact (NormedSpace.sphere_nonempty.mpr zero_le_one).image _
    obtain ⟨_, ⟨x, hx_sph, rfl⟩, hbx⟩ := exists_lt_of_lt_csSup h_sph_ne hb
    have hx_norm : lpNorm q.toReal x.ofLp = 1 := by
      rw [lpNorm_eq_piLp_norm hq_real, ENNReal.ofReal_toReal hq_top, WithLp.toLp_ofLp]
      exact mem_sphere_zero_iff_norm.mp hx_sph
    have hTx : ‖T x‖ = lpNorm p.toReal (A *ᵥ x.ofLp) := by
      rw [lpNorm_eq_piLp_norm hp_real, ENNReal.ofReal_toReal hp_top]
      have hTx' : T x = WithLp.toLp p (A *ᵥ x.ofLp) := by simp [T, Matrix.toLpLin_apply]
      rw [hTx']
    exact ⟨lpNorm p.toReal (A *ᵥ x.ofLp), ⟨x.ofLp, hx_norm, rfl⟩, hTx ▸ hbx⟩

/-- Real-exponent version of `matrixLpOpNorm_eq_sSup`. -/
theorem matrixLpOpNorm_ofReal_eq_sSup {m n : Type*} [Fintype m] [Fintype n] [Nonempty n]
    {q p : ℝ} (hq : 1 ≤ q) (hp : 1 ≤ p) (A : Matrix m n ℝ) :
    matrixLpOpNorm (ENNReal.ofReal q) (ENNReal.ofReal p) A =
      sSup {lpNorm p (A *ᵥ v) | (v : n → ℝ) (_ : lpNorm q v = 1)} := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  simpa [ENNReal.toReal_ofReal hq0, ENNReal.toReal_ofReal hp0] using
    matrixLpOpNorm_eq_sSup (ENNReal.one_le_ofReal.mpr hq) ENNReal.ofReal_ne_top
      (ENNReal.one_le_ofReal.mpr hp) ENNReal.ofReal_ne_top A

/-! ### Block partition (`J_k`) and blockwise max-$\ell_p$ norm -/

/-- Partition equivalence identifying `Fin l × Fin s` (block index `k`, within-block index `j`)
with `Fin (s * l)` via `(k, j) ↦ k * s + j`. -/
@[expose] def blockEquiv (s l : ℕ) : Fin l × Fin s ≃ Fin (s * l) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm l s))

@[simp]
lemma blockEquiv_apply (s l : ℕ) (k : Fin l) (j : Fin s) :
    (blockEquiv s l (k, j) : ℕ) = k.1 * s + j.1 := by
  simp [blockEquiv, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

/-- Index map sending block `k : Fin l` and offset `j : Fin s` into `Fin (s * l)`. -/
@[expose] def blockIdx (s l : ℕ) (k : Fin l) (j : Fin s) : Fin (s * l) :=
  blockEquiv s l (k, j)

/-- Unfolding identity for `blockIdx`. -/
lemma blockIdx_def (s l : ℕ) (k : Fin l) (j : Fin s) :
    blockIdx s l k j = blockEquiv s l (k, j) :=
  rfl

@[simp]
lemma blockIdx_val (s l : ℕ) (k : Fin l) (j : Fin s) :
    (blockIdx s l k j : ℕ) = k.1 * s + j.1 := by
  rw [blockIdx_def, blockEquiv_apply]

/-- For each fixed block `k`, the coordinate embedding `blockIdx s l k` is injective. -/
lemma blockIdx_injective (s l : ℕ) (k : Fin l) :
    Function.Injective (blockIdx s l k) := fun j₁ j₂ h ↦ by
  have hp : (k, j₁) = (k, j₂) := (blockEquiv s l).injective h
  exact (Prod.ext_iff.mp hp).2

/-- The `k`-th block subvector `x_{J_k} : Fin s → ℝ` of `x : Fin (s * l) → ℝ`. -/
@[expose] def blockSubvec (s l : ℕ) (x : Fin (s * l) → ℝ) (k : Fin l) : Fin s → ℝ :=
  fun j ↦ x (blockIdx s l k j)

/-- Unfolding identity for `blockSubvec`. -/
lemma blockSubvec_def (s l : ℕ) (x : Fin (s * l) → ℝ) (k : Fin l) :
    blockSubvec s l x k = fun j ↦ x (blockIdx s l k j) :=
  rfl

@[simp]
lemma blockSubvec_apply (s l : ℕ) (x : Fin (s * l) → ℝ) (k : Fin l) (j : Fin s) :
    blockSubvec s l x k j = x (blockIdx s l k j) :=
  rfl

@[simp]
lemma blockSubvec_add (s l : ℕ) (x y : Fin (s * l) → ℝ) (k : Fin l) :
    blockSubvec s l (x + y) k = blockSubvec s l x k + blockSubvec s l y k :=
  rfl

@[simp]
lemma blockSubvec_sub (s l : ℕ) (x y : Fin (s * l) → ℝ) (k : Fin l) :
    blockSubvec s l (x - y) k = blockSubvec s l x k - blockSubvec s l y k :=
  rfl

@[simp]
lemma blockSubvec_smul (s l : ℕ) (c : ℝ) (x : Fin (s * l) → ℝ) (k : Fin l) :
    blockSubvec s l (c • x) k = c • blockSubvec s l x k :=
  rfl

/-- Maximum blockwise $\ell_p$ norm `\max_{k < l} ‖x_{J_k}‖_p` on `EuclideanSpace ℝ (Fin (s * l))`,
returning `0` when `l = 0`. -/
@[expose] def blockMaxLpNorm (s l : ℕ) (p : ℝ) (x : EuclideanSpace ℝ (Fin (s * l))) : ℝ :=
  if h : 0 < l then
    (Finset.univ : Finset (Fin l)).sup' (@Finset.univ_nonempty (Fin l) _ ⟨⟨0, h⟩⟩)
      (fun k ↦ lpNorm p (blockSubvec s l x.ofLp k))
  else 0

/-- Unfolding identity for `blockMaxLpNorm`. -/
lemma blockMaxLpNorm_def (s l : ℕ) (p : ℝ) (x : EuclideanSpace ℝ (Fin (s * l))) :
    blockMaxLpNorm s l p x =
      if h : 0 < l then
        (Finset.univ : Finset (Fin l)).sup' (@Finset.univ_nonempty (Fin l) _ ⟨⟨0, h⟩⟩)
          (fun k ↦ lpNorm p (blockSubvec s l x.ofLp k))
      else 0 :=
  rfl

/-- Expansion of `blockMaxLpNorm s l p x` as a finite supremum over nonempty blocks (`0 < l`). -/
lemma blockMaxLpNorm_eq_sup' {s l : ℕ} (hl : 0 < l) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin (s * l))) :
    blockMaxLpNorm s l p x =
      (Finset.univ : Finset (Fin l)).sup' (@Finset.univ_nonempty (Fin l) _ ⟨⟨0, hl⟩⟩)
        (fun k ↦ lpNorm p (blockSubvec s l x.ofLp k)) :=
  dite_eq_left hl

/-- Each block $\ell_p$ norm `lpNorm p (blockSubvec s l x.ofLp k)` is bounded above by
`blockMaxLpNorm s l p x`. -/
lemma lpNorm_blockSubvec_le_blockMaxLpNorm (s l : ℕ) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin (s * l))) (k : Fin l) :
    lpNorm p (blockSubvec s l x.ofLp k) ≤ blockMaxLpNorm s l p x := by
  rw [blockMaxLpNorm_eq_sup' k.pos]
  exact Finset.le_sup' (fun j ↦ lpNorm p (blockSubvec s l x.ofLp j)) (Finset.mem_univ k)

/-- Characterization of `blockMaxLpNorm s l p x ≤ r` when `0 < l`. -/
lemma blockMaxLpNorm_le_iff {s l : ℕ} (hl : 0 < l) {p : ℝ}
    {x : EuclideanSpace ℝ (Fin (s * l))} {r : ℝ} :
    blockMaxLpNorm s l p x ≤ r ↔ ∀ k : Fin l, lpNorm p (blockSubvec s l x.ofLp k) ≤ r := by
  rw [blockMaxLpNorm_eq_sup' hl, Finset.sup'_le_iff]
  simp

@[simp]
lemma blockMaxLpNorm_nonneg (s l : ℕ) (p : ℝ) (x : EuclideanSpace ℝ (Fin (s * l))) :
    0 ≤ blockMaxLpNorm s l p x := by
  by_cases hl : 0 < l
  · exact (lpNorm_nonneg p _).trans (lpNorm_blockSubvec_le_blockMaxLpNorm s l p x ⟨0, hl⟩)
  · rw [blockMaxLpNorm_def, dite_eq_right hl]

/-- The $\ell_\infty$ norm of `x.ofLp` is bounded above by `blockMaxLpNorm s l p x` for `0 < p`. -/
theorem sup_abs_le_blockMaxLpNorm {s l : ℕ} {p : ℝ} (hp : 0 < p)
    (x : EuclideanSpace ℝ (Fin (s * l))) :
    ‖x.ofLp‖ ≤ blockMaxLpNorm s l p x := by
  refine (pi_norm_le_iff_of_nonneg (blockMaxLpNorm_nonneg s l p x)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  let kj := (blockEquiv s l).symm i
  have hi : x.ofLp i = blockSubvec s l x.ofLp kj.1 kj.2 := by
    rw [blockSubvec_apply, blockIdx_def, Equiv.apply_symm_apply]
  rw [hi]
  exact (abs_apply_le_lpNorm hp (blockSubvec s l x.ofLp kj.1) kj.2).trans
    (lpNorm_blockSubvec_le_blockMaxLpNorm s l p x kj.1)

/-- Reverse bound `blockMaxLpNorm s l p x ≤ s ^ (1 / p) * ‖x.ofLp‖` for `1 ≤ p`. -/
theorem blockMaxLpNorm_le_rpow_mul_sup_abs {s l : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (x : EuclideanSpace ℝ (Fin (s * l))) :
    blockMaxLpNorm s l p x ≤ (s : ℝ) ^ (1 / p) * ‖x.ofLp‖ := by
  by_cases hl : 0 < l
  · rw [blockMaxLpNorm_le_iff hl]
    intro k
    have hcard : (Fintype.card (Fin s) : ℝ) = s := by simp
    refine (lpNorm_le_card_rpow_mul_sup hp (blockSubvec s l x.ofLp k)).trans ?_
    rw [hcard]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg s) _)
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg x.ofLp)).mpr fun j ↦ ?_
    exact norm_le_pi_norm x.ofLp (blockIdx s l k j)
  · rw [blockMaxLpNorm_def, dite_eq_right hl]
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg s) _) (norm_nonneg x.ofLp)

/-- Each block $\ell_p$ norm `x ↦ lpNorm p (blockSubvec s l x.ofLp k)` is `1`-Lipschitz on
`EuclideanSpace ℝ (Fin (s * l))` for `2 ≤ p`. -/
theorem lipschitzWith_blockSubvec_lpNorm (s l : ℕ) {p : ℝ} (hp : 2 ≤ p) (k : Fin l) :
    LipschitzWith 1
      (fun x : EuclideanSpace ℝ (Fin (s * l)) ↦ lpNorm p (blockSubvec s l x.ofLp k)) := by
  let proj : EuclideanSpace ℝ (Fin (s * l)) → EuclideanSpace ℝ (Fin s) :=
    fun x ↦ WithLp.toLp 2 (blockSubvec s l x.ofLp k)
  have hproj : LipschitzWith 1 proj := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have hsub : ∀ j : Fin s, ‖(proj x - proj y) j‖ ^ 2 = ‖(x - y) (blockIdx s l k j)‖ ^ 2 := by
      intro j
      simp [proj, PiLp.sub_apply, blockSubvec_apply]
    simp_rw [hsub]
    calc ∑ j : Fin s, ‖(x - y) (blockIdx s l k j)‖ ^ 2
        = ∑ i ∈ Finset.univ.image (blockIdx s l k), ‖(x - y) i‖ ^ 2 :=
          (Finset.sum_image (f := fun i ↦ ‖(x - y) i‖ ^ 2)
            fun a _ b _ hab ↦ blockIdx_injective s l k hab).symm
      _ ≤ ∑ i : Fin (s * l), ‖(x - y) i‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  simpa only [one_mul, Function.comp_def, proj, WithLp.ofLp_toLp] using
    (lipschitzWith_lpNorm_l2 hp).comp hproj

/-- Measurability of `blockMaxLpNorm s l p` on `EuclideanSpace ℝ (Fin (s * l))`. -/
@[fun_prop]
lemma measurable_blockMaxLpNorm (s l : ℕ) (p : ℝ) :
    Measurable (blockMaxLpNorm s l p) := by
  by_cases hl : 0 < l
  · have heq : blockMaxLpNorm s l p = fun x ↦
        (Finset.univ : Finset (Fin l)).sup' (@Finset.univ_nonempty (Fin l) _ ⟨⟨0, hl⟩⟩)
          (fun k ↦ lpNorm p (blockSubvec s l x.ofLp k)) := by
      ext x
      exact blockMaxLpNorm_eq_sup' hl p x
    rw [heq]
    have hterm : ∀ k : Fin l, Measurable (fun x : EuclideanSpace ℝ (Fin (s * l)) ↦
        lpNorm p (blockSubvec s l x.ofLp k)) := fun k ↦ by
      simp only [lpNorm_def, blockSubvec_def]
      refine Measurable.pow_const ?_ (1 / p)
      refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
      exact (continuous_abs.measurable.comp (PiLp.continuous_apply 2 _ _).measurable).pow_const p
    have hsup : ∀ (U : Finset (Fin l)) (hU : U.Nonempty),
        Measurable (fun x : EuclideanSpace ℝ (Fin (s * l)) ↦
          U.sup' hU (fun k ↦ lpNorm p (blockSubvec s l x.ofLp k))) := by
      intro U hU
      classical
      induction hU using Finset.Nonempty.cons_induction with
      | singleton a => simpa using hterm a
      | cons a s ha hs ih =>
        simp_rw [Finset.sup'_cons hs]
        exact (hterm a).max ih
    exact hsup Finset.univ (@Finset.univ_nonempty (Fin l) _ ⟨⟨0, hl⟩⟩)
  · have heq : blockMaxLpNorm s l p = fun _ ↦ 0 := by
      ext x
      rw [blockMaxLpNorm_def, dite_eq_right hl]
    rw [heq]
    exact measurable_const

/-! ### Random-variable quantiles -/

/-- The `(1 - α)`-quantile `q_α(Z)` of a real-valued random variable `Z` under `P`. -/
@[expose] def quantileRV {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℝ) (α : ℝ) : ℝ :=
  (P.map Z).quantile (1 - α)

/-- Unfolding identity for `quantileRV`. -/
lemma quantileRV_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℝ) (α : ℝ) :
    quantileRV P Z α = (P.map Z).quantile (1 - α) :=
  rfl

/-- Galois characterization of `quantileRV`: for `α ∈ (0, 1)`, `quantileRV P Z α ≤ r` holds if
and only if `P {Z ≤ r} ≥ 1 - α`. -/
theorem quantileRV_le_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Ω → ℝ) (hZ : AEMeasurable Z P)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (r : ℝ) :
    quantileRV P Z α ≤ r ↔ 1 - α ≤ P.real {ω | Z ω ≤ r} := by
  have _ : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZ).mpr ‹_›
  have h0 : 0 < 1 - α := sub_pos.mpr hα.2
  have h1 : 1 - α < 1 := sub_lt_self 1 hα.1
  rw [quantileRV_def, Measure.quantile_le_iff _ h0 h1, Measure.cdf_map P Z hZ r]
  rfl

/-- Strict characterization of `quantileRV`: for `α ∈ (0, 1)`, `r < quantileRV P Z α` holds if
and only if `P {Z ≤ r} < 1 - α`. -/
theorem lt_quantileRV_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Ω → ℝ) (hZ : AEMeasurable Z P)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (r : ℝ) :
    r < quantileRV P Z α ↔ P.real {ω | Z ω ≤ r} < 1 - α := by
  simpa only [not_le] using (quantileRV_le_iff P Z hZ hα r).not

/-- The `(1 - α)`-quantile of a nonnegative random variable is nonnegative for `α ∈ (0, 1)`. -/
theorem quantileRV_nonneg_of_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Ω → ℝ) (hZ : AEMeasurable Z P) (hZ_nn : ∀ ω, 0 ≤ Z ω)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) : 0 ≤ quantileRV P Z α := by
  have _ : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZ).mpr ‹_›
  have hae : ∀ᵐ x ∂(P.map Z), x ∈ Set.Ici (0 : ℝ) :=
    (ae_map_iff hZ measurableSet_Ici).mpr (ae_of_all P hZ_nn)
  exact Set.ordConnected_Ici.quantile_mem hae (sub_pos.mpr hα.2) (sub_lt_self 1 hα.1)

/-- Monotonicity of `quantileRV` under pointwise dominance of random variables. -/
theorem quantileRV_mono_of_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Z₁ Z₂ : Ω → ℝ} (hZ₁ : AEMeasurable Z₁ P) (hZ₂ : AEMeasurable Z₂ P)
    (hle : ∀ ω, Z₁ ω ≤ Z₂ ω) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    quantileRV P Z₁ α ≤ quantileRV P Z₂ α := by
  have hcdf : ∀ x : ℝ, cdf (P.map Z₂) x ≤ cdf (P.map Z₁) x := fun x ↦ by
    rw [Measure.cdf_map P Z₂ hZ₂ x, Measure.cdf_map P Z₁ hZ₁ x]
    exact measureReal_mono fun ω hω ↦ (hle ω).trans hω
  exact (Measure.cdf_le_iff_quantile_le (P.map Z₁) (P.map Z₂)).mp hcdf (1 - α)
    (sub_pos.mpr hα.2) (sub_lt_self 1 hα.1)

/-- Positive scaling of `quantileRV` under multiplication by a positive constant `c`. -/
theorem quantileRV_const_mul_of_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Ω → ℝ) (hZ : AEMeasurable Z P) {c : ℝ} (hc : 0 < c)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    quantileRV P (fun ω ↦ c * Z ω) α = c * quantileRV P Z α := by
  have _ : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZ).mpr ‹_›
  have hmap : P.map (fun ω ↦ c * Z ω) = (P.map Z).map (fun x ↦ 0 + c * x) := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ]
    simp [Function.comp_def]
  rw [quantileRV_def, hmap,
    TauCeti.Probability.quantile_map_affine_pos hc (sub_pos.mpr hα.2) (sub_lt_self 1 hα.1),
    zero_add, quantileRV_def]

end Papers.arxiv_2105_09028

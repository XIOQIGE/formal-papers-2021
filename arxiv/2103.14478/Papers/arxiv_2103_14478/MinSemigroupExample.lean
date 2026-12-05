module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. V. Dedania, J. G. Patel, "The Operator
   Norm on Weighted Discrete Semigroup Algebras $\ell^1(S, \omega)$", arXiv:2103.14478v1,
   https://arxiv.org/abs/2103.14478v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14478.OperatorNormFProperty

/-!
# Counterexample to Theorem 2.5(iii) Without the F-Property (Example 2.6)

This module formalizes the semigroup $\mathbb{N}_\wedge = (\mathbb{N}_+, \min)$ and Example 2.6
with its Solution from Section 2 (lines 201–232) of Dedania and Patel (`arXiv:2103.14478v1`),
showing that Theorem 2.5(iii) fails when the weight does not satisfy the F-property.

## Main declarations

* `Papers.arxiv_2103_14478.MinPNat`: the semigroup $\mathbb{N}_+$ under `min`.
* `Papers.arxiv_2103_14478.MinPNat.not_isRightCancelMul`,
  `Papers.arxiv_2103_14478.MinPNat.weightedAlgebra_faithful`: $\mathbb{N}_\wedge$ is not right
  cancellative, yet every weighted convolution algebra $\ell^1(\mathbb{N}_\wedge, \omega)$ is
  faithful.
* `Papers.arxiv_2103_14478.minExWeight`,
  `Papers.arxiv_2103_14478.minExWeight_isSemigroupWeight`,
  `Papers.arxiv_2103_14478.nextWeight_minExWeight_one`,
  `Papers.arxiv_2103_14478.nextWeight_minExWeight_three`: the weight $\omega$ and its first
  iterated values $\widetilde{\omega}_1(1) = 4$ and $\widetilde{\omega}_1(3) = 32$.
* `Papers.arxiv_2103_14478.minExWeight_half_witness`,
  `Papers.arxiv_2103_14478.not_hasFProperty_minExWeight`: witness showing the source's choice
  $r = 1/2$ succeeds on $\{1, 3\}$ at $s = 4$, together with a refutation of
  $\mathrm{HasFProperty}\;\omega$ using $r = 3/4$.
* `Papers.arxiv_2103_14478.minExElement_norm_nextWeight`,
  `Papers.arxiv_2103_14478.minExElement_opNorm_gt_eleven`,
  `Papers.arxiv_2103_14478.minExElement_opNorm_eq`,
  `Papers.arxiv_2103_14478.minExElement_opNorm_lt_nextWeight`: disproof of the source's
  claimed bound $\|\delta_1 + \delta_3\|_{\omega\mathrm{op}} \le 11$ (via `f = (1/2) δ_4`) and
  exact evaluation $\|\delta_1 + \delta_3\|_{\omega\mathrm{op}} = 34 < 36 =
  \|\delta_1 + \delta_3\|_{\widetilde{\omega}_1}$.

## Source correspondence

* `Latest_Draft_HVD+JGP.tex` (lines 201–232):
  * Example 2.6 (`MinPNat`, `minExWeight`): `minExWeight_isSemigroupWeight`,
    `not_hasFProperty_minExWeight`, `minExElement_opNorm_lt_nextWeight`.
  * Solution to Example 2.6 (lines 216–232): `nextWeight_minExWeight_one`,
    `nextWeight_minExWeight_three`, `minExElement_norm_nextWeight`, `minExElement_opNorm_eq`.

## Formalization notes

* Lines 217–221 (Solution to Example 2.6): The solution takes $r = 1/2$ to show $\omega$ fails the
  F-property on $\{1, 3\}$, claiming $r \widetilde{\omega}_1(1) > 2$ and
  $\omega(3 \wedge 4)/\omega(4) = 8$. In fact $r \widetilde{\omega}_1(1) = 2 =
  \omega(1 \wedge 4)/\omega(4)$ and $\omega(3 \wedge 4)/\omega(4) = 64/2 = 32 \ge 16 =
  r \widetilde{\omega}_1(3)$, so $s = 4$ satisfies both inequalities at $r = 1/2$
  (`minExWeight_half_witness`). Choosing $r = 3/4$ refutes the F-property
  (`not_hasFProperty_minExWeight`).
* Lines 225–231 (Solution to Example 2.6): While the coordinate-$1$ expansion in line 225 is exact
  ($f(1) + \sum_{n=1}^\infty f(n)$, since $1 \wedge n = 1$ for all $n \ge 1$ and $3 \wedge 1 = 1$),
  the final bounding step at lines 228–229 bounds $\sum_{n=3}^\infty |f(n)| \omega(3)$ by
  $\|f\|_\omega$, which fails at $n = 4$ because $\omega(3) = 64 > 2 = \omega(4)$. Taking
  $f = \frac{1}{2}\delta_4$ gives $\|f\|_\omega = 1$ and $\|(\delta_1 + \delta_3) * f\|_\omega =
  34 > 11$ (`minExElement_opNorm_gt_eleven`), and the exact operator norm is
  $\|\delta_1 + \delta_3\|_{\omega\mathrm{op}} = 34 < 36 =
  \|\delta_1 + \delta_3\|_{\widetilde{\omega}_1}$ (`minExElement_opNorm_eq`).
-/

public section

noncomputable section

open Filter Set Topology
open DiscreteConvolution

namespace Papers.arxiv_2103_14478

/-! ### The $\min$-semigroup $\mathbb{N}_\wedge$ -/

/-- The semigroup $\mathbb{N}_\wedge = (\mathbb{N}_+, \min)$. -/
@[ext]
structure MinPNat : Type where
  /-- Underlying positive integer. -/
  val : ℕ+
  deriving DecidableEq

namespace MinPNat

/-- Multiplication on `MinPNat` is pointwise `min`. -/
instance instCommSemigroup : CommSemigroup MinPNat where
  mul a b := ⟨min a.val b.val⟩
  mul_assoc a b c := by ext; exact min_assoc a.val b.val c.val
  mul_comm a b := by ext; exact min_comm a.val b.val

/-- Underlying `ℕ+` value of `a * b` in `MinPNat`. -/
@[simp]
theorem val_mul (a b : MinPNat) : (a * b).val = min a.val b.val :=
  rfl

/-- `MinPNat` is nonempty (witnessed by `⟨1⟩`). -/
instance instNonempty : Nonempty MinPNat :=
  ⟨⟨1⟩⟩

/-- `MinPNat` is not right cancellative: `⟨2⟩ * ⟨1⟩ = ⟨3⟩ * ⟨1⟩`, while `⟨2⟩ ≠ ⟨3⟩`. -/
theorem not_isRightCancelMul : ¬ IsRightCancelMul MinPNat := by
  intro h
  have heq : (⟨2⟩ : MinPNat) * ⟨1⟩ = (⟨3⟩ : MinPNat) * ⟨1⟩ := by ext; simp
  have h23 : (⟨2⟩ : MinPNat) = ⟨3⟩ := @mul_right_cancel MinPNat _ h _ _ _ heq
  have hval : (2 : ℕ+) = 3 := congrArg MinPNat.val h23
  exact absurd hval (by decide)

/-- Every weighted convolution algebra $\ell^1(\mathbb{N}_\wedge, \omega)$ is faithful, even
though `MinPNat` is not right cancellative. -/
theorem weightedAlgebra_faithful {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {ω : MinPNat → ℝ} {hω : IsSemigroupWeight ω}
    {a : WeightedSemigroupAlgebra 𝕜 ω hω}
    (ha : ∀ x : WeightedSemigroupAlgebra 𝕜 ω hω, a * x = 0) : a = 0 := by
  ext m
  have hm := congrArg (fun z : WeightedSemigroupAlgebra 𝕜 ω hω ↦ z.ofConv m)
    (ha (WeightedSemigroupAlgebra.single ⟨m.val + 1⟩ 1))
  rw [WeightedSemigroupAlgebra.mul_single_ofConv_apply, WeightedSemigroupAlgebra.ofConv_zero_apply]
    at hm
  have hlt : m.val < m.val + 1 := Nat.lt_succ_self (m.val : ℕ)
  have hfib : (∑' s : {s : MinPNat // s * ⟨m.val + 1⟩ = m}, a.ofConv s.1 * (1 : 𝕜)) =
      a.ofConv m := by
    have hmem : m * (⟨m.val + 1⟩ : MinPNat) = m := by
      ext
      simp only [val_mul, min_eq_left_iff]
      exact hlt.le
    rw [tsum_eq_single ⟨m, hmem⟩]
    · simp
    · rintro ⟨s, hs⟩ hne
      exfalso
      apply hne
      refine Subtype.ext (MinPNat.ext ?_)
      have hs' : min s.val (m.val + 1) = m.val := congrArg MinPNat.val hs
      rcases le_total s.val (m.val + 1) with hle | hle
      · rwa [min_eq_left hle] at hs'
      · rw [min_eq_right hle] at hs'
        exact absurd hs'.symm (ne_of_lt hlt)
  rwa [hfib] at hm

end MinPNat

/-! ### Weight definition and first iterated values -/

/-- Counterexample weight on `MinPNat`: `ω(2) = 1`, `ω(4) = 2`, and `ω(n) = 4^n` otherwise. -/
def minExWeight (m : MinPNat) : ℝ :=
  if m.val = 2 then 1 else if m.val = 4 then 2 else (4 : ℝ) ^ (m.val : ℕ)

/-- Definitional formula for `minExWeight`. -/
theorem minExWeight_def (m : MinPNat) :
    minExWeight m =
      if m.val = 2 then 1 else if m.val = 4 then 2 else (4 : ℝ) ^ (m.val : ℕ) := by
  unfold minExWeight
  rfl

private theorem one_le_minExWeight (m : MinPNat) : 1 ≤ minExWeight m := by
  rw [minExWeight_def]
  split_ifs
  · exact le_rfl
  · norm_num
  · exact one_le_pow₀ (by norm_num)

private theorem minExWeight_pos (m : MinPNat) : 0 < minExWeight m :=
  lt_of_lt_of_le zero_lt_one (one_le_minExWeight m)

/-- `minExWeight` is a semigroup weight on `MinPNat`. -/
theorem minExWeight_isSemigroupWeight : IsSemigroupWeight minExWeight := by
  refine ⟨minExWeight_pos, fun a b ↦ ?_⟩
  rcases le_total a.val b.val with hab | hba
  · have hmul : a * b = a := MinPNat.ext (min_eq_left hab)
    rw [hmul]
    exact le_mul_of_one_le_right (minExWeight_pos a).le (one_le_minExWeight b)
  · have hmul : a * b = b := MinPNat.ext (min_eq_right hba)
    rw [hmul]
    exact le_mul_of_one_le_left (minExWeight_pos b).le (one_le_minExWeight a)

@[simp]
private theorem minExWeight_one : minExWeight ⟨1⟩ = 4 := by
  rw [minExWeight_def]
  norm_num [show ((1 : ℕ+) : ℕ) = 1 from rfl]

@[simp]
private theorem minExWeight_two : minExWeight ⟨2⟩ = 1 := by
  rw [minExWeight_def]
  norm_num

@[simp]
private theorem minExWeight_three : minExWeight ⟨3⟩ = 64 := by
  rw [minExWeight_def]
  norm_num [show ((3 : ℕ+) : ℕ) = 3 from rfl]

@[simp]
private theorem minExWeight_four : minExWeight ⟨4⟩ = 2 := by
  rw [minExWeight_def]
  norm_num

private theorem two_le_minExWeight_of_four_le {n : ℕ+} (hn : 4 ≤ n) :
    2 ≤ minExWeight ⟨n⟩ := by
  rw [minExWeight_def]
  have hn2 : n ≠ 2 := ne_of_gt (lt_of_lt_of_le (by decide) hn)
  split_ifs with h2 _
  · exact absurd h2 hn2
  · norm_num
  · have h4 : (4 : ℕ) ≤ (n : ℕ) := hn
    calc (2 : ℝ) ≤ (4 : ℝ) ^ (4 : ℕ) := by norm_num
      _ ≤ (4 : ℝ) ^ (n : ℕ) := by
          gcongr
          norm_num

/-- Exact value $\widetilde{\omega}_1(1) = 4$. -/
theorem nextWeight_minExWeight_one : nextWeight minExWeight ⟨1⟩ = 4 := by
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun t ↦ ?_
    have h1t : (⟨1⟩ : MinPNat) * t = ⟨1⟩ := MinPNat.ext (min_eq_left one_le)
    rw [h1t, minExWeight_one]
    exact div_le_self (by norm_num) (one_le_minExWeight t)
  · have h2 := div_le_nextWeight minExWeight_isSemigroupWeight ⟨1⟩ ⟨2⟩
    have h12 : (⟨1⟩ : MinPNat) * ⟨2⟩ = ⟨1⟩ := by ext; simp
    rwa [h12, minExWeight_one, minExWeight_two, div_one] at h2

/-- Exact value $\widetilde{\omega}_1(3) = 32$. -/
theorem nextWeight_minExWeight_three : nextWeight minExWeight ⟨3⟩ = 32 := by
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun t ↦ ?_
    rcases lt_trichotomy t.val 4 with ht | ht | ht
    · have ht_nat : (t.val : ℕ) < 4 := ht
      have ht_pos : 1 ≤ (t.val : ℕ) := t.val.pos
      have h3 : (t.val : ℕ) = 1 ∨ (t.val : ℕ) = 2 ∨ (t.val : ℕ) = 3 := by omega
      rcases h3 with h1 | h2 | h3'
      · have hteq : t = ⟨1⟩ := MinPNat.ext (PNat.coe_inj.mp h1)
        subst hteq
        have hm : (⟨3⟩ : MinPNat) * ⟨1⟩ = ⟨1⟩ := by ext; simp
        rw [hm, minExWeight_one]
        norm_num
      · have hteq : t = ⟨2⟩ := MinPNat.ext (PNat.coe_inj.mp h2)
        subst hteq
        have hm : (⟨3⟩ : MinPNat) * ⟨2⟩ = ⟨2⟩ := by ext; simp
        rw [hm, minExWeight_two]
        norm_num
      · have hteq : t = ⟨3⟩ := MinPNat.ext (PNat.coe_inj.mp h3')
        subst hteq
        have hm : (⟨3⟩ : MinPNat) * ⟨3⟩ = ⟨3⟩ := by ext; simp
        rw [hm, minExWeight_three]
        norm_num
    · have hteq : t = ⟨4⟩ := MinPNat.ext ht
      subst hteq
      have hm : (⟨3⟩ : MinPNat) * ⟨4⟩ = ⟨3⟩ := by ext; simp
      rw [hm, minExWeight_three, minExWeight_four]
      norm_num
    · have h3t : (3 : ℕ+) ≤ t.val := le_of_lt (lt_of_le_of_lt (by decide : (3 : ℕ+) ≤ 4) ht)
      have hm : (⟨3⟩ : MinPNat) * t = ⟨3⟩ := MinPNat.ext (min_eq_left h3t)
      rw [hm, minExWeight_three]
      exact (div_le_iff₀ (minExWeight_pos t)).mpr <| by
        calc (64 : ℝ) = 32 * 2 := by norm_num
          _ ≤ 32 * minExWeight t :=
              mul_le_mul_of_nonneg_left (two_le_minExWeight_of_four_le ht.le) (by norm_num)
  · have h4 := div_le_nextWeight minExWeight_isSemigroupWeight ⟨3⟩ ⟨4⟩
    have h34 : (⟨3⟩ : MinPNat) * ⟨4⟩ = ⟨3⟩ := by ext; simp
    rw [h34, minExWeight_three, minExWeight_four] at h4
    linarith

/-! ### Failure of the F-property (and correction to Solution line 217–221) -/

/-- On $\{1, 3\} \subset \mathbb{N}_\wedge$ at $r = 1/2$, the element $s = 4$ satisfies
$\frac{1}{2} \widetilde{\omega}_1(t) \le \omega(t \wedge 4)/\omega(4)$ for both $t = 1$ and
$t = 3$. -/
theorem minExWeight_half_witness :
    ∀ t ∈ ({⟨1⟩, ⟨3⟩} : Finset MinPNat),
      (1 / 2 : ℝ) * nextWeight minExWeight t ≤
        minExWeight (t * ⟨4⟩) / minExWeight ⟨4⟩ := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl
  · have hm : (⟨1⟩ : MinPNat) * ⟨4⟩ = ⟨1⟩ := by ext; simp
    rw [nextWeight_minExWeight_one, hm, minExWeight_one, minExWeight_four]
    norm_num
  · have hm : (⟨3⟩ : MinPNat) * ⟨4⟩ = ⟨3⟩ := by ext; simp
    rw [nextWeight_minExWeight_three, hm, minExWeight_three, minExWeight_four]
    norm_num

/-- Genuine refutation of the F-property for `minExWeight` using $u = \{1, 3\}$ and $r = 3/4 < 1$.
-/
theorem not_hasFProperty_minExWeight : ¬ HasFProperty minExWeight := by
  intro hF
  obtain ⟨s, hs⟩ := (hasFProperty_iff.1 hF) ({⟨1⟩, ⟨3⟩} : Finset MinPNat) (3 / 4) (by norm_num)
  have h1 : (3 : ℝ) ≤ minExWeight (⟨1⟩ * s) / minExWeight s := by
    have ht := hs ⟨1⟩ (by simp)
    rwa [nextWeight_minExWeight_one, show (3 / 4 : ℝ) * 4 = 3 by norm_num] at ht
  have h3 : (24 : ℝ) ≤ minExWeight (⟨3⟩ * s) / minExWeight s := by
    have ht := hs ⟨3⟩ (by simp)
    rwa [nextWeight_minExWeight_three, show (3 / 4 : ℝ) * 32 = 24 by norm_num] at ht
  have h1s : (⟨1⟩ : MinPNat) * s = ⟨1⟩ := MinPNat.ext (min_eq_left one_le)
  rw [h1s, minExWeight_one] at h1
  rcases lt_trichotomy s.val 3 with hs_lt | hs_eq | hs_gt
  · have hs_nat : (s.val : ℕ) < 3 := hs_lt
    have hs_pos : 1 ≤ (s.val : ℕ) := s.val.pos
    have hs12 : (s.val : ℕ) = 1 ∨ (s.val : ℕ) = 2 := by omega
    rcases hs12 with hs1 | hs2
    · have hse : s = ⟨1⟩ := MinPNat.ext (PNat.coe_inj.mp hs1)
      subst hse
      rw [minExWeight_one] at h1
      linarith
    · have hse : s = ⟨2⟩ := MinPNat.ext (PNat.coe_inj.mp hs2)
      subst hse
      have hm : (⟨3⟩ : MinPNat) * ⟨2⟩ = ⟨2⟩ := by ext; simp
      rw [hm, minExWeight_two] at h3
      linarith
  · have hse : s = ⟨3⟩ := MinPNat.ext hs_eq
    subst hse
    rw [minExWeight_three] at h1
    linarith
  · have h1' : 3 * minExWeight s ≤ 4 := (le_div_iff₀ (minExWeight_pos s)).mp h1
    have h2le : 2 ≤ minExWeight s := two_le_minExWeight_of_four_le hs_gt
    linarith

/-! ### Exact operator norm of $\delta_1 + \delta_3$ (and disproof of $\le 11$) -/

/-- The element $\delta_1 + \delta_3 \in \ell^1(\mathbb{N}_\wedge, \omega)$. -/
def minExElement : WeightedSemigroupAlgebra ℂ minExWeight minExWeight_isSemigroupWeight :=
  WeightedSemigroupAlgebra.single ⟨1⟩ 1 + WeightedSemigroupAlgebra.single ⟨3⟩ 1

/-- Exact norm $\|\delta_1 + \delta_3\|_{\widetilde{\omega}_1} = 36$. -/
theorem minExElement_norm_nextWeight :
    ‖iterIncl minExWeight_isSemigroupWeight 1 minExElement‖ = 36 := by
  have hsum :
      iterIncl minExWeight_isSemigroupWeight 1 minExElement =
        ∑ s ∈ ({⟨1⟩, ⟨3⟩} : Finset MinPNat),
          (WeightedSemigroupAlgebra.single s (1 : ℂ) :
            WeightedSemigroupAlgebra ℂ (iterWeight minExWeight 1)
              (iterWeight_isSemigroupWeight minExWeight_isSemigroupWeight 1)) := by
    rw [minExElement, map_add, iterIncl_single, iterIncl_single, Finset.sum_pair (by decide)]
  rw [hsum, WeightedSemigroupAlgebra.norm_sum_single, Finset.sum_pair (by decide)]
  simp only [norm_one, mul_one, iterWeight_one]
  rw [nextWeight_minExWeight_one, nextWeight_minExWeight_three]
  norm_num

private theorem minExElement_opNorm_lower_34 :
    34 ≤ ‖ContinuousLinearMap.mul ℂ
      (WeightedSemigroupAlgebra ℂ minExWeight minExWeight_isSemigroupWeight) minExElement‖ := by
  let x : WeightedSemigroupAlgebra ℂ minExWeight minExWeight_isSemigroupWeight :=
    ((2 : ℂ)⁻¹) • WeightedSemigroupAlgebra.single ⟨4⟩ 1
  have hx_norm : ‖x‖ = 1 := by
    dsimp only [x]
    rw [norm_smul, norm_inv, show ‖(2 : ℂ)‖ = 2 by norm_num,
      WeightedSemigroupAlgebra.norm_single, norm_one, mul_one, minExWeight_four]
    norm_num
  have h14 : (⟨1⟩ : MinPNat) * ⟨4⟩ = ⟨1⟩ := by ext; simp
  have h34 : (⟨3⟩ : MinPNat) * ⟨4⟩ = ⟨3⟩ := by ext; simp
  have hmul : minExElement * x =
      ∑ s ∈ ({⟨1⟩, ⟨3⟩} : Finset MinPNat),
        (WeightedSemigroupAlgebra.single s (1 / 2 : ℂ) :
          WeightedSemigroupAlgebra ℂ minExWeight minExWeight_isSemigroupWeight) := by
    dsimp only [minExElement, x]
    rw [add_mul, mul_smul_comm, mul_smul_comm, WeightedSemigroupAlgebra.single_mul_single,
      WeightedSemigroupAlgebra.single_mul_single, h14, h34, one_mul,
      ← WeightedSemigroupAlgebra.single_smul, ← WeightedSemigroupAlgebra.single_smul,
      mul_one, ← one_div, Finset.sum_pair (by decide)]
  have hmul_norm : ‖minExElement * x‖ = 34 := by
    rw [hmul, WeightedSemigroupAlgebra.norm_sum_single, Finset.sum_pair (by decide)]
    rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, minExWeight_one, minExWeight_three]
    norm_num
  have hle := (ContinuousLinearMap.mul ℂ
    (WeightedSemigroupAlgebra ℂ minExWeight minExWeight_isSemigroupWeight)
    minExElement).le_opNorm x
  change ‖minExElement * x‖ ≤
    ‖ContinuousLinearMap.mul ℂ
      (WeightedSemigroupAlgebra ℂ minExWeight minExWeight_isSemigroupWeight) minExElement‖ *
      ‖x‖ at hle
  rwa [hx_norm, mul_one, hmul_norm] at hle

/-- Strict lower bound $11 < \|\delta_1 + \delta_3\|_{\omega\mathrm{op}}$ witnessed by
$f = \frac{1}{2}\delta_4$, which has $\|f\|_\omega = 1$ and
$\|(\delta_1 + \delta_3) * f\|_\omega = 34$. -/
theorem minExElement_opNorm_gt_eleven :
    11 < ‖ContinuousLinearMap.mul ℂ
      (WeightedSemigroupAlgebra ℂ minExWeight minExWeight_isSemigroupWeight) minExElement‖ :=
  lt_of_lt_of_le (by norm_num) minExElement_opNorm_lower_34

private theorem norm_minExElement_mul_single_le (n : MinPNat) (c : ℂ) :
    ‖minExElement * WeightedSemigroupAlgebra.single n c‖ ≤
      34 * (minExWeight n * ‖c‖) := by
  have h1n : (⟨1⟩ : MinPNat) * n = ⟨1⟩ := MinPNat.ext (min_eq_left one_le)
  have hmul : minExElement * WeightedSemigroupAlgebra.single n c =
      WeightedSemigroupAlgebra.single ⟨1⟩ c + WeightedSemigroupAlgebra.single (⟨3⟩ * n) c := by
    dsimp only [minExElement]
    simp only [add_mul, WeightedSemigroupAlgebra.single_mul_single, one_mul, h1n]
  rw [hmul]
  rcases lt_trichotomy n.val 3 with hn_lt | hn_eq | hn_gt
  · have hn_nat : (n.val : ℕ) < 3 := hn_lt
    have hn_pos : 1 ≤ (n.val : ℕ) := n.val.pos
    have hn12 : (n.val : ℕ) = 1 ∨ (n.val : ℕ) = 2 := by omega
    rcases hn12 with hn1 | hn2
    · have hne : n = ⟨1⟩ := MinPNat.ext (PNat.coe_inj.mp hn1)
      subst hne
      have h31 : (⟨3⟩ : MinPNat) * ⟨1⟩ = ⟨1⟩ := by ext; simp
      rw [h31, ← WeightedSemigroupAlgebra.single_add, WeightedSemigroupAlgebra.norm_single,
        minExWeight_one, show ‖c + c‖ = 2 * ‖c‖ by rw [← two_mul, norm_mul]; norm_num]
      have hnn : 0 ≤ ‖c‖ := norm_nonneg c
      linarith
    · have hne : n = ⟨2⟩ := MinPNat.ext (PNat.coe_inj.mp hn2)
      subst hne
      have h32 : (⟨3⟩ : MinPNat) * ⟨2⟩ = ⟨2⟩ := by ext; simp
      rw [h32, minExWeight_two]
      have hpair :
          (WeightedSemigroupAlgebra.single (⟨1⟩ : MinPNat) c +
            WeightedSemigroupAlgebra.single ⟨2⟩ c :
              WeightedSemigroupAlgebra ℂ minExWeight minExWeight_isSemigroupWeight) =
            ∑ s ∈ ({⟨1⟩, ⟨2⟩} : Finset MinPNat), WeightedSemigroupAlgebra.single s c := by
        rw [Finset.sum_pair (by decide)]
      rw [hpair, WeightedSemigroupAlgebra.norm_sum_single, Finset.sum_pair (by decide),
        minExWeight_one, minExWeight_two]
      have hnn : 0 ≤ ‖c‖ := norm_nonneg c
      linarith
  · have hne : n = ⟨3⟩ := MinPNat.ext hn_eq
    subst hne
    have h33 : (⟨3⟩ : MinPNat) * ⟨3⟩ = ⟨3⟩ := by ext; simp
    rw [h33, minExWeight_three]
    have hpair :
        (WeightedSemigroupAlgebra.single (⟨1⟩ : MinPNat) c +
          WeightedSemigroupAlgebra.single ⟨3⟩ c :
            WeightedSemigroupAlgebra ℂ minExWeight minExWeight_isSemigroupWeight) =
          ∑ s ∈ ({⟨1⟩, ⟨3⟩} : Finset MinPNat), WeightedSemigroupAlgebra.single s c := by
      rw [Finset.sum_pair (by decide)]
    rw [hpair, WeightedSemigroupAlgebra.norm_sum_single, Finset.sum_pair (by decide),
      minExWeight_one, minExWeight_three]
    have hnn : 0 ≤ ‖c‖ := norm_nonneg c
    linarith
  · have h3n : (⟨3⟩ : MinPNat) * n = ⟨3⟩ := MinPNat.ext (min_eq_left hn_gt.le)
    rw [h3n]
    have hpair :
        (WeightedSemigroupAlgebra.single (⟨1⟩ : MinPNat) c +
          WeightedSemigroupAlgebra.single ⟨3⟩ c :
            WeightedSemigroupAlgebra ℂ minExWeight minExWeight_isSemigroupWeight) =
          ∑ s ∈ ({⟨1⟩, ⟨3⟩} : Finset MinPNat), WeightedSemigroupAlgebra.single s c := by
      rw [Finset.sum_pair (by decide)]
    rw [hpair, WeightedSemigroupAlgebra.norm_sum_single, Finset.sum_pair (by decide),
      minExWeight_one, minExWeight_three]
    have h2 : 2 ≤ minExWeight n := by
      have hn4 : (4 : ℕ+) ≤ n.val := hn_gt
      exact two_le_minExWeight_of_four_le hn4
    have hnn : 0 ≤ ‖c‖ := norm_nonneg c
    nlinarith

/-- Exact operator norm $\|\delta_1 + \delta_3\|_{\omega\mathrm{op}} = 34$. -/
theorem minExElement_opNorm_eq :
    ‖ContinuousLinearMap.mul ℂ
      (WeightedSemigroupAlgebra ℂ minExWeight minExWeight_isSemigroupWeight) minExElement‖ =
      34 := by
  refine le_antisymm ?_ minExElement_opNorm_lower_34
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f ↦ ?_
  have hsum : HasSum (fun n : MinPNat ↦ (WeightedSemigroupAlgebra.single n (f.ofConv n) :
      WeightedSemigroupAlgebra ℂ minExWeight minExWeight_isSemigroupWeight)) f :=
    WeightedSemigroupAlgebra.hasSum_single f
  have hmul : HasSum
      (fun n : MinPNat ↦ minExElement * WeightedSemigroupAlgebra.single n (f.ofConv n))
      (minExElement * f) :=
    hsum.map (ContinuousLinearMap.mul ℂ
        (WeightedSemigroupAlgebra ℂ minExWeight minExWeight_isSemigroupWeight) minExElement)
      (ContinuousLinearMap.mul ℂ
        (WeightedSemigroupAlgebra ℂ minExWeight minExWeight_isSemigroupWeight)
        minExElement).continuous
  have hsum_maj : HasSum (fun n : MinPNat ↦ 34 * (minExWeight n * ‖f.ofConv n‖)) (34 * ‖f‖) :=
    (WeightedSemigroupAlgebra.hasSum_norm f).mul_left 34
  have hsumm : Summable fun n : MinPNat ↦
      ‖minExElement * WeightedSemigroupAlgebra.single n (f.ofConv n)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_minExElement_mul_single_le n (f.ofConv n)) hsum_maj.summable
  calc ‖minExElement * f‖
      = ‖∑' n : MinPNat, minExElement * WeightedSemigroupAlgebra.single n (f.ofConv n)‖ := by
        rw [hmul.tsum_eq]
    _ ≤ ∑' n : MinPNat, ‖minExElement * WeightedSemigroupAlgebra.single n (f.ofConv n)‖ :=
        norm_tsum_le_tsum_norm hsumm
    _ ≤ ∑' n : MinPNat, 34 * (minExWeight n * ‖f.ofConv n‖) :=
        hsumm.tsum_le_tsum (fun n ↦ norm_minExElement_mul_single_le n (f.ofConv n))
          hsum_maj.summable
    _ = 34 * ‖f‖ := hsum_maj.tsum_eq

/-- Strict inequality $\|\delta_1 + \delta_3\|_{\omega\mathrm{op}} <
\|\delta_1 + \delta_3\|_{\widetilde{\omega}_1}$ (namely $34 < 36$). -/
theorem minExElement_opNorm_lt_nextWeight :
    ‖ContinuousLinearMap.mul ℂ
        (WeightedSemigroupAlgebra ℂ minExWeight minExWeight_isSemigroupWeight) minExElement‖ <
      ‖iterIncl minExWeight_isSemigroupWeight 1 minExElement‖ := by
  rw [minExElement_opNorm_eq, minExElement_norm_nextWeight]
  norm_num

end Papers.arxiv_2103_14478

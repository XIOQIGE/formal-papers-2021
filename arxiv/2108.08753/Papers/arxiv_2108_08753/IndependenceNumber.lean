module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Wigderson, "Paley-like graphs for the
   Ramsey number $r(C_4,K_t)$", arXiv:2108.08753, https://arxiv.org/abs/2108.08753. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2108_08753.ParabolaGraph

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finite.Basic

/-!
# Independence Number Bounds for the Parabola Graph $\Pi_p$

Formalizes Tait's $\Omega(p^{3/2})$ lower bound on the independence number of the parabola graph
$\Pi_p$, the matching $O(p^{3/2})$ spectral upper bound, the resulting refutation of the
$p^{1 + o(1)}$ independence-number conjecture (and its relation to Erdős's $C_4$-free
independence-number conjecture), and concrete intended-domain witnesses.

## Main declarations

- `Papers.arxiv_2108_08753.taitXFinset`,
  `Papers.arxiv_2108_08753.taitYFinset`,
  `Papers.arxiv_2108_08753.taitIndepSet`: Tait's grid
  $(0, \frac{1}{4}\sqrt{p}) \times (\frac{p}{4}, \frac{p}{2}) \subseteq \mathbb{F}_p^2$.
- `Papers.arxiv_2108_08753.isIndepSet_taitIndepSet`,
  `Papers.arxiv_2108_08753.card_taitIndepSet_eq`,
  `Papers.arxiv_2108_08753.indepNum_parabolaGraph_ge_uniform`,
  `Papers.arxiv_2108_08753.tait_indepNum_lower_asymptotic`,
  `Papers.arxiv_2108_08753.tait_isBigO_indepNum`: Tait's theorem establishing that
  `parabolaGraph p` is an independent set on `taitIndepSet p` and has independence number
  $\Omega(p^{3/2})$ (both uniformly across all odd primes and asymptotically with constant
  approaching `1 / 16`).
- `Papers.arxiv_2108_08753.parabolaKernel`,
  `Papers.arxiv_2108_08753.parabolaKernelMatrix`,
  `Papers.arxiv_2108_08753.dotProduct_adjMatrix_parabolaGraph_mulVec_ge`,
  `Papers.arxiv_2108_08753.neg_sqrt_sub_one_le_adjEigenvalues_parabolaGraph`,
  `Papers.arxiv_2108_08753.card_le_six_mul_rpow_of_isIndepSet_parabolaGraph`,
  `Papers.arxiv_2108_08753.indepNum_parabolaGraph_le`,
  `Papers.arxiv_2108_08753.indepNum_parabolaGraph_isBigO`,
  `Papers.arxiv_2108_08753.indepNum_parabolaGraph_tight`: spectral lower bound
  $-(\sqrt{p} + 1)$ on all adjacency eigenvalues of $\Pi_p$ and the $O(p^{3/2})$ upper bound on
  `(parabolaGraph p).indepNum`, showing tightness of Tait's bound up to constants.
- `Papers.arxiv_2108_08753.not_parabolaGraph_indepNum_subpolynomial`,
  `Papers.arxiv_2108_08753.not_parabolaGraph_indepNum_subpolynomial_vertices`,
  `Papers.arxiv_2108_08753.not_erdos_c4_indep_bound_of_subpolynomial_parabola`,
  `Papers.arxiv_2108_08753.witness_parabolaGraph_seventeen`: refutation of the
  $p^{1 + o(1)} = n^{1/2 + o(1)}$ conjecture, implication for Erdős's conjecture, and concrete
  `p = 17` witness.

## Source correspondence

Corresponds to `retraction.tex`:
- Theorem `` (Tait) and its proof:
  `Papers.arxiv_2108_08753.taitIndepSet`,
  `Papers.arxiv_2108_08753.isIndepSet_taitIndepSet`,
  `Papers.arxiv_2108_08753.indepNum_parabolaGraph_ge_uniform`,
  `Papers.arxiv_2108_08753.tait_indepNum_lower_asymptotic`,
  `Papers.arxiv_2108_08753.tait_isBigO_indepNum`.
- Unnumbered `rem` (spectral $O(p^{3/2})$ upper bound and tightness):
  `Papers.arxiv_2108_08753.neg_sqrt_sub_one_le_adjEigenvalues_parabolaGraph`,
  `Papers.arxiv_2108_08753.indepNum_parabolaGraph_le`,
  `Papers.arxiv_2108_08753.indepNum_parabolaGraph_isBigO`,
  `Papers.arxiv_2108_08753.indepNum_parabolaGraph_tight`.
- Abstract and prose refutation of the $p^{1 + o(1)}$ conjecture:
  `Papers.arxiv_2108_08753.not_parabolaGraph_indepNum_subpolynomial`,
  `Papers.arxiv_2108_08753.not_parabolaGraph_indepNum_subpolynomial_vertices`,
  `Papers.arxiv_2108_08753.not_erdos_c4_indep_bound_of_subpolynomial_parabola`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset SimpleGraph
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2108_08753

/-! ### 1. Tait's Grid Independent Set and $\Omega(p^{3/2})$ Lower Bound -/

/-- The integer $x$-coordinates in $(0, \frac{1}{4}\sqrt{p})$ for Tait's independent grid. -/
noncomputable def taitXFinset (p : ℕ) : Finset ℕ :=
  (Finset.range p).filter fun x : ℕ ↦ 0 < x ∧ (x : ℝ) < (1 / 4 : ℝ) * Real.sqrt p

/-- Definitional expansion of `taitXFinset`. -/
theorem taitXFinset_def (p : ℕ) :
    taitXFinset p =
      (Finset.range p).filter fun x : ℕ ↦ 0 < x ∧ (x : ℝ) < (1 / 4 : ℝ) * Real.sqrt p :=
  rfl

/-- The integer $y$-coordinates in $(\frac{p}{4}, \frac{p}{2})$ for Tait's independent grid. -/
noncomputable def taitYFinset (p : ℕ) : Finset ℕ :=
  (Finset.range p).filter fun y : ℕ ↦ (p : ℝ) / 4 < (y : ℝ) ∧ (y : ℝ) < (p : ℝ) / 2

/-- Definitional expansion of `taitYFinset`. -/
theorem taitYFinset_def (p : ℕ) :
    taitYFinset p =
      (Finset.range p).filter fun y : ℕ ↦ (p : ℝ) / 4 < (y : ℝ) ∧ (y : ℝ) < (p : ℝ) / 2 :=
  rfl

/-- Tait's grid $(0, \frac{1}{4}\sqrt{p}) \times (\frac{p}{4}, \frac{p}{2})$ embedded in
$\mathbb{F}_p^2$. -/
noncomputable def taitIndepSet (p : ℕ) : Finset (ZMod p × ZMod p) :=
  (taitXFinset p ×ˢ taitYFinset p).image fun xy ↦ ((xy.1 : ZMod p), (xy.2 : ZMod p))

/-- Definitional expansion of `taitIndepSet`. -/
theorem taitIndepSet_def (p : ℕ) :
    taitIndepSet p =
      (taitXFinset p ×ˢ taitYFinset p).image fun xy ↦ ((xy.1 : ZMod p), (xy.2 : ZMod p)) :=
  rfl

private lemma real_lt_quarter_sqrt_iff {x p : ℕ} :
    (x : ℝ) < (1 / 4 : ℝ) * Real.sqrt p ↔ 16 * x ^ 2 < p := by
  have h1 : (x : ℝ) < (1 / 4 : ℝ) * Real.sqrt p ↔ 4 * (x : ℝ) < Real.sqrt p := by
    constructor <;> intro h <;> linarith
  rw [h1, Real.lt_sqrt (by positivity)]
  have hsq : (4 * (x : ℝ)) ^ 2 = ((16 * x ^ 2 : ℕ) : ℝ) := by push_cast; ring
  rw [hsq, Nat.cast_lt]

private lemma real_quarter_lt_and_lt_half_iff {y p : ℕ} :
    ((p : ℝ) / 4 < (y : ℝ) ∧ (y : ℝ) < (p : ℝ) / 2) ↔ p < 4 * y ∧ 2 * y < p := by
  rw [div_lt_iff₀ (by norm_num), lt_div_iff₀ (by norm_num)]
  have h1 : (p : ℝ) < (y : ℝ) * 4 ↔ p < 4 * y := by
    rw [← Nat.cast_lt (α := ℝ)]
    push_cast
    rw [mul_comm]
  have h2 : (y : ℝ) * 2 < (p : ℝ) ↔ 2 * y < p := by
    rw [← Nat.cast_lt (α := ℝ)]
    push_cast
    rw [mul_comm]
  exact and_congr h1 h2

/-- Membership in `taitXFinset p` in terms of the real interval $(0, \frac{1}{4}\sqrt{p})$. -/
theorem mem_taitXFinset_iff {p x : ℕ} :
    x ∈ taitXFinset p ↔ 0 < x ∧ (x : ℝ) < (1 / 4 : ℝ) * Real.sqrt p := by
  rw [taitXFinset_def, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨_, hlt⟩
  have hnat : 16 * x ^ 2 < p := real_lt_quarter_sqrt_iff.mp hlt
  have hx_le : x ≤ 16 * x ^ 2 := by
    rcases x with _ | x'
    · simp
    · have : 1 ≤ x' + 1 := Nat.succ_pos x'
      nlinarith
  exact lt_of_le_of_lt hx_le hnat

/-- Purely natural-number characterization of membership in `taitXFinset p`:
`1 ≤ x` and `16 * x ^ 2 < p`. -/
theorem mem_taitXFinset_iff_nat {p x : ℕ} :
    x ∈ taitXFinset p ↔ 1 ≤ x ∧ 16 * x ^ 2 < p := by
  rw [mem_taitXFinset_iff, real_lt_quarter_sqrt_iff, Nat.pos_iff_ne_zero, Nat.one_le_iff_ne_zero]

/-- Membership in `taitYFinset p` in terms of the real interval $(\frac{p}{4}, \frac{p}{2})$. -/
theorem mem_taitYFinset_iff {p y : ℕ} :
    y ∈ taitYFinset p ↔ (p : ℝ) / 4 < (y : ℝ) ∧ (y : ℝ) < (p : ℝ) / 2 := by
  rw [taitYFinset_def, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro h
  have h2y : 2 * y < p := (real_quarter_lt_and_lt_half_iff.mp h).2
  omega

/-- Purely natural-number characterization of membership in `taitYFinset p`:
`p < 4 * y` and `2 * y < p`. -/
theorem mem_taitYFinset_iff_nat {p y : ℕ} :
    y ∈ taitYFinset p ↔ p < 4 * y ∧ 2 * y < p :=
  mem_taitYFinset_iff.trans real_quarter_lt_and_lt_half_iff

/-- Membership characterization for `taitIndepSet p`. -/
theorem mem_taitIndepSet_iff {p : ℕ} {v : ZMod p × ZMod p} :
    v ∈ taitIndepSet p ↔
      ∃ x ∈ taitXFinset p, ∃ y ∈ taitYFinset p, v = ((x : ZMod p), (y : ZMod p)) := by
  simp only [taitIndepSet_def, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h.symm⟩,
    fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h.symm⟩⟩

/-- Exact cardinality of `taitIndepSet p`: `(taitXFinset p).card * (taitYFinset p).card`. -/
theorem card_taitIndepSet_eq (p : ℕ) :
    (taitIndepSet p).card = (taitXFinset p).card * (taitYFinset p).card := by
  rw [taitIndepSet_def, Finset.card_image_of_injOn, Finset.card_product]
  rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
  rw [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_coe,
    taitXFinset_def, taitYFinset_def, Finset.mem_filter, Finset.mem_range,
    Finset.mem_filter, Finset.mem_range] at h₁ h₂
  simp only [Prod.mk.injEq] at heq
  have hx : x₁ = x₂ := by
    have hval := congrArg ZMod.val heq.1
    rwa [ZMod.val_natCast_of_lt h₁.1.1, ZMod.val_natCast_of_lt h₂.1.1] at hval
  have hy : y₁ = y₂ := by
    have hval := congrArg ZMod.val heq.2
    rwa [ZMod.val_natCast_of_lt h₁.2.1, ZMod.val_natCast_of_lt h₂.2.1] at hval
  exact Prod.ext hx hy

/-- For any $x, z \in (0, \frac{1}{4}\sqrt{p})$, $(x + z)^2$ lies strictly in $(0, \frac{p}{4})$. -/
theorem tait_sum_sq_lt_quarter {p x z : ℕ} (hx : x ∈ taitXFinset p) (hz : z ∈ taitXFinset p) :
    0 < (x + z) ^ 2 ∧ 4 * (x + z) ^ 2 < p := by
  obtain ⟨hx1, hx2⟩ := mem_taitXFinset_iff_nat.mp hx
  obtain ⟨hz1, hz2⟩ := mem_taitXFinset_iff_nat.mp hz
  refine ⟨by positivity, ?_⟩
  have h1 : 16 * (x + z) ^ 2 ≤ 32 * (x ^ 2 + z ^ 2) := by
    have hnonneg : 0 ≤ ((x : ℤ) - (z : ℤ)) ^ 2 := sq_nonneg _
    zify
    linarith
  omega

/-- For any $y, w \in (\frac{p}{4}, \frac{p}{2})$, $y + w$ lies strictly in $(\frac{p}{2}, p)$. -/
theorem tait_half_lt_sum {p y w : ℕ} (hy : y ∈ taitYFinset p) (hw : w ∈ taitYFinset p) :
    p < 2 * (y + w) ∧ y + w < p := by
  rw [mem_taitYFinset_iff_nat] at hy hw
  omega

/-- Tait's grid `taitIndepSet p` is an independent set in `parabolaGraph p` for every `p`. -/
theorem isIndepSet_taitIndepSet (p : ℕ) :
    (parabolaGraph p).IsIndepSet (taitIndepSet p : Set (ZMod p × ZMod p)) := by
  intro u hu v hv _
  rw [Finset.mem_coe, mem_taitIndepSet_iff] at hu hv
  rcases hu with ⟨x, hx, y, hy, rfl⟩
  rcases hv with ⟨z, hz, w, hw, rfl⟩
  rw [parabolaGraph_adj, not_and]
  intro _ heq
  obtain ⟨_, h4sq⟩ := tait_sum_sq_lt_quarter hx hz
  obtain ⟨hp2, hyw⟩ := tait_half_lt_sum hy hw
  have hsq_lt_p : (x + z) ^ 2 < p := by omega
  have hcast : (((x + z) ^ 2 : ℕ) : ZMod p) = ((y + w : ℕ) : ZMod p) := by
    push_cast
    exact heq
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt hsq_lt_p, ZMod.val_natCast_of_lt hyw] at hval
  omega

private lemma taitXFinset_card_ge_nat_sqrt (p : ℕ) :
    Nat.sqrt ((p - 1) / 16) ≤ (taitXFinset p).card := by
  set k := Nat.sqrt ((p - 1) / 16)
  have hsub : Finset.Icc 1 k ⊆ taitXFinset p := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    rw [mem_taitXFinset_iff_nat]
    refine ⟨hx.1, ?_⟩
    have hsq1 : x ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hx.2 2
    have hsq2 : k ^ 2 ≤ (p - 1) / 16 := by
      rw [sq]
      exact Nat.sqrt_le ((p - 1) / 16)
    have h16 : 16 * ((p - 1) / 16) ≤ p - 1 := Nat.mul_div_le (p - 1) 16
    have hp_pos : 1 ≤ p := by
      by_contra! hp0
      have hpz : p = 0 := by omega
      subst hpz
      simp [k] at hx
      omega
    omega
  have hcard := Finset.card_le_card hsub
  rwa [Nat.card_Icc, Nat.add_sub_cancel] at hcard

private lemma taitYFinset_card_ge (p : ℕ) :
    (p - 1) / 2 - p / 4 ≤ (taitYFinset p).card := by
  have hsub : Finset.Icc (p / 4 + 1) ((p - 1) / 2) ⊆ taitYFinset p := by
    intro y hy
    rw [Finset.mem_Icc] at hy
    rw [mem_taitYFinset_iff_nat]
    omega
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  omega

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
    Real.rpow_add' hx (by norm_num), Real.rpow_one]

/-- For `17 ≤ p`, Tait's grid `taitIndepSet p` has size at least `(1 / 264) * p ^ (3 / 2)`. -/
theorem card_taitIndepSet_ge_of_seventeen_le {p : ℕ} (hp : 17 ≤ p) :
    (1 / 264 : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 2) ≤ ((taitIndepSet p).card : ℝ) := by
  set k := Nat.sqrt ((p - 1) / 16)
  have hk_pos : 1 ≤ k := by
    rw [Nat.le_sqrt]
    omega
  have hlt : (p - 1) / 16 < (k + 1) ^ 2 := by
    simpa [sq, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt ((p - 1) / 16)
  have h4k : (k + 1) ^ 2 ≤ 4 * k ^ 2 := by nlinarith
  have hdiv16 : p - 16 ≤ 16 * ((p - 1) / 16) := by omega
  have hp17 : p ≤ 17 * (p - 16) := by omega
  have hk_sq_real : (p : ℝ) ≤ 1088 * (k : ℝ) ^ 2 := by
    have hnat : p ≤ 1088 * k ^ 2 := by omega
    exact_mod_cast hnat
  have hk_real : Real.sqrt p / 33 ≤ (k : ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (k : ℝ) * 33)]
    apply Real.sqrt_le_sqrt
    have h33 : ((k : ℝ) * 33) ^ 2 = 1089 * (k : ℝ) ^ 2 := by ring
    have hk0 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg _
    linarith
  have hy_nat : p ≤ 8 * ((p - 1) / 2 - p / 4) := by omega
  have hy_real : (p : ℝ) / 8 ≤ (((p - 1) / 2 - p / 4 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    have hnat : (p : ℝ) ≤ ((8 * ((p - 1) / 2 - p / 4) : ℕ) : ℝ) := Nat.cast_le.mpr hy_nat
    push_cast at hnat
    linarith
  have hx_card : (k : ℝ) ≤ ((taitXFinset p).card : ℝ) :=
    Nat.cast_le.mpr (taitXFinset_card_ge_nat_sqrt p)
  have hy_card : (((p - 1) / 2 - p / 4 : ℕ) : ℝ) ≤ ((taitYFinset p).card : ℝ) :=
    Nat.cast_le.mpr (taitYFinset_card_ge p)
  rw [card_taitIndepSet_eq, Nat.cast_mul, rpow_three_halves_eq_mul_sqrt (Nat.cast_nonneg p)]
  calc (1 / 264 : ℝ) * ((p : ℝ) * Real.sqrt p)
      = (Real.sqrt p / 33) * ((p : ℝ) / 8) := by ring
    _ ≤ ((taitXFinset p).card : ℝ) * ((taitYFinset p).card : ℝ) := by
        refine mul_le_mul (hk_real.trans hx_card) (hy_real.trans hy_card) (by positivity) ?_
        exact Nat.cast_nonneg _

/-- Uniform lower bound for Tait's theorem: for every prime `p`,
`(parabolaGraph p).indepNum ≥ (1 / 264) * p ^ (3 / 2)`. -/
theorem indepNum_parabolaGraph_ge_uniform {p : ℕ} (hp : p.Prime) :
    (1 / 264 : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 2) ≤ ((parabolaGraph p).indepNum : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hp17 : 17 ≤ p
  · have hind : ((taitIndepSet p).card : ℝ) ≤ ((parabolaGraph p).indepNum : ℝ) :=
      Nat.cast_le.mpr (isIndepSet_taitIndepSet p).card_le_indepNum
    exact (card_taitIndepSet_ge_of_seventeen_le hp17).trans hind
  · have h1_le : 1 ≤ (parabolaGraph p).indepNum := by
      have hs : ({((0 : ZMod p), (0 : ZMod p))} : Finset (ZMod p × ZMod p)).card ≤
          (parabolaGraph p).indepNum := by
        refine SimpleGraph.IsIndepSet.card_le_indepNum ?_
        simp
      simpa using hs
    have hp_lt : (p : ℝ) < 17 := by exact_mod_cast (by omega : p < 17)
    have hsqrt_lt : Real.sqrt p < 5 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    rw [rpow_three_halves_eq_mul_sqrt (Nat.cast_nonneg p)]
    have h1 : (1 : ℝ) ≤ ((parabolaGraph p).indepNum : ℝ) := by exact_mod_cast h1_le
    nlinarith [Real.sqrt_nonneg p]

/-- Sharp asymptotic lower bound from Tait's construction: for every `ε > 0`, eventually as
`p → ∞`, `(taitIndepSet p).card ≥ (1 / 16 - ε) * p ^ (3 / 2)`. -/
theorem eventually_card_taitIndepSet_ge {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in Filter.atTop,
      ((1 / 16 : ℝ) - ε) * (p : ℝ) ^ ((3 : ℝ) / 2) ≤ ((taitIndepSet p).card : ℝ) := by
  by_cases hle : (1 / 16 : ℝ) - ε ≤ 0
  · refine Filter.Eventually.of_forall fun p ↦ ?_
    have hrpow : 0 ≤ (p : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg p) _
    exact (mul_nonpos_of_nonpos_of_nonneg hle hrpow).trans (Nat.cast_nonneg _)
  · push Not at hle
    obtain ⟨M, hM⟩ := exists_nat_gt (4 / ε)
    have h64_lt : (64 : ℝ) < 4 / ε := by
      rw [lt_div_iff₀ hε]
      linarith
    have h64_M : (64 : ℝ) < M := h64_lt.trans hM
    filter_upwards [Filter.eventually_ge_atTop ((M + 2) ^ 2)] with p hp
    have hsqrt_ge : (M : ℝ) + 2 ≤ Real.sqrt p := by
      rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg p)]
      exact_mod_cast hp
    have h8_le_sqrt : (8 : ℝ) ≤ Real.sqrt p := by linarith
    set k := Nat.sqrt ((p - 1) / 16)
    have hlt_sq : (p - 1) / 16 < (k + 1) ^ 2 := by
      simpa [sq, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt ((p - 1) / 16)
    have hsub16 : p - 16 ≤ 16 * ((p - 1) / 16) := by omega
    have hp_lt_k : (p : ℝ) < 16 * ((k : ℝ) + 2) ^ 2 := by
      have hp_nat : p < 16 * (k + 1) ^ 2 + 17 := by omega
      have hsq : (k + 1) ^ 2 + 1 ≤ (k + 2) ^ 2 := by
        ring_nf
        omega
      have hnat : p < 16 * (k + 2) ^ 2 := by omega
      exact_mod_cast hnat
    have hk_lower : Real.sqrt p / 4 - 2 ≤ (k : ℝ) := by
      have hsq_lt : (Real.sqrt p / 4) ^ 2 < ((k : ℝ) + 2) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
        linarith
      have hsqrt_lt : Real.sqrt p / 4 < (k : ℝ) + 2 := by nlinarith [Real.sqrt_nonneg p]
      linarith
    have hy_lower : (p : ℝ) / 4 - 2 ≤ (((p - 1) / 2 - p / 4 : ℕ) : ℝ) := by
      have hnat : p ≤ 4 * ((p - 1) / 2 - p / 4) + 8 := by omega
      have hreal : (p : ℝ) ≤ 4 * (((p - 1) / 2 - p / 4 : ℕ) : ℝ) + 8 := by exact_mod_cast hnat
      linarith
    have hx_nonneg : 0 ≤ Real.sqrt p / 4 - 2 := by linarith
    have h64_le_p : (64 : ℝ) ≤ p := by
      have := Real.sq_sqrt (Nat.cast_nonneg p)
      nlinarith
    have hy_nonneg : 0 ≤ (p : ℝ) / 4 - 2 := by linarith
    have hprod_card :
        (Real.sqrt p / 4 - 2) * ((p : ℝ) / 4 - 2) ≤ ((taitIndepSet p).card : ℝ) := by
      rw [card_taitIndepSet_eq, Nat.cast_mul]
      have hx_le : (k : ℝ) ≤ ((taitXFinset p).card : ℝ) :=
        Nat.cast_le.mpr (taitXFinset_card_ge_nat_sqrt p)
      have hy_le : (((p - 1) / 2 - p / 4 : ℕ) : ℝ) ≤ ((taitYFinset p).card : ℝ) :=
        Nat.cast_le.mpr (taitYFinset_card_ge p)
      exact mul_le_mul (hk_lower.trans hx_le) (hy_lower.trans hy_le) hy_nonneg
        (Nat.cast_nonneg _)
    have herr_bound : (p : ℝ) / 2 + Real.sqrt p / 2 ≤ ε * ((p : ℝ) * Real.sqrt p) := by
      have hM_eps : 4 ≤ ε * (M : ℝ) := by
        have h := (div_le_iff₀ hε).mp hM.le
        linarith
      have hM_sqrt : (M : ℝ) ≤ Real.sqrt p := by linarith
      have hsqrt_le_p : Real.sqrt p ≤ (p : ℝ) := by
        have := Real.sq_sqrt (Nat.cast_nonneg p)
        nlinarith
      have h4_eps_sqrt : 4 ≤ ε * Real.sqrt p :=
        hM_eps.trans (mul_le_mul_of_nonneg_left hM_sqrt hε.le)
      have h4_eps_p : 4 ≤ ε * (p : ℝ) :=
        h4_eps_sqrt.trans (mul_le_mul_of_nonneg_left hsqrt_le_p hε.le)
      have h1 : (p : ℝ) / 2 ≤ (ε / 2) * ((p : ℝ) * Real.sqrt p) := by
        have hstep : 1 ≤ ε * Real.sqrt p := by linarith
        calc (p : ℝ) / 2 = (1 / 2) * (p : ℝ) * 1 := by ring
          _ ≤ (1 / 2) * (p : ℝ) * (ε * Real.sqrt p) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = (ε / 2) * ((p : ℝ) * Real.sqrt p) := by ring
      have h2 : Real.sqrt p / 2 ≤ (ε / 2) * ((p : ℝ) * Real.sqrt p) := by
        have hstep : 1 ≤ ε * (p : ℝ) := by linarith
        calc Real.sqrt p / 2 = (1 / 2) * Real.sqrt p * 1 := by ring
          _ ≤ (1 / 2) * Real.sqrt p * (ε * (p : ℝ)) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = (ε / 2) * ((p : ℝ) * Real.sqrt p) := by ring
      linarith
    rw [rpow_three_halves_eq_mul_sqrt (Nat.cast_nonneg p)]
    have hexpand :
        (Real.sqrt p / 4 - 2) * ((p : ℝ) / 4 - 2) =
          (1 / 16 : ℝ) * ((p : ℝ) * Real.sqrt p) - ((p : ℝ) / 2 + Real.sqrt p / 2) + 4 := by
      ring
    linarith

/-- **Tait's Theorem** (`thm:tait` in the source paper): for every `ε > 0`, eventually for all
odd primes `p`, `(parabolaGraph p).indepNum ≥ (1 / 16 - ε) * p ^ (3 / 2)`. -/
theorem tait_indepNum_lower_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in Filter.atTop, p.Prime → Odd p →
      ((1 / 16 : ℝ) - ε) * (p : ℝ) ^ ((3 : ℝ) / 2) ≤ ((parabolaGraph p).indepNum : ℝ) := by
  filter_upwards [eventually_card_taitIndepSet_ge hε] with p hp hprime _
  have : Fact p.Prime := ⟨hprime⟩
  exact hp.trans (Nat.cast_le.mpr (isIndepSet_taitIndepSet p).card_le_indepNum)

/-- **Tait's Theorem (`IsBigO` form)**: `p ^ (3 / 2) = O((parabolaGraph p).indepNum)` as
`p → ∞` along odd primes, i.e. `(parabolaGraph p).indepNum = Ω(p ^ (3 / 2))`. -/
theorem tait_isBigO_indepNum :
    (fun p : {p : ℕ // p.Prime ∧ Odd p} ↦ (p.1 : ℝ) ^ ((3 : ℝ) / 2)) =O[Filter.atTop]
      (fun p : {p : ℕ // p.Prime ∧ Odd p} ↦ ((parabolaGraph p.1).indepNum : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨264, Filter.Eventually.of_forall fun p ↦ ?_⟩
  have hge := indepNum_parabolaGraph_ge_uniform p.2.1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p.1) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  linarith

/-! ### 2. Spectral Upper Bound $O(p^{3/2})$ and Tightness -/

/-- The `0`-`1` parabola incidence kernel on $\mathbb{F}_p^2$:
`1` if `(u.1 + v.1) ^ 2 = u.2 + v.2` and `0` otherwise (agreeing with
`(parabolaGraph p).adjMatrix ℝ` off the diagonal). -/
def parabolaKernel (p : ℕ) (u v : ZMod p × ZMod p) : ℝ :=
  if (u.1 + v.1) ^ 2 = u.2 + v.2 then 1 else 0

/-- Definitional expansion of `parabolaKernel`. -/
theorem parabolaKernel_def (p : ℕ) (u v : ZMod p × ZMod p) :
    parabolaKernel p u v = if (u.1 + v.1) ^ 2 = u.2 + v.2 then 1 else 0 :=
  rfl

/-- The symmetric matrix on $\mathbb{F}_p^2$ induced by `parabolaKernel p`. -/
def parabolaKernelMatrix (p : ℕ) : Matrix (ZMod p × ZMod p) (ZMod p × ZMod p) ℝ :=
  Matrix.of (parabolaKernel p)

/-- Definitional expansion of `parabolaKernelMatrix`. -/
theorem parabolaKernelMatrix_def (p : ℕ) :
    parabolaKernelMatrix p = Matrix.of (parabolaKernel p) :=
  rfl

private lemma parabolaKernel_comm (p : ℕ) (u v : ZMod p × ZMod p) :
    parabolaKernel p u v = parabolaKernel p v u := by
  simp only [parabolaKernel_def, add_comm]

private lemma parabolaKernel_le_one (p : ℕ) (u v : ZMod p × ZMod p) :
    parabolaKernel p u v ≤ 1 := by
  dsimp only [parabolaKernel]
  split_ifs <;> norm_num

/-- Every row sum of `parabolaKernel p` (`p ≠ 0`) equals `p`. -/
theorem sum_parabolaKernel_eq (p : ℕ) [NeZero p] (u : ZMod p × ZMod p) :
    ∑ v : ZMod p × ZMod p, parabolaKernel p u v = (p : ℝ) := by
  classical
  let φ : ZMod p → ZMod p × ZMod p := fun z ↦ (z, (u.1 + z) ^ 2 - u.2)
  have hφ_inj : Function.Injective φ := fun _ _ h ↦ (Prod.ext_iff.mp h).1
  have hfilter :
      (Finset.univ.filter fun v : ZMod p × ZMod p ↦ (u.1 + v.1) ^ 2 = u.2 + v.2) =
        Finset.univ.image φ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, φ]
    refine ⟨fun h ↦ ⟨v.1, Prod.ext rfl (by dsimp only; rw [h]; ring)⟩, ?_⟩
    rintro ⟨z, rfl⟩
    dsimp only
    ring
  simp only [parabolaKernel_def]
  rw [← Finset.sum_filter, Finset.sum_const, hfilter,
    Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]

private lemma two_walk_parabola_card {p : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    (u w : ZMod p × ZMod p) :
    (Finset.univ.filter fun v : ZMod p × ZMod p ↦
        (u.1 + v.1) ^ 2 = u.2 + v.2 ∧ (v.1 + w.1) ^ 2 = v.2 + w.2).card =
      1 + (if u = w then p else 0) - (if u.1 = w.1 then 1 else 0) := by
  have hp : p.Prime := Fact.out
  by_cases huw : u = w
  · subst huw
    simp only [↓reduceIte, Nat.add_sub_cancel_right, Nat.add_comm 1 p]
    let φ : ZMod p → ZMod p × ZMod p := fun z ↦ (z, (u.1 + z) ^ 2 - u.2)
    have hφ_inj : Function.Injective φ := fun _ _ h ↦ (Prod.ext_iff.mp h).1
    have hfilter :
        (Finset.univ.filter fun v : ZMod p × ZMod p ↦
            (u.1 + v.1) ^ 2 = u.2 + v.2 ∧ (v.1 + u.1) ^ 2 = v.2 + u.2) =
          Finset.univ.image φ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, φ]
      refine ⟨fun ⟨h1, _⟩ ↦ ⟨v.1, Prod.ext rfl (by dsimp only; rw [h1]; ring)⟩, ?_⟩
      rintro ⟨z, rfl⟩
      dsimp only
      refine ⟨by ring, by ring⟩
    rw [hfilter, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, ZMod.card]
  · simp only [huw, ↓reduceIte, add_zero]
    by_cases hx : u.1 = w.1
    · simp only [hx, ↓reduceIte, Nat.sub_self]
      have hy : u.2 ≠ w.2 := fun h2 ↦ huw (Prod.ext hx h2)
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [add_comm v.1 w.1, add_comm v.2 w.2] at hv
      exact hy (add_right_cancel (hv.1.symm.trans hv.2))
    · simp only [hx, ↓reduceIte, Nat.sub_zero]
      have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero_of_odd_prime hp hp_odd
      let z₀ : ZMod p := (u.2 - w.2) * (2 * (u.1 - w.1))⁻¹ - (u.1 + w.1) * 2⁻¹
      let t₀ : ZMod p := (u.1 + z₀) ^ 2 - u.2
      have h2den : 2 * (u.1 - w.1) ≠ 0 := mul_ne_zero h2 (sub_ne_zero.mpr hx)
      have hz₀_eq : (u.1 - w.1) * (u.1 + w.1 + 2 * z₀) = u.2 - w.2 := by
        dsimp only [z₀]
        have hpart1 : (u.1 - w.1) * (2 * ((u.2 - w.2) * (2 * (u.1 - w.1))⁻¹)) = u.2 - w.2 := by
          calc (u.1 - w.1) * (2 * ((u.2 - w.2) * (2 * (u.1 - w.1))⁻¹))
              = (u.2 - w.2) * ((2 * (u.1 - w.1)) * (2 * (u.1 - w.1))⁻¹) := by ring
            _ = u.2 - w.2 := by rw [mul_inv_cancel₀ h2den, mul_one]
        have hpart2 : (u.1 - w.1) * ((u.1 + w.1) - 2 * ((u.1 + w.1) * 2⁻¹)) = 0 := by
          have h2inv : 2 * ((u.1 + w.1) * 2⁻¹) = u.1 + w.1 := by
            calc 2 * ((u.1 + w.1) * 2⁻¹) = (u.1 + w.1) * (2 * 2⁻¹) := by ring
              _ = u.1 + w.1 := by rw [mul_inv_cancel₀ h2, mul_one]
          rw [h2inv, sub_self, mul_zero]
        linear_combination hpart1 + hpart2
      have hv₀_mem :
          (z₀, t₀) ∈ Finset.univ.filter fun v : ZMod p × ZMod p ↦
            (u.1 + v.1) ^ 2 = u.2 + v.2 ∧ (v.1 + w.1) ^ 2 = v.2 + w.2 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by dsimp only [t₀]; ring, ?_⟩
        dsimp only [t₀]
        linear_combination -hz₀_eq
      rw [Finset.card_eq_one]
      refine ⟨(z₀, t₀), ?_⟩
      rw [Finset.eq_singleton_iff_unique_mem]
      refine ⟨hv₀_mem, fun ⟨z, t⟩ hzt ↦ ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hzt
      have hz_eq : (u.1 - w.1) * (u.1 + w.1 + 2 * z) = u.2 - w.2 := by
        linear_combination hzt.1 - hzt.2
      have hmul : (u.1 - w.1) * (2 * (z - z₀)) = 0 := by
        linear_combination hz_eq - hz₀_eq
      have h2z : 2 * (z - z₀) = 0 := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hx)
      have hz : z = z₀ := sub_eq_zero.mp ((mul_eq_zero.mp h2z).resolve_left h2)
      subst hz
      have ht : t = t₀ := by
        dsimp only [t₀]
        linear_combination -hzt.1
      exact Prod.ext rfl ht

/-- Gram-matrix entry identity for `parabolaKernel p` over an odd prime `p`:
`∑ v, parabolaKernel p u v * parabolaKernel p v w = 1 + p · δ_{u,w} - δ_{u.1, w.1}`. -/
theorem sum_parabolaKernel_mul_eq {p : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    (u w : ZMod p × ZMod p) :
    ∑ v : ZMod p × ZMod p, parabolaKernel p u v * parabolaKernel p v w =
      1 + (if u = w then (p : ℝ) else 0) - (if u.1 = w.1 then (1 : ℝ) else 0) := by
  classical
  have hprod : ∀ v : ZMod p × ZMod p,
      parabolaKernel p u v * parabolaKernel p v w =
        if (u.1 + v.1) ^ 2 = u.2 + v.2 ∧ (v.1 + w.1) ^ 2 = v.2 + w.2 then 1 else 0 := by
    intro v
    dsimp only [parabolaKernel]
    split_ifs <;> simp_all
  simp_rw [hprod]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    two_walk_parabola_card hp_odd u w]
  have hle : (if u.1 = w.1 then 1 else 0) ≤ 1 + (if u = w then p else 0) := by
    split_ifs <;> omega
  rw [Nat.cast_sub hle]
  push_cast
  split_ifs <;> ring

private lemma norm_sq_parabolaKernelMatrix_mulVec_of_sum_zero {p : ℕ} [Fact p.Prime]
    (hp_odd : Odd p) {f : (ZMod p × ZMod p) → ℝ} (hf : ∑ u, f u = 0) :
    (parabolaKernelMatrix p *ᵥ f) ⬝ᵥ (parabolaKernelMatrix p *ᵥ f) ≤ (p : ℝ) * (f ⬝ᵥ f) := by
  have hquad :
      (parabolaKernelMatrix p *ᵥ f) ⬝ᵥ (parabolaKernelMatrix p *ᵥ f) =
        ∑ u, ∑ w, f u * f w *
          (1 + (if u = w then (p : ℝ) else 0) - (if u.1 = w.1 then (1 : ℝ) else 0)) := by
    simp only [dotProduct, Matrix.mulVec, parabolaKernelMatrix_def, Matrix.of_apply]
    calc ∑ v, (∑ u, parabolaKernel p v u * f u) * (∑ w, parabolaKernel p v w * f w)
        = ∑ v, ∑ u, ∑ w, f u * f w * (parabolaKernel p u v * parabolaKernel p v w) := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [parabolaKernel_comm p v u]
            ring
      _ = ∑ u, ∑ w, f u * f w * (∑ v, parabolaKernel p u v * parabolaKernel p v w) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [← Finset.mul_sum]
      _ = ∑ u, ∑ w, f u * f w *
            (1 + (if u = w then (p : ℝ) else 0) - (if u.1 = w.1 then (1 : ℝ) else 0)) := by
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
            rw [sum_parabolaKernel_mul_eq hp_odd u w]
  have h1 : (∑ u, ∑ w, f u * f w * (1 : ℝ)) = 0 := by
    simp_rw [mul_one, ← Finset.mul_sum, hf, mul_zero, Finset.sum_const_zero]
  have h2 : (∑ u, ∑ w, f u * f w * (if u = w then (p : ℝ) else 0)) = (p : ℝ) * (f ⬝ᵥ f) := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    ring
  have h3 : 0 ≤ ∑ u : ZMod p × ZMod p, ∑ w : ZMod p × ZMod p,
      f u * f w * (if u.1 = w.1 then (1 : ℝ) else 0) := by
    have heq :
        (∑ u : ZMod p × ZMod p, ∑ w : ZMod p × ZMod p,
          f u * f w * (if u.1 = w.1 then (1 : ℝ) else 0)) =
          ∑ x : ZMod p, (∑ y : ZMod p, f (x, y)) ^ 2 := by
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hinner :
          (∑ y : ZMod p, ∑ x' : ZMod p, ∑ y' : ZMod p,
            f (x, y) * f (x', y') * (if x = x' then (1 : ℝ) else 0)) =
            ∑ y : ZMod p, ∑ y' : ZMod p, f (x, y) * f (x, y') := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y' _ ↦ ?_
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hinner, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum]
    rw [heq]
    exact Finset.sum_nonneg fun x _ ↦ sq_nonneg _
  have hsplit :
      (∑ u, ∑ w, f u * f w *
        (1 + (if u = w then (p : ℝ) else 0) - (if u.1 = w.1 then (1 : ℝ) else 0))) =
        (∑ u, ∑ w, f u * f w * (1 : ℝ)) +
          (∑ u, ∑ w, f u * f w * (if u = w then (p : ℝ) else 0)) -
          (∑ u, ∑ w, f u * f w * (if u.1 = w.1 then (1 : ℝ) else 0)) := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith

private lemma dotProduct_parabolaKernelMatrix_mulVec_of_sum_zero {p : ℕ} [Fact p.Prime]
    (hp_odd : Odd p) {f : (ZMod p × ZMod p) → ℝ} (hf : ∑ u, f u = 0) :
    -(Real.sqrt p) * (f ⬝ᵥ f) ≤ f ⬝ᵥ (parabolaKernelMatrix p *ᵥ f) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (fun v ↦ (parabolaKernelMatrix p *ᵥ f) v)
  have hnorm := norm_sq_parabolaKernelMatrix_mulVec_of_sum_zero hp_odd hf
  have hff : 0 ≤ f ⬝ᵥ f := Finset.sum_nonneg fun u _ ↦ mul_self_nonneg (f u)
  have hsq_le : (f ⬝ᵥ (parabolaKernelMatrix p *ᵥ f)) ^ 2 ≤ (Real.sqrt p * (f ⬝ᵥ f)) ^ 2 := by
    have hdot_sq : (f ⬝ᵥ (parabolaKernelMatrix p *ᵥ f)) ^ 2 =
        (∑ v, f v * (parabolaKernelMatrix p *ᵥ f) v) ^ 2 := rfl
    have hff_eq : (∑ v, f v ^ 2) = f ⬝ᵥ f := by
      simp only [dotProduct, sq]
    have hMff_eq : (∑ v, (parabolaKernelMatrix p *ᵥ f) v ^ 2) =
        (parabolaKernelMatrix p *ᵥ f) ⬝ᵥ (parabolaKernelMatrix p *ᵥ f) := by
      simp only [dotProduct, sq]
    rw [← hdot_sq, hff_eq, hMff_eq] at hcs
    calc (f ⬝ᵥ (parabolaKernelMatrix p *ᵥ f)) ^ 2
        ≤ (f ⬝ᵥ f) * ((parabolaKernelMatrix p *ᵥ f) ⬝ᵥ (parabolaKernelMatrix p *ᵥ f)) := hcs
      _ ≤ (f ⬝ᵥ f) * ((p : ℝ) * (f ⬝ᵥ f)) := mul_le_mul_of_nonneg_left hnorm hff
      _ = (Real.sqrt p * (f ⬝ᵥ f)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
          ring
  have habs : |f ⬝ᵥ (parabolaKernelMatrix p *ᵥ f)| ≤ Real.sqrt p * (f ⬝ᵥ f) := by
    rw [← abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg p) hff)]
    exact sq_le_sq.mp hsq_le
  simpa [neg_mul] using (abs_le.mp habs).1

/-- Quadratic form lower bound for `parabolaKernelMatrix p`:
`-(Real.sqrt p) * (f ⬝ᵥ f) ≤ f ⬝ᵥ (parabolaKernelMatrix p *ᵥ f)` for every vector `f`. -/
theorem dotProduct_parabolaKernelMatrix_mulVec_ge {p : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    (f : (ZMod p × ZMod p) → ℝ) :
    -(Real.sqrt p) * (f ⬝ᵥ f) ≤ f ⬝ᵥ (parabolaKernelMatrix p *ᵥ f) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  let c : ℝ := (∑ u, f u) / (p : ℝ) ^ 2
  let f₀ : (ZMod p × ZMod p) → ℝ := fun u ↦ f u - c
  have hcard : (Fintype.card (ZMod p × ZMod p) : ℝ) = (p : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, ← sq]
    push_cast
    rfl
  have hf₀_sum : ∑ u, f₀ u = 0 := by
    simp only [f₀, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    dsimp only [c]
    field_simp [hp_pos.ne']
    ring
  have hf_norm : f ⬝ᵥ f = f₀ ⬝ᵥ f₀ + c ^ 2 * (p : ℝ) ^ 2 := by
    have heq : ∀ u, f u * f u = f₀ u * f₀ u + 2 * c * f₀ u + c ^ 2 := fun u ↦ by
      dsimp only [f₀]
      ring
    simp only [dotProduct, heq, Finset.sum_add_distrib, ← Finset.mul_sum, hf₀_sum, mul_zero,
      add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    ring
  have hM_const : ∀ u, (parabolaKernelMatrix p *ᵥ (fun _ ↦ c)) u = (p : ℝ) * c := by
    intro u
    simp only [Matrix.mulVec, parabolaKernelMatrix_def, Matrix.of_apply, dotProduct,
      ← Finset.sum_mul, sum_parabolaKernel_eq]
  have hM_split : ∀ u, (parabolaKernelMatrix p *ᵥ f) u = (parabolaKernelMatrix p *ᵥ f₀) u +
      (p : ℝ) * c := by
    intro u
    have hfun : f = f₀ + fun _ ↦ c := funext fun v ↦ by simp [f₀]
    rw [hfun, Matrix.mulVec_add, Pi.add_apply, hM_const]
  have hsymm_sum : ∑ u, (parabolaKernelMatrix p *ᵥ f₀) u = 0 := by
    simp only [Matrix.mulVec, parabolaKernelMatrix_def, Matrix.of_apply, dotProduct]
    rw [Finset.sum_comm]
    have hinner : ∀ v, (∑ u, parabolaKernel p u v * f₀ v) = (p : ℝ) * f₀ v := fun v ↦ by
      have hcomm : ∀ u, parabolaKernel p u v * f₀ v = parabolaKernel p v u * f₀ v :=
        fun u ↦ by rw [parabolaKernel_comm]
      simp_rw [hcomm, ← Finset.sum_mul, sum_parabolaKernel_eq]
    simp_rw [hinner, ← Finset.mul_sum, hf₀_sum, mul_zero]
  have hf_quad :
      f ⬝ᵥ (parabolaKernelMatrix p *ᵥ f) =
        f₀ ⬝ᵥ (parabolaKernelMatrix p *ᵥ f₀) + c ^ 2 * (p : ℝ) ^ 3 := by
    simp only [dotProduct, hM_split]
    have hterm : ∀ u, f u * ((parabolaKernelMatrix p *ᵥ f₀) u + (p : ℝ) * c) =
        f₀ u * (parabolaKernelMatrix p *ᵥ f₀) u + c * (parabolaKernelMatrix p *ᵥ f₀) u +
          (p : ℝ) * c * f₀ u + (p : ℝ) * c ^ 2 := fun u ↦ by
      dsimp only [f₀]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsymm_sum, hf₀_sum, mul_zero,
      add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    ring
  have hf₀_bound := dotProduct_parabolaKernelMatrix_mulVec_of_sum_zero hp_odd hf₀_sum
  have hle_norm : f₀ ⬝ᵥ f₀ ≤ f ⬝ᵥ f := by
    have : 0 ≤ c ^ 2 * (p : ℝ) ^ 2 := by positivity
    linarith
  have h1 : -(Real.sqrt p) * (f ⬝ᵥ f) ≤ -(Real.sqrt p) * (f₀ ⬝ᵥ f₀) :=
    mul_le_mul_of_nonpos_left hle_norm (neg_nonpos.mpr (Real.sqrt_nonneg p))
  have h2 : 0 ≤ c ^ 2 * (p : ℝ) ^ 3 := by positivity
  linarith

/-- Spectral quadratic form lower bound for `(parabolaGraph p).adjMatrix ℝ`:
`-(Real.sqrt p + 1) * (f ⬝ᵥ f) ≤ f ⬝ᵥ ((parabolaGraph p).adjMatrix ℝ *ᵥ f)` for all `f`. -/
theorem dotProduct_adjMatrix_parabolaGraph_mulVec_ge {p : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    (f : (ZMod p × ZMod p) → ℝ) :
    -(Real.sqrt p + 1) * (f ⬝ᵥ f) ≤ f ⬝ᵥ ((parabolaGraph p).adjMatrix ℝ *ᵥ f) := by
  have hadj_eq : ∀ u v : ZMod p × ZMod p,
      (parabolaGraph p).adjMatrix ℝ u v =
        parabolaKernel p u v - (if u = v then parabolaKernel p u u else 0) := by
    intro u v
    by_cases huv : u = v
    · subst huv
      simp
    · simp [SimpleGraph.adjMatrix_apply, parabolaGraph_adj, parabolaKernel_def, huv]
  have hquad :
      f ⬝ᵥ ((parabolaGraph p).adjMatrix ℝ *ᵥ f) =
        f ⬝ᵥ (parabolaKernelMatrix p *ᵥ f) - ∑ u, parabolaKernel p u u * f u ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, hadj_eq, parabolaKernelMatrix_def, Matrix.of_apply]
    have hrow : ∀ u,
        (∑ v, (parabolaKernel p u v - if u = v then parabolaKernel p u u else 0) * f v) =
          (∑ v, parabolaKernel p u v * f v) - parabolaKernel p u u * f u := by
      intro u
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    simp_rw [hrow, mul_sub, Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    ring
  have hdiag : ∑ u, parabolaKernel p u u * f u ^ 2 ≤ f ⬝ᵥ f := by
    simp only [dotProduct]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    calc parabolaKernel p u u * f u ^ 2
        ≤ 1 * f u ^ 2 := mul_le_mul_of_nonneg_right (parabolaKernel_le_one p u u) (sq_nonneg _)
      _ = f u * f u := by ring
  have hK := dotProduct_parabolaKernelMatrix_mulVec_ge hp_odd f
  linarith

/-- Every real adjacency eigenvalue of `parabolaGraph p` (`p` an odd prime) is at least
`-(Real.sqrt p + 1)`. -/
theorem neg_sqrt_sub_one_le_adjEigenvalues_parabolaGraph {p : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    (i : Fin (Fintype.card (ZMod p × ZMod p))) :
    -(Real.sqrt p + 1) ≤ (parabolaGraph p).adjEigenvalues i := by
  let hA := (parabolaGraph p).isHermitian_adjMatrix_real
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (ZMod p × ZMod p)))
  let v : (ZMod p × ZMod p) → ℝ := ⇑(hA.eigenvectorBasis (e i))
  have hv_norm : v ⬝ᵥ v = 1 := by
    have horth := hA.eigenvectorBasis.orthonormal.1 (e i)
    have horth_sq : ‖hA.eigenvectorBasis (e i)‖ ^ 2 = 1 := by rw [horth, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at horth_sq
    simpa [v, dotProduct, Real.norm_eq_abs, sq_abs, sq] using horth_sq
  have hv_eig : (parabolaGraph p).adjMatrix ℝ *ᵥ v = (parabolaGraph p).adjEigenvalues i • v := by
    have heig := hA.mulVec_eigenvectorBasis (e i)
    simpa [v, SimpleGraph.adjEigenvalues_def, Matrix.IsHermitian.eigenvalues, e] using heig
  have hray := dotProduct_adjMatrix_parabolaGraph_mulVec_ge hp_odd v
  simpa [hv_eig, dotProduct_smul, smul_eq_mul, hv_norm] using hray

private lemma min_eig_le_rayleigh_parabola {p : ℕ} [Fact p.Prime]
    (y : (ZMod p × ZMod p) → ℝ) :
    let μ_min := (parabolaGraph p).adjEigenvalues
      ⟨Fintype.card (ZMod p × ZMod p) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    μ_min * (y ⬝ᵥ y) ≤ y ⬝ᵥ ((parabolaGraph p).adjMatrix ℝ *ᵥ y) := by
  intro μ_min
  let hA := (parabolaGraph p).isHermitian_adjMatrix_real
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (ZMod p × ZMod p)))
  let b : OrthonormalBasis (Fin (Fintype.card (ZMod p × ZMod p))) ℝ
      (EuclideanSpace ℝ (ZMod p × ZMod p)) := hA.eigenvectorBasis.reindex e.symm
  let yL : EuclideanSpace ℝ (ZMod p × ZMod p) := WithLp.toLp 2 y
  have hnorm_y : y ⬝ᵥ y = ∑ j, (b.repr yL j) ^ 2 := by
    calc y ⬝ᵥ y = ‖yL‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [yL, dotProduct, Real.norm_eq_abs, sq]
      _ = ‖b.repr yL‖ ^ 2 := (LinearIsometryEquiv.norm_map b.repr yL).symm ▸ rfl
      _ = ∑ j, (b.repr yL j) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [Real.norm_eq_abs, sq_abs]
  have hrepr_A : ∀ j,
      b.repr (Matrix.toEuclideanLin ((parabolaGraph p).adjMatrix ℝ) yL) j =
        (parabolaGraph p).adjEigenvalues j * b.repr yL j := fun j ↦ by
    rw [b.repr_apply_apply, b.repr_apply_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply, yL]
    have hsymm : ((parabolaGraph p).adjMatrix ℝ).IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp hA
    have hBj : (parabolaGraph p).adjMatrix ℝ *ᵥ ⇑(b j) =
        (parabolaGraph p).adjEigenvalues j • ⇑(b j) := by
      have hev := hA.mulVec_eigenvectorBasis (e j)
      simpa [b, SimpleGraph.adjEigenvalues_def, Matrix.IsHermitian.eigenvalues, e] using hev
    rw [dotProduct_comm, ← hsymm.dotProduct_mulVec_comm, hBj, dotProduct_smul, smul_eq_mul]
  have hquad : y ⬝ᵥ ((parabolaGraph p).adjMatrix ℝ *ᵥ y) =
      ∑ j, (parabolaGraph p).adjEigenvalues j * (b.repr yL j) ^ 2 := by
    calc y ⬝ᵥ ((parabolaGraph p).adjMatrix ℝ *ᵥ y)
        = ⟪yL, Matrix.toEuclideanLin ((parabolaGraph p).adjMatrix ℝ) yL⟫_ℝ := by
            rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
            rfl
      _ = ⟪b.repr yL, b.repr (Matrix.toEuclideanLin ((parabolaGraph p).adjMatrix ℝ) yL)⟫_ℝ :=
            (b.repr.inner_map_map _ _).symm
      _ = ∑ j, (parabolaGraph p).adjEigenvalues j * (b.repr yL j) ^ 2 := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
            simp only [dotProduct, hrepr_A]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hnorm_y, hquad, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right
      ((parabolaGraph p).adjEigenvalues_antitone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.is_lt)))
      (sq_nonneg _)

/-- **Spectral independence bound** for `parabolaGraph p`: every independent set `S` in
`parabolaGraph p` (`p` an odd prime) satisfies `(S.card : ℝ) ≤ 6 * p ^ (3 / 2)` (derived via the
least adjacency eigenvalue `μ_min ≥ -(Real.sqrt p + 1)` and Hoffman's centered Rayleigh quotient).
-/
theorem card_le_six_mul_rpow_of_isIndepSet_parabolaGraph {p : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    {S : Finset (ZMod p × ZMod p)}
    (hS : (parabolaGraph p).IsIndepSet (S : Set (ZMod p × ZMod p))) :
    (S.card : ℝ) ≤ 6 * (p : ℝ) ^ ((3 : ℝ) / 2) := by
  have hp : p.Prime := Fact.out
  rcases Nat.eq_zero_or_pos S.card with hs0 | hs_pos
  · simp only [hs0, Nat.cast_zero]
    positivity
  · have hp3 : 3 ≤ p := by
      have hp2 : 2 ≤ p := hp.two_le
      have hne2 : p ≠ 2 := by
        rintro rfl
        exact (by decide : ¬ Odd 2) hp_odd
      omega
    let n : ℝ := Fintype.card (ZMod p × ZMod p)
    let s : ℝ := S.card
    have hn_eq : n = (p : ℝ) ^ 2 := by
      dsimp only [n]
      rw [Fintype.card_prod, ZMod.card, ← sq]
      push_cast
      rfl
    have hn_pos : 0 < n := by rw [hn_eq]; positivity
    have hs_real_pos : 0 < s := Nat.cast_pos.mpr hs_pos
    have hs_le_n : s ≤ n := by
      dsimp only [s, n]
      exact Nat.cast_le.mpr (Finset.card_le_univ S)
    let fS : (ZMod p × ZMod p) → ℝ := fun v ↦ if v ∈ S then 1 else 0
    let ones : (ZMod p × ZMod p) → ℝ := fun _ ↦ 1
    let y : (ZMod p × ZMod p) → ℝ := fun v ↦ fS v - s / n
    have hy_norm : y ⬝ᵥ y = s * (n - s) / n := by
      have hterm : ∀ v, y v * y v = fS v - 2 * (s / n) * fS v + (s / n) ^ 2 := fun v ↦ by
        dsimp only [y, fS]
        split_ifs <;> ring
      have hfS_sum : ∑ v, fS v = s := by
        simp [fS, s]
      simp only [dotProduct, hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hfS_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change s - 2 * (s / n) * s + n * (s / n) ^ 2 = s * (n - s) / n
      field_simp [hn_pos.ne']
      ring
    have hy_le_s : y ⬝ᵥ y ≤ s := by
      rw [hy_norm, div_le_iff₀ hn_pos]
      nlinarith
    have hy_nonneg : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun v _ ↦ mul_self_nonneg (y v)
    let idxMin : Fin (Fintype.card (ZMod p × ZMod p)) :=
      ⟨Fintype.card (ZMod p × ZMod p) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let μ_min : ℝ := (parabolaGraph p).adjEigenvalues idxMin
    have hμ_ge : -(Real.sqrt p + 1) ≤ μ_min :=
      neg_sqrt_sub_one_le_adjEigenvalues_parabolaGraph hp_odd idxMin
    have hray_lower : -(Real.sqrt p + 1) * s ≤ y ⬝ᵥ ((parabolaGraph p).adjMatrix ℝ *ᵥ y) := by
      calc -(Real.sqrt p + 1) * s
          ≤ -(Real.sqrt p + 1) * (y ⬝ᵥ y) :=
            mul_le_mul_of_nonpos_left hy_le_s (neg_nonpos.mpr (by positivity))
        _ ≤ μ_min * (y ⬝ᵥ y) := mul_le_mul_of_nonneg_right hμ_ge hy_nonneg
        _ ≤ y ⬝ᵥ ((parabolaGraph p).adjMatrix ℝ *ᵥ y) := min_eig_le_rayleigh_parabola y
    have hfS_quad : fS ⬝ᵥ ((parabolaGraph p).adjMatrix ℝ *ᵥ fS) = 0 := by
      simp only [dotProduct, Matrix.mulVec, SimpleGraph.adjMatrix_apply, fS]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hu : u ∈ S
      · simp only [hu, ↓reduceIte, one_mul]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        by_cases hv : v ∈ S
        · have hnadj : ¬ (parabolaGraph p).Adj u v := by
            by_cases huv : u = v
            · exact huv ▸ (parabolaGraph p).loopless.irrefl u
            · exact hS hu hv huv
          simp only [hnadj, ↓reduceIte, zero_mul]
        · simp [hv]
      · simp [hu]
    have hA_ones : ∀ u, ((parabolaGraph p).adjMatrix ℝ *ᵥ ones) u =
        ((parabolaGraph p).degree u : ℝ) := fun u ↦ by
      rw [← card_neighborFinset_eq_degree]
      simp only [Matrix.mulVec, ones, SimpleGraph.adjMatrix_apply, dotProduct, mul_one,
        Finset.sum_boole]
      congr 2
      ext v
      simp [mem_neighborFinset]
    have hfS_A_ones : s * ((p : ℝ) - 1) ≤ fS ⬝ᵥ ((parabolaGraph p).adjMatrix ℝ *ᵥ ones) := by
      simp only [dotProduct, hA_ones, fS, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem,
        Finset.univ_inter]
      have hdeg : ∀ u ∈ S, (p : ℝ) - 1 ≤ ((parabolaGraph p).degree u : ℝ) := fun u _ ↦ by
        have hnat := sub_one_le_degree_parabolaGraph p u
        have hp1 : 1 ≤ p := by omega
        have hreal : ((p - 1 : ℕ) : ℝ) ≤ ((parabolaGraph p).degree u : ℝ) := Nat.cast_le.mpr hnat
        rwa [Nat.cast_sub hp1, Nat.cast_one] at hreal
      calc s * ((p : ℝ) - 1)
          = ∑ _u ∈ S, ((p : ℝ) - 1) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ S, ((parabolaGraph p).degree u : ℝ) := Finset.sum_le_sum hdeg
    have hones_A_ones : ones ⬝ᵥ ((parabolaGraph p).adjMatrix ℝ *ᵥ ones) ≤ (p : ℝ) ^ 3 := by
      simp only [dotProduct, hA_ones, ones, one_mul]
      exact_mod_cast sum_degree_parabolaGraph_le p
    have hones_A_fS : ones ⬝ᵥ ((parabolaGraph p).adjMatrix ℝ *ᵥ fS) =
        fS ⬝ᵥ ((parabolaGraph p).adjMatrix ℝ *ᵥ ones) :=
      Matrix.IsSymm.dotProduct_mulVec_comm (parabolaGraph p).isSymm_adjMatrix
    have hy_upper :
        y ⬝ᵥ ((parabolaGraph p).adjMatrix ℝ *ᵥ y) ≤ -(s ^ 2 * ((p : ℝ) - 2) / n) := by
      have hy_eq : y = fS - (s / n) • ones := funext fun v ↦ by simp [y, fS, ones]
      have hAy : (parabolaGraph p).adjMatrix ℝ *ᵥ y =
          (parabolaGraph p).adjMatrix ℝ *ᵥ fS -
            (s / n) • ((parabolaGraph p).adjMatrix ℝ *ᵥ ones) := by
        rw [hy_eq, Matrix.mulVec_sub, Matrix.mulVec_smul]
      rw [hAy, hy_eq]
      simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct,
        hfS_quad, hones_A_fS, smul_eq_mul]
      have h1 : 2 * (s / n) * (s * ((p : ℝ) - 1)) ≤
          2 * (s / n) * (fS ⬝ᵥ ((parabolaGraph p).adjMatrix ℝ *ᵥ ones)) :=
        mul_le_mul_of_nonneg_left hfS_A_ones (by positivity)
      have h2 : (s / n) * ((s / n) * (ones ⬝ᵥ ((parabolaGraph p).adjMatrix ℝ *ᵥ ones))) ≤
          (s / n) * ((s / n) * (p : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hones_A_ones (by positivity))
          (by positivity)
      have halg :
          0 - 2 * (s / n) * (s * ((p : ℝ) - 1)) + (s / n) * ((s / n) * (p : ℝ) ^ 3) =
            -(s ^ 2 * ((p : ℝ) - 2) / n) := by
        rw [hn_eq]
        field_simp [hp.ne_zero]
        ring
      linarith
    have hcomb : s ^ 2 * ((p : ℝ) - 2) / n ≤ (Real.sqrt p + 1) * s := by linarith
    have hp_real3 : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    have hp2_pos : 0 < (p : ℝ) - 2 := by linarith
    have hs_bound : s ≤ (n / ((p : ℝ) - 2)) * (Real.sqrt p + 1) := by
      have hcancel : s ≤ ((Real.sqrt p + 1) * n) / ((p : ℝ) - 2) := by
        rw [le_div_iff₀ hp2_pos]
        have h1 : s * ((p : ℝ) - 2) = (s ^ 2 * ((p : ℝ) - 2) / n) * (n / s) := by
          field_simp [hn_pos.ne', hs_real_pos.ne']
        have h2 : (s ^ 2 * ((p : ℝ) - 2) / n) * (n / s) ≤
            ((Real.sqrt p + 1) * s) * (n / s) :=
          mul_le_mul_of_nonneg_right hcomb (by positivity)
        have h3 : ((Real.sqrt p + 1) * s) * (n / s) = (Real.sqrt p + 1) * n := by
          field_simp [hs_real_pos.ne']
        linarith
      calc s ≤ ((Real.sqrt p + 1) * n) / ((p : ℝ) - 2) := hcancel
        _ = (n / ((p : ℝ) - 2)) * (Real.sqrt p + 1) := by ring
    have hn_div : n / ((p : ℝ) - 2) ≤ 3 * (p : ℝ) := by
      rw [hn_eq, div_le_iff₀ hp2_pos]
      nlinarith
    have hsqrt_ge1 : 1 ≤ Real.sqrt p := Real.le_sqrt_of_sq_le (by norm_num; linarith)
    rw [rpow_three_halves_eq_mul_sqrt (Nat.cast_nonneg p)]
    calc s ≤ (n / ((p : ℝ) - 2)) * (Real.sqrt p + 1) := hs_bound
      _ ≤ (3 * (p : ℝ)) * (Real.sqrt p + 1) :=
          mul_le_mul_of_nonneg_right hn_div (by positivity)
      _ ≤ (3 * (p : ℝ)) * (2 * Real.sqrt p) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 6 * ((p : ℝ) * Real.sqrt p) := by ring

/-- Upper bound `((parabolaGraph p).indepNum : ℝ) ≤ 6 * p ^ (3 / 2)` for every odd prime `p`. -/
theorem indepNum_parabolaGraph_le {p : ℕ} [Fact p.Prime] (hp_odd : Odd p) :
    ((parabolaGraph p).indepNum : ℝ) ≤ 6 * (p : ℝ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨S, hS⟩ := (parabolaGraph p).exists_isNIndepSet_indepNum
  rw [← hS.card_eq]
  exact card_le_six_mul_rpow_of_isIndepSet_parabolaGraph hp_odd hS.isIndepSet

/-- **Spectral Remark (`IsBigO` form)**: `(parabolaGraph p).indepNum = O(p ^ (3 / 2))` as
`p → ∞` along odd primes. -/
theorem indepNum_parabolaGraph_isBigO :
    (fun p : {p : ℕ // p.Prime ∧ Odd p} ↦ ((parabolaGraph p.1).indepNum : ℝ)) =O[Filter.atTop]
      (fun p : {p : ℕ // p.Prime ∧ Odd p} ↦ (p.1 : ℝ) ^ ((3 : ℝ) / 2)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨6, Filter.Eventually.of_forall fun p ↦ ?_⟩
  have : Fact p.1.Prime := ⟨p.2.1⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p.1) _)]
  exact indepNum_parabolaGraph_le p.2.2

/-- **Tightness (`Θ(p^{3/2})`)**: for every odd prime `p`,
`(1 / 264) * p ^ (3 / 2) ≤ (parabolaGraph p).indepNum ≤ 6 * p ^ (3 / 2)`. -/
theorem indepNum_parabolaGraph_tight {p : ℕ} [Fact p.Prime] (hp_odd : Odd p) :
    (1 / 264 : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 2) ≤ ((parabolaGraph p).indepNum : ℝ) ∧
      ((parabolaGraph p).indepNum : ℝ) ≤ 6 * (p : ℝ) ^ ((3 : ℝ) / 2) :=
  ⟨indepNum_parabolaGraph_ge_uniform Fact.out, indepNum_parabolaGraph_le hp_odd⟩

/-! ### 3. Refutation of the $p^{1 + o(1)}$ Conjecture and Concrete Witness -/

/-- **Refutation of the conjectured $p^{1 + o(1)}$ bound**: it is false that for every `ε > 0`,
all sufficiently large odd primes `p` satisfy `(parabolaGraph p).indepNum ≤ p ^ (1 + ε)`. -/
theorem not_parabolaGraph_indepNum_subpolynomial :
    ¬ (∀ ε : ℝ, 0 < ε →
      ∀ᶠ p : ℕ in Filter.atTop, p.Prime → Odd p →
        ((parabolaGraph p).indepNum : ℝ) ≤ (p : ℝ) ^ (1 + ε)) := by
  intro hconj
  have hev := hconj (1 / 4) (by norm_num)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  obtain ⟨M, hM⟩ := exists_nat_gt (264 ^ 4 : ℝ)
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max (max N M) 3)
  have hp_N : N ≤ p := le_trans (le_trans (le_max_left N M) (le_max_left _ 3)) hp_ge
  have hp_M : M ≤ p := le_trans (le_trans (le_max_right N M) (le_max_left _ 3)) hp_ge
  have hp_3 : 3 ≤ p := le_trans (le_max_right _ 3) hp_ge
  have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
  have hupper := hN p hp_N hp_prime hp_odd
  have hlower := indepNum_parabolaGraph_ge_uniform hp_prime
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
  have hlt : (p : ℝ) ^ (1 + (1 / 4 : ℝ)) < ((parabolaGraph p).indepNum : ℝ) := by
    have hp_gt : (264 ^ 4 : ℝ) < (p : ℝ) := lt_of_lt_of_le hM (Nat.cast_le.mpr hp_M)
    have hsqrt4 : (264 : ℝ) < (p : ℝ) ^ ((1 / 4 : ℝ)) := by
      have h264 : (264 : ℝ) = ((264 ^ 4 : ℝ)) ^ ((1 / 4 : ℝ)) := by norm_num
      rw [h264]
      exact Real.rpow_lt_rpow (by positivity) hp_gt (by norm_num)
    have hrpow_split : (p : ℝ) ^ ((3 : ℝ) / 2) =
        (p : ℝ) ^ (1 + (1 / 4 : ℝ)) * (p : ℝ) ^ ((1 / 4 : ℝ)) := by
      rw [← Real.rpow_add hp_pos]
      norm_num
    have hpos_pow : 0 < (p : ℝ) ^ (1 + (1 / 4 : ℝ)) := Real.rpow_pos_of_pos hp_pos _
    have hstrict : (p : ℝ) ^ (1 + (1 / 4 : ℝ)) < (1 / 264 : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [hrpow_split]
      nlinarith
    exact lt_of_lt_of_le hstrict hlower
  linarith

/-- **Refutation of the conjectured $n^{1/2 + o(1)}$ bound** in terms of the vertex count
`n = Nat.card (ZMod p × ZMod p) = p ^ 2`. -/
theorem not_parabolaGraph_indepNum_subpolynomial_vertices :
    ¬ (∀ ε : ℝ, 0 < ε →
      ∀ᶠ p : ℕ in Filter.atTop, p.Prime → Odd p →
        ((parabolaGraph p).indepNum : ℝ) ≤
          (Nat.card (ZMod p × ZMod p) : ℝ) ^ ((1 : ℝ) / 2 + ε)) := by
  intro hconj
  apply not_parabolaGraph_indepNum_subpolynomial
  intro ε hε
  filter_upwards [hconj (ε / 2) (by positivity)] with p hp hprime hodd
  have hle := hp hprime hodd
  have hcard : (Nat.card (ZMod p × ZMod p) : ℝ) = (p : ℝ) ^ (2 : ℕ) := by
    rw [Nat.card_prod, Nat.card_zmod, ← sq]
    push_cast
    rfl
  rw [hcard, ← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg p),
    Nat.cast_ofNat] at hle
  have hexp : (2 : ℝ) * ((1 : ℝ) / 2 + ε / 2) = 1 + ε := by ring
  rwa [hexp] at hle

/-- **Motivation from Erdős's Conjecture**: if `parabolaGraph p` had independence number
`p ^ (1 + o(1))` as `p → ∞`, then Erdős's conjecture (that every nonempty finite $C_4$-free
graph on `n` vertices has independence number `Ω(n ^ (1 / 2 + ε))` for some `ε > 0`) would be
false. -/
theorem not_erdos_c4_indep_bound_of_subpolynomial_parabola
    (hconj : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ p : ℕ in Filter.atTop, p.Prime → Odd p →
        ((parabolaGraph p).indepNum : ℝ) ≤ (p : ℝ) ^ (1 + ε)) :
    ¬ (∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
        (cycleGraph 4).Free G →
        c * (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2 + ε) ≤ (G.indepNum : ℝ)) := by
  rintro ⟨ε, hε, c, hc, hErdos⟩
  have hev := hconj ε hε
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  obtain ⟨M, hM⟩ := exists_nat_gt ((1 / c) ^ (1 / ε))
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max (max N M) 3)
  have hp_N : N ≤ p := le_trans (le_trans (le_max_left N M) (le_max_left _ 3)) hp_ge
  have hp_M : M ≤ p := le_trans (le_trans (le_max_right N M) (le_max_left _ 3)) hp_ge
  have hp_3 : 3 ≤ p := le_trans (le_max_right _ 3) hp_ge
  have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hfree := free_cycleGraph_four_parabolaGraph hp_prime hp_odd
  have hlower := hErdos (ZMod p × ZMod p) (parabolaGraph p) hfree
  have hupper := hN p hp_N hp_prime hp_odd
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
  have hcard : (Fintype.card (ZMod p × ZMod p) : ℝ) = (p : ℝ) ^ (2 : ℕ) := by
    rw [Fintype.card_prod, ZMod.card, ← sq]
    push_cast
    rfl
  rw [hcard, ← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul hp_pos.le, Nat.cast_ofNat] at hlower
  have hexp : (2 : ℝ) * ((1 : ℝ) / 2 + ε) = 1 + 2 * ε := by ring
  rw [hexp] at hlower
  have hp_gt : (1 / c) ^ (1 / ε) < (p : ℝ) := lt_of_lt_of_le hM (Nat.cast_le.mpr hp_M)
  have hcp_gt : 1 < c * (p : ℝ) ^ ε := by
    have hpow : 1 / c < (p : ℝ) ^ ε := by
      have h1c : 1 / c = ((1 / c) ^ (1 / ε)) ^ ε := by
        rw [← Real.rpow_mul (by positivity)]
        simp [hε.ne']
      rw [h1c]
      exact Real.rpow_lt_rpow (by positivity) hp_gt hε
    exact ((div_lt_iff₀ hc).mp hpow).trans_eq (mul_comm _ _)
  have hpow_split : (p : ℝ) ^ (1 + 2 * ε) = (p : ℝ) ^ (1 + ε) * (p : ℝ) ^ ε := by
    rw [← Real.rpow_add hp_pos]
    ring_nf
  have hp1e_pos : 0 < (p : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hp_pos _
  have hstrict : (p : ℝ) ^ (1 + ε) < c * (p : ℝ) ^ (1 + 2 * ε) := by
    rw [hpow_split]
    nlinarith
  linarith

/-- Concrete intended-domain witness at `p = 17`: `17` is an odd prime, `parabolaGraph 17` is
$C_4$-free on `289` vertices, `taitIndepSet 17` is an independent set of cardinality `4`, and
`4 ≤ (parabolaGraph 17).indepNum ≤ 6 * 17 ^ (3 / 2)`. -/
theorem witness_parabolaGraph_seventeen :
    Nat.Prime 17 ∧ Odd 17 ∧ (cycleGraph 4).Free (parabolaGraph 17) ∧
      Fintype.card (ZMod 17 × ZMod 17) = 289 ∧
      (parabolaGraph 17).IsIndepSet (taitIndepSet 17 : Set (ZMod 17 × ZMod 17)) ∧
      (taitIndepSet 17).card = 4 ∧ 4 ≤ (parabolaGraph 17).indepNum ∧
      ((parabolaGraph 17).indepNum : ℝ) ≤ 6 * (17 : ℝ) ^ ((3 : ℝ) / 2) := by
  have hp : Nat.Prime 17 := by decide
  have hodd : Odd 17 := by decide
  have : Fact (Nat.Prime 17) := ⟨hp⟩
  have hfree := free_cycleGraph_four_parabolaGraph hp hodd
  have hcard_v : Fintype.card (ZMod 17 × ZMod 17) = 289 := by
    simp only [Fintype.card_prod, ZMod.card]
  have hind := isIndepSet_taitIndepSet 17
  have hx17 : taitXFinset 17 = {1} := by
    ext x
    rw [mem_taitXFinset_iff_nat, Finset.mem_singleton]
    rcases x with _ | _ | x
    · simp
    · simp
    · constructor
      · rintro ⟨_, h16⟩
        exfalso
        zify at h16
        nlinarith
      · intro h
        omega
  have hy17 : taitYFinset 17 = {5, 6, 7, 8} := by
    ext y
    rw [mem_taitYFinset_iff_nat]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hcard_s : (taitIndepSet 17).card = 4 := by
    rw [card_taitIndepSet_eq, hx17, hy17]
    norm_num
  have hle_ind : 4 ≤ (parabolaGraph 17).indepNum := by
    have hle := hind.card_le_indepNum
    omega
  have hupper := indepNum_parabolaGraph_le hodd
  exact ⟨hp, hodd, hfree, hcard_v, hind, hcard_s, hle_ind, hupper⟩

end Papers.arxiv_2108_08753

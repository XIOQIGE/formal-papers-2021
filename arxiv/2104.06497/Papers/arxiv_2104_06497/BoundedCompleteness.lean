module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Dongyang Chen, Tomasz Kania, and Yingbin Ruan,
"Quantifying shrinking and boundedly complete bases",
arXiv:2104.06497 (v1), https://arxiv.org/abs/2104.06497.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.Basic
public import Papers.arxiv_2104_06497.BasisGeometry
public import Papers.arxiv_2104_06497.CauchyModulus
public import Papers.arxiv_2104_06497.SummingBases
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basis

/-!
# Quantifications of Bounded Completeness for Schauder Bases (Section 4)

This module formalizes Section 4 (`\section{Quantifications of boundedly complete bases}` /
`\label{sect:boundedly}`) of Chen, Kania, and Ruan, *Quantifying shrinking and boundedly complete
bases* (`arXiv:2104.06497v1`), building on `Papers.«arxiv-2104.06497».CauchyModulus` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Modulus `bcModulus1` and benchmark examples (Definition 4.1 & Example 4.2)**:
   for `b : SchauderBasis ℝ X`, we define `bcModulus1 b`, establish `0 ≤ bcModulus1 b ≤ 2` and
   `bcModulus1 b = 0 ↔ b.IsBoundedlyComplete`, and compute exact values on the unit vector basis
   of `C₀(ℕ, ℝ)` (`1`), the summing basis `c0SummingBasis` of `C₀(ℕ, ℝ)` (`1`), the standard basis
   of `ConvergentSeq ℝ` (`2`), and the unit vector basis of `SequenceSpace.JamesSpace ℝ 2` (`1`).
2. **Dual moduli `bcModulus2`, `bcModulus3`, and equivalence chain (Definition 4.3 & Theorem 4.4)**:
   we define `bcModulus2 b` (over `StrongDual ℝ (coordSpan b)`) and `bcModulus3 b` (over
   `StrongDual ℝ (StrongDual ℝ X)`), prove the chain of inequalities
   `bc₁(b) ≤ bc₂(b) ≤ bc₃(b) ≤ K · bc₁(b)`, and deduce vanishing equivalences with
   `b.IsBoundedlyComplete`.

## Main declarations

* `Papers.«arxiv-2104.06497».bcModulus1`,
  `Papers.«arxiv-2104.06497».bcModulus1_def`,
  `Papers.«arxiv-2104.06497».zero_mem_bcModulus1_set`,
  `Papers.«arxiv-2104.06497».bddAbove_bcModulus1_set`,
  `Papers.«arxiv-2104.06497».bcModulus1_nonneg`,
  `Papers.«arxiv-2104.06497».bcModulus1_le_two`,
  `Papers.«arxiv-2104.06497».bcModulus1_eq_zero_iff`.
* `Papers.«arxiv-2104.06497».bcModulus1_c0_basis`,
  `Papers.«arxiv-2104.06497».bcModulus1_c0_summingBasis`,
  `Papers.«arxiv-2104.06497».bcModulus1_convergentSeq_basis`,
  `Papers.«arxiv-2104.06497».bcModulus1_james_basis`.
* `Papers.«arxiv-2104.06497».bcModulus2`,
  `Papers.«arxiv-2104.06497».bcModulus2_def`,
  `Papers.«arxiv-2104.06497».bcModulus3`,
  `Papers.«arxiv-2104.06497».bcModulus3_def`,
  `Papers.«arxiv-2104.06497».norm_sum_bidual_coord_smul_le`,
  `Papers.«arxiv-2104.06497».bddAbove_bcModulus2_set`,
  `Papers.«arxiv-2104.06497».bddAbove_bcModulus3_set`,
  `Papers.«arxiv-2104.06497».bcModulus2_nonneg`,
  `Papers.«arxiv-2104.06497».bcModulus3_nonneg`,
  `Papers.«arxiv-2104.06497».bcModulus1_le_bcModulus2`,
  `Papers.«arxiv-2104.06497».bcModulus2_le_bcModulus3`,
  `Papers.«arxiv-2104.06497».bcModulus3_le_basisConstant_mul_bcModulus1`,
  `Papers.«arxiv-2104.06497».bcModulus_chain_bounds`,
  `Papers.«arxiv-2104.06497».bcModulus2_eq_zero_iff`,
  `Papers.«arxiv-2104.06497».bcModulus3_eq_zero_iff`.

## Source correspondence

* `arXiv:2104.06497v1`, Section 4 (`\label{sect:boundedly}`):
  - Definition 4.1 (lines 468–475): `bcModulus1`, `bcModulus1_eq_zero_iff`.
  - Example 4.2(1)–(4) (lines 477–513): `bcModulus1_c0_basis`, `bcModulus1_c0_summingBasis`,
    `bcModulus1_convergentSeq_basis`, `bcModulus1_james_basis`.
  - Definition 4.3 and Theorem 4.4 (`\label{4.4}`, lines 518–556): `bcModulus2`, `bcModulus3`,
    `bcModulus1_le_bcModulus2`, `bcModulus2_le_bcModulus3`,
    `bcModulus3_le_basisConstant_mul_bcModulus1`, `bcModulus_chain_bounds`.

-/

public section

namespace Papers.arxiv_2104_06497

noncomputable section

open Filter Function Metric Set Topology
open scoped ENNReal NNReal lp ZeroAtInfty Papers.arxiv_2104_06497

/-! ### Definition 4.1: The Bounded-Completeness Modulus `bc₁` -/

section Normed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (b : SchauderBasis ℝ X)

/-- The first quantitative bounded-completeness modulus `bc₁` of a real Schauder basis `b`:
the supremum of `cauchyModulus` over all scalar sequences whose initial partial sums lie in the
closed unit ball. -/
def bcModulus1 : ℝ :=
  sSup { r : ℝ | ∃ a : ℕ → ℝ, (∀ n, ‖∑ i ∈ Finset.range n, a i • b i‖ ≤ 1) ∧
    r = cauchyModulus (fun n ↦ ∑ i ∈ Finset.range n, a i • b i) }

/-- Definitional unfolding of `bcModulus1`. -/
theorem bcModulus1_def :
    bcModulus1 b = sSup { r : ℝ | ∃ a : ℕ → ℝ, (∀ n, ‖∑ i ∈ Finset.range n, a i • b i‖ ≤ 1) ∧
      r = cauchyModulus (fun n ↦ ∑ i ∈ Finset.range n, a i • b i) } := by
  rfl

/-- Zero belongs to the defining set of `bcModulus1 b`, witnessed by the zero scalar sequence. -/
theorem zero_mem_bcModulus1_set :
    (0 : ℝ) ∈ { r : ℝ | ∃ a : ℕ → ℝ, (∀ n, ‖∑ i ∈ Finset.range n, a i • b i‖ ≤ 1) ∧
      r = cauchyModulus (fun n ↦ ∑ i ∈ Finset.range n, a i • b i) } := by
  refine ⟨0, fun _ ↦ by simp, ?_⟩
  have hbdd : Bornology.IsBounded (Set.range fun n ↦ ∑ i ∈ Finset.range n, (0 : ℝ) • b i) :=
    isBounded_iff_forall_norm_le.mpr ⟨0, by rintro _ ⟨n, rfl⟩; simp⟩
  exact ((cauchyModulus_eq_zero_iff hbdd).mpr
    (by simpa using cauchySeq_const (0 : X))).symm

/-- Boundedness above of the defining set of `bcModulus1 b` (by `2`). -/
theorem bddAbove_bcModulus1_set :
    BddAbove { r : ℝ | ∃ a : ℕ → ℝ, (∀ n, ‖∑ i ∈ Finset.range n, a i • b i‖ ≤ 1) ∧
      r = cauchyModulus (fun n ↦ ∑ i ∈ Finset.range n, a i • b i) } := by
  refine ⟨2, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact cauchyModulus_le_of_forall_sub_le fun k l ↦
    (norm_sub_le _ _).trans ((add_le_add (ha k) (ha l)).trans_eq one_add_one_eq_two)

/-- Nonnegativity of `bcModulus1`. -/
theorem bcModulus1_nonneg : 0 ≤ bcModulus1 b :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ cauchyModulus_nonneg _

/-- Universal upper bound `bcModulus1 b ≤ 2` for any real Schauder basis `b`. -/
theorem bcModulus1_le_two : bcModulus1 b ≤ 2 := by
  refine csSup_le ⟨0, zero_mem_bcModulus1_set b⟩ ?_
  rintro _ ⟨a, ha, rfl⟩
  exact cauchyModulus_le_of_forall_sub_le fun k l ↦
    (norm_sub_le _ _).trans ((add_le_add (ha k) (ha l)).trans_eq one_add_one_eq_two)

/-- The third bounded-completeness modulus `bc₃` of a real Schauder basis `b`: the supremum of
`cauchyModulus (∑_{i < n} Φ(x_i^*) x_i)` over `Φ` in the closed unit ball of the bidual
`StrongDual ℝ (StrongDual ℝ X)`. -/
def bcModulus3 : ℝ :=
  sSup ((fun Φ : StrongDual ℝ (StrongDual ℝ X) ↦
    cauchyModulus (fun n ↦ ∑ i ∈ Finset.range n, Φ (b.coord i) • b i)) ''
      Metric.closedBall 0 1)

/-- Definitional unfolding of `bcModulus3`. -/
theorem bcModulus3_def :
    bcModulus3 b =
      sSup ((fun Φ : StrongDual ℝ (StrongDual ℝ X) ↦
        cauchyModulus (fun n ↦ ∑ i ∈ Finset.range n, Φ (b.coord i) • b i)) ''
          Metric.closedBall 0 1) := by
  rfl

/-- Nonnegativity of `bcModulus3`. -/
theorem bcModulus3_nonneg : 0 ≤ bcModulus3 b :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ cauchyModulus_nonneg _

private lemma le_bcModulus1_of_prefix_le_one {a : ℕ → ℝ}
    (ha : ∀ n, ‖∑ i ∈ Finset.range n, a i • b i‖ ≤ 1) {C : ℝ}
    (hlow : ∀ n, ∃ k ≥ n, ∃ l ≥ n,
      C ≤ ‖(∑ i ∈ Finset.range k, a i • b i) - ∑ i ∈ Finset.range l, a i • b i‖) :
    C ≤ bcModulus1 b := by
  have hbdd : Bornology.IsBounded (Set.range fun n ↦ ∑ i ∈ Finset.range n, a i • b i) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, Set.forall_mem_range.mpr ha⟩
  exact (le_cauchyModulus_of_forall hbdd hlow).trans
    (le_csSup (bddAbove_bcModulus1_set b) ⟨a, ha, rfl⟩)

end Normed

section Complete

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  (b : SchauderBasis ℝ X)

/-- A real Schauder basis `b` of a Banach space is boundedly complete if and only if
`bcModulus1 b = 0`. -/
theorem bcModulus1_eq_zero_iff : bcModulus1 b = 0 ↔ b.IsBoundedlyComplete := by
  let S : Set ℝ := { r : ℝ | ∃ a : ℕ → ℝ, (∀ n, ‖∑ i ∈ Finset.range n, a i • b i‖ ≤ 1) ∧
    r = cauchyModulus (fun n ↦ ∑ i ∈ Finset.range n, a i • b i) }
  constructor
  · intro h0
    have hmem_zero : ∀ r ∈ S, r = 0 := fun r hr ↦
      le_antisymm ((le_csSup (bddAbove_bcModulus1_set b) hr).trans (h0 ▸ le_rfl))
        (by rcases hr with ⟨_, _, rfl⟩; exact cauchyModulus_nonneg _)
    rw [b.isBoundedlyComplete_iff]
    intro a ⟨C₀, hC₀⟩
    set C : ℝ := max 1 C₀
    have hC_pos : 0 < C := zero_lt_one.trans_le (le_max_left 1 C₀)
    let a' : ℕ → ℝ := fun i ↦ C⁻¹ * a i
    have ha'_bdd : ∀ n, ‖∑ i ∈ Finset.range n, a' i • b i‖ ≤ 1 := fun n ↦ by
      have heq :
          (∑ i ∈ Finset.range n, a' i • b i) = C⁻¹ • ∑ i ∈ Finset.range n, a i • b i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hC_pos)]
      exact (mul_le_mul_of_nonneg_left ((hC₀ (mem_range_self n)).trans (le_max_right 1 C₀))
        (inv_nonneg.mpr hC_pos.le)).trans_eq (inv_mul_cancel₀ hC_pos.ne')
    have hbdd_a' : Bornology.IsBounded (Set.range fun n ↦ ∑ i ∈ Finset.range n, a' i • b i) :=
      isBounded_iff_forall_norm_le.mpr ⟨1, Set.forall_mem_range.mpr ha'_bdd⟩
    have hcauchy_a' : CauchySeq (fun n ↦ ∑ i ∈ Finset.range n, a' i • b i) :=
      (cauchyModulus_eq_zero_iff hbdd_a').mp (hmem_zero _ ⟨a', ha'_bdd, rfl⟩)
    have hbdd_a : Bornology.IsBounded (Set.range fun n ↦ ∑ i ∈ Finset.range n, a i • b i) :=
      isBounded_iff_forall_norm_le.mpr ⟨C, Set.forall_mem_range.mpr fun n ↦
        (hC₀ (mem_range_self n)).trans (le_max_right 1 C₀)⟩
    have hcauchy_a : CauchySeq (fun n ↦ ∑ i ∈ Finset.range n, a i • b i) := by
      have heq : (fun n ↦ ∑ i ∈ Finset.range n, a i • b i) =
          fun n ↦ C • ∑ i ∈ Finset.range n, a' i • b i := by
        ext n
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [a']
        rw [smul_smul, mul_inv_cancel_left₀ hC_pos.ne']
      refine (cauchyModulus_eq_zero_iff hbdd_a).mp ?_
      rw [heq, cauchyModulus_smul C hbdd_a', hmem_zero _ ⟨a', ha'_bdd, rfl⟩, mul_zero]
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy_a
    have hhasSum : HasSum (fun i ↦ a i • b i) x (SummationFilter.conditional ℕ) := by
      rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
      exact hx
    exact ⟨x, fun i ↦ b.coord_eq_of_hasSum hhasSum i⟩
  · intro hbc
    refine le_antisymm ?_ (bcModulus1_nonneg b)
    refine csSup_le ⟨0, zero_mem_bcModulus1_set b⟩ ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [b.isBoundedlyComplete_iff] at hbc
    obtain ⟨x, hx⟩ := hbc a ⟨1, Set.forall_mem_range.mpr ha⟩
    have hhasSum : HasSum (fun i ↦ a i • b i) x (SummationFilter.conditional ℕ) := by
      simpa only [hx] using b.expansion x
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff] at hhasSum
    have hbdd : Bornology.IsBounded (Set.range fun n ↦ ∑ i ∈ Finset.range n, a i • b i) :=
      isBounded_iff_forall_norm_le.mpr ⟨1, Set.forall_mem_range.mpr ha⟩
    exact ((cauchyModulus_eq_zero_iff hbdd).mpr hhasSum.cauchySeq).le

end Complete

/-! ### Example 4.2: Exact Values of `bc₁` on Classical Bases -/

section Examples

/-- The bounded-completeness modulus `bc₁` of the standard unit vector basis of `C₀(ℕ, ℝ)` equals
`1`. -/
theorem bcModulus1_c0_basis :
    bcModulus1 ((ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := ℝ)).toSchauderBasis) =
      1 := by
  let b := (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := ℝ)).toSchauderBasis
  change bcModulus1 b = 1
  have hb_eq (i : ℕ) : b i = ZeroAtInftyContinuousMap.single i (1 : ℝ) := by
    simp [b]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, zero_mem_bcModulus1_set b⟩ ?_
    rintro _ ⟨a, ha, rfl⟩
    have ha_le (j : ℕ) : |a j| ≤ 1 := by
      have hsum : (∑ i ∈ Finset.range (j + 1), a i • b i) j = a j := by
        rw [← ZeroAtInftyContinuousMap.evalCLM_apply ℝ j, map_sum]
        simp [hb_eq, Pi.single_apply]
      calc |a j| = ‖(∑ i ∈ Finset.range (j + 1), a i • b i) j‖ := by rw [hsum, Real.norm_eq_abs]
        _ ≤ ‖∑ i ∈ Finset.range (j + 1), a i • b i‖ :=
            ZeroAtInftyContinuousMap.norm_coe_le_norm _ j
        _ ≤ 1 := ha (j + 1)
    refine cauchyModulus_le_of_forall_sub_le fun k l ↦ ?_
    refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun j ↦ ?_
    have hval (m : ℕ) : (∑ i ∈ Finset.range m, a i • b i) j = if j < m then a j else 0 := by
      rw [← ZeroAtInftyContinuousMap.evalCLM_apply ℝ j, map_sum]
      simp [hb_eq, Pi.single_apply]
    simp only [_root_.sub_apply, hval, Real.norm_eq_abs]
    by_cases hjk : j < k <;> by_cases hjl : j < l <;> simp [hjk, hjl, ha_le j]
  · let a : ℕ → ℝ := fun _ ↦ 1
    have ha : ∀ n, ‖∑ i ∈ Finset.range n, a i • b i‖ ≤ 1 := fun n ↦ by
      refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun j ↦ ?_
      have hval : (∑ i ∈ Finset.range n, a i • b i) j = if j < n then 1 else 0 := by
        rw [← ZeroAtInftyContinuousMap.evalCLM_apply ℝ j, map_sum]
        simp [a, hb_eq, Pi.single_apply]
      rw [hval, Real.norm_eq_abs]
      split_ifs <;> norm_num
    refine le_bcModulus1_of_prefix_le_one b ha fun n ↦ ⟨n + 1, Nat.le_succ n, n, le_rfl, ?_⟩
    rw [Finset.sum_range_succ, add_sub_cancel_left, one_smul, hb_eq,
      ZeroAtInftyContinuousMap.norm_single, norm_one]

/-- The bounded-completeness modulus `bc₁` of the summing basis `c0SummingBasis` of `C₀(ℕ, ℝ)`
equals `1`. -/
theorem bcModulus1_c0_summingBasis : bcModulus1 c0SummingBasis = 1 := by
  let b := c0SummingBasis
  change bcModulus1 b = 1
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, zero_mem_bcModulus1_set b⟩ ?_
    rintro _ ⟨a, ha, rfl⟩
    refine cauchyModulus_le_of_forall_sub_le fun k l ↦ ?_
    rcases le_or_gt k l with hkl | hlk
    · have hdiff : (∑ i ∈ Finset.range k, a i • b i) - (∑ i ∈ Finset.range l, a i • b i) =
          -(∑ i ∈ Finset.Ico k l, a i • b i) := by
        rw [← Finset.sum_range_add_sum_Ico (fun i ↦ a i • b i) hkl]
        abel
      rw [hdiff, norm_neg]
      exact norm_sum_Ico_smul_c0SummingBasis_le_one ha k l
    · have hdiff : (∑ i ∈ Finset.range k, a i • b i) - (∑ i ∈ Finset.range l, a i • b i) =
          ∑ i ∈ Finset.Ico l k, a i • b i := by
        rw [← Finset.sum_range_add_sum_Ico (fun i ↦ a i • b i) hlk.le, add_sub_cancel_left]
      rw [hdiff]
      exact norm_sum_Ico_smul_c0SummingBasis_le_one ha l k
  · let a : ℕ → ℝ := fun i ↦ (-1 : ℝ) ^ i
    have ha : ∀ n, ‖∑ i ∈ Finset.range n, a i • b i‖ ≤ 1 :=
      norm_sum_range_neg_one_pow_smul_c0SummingBasis_le_one
    refine le_bcModulus1_of_prefix_le_one b ha fun n ↦ ⟨n + 1, Nat.le_succ n, n, le_rfl, ?_⟩
    have hdiff : (∑ i ∈ Finset.range (n + 1), a i • b i) - (∑ i ∈ Finset.range n, a i • b i) =
        ∑ i ∈ Finset.Ico n (n + 2 * 0 + 1), a i • b i := by
      rw [show n + 2 * 0 + 1 = n + 1 by omega,
        ← Finset.sum_range_add_sum_Ico (fun i ↦ a i • b i) (Nat.le_succ n), add_sub_cancel_left]
    rw [hdiff, norm_sum_Ico_neg_one_pow_smul_c0SummingBasis_eq_one n 0]

/-- The bounded-completeness modulus `bc₁` of the standard Schauder basis of `ConvergentSeq ℝ`
equals `2`. -/
theorem bcModulus1_convergentSeq_basis : bcModulus1 (SequenceSpace.cSchauderBasis ℝ) = 2 := by
  let b := SequenceSpace.cSchauderBasis ℝ
  change bcModulus1 b = 2
  refine le_antisymm (bcModulus1_le_two b) ?_
  let a : ℕ → ℝ := fun | 0 => -1 | _ + 1 => 2
  have ha : ∀ n, ‖∑ i ∈ Finset.range n, a i • b i‖ ≤ 1 := by
    intro n
    cases n with
    | zero => simp
    | succ m =>
      change ‖(∑ i ∈ Finset.range (m + 1), a i • b i).1‖ ≤ 1
      refine lp.norm_le_of_forall_le zero_le_one fun j ↦ ?_
      have hsum : ∑ i ∈ Finset.range (m + 1), a i • b i =
          (-1 : ℝ) • SequenceSpace.cConstOne ℝ +
            ∑ i ∈ Finset.range m, (2 : ℝ) • SequenceSpace.cSingle ℝ i 1 := by
        rw [Finset.sum_range_succ', add_comm]
        simp [a, b]
      rw [hsum]
      simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum, lp.coeFn_add,
        lp.coeFn_smul, lp.coeFn_sum, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
        SequenceSpace.cConstOne_apply, SequenceSpace.cSingle_apply, smul_eq_mul, mul_one, mul_ite,
        mul_zero]
      by_cases hjm : j < m
      · have hfin : (∑ x ∈ Finset.range m, if j = x then (2 : ℝ) else 0) = 2 := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro x _ hxj; simp [hxj.symm]
          · intro hj; exact absurd (Finset.mem_range.mpr hjm) hj
        rw [hfin]
        norm_num
      · have hfin : (∑ x ∈ Finset.range m, if j = x then (2 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            have hxj : j ≠ x := by rw [Finset.mem_range] at hx; omega
            simp [hxj]
        rw [hfin]
        norm_num
  refine le_bcModulus1_of_prefix_le_one b ha fun n ↦ ⟨n + 2, by omega, n + 1, by omega, ?_⟩
  rw [Finset.sum_range_succ, add_sub_cancel_left]
  have ha_val : a (n + 1) = 2 := rfl
  rw [ha_val]
  have hb_val : b (n + 1) = SequenceSpace.cSingle ℝ n 1 := SequenceSpace.cSchauderBasis_succ ℝ n
  rw [hb_val, norm_smul, SequenceSpace.norm_cSingle, Real.norm_eq_abs, norm_one]
  norm_num

/-- The bounded-completeness modulus `bc₁` of the standard unit vector basis of
`SequenceSpace.JamesSpace ℝ 2` equals `1`. -/
theorem bcModulus1_james_basis :
    bcModulus1 (SequenceSpace.JamesSpace.schauderBasis ℝ 2) = 1 := by
  let b := SequenceSpace.JamesSpace.schauderBasis ℝ 2
  change bcModulus1 b = 1
  have hb_eq (i : ℕ) : b i = SequenceSpace.JamesSpace.basisVec ℝ 2 i :=
    SequenceSpace.JamesSpace.schauderBasis_apply ℝ 2 i
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, zero_mem_bcModulus1_set b⟩ ?_
    rintro _ ⟨a, ha, rfl⟩
    have ha' : ∀ n, ‖∑ i ∈ Finset.range n, a i • SequenceSpace.JamesSpace.basisVec ℝ 2 i‖ ≤ 1 :=
      fun n ↦ by simpa only [hb_eq] using ha n
    refine cauchyModulus_le_of_forall_sub_le fun k l ↦ ?_
    rcases le_or_gt k l with hkl | hlk
    · have hdiff : (∑ i ∈ Finset.range k, a i • b i) - (∑ i ∈ Finset.range l, a i • b i) =
          -(∑ i ∈ Finset.Ico k l, a i • SequenceSpace.JamesSpace.basisVec ℝ 2 i) := by
        simp only [hb_eq]
        rw [← Finset.sum_range_add_sum_Ico
          (fun i ↦ a i • SequenceSpace.JamesSpace.basisVec ℝ 2 i) hkl]
        abel
      rw [hdiff, norm_neg]
      exact JamesSpace.norm_sum_Ico_smul_basisVec_le_one ha' k l
    · have hdiff : (∑ i ∈ Finset.range k, a i • b i) - (∑ i ∈ Finset.range l, a i • b i) =
          ∑ i ∈ Finset.Ico l k, a i • SequenceSpace.JamesSpace.basisVec ℝ 2 i := by
        simp only [hb_eq]
        rw [← Finset.sum_range_add_sum_Ico
          (fun i ↦ a i • SequenceSpace.JamesSpace.basisVec ℝ 2 i) hlk.le, add_sub_cancel_left]
      rw [hdiff]
      exact JamesSpace.norm_sum_Ico_smul_basisVec_le_one ha' l k
  · let a : ℕ → ℝ := fun _ ↦ 1
    have ha : ∀ n, ‖∑ i ∈ Finset.range n, a i • b i‖ ≤ 1 := fun n ↦ by
      simpa only [a, one_smul, hb_eq] using
        SequenceSpace.JamesSpace.norm_sum_range_basisVec_le_one ℝ 2 n
    refine le_bcModulus1_of_prefix_le_one b ha fun n ↦ ⟨n + 1, Nat.le_succ n, n, le_rfl, ?_⟩
    rw [Finset.sum_range_succ, add_sub_cancel_left, one_smul, hb_eq,
      SequenceSpace.JamesSpace.norm_basisVec]

end Examples

/-! ### Definition 4.3 and Theorem 4.4: Moduli `bc₂` and `bc₃` -/

section DualModuli

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  (b : SchauderBasis ℝ X)

/-- The second bounded-completeness modulus `bc₂` of a real Schauder basis `b`: the supremum of
`cauchyModulus (∑_{i < n} φ(x_i^*) x_i)` over `φ` in the closed unit ball of
`StrongDual ℝ (coordSpan b)`. -/
def bcModulus2 : ℝ :=
  sSup ((fun φ : StrongDual ℝ (coordSpan b) ↦
    cauchyModulus (fun n ↦ ∑ i ∈ Finset.range n, φ (b.dualBasis i) • b i)) ''
      Metric.closedBall 0 1)

/-- Definitional unfolding of `bcModulus2`. -/
theorem bcModulus2_def :
    bcModulus2 b =
      sSup ((fun φ : StrongDual ℝ (coordSpan b) ↦
        cauchyModulus (fun n ↦ ∑ i ∈ Finset.range n, φ (b.dualBasis i) • b i)) ''
          Metric.closedBall 0 1) := by
  rfl

/-- Partial sums of bidual coordinates along `b` satisfy
`‖∑_{i < n} Φ(x_i^*) x_i‖ ≤ basisConstant b * ‖Φ‖`. -/
theorem norm_sum_bidual_coord_smul_le (Φ : StrongDual ℝ (StrongDual ℝ X)) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, Φ (b.coord i) • b i‖ ≤ basisConstant b * ‖Φ‖ := by
  refine NormedSpace.norm_le_dual_bound ℝ _
    (mul_nonneg (basisConstant_pos b).le (norm_nonneg Φ)) fun f ↦ ?_
  have heq : f (∑ i ∈ Finset.range n, Φ (b.coord i) • b i) = Φ (f.comp (b.proj n)) := by
    simp [b.comp_proj_eq_sum, mul_comm]
  rw [heq]
  calc ‖Φ (f.comp (b.proj n))‖
      ≤ ‖Φ‖ * ‖f.comp (b.proj n)‖ := Φ.le_opNorm _
    _ ≤ ‖Φ‖ * (‖f‖ * basisConstant b) :=
        mul_le_mul_of_nonneg_left
          ((f.opNorm_comp_le (b.proj n)).trans
            (mul_le_mul_of_nonneg_left (norm_proj_le_basisConstant b n) (norm_nonneg f)))
          (norm_nonneg Φ)
    _ = basisConstant b * ‖Φ‖ * ‖f‖ := by ring

private lemma norm_sum_coordSpanDual_smul_le (φ : StrongDual ℝ (coordSpan b)) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, φ (b.dualBasis i) • b i‖ ≤ basisConstant b * ‖φ‖ := by
  obtain ⟨Φ, hΦ_ext, hΦ_norm⟩ := exists_extension_norm_eq (coordSpan b) φ
  have hterm (i : ℕ) : φ (b.dualBasis i) = Φ (b.coord i) := by
    rw [← hΦ_ext (b.dualBasis i), b.coe_dualBasis_apply i]
  simp_rw [hterm, ← hΦ_norm]
  exact norm_sum_bidual_coord_smul_le b Φ n

/-- Boundedness above of the defining image set of `bcModulus2 b`. -/
theorem bddAbove_bcModulus2_set :
    BddAbove ((fun φ : StrongDual ℝ (coordSpan b) ↦
      cauchyModulus (fun n ↦ ∑ i ∈ Finset.range n, φ (b.dualBasis i) • b i)) ''
        Metric.closedBall 0 1) := by
  refine ⟨2 * basisConstant b, ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  have hφ_norm : ‖φ‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hφ
  have hpart (n : ℕ) : ‖∑ i ∈ Finset.range n, φ (b.dualBasis i) • b i‖ ≤ basisConstant b :=
    (norm_sum_coordSpanDual_smul_le b φ n).trans
      ((mul_le_mul_of_nonneg_left hφ_norm (basisConstant_pos b).le).trans_eq (mul_one _))
  exact cauchyModulus_le_of_forall_sub_le fun k l ↦
    (norm_sub_le _ _).trans ((add_le_add (hpart k) (hpart l)).trans_eq (two_mul _).symm)

/-- Boundedness above of the defining image set of `bcModulus3 b`. -/
theorem bddAbove_bcModulus3_set :
    BddAbove ((fun Φ : StrongDual ℝ (StrongDual ℝ X) ↦
      cauchyModulus (fun n ↦ ∑ i ∈ Finset.range n, Φ (b.coord i) • b i)) ''
        Metric.closedBall 0 1) := by
  refine ⟨2 * basisConstant b, ?_⟩
  rintro _ ⟨Φ, hΦ, rfl⟩
  have hΦ_norm : ‖Φ‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hΦ
  have hpart (n : ℕ) : ‖∑ i ∈ Finset.range n, Φ (b.coord i) • b i‖ ≤ basisConstant b :=
    (norm_sum_bidual_coord_smul_le b Φ n).trans
      ((mul_le_mul_of_nonneg_left hΦ_norm (basisConstant_pos b).le).trans_eq (mul_one _))
  exact cauchyModulus_le_of_forall_sub_le fun k l ↦
    (norm_sub_le _ _).trans ((add_le_add (hpart k) (hpart l)).trans_eq (two_mul _).symm)

/-- Nonnegativity of `bcModulus2`. -/
theorem bcModulus2_nonneg : 0 ≤ bcModulus2 b :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ cauchyModulus_nonneg _

/-- First inequality of the bounded-completeness chain: `bcModulus1 b ≤ bcModulus2 b`. -/
theorem bcModulus1_le_bcModulus2 : bcModulus1 b ≤ bcModulus2 b := by
  refine csSup_le ⟨0, zero_mem_bcModulus1_set b⟩ ?_
  rintro _ ⟨a, ha, rfl⟩
  let S₀ : Submodule ℝ (coordSpan b) := Submodule.span ℝ (Set.range b.dualBasis)
  have hv : LinearIndependent ℝ b.dualBasis := b.dualBasis.linearIndependent
  let ψ₀ : S₀ →ₗ[ℝ] ℝ := (Finsupp.linearCombination ℝ a).comp hv.repr
  have hψ₀_le (g : S₀) : ‖ψ₀ g‖ ≤ 1 * ‖g‖ := by
    let c : ℕ →₀ ℝ := hv.repr g
    let N : ℕ := c.support.sup id + 1
    have hc_eq : Finsupp.linearCombination ℝ b.dualBasis c = (g : coordSpan b) :=
      hv.linearCombination_repr g
    have hg_dual : ((g : coordSpan b) : StrongDual ℝ X) = ∑ j ∈ c.support, c j • b.coord j := by
      rw [← hc_eq, Finsupp.linearCombination_apply, Finsupp.sum]
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, b.coe_dualBasis_apply]
    have hpair : ((g : coordSpan b) : StrongDual ℝ X) (∑ i ∈ Finset.range N, a i • b i) = ψ₀ g := by
      rw [hg_dual]
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, ψ₀, LinearMap.comp_apply, Finsupp.linearCombination_apply,
        Finsupp.sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjN : j ∈ Finset.range N :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
      rw [b.coord_sum a hjN]
    rw [← hpair, one_mul]
    calc ‖((g : coordSpan b) : StrongDual ℝ X) (∑ i ∈ Finset.range N, a i • b i)‖
        ≤ ‖((g : coordSpan b) : StrongDual ℝ X)‖ * ‖∑ i ∈ Finset.range N, a i • b i‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖g‖ * 1 := mul_le_mul_of_nonneg_left (ha N) (norm_nonneg _)
      _ = ‖g‖ := mul_one _
  let ψ₁ : StrongDual ℝ S₀ := ψ₀.mkContinuous 1 hψ₀_le
  have hψ₁_norm : ‖ψ₁‖ ≤ 1 := ψ₀.mkContinuous_norm_le zero_le_one hψ₀_le
  obtain ⟨φ, hφ_ext, hφ_norm⟩ := exists_extension_norm_eq S₀ ψ₁
  have hφ_ball : φ ∈ Metric.closedBall (0 : StrongDual ℝ (coordSpan b)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, hφ_norm]
    exact hψ₁_norm
  have hφ_coord (i : ℕ) : φ (b.dualBasis i) = a i := by
    let w : S₀ := ⟨b.dualBasis i, Submodule.subset_span (Set.mem_range_self i)⟩
    have hw : φ (b.dualBasis i) = ψ₀ w := hφ_ext w
    rw [hw]
    dsimp only [ψ₀, LinearMap.comp_apply]
    rw [hv.repr_eq_single i w rfl, Finsupp.linearCombination_single, one_smul]
  simp_rw [← hφ_coord]
  exact le_csSup (bddAbove_bcModulus2_set b) ⟨φ, hφ_ball, rfl⟩

/-- Second inequality of the bounded-completeness chain: `bcModulus2 b ≤ bcModulus3 b`. -/
theorem bcModulus2_le_bcModulus3 : bcModulus2 b ≤ bcModulus3 b := by
  have hne : (Metric.closedBall (0 : StrongDual ℝ (coordSpan b)) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨φ, hφ, rfl⟩
  obtain ⟨Φ, hΦ_ext, hΦ_norm⟩ := exists_extension_norm_eq (coordSpan b) φ
  have hΦ_ball : Φ ∈ Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right, hΦ_norm] using hφ
  have hΦ_coord (i : ℕ) : Φ (b.coord i) = φ (b.dualBasis i) := by
    rw [← b.coe_dualBasis_apply i]
    exact hΦ_ext (b.dualBasis i)
  simp_rw [← hΦ_coord]
  exact le_csSup (bddAbove_bcModulus3_set b) ⟨Φ, hΦ_ball, rfl⟩

/-- Third inequality of the bounded-completeness chain:
`bcModulus3 b ≤ basisConstant b * bcModulus1 b`. -/
theorem bcModulus3_le_basisConstant_mul_bcModulus1 :
    bcModulus3 b ≤ basisConstant b * bcModulus1 b := by
  have hne : (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨Φ, hΦ, rfl⟩
  have hK : 0 < basisConstant b := basisConstant_pos b
  have hΦ_norm : ‖Φ‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hΦ
  let a : ℕ → ℝ := fun i ↦ (basisConstant b)⁻¹ * Φ (b.coord i)
  have ha : ∀ n, ‖∑ i ∈ Finset.range n, a i • b i‖ ≤ 1 := fun n ↦ by
    have heq : (∑ i ∈ Finset.range n, a i • b i) =
        (basisConstant b)⁻¹ • ∑ i ∈ Finset.range n, Φ (b.coord i) • b i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hK)]
    have hle : ‖∑ i ∈ Finset.range n, Φ (b.coord i) • b i‖ ≤ basisConstant b :=
      (norm_sum_bidual_coord_smul_le b Φ n).trans
        ((mul_le_mul_of_nonneg_left hΦ_norm hK.le).trans_eq (mul_one _))
    exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hK.le)).trans_eq
      (inv_mul_cancel₀ hK.ne')
  have hbdd : Bornology.IsBounded (Set.range fun n ↦ ∑ i ∈ Finset.range n, a i • b i) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, Set.forall_mem_range.mpr ha⟩
  have heq_smul : (fun n ↦ ∑ i ∈ Finset.range n, Φ (b.coord i) • b i) =
      fun n ↦ basisConstant b • ∑ i ∈ Finset.range n, a i • b i := by
    ext n
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [a]
    rw [smul_smul, mul_inv_cancel_left₀ hK.ne']
  dsimp only
  rw [heq_smul, cauchyModulus_smul (basisConstant b) hbdd, abs_of_pos hK]
  exact mul_le_mul_of_nonneg_left (le_csSup (bddAbove_bcModulus1_set b) ⟨a, ha, rfl⟩) hK.le

/-- Quantitative bounded-completeness equivalence chain:
`bc₁(b) ≤ bc₂(b) ≤ bc₃(b) ≤ K · bc₁(b)`. -/
theorem bcModulus_chain_bounds :
    bcModulus1 b ≤ bcModulus2 b ∧
      bcModulus2 b ≤ bcModulus3 b ∧
      bcModulus3 b ≤ basisConstant b * bcModulus1 b :=
  ⟨bcModulus1_le_bcModulus2 b, bcModulus2_le_bcModulus3 b,
    bcModulus3_le_basisConstant_mul_bcModulus1 b⟩

/-- A real Schauder basis `b` of a Banach space is boundedly complete if and only if
`bcModulus2 b = 0`. -/
theorem bcModulus2_eq_zero_iff : bcModulus2 b = 0 ↔ b.IsBoundedlyComplete := by
  rw [← bcModulus1_eq_zero_iff b]
  refine ⟨fun h2 ↦ le_antisymm ((bcModulus1_le_bcModulus2 b).trans_eq h2) (bcModulus1_nonneg b),
    fun h1 ↦ ?_⟩
  have h3 : bcModulus3 b ≤ 0 := by
    simpa only [h1, mul_zero] using bcModulus3_le_basisConstant_mul_bcModulus1 b
  exact le_antisymm ((bcModulus2_le_bcModulus3 b).trans h3) (bcModulus2_nonneg b)

/-- A real Schauder basis `b` of a Banach space is boundedly complete if and only if
`bcModulus3 b = 0`. -/
theorem bcModulus3_eq_zero_iff : bcModulus3 b = 0 ↔ b.IsBoundedlyComplete := by
  rw [← bcModulus1_eq_zero_iff b]
  refine ⟨fun h3 ↦ ?_, fun h1 ↦ ?_⟩
  · have h2 : bcModulus2 b ≤ 0 := (bcModulus2_le_bcModulus3 b).trans_eq h3
    exact le_antisymm ((bcModulus1_le_bcModulus2 b).trans h2) (bcModulus1_nonneg b)
  · have h3 : bcModulus3 b ≤ 0 := by
      simpa only [h1, mul_zero] using bcModulus3_le_basisConstant_mul_bcModulus1 b
    exact le_antisymm h3 (bcModulus3_nonneg b)

end DualModuli

end

end Papers.arxiv_2104_06497

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanshen Xiao, Beining Zhou, Guoqiang Xiao,
   "On the Foundation of Sparse Sensing (Part II): Diophantine Sampling and Array
   Configuration", arXiv:2108.10425 (v1), https://arxiv.org/abs/2108.10425. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10425.Defs
public import Papers.arxiv_2108_10425.ShiftedArrays
public import Papers.arxiv_2108_10425.ThirdOrderArray
public import Papers.arxiv_2108_10425.FourthOrderArray
public import Papers.arxiv_2108_10425.SixthOrderArray

import Mathlib.Tactic

/-!
# Array Layering, $2q$-th Order Shifted Arrays, and Table 1 Summary

This module formalizes Section 7, Table 1's summary relationships, and the Section 8.2 array
configuration bounds from `arXiv:2108.10425v1` (*On the Foundation of Sparse Sensing (Part II):
Diophantine Sampling and Array Configuration* by Hanshen Xiao, Beining Zhou, and Guoqiang Xiao):

- **Layering Theorem (`layerArray_symDiffSet_covers`)**: layering a $2q_1$-th-order array `S₁`
  covering `[-μ₁, μ₁]` and a $2q_2$-th-order array `S₂` covering `[-μ₂, μ₂]` via
  `layerArray μ₁ S₁ S₂ = S₁ ∪ 2 μ₁ S₂` produces a $2(q_1 + q_2)$-th-order array covering
  `[-(2 μ₁ μ₂ + μ₁), 2 μ₁ μ₂ + μ₁]`, together with its physical-unit `scaleReal d` version and
  the consecutive DoF multiplication law `2 * (2 * μ₁ * μ₂ + μ₁) = (2 * μ₁) * (2 * μ₂ + 1)`.
- **Nested base block (`nestedArray`, `nestedArrayFinset`)**: second-order shifted nested array
  `shiftedNestedArray m m 0 0` covering `[-m^2, m^2]` (`symDiffSet 1 (nestedArray m) = [-m^2, m^2]`,
  `2 * m^2` nonzero lags) with at most `2 * (m + 1)` sensors.
- **Recursive $2q$-th-order layered arrays (`higherOrderLayeredArray`, `higherOrderLayeredFinset`,
  `higherOrderHalfLag`)**: decomposing $2q$ into $r$ symmetric sixth-order blocks layered with a
  nested (`q % 3 = 1`) or symmetric fourth-order (`q % 3 = 2`) block, keeping `sixthBlockChain`
  in the unscaled base layer for `q ≥ 3` so sharp minimal spacing `m^3 - 1` holds across all
  residues `q % 3 ∈ {0, 1, 2}`, alongside `card ≤ 2 * q * (m + 1)`, consecutive lag coverage
  (integer and `scaleReal d`), and exponential DoF lower bounds.
- **Table 1 & Section 8.2 summaries**: unified statements packaging the 3rd- (including balanced
  parameterization `thirdOrder_balanced_table1`), 4th-, 6th-, and $2q$-th-order DoF, sharp
  minimal spacing, and sensor counts, plus `layerArray_symDiffSet_ne_Icc`.

## Source correspondence

- `Coprime.tex` (`arXiv:2108.10425v1`):
  - Sec. 7 (`Coprime.tex:781-811`): `layerArray_symDiffSet_covers`,
    `scaleReal_layerArray_symDiffSet_covers`, `two_mul_layer_halfLag`, `hasMinSpacing_layerArray`,
    `layerArray_symDiffSet_ne_Icc`, `nestedArray`, `higherOrderLayeredArray`,
    `higherOrderLayeredArray_covers`, `higherOrderLayeredArray_hasMinSpacing`,
    `higherOrder_dof_mod3_zero`, `higherOrder_dof_mod3_one`, `higherOrder_dof_mod3_two`.
  - Table 1 (`Coprime.tex:128-134`) & Sec. 8.2 (`Coprime.tex:834-895`):
    `thirdOrder_table1_summary`, `thirdOrder_balanced_table1`, `fourthOrder_table1_summary`,
    `sixthOrder_table1_summary`, `higherOrder_table1_summary`.
-/

public section

namespace Papers.arxiv_2108_10425

open scoped Pointwise

/-! ### Layering Theorem (`Coprime.tex:783-807`) -/

/-- The layering transformation `layerArray μ₁ S₁ S₂ = S₁ ∪ 2 μ₁ S₂` combines a $2q_1$-th-order
array `S₁` covering `[-μ₁, μ₁]` and a $2q_2$-th-order array `S₂` covering `[-μ₂, μ₂]` into a
$2(q₁ + q₂)$-th-order array covering `[-(2 μ₁ μ₂ + μ₁), 2 μ₁ μ₂ + μ₁]`. -/
theorem layerArray_symDiffSet_covers {q₁ q₂ μ₁ μ₂ : ℕ} {S₁ S₂ : Set ℤ}
    (h₁ : ∀ r : ℤ, -(μ₁ : ℤ) ≤ r → r ≤ (μ₁ : ℤ) → r ∈ symDiffSet q₁ S₁)
    (h₂ : ∀ k : ℤ, -(μ₂ : ℤ) ≤ k → k ≤ (μ₂ : ℤ) → k ∈ symDiffSet q₂ S₂) :
    ∀ μ : ℤ, -(2 * (μ₁ : ℤ) * (μ₂ : ℤ) + (μ₁ : ℤ)) ≤ μ →
      μ ≤ 2 * (μ₁ : ℤ) * (μ₂ : ℤ) + (μ₁ : ℤ) →
      μ ∈ symDiffSet (q₁ + q₂) (layerArray (μ₁ : ℤ) S₁ S₂) := by
  intro μ hlo hhi
  rcases Nat.eq_zero_or_pos μ₁ with rfl | hμ₁_pos
  · simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, neg_zero] at hlo hhi ⊢
    have hμ0 : μ = 0 := by omega
    subst hμ0
    have hr0 := h₁ 0 (by norm_num) (by norm_num)
    have hk0 := h₂ 0 (by omega) (by omega)
    rw [mem_symDiffSet_iff] at hr0 hk0 ⊢
    rcases hr0 with ⟨a₁, b₁, ha₁, hb₁, hsum₁⟩
    rcases hk0 with ⟨a₂, b₂, ha₂, hb₂, hsum₂⟩
    refine ⟨Fin.addCases a₁ (fun j ↦ 2 * 0 * a₂ j),
      Fin.addCases b₁ (fun j ↦ 2 * 0 * b₂ j), ?_, ?_, ?_⟩
    · intro idx
      refine Fin.addCases (motive := fun idx ↦
          Fin.addCases a₁ (fun j ↦ 2 * 0 * a₂ j) idx ∈ layerArray 0 S₁ S₂)
        (fun i ↦ ?_) (fun j ↦ ?_) idx
      · rw [Fin.addCases_left, mem_layerArray_iff]; exact Or.inl (ha₁ i)
      · rw [Fin.addCases_right, mem_layerArray_iff]; exact Or.inr ⟨a₂ j, ha₂ j, rfl⟩
    · intro idx
      refine Fin.addCases (motive := fun idx ↦
          Fin.addCases b₁ (fun j ↦ 2 * 0 * b₂ j) idx ∈ layerArray 0 S₁ S₂)
        (fun i ↦ ?_) (fun j ↦ ?_) idx
      · rw [Fin.addCases_left, mem_layerArray_iff]; exact Or.inl (hb₁ i)
      · rw [Fin.addCases_right, mem_layerArray_iff]; exact Or.inr ⟨b₂ j, hb₂ j, rfl⟩
    · rw [Fin.sum_univ_add, Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right, mul_zero, zero_mul, Finset.sum_const_zero]
      linarith [hsum₁]
  · have hμ₁Z : (0 : ℤ) < (μ₁ : ℤ) := Nat.cast_pos.mpr hμ₁_pos
    let t : ℤ := μ + 2 * (μ₁ : ℤ) * (μ₂ : ℤ) + (μ₁ : ℤ)
    have ht0 : 0 ≤ t := by dsimp [t]; linarith
    have hthi : t ≤ 4 * (μ₁ : ℤ) * (μ₂ : ℤ) + 2 * (μ₁ : ℤ) := by dsimp [t]; linarith
    obtain ⟨r, k, hr_lo, hr_hi, hk_lo, hk_hi, hdecomp⟩ :
        ∃ r k : ℤ, -(μ₁ : ℤ) ≤ r ∧ r ≤ (μ₁ : ℤ) ∧ -(μ₂ : ℤ) ≤ k ∧ k ≤ (μ₂ : ℤ) ∧
          μ = r + 2 * (μ₁ : ℤ) * k := by
      by_cases htop : t = 4 * (μ₁ : ℤ) * (μ₂ : ℤ) + 2 * (μ₁ : ℤ)
      · refine ⟨(μ₁ : ℤ), (μ₂ : ℤ), by omega, le_rfl, by omega, le_rfl, ?_⟩
        dsimp [t] at htop; linarith
      · have ht_lt : t < (2 * (μ₁ : ℤ)) * (2 * (μ₂ : ℤ) + 1) := by
          have : 4 * (μ₁ : ℤ) * (μ₂ : ℤ) + 2 * (μ₁ : ℤ) =
              (2 * (μ₁ : ℤ)) * (2 * (μ₂ : ℤ) + 1) := by ring
          omega
        let qdiv : ℤ := t / (2 * (μ₁ : ℤ))
        let rmod : ℤ := t % (2 * (μ₁ : ℤ))
        have hdiv : (2 * (μ₁ : ℤ)) * qdiv + rmod = t := Int.mul_ediv_add_emod t (2 * (μ₁ : ℤ))
        have hrmod0 : 0 ≤ rmod := Int.emod_nonneg t (by omega)
        have hrmod_lt : rmod < 2 * (μ₁ : ℤ) := Int.emod_lt_of_pos t (by omega)
        have hq0 : 0 ≤ qdiv := Int.ediv_nonneg ht0 (by omega)
        have hq_lt : qdiv < 2 * (μ₂ : ℤ) + 1 := by
          by_contra hge
          have hge' : 2 * (μ₂ : ℤ) + 1 ≤ qdiv := not_lt.mp hge
          have hmul : (2 * (μ₁ : ℤ)) * (2 * (μ₂ : ℤ) + 1) ≤ (2 * (μ₁ : ℤ)) * qdiv :=
            mul_le_mul_of_nonneg_left hge' (by omega)
          omega
        refine ⟨rmod - (μ₁ : ℤ), qdiv - (μ₂ : ℤ), by omega, by omega, by omega, by omega, ?_⟩
        dsimp [t] at hdiv
        linarith
    have hr := h₁ r hr_lo hr_hi
    have hk := h₂ k hk_lo hk_hi
    rw [mem_symDiffSet_iff] at hr hk ⊢
    rcases hr with ⟨a₁, b₁, ha₁, hb₁, hsum₁⟩
    rcases hk with ⟨a₂, b₂, ha₂, hb₂, hsum₂⟩
    refine ⟨Fin.addCases a₁ (fun j ↦ 2 * (μ₁ : ℤ) * a₂ j),
      Fin.addCases b₁ (fun j ↦ 2 * (μ₁ : ℤ) * b₂ j), ?_, ?_, ?_⟩
    · intro idx
      refine Fin.addCases (motive := fun idx ↦
          Fin.addCases a₁ (fun j ↦ 2 * (μ₁ : ℤ) * a₂ j) idx ∈ layerArray (μ₁ : ℤ) S₁ S₂)
        (fun i ↦ ?_) (fun j ↦ ?_) idx
      · rw [Fin.addCases_left, mem_layerArray_iff]; exact Or.inl (ha₁ i)
      · rw [Fin.addCases_right, mem_layerArray_iff]; exact Or.inr ⟨a₂ j, ha₂ j, rfl⟩
    · intro idx
      refine Fin.addCases (motive := fun idx ↦
          Fin.addCases b₁ (fun j ↦ 2 * (μ₁ : ℤ) * b₂ j) idx ∈ layerArray (μ₁ : ℤ) S₁ S₂)
        (fun i ↦ ?_) (fun j ↦ ?_) idx
      · rw [Fin.addCases_left, mem_layerArray_iff]; exact Or.inl (hb₁ i)
      · rw [Fin.addCases_right, mem_layerArray_iff]; exact Or.inr ⟨b₂ j, hb₂ j, rfl⟩
    · rw [Fin.sum_univ_add, Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
      have hsum_a : ∑ j : Fin q₂, 2 * (μ₁ : ℤ) * a₂ j =
          2 * (μ₁ : ℤ) * ∑ j : Fin q₂, a₂ j := by
        rw [Finset.mul_sum]
      have hsum_b : ∑ j : Fin q₂, 2 * (μ₁ : ℤ) * b₂ j =
          2 * (μ₁ : ℤ) * ∑ j : Fin q₂, b₂ j := by
        rw [Finset.mul_sum]
      rw [hsum_a, hsum_b, hdecomp, hsum₁, hsum₂]
      ring

/-- Physical-unit (`d : ℝ`) version of `layerArray_symDiffSet_covers`. -/
theorem scaleReal_layerArray_symDiffSet_covers (d : ℝ) {q₁ q₂ μ₁ μ₂ : ℕ} {S₁ S₂ : Set ℤ}
    (h₁ : ∀ r : ℤ, -(μ₁ : ℤ) ≤ r → r ≤ (μ₁ : ℤ) → r ∈ symDiffSet q₁ S₁)
    (h₂ : ∀ k : ℤ, -(μ₂ : ℤ) ≤ k → k ≤ (μ₂ : ℤ) → k ∈ symDiffSet q₂ S₂) :
    ∀ μ : ℤ, -(2 * (μ₁ : ℤ) * (μ₂ : ℤ) + (μ₁ : ℤ)) ≤ μ →
      μ ≤ 2 * (μ₁ : ℤ) * (μ₂ : ℤ) + (μ₁ : ℤ) →
      (μ : ℝ) * d ∈ symDiffSet (q₁ + q₂) (scaleReal d (layerArray (μ₁ : ℤ) S₁ S₂)) := by
  intro μ hlo hhi
  rw [← scaleReal_symDiffSet]
  exact cast_mul_mem_scaleReal (layerArray_symDiffSet_covers h₁ h₂ μ hlo hhi)

/-- Consecutive DoF multiplication identity for layering: the doubled half-lag `2 * μ'` of
`layerArray` equals `(2 * μ₁) * (2 * μ₂ + 1)` (`Coprime.tex:793`). -/
theorem two_mul_layer_halfLag (μ₁ μ₂ : ℕ) :
    2 * (2 * μ₁ * μ₂ + μ₁) = (2 * μ₁) * (2 * μ₂ + 1) := by
  ring

/-- Layering `S₁ ∪ 2 μ₁ S₂` preserves minimal sensor spacing `δ` whenever `δ ≤ μ₁`, `0 ∈ S₁`,
`S₁` has minimal spacing `δ`, and `∀ x ∈ S₁, |x| ≤ μ₁`. -/
theorem hasMinSpacing_layerArray {μ₁ δ : ℕ} {S₁ S₂ : Set ℤ}
    (hδ : δ ≤ μ₁) (hzero : (0 : ℤ) ∈ S₁) (hsp : HasMinSpacing S₁ δ)
    (hbdd : ∀ x ∈ S₁, |x| ≤ (μ₁ : ℤ)) :
    HasMinSpacing (layerArray (μ₁ : ℤ) S₁ S₂) δ := by
  rw [hasMinSpacing_iff] at hsp ⊢
  intro x hx y hy hne
  rw [mem_layerArray_iff] at hx hy
  have hδle : (δ : ℤ) ≤ (μ₁ : ℤ) := Nat.cast_le.mpr hδ
  have hμ0 : (0 : ℤ) ≤ (μ₁ : ℤ) := Nat.cast_nonneg μ₁
  rcases hx with hx₁ | ⟨α, _, rfl⟩ <;> rcases hy with hy₁ | ⟨β, _, rfl⟩
  · exact hsp x hx₁ y hy₁ hne
  · rcases eq_or_ne β 0 with rfl | hβ
    · simp only [mul_zero] at hne ⊢
      exact hsp x hx₁ 0 hzero hne
    · have hβ1 : 1 ≤ |β| := Int.one_le_abs hβ
      have hy_ge : 2 * (μ₁ : ℤ) ≤ |2 * (μ₁ : ℤ) * β| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (μ₁ : ℤ))]
        nlinarith
      have hx_le := hbdd x hx₁
      have hsub : 2 * (μ₁ : ℤ) * β = (2 * (μ₁ : ℤ) * β - x) + x := by ring
      have htri := abs_add_le (2 * (μ₁ : ℤ) * β - x) x
      rw [← hsub] at htri
      rw [abs_sub_comm x]
      linarith
  · rcases eq_or_ne α 0 with rfl | hα
    · simp only [mul_zero] at hne ⊢
      exact hsp 0 hzero y hy₁ hne
    · have hα1 : 1 ≤ |α| := Int.one_le_abs hα
      have hx_ge : 2 * (μ₁ : ℤ) ≤ |2 * (μ₁ : ℤ) * α| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (μ₁ : ℤ))]
        nlinarith
      have hy_le := hbdd y hy₁
      have hsub : 2 * (μ₁ : ℤ) * α = (2 * (μ₁ : ℤ) * α - y) + y := by ring
      have htri := abs_add_le (2 * (μ₁ : ℤ) * α - y) y
      rw [← hsub] at htri
      linarith
  · have hαβ : α ≠ β := fun h ↦ hne (by rw [h])
    have hdiff : 1 ≤ |α - β| := Int.one_le_abs (sub_ne_zero.mpr hαβ)
    rw [show 2 * (μ₁ : ℤ) * α - 2 * (μ₁ : ℤ) * β = (2 * (μ₁ : ℤ)) * (α - β) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (μ₁ : ℤ))]
    nlinarith

/-! ### Nested array base block (`q % 3 = 1`) -/

/-- Second-order nested array base block `shiftedNestedArray m m 0 0` (`Coprime.tex:809`). -/
def nestedArray (m : ℕ) : Set ℤ :=
  shiftedNestedArray m m 0 0

theorem nestedArray_def (m : ℕ) :
    nestedArray m = shiftedNestedArray m m 0 0 := by rfl

/-- Explicit finite sensor set realizing `nestedArray m`. -/
def nestedArrayFinset (m : ℕ) : Finset ℤ :=
  ((Finset.range (m + 1)).image fun n₁ : ℕ ↦ (n₁ : ℤ) * (m : ℤ)) ∪
    ((Finset.range (m + 1)).image fun n₂ : ℕ ↦ (n₂ : ℤ))

theorem nestedArrayFinset_def (m : ℕ) :
    nestedArrayFinset m =
      ((Finset.range (m + 1)).image fun n₁ : ℕ ↦ (n₁ : ℤ) * (m : ℤ)) ∪
        ((Finset.range (m + 1)).image fun n₂ : ℕ ↦ (n₂ : ℤ)) := by
  rfl

/-- Coercing `nestedArrayFinset m` to `Set ℤ` yields `nestedArray m`. -/
@[simp]
theorem coe_nestedArrayFinset (m : ℕ) :
    (nestedArrayFinset m : Set ℤ) = nestedArray m := by
  ext x
  rw [Finset.mem_coe, nestedArrayFinset_def, nestedArray_def, shiftedNestedArray_def]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff,
    Set.mem_union, mem_shiftedNestedSubarray₁_iff, mem_shiftedNestedSubarray₂_iff, add_zero]
  constructor
  · rintro (⟨n₁, hn₁, rfl⟩ | ⟨n₂, hn₂, rfl⟩)
    · exact Or.inl ⟨n₁, hn₁, rfl⟩
    · exact Or.inr ⟨n₂, hn₂, rfl⟩
  · rintro (⟨n₁, hn₁, rfl⟩ | ⟨n₂, hn₂, rfl⟩)
    · exact Or.inl ⟨n₁, hn₁, rfl⟩
    · exact Or.inr ⟨n₂, hn₂, rfl⟩

/-- Sensor count upper bound for `nestedArrayFinset m`. -/
theorem card_nestedArrayFinset_le (m : ℕ) :
    (nestedArrayFinset m).card ≤ 2 * (m + 1) := by
  rw [nestedArrayFinset_def]
  have h1 : (((Finset.range (m + 1)).image fun n₁ : ℕ ↦ (n₁ : ℤ) * (m : ℤ)).card) ≤ m + 1 :=
    (Finset.card_image_le).trans_eq (Finset.card_range (m + 1))
  have h2 : (((Finset.range (m + 1)).image fun n₂ : ℕ ↦ (n₂ : ℤ)).card) ≤ m + 1 :=
    (Finset.card_image_le).trans_eq (Finset.card_range (m + 1))
  calc
    (((Finset.range (m + 1)).image fun n₁ : ℕ ↦ (n₁ : ℤ) * (m : ℤ)) ∪
        ((Finset.range (m + 1)).image fun n₂ : ℕ ↦ (n₂ : ℤ))).card ≤
      ((Finset.range (m + 1)).image fun n₁ : ℕ ↦ (n₁ : ℤ) * (m : ℤ)).card +
        ((Finset.range (m + 1)).image fun n₂ : ℕ ↦ (n₂ : ℤ)).card :=
      Finset.card_union_le _ _
    _ ≤ (m + 1) + (m + 1) := Nat.add_le_add h1 h2
    _ = 2 * (m + 1) := by ring

private lemma mem_symDiffSet_one_of_sub {S : Set ℤ} {x : ℤ} (hx : x ∈ S - S) :
    x ∈ symDiffSet 1 S := by
  rcases hx with ⟨a, ha, b, hb, rfl⟩
  rw [mem_symDiffSet_iff]
  exact ⟨fun _ ↦ a, fun _ ↦ b, fun _ ↦ ha, fun _ ↦ hb, by simp⟩

/-- The nested array base block `nestedArray m` covers `[-m^2, m^2]` at 2nd order (sharp, since
all elements of `nestedArray m` lie in `[0, m^2]`). -/
theorem nestedArray_covers (m : ℕ) :
    ∀ μ : ℤ, -((m : ℤ) ^ 2) ≤ μ → μ ≤ (m : ℤ) ^ 2 → μ ∈ symDiffSet 1 (nestedArray m) := by
  intro μ hlo hhi
  have hm_sq : (m : ℤ) * (m : ℤ) = (m : ℤ) ^ 2 := by ring
  rw [nestedArray_def, shiftedNestedArray_def]
  by_cases h1 : -(m : ℤ) ≤ μ
  · have hmem : μ ∈ shiftedNestedSubarray₁ m m 0 - shiftedNestedSubarray₂ m 0 := by
      rw [shiftedNestedSubarray₁_sub_shiftedNestedSubarray₂]
      exact ⟨by omega, by linarith [hm_sq]⟩
    rcases hmem with ⟨a, ha, b, hb, rfl⟩
    exact mem_symDiffSet_one_of_sub ⟨a, Or.inl ha, b, Or.inr hb, rfl⟩
  · have hmem : μ ∈ shiftedNestedSubarray₂ m 0 - shiftedNestedSubarray₁ m m 0 := by
      rw [shiftedNestedSubarray₂_sub_shiftedNestedSubarray₁]
      exact ⟨by linarith [hm_sq], by omega⟩
    rcases hmem with ⟨a, ha, b, hb, rfl⟩
    exact mem_symDiffSet_one_of_sub ⟨a, Or.inr ha, b, Or.inl hb, rfl⟩

/-- Exact characterization `symDiffSet 1 (nestedArray m) = [-m^2, m^2]`. -/
theorem symDiffSet_nestedArray_eq (m : ℕ) :
    symDiffSet 1 (nestedArray m) = {μ : ℤ | -((m : ℤ) ^ 2) ≤ μ ∧ μ ≤ (m : ℤ) ^ 2} := by
  ext μ
  constructor
  · intro hμ
    rw [mem_symDiffSet_iff] at hμ
    rcases hμ with ⟨a, b, ha, hb, rfl⟩
    have hbd : ∀ z ∈ nestedArray m, 0 ≤ z ∧ z ≤ (m : ℤ) ^ 2 := by
      intro z hz
      rw [nestedArray_def, shiftedNestedArray_def, Set.mem_union,
        mem_shiftedNestedSubarray₁_iff, mem_shiftedNestedSubarray₂_iff] at hz
      rcases hz with ⟨n₁, hn₁, rfl⟩ | ⟨n₂, hn₂, rfl⟩
      · have h1 : (n₁ : ℤ) * (m : ℤ) ≤ (m : ℤ) * (m : ℤ) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn₁) (Nat.cast_nonneg m)
        exact ⟨by positivity, by nlinarith⟩
      · have hm_le : (m : ℤ) ≤ (m : ℤ) ^ 2 := by
          cases m with
          | zero => simp
          | succ k => nlinarith
        exact ⟨by positivity, by linarith [show (n₂ : ℤ) ≤ m from Nat.cast_le.mpr hn₂]⟩
    have ha0 := hbd (a 0) (ha 0)
    have hb0 := hbd (b 0) (hb 0)
    simp only [Fin.sum_univ_one, Set.mem_ofPred_eq]
    omega
  · rintro ⟨hlo, hhi⟩
    exact nestedArray_covers m μ hlo hhi

/-- Every distinct pair of integer sensors in `nestedArray m` has spacing at least `1`. -/
theorem hasMinSpacing_nestedArray (m : ℕ) : HasMinSpacing (nestedArray m) 1 := by
  rw [hasMinSpacing_iff]
  intro x _ y _ hxy
  exact Int.one_le_abs (sub_ne_zero.mpr hxy)

/-- Minimal sensor spacing `1` is sharp for `nestedArray m` whenever `1 ≤ m`
(`0, 1 ∈ nestedArray m`). -/
theorem not_hasMinSpacing_nestedArray_two {m : ℕ} (hm : 1 ≤ m) :
    ¬ HasMinSpacing (nestedArray m) 2 := by
  intro hsp
  have h0 : (0 : ℤ) ∈ nestedArray m := by
    rw [nestedArray_def, shiftedNestedArray_def]
    exact Or.inr (mem_shiftedNestedSubarray₂_iff.mpr ⟨0, Nat.zero_le m, by norm_num⟩)
  have h1 : (1 : ℤ) ∈ nestedArray m := by
    rw [nestedArray_def, shiftedNestedArray_def]
    exact Or.inr (mem_shiftedNestedSubarray₂_iff.mpr ⟨1, hm, by norm_num⟩)
  have hle := hasMinSpacing_iff.mp hsp 1 h1 0 h0 (by norm_num)
  norm_num at hle

/-- Counterexample showing `layerArray` satisfies `⊇` rather than strict `=` (`Coprime.tex:793`):
with `S₁ = S₂ = nestedArray 2` (`μ₁ = μ₂ = 4`), `2 μ₁ μ₂ + μ₁ = 36`, while
`64 = 32 + 32 - 0 - 0 ∈ symDiffSet 2 (layerArray 4 (nestedArray 2) (nestedArray 2))`. -/
theorem layerArray_symDiffSet_ne_Icc :
    (64 : ℤ) ∈ symDiffSet 2 (layerArray 4 (nestedArray 2) (nestedArray 2)) ∧
      symDiffSet 2 (layerArray 4 (nestedArray 2) (nestedArray 2)) ≠
        {μ : ℤ | -36 ≤ μ ∧ μ ≤ 36} := by
  have h0 : (0 : ℤ) ∈ layerArray 4 (nestedArray 2) (nestedArray 2) := by
    rw [mem_layerArray_iff]
    exact Or.inl (by
      rw [nestedArray_def, shiftedNestedArray_def]
      exact Or.inr (mem_shiftedNestedSubarray₂_iff.mpr ⟨0, Nat.zero_le 2, by norm_num⟩))
  have h32 : (32 : ℤ) ∈ layerArray 4 (nestedArray 2) (nestedArray 2) := by
    rw [mem_layerArray_iff]
    refine Or.inr ⟨4, ?_, by norm_num⟩
    rw [nestedArray_def, shiftedNestedArray_def]
    exact Or.inl (mem_shiftedNestedSubarray₁_iff.mpr ⟨2, le_rfl, by norm_num⟩)
  have h64 : (64 : ℤ) ∈ symDiffSet 2 (layerArray 4 (nestedArray 2) (nestedArray 2)) := by
    rw [mem_symDiffSet_iff]
    refine ⟨fun _ ↦ 32, fun _ ↦ 0, fun _ ↦ h32, fun _ ↦ h0, ?_⟩
    norm_num [Fin.sum_univ_two]
  refine ⟨h64, fun heq ↦ ?_⟩
  rw [heq] at h64
  simp only [Set.mem_ofPred_eq] at h64
  omega

/-! ### Private Finset helpers for `scaleInt`, fourth-order, and sixth-order arrays -/

private lemma card_fourthOrderShiftedArrayFinset_symm_le (m : ℕ) :
    (fourthOrderShiftedArrayFinset m m m m (m ^ 2 : ℤ) ((m ^ 2 - 1 : ℕ) : ℤ)).card ≤
      4 * (m + 1) := by
  rw [fourthOrderShiftedArrayFinset_def]
  have hcard : ∀ f : ℕ → ℤ, ((Finset.range (m + 1)).image f).card ≤ m + 1 := fun f ↦
    (Finset.card_image_le).trans_eq (Finset.card_range (m + 1))
  have h12 : ∀ s t : Finset ℤ, s.card ≤ m + 1 → t.card ≤ m + 1 → (s ∪ t).card ≤ 2 * (m + 1) :=
    fun s t hs ht ↦ (Finset.card_union_le s t).trans (by omega)
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add (Finset.card_union_le _ _) (hcard _)).trans ?_
  refine (Nat.add_le_add (Nat.add_le_add (h12 _ _ (hcard _) (hcard _)) (hcard _)) le_rfl).trans ?_
  omega

private lemma card_sixthOrderShiftedFinset_symm_le (m : ℕ) :
    (sixthOrderShiftedFinset m m m m m m (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ)).card ≤
      6 * (m + 1) := by
  rw [sixthOrderShiftedFinset_def]
  have hcard : ∀ f : ℕ → ℤ, ((Finset.range (m + 1)).image f).card ≤ m + 1 := fun f ↦
    (Finset.card_image_le).trans_eq (Finset.card_range (m + 1))
  have hadd : ∀ s : Finset ℤ, ∀ k : ℕ, s.card ≤ k * (m + 1) →
      ∀ f : ℕ → ℤ, (s ∪ (Finset.range (m + 1)).image f).card ≤ (k + 1) * (m + 1) :=
    fun s k hs f ↦ (Finset.card_union_le _ _).trans (by
      have := hcard f; nlinarith)
  refine hadd _ 5 (hadd _ 4 (hadd _ 3 (hadd _ 2 ?_ _) _) _) _
  exact (Finset.card_union_le _ _).trans (by
    have := hcard (fun n₁ : ℕ ↦ (↑m ^ 3 : ℤ) * ((n₁ : ℤ) * ((m : ℤ) * (m : ℤ))))
    have := hcard (fun n₂ : ℕ ↦ (↑m ^ 3 : ℤ) * ((n₂ : ℤ) * (m : ℤ) + ((m ^ 3 - 1 : ℕ) : ℤ)))
    omega)

private lemma coe_layerFinset (μ : ℤ) (F₁ F₂ : Finset ℤ) (S₁ S₂ : Set ℤ)
    (h₁ : (F₁ : Set ℤ) = S₁) (h₂ : (F₂ : Set ℤ) = S₂) :
    ((F₁ ∪ F₂.image (fun z : ℤ ↦ (2 * μ) * z) : Finset ℤ) : Set ℤ) =
      layerArray μ S₁ S₂ := by
  ext x
  rw [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, mem_layerArray_iff,
    ← h₁, ← h₂]

private lemma card_layerFinset_le (μ : ℤ) (F₁ F₂ : Finset ℤ) :
    (F₁ ∪ F₂.image (fun z : ℤ ↦ (2 * μ) * z)).card ≤ F₁.card + F₂.card :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)

/-! ### Recursive $2q$-th Order Layered Arrays (`Coprime.tex:809-811`) -/

/-- Recursive chain layering `r` symmetric sixth-order shifted blocks `(m^3, m^3 - 1)`
(using `{0}` when `r = 0`). -/
def sixthBlockChain (r m : ℕ) : Set ℤ :=
  match r with
  | 0 => {0}
  | 1 => sixthOrderShiftedArray m m m m m m (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ)
  | r' + 2 =>
    layerArray (sixthOrderMaxLag (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ))
      (sixthOrderShiftedArray m m m m m m (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ))
      (sixthBlockChain (r' + 1) m)

/-- Half-width of the consecutive lag interval guaranteed by `sixthBlockChain r m`. -/
def sixthBlockHalfLag (r m : ℕ) : ℕ :=
  match r with
  | 0 => 0
  | 1 => (sixthOrderMaxLag (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ)).toNat
  | r' + 2 =>
    let μ₁ := (sixthOrderMaxLag (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ)).toNat
    2 * μ₁ * sixthBlockHalfLag (r' + 1) m + μ₁

/-- Explicit finite sensor set realizing `sixthBlockChain r m`. -/
def sixthBlockFinset (r m : ℕ) : Finset ℤ :=
  match r with
  | 0 => {0}
  | 1 => sixthOrderShiftedFinset m m m m m m (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ)
  | r' + 2 =>
    let μ₁ := sixthOrderMaxLag (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ)
    sixthOrderShiftedFinset m m m m m m (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ) ∪
      (sixthBlockFinset (r' + 1) m).image (fun z : ℤ ↦ (2 * μ₁) * z)

theorem sixthBlockChain_def (r m : ℕ) :
    sixthBlockChain r m =
      match r with
      | 0 => {0}
      | 1 => sixthOrderShiftedArray m m m m m m (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ)
      | r' + 2 =>
        layerArray (sixthOrderMaxLag (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ))
          (sixthOrderShiftedArray m m m m m m (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ))
          (sixthBlockChain (r' + 1) m) := by
  rcases r with _ | _ | r' <;> rfl

theorem sixthBlockChain_zero (m : ℕ) : sixthBlockChain 0 m = {0} := by rfl
theorem sixthBlockChain_one (m : ℕ) :
    sixthBlockChain 1 m =
      sixthOrderShiftedArray m m m m m m (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ) := by
  rfl

theorem sixthBlockChain_succ_succ (r' m : ℕ) :
    sixthBlockChain (r' + 2) m =
      layerArray (sixthOrderMaxLag (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ))
        (sixthOrderShiftedArray m m m m m m (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ))
        (sixthBlockChain (r' + 1) m) := by
  rfl

theorem sixthBlockHalfLag_def (r m : ℕ) :
    sixthBlockHalfLag r m =
      match r with
      | 0 => 0
      | 1 => (sixthOrderMaxLag (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ)).toNat
      | r' + 2 =>
        let μ₁ := (sixthOrderMaxLag (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ)).toNat
        2 * μ₁ * sixthBlockHalfLag (r' + 1) m + μ₁ := by
  rcases r with _ | _ | r' <;> rfl

theorem sixthBlockFinset_def (r m : ℕ) :
    sixthBlockFinset r m =
      match r with
      | 0 => {0}
      | 1 => sixthOrderShiftedFinset m m m m m m (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ)
      | r' + 2 =>
        let μ₁ := sixthOrderMaxLag (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ)
        sixthOrderShiftedFinset m m m m m m (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ) ∪
          (sixthBlockFinset (r' + 1) m).image (fun z : ℤ ↦ (2 * μ₁) * z) := by
  rcases r with _ | _ | r' <;> rfl

theorem sixthBlockFinset_zero (m : ℕ) : sixthBlockFinset 0 m = {0} := by rfl
theorem sixthBlockFinset_one (m : ℕ) :
    sixthBlockFinset 1 m =
      sixthOrderShiftedFinset m m m m m m (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ) := by
  rfl

theorem sixthBlockFinset_succ_succ (r' m : ℕ) :
    sixthBlockFinset (r' + 2) m =
      sixthOrderShiftedFinset m m m m m m (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ) ∪
        (sixthBlockFinset (r' + 1) m).image
          (fun z : ℤ ↦ (2 * sixthOrderMaxLag (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ)) * z) := by
  rfl

theorem sixthBlockHalfLag_zero (m : ℕ) : sixthBlockHalfLag 0 m = 0 := by rfl
theorem sixthBlockHalfLag_one (m : ℕ) :
    sixthBlockHalfLag 1 m = (sixthOrderMaxLag (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ)).toNat := by
  rfl

theorem sixthBlockHalfLag_succ_succ (r' m : ℕ) :
    sixthBlockHalfLag (r' + 2) m =
      2 * (sixthOrderMaxLag (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ)).toNat *
        sixthBlockHalfLag (r' + 1) m +
        (sixthOrderMaxLag (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ)).toNat := by
  rfl

theorem coe_sixthBlockFinset (r m : ℕ) :
    (sixthBlockFinset r m : Set ℤ) = sixthBlockChain r m := by
  induction r with
  | zero => simp [sixthBlockFinset, sixthBlockChain]
  | succ r' ih =>
    cases r' with
    | zero => exact coe_sixthOrderShiftedFinset m m m m m m _ _
    | succ r'' =>
      exact coe_layerFinset _ _ _ _ _ (coe_sixthOrderShiftedFinset m m m m m m _ _) ih

theorem card_sixthBlockFinset_le (r m : ℕ) (hr : 1 ≤ r) :
    (sixthBlockFinset r m).card ≤ 6 * r * (m + 1) := by
  induction r with
  | zero => omega
  | succ r' ih =>
    cases r' with
    | zero =>
      simpa [sixthBlockFinset] using card_sixthOrderShiftedFinset_symm_le m
    | succ r'' =>
      have hih := ih (by omega)
      have hlayer := card_layerFinset_le
        (sixthOrderMaxLag (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ))
        (sixthOrderShiftedFinset m m m m m m (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ))
        (sixthBlockFinset (r'' + 1) m)
      have hs := card_sixthOrderShiftedFinset_symm_le m
      calc
        (sixthBlockFinset (r'' + 2) m).card ≤ 6 * (m + 1) + 6 * (r'' + 1) * (m + 1) :=
          hlayer.trans (Nat.add_le_add hs hih)
        _ = 6 * (r'' + 2) * (m + 1) := by ring

private lemma sixthOrderMaxLag_symm_nonneg (m : ℕ) :
    0 ≤ sixthOrderMaxLag (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ) := by
  rw [sixthOrderMaxLag_def]
  exact Int.ediv_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity))
    (Nat.cast_nonneg _)) (by norm_num)

private lemma sixthOrderMaxLag_toNat_cast (m : ℕ) :
    ((sixthOrderMaxLag (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ)).toNat : ℤ) =
      sixthOrderMaxLag (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ) :=
  Int.toNat_of_nonneg (sixthOrderMaxLag_symm_nonneg m)

private lemma fourthOrderMaxLag_symm_nonneg (m : ℕ) :
    0 ≤ fourthOrderMaxLag (m ^ 2 : ℤ) ((m ^ 2 - 1 : ℕ) : ℤ) := by
  rw [fourthOrderMaxLag_def]
  set M₁ : ℤ := (m : ℤ) ^ 2
  set M₂ : ℤ := ((m ^ 2 - 1 : ℕ) : ℤ)
  have hM₁ : 0 ≤ M₁ := by positivity
  have hM₂ : 0 ≤ M₂ := Nat.cast_nonneg _
  split_ifs with heven
  · exact Int.ediv_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM₁) hM₂) (by norm_num)
  · cases m with
    | zero => simp [M₂] at heven ⊢
    | succ k =>
      have hk1 : (1 : ℤ) ≤ M₁ := by
        dsimp [M₁]; exact_mod_cast Nat.one_le_pow 2 (k + 1) (by omega)
      have hmul : 2 * M₂ ≤ 5 * M₁ * M₂ := by nlinarith
      omega

private lemma fourthOrderMaxLag_toNat_cast (m : ℕ) :
    ((fourthOrderMaxLag (m ^ 2 : ℤ) ((m ^ 2 - 1 : ℕ) : ℤ)).toNat : ℤ) =
      fourthOrderMaxLag (m ^ 2 : ℤ) ((m ^ 2 - 1 : ℕ) : ℤ) :=
  Int.toNat_of_nonneg (fourthOrderMaxLag_symm_nonneg m)

theorem sixthBlockChain_covers {r m : ℕ} (hr : 1 ≤ r) (hm : 2 ≤ m) :
    ∀ μ : ℤ, -(sixthBlockHalfLag r m : ℤ) ≤ μ → μ ≤ (sixthBlockHalfLag r m : ℤ) →
      μ ∈ symDiffSet (3 * r) (sixthBlockChain r m) := by
  induction r with
  | zero => omega
  | succ r' ih =>
    cases r' with
    | zero =>
      intro μ hlo hhi
      rw [sixthBlockHalfLag_one, sixthOrderMaxLag_toNat_cast] at hlo hhi
      exact_mod_cast sixthOrderShiftedArray_symm_covers hm μ hlo hhi
    | succ r'' =>
      intro μ hlo hhi
      have hih := ih (by omega)
      rw [sixthBlockChain_succ_succ,
        show 3 * (r'' + 2) = 3 + 3 * (r'' + 1) by ring]
      rw [sixthBlockHalfLag_succ_succ] at hlo hhi
      have hlayer := layerArray_symDiffSet_covers
        (q₁ := 3) (q₂ := 3 * (r'' + 1))
        (μ₁ := (sixthOrderMaxLag (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ)).toNat)
        (μ₂ := sixthBlockHalfLag (r'' + 1) m)
        (S₁ := sixthOrderShiftedArray m m m m m m (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ))
        (S₂ := sixthBlockChain (r'' + 1) m)
        (fun r hr1 hr2 ↦ by
          rw [sixthOrderMaxLag_toNat_cast] at hr1 hr2
          exact_mod_cast sixthOrderShiftedArray_symm_covers hm r hr1 hr2)
        hih
      rw [sixthOrderMaxLag_toNat_cast] at hlayer
      have hcast := sixthOrderMaxLag_toNat_cast m
      push_cast at hlo hhi
      rw [hcast] at hlo hhi
      exact hlayer μ hlo hhi

/-- Exact consecutive DoF identity for `sixthOrderMaxLag (m^3) (m^3 - 1)`: since `m^3` and
`m^3 - 1` have opposite parity, `2 * sixthOrderMaxLag (m^3) (m^3 - 1) = 17 * m^3 * (m^3 - 1)`. -/
theorem two_mul_sixthOrderMaxLag_symm (m : ℕ) :
    2 * sixthOrderMaxLag (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ) =
      17 * (m : ℤ) ^ 3 * ((m ^ 3 - 1 : ℕ) : ℤ) := by
  rw [sixthOrderMaxLag_def]
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hm3 : (m : ℤ) ^ 3 = 2 * (4 * (k : ℤ) ^ 3) := by
      have : (m : ℤ) = 2 * (k : ℤ) := by
        rw [hk, Nat.cast_add]; ring
      rw [this]; ring
    rw [hm3]
    have hmul : 17 * (2 * (4 * (k : ℤ) ^ 3)) * ((m ^ 3 - 1 : ℕ) : ℤ) =
        2 * (17 * (4 * (k : ℤ) ^ 3) * ((m ^ 3 - 1 : ℕ) : ℤ)) := by ring
    rw [hmul]
    omega
  · cases m with
    | zero => omega
    | succ m' =>
      have hm1 : 1 ≤ (m' + 1) ^ 3 := Nat.one_le_pow 3 (m' + 1) (by omega)
      have hcast : (((m' + 1) ^ 3 - 1 : ℕ) : ℤ) = (((m' + 1 : ℕ) : ℤ) ^ 3 - 1) := by
        rw [Nat.cast_sub hm1, Nat.cast_pow, Nat.cast_one]
      have hm_eq : ((m' + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
      have heven : ∃ t : ℤ, (((m' + 1) ^ 3 - 1 : ℕ) : ℤ) = 2 * t := by
        rw [hcast, hm_eq]
        exact ⟨4 * (k : ℤ) ^ 3 + 6 * (k : ℤ) ^ 2 + 3 * (k : ℤ), by ring⟩
      rcases heven with ⟨t, ht⟩
      have hmul : 17 * ((m' + 1 : ℕ) : ℤ) ^ 3 * (((m' + 1) ^ 3 - 1 : ℕ) : ℤ) =
          2 * (17 * ((m' + 1 : ℕ) : ℤ) ^ 3 * t) := by
        rw [ht]; ring
      rw [hmul]
      omega

theorem two_mul_sixthOrderMaxLag_symm_nat (m : ℕ) :
    2 * (sixthOrderMaxLag (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ)).toNat =
      17 * m ^ 3 * (m ^ 3 - 1) := by
  have hcast := sixthOrderMaxLag_toNat_cast m
  have heq := two_mul_sixthOrderMaxLag_symm m
  zify
  rw [hcast, heq]

theorem sixthBlockHalfLag_ge {r m : ℕ} (hr : 1 ≤ r) :
    (17 * m ^ 3 * (m ^ 3 - 1)) ^ r ≤ 2 * sixthBlockHalfLag r m := by
  induction r with
  | zero => omega
  | succ r' ih =>
    cases r' with
    | zero =>
      rw [pow_one, sixthBlockHalfLag_one, two_mul_sixthOrderMaxLag_symm_nat]
    | succ r'' =>
      have hih := ih (by omega)
      rw [sixthBlockHalfLag_succ_succ, two_mul_layer_halfLag,
        two_mul_sixthOrderMaxLag_symm_nat, pow_succ']
      exact Nat.mul_le_mul_left _ (le_trans hih (Nat.le_add_right _ _))

private lemma zero_mem_sixthOrderShiftedArray_symm (m : ℕ) :
    (0 : ℤ) ∈ sixthOrderShiftedArray m m m m m m (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ) := by
  rw [sixthOrderShiftedArray_def, sixthOrderSubarray₁₁_def]
  refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_scaleInt_iff.mpr
    ⟨0, mem_shiftedNestedSubarray₁_iff.mpr ⟨0, Nat.zero_le m, by simp⟩, by ring⟩)))))

private lemma sixthOrderShiftedArray_symm_abs_le {m : ℕ} (hm : 2 ≤ m) {x : ℤ}
    (hx : x ∈ sixthOrderShiftedArray m m m m m m (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ)) :
    |x| ≤ sixthOrderMaxLag (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ) := by
  set M₁ : ℤ := (m : ℤ) ^ 3
  set M₂ : ℤ := ((m ^ 3 - 1 : ℕ) : ℤ)
  have hm3 : 8 ≤ m ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hm 3)
  have hM₂ : M₂ = M₁ - 1 := by
    dsimp [M₁, M₂]; rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
  have hM₁8 : (8 : ℤ) ≤ M₁ := by dsimp [M₁]; exact_mod_cast hm3
  have hM₂7 : (7 : ℤ) ≤ M₂ := by omega
  have hmZ : (2 : ℤ) ≤ (m : ℤ) := Nat.cast_le.mpr hm
  have hm2 : (m : ℤ) * (m : ℤ) ≤ M₁ := by
    dsimp [M₁]; rw [show (m : ℤ) ^ 3 = (m : ℤ) * (m : ℤ) * (m : ℤ) by ring]; nlinarith
  have hm1 : (m : ℤ) ≤ M₁ := by nlinarith
  have h2m : 2 * (m : ℤ) ≤ M₁ := by nlinarith
  have hM₁_2M₂ : M₁ ≤ 2 * M₂ := by omega
  have htwo : 2 * sixthOrderMaxLag M₁ M₂ = 17 * M₁ * M₂ := two_mul_sixthOrderMaxLag_symm m
  have h2x : -(17 * M₁ * M₂) ≤ 2 * x ∧ 2 * x ≤ 17 * M₁ * M₂ := by
    rw [sixthOrderShiftedArray_def, sixthOrderSubarray₁₁_def, sixthOrderSubarray₁₂_def,
      sixthOrderSubarray₁₃_def, sixthOrderSubarray₂₁_def, sixthOrderSubarray₂₂_def,
      sixthOrderSubarray₂₃_def] at hx
    simp only [Set.mem_union, mem_scaleInt_iff, mem_shiftedNestedSubarray₁_iff,
      mem_shiftedNestedSubarray₂_iff] at hx
    rcases hx with (((((⟨_, ⟨n₁, hn₁, rfl⟩, rfl⟩ | ⟨_, ⟨n₂, hn₂, rfl⟩, rfl⟩) |
        ⟨_, ⟨n₃, hn₃, rfl⟩, rfl⟩) | ⟨_, ⟨n₄, hn₄, rfl⟩, rfl⟩) |
        ⟨_, ⟨n₅, hn₅, rfl⟩, rfl⟩) | ⟨_, ⟨n₆, hn₆, rfl⟩, rfl⟩)
    · have hle : (n₁ : ℤ) * ((m * m : ℕ) : ℤ) ≤ M₁ := by
        have hn₁Z : (n₁ : ℤ) ≤ (m : ℤ) := Nat.cast_le.mpr hn₁
        have hm0 : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
        push_cast
        calc (n₁ : ℤ) * ((m : ℤ) * (m : ℤ))
            ≤ (m : ℤ) * ((m : ℤ) * (m : ℤ)) :=
              mul_le_mul_of_nonneg_right hn₁Z (mul_nonneg hm0 hm0)
          _ = M₁ := by dsimp [M₁]; ring
      have hnn : 0 ≤ (n₁ : ℤ) * ((m * m : ℕ) : ℤ) := by positivity
      constructor <;> nlinarith
    · have hle : (n₂ : ℤ) * (m : ℤ) ≤ M₁ := by
        have hn₂Z : (n₂ : ℤ) ≤ (m : ℤ) := Nat.cast_le.mpr hn₂
        exact le_trans (mul_le_mul_of_nonneg_right hn₂Z (Nat.cast_nonneg m)) hm2
      have hnn : 0 ≤ (n₂ : ℤ) * (m : ℤ) := by positivity
      constructor <;> nlinarith
    · have hle : (n₃ : ℤ) ≤ (m : ℤ) := Nat.cast_le.mpr hn₃
      have hnn : 0 ≤ (n₃ : ℤ) := Nat.cast_nonneg n₃
      have hdiv : 2 * ((3 * M₂) / 2) ≤ 3 * M₂ := by omega
      have hdiv0 : 0 ≤ (3 * M₂) / 2 := by omega
      constructor <;> nlinarith
    · have hle : (n₄ : ℤ) * ((m * m : ℕ) : ℤ) ≤ M₁ := by
        have hn₄Z : (n₄ : ℤ) ≤ (m : ℤ) := Nat.cast_le.mpr hn₄
        have hm0 : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
        push_cast
        calc (n₄ : ℤ) * ((m : ℤ) * (m : ℤ))
            ≤ (m : ℤ) * ((m : ℤ) * (m : ℤ)) :=
              mul_le_mul_of_nonneg_right hn₄Z (mul_nonneg hm0 hm0)
          _ = M₁ := by dsimp [M₁]; ring
      have hnn : 0 ≤ (n₄ : ℤ) * ((m * m : ℕ) : ℤ) := by positivity
      have hdiv_lo : 5 * M₁ - 1 ≤ 2 * ((5 * M₁) / 2) := by omega
      have hdiv_hi : 2 * ((5 * M₁) / 2) ≤ 5 * M₁ := by omega
      have hbd : -(5 * M₁) ≤ 2 * ((n₄ : ℤ) * ((m * m : ℕ) : ℤ) - (5 * M₁) / 2) ∧
          2 * ((n₄ : ℤ) * ((m * m : ℕ) : ℤ) - (5 * M₁) / 2) ≤ 2 * M₁ := by
        constructor <;> omega
      constructor <;> nlinarith
    · have hle : (n₅ : ℤ) * (m : ℤ) ≤ M₁ := by
        have hn₅Z : (n₅ : ℤ) ≤ (m : ℤ) := Nat.cast_le.mpr hn₅
        exact le_trans (mul_le_mul_of_nonneg_right hn₅Z (Nat.cast_nonneg m)) hm2
      have hnn : 0 ≤ (n₅ : ℤ) * (m : ℤ) := by positivity
      have hdiv_lo : 7 * M₁ - 1 ≤ 2 * ((7 * M₁) / 2) := by omega
      have hdiv_hi : 2 * ((7 * M₁) / 2) ≤ 7 * M₁ := by omega
      have hbd : -(7 * M₁) ≤ 2 * ((n₅ : ℤ) * (m : ℤ) - (7 * M₁) / 2) ∧
          2 * ((n₅ : ℤ) * (m : ℤ) - (7 * M₁) / 2) ≤ 2 * M₁ := by
        constructor <;> omega
      constructor <;> nlinarith
    · have hle : (n₆ : ℤ) ≤ M₁ := le_trans (Nat.cast_le.mpr hn₆) hm1
      have hnn : 0 ≤ (n₆ : ℤ) := Nat.cast_nonneg n₆
      constructor <;> nlinarith
  rw [abs_le]
  omega

private lemma sixthOrderShiftedArray_subset_sixthBlockChain {r m : ℕ} (hr : 1 ≤ r) :
    sixthOrderShiftedArray m m m m m m (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ) ⊆
      sixthBlockChain r m := by
  cases r with
  | zero => omega
  | succ r' =>
    cases r' with
    | zero => exact Set.Subset.rfl
    | succ r'' =>
      intro x hx
      rw [sixthBlockChain_succ_succ, mem_layerArray_iff]
      exact Or.inl hx

/-- Zero belongs to `sixthBlockChain r m` for all `r, m : ℕ`. -/
theorem zero_mem_sixthBlockChain (r m : ℕ) : (0 : ℤ) ∈ sixthBlockChain r m := by
  cases r with
  | zero => simp [sixthBlockChain_zero]
  | succ r' =>
    exact sixthOrderShiftedArray_subset_sixthBlockChain (by omega)
      (zero_mem_sixthOrderShiftedArray_symm m)

/-- Every sensor position in `sixthBlockChain r m` lies within `[-sixthBlockHalfLag r m,
sixthBlockHalfLag r m]` when `m ≥ 2`. -/
theorem sixthBlockChain_abs_le {r m : ℕ} (hm : 2 ≤ m) {x : ℤ} (hx : x ∈ sixthBlockChain r m) :
    |x| ≤ (sixthBlockHalfLag r m : ℤ) := by
  induction r generalizing x with
  | zero =>
    rw [sixthBlockChain_zero, Set.mem_singleton_iff] at hx
    subst hx
    simp
  | succ r' ih =>
    cases r' with
    | zero =>
      rw [sixthBlockChain_one] at hx
      rw [sixthBlockHalfLag_one, sixthOrderMaxLag_toNat_cast]
      exact sixthOrderShiftedArray_symm_abs_le hm hx
    | succ r'' =>
      rw [sixthBlockChain_succ_succ, mem_layerArray_iff] at hx
      rw [sixthBlockHalfLag_succ_succ]
      have hcast := sixthOrderMaxLag_toNat_cast m
      push_cast
      rw [hcast]
      set μ₁ : ℤ := sixthOrderMaxLag (m ^ 3 : ℤ) ((m ^ 3 - 1 : ℕ) : ℤ)
      have hμ₁0 : 0 ≤ μ₁ := sixthOrderMaxLag_symm_nonneg m
      rcases hx with hx₁ | ⟨β, hβ, rfl⟩
      · have hle := sixthOrderShiftedArray_symm_abs_le hm hx₁
        have hhl : (0 : ℤ) ≤ (sixthBlockHalfLag (r'' + 1) m : ℤ) := Nat.cast_nonneg _
        nlinarith
      · have hih := ih hβ
        rw [abs_mul, abs_of_nonneg (by omega : 0 ≤ 2 * μ₁)]
        nlinarith

/-- For `1 ≤ r` and `2 ≤ m`, `m ^ 3 - 1 ≤ sixthBlockHalfLag r m`. -/
theorem sub_one_le_sixthBlockHalfLag {r m : ℕ} (hr : 1 ≤ r) (hm : 2 ≤ m) :
    m ^ 3 - 1 ≤ sixthBlockHalfLag r m := by
  have hm3 : 8 ≤ m ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hm 3)
  have hge := sixthBlockHalfLag_ge (m := m) hr
  have hpow : (17 * m ^ 3) ^ 1 ≤ (17 * m ^ 3) ^ r := Nat.pow_le_pow_right (by omega) hr
  have hpow2 : (m ^ 3 - 1) ^ 1 ≤ (m ^ 3 - 1) ^ r := Nat.pow_le_pow_right (by omega) hr
  have hmul : 17 * m ^ 3 * (m ^ 3 - 1) ≤ (17 * m ^ 3 * (m ^ 3 - 1)) ^ r := by
    rw [mul_pow]
    calc
      17 * m ^ 3 * (m ^ 3 - 1) = (17 * m ^ 3) ^ 1 * (m ^ 3 - 1) ^ 1 := by ring
      _ ≤ (17 * m ^ 3) ^ r * (m ^ 3 - 1) ^ r := Nat.mul_le_mul hpow hpow2
  have h2 : 2 * (m ^ 3 - 1) ≤ 17 * m ^ 3 * (m ^ 3 - 1) := by nlinarith
  omega

/-- The `r`-block sixth-order chain satisfies sharp minimal spacing `m ^ 3 - 1` for all
`1 ≤ r, 2 ≤ m`. -/
theorem sixthBlockChain_hasMinSpacing {r m : ℕ} (hr : 1 ≤ r) (hm : 2 ≤ m) :
    HasMinSpacing (sixthBlockChain r m) (m ^ 3 - 1) := by
  induction r with
  | zero => omega
  | succ r' ih =>
    cases r' with
    | zero =>
      rw [sixthBlockChain_one]
      exact sixthOrderShiftedArray_symm_hasMinSpacing hm
    | succ r'' =>
      rw [sixthBlockChain_succ_succ, ← sixthOrderMaxLag_toNat_cast m]
      refine hasMinSpacing_layerArray (S₂ := sixthBlockChain (r'' + 1) m) ?_
        (zero_mem_sixthOrderShiftedArray_symm m) (sixthOrderShiftedArray_symm_hasMinSpacing hm)
        fun x hx ↦ ?_
      · have h1 := sub_one_le_sixthBlockHalfLag (r := 1) (by omega) hm
        rwa [sixthBlockHalfLag_one] at h1
      · rw [sixthOrderMaxLag_toNat_cast]
        exact sixthOrderShiftedArray_symm_abs_le hm hx

/-- Minimal spacing `m ^ 3 - 1` is sharp for `sixthBlockChain r m` (`1 ≤ r, 2 ≤ m`). -/
theorem sixthBlockChain_spacing_sharp {r m : ℕ} (hr : 1 ≤ r) (hm : 2 ≤ m) :
    ¬ HasMinSpacing (sixthBlockChain r m) (m ^ 3) := by
  intro hsp
  apply sixthOrderShiftedArray_symm_spacing_sharp hm
  rw [hasMinSpacing_iff] at hsp ⊢
  intro x hx y hy hxy
  exact hsp x (sixthOrderShiftedArray_subset_sixthBlockChain hr hx) y
    (sixthOrderShiftedArray_subset_sixthBlockChain hr hy) hxy

/-- Recursive $2q$-th-order layered array construction (`Coprime.tex:809-811`): decomposes `q`
modulo `3` into a sixth-order block chain (`q = 3r`), a sixth-order block chain layered with a
nested block (`q = 3r + 1`), or a sixth-order block chain layered with a symmetric fourth-order
block (`q = 3r + 2`), keeping `sixthBlockChain (q / 3) m` as the unscaled inner layer for `q ≥ 3`
so minimal spacing `m ^ 3 - 1` holds across all residues `q % 3`. -/
def higherOrderLayeredArray (q m : ℕ) : Set ℤ :=
  if q = 0 then {0}
  else if q % 3 = 0 then sixthBlockChain (q / 3) m
  else if q % 3 = 1 then
    if q / 3 = 0 then nestedArray m
    else layerArray (sixthBlockHalfLag (q / 3) m : ℤ) (sixthBlockChain (q / 3) m) (nestedArray m)
  else
    if q / 3 = 0 then fourthOrderShiftedArray m m m m (m ^ 2 : ℤ) ((m ^ 2 - 1 : ℕ) : ℤ)
    else layerArray (sixthBlockHalfLag (q / 3) m : ℤ) (sixthBlockChain (q / 3) m)
      (fourthOrderShiftedArray m m m m (m ^ 2 : ℤ) ((m ^ 2 - 1 : ℕ) : ℤ))

/-- Finite sensor set realizing `higherOrderLayeredArray q m`. -/
def higherOrderLayeredFinset (q m : ℕ) : Finset ℤ :=
  if q = 0 then {0}
  else if q % 3 = 0 then sixthBlockFinset (q / 3) m
  else if q % 3 = 1 then
    if q / 3 = 0 then nestedArrayFinset m
    else sixthBlockFinset (q / 3) m ∪
      (nestedArrayFinset m).image (fun z : ℤ ↦ 2 * (sixthBlockHalfLag (q / 3) m : ℤ) * z)
  else
    if q / 3 = 0 then fourthOrderShiftedArrayFinset m m m m (m ^ 2 : ℤ) ((m ^ 2 - 1 : ℕ) : ℤ)
    else sixthBlockFinset (q / 3) m ∪
      (fourthOrderShiftedArrayFinset m m m m (m ^ 2 : ℤ) ((m ^ 2 - 1 : ℕ) : ℤ)).image
        (fun z : ℤ ↦ 2 * (sixthBlockHalfLag (q / 3) m : ℤ) * z)

/-- Guaranteed consecutive lag half-width of `higherOrderLayeredArray q m`. -/
def higherOrderHalfLag (q m : ℕ) : ℕ :=
  if q = 0 then 0
  else if q % 3 = 0 then sixthBlockHalfLag (q / 3) m
  else if q % 3 = 1 then
    if q / 3 = 0 then m ^ 2
    else 2 * sixthBlockHalfLag (q / 3) m * m ^ 2 + sixthBlockHalfLag (q / 3) m
  else
    let μ₄ := (fourthOrderMaxLag (m ^ 2 : ℤ) ((m ^ 2 - 1 : ℕ) : ℤ)).toNat
    if q / 3 = 0 then μ₄
    else 2 * sixthBlockHalfLag (q / 3) m * μ₄ + sixthBlockHalfLag (q / 3) m

theorem higherOrderLayeredArray_def (q m : ℕ) :
    higherOrderLayeredArray q m =
      if q = 0 then {0}
      else if q % 3 = 0 then sixthBlockChain (q / 3) m
      else if q % 3 = 1 then
        if q / 3 = 0 then nestedArray m
        else layerArray (sixthBlockHalfLag (q / 3) m : ℤ)
          (sixthBlockChain (q / 3) m) (nestedArray m)
      else
        if q / 3 = 0 then fourthOrderShiftedArray m m m m (m ^ 2 : ℤ) ((m ^ 2 - 1 : ℕ) : ℤ)
        else layerArray (sixthBlockHalfLag (q / 3) m : ℤ) (sixthBlockChain (q / 3) m)
          (fourthOrderShiftedArray m m m m (m ^ 2 : ℤ) ((m ^ 2 - 1 : ℕ) : ℤ)) := by
  rfl

theorem higherOrderLayeredFinset_def (q m : ℕ) :
    higherOrderLayeredFinset q m =
      if q = 0 then {0}
      else if q % 3 = 0 then sixthBlockFinset (q / 3) m
      else if q % 3 = 1 then
        if q / 3 = 0 then nestedArrayFinset m
        else sixthBlockFinset (q / 3) m ∪
          (nestedArrayFinset m).image (fun z : ℤ ↦ 2 * (sixthBlockHalfLag (q / 3) m : ℤ) * z)
      else
        if q / 3 = 0 then fourthOrderShiftedArrayFinset m m m m (m ^ 2 : ℤ) ((m ^ 2 - 1 : ℕ) : ℤ)
        else sixthBlockFinset (q / 3) m ∪
          (fourthOrderShiftedArrayFinset m m m m (m ^ 2 : ℤ) ((m ^ 2 - 1 : ℕ) : ℤ)).image
            (fun z : ℤ ↦ 2 * (sixthBlockHalfLag (q / 3) m : ℤ) * z) := by
  rfl

theorem higherOrderHalfLag_def (q m : ℕ) :
    higherOrderHalfLag q m =
      if q = 0 then 0
      else if q % 3 = 0 then sixthBlockHalfLag (q / 3) m
      else if q % 3 = 1 then
        if q / 3 = 0 then m ^ 2
        else 2 * sixthBlockHalfLag (q / 3) m * m ^ 2 + sixthBlockHalfLag (q / 3) m
      else
        let μ₄ := (fourthOrderMaxLag (m ^ 2 : ℤ) ((m ^ 2 - 1 : ℕ) : ℤ)).toNat
        if q / 3 = 0 then μ₄
        else 2 * sixthBlockHalfLag (q / 3) m * μ₄ + sixthBlockHalfLag (q / 3) m := by
  rfl

theorem higherOrderLayeredArray_mod0 {q m : ℕ} (hq : q ≠ 0) (hm : q % 3 = 0) :
    higherOrderLayeredArray q m = sixthBlockChain (q / 3) m := by
  simp [higherOrderLayeredArray, hq, hm]

theorem higherOrderLayeredArray_one (m : ℕ) :
    higherOrderLayeredArray 1 m = nestedArray m := by
  simp [higherOrderLayeredArray]

theorem higherOrderLayeredArray_mod1 {q m : ℕ} (hm : q % 3 = 1) (hr : q / 3 ≠ 0) :
    higherOrderLayeredArray q m =
      layerArray (sixthBlockHalfLag (q / 3) m : ℤ)
        (sixthBlockChain (q / 3) m) (nestedArray m) := by
  have hq : q ≠ 0 := by omega
  simp [higherOrderLayeredArray, hq, hm, hr]

theorem higherOrderLayeredArray_two (m : ℕ) :
    higherOrderLayeredArray 2 m =
      fourthOrderShiftedArray m m m m (m ^ 2 : ℤ) ((m ^ 2 - 1 : ℕ) : ℤ) := by
  simp [higherOrderLayeredArray]

theorem higherOrderLayeredArray_mod2 {q m : ℕ} (hm : q % 3 = 2) (hr : q / 3 ≠ 0) :
    higherOrderLayeredArray q m =
      layerArray (sixthBlockHalfLag (q / 3) m : ℤ) (sixthBlockChain (q / 3) m)
        (fourthOrderShiftedArray m m m m (m ^ 2 : ℤ) ((m ^ 2 - 1 : ℕ) : ℤ)) := by
  have hq : q ≠ 0 := by omega
  have hm0 : q % 3 ≠ 0 := by omega
  have hm1 : q % 3 ≠ 1 := by omega
  simp [higherOrderLayeredArray, hq, hm0, hm1, hr]

theorem higherOrderLayeredFinset_mod0 {q m : ℕ} (hq : q ≠ 0) (hm : q % 3 = 0) :
    higherOrderLayeredFinset q m = sixthBlockFinset (q / 3) m := by
  simp [higherOrderLayeredFinset, hq, hm]

theorem higherOrderLayeredFinset_one (m : ℕ) :
    higherOrderLayeredFinset 1 m = nestedArrayFinset m := by
  simp [higherOrderLayeredFinset]

theorem higherOrderLayeredFinset_mod1 {q m : ℕ} (hm : q % 3 = 1) (hr : q / 3 ≠ 0) :
    higherOrderLayeredFinset q m =
      sixthBlockFinset (q / 3) m ∪
        (nestedArrayFinset m).image (fun z : ℤ ↦ 2 * (sixthBlockHalfLag (q / 3) m : ℤ) * z) := by
  have hq : q ≠ 0 := by omega
  simp [higherOrderLayeredFinset, hq, hm, hr]

theorem higherOrderLayeredFinset_two (m : ℕ) :
    higherOrderLayeredFinset 2 m =
      fourthOrderShiftedArrayFinset m m m m (m ^ 2 : ℤ) ((m ^ 2 - 1 : ℕ) : ℤ) := by
  simp [higherOrderLayeredFinset]

theorem higherOrderLayeredFinset_mod2 {q m : ℕ} (hm : q % 3 = 2) (hr : q / 3 ≠ 0) :
    higherOrderLayeredFinset q m =
      sixthBlockFinset (q / 3) m ∪
        (fourthOrderShiftedArrayFinset m m m m (m ^ 2 : ℤ) ((m ^ 2 - 1 : ℕ) : ℤ)).image
          (fun z : ℤ ↦ 2 * (sixthBlockHalfLag (q / 3) m : ℤ) * z) := by
  have hq : q ≠ 0 := by omega
  have hm0 : q % 3 ≠ 0 := by omega
  have hm1 : q % 3 ≠ 1 := by omega
  simp [higherOrderLayeredFinset, hq, hm0, hm1, hr]

theorem higherOrderHalfLag_mod0 {q m : ℕ} (hq : q ≠ 0) (hm : q % 3 = 0) :
    higherOrderHalfLag q m = sixthBlockHalfLag (q / 3) m := by
  simp [higherOrderHalfLag, hq, hm]

theorem higherOrderHalfLag_one (m : ℕ) :
    higherOrderHalfLag 1 m = m ^ 2 := by
  simp [higherOrderHalfLag]

theorem higherOrderHalfLag_mod1 {q m : ℕ} (hm : q % 3 = 1) (hr : q / 3 ≠ 0) :
    higherOrderHalfLag q m =
      2 * sixthBlockHalfLag (q / 3) m * m ^ 2 + sixthBlockHalfLag (q / 3) m := by
  have hq : q ≠ 0 := by omega
  simp [higherOrderHalfLag, hq, hm, hr]

theorem higherOrderHalfLag_two (m : ℕ) :
    higherOrderHalfLag 2 m = (fourthOrderMaxLag (m ^ 2 : ℤ) ((m ^ 2 - 1 : ℕ) : ℤ)).toNat := by
  simp [higherOrderHalfLag]

theorem higherOrderHalfLag_mod2 {q m : ℕ} (hm : q % 3 = 2) (hr : q / 3 ≠ 0) :
    higherOrderHalfLag q m =
      2 * sixthBlockHalfLag (q / 3) m *
          (fourthOrderMaxLag (m ^ 2 : ℤ) ((m ^ 2 - 1 : ℕ) : ℤ)).toNat +
        sixthBlockHalfLag (q / 3) m := by
  have hq : q ≠ 0 := by omega
  have hm0 : q % 3 ≠ 0 := by omega
  have hm1 : q % 3 ≠ 1 := by omega
  simp [higherOrderHalfLag, hq, hm0, hm1, hr]

/-- Coercing `higherOrderLayeredFinset q m` to `Set ℤ` yields `higherOrderLayeredArray q m`. -/
@[simp]
theorem coe_higherOrderLayeredFinset (q m : ℕ) :
    (higherOrderLayeredFinset q m : Set ℤ) = higherOrderLayeredArray q m := by
  by_cases hq0 : q = 0
  · subst hq0
    simp [higherOrderLayeredFinset, higherOrderLayeredArray]
  have hmod : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hmod with hm0 | hm1 | hm2
  · rw [higherOrderLayeredFinset_mod0 hq0 hm0, higherOrderLayeredArray_mod0 hq0 hm0]
    exact coe_sixthBlockFinset (q / 3) m
  · by_cases hdiv0 : q / 3 = 0
    · have hq1 : q = 1 := by omega
      subst hq1
      rw [higherOrderLayeredFinset_one, higherOrderLayeredArray_one]
      exact coe_nestedArrayFinset m
    · rw [higherOrderLayeredFinset_mod1 hm1 hdiv0, higherOrderLayeredArray_mod1 hm1 hdiv0]
      exact coe_layerFinset (sixthBlockHalfLag (q / 3) m : ℤ) _ _ _ _
        (coe_sixthBlockFinset (q / 3) m) (coe_nestedArrayFinset m)
  · by_cases hdiv0 : q / 3 = 0
    · have hq2 : q = 2 := by omega
      subst hq2
      rw [higherOrderLayeredFinset_two, higherOrderLayeredArray_two]
      exact coe_fourthOrderShiftedArrayFinset m m m m _ _
    · rw [higherOrderLayeredFinset_mod2 hm2 hdiv0, higherOrderLayeredArray_mod2 hm2 hdiv0]
      exact coe_layerFinset (sixthBlockHalfLag (q / 3) m : ℤ) _ _ _ _
        (coe_sixthBlockFinset (q / 3) m) (coe_fourthOrderShiftedArrayFinset m m m m _ _)

/-- Sensor count upper bound `(higherOrderLayeredFinset q m).card ≤ 2 * q * (m + 1)` for `q ≥ 1`. -/
theorem card_higherOrderLayeredFinset_le {q m : ℕ} (hq : 1 ≤ q) :
    (higherOrderLayeredFinset q m).card ≤ 2 * q * (m + 1) := by
  have hq0 : q ≠ 0 := by omega
  have hmod : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hmod with hm0 | hm1 | hm2
  · rw [higherOrderLayeredFinset_mod0 hq0 hm0]
    have hqdiv : 1 ≤ q / 3 := by omega
    have hs := card_sixthBlockFinset_le (q / 3) m hqdiv
    have hdiv_eq : 3 * (q / 3) = q := by omega
    calc
      (sixthBlockFinset (q / 3) m).card ≤ 6 * (q / 3) * (m + 1) := hs
      _ = 2 * (3 * (q / 3)) * (m + 1) := by ring
      _ = 2 * q * (m + 1) := by rw [hdiv_eq]
  · by_cases hdiv0 : q / 3 = 0
    · have hq1 : q = 1 := by omega
      subst hq1
      rw [higherOrderLayeredFinset_one]
      simpa using card_nestedArrayFinset_le m
    · rw [higherOrderLayeredFinset_mod1 hm1 hdiv0]
      have hqdiv : 1 ≤ q / 3 := Nat.pos_of_ne_zero hdiv0
      have hl := card_layerFinset_le (sixthBlockHalfLag (q / 3) m : ℤ)
        (sixthBlockFinset (q / 3) m) (nestedArrayFinset m)
      have hn := card_nestedArrayFinset_le m
      have hs := card_sixthBlockFinset_le (q / 3) m hqdiv
      have hq_eq : 3 * (q / 3) + 1 = q := by omega
      calc
        (sixthBlockFinset (q / 3) m ∪
            (nestedArrayFinset m).image
              (fun z : ℤ ↦ 2 * (sixthBlockHalfLag (q / 3) m : ℤ) * z)).card
          ≤ (sixthBlockFinset (q / 3) m).card + (nestedArrayFinset m).card := hl
        _ ≤ 6 * (q / 3) * (m + 1) + 2 * (m + 1) := Nat.add_le_add hs hn
        _ = 2 * (3 * (q / 3) + 1) * (m + 1) := by ring
        _ = 2 * q * (m + 1) := by rw [hq_eq]
  · by_cases hdiv0 : q / 3 = 0
    · have hq2 : q = 2 := by omega
      subst hq2
      rw [higherOrderLayeredFinset_two]
      have hf := card_fourthOrderShiftedArrayFinset_symm_le m
      calc
        (fourthOrderShiftedArrayFinset m m m m (m ^ 2 : ℤ) ((m ^ 2 - 1 : ℕ) : ℤ)).card
          ≤ 4 * (m + 1) := hf
        _ = 2 * 2 * (m + 1) := by ring
    · rw [higherOrderLayeredFinset_mod2 hm2 hdiv0]
      have hqdiv : 1 ≤ q / 3 := Nat.pos_of_ne_zero hdiv0
      have hl := card_layerFinset_le (sixthBlockHalfLag (q / 3) m : ℤ)
        (sixthBlockFinset (q / 3) m)
        (fourthOrderShiftedArrayFinset m m m m (m ^ 2 : ℤ) ((m ^ 2 - 1 : ℕ) : ℤ))
      have hf := card_fourthOrderShiftedArrayFinset_symm_le m
      have hs := card_sixthBlockFinset_le (q / 3) m hqdiv
      have hq_eq : 3 * (q / 3) + 2 = q := by omega
      calc
        (sixthBlockFinset (q / 3) m ∪
            (fourthOrderShiftedArrayFinset m m m m (m ^ 2 : ℤ) ((m ^ 2 - 1 : ℕ) : ℤ)).image
              (fun z : ℤ ↦ 2 * (sixthBlockHalfLag (q / 3) m : ℤ) * z)).card
          ≤ (sixthBlockFinset (q / 3) m).card +
              (fourthOrderShiftedArrayFinset m m m m (m ^ 2 : ℤ) ((m ^ 2 - 1 : ℕ) : ℤ)).card := hl
        _ ≤ 6 * (q / 3) * (m + 1) + 4 * (m + 1) := Nat.add_le_add hs hf
        _ = 2 * (3 * (q / 3) + 2) * (m + 1) := by ring
        _ = 2 * q * (m + 1) := by rw [hq_eq]

/-- Consecutive lag coverage for the recursive $2q$-th-order layered array `higherOrderLayeredArray`
(`Coprime.tex:809-811`): for all `q ≥ 1, m ≥ 2`, `symDiffSet q (higherOrderLayeredArray q m)`
covers `[-higherOrderHalfLag q m, higherOrderHalfLag q m]`. -/
theorem higherOrderLayeredArray_covers {q m : ℕ} (hq : 1 ≤ q) (hm : 2 ≤ m) :
    ∀ μ : ℤ, -(higherOrderHalfLag q m : ℤ) ≤ μ → μ ≤ (higherOrderHalfLag q m : ℤ) →
      μ ∈ symDiffSet q (higherOrderLayeredArray q m) := by
  have hq0 : q ≠ 0 := by omega
  intro μ hlo hhi
  have hmod : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hmod with hm0 | hm1 | hm2
  · rw [higherOrderLayeredArray_mod0 hq0 hm0]
    rw [higherOrderHalfLag_mod0 hq0 hm0] at hlo hhi
    have hqdiv : 1 ≤ q / 3 := by omega
    have hq_eq : 3 * (q / 3) = q := by omega
    have hcov := sixthBlockChain_covers hqdiv hm μ hlo hhi
    rwa [hq_eq] at hcov
  · by_cases hdiv0 : q / 3 = 0
    · have hq1 : q = 1 := by omega
      subst hq1
      rw [higherOrderLayeredArray_one]
      rw [higherOrderHalfLag_one] at hlo hhi
      push_cast at hlo hhi
      exact nestedArray_covers m μ hlo hhi
    · rw [higherOrderLayeredArray_mod1 hm1 hdiv0]
      rw [higherOrderHalfLag_mod1 hm1 hdiv0] at hlo hhi
      have hqdiv : 1 ≤ q / 3 := Nat.pos_of_ne_zero hdiv0
      have hq_eq : 3 * (q / 3) + 1 = q := by omega
      have hlayer := layerArray_symDiffSet_covers
        (q₁ := 3 * (q / 3)) (q₂ := 1)
        (μ₁ := sixthBlockHalfLag (q / 3) m) (μ₂ := m ^ 2)
        (S₁ := sixthBlockChain (q / 3) m) (S₂ := nestedArray m)
        (sixthBlockChain_covers hqdiv hm) (nestedArray_covers m) μ
      rw [hq_eq] at hlayer
      push_cast at hlo hhi hlayer ⊢
      exact hlayer hlo hhi
  · by_cases hdiv0 : q / 3 = 0
    · have hq2 : q = 2 := by omega
      subst hq2
      rw [higherOrderLayeredArray_two]
      rw [higherOrderHalfLag_two, fourthOrderMaxLag_toNat_cast] at hlo hhi
      exact_mod_cast fourthOrderShiftedArray_symm_covers hm μ hlo hhi
    · rw [higherOrderLayeredArray_mod2 hm2 hdiv0]
      rw [higherOrderHalfLag_mod2 hm2 hdiv0] at hlo hhi
      have hqdiv : 1 ≤ q / 3 := Nat.pos_of_ne_zero hdiv0
      have hq_eq : 3 * (q / 3) + 2 = q := by omega
      have hlayer := layerArray_symDiffSet_covers
        (q₁ := 3 * (q / 3)) (q₂ := 2)
        (μ₁ := sixthBlockHalfLag (q / 3) m)
        (μ₂ := (fourthOrderMaxLag (m ^ 2 : ℤ) ((m ^ 2 - 1 : ℕ) : ℤ)).toNat)
        (S₁ := sixthBlockChain (q / 3) m)
        (S₂ := fourthOrderShiftedArray m m m m (m ^ 2 : ℤ) ((m ^ 2 - 1 : ℕ) : ℤ))
        (sixthBlockChain_covers hqdiv hm)
        (fun r hr1 hr2 ↦ by
          rw [fourthOrderMaxLag_toNat_cast] at hr1 hr2
          exact_mod_cast fourthOrderShiftedArray_symm_covers hm r hr1 hr2) μ
      rw [hq_eq] at hlayer
      push_cast at hlo hhi hlayer ⊢
      exact hlayer hlo hhi

/-- Physical-unit (`d : ℝ`) version of `higherOrderLayeredArray_covers`. -/
theorem scaleReal_higherOrderLayeredArray_covers (d : ℝ) {q m : ℕ} (hq : 1 ≤ q) (hm : 2 ≤ m) :
    ∀ μ : ℤ, -(higherOrderHalfLag q m : ℤ) ≤ μ → μ ≤ (higherOrderHalfLag q m : ℤ) →
      (μ : ℝ) * d ∈ symDiffSet q (scaleReal d (higherOrderLayeredArray q m)) := by
  intro μ hlo hhi
  rw [← scaleReal_symDiffSet]
  exact cast_mul_mem_scaleReal (higherOrderLayeredArray_covers hq hm μ hlo hhi)

/-- Minimal sensor spacing `m ^ 3 - 1` holds uniformly across all `q ≥ 3` and `m ≥ 2`
(`Coprime.tex:133`, `O((N / 2q)^3)`). -/
theorem higherOrderLayeredArray_hasMinSpacing {q m : ℕ} (hq : 3 ≤ q) (hm : 2 ≤ m) :
    HasMinSpacing (higherOrderLayeredArray q m) (m ^ 3 - 1) := by
  have hq0 : q ≠ 0 := by omega
  have hqdiv : 1 ≤ q / 3 := by omega
  have hdiv_ne : q / 3 ≠ 0 := by omega
  have hmod : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hmod with hm0 | hm1 | hm2
  · rw [higherOrderLayeredArray_mod0 hq0 hm0]
    exact sixthBlockChain_hasMinSpacing hqdiv hm
  · rw [higherOrderLayeredArray_mod1 hm1 hdiv_ne]
    exact hasMinSpacing_layerArray (sub_one_le_sixthBlockHalfLag hqdiv hm)
      (zero_mem_sixthBlockChain _ m) (sixthBlockChain_hasMinSpacing hqdiv hm)
      fun _ hx ↦ sixthBlockChain_abs_le hm hx
  · rw [higherOrderLayeredArray_mod2 hm2 hdiv_ne]
    exact hasMinSpacing_layerArray (sub_one_le_sixthBlockHalfLag hqdiv hm)
      (zero_mem_sixthBlockChain _ m) (sixthBlockChain_hasMinSpacing hqdiv hm)
      fun _ hx ↦ sixthBlockChain_abs_le hm hx

/-- Sharpness of minimal sensor spacing `m ^ 3 - 1` for `higherOrderLayeredArray q m` across all
`q ≥ 3, m ≥ 2`. -/
theorem higherOrderLayeredArray_spacing_sharp {q m : ℕ} (hq : 3 ≤ q) (hm : 2 ≤ m) :
    ¬ HasMinSpacing (higherOrderLayeredArray q m) (m ^ 3) := by
  have hq0 : q ≠ 0 := by omega
  have hqdiv : 1 ≤ q / 3 := by omega
  have hdiv_ne : q / 3 ≠ 0 := by omega
  have hsub : sixthBlockChain (q / 3) m ⊆ higherOrderLayeredArray q m := by
    have hmod : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hmod with hm0 | hm1 | hm2
    · rw [higherOrderLayeredArray_mod0 hq0 hm0]
    · rw [higherOrderLayeredArray_mod1 hm1 hdiv_ne]
      exact fun x hx ↦ (mem_layerArray_iff.mpr (Or.inl hx))
    · rw [higherOrderLayeredArray_mod2 hm2 hdiv_ne]
      exact fun x hx ↦ (mem_layerArray_iff.mpr (Or.inl hx))
  intro hsp
  apply sixthBlockChain_spacing_sharp hqdiv hm
  rw [hasMinSpacing_iff] at hsp ⊢
  exact fun x hx y hy hxy ↦ hsp x (hsub hx) y (hsub hy) hxy

private lemma two_mul_fourthOrderMaxLag_symm_ge {m : ℕ} (hm : 2 ≤ m) :
    5 * m ^ 2 * (m ^ 2 - 1) - 2 * (m ^ 2 - 1) ≤
      2 * (fourthOrderMaxLag (m ^ 2 : ℤ) ((m ^ 2 - 1 : ℕ) : ℤ)).toNat := by
  have hm2 : 4 ≤ m ^ 2 := by nlinarith
  have hm_ge : 2 * (m ^ 2 - 1) ≤ 5 * m ^ 2 * (m ^ 2 - 1) := by nlinarith
  have hcast := fourthOrderMaxLag_toNat_cast m
  zify
  rw [Nat.cast_sub hm_ge, hcast, fourthOrderMaxLag_def]
  have hsub : ((m ^ 2 - 1 : ℕ) : ℤ) = (m : ℤ) ^ 2 - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
  push_cast
  rw [hsub]
  set M₁ : ℤ := (m : ℤ) ^ 2
  set M₂ : ℤ := (m : ℤ) ^ 2 - 1
  have hM₂ : 1 ≤ M₂ := by dsimp [M₂]; omega
  split_ifs with heven
  · have hdiv : 5 * M₁ * M₂ - 1 ≤ 2 * ((5 * M₁ * M₂) / 2) := by omega
    linarith
  · have hm_even : Even m := by
      by_contra hnot
      rw [Nat.not_even_iff_odd] at hnot
      rcases hnot with ⟨k, hk⟩
      have hsq : (m : ℤ) ^ 2 = 2 * (2 * (k : ℤ) ^ 2 + 2 * (k : ℤ)) + 1 := by
        have : (m : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
        rw [this]; ring
      have hM₂_even : M₂ % 2 = 0 := by
        change ((m : ℤ) ^ 2 - 1) % 2 = 0
        rw [hsq]; omega
      exact heven hM₂_even
    rcases hm_even with ⟨k, hk⟩
    have hM₁_even : ∃ t : ℤ, M₁ = 2 * t := by
      have h1 : (m : ℤ) = 2 * (k : ℤ) := by rw [hk, Nat.cast_add]; ring
      refine ⟨2 * (k : ℤ) ^ 2, ?_⟩
      dsimp [M₁]; rw [h1]; ring
    rcases hM₁_even with ⟨t, ht⟩
    have hmul : 5 * M₁ * M₂ = 2 * (5 * t * M₂) := by rw [ht]; ring
    have hdiv : (5 * M₁ * M₂) / 2 = 5 * t * M₂ := by rw [hmul]; omega
    linarith

/-- Exponential DoF lower bound for `2q ≡ 0 (mod 6)` (`q = 3 * r`, `r ≥ 1`):
`2 * higherOrderHalfLag (3 * r) m ≥ 17^r * (m^3 * (m^3 - 1))^r` (`Coprime.tex:810`). -/
theorem higherOrder_dof_mod3_zero {r m : ℕ} (hr : 1 ≤ r) :
    17 ^ r * (m ^ 3 * (m ^ 3 - 1)) ^ r ≤ 2 * higherOrderHalfLag (3 * r) m := by
  have hne : 3 * r ≠ 0 := by omega
  have hmod : (3 * r) % 3 = 0 := Nat.mul_mod_right 3 r
  have hdiv : (3 * r) / 3 = r := Nat.mul_div_right r (by decide)
  rw [higherOrderHalfLag_mod0 hne hmod, hdiv, ← mul_pow, ← mul_assoc]
  exact sixthBlockHalfLag_ge hr

/-- Exponential DoF lower bound for `2q ≡ 2 (mod 6)` (`q = 3 * r + 1`):
`2 * higherOrderHalfLag (3 * r + 1) m ≥ (2 * m^2) * (17 * m^3 * (m^3 - 1))^r`
(`Coprime.tex:811`). -/
theorem higherOrder_dof_mod3_one (r m : ℕ) :
    (2 * m ^ 2) * (17 * m ^ 3 * (m ^ 3 - 1)) ^ r ≤ 2 * higherOrderHalfLag (3 * r + 1) m := by
  cases r with
  | zero =>
    simpa using (show 2 * m ^ 2 ≤ 2 * higherOrderHalfLag 1 m by rw [higherOrderHalfLag_one])
  | succ r' =>
    have hmod1 : (3 * (r' + 1) + 1) % 3 = 1 := by omega
    have hdiv : (3 * (r' + 1) + 1) / 3 = r' + 1 := by omega
    rw [higherOrderHalfLag_mod1 hmod1 (by omega), hdiv,
      show 2 * (2 * sixthBlockHalfLag (r' + 1) m * m ^ 2 + sixthBlockHalfLag (r' + 1) m) =
        (2 * m ^ 2 + 1) * (2 * sixthBlockHalfLag (r' + 1) m) by ring]
    exact Nat.mul_le_mul (Nat.le_add_right _ 1) (sixthBlockHalfLag_ge (by omega))

/-- Exponential DoF lower bound for `2q ≡ 4 (mod 6)` (`q = 3 * r + 2`, `m ≥ 2`):
`2 * higherOrderHalfLag (3 * r + 2) m ≥ (5 m^2 (m^2 - 1) - 2 (m^2 - 1)) * (17 m^3 (m^3 - 1))^r`
(`Coprime.tex:811`). -/
theorem higherOrder_dof_mod3_two {r m : ℕ} (hm : 2 ≤ m) :
    (5 * m ^ 2 * (m ^ 2 - 1) - 2 * (m ^ 2 - 1)) * (17 * m ^ 3 * (m ^ 3 - 1)) ^ r ≤
      2 * higherOrderHalfLag (3 * r + 2) m := by
  have h4 := two_mul_fourthOrderMaxLag_symm_ge hm
  cases r with
  | zero =>
    simpa [higherOrderHalfLag_two] using h4
  | succ r' =>
    have hmod2 : (3 * (r' + 1) + 2) % 3 = 2 := by omega
    have hdiv : (3 * (r' + 1) + 2) / 3 = r' + 1 := by omega
    rw [higherOrderHalfLag_mod2 hmod2 (by omega), hdiv,
      show 2 * (2 * sixthBlockHalfLag (r' + 1) m *
          (fourthOrderMaxLag (m ^ 2 : ℤ) ((m ^ 2 - 1 : ℕ) : ℤ)).toNat +
          sixthBlockHalfLag (r' + 1) m) =
        (2 * (fourthOrderMaxLag (m ^ 2 : ℤ) ((m ^ 2 - 1 : ℕ) : ℤ)).toNat + 1) *
          (2 * sixthBlockHalfLag (r' + 1) m) by ring]
    exact Nat.mul_le_mul (h4.trans (Nat.le_add_right _ 1)) (sixthBlockHalfLag_ge (by omega))

/-! ### Table 1 & Section 8.2 Unified Summaries (`Coprime.tex:128-134, 834-895`) -/

/-- Table 1 third-order array summary (`Coprime.tex:130, 410-421`): sensor count
`p₁ + 2 p₂ + p₃ - 2`, minimal spacing `min p₁ (min p₂ p₃)`, and consecutive lag interval
`[-(p₁ p₂ p₃ - 1), p₁ p₂ p₃ - 1]` (`2 p₁ p₂ p₃ - 1` DoF). -/
theorem thirdOrder_table1_summary {p₁ p₂ p₃ : ℕ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃)
    (h12 : Nat.Coprime p₁ p₂) (h23 : Nat.Coprime p₂ p₃) (h13 : Nat.Coprime p₁ p₃) :
    (thirdOrderDiophantineArray p₁ p₂ p₃).card = p₁ + 2 * p₂ + p₃ - 2 ∧
      HasMinSpacing (thirdOrderDiophantineArray p₁ p₂ p₃ : Set ℤ) (min p₁ (min p₂ p₃)) ∧
      (∀ k : ℤ, -(p₁ * p₂ * p₃ : ℤ) + 1 ≤ k → k ≤ (p₁ * p₂ * p₃ : ℤ) - 1 →
        k ∈ thirdOrderDiffSet p₁ p₂ p₃) :=
  ⟨card_thirdOrderDiophantineArray hp₁ hp₂ hp₃ h12 h23 h13,
    thirdOrderDiophantineArray_hasMinSpacing hp₁ hp₂ hp₃,
    thirdOrderDiffSet_covers_Icc hp₁ hp₂ hp₃ h12 h23 h13⟩

/-- Balanced Table 1 Row 3 family (`Coprime.tex:130`): choosing `(p₁, p₂, p₃) = (2m+1, m, 2m-1)`
(`m ≥ 1`) gives a pairwise-coprime third-order array with `N = 6 m - 2` sensors, minimal spacing
`m = (N + 2) / 6` (approx. `N λ / 12` in physical units `d = λ / 2`), and consecutive DoF
`8 m^3 - 2 m - 1` (approx. `N^3 / 27 - 1`). -/
theorem thirdOrder_balanced_table1 {m : ℕ} (hm : 1 ≤ m) :
    Nat.Coprime (2 * m + 1) m ∧ Nat.Coprime m (2 * m - 1) ∧
      Nat.Coprime (2 * m + 1) (2 * m - 1) ∧
      (thirdOrderDiophantineArray (2 * m + 1) m (2 * m - 1)).card = 6 * m - 2 ∧
      HasMinSpacing (thirdOrderDiophantineArray (2 * m + 1) m (2 * m - 1) : Set ℤ) m ∧
      (∀ k : ℤ, -(4 * (m : ℤ) ^ 3 - (m : ℤ) - 1) ≤ k →
        k ≤ 4 * (m : ℤ) ^ 3 - (m : ℤ) - 1 →
        k ∈ thirdOrderDiffSet (2 * m + 1) m (2 * m - 1)) := by
  have h12 : Nat.Coprime (2 * m + 1) m := by
    apply Nat.dvd_one.mp
    have h1 : Nat.gcd (2 * m + 1) m ∣ 2 * m + 1 := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (2 * m + 1) m ∣ m := Nat.gcd_dvd_right _ _
    have h3 : Nat.gcd (2 * m + 1) m ∣ 2 * m := dvd_mul_of_dvd_right h2 2
    have hsub := Nat.dvd_sub h1 h3
    rwa [show (2 * m + 1) - 2 * m = 1 by omega] at hsub
  have h23 : Nat.Coprime m (2 * m - 1) := by
    apply Nat.dvd_one.mp
    have h1 : Nat.gcd m (2 * m - 1) ∣ m := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd m (2 * m - 1) ∣ 2 * m - 1 := Nat.gcd_dvd_right _ _
    have h3 : Nat.gcd m (2 * m - 1) ∣ 2 * m := dvd_mul_of_dvd_right h1 2
    have hsub := Nat.dvd_sub h3 h2
    rwa [show 2 * m - (2 * m - 1) = 1 by omega] at hsub
  have h13 : Nat.Coprime (2 * m + 1) (2 * m - 1) := by
    apply Nat.dvd_one.mp
    set g := Nat.gcd (2 * m + 1) (2 * m - 1)
    have h1 : g ∣ 2 * m + 1 := Nat.gcd_dvd_left _ _
    have h2 : g ∣ 2 * m - 1 := Nat.gcd_dvd_right _ _
    have hg2 : g ∣ 2 := by
      have hsub := Nat.dvd_sub h1 h2
      rwa [show (2 * m + 1) - (2 * m - 1) = 2 by omega] at hsub
    have hle : g ≤ 2 := Nat.le_of_dvd (by decide) hg2
    rcases Nat.eq_zero_or_pos g with hg0 | hgpos
    · simp [hg0] at hg2
    · have hcase : g = 1 ∨ g = 2 := by omega
      rcases hcase with hg1 | hg2'
      · rw [hg1]
      · exfalso; rw [hg2'] at h1; obtain ⟨t, ht⟩ := h1; omega
  obtain ⟨hcard, hsp, hcov⟩ := thirdOrder_table1_summary (by omega : 0 < 2 * m + 1)
    hm (by omega : 0 < 2 * m - 1) h12 h23 h13
  have hcard' : (thirdOrderDiophantineArray (2 * m + 1) m (2 * m - 1)).card = 6 * m - 2 := by
    rw [hcard]; omega
  have hmin' : min (2 * m + 1) (min m (2 * m - 1)) = m := by omega
  have hprod : (2 * (m : ℤ) + 1) * (m : ℤ) * ((2 * m - 1 : ℕ) : ℤ) =
      4 * (m : ℤ) ^ 3 - (m : ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]
    push_cast; ring
  refine ⟨h12, h23, h13, hcard', ?_, fun k hklo hkhi ↦ hcov k ?_ ?_⟩
  · rw [hmin'] at hsp; exact hsp
  · push_cast; rw [hprod]; linarith
  · push_cast; rw [hprod]; linarith

/-- Table 1 & Section 8.2 fourth-order shifted array summary (`Coprime.tex:131, 894`): for `k ≥ 3`,
exact sensor count `4 k + 2`, exact minimal spacing `k^2 / 2` (with refutation of Table 1's
`2 k^2` claim), upper DoF bound `≤ 5 * k^4`, and consecutive 4th-order lag coverage
`[-fourthOrderMaxLag, fourthOrderMaxLag]`. -/
theorem fourthOrder_table1_summary {k : ℕ} (hk : 3 ≤ k) :
    (fourthOrderShiftedArrayFinset k k k k (k ^ 2 : ℤ) ((k ^ 2 - 1 : ℕ) : ℤ)).card = 4 * k + 2 ∧
      HasMinSpacing (fourthOrderShiftedArray k k k k (k ^ 2 : ℤ) ((k ^ 2 - 1 : ℕ) : ℤ))
        (k ^ 2 / 2) ∧
      ¬ HasMinSpacing (fourthOrderShiftedArray k k k k (k ^ 2 : ℤ) ((k ^ 2 - 1 : ℕ) : ℤ))
        (2 * k ^ 2) ∧
      2 * fourthOrderMaxLag (k ^ 2 : ℤ) ((k ^ 2 - 1 : ℕ) : ℤ) ≤ 5 * (k : ℤ) ^ 4 ∧
      (∀ μ : ℤ, -fourthOrderMaxLag (k ^ 2 : ℤ) ((k ^ 2 - 1 : ℕ) : ℤ) ≤ μ →
        μ ≤ fourthOrderMaxLag (k ^ 2 : ℤ) ((k ^ 2 - 1 : ℕ) : ℤ) →
        μ ∈ symDiffSet 2 (fourthOrderShiftedArray k k k k (k ^ 2 : ℤ) ((k ^ 2 - 1 : ℕ) : ℤ))) := by
  have hle : 2 * fourthOrderMaxLag (k ^ 2 : ℤ) ((k ^ 2 - 1 : ℕ) : ℤ) ≤ 5 * (k : ℤ) ^ 4 := by
    have hmul : k ^ 2 * (k ^ 2 - 1) ≤ k * k * k * k := by
      rw [show k * k * k * k = k ^ 2 * k ^ 2 by ring]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h4 := fourthOrderMaxLag_le_of_mul_le (N₁ := k) (N₂ := k) (N₃ := k) (N₄ := k) hmul
    have hpow : (k : ℤ) * (k : ℤ) * (k : ℤ) * (k : ℤ) = (k : ℤ) ^ 4 := by ring
    push_cast at h4
    rw [hpow] at h4
    omega
  exact ⟨card_fourthOrderShiftedArrayFinset_symm hk,
    fourthOrderShiftedArray_symm_hasMinSpacing (by omega),
    fourthOrderShiftedArray_symm_not_two_sq_spacing (by omega),
    hle,
    fourthOrderShiftedArray_symm_covers (by omega)⟩

/-- Table 1 & Section 8.2 sixth-order shifted array summary (`Coprime.tex:132, 894`): for `k ≥ 3`,
exact sensor count `6 k + 6`, sharp minimal spacing `k^3 - 1` (refuting Table 1's `k^3` formula),
exact consecutive DoF identity `2 * sixthOrderMaxLag (k^3) (k^3 - 1) = 17 * k^3 * (k^3 - 1)`, and
consecutive 6th-order lag coverage `[-sixthOrderMaxLag, sixthOrderMaxLag]`. -/
theorem sixthOrder_table1_summary {k : ℕ} (hk : 3 ≤ k) :
    (sixthOrderShiftedFinset k k k k k k (k ^ 3 : ℤ) ((k ^ 3 - 1 : ℕ) : ℤ)).card = 6 * k + 6 ∧
      HasMinSpacing (sixthOrderShiftedArray k k k k k k (k ^ 3 : ℤ) ((k ^ 3 - 1 : ℕ) : ℤ))
        (k ^ 3 - 1) ∧
      ¬ HasMinSpacing (sixthOrderShiftedArray k k k k k k (k ^ 3 : ℤ) ((k ^ 3 - 1 : ℕ) : ℤ))
        (k ^ 3) ∧
      2 * sixthOrderMaxLag (k ^ 3 : ℤ) ((k ^ 3 - 1 : ℕ) : ℤ) =
        17 * (k : ℤ) ^ 3 * ((k ^ 3 - 1 : ℕ) : ℤ) ∧
      (∀ μ : ℤ, -sixthOrderMaxLag (k ^ 3 : ℤ) ((k ^ 3 - 1 : ℕ) : ℤ) ≤ μ →
        μ ≤ sixthOrderMaxLag (k ^ 3 : ℤ) ((k ^ 3 - 1 : ℕ) : ℤ) →
        μ ∈ symDiffSet 3
          (sixthOrderShiftedArray k k k k k k (k ^ 3 : ℤ) ((k ^ 3 - 1 : ℕ) : ℤ))) :=
  ⟨card_sixthOrderShiftedFinset_symm hk,
    sixthOrderShiftedArray_symm_hasMinSpacing (by omega),
    sixthOrderShiftedArray_symm_spacing_sharp (by omega),
    two_mul_sixthOrderMaxLag_symm k,
    sixthOrderShiftedArray_symm_covers (by omega)⟩

/-- Table 1 $2q$-th-order layered array summary (`Coprime.tex:133, 809-811`): for `q ≥ 1, m ≥ 2`,
`higherOrderLayeredFinset q m` uses at most `2 q (m + 1)` sensors, satisfies sharp minimal spacing
`m ^ 3 - 1` whenever `q ≥ 3` (matching `O((N / 2q)^3)`) with `1` / `m ^ 2 / 2` for `q = 1, 2`,
covers `[-higherOrderHalfLag q m, higherOrderHalfLag q m]` in `symDiffSet q`, and satisfies the
exponential DoF lower bound across all three residue classes `q % 3`. -/
theorem higherOrder_table1_summary {q m : ℕ} (hq : 1 ≤ q) (hm : 2 ≤ m) :
    (higherOrderLayeredFinset q m : Set ℤ) = higherOrderLayeredArray q m ∧
      (higherOrderLayeredFinset q m).card ≤ 2 * q * (m + 1) ∧
      (3 ≤ q → HasMinSpacing (higherOrderLayeredArray q m) (m ^ 3 - 1) ∧
        ¬ HasMinSpacing (higherOrderLayeredArray q m) (m ^ 3)) ∧
      (q = 1 → HasMinSpacing (higherOrderLayeredArray q m) 1 ∧
        ¬ HasMinSpacing (higherOrderLayeredArray q m) 2) ∧
      (q = 2 → HasMinSpacing (higherOrderLayeredArray q m) (m ^ 2 / 2) ∧
        ¬ HasMinSpacing (higherOrderLayeredArray q m) (m ^ 2 / 2 + 1)) ∧
      (∀ μ : ℤ, -(higherOrderHalfLag q m : ℤ) ≤ μ → μ ≤ (higherOrderHalfLag q m : ℤ) →
        μ ∈ symDiffSet q (higherOrderLayeredArray q m)) ∧
      (let r := q / 3
       let base := (17 * m ^ 3 * (m ^ 3 - 1)) ^ r
       (q % 3 = 0 → base ≤ 2 * higherOrderHalfLag q m) ∧
       (q % 3 = 1 → (2 * m ^ 2) * base ≤ 2 * higherOrderHalfLag q m) ∧
       (q % 3 = 2 →
         (5 * m ^ 2 * (m ^ 2 - 1) - 2 * (m ^ 2 - 1)) * base ≤ 2 * higherOrderHalfLag q m)) := by
  refine ⟨coe_higherOrderLayeredFinset q m, card_higherOrderLayeredFinset_le hq, ?_, ?_, ?_,
    higherOrderLayeredArray_covers hq hm, ?_⟩
  · intro hq3
    exact ⟨higherOrderLayeredArray_hasMinSpacing hq3 hm,
      higherOrderLayeredArray_spacing_sharp hq3 hm⟩
  · rintro rfl
    rw [higherOrderLayeredArray_one]
    exact ⟨hasMinSpacing_nestedArray m, not_hasMinSpacing_nestedArray_two (by omega)⟩
  · rintro rfl
    rw [higherOrderLayeredArray_two]
    exact ⟨fourthOrderShiftedArray_symm_hasMinSpacing hm,
      fourthOrderShiftedArray_symm_spacing_sharp hm⟩
  · refine ⟨fun hmod ↦ ?_, fun hmod ↦ ?_, fun hmod ↦ ?_⟩
    · have hq_eq : q = 3 * (q / 3) := by omega
      have hr : 1 ≤ q / 3 := by omega
      simpa [← hq_eq, mul_pow, mul_assoc] using higherOrder_dof_mod3_zero (m := m) hr
    · have hq_eq : q = 3 * (q / 3) + 1 := by omega
      simpa [← hq_eq] using higherOrder_dof_mod3_one (q / 3) m
    · have hq_eq : q = 3 * (q / 3) + 2 := by omega
      simpa [← hq_eq] using higherOrder_dof_mod3_two (r := q / 3) hm

end Papers.arxiv_2108_10425

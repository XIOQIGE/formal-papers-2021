module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mario DeFranco, "Verification of the Jacobian Conjecture for d-linear maps in two variables",
arXiv:2111.10739 (v1), https://arxiv.org/abs/2111.10739. Original paper copyright (c) 2021 Mario
DeFranco, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2111_10739.GenCayleyHamilton

import Mathlib.Data.Finset.Powerset

/-!
# Two-Variable Fern Weights in the Jacobian Ideal

This module formalizes the two-variable ($n = 2$) specialization of the second generalized
Cayley--Hamilton identity and proves that every height-$2$ fern weight
$z(\mathrm{fern}_{d,2}, (u_0, u_2; \nu))$ lies in the universal Jacobian ideal $J_{d,2}$,
following Mario DeFranco, *Verification of the Jacobian Conjecture for $d$-linear maps in two
variables* (`arXiv:2111.10739v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_10739.fernWeight_zero_one_two_eq`,
  `Papers.arxiv_2111_10739.example_n2_k0_sum_eq_choose_mul_fernWeight`,
  `Papers.arxiv_2111_10739.example_n2_k0_sum_eq_explicit`,
  `Papers.arxiv_2111_10739.example_n2_k1_sum_eq`,
  `Papers.arxiv_2111_10739.choose_mul_fernWeight_zero_one_eq_neg`:
  explicit $n = 2$ specialization of the second generalized Cayley--Hamilton identity.
- `Papers.arxiv_2111_10739.fernWeight_zero_one_mem_jacobianIdeal`,
  `Papers.arxiv_2111_10739.fernWeight_zero_mem_jacobianIdeal_of_eq_one`:
  ideal membership for height-$2$ fern weights rooted at $0$ having at least one label $1$ at the
  bottom level.
- `Papers.arxiv_2111_10739.swapCoeffRing`,
  `Papers.arxiv_2111_10739.swapCoeffRing_aVar`,
  `Papers.arxiv_2111_10739.swapCoeffRing_fernWeight`,
  `Papers.arxiv_2111_10739.swapCoeffRing_jacCoeff`,
  `Papers.arxiv_2111_10739.swapCoeffRing_mem_jacobianIdeal`:
  coordinate-swap automorphism of `CoeffRing 2` preserving `jacobianIdeal d 2`.
- `Papers.arxiv_2111_10739.fernWeight_zero_mem_jacobianIdeal`,
  `Papers.arxiv_2111_10739.fernWeight_mem_jacobianIdeal`:
  every height-$2$ two-variable fern weight lies in `jacobianIdeal d 2`.

## Source correspondence

- `arXiv:2111.10739v1`, Section 2, Example ``:
  `fernWeight_zero_one_two_eq`, `example_n2_k0_sum_eq_choose_mul_fernWeight`,
  `example_n2_k0_sum_eq_explicit`, `example_n2_k1_sum_eq`,
  `choose_mul_fernWeight_zero_one_eq_neg`.
- `arXiv:2111.10739v1`, Section 3 (``), Lemma ``:
  `fernWeight_zero_one_mem_jacobianIdeal`, `fernWeight_zero_mem_jacobianIdeal_of_eq_one`.
- `arXiv:2111.10739v1`, Section 3 (``), Lemma ``:
  `swapCoeffRing`, `swapCoeffRing_mem_jacobianIdeal`, `fernWeight_zero_mem_jacobianIdeal`,
  `fernWeight_mem_jacobianIdeal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_10739

/-! ### 1. Combinatorial Helpers and the Two-Variable Specialization -/

section TwoVariableExample

private lemma fin2_ne_zero_iff (x : Fin 2) : x ≠ 0 ↔ x = 1 := by
  fin_cases x <;> decide

private lemma fin2_ne_one_iff (x : Fin 2) : x ≠ 1 ↔ x = 0 := by
  fin_cases x <;> decide

private lemma card_filter_fin2_add {d : ℕ} (f : Fin (d - 1) → Fin 2) :
    (Finset.univ.filter fun j : Fin (d - 1) ↦ f j = 0).card +
      (Finset.univ.filter fun j : Fin (d - 1) ↦ f j = 1).card = d - 1 := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin (d - 1)))) (t := (Finset.univ : Finset (Fin 2)))
    (f := f) (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_fin, Fin.sum_univ_two] at h
  exact h.symm

private lemma levelCount_two_eq {d : ℕ} (ν : LevelLabeling d 2 2) (r : Fin 2) :
    levelCount ν r =
      (Finset.univ.filter fun j : Fin (d - 1) ↦ ν 0 j = r).card +
        (Finset.univ.filter fun j : Fin (d - 1) ↦ ν 1 j = r).card := by
  classical
  simp only [levelCount_def, Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma levelCount_one_eq {d : ℕ} (ν : LevelLabeling d 2 1) (r : Fin 2) :
    levelCount ν r = (Finset.univ.filter fun j : Fin (d - 1) ↦ ν 0 j = r).card := by
  classical
  simp only [levelCount_def, Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_one]

private lemma prod_aVar_fin2 {d : ℕ} (u : Fin 2) (f : Fin (d - 1) → Fin 2) :
    ∏ j : Fin (d - 1), aVar u (f j) =
      aVar u 0 ^ (Finset.univ.filter fun j : Fin (d - 1) ↦ f j = 0).card *
        aVar u 1 ^ (Finset.univ.filter fun j : Fin (d - 1) ↦ f j = 1).card := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := (Finset.univ : Finset (Fin 2)))
    (fun _ _ ↦ Finset.mem_univ _), Fin.prod_univ_two]
  congr 1
  · exact (Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]).trans
      (Finset.prod_const _)
  · exact (Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]).trans
      (Finset.prod_const _)

private lemma mem_ideal_of_natCast_mul_mem {n k : ℕ} (hk : k ≠ 0)
    {I : Ideal (CoeffRing n)} {p : CoeffRing n} (hp : (k : CoeffRing n) * p ∈ I) : p ∈ I := by
  have hk_q : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hinv : MvPolynomial.C (k : ℚ)⁻¹ * (k : CoeffRing n) = 1 := by
    rw [show (k : CoeffRing n) = MvPolynomial.C (k : ℚ) by simp, ← map_mul,
      inv_mul_cancel₀ hk_q, map_one]
  have hmul := Ideal.mul_mem_left I (MvPolynomial.C (k : ℚ)⁻¹) hp
  rwa [← mul_assoc, hinv, one_mul] at hmul

/-- Explicit two-term expansion of `fernWeight d 0 1 ν` in two variables when `ν 0 = β` and
exactly `m` entries of `ν 1` equal `0`. -/
theorem fernWeight_zero_one_two_eq {d m : ℕ} (hm : m ≤ d - 1)
    (β : Fin (d - 1) → Fin 2) (ν : LevelLabeling d 2 2)
    (hν0 : ν 0 = β)
    (hν1 : (Finset.univ.filter fun j : Fin (d - 1) ↦ ν 1 j = 0).card = m) :
    fernWeight d (0 : Fin 2) (1 : Fin 2) ν =
      (aVar 0 0 * aVar 0 1) * (∏ j : Fin (d - 1), aVar 0 (β j)) *
          aVar 0 0 ^ m * aVar 0 1 ^ (d - 1 - m) +
        (aVar 0 1 * aVar 1 1) * (∏ j : Fin (d - 1), aVar 0 (β j)) *
          aVar 1 0 ^ m * aVar 1 1 ^ (d - 1 - m) := by
  have hcard1 : (Finset.univ.filter fun j : Fin (d - 1) ↦ ν 1 j = 1).card = d - 1 - m :=
    Nat.add_left_cancel (n := m) (by rw [Nat.add_sub_of_le hm, ← hν1, card_filter_fin2_add (ν 1)])
  rw [fernWeight_two, Fin.sum_univ_two, hν0, prod_aVar_fin2 0 (ν 1), prod_aVar_fin2 1 (ν 1),
    hν1, hcard1]
  ring

private lemma filter_k0_mem_iff {d m : ℕ} (hm : m ≤ d - 1) (β : Fin (d - 1) → Fin 2)
    {α : Fin 2 → ℕ}
    (hα0 : α 0 = (Finset.univ.filter fun j : Fin (d - 1) ↦ β j = 0).card + m)
    (hα1 : α 1 = (Finset.univ.filter fun j : Fin (d - 1) ↦ β j = 1).card + (d - 1 - m))
    (μ : LevelLabeling d 2 2) :
    μ ∈ (levelLabelingsOfComp d α 2).filter (fun μ ↦ μ 0 = β) ↔
      μ 0 = β ∧ (Finset.univ.filter fun j : Fin (d - 1) ↦ μ 1 j = 0).card = m := by
  simp only [Finset.mem_filter, mem_levelLabelingsOfComp_iff]
  constructor
  · rintro ⟨hcount, hμ0⟩
    refine ⟨hμ0, ?_⟩
    have h0 := hcount 0
    rw [levelCount_two_eq, hμ0, hα0] at h0
    omega
  · rintro ⟨hμ0, hcard0⟩
    refine ⟨fun r ↦ ?_, hμ0⟩
    have hsum := card_filter_fin2_add (μ 1)
    fin_cases r
    · change levelCount μ 0 = α 0
      rw [levelCount_two_eq, hμ0, hα0, hcard0]
    · change levelCount μ 1 = α 1
      rw [levelCount_two_eq, hμ0, hα1]; omega

private lemma card_filter_k0_eq_choose {d m : ℕ} (hm : m ≤ d - 1) (β : Fin (d - 1) → Fin 2)
    {α : Fin 2 → ℕ}
    (hα0 : α 0 = (Finset.univ.filter fun j : Fin (d - 1) ↦ β j = 0).card + m)
    (hα1 : α 1 = (Finset.univ.filter fun j : Fin (d - 1) ↦ β j = 1).card + (d - 1 - m)) :
    ((levelLabelingsOfComp d α 2).filter (fun μ ↦ μ 0 = β)).card = Nat.choose (d - 1) m := by
  have hbij : ((levelLabelingsOfComp d α 2).filter (fun μ ↦ μ 0 = β)).card =
      ((Finset.univ : Finset (Fin (d - 1))).powersetCard m).card := by
    refine Finset.card_bij
      (fun μ _ ↦ Finset.univ.filter fun j : Fin (d - 1) ↦ μ 1 j = 0)
      (fun μ hμ ↦ ?_) (fun μ₁ hμ₁ μ₂ hμ₂ heq ↦ ?_) (fun s hs ↦ ?_)
    · rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, ((filter_k0_mem_iff hm β hα0 hα1 μ).mp hμ).2⟩
    · have h1 := ((filter_k0_mem_iff hm β hα0 hα1 μ₁).mp hμ₁).1
      have h2 := ((filter_k0_mem_iff hm β hα0 hα1 μ₂).mp hμ₂).1
      funext i j
      fin_cases i
      · exact congrFun (h1.trans h2.symm) j
      · change μ₁ 1 j = μ₂ 1 j
        have hiff : μ₁ 1 j = 0 ↔ μ₂ 1 j = 0 := by
          simpa using congrArg (fun t : Finset (Fin (d - 1)) ↦ j ∈ t) heq
        by_cases hj : μ₁ 1 j = 0
        · rw [hj, hiff.mp hj]
        · have hj2 : μ₂ 1 j ≠ 0 := fun h0 ↦ hj (hiff.mpr h0)
          rw [(fin2_ne_zero_iff _).mp hj, (fin2_ne_zero_iff _).mp hj2]
    · rw [Finset.mem_powersetCard] at hs
      refine ⟨fun i j ↦ if i = 0 then β j else if j ∈ s then 0 else 1, ?_, ?_⟩
      · rw [filter_k0_mem_iff hm β hα0 hα1]
        refine ⟨by funext j; simp, ?_⟩
        have hfilt : (Finset.univ.filter fun j : Fin (d - 1) ↦
            (if j ∈ s then (0 : Fin 2) else 1) = 0) = s := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with hj <;> simp [hj]
        simpa using (congrArg Finset.card hfilt).trans hs.2
      · ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [h10, ↓reduceIte]
        split_ifs with hj <;> simp [hj]
  rw [hbij, Finset.card_powersetCard, Finset.card_fin]

/-- In two variables, the level-`0`-restricted fern sum equals `Nat.choose (d - 1) m` times any
representative `fernWeight d 0 1 ν` with `ν 0 = β` and `m` zeros at level `1`. -/
theorem example_n2_k0_sum_eq_choose_mul_fernWeight {d m : ℕ} (hm : m ≤ d - 1)
    (β : Fin (d - 1) → Fin 2) {α : Fin 2 → ℕ}
    (hα0 : α 0 = (Finset.univ.filter fun j : Fin (d - 1) ↦ β j = 0).card + m)
    (hα1 : α 1 = (Finset.univ.filter fun j : Fin (d - 1) ↦ β j = 1).card + (d - 1 - m))
    (ν : LevelLabeling d 2 2) (hν0 : ν 0 = β)
    (hν1 : (Finset.univ.filter fun j : Fin (d - 1) ↦ ν 1 j = 0).card = m) :
    (∑ μ ∈ (levelLabelingsOfComp d α 2).filter (fun μ ↦ μ 0 = β),
        fernWeight d (0 : Fin 2) (1 : Fin 2) μ) =
      (Nat.choose (d - 1) m : CoeffRing 2) * fernWeight d (0 : Fin 2) (1 : Fin 2) ν := by
  have hconst : ∀ μ ∈ (levelLabelingsOfComp d α 2).filter (fun μ ↦ μ 0 = β),
      fernWeight d (0 : Fin 2) (1 : Fin 2) μ = fernWeight d (0 : Fin 2) (1 : Fin 2) ν := by
    intro μ hμ
    rcases (filter_k0_mem_iff hm β hα0 hα1 μ).mp hμ with ⟨hμ0, hμ1⟩
    rw [fernWeight_zero_one_two_eq hm β μ hμ0 hμ1, fernWeight_zero_one_two_eq hm β ν hν0 hν1]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    card_filter_k0_eq_choose hm β hα0 hα1]

/-- Explicit monomial formula for the `k = 0` summand in the two-variable specialization. -/
theorem example_n2_k0_sum_eq_explicit {d m : ℕ} (hm : m ≤ d - 1)
    (β : Fin (d - 1) → Fin 2) {α : Fin 2 → ℕ}
    (hα0 : α 0 = (Finset.univ.filter fun j : Fin (d - 1) ↦ β j = 0).card + m)
    (hα1 : α 1 = (Finset.univ.filter fun j : Fin (d - 1) ↦ β j = 1).card + (d - 1 - m)) :
    (∑ μ ∈ (levelLabelingsOfComp d α 2).filter (fun μ ↦ μ 0 = β),
        fernWeight d (0 : Fin 2) (1 : Fin 2) μ) =
      (Nat.choose (d - 1) m : CoeffRing 2) *
        ((aVar 0 0 * aVar 0 1) * (∏ j : Fin (d - 1), aVar 0 (β j)) *
            aVar 0 0 ^ m * aVar 0 1 ^ (d - 1 - m) +
          (aVar 0 1 * aVar 1 1) * (∏ j : Fin (d - 1), aVar 0 (β j)) *
            aVar 1 0 ^ m * aVar 1 1 ^ (d - 1 - m)) := by
  have hconst : ∀ μ ∈ (levelLabelingsOfComp d α 2).filter (fun μ ↦ μ 0 = β),
      fernWeight d (0 : Fin 2) (1 : Fin 2) μ =
        (aVar 0 0 * aVar 0 1) * (∏ j : Fin (d - 1), aVar 0 (β j)) *
            aVar 0 0 ^ m * aVar 0 1 ^ (d - 1 - m) +
          (aVar 0 1 * aVar 1 1) * (∏ j : Fin (d - 1), aVar 0 (β j)) *
            aVar 1 0 ^ m * aVar 1 1 ^ (d - 1 - m) := by
    intro μ hμ
    rcases (filter_k0_mem_iff hm β hα0 hα1 μ).mp hμ with ⟨hμ0, hμ1⟩
    exact fernWeight_zero_one_two_eq hm β μ hμ0 hμ1
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    card_filter_k0_eq_choose hm β hα0 hα1]

private lemma alpha_mem_compositions_two {d m : ℕ} (hm : m ≤ d - 1) (β : Fin (d - 1) → Fin 2)
    {α : Fin 2 → ℕ}
    (hα0 : α 0 = (Finset.univ.filter fun j : Fin (d - 1) ↦ β j = 0).card + m)
    (hα1 : α 1 = (Finset.univ.filter fun j : Fin (d - 1) ↦ β j = 1).card + (d - 1 - m)) :
    α ∈ compositions (2 * (d - 1)) 2 := by
  rw [mem_compositions_iff, Fin.sum_univ_two, hα0, hα1]
  have hsum := card_filter_fin2_add β
  omega

/-- Explicit formula for the `k = 1` summand in the two-variable specialization. -/
theorem example_n2_k1_sum_eq {d m : ℕ} (hm : m ≤ d - 1)
    (β : Fin (d - 1) → Fin 2) {α : Fin 2 → ℕ}
    (hα0 : α 0 = (Finset.univ.filter fun j : Fin (d - 1) ↦ β j = 0).card + m)
    (hα1 : α 1 = (Finset.univ.filter fun j : Fin (d - 1) ↦ β j = 1).card + (d - 1 - m)) :
    (∑ α₁ ∈ compositions (d - 1) 2,
        ∑ μ ∈ (levelLabelingsOfComp d (α - α₁) 1).filter (fun μ ↦ μ 0 = β),
          fernWeight d (0 : Fin 2) (1 : Fin 2) μ * jacCoeff d 1 α₁) =
      aVar 0 1 * (∏ j : Fin (d - 1), aVar 0 (β j)) * jacCoeff d 1 ![m, d - 1 - m] := by
  have hα := alpha_mem_compositions_two hm β hα0 hα1
  have htarget_mem : (![m, d - 1 - m] : Fin 2 → ℕ) ∈ compositions (d - 1) 2 := by
    rw [mem_compositions_iff, Fin.sum_univ_two]
    simp; omega
  rw [Finset.sum_eq_single ![m, d - 1 - m]]
  · have hfilt : (levelLabelingsOfComp d (α - ![m, d - 1 - m]) 1).filter (fun μ ↦ μ 0 = β) =
        {fun _ ↦ β} := by
      ext μ
      simp only [Finset.mem_filter, mem_levelLabelingsOfComp_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨-, hμ0⟩
        funext i
        rw [Fin.eq_zero i, hμ0]
      · rintro rfl
        refine ⟨fun r ↦ ?_, rfl⟩
        fin_cases r
        · simp [levelCount_one_eq, hα0]
        · simp [levelCount_one_eq, hα1]
    rw [hfilt, Finset.sum_singleton, fernWeight_one]
  · intro α₁ hα₁ hne
    refine Finset.sum_eq_zero fun μ hμ ↦ False.elim (hne ?_)
    rw [Finset.mem_filter] at hμ
    have hle := (le_of_mem_levelLabelingsOfComp_sub hα
      (by simpa [one_mul] using hα₁) (by omega : 1 ≤ 2) hμ.1).1
    have hcount := mem_levelLabelingsOfComp_iff.mp hμ.1
    have h0 := hcount 0
    have h1 := hcount 1
    rw [levelCount_one_eq, hμ.2, Pi.sub_apply, hα0] at h0
    rw [levelCount_one_eq, hμ.2, Pi.sub_apply, hα1] at h1
    have hle0 : α₁ 0 ≤ α 0 := hle 0
    have hle1 : α₁ 1 ≤ α 1 := hle 1
    rw [hα0] at hle0
    rw [hα1] at hle1
    funext r
    fin_cases r
    · simp; omega
    · simp; omega
  · intro hnot
    exact (hnot htarget_mem).elim

/-- In two variables, `Nat.choose (d - 1) m * fernWeight d 0 1 ν` equals the negative of the
`k = 1` Jacobian-coefficient term. -/
theorem choose_mul_fernWeight_zero_one_eq_neg {d m : ℕ} (hd : 1 ≤ d) (hm : m ≤ d - 1)
    (β : Fin (d - 1) → Fin 2) (ν : LevelLabeling d 2 2)
    (hν0 : ν 0 = β)
    (hν1 : (Finset.univ.filter fun j : Fin (d - 1) ↦ ν 1 j = 0).card = m) :
    (Nat.choose (d - 1) m : CoeffRing 2) * fernWeight d (0 : Fin 2) (1 : Fin 2) ν =
      -(aVar 0 1 * (∏ j : Fin (d - 1), aVar 0 (β j)) * jacCoeff d 1 ![m, d - 1 - m]) := by
  let α : Fin 2 → ℕ := levelCount ν
  have hcard1 : (Finset.univ.filter fun j : Fin (d - 1) ↦ ν 1 j = 1).card = d - 1 - m := by
    have hsum := card_filter_fin2_add (ν 1)
    omega
  have hα0 : α 0 = (Finset.univ.filter fun j : Fin (d - 1) ↦ β j = 0).card + m := by
    simp only [α, levelCount_two_eq, hν0, hν1]
  have hα1 : α 1 = (Finset.univ.filter fun j : Fin (d - 1) ↦ β j = 1).card + (d - 1 - m) := by
    simp only [α, levelCount_two_eq, hν0, hcard1]
  have hα := alpha_mem_compositions_two hm β hα0 hα1
  have hCH := generalizationCH_two β (u₀ := (0 : Fin 2)) (uₙ := (1 : Fin 2))
    (by decide) hα
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hCH
  have hk0 : (∑ α₁ ∈ compositions (0 * (d - 1)) 2,
      ∑ μ ∈ (levelLabelingsOfComp d (α - α₁) (2 - 0)).filter
          (fun μ ↦ if h : 0 < 2 - 0 then μ ⟨0, h⟩ = β else False),
        fernWeight d (0 : Fin 2) (1 : Fin 2) μ * jacCoeff d 0 α₁) =
      (Nat.choose (d - 1) m : CoeffRing 2) * fernWeight d (0 : Fin 2) (1 : Fin 2) ν := by
    simp only [Nat.zero_mul, compositions_zero, Finset.sum_singleton, jacCoeff_zero,
      ↓reduceIte, mul_one, Nat.sub_zero, Nat.zero_lt_two, ↓reduceDIte]
    exact example_n2_k0_sum_eq_choose_mul_fernWeight hm β hα0 hα1 ν hν0 hν1
  have hk1 : (∑ α₁ ∈ compositions (1 * (d - 1)) 2,
      ∑ μ ∈ (levelLabelingsOfComp d (α - α₁) (2 - 1)).filter
          (fun μ ↦ if h : 0 < 2 - 1 then μ ⟨0, h⟩ = β else False),
        fernWeight d (0 : Fin 2) (1 : Fin 2) μ * jacCoeff d 1 α₁) =
      aVar 0 1 * (∏ j : Fin (d - 1), aVar 0 (β j)) * jacCoeff d 1 ![m, d - 1 - m] := by
    simp only [one_mul, Nat.reduceSub, Nat.zero_lt_one, ↓reduceDIte]
    exact example_n2_k1_sum_eq hm β hα0 hα1
  rw [hk0, hk1] at hCH
  exact eq_neg_of_add_eq_zero_left hCH

end TwoVariableExample

/-! ### 2. Height-2 Fern Weights with a Bottom-Level Entry Equal to `1` -/

section BottomLevelOne

/-- Every height-$2$ fern weight `fernWeight d 0 1 ν` in two variables belongs to
`jacobianIdeal d 2`. -/
theorem fernWeight_zero_one_mem_jacobianIdeal {d : ℕ} (hd : 1 ≤ d)
    (ν : LevelLabeling d 2 2) :
    fernWeight d (0 : Fin 2) (1 : Fin 2) ν ∈ jacobianIdeal d 2 := by
  let m : ℕ := (Finset.univ.filter fun j : Fin (d - 1) ↦ ν 1 j = 0).card
  have hm : m ≤ d - 1 := by
    simpa [m] using Finset.card_filter_le (Finset.univ : Finset (Fin (d - 1))) (fun j ↦ ν 1 j = 0)
  have heq := choose_mul_fernWeight_zero_one_eq_neg hd hm (ν 0) ν rfl rfl
  have hjac : jacCoeff d 1 ![m, d - 1 - m] ∈ jacobianIdeal d 2 :=
    jacCoeff_mem_jacobianIdeal hd (by omega) (by omega) _
  have hmul : (Nat.choose (d - 1) m : CoeffRing 2) * fernWeight d (0 : Fin 2) (1 : Fin 2) ν ∈
      jacobianIdeal d 2 := by
    rw [heq]
    exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ hjac)
  exact mem_ideal_of_natCast_mul_mem (Nat.ne_of_gt (Nat.choose_pos hm)) hmul

/-- If `u₂ = 1` or some bottom-level label `ν 1 j` equals `1`, then `fernWeight d 0 u₂ ν` belongs
to `jacobianIdeal d 2`. -/
theorem fernWeight_zero_mem_jacobianIdeal_of_eq_one {d : ℕ} (hd : 1 ≤ d)
    {u₂ : Fin 2} {ν : LevelLabeling d 2 2}
    (h : u₂ = 1 ∨ ∃ j : Fin (d - 1), ν 1 j = 1) :
    fernWeight d (0 : Fin 2) u₂ ν ∈ jacobianIdeal d 2 := by
  rcases h with rfl | ⟨j₀, hj₀⟩
  · exact fernWeight_zero_one_mem_jacobianIdeal hd ν
  · by_cases hu₂ : u₂ = 1
    · subst hu₂; exact fernWeight_zero_one_mem_jacobianIdeal hd ν
    · have hu₂0 : u₂ = 0 := (fin2_ne_one_iff u₂).mp hu₂
      subst hu₂0
      let ν' : LevelLabeling d 2 2 := fun i j ↦ if i = 1 ∧ j = j₀ then 0 else ν i j
      have hswap : fernWeight d (0 : Fin 2) (0 : Fin 2) ν =
          fernWeight d (0 : Fin 2) (1 : Fin 2) ν' := by
        rw [fernWeight_two, fernWeight_two]
        refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
        have h0 : (∏ j : Fin (d - 1), aVar 0 (ν' 0 j)) =
            ∏ j : Fin (d - 1), aVar 0 (ν 0 j) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          have h01 : (0 : Fin 2) ≠ 1 := by decide
          simp [ν', h01]
        have h1 : aVar u₁ 0 * (∏ j : Fin (d - 1), aVar u₁ (ν 1 j)) =
            aVar u₁ 1 * (∏ j : Fin (d - 1), aVar u₁ (ν' 1 j)) := by
          rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ aVar u₁ (ν 1 j)) (Finset.mem_univ j₀),
            ← Finset.mul_prod_erase Finset.univ (fun j ↦ aVar u₁ (ν' 1 j)) (Finset.mem_univ j₀)]
          have herase : (∏ j ∈ Finset.univ.erase j₀, aVar u₁ (ν' 1 j)) =
              ∏ j ∈ Finset.univ.erase j₀, aVar u₁ (ν 1 j) := by
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            simp [ν', (Finset.mem_erase.mp hj).1]
          have hν'j₀ : ν' 1 j₀ = 0 := by simp [ν']
          rw [hj₀, hν'j₀, herase]
          ring
        rw [h0, h1]
      rw [hswap]
      exact fernWeight_zero_one_mem_jacobianIdeal hd ν'

end BottomLevelOne

/-! ### 3. Coordinate-Swap Automorphism on `CoeffRing 2` -/

section CoordinateSwap

/-- The $\mathbb{Q}$-algebra automorphism of `CoeffRing 2` swapping coordinates `0` and `1`
simultaneously in both matrix indices: `aVar i j ↦ aVar (swap 0 1 i) (swap 0 1 j)`. -/
noncomputable def swapCoeffRing : CoeffRing 2 ≃ₐ[ℚ] CoeffRing 2 :=
  MvPolynomial.renameEquiv ℚ
    (Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1))

/-- Definitional expansion of `Papers.arxiv_2111_10739.swapCoeffRing`. -/
theorem swapCoeffRing_def :
    swapCoeffRing = MvPolynomial.renameEquiv ℚ
      (Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1)) := by rfl

/-- Action of `swapCoeffRing` on matrix indeterminates `aVar i j`. -/
@[simp] theorem swapCoeffRing_aVar (i j : Fin 2) :
    swapCoeffRing (aVar i j) = aVar (Equiv.swap 0 1 i) (Equiv.swap 0 1 j) := by
  simp [swapCoeffRing_def, aVar_def]

/-- Action of `swapCoeffRing` on two-variable fern weights. -/
@[simp] theorem swapCoeffRing_fernWeight {d m : ℕ} (u₀ uₘ : Fin 2) (ν : LevelLabeling d 2 m) :
    swapCoeffRing (fernWeight d u₀ uₘ ν) =
      fernWeight d (Equiv.swap 0 1 u₀) (Equiv.swap 0 1 uₘ)
        (fun i j ↦ Equiv.swap 0 1 (ν i j)) := by
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  rw [fernWeight_def, fernWeight_def, map_sum]
  refine Finset.sum_bij (fun lam _ t ↦ τ (lam t)) ?_ ?_ ?_ ?_
  · intro lam hlam
    rcases (Finset.mem_filter.mp hlam).2 with ⟨h0, hlast⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [τ, h0], by simp [τ, hlast]⟩
  · intro lam₁ _ lam₂ _ heq
    funext t
    exact τ.injective (congrFun heq t)
  · intro lam' hlam'
    rcases (Finset.mem_filter.mp hlam').2 with ⟨h0, hlast⟩
    refine ⟨fun t ↦ τ (lam' t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · simp [τ, h0]
    · simp [τ, hlast]
    · funext t; simp [τ]
  · intro lam _
    simp [map_prod, map_mul, τ]

private lemma neg_one_pow_numCycles_permCongr {n : ℕ} {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (σ : Equiv.Perm α) :
    (-1 : CoeffRing n) ^ numCycles (e.permCongr σ) = (-1 : CoeffRing n) ^ numCycles σ := by
  have hint : ((-1 : ℤ) ^ numCycles (e.permCongr σ)) = (-1 : ℤ) ^ numCycles σ := by
    rw [neg_one_pow_numCycles, neg_one_pow_numCycles, Fintype.card_congr e,
      Equiv.Perm.sign_permCongr]
  simpa using congrArg (Int.castRingHom (CoeffRing n)) hint

/-- Action of `swapCoeffRing` on two-variable combinatorial Jacobian coefficients `jacCoeff`. -/
@[simp] theorem swapCoeffRing_jacCoeff {d k : ℕ} (α : Fin 2 → ℕ) :
    swapCoeffRing (jacCoeff d k α) = jacCoeff d k (α ∘ Equiv.swap 0 1) := by
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hτ_inv : ∀ x : Fin 2, τ (τ x) = x := fun x ↦ Equiv.swap_apply_self 0 1 x
  rw [jacCoeff_def, jacCoeff_def, map_sum]
  let eSet : {S : Finset (Fin 2) // S.card = k} ≃ {S : Finset (Fin 2) // S.card = k} :=
    { toFun := fun S ↦ ⟨S.1.map τ.toEmbedding, by simp [S.2]⟩
      invFun := fun S ↦ ⟨S.1.map τ.toEmbedding, by simp [S.2]⟩
      left_inv := fun ⟨S, hS⟩ ↦ Subtype.ext (by
        ext x; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa [hτ_inv] using hz
        · intro hx; exact ⟨τ x, ⟨x, hx, rfl⟩, hτ_inv x⟩)
      right_inv := fun ⟨S, hS⟩ ↦ Subtype.ext (by
        ext x; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa [hτ_inv] using hz
        · intro hx; exact ⟨τ x, ⟨x, hx, rfl⟩, hτ_inv x⟩) }
  refine Fintype.sum_equiv eSet _ _ fun ⟨S, hS⟩ ↦ ?_
  let S' : Finset (Fin 2) := S.map τ.toEmbedding
  have hS' : S'.card = k := by simp [S', hS]
  let eS : S ≃ S' :=
    { toFun := fun s ↦ ⟨τ s.1, Finset.mem_map.mpr ⟨s.1, s.2, rfl⟩⟩
      invFun := fun s' ↦ ⟨τ s'.1, by
        rcases Finset.mem_map.mp s'.2 with ⟨x, hx, hxeq⟩
        simpa [← hxeq, hτ_inv] using hx⟩
      left_inv := fun s ↦ Subtype.ext (hτ_inv s.1)
      right_inv := fun s' ↦ Subtype.ext (hτ_inv s'.1) }
  rw [map_sum]
  refine Fintype.sum_equiv eS.permCongr _ _ fun σ ↦ ?_
  let π : Fin k ≃ Fin k :=
    ((S.orderIsoOfFin hS).toEquiv.trans eS).trans (S'.orderIsoOfFin hS').toEquiv.symm
  have hπ_val : ∀ i : Fin k, S'.orderEmbOfFin hS' (π i) = τ (S.orderEmbOfFin hS i) := fun i ↦ by
    have h1 : (S'.orderIsoOfFin hS') (π i) = eS ((S.orderIsoOfFin hS) i) := by
      simp [π]
    have h2 := congrArg Subtype.val h1
    simpa [Finset.coe_orderIsoOfFin_apply, eS] using h2
  have hσ_val : ∀ i : Fin k,
      (eS.permCongr σ ⟨S'.orderEmbOfFin hS' (π i), S'.orderEmbOfFin_mem hS' (π i)⟩).1 =
        τ (σ ⟨S.orderEmbOfFin hS i, S.orderEmbOfFin_mem hS i⟩).1 := fun i ↦ by
    have hs' : (⟨S'.orderEmbOfFin hS' (π i), S'.orderEmbOfFin_mem hS' (π i)⟩ : S') =
        eS ⟨S.orderEmbOfFin hS i, S.orderEmbOfFin_mem hS i⟩ := Subtype.ext (hπ_val i)
    rw [hs', Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rfl
  rw [map_sum]
  refine Finset.sum_bij (fun ν _ i j ↦ τ (ν (π.symm i) j)) ?_ ?_ ?_ ?_
  · intro ν hν
    rw [mem_levelLabelingsOfComp_iff] at hν ⊢
    intro r
    have hcard : levelCount (fun i j ↦ τ (ν (π.symm i) j)) r = levelCount ν (τ r) := by
      simp only [levelCount_def]
      refine Finset.card_bij (fun p _ ↦ (π.symm p.1, p.2)) ?_ ?_ ?_
      · intro p hp
        have heq := (Finset.mem_filter.mp hp).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← heq, hτ_inv]
      · intro p₁ _ p₂ _ heq
        rcases Prod.ext_iff.mp heq with ⟨h1, h2⟩
        exact Prod.ext (π.symm.injective h1) h2
      · intro q hq
        refine ⟨(π q.1, q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · dsimp only
          rw [Equiv.symm_apply_apply, (Finset.mem_filter.mp hq).2, hτ_inv]
        · exact Prod.ext (Equiv.symm_apply_apply π q.1) rfl
    rw [hcard, hν (τ r)]
    rfl
  · intro ν₁ _ ν₂ _ heq
    funext i j
    have h := congrFun (congrFun heq (π i)) j
    rw [Equiv.symm_apply_apply] at h
    exact τ.injective h
  · intro ν' hν'
    refine ⟨fun i j ↦ τ (ν' (π i) j), ?_, ?_⟩
    · rw [mem_levelLabelingsOfComp_iff] at hν' ⊢
      intro r
      have hcard : levelCount (fun i j ↦ τ (ν' (π i) j)) r = levelCount ν' (τ r) := by
        simp only [levelCount_def]
        refine Finset.card_bij (fun p _ ↦ (π p.1, p.2)) ?_ ?_ ?_
        · intro p hp
          have heq := (Finset.mem_filter.mp hp).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [← heq, hτ_inv]
        · intro p₁ _ p₂ _ heq
          rcases Prod.ext_iff.mp heq with ⟨h1, h2⟩
          exact Prod.ext (π.injective h1) h2
        · intro q hq
          refine ⟨(π.symm q.1, q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · dsimp only
            rw [Equiv.apply_symm_apply, (Finset.mem_filter.mp hq).2, hτ_inv]
          · exact Prod.ext (Equiv.apply_symm_apply π q.1) rfl
      rw [hcard, hν' (τ r)]
      simp [Function.comp_apply, τ]
    · funext i j
      simp only [Equiv.apply_symm_apply, hτ_inv]
  · intro ν _
    change swapCoeffRing (permLabelWeight d S hS σ ν) =
      permLabelWeight d S' hS' (eS.permCongr σ) (fun i j ↦ τ (ν (π.symm i) j))
    rw [permLabelWeight_def, permLabelWeight_def, map_mul, map_pow, map_neg, map_one,
      ← neg_one_pow_numCycles_permCongr eS σ, map_prod]
    congr 1
    refine Fintype.prod_equiv π _ _ fun i ↦ ?_
    rw [hσ_val i]
    simp only [map_mul, map_prod, swapCoeffRing_aVar, hπ_val, Equiv.symm_apply_apply, τ]

/-- The coordinate-swap automorphism preserves `jacobianIdeal d 2` for `1 ≤ d`. -/
theorem swapCoeffRing_mem_jacobianIdeal {d : ℕ} (hd : 1 ≤ d) {p : CoeffRing 2}
    (hp : p ∈ jacobianIdeal d 2) : swapCoeffRing p ∈ jacobianIdeal d 2 := by
  rw [jacobianIdeal_eq_span_jacCoeff hd 2] at hp
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨k, hk, α, -, rfl⟩
    rw [Finset.mem_Icc] at hk
    rw [swapCoeffRing_jacCoeff]
    exact jacCoeff_mem_jacobianIdeal hd hk.1 hk.2 (α ∘ Equiv.swap 0 1)
  · rw [map_zero]; exact Ideal.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]; exact Ideal.add_mem _ hx hy
  · intro a x _ hx
    rw [smul_eq_mul, map_mul]
    exact Ideal.mul_mem_left _ _ hx

end CoordinateSwap

/-! ### 4. All Height-2 Two-Variable Fern Weights Lie in `jacobianIdeal d 2` -/

section AllFernWeights

/-- Every height-$2$ fern weight rooted at `0` in two variables belongs to `jacobianIdeal d 2`. -/
theorem fernWeight_zero_mem_jacobianIdeal {d : ℕ} (hd : 1 ≤ d) (u₂ : Fin 2)
    (ν : LevelLabeling d 2 2) :
    fernWeight d (0 : Fin 2) u₂ ν ∈ jacobianIdeal d 2 := by
  by_cases h : u₂ = 1 ∨ ∃ j : Fin (d - 1), ν 1 j = 1
  · exact fernWeight_zero_mem_jacobianIdeal_of_eq_one hd h
  · push Not at h
    rcases h with ⟨hu₂_ne, hν1_ne⟩
    have hu₂0 : u₂ = 0 := (fin2_ne_one_iff u₂).mp hu₂_ne
    subst hu₂0
    have hν1_zero : ∀ j : Fin (d - 1), ν 1 j = 0 := fun j ↦ (fin2_ne_one_iff _).mp (hν1_ne j)
    let α : Fin 2 → ℕ := levelCount ν
    have hα : α ∈ compositions (2 * (d - 1)) 2 := mem_compositions_iff.mpr (sum_levelCount ν)
    have hCH := generalizationCH_one (0 : Fin 2) (0 : Fin 2) hα
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hCH
    have hk0 : (∑ α₁ ∈ compositions (0 * (d - 1)) 2,
        ∑ ν' ∈ levelLabelingsOfComp d (α - α₁) (2 - 0),
          fernWeight d (0 : Fin 2) (0 : Fin 2) ν' * jacCoeff d 0 α₁) =
        ∑ ν' ∈ levelLabelingsOfComp d α 2, fernWeight d (0 : Fin 2) (0 : Fin 2) ν' := by
      simp only [Nat.zero_mul, compositions_zero, Finset.sum_singleton, jacCoeff_zero,
        ↓reduceIte, mul_one, Nat.sub_zero]
      rfl
    have hk1 : (∑ α₁ ∈ compositions (1 * (d - 1)) 2,
        ∑ ν' ∈ levelLabelingsOfComp d (α - α₁) (2 - 1),
          fernWeight d (0 : Fin 2) (0 : Fin 2) ν' * jacCoeff d 1 α₁) ∈ jacobianIdeal d 2 :=
      Submodule.sum_mem _ fun α₁ _ ↦ Submodule.sum_mem _ fun ν' _ ↦
        Ideal.mul_mem_left _ _ (jacCoeff_mem_jacobianIdeal hd (by omega) (by omega) α₁)
    have hk2 : (∑ α₁ ∈ compositions (2 * (d - 1)) 2,
        ∑ ν' ∈ levelLabelingsOfComp d (α - α₁) (2 - 2),
          fernWeight d (0 : Fin 2) (0 : Fin 2) ν' * jacCoeff d 2 α₁) ∈ jacobianIdeal d 2 :=
      Submodule.sum_mem _ fun α₁ _ ↦ Submodule.sum_mem _ fun ν' _ ↦
        Ideal.mul_mem_left _ _ (jacCoeff_mem_jacobianIdeal hd (by omega) (by omega) α₁)
    rw [hk0] at hCH
    have hsum_mem : (∑ ν' ∈ levelLabelingsOfComp d α 2,
        fernWeight d (0 : Fin 2) (0 : Fin 2) ν') ∈ jacobianIdeal d 2 := by
      have heq : (∑ ν' ∈ levelLabelingsOfComp d α 2,
            fernWeight d (0 : Fin 2) (0 : Fin 2) ν') =
          -((∑ α₁ ∈ compositions (1 * (d - 1)) 2,
              ∑ ν' ∈ levelLabelingsOfComp d (α - α₁) (2 - 1),
                fernWeight d (0 : Fin 2) (0 : Fin 2) ν' * jacCoeff d 1 α₁) +
            ∑ α₁ ∈ compositions (2 * (d - 1)) 2,
              ∑ ν' ∈ levelLabelingsOfComp d (α - α₁) (2 - 2),
                fernWeight d (0 : Fin 2) (0 : Fin 2) ν' * jacCoeff d 2 α₁) := by
        rw [add_assoc] at hCH
        exact eq_neg_of_add_eq_zero_left hCH
      rw [heq]
      exact Submodule.neg_mem _ (Ideal.add_mem _ hk1 hk2)
    let S₀ : Finset (LevelLabeling d 2 2) :=
      (levelLabelingsOfComp d α 2).filter fun ν' ↦ ∀ j : Fin (d - 1), ν' 1 j = 0
    let S₁ : Finset (LevelLabeling d 2 2) :=
      (levelLabelingsOfComp d α 2).filter fun ν' ↦ ¬∀ j : Fin (d - 1), ν' 1 j = 0
    have hsplit : (∑ ν' ∈ S₀, fernWeight d (0 : Fin 2) (0 : Fin 2) ν') +
        (∑ ν' ∈ S₁, fernWeight d (0 : Fin 2) (0 : Fin 2) ν') =
        ∑ ν' ∈ levelLabelingsOfComp d α 2, fernWeight d (0 : Fin 2) (0 : Fin 2) ν' :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    have hS₁_mem : (∑ ν' ∈ S₁, fernWeight d (0 : Fin 2) (0 : Fin 2) ν') ∈ jacobianIdeal d 2 := by
      refine Submodule.sum_mem _ fun ν' hν' ↦ ?_
      have hnot := (Finset.mem_filter.mp hν').2
      push Not at hnot
      rcases hnot with ⟨j, hj⟩
      exact fernWeight_zero_mem_jacobianIdeal_of_eq_one hd
        (Or.inr ⟨j, (fin2_ne_zero_iff _).mp hj⟩)
    have hS₀_mem : (∑ ν' ∈ S₀, fernWeight d (0 : Fin 2) (0 : Fin 2) ν') ∈ jacobianIdeal d 2 := by
      have hsub := Ideal.sub_mem _ (hsplit ▸ hsum_mem) hS₁_mem
      simpa [add_sub_cancel_right] using hsub
    have hS₀_eq : ∀ ν' ∈ S₀,
        fernWeight d (0 : Fin 2) (0 : Fin 2) ν' = fernWeight d (0 : Fin 2) (0 : Fin 2) ν := by
      intro ν' hν'
      rcases Finset.mem_filter.mp hν' with ⟨hcount', hν'1⟩
      have h1eq : ν' 1 = ν 1 := funext fun j ↦ (hν'1 j).trans (hν1_zero j).symm
      have h0card : ∀ r : Fin 2,
          (Finset.univ.filter fun j : Fin (d - 1) ↦ ν' 0 j = r).card =
            (Finset.univ.filter fun j : Fin (d - 1) ↦ ν 0 j = r).card := fun r ↦ by
        have hc := mem_levelLabelingsOfComp_iff.mp hcount' r
        rw [levelCount_two_eq, show α r = levelCount ν r from rfl, levelCount_two_eq, h1eq] at hc
        omega
      have hprod0 : (∏ j : Fin (d - 1), aVar 0 (ν' 0 j)) =
          ∏ j : Fin (d - 1), aVar 0 (ν 0 j) := by
        rw [prod_aVar_fin2 0 (ν' 0), prod_aVar_fin2 0 (ν 0), h0card 0, h0card 1]
      rw [fernWeight_two, fernWeight_two]
      refine Finset.sum_congr rfl fun u₁ _ ↦ by rw [hprod0, h1eq]
    have hS₀_sum : (∑ ν' ∈ S₀, fernWeight d (0 : Fin 2) (0 : Fin 2) ν') =
        (S₀.card : CoeffRing 2) * fernWeight d (0 : Fin 2) (0 : Fin 2) ν := by
      rw [Finset.sum_congr rfl hS₀_eq, Finset.sum_const, nsmul_eq_mul]
    rw [hS₀_sum] at hS₀_mem
    have hν_mem : ν ∈ S₀ :=
      Finset.mem_filter.mpr ⟨mem_levelLabelingsOfComp_iff.mpr fun _ ↦ rfl, hν1_zero⟩
    exact mem_ideal_of_natCast_mul_mem (Finset.card_ne_zero_of_mem hν_mem) hS₀_mem

/-- Every height-$2$ fern weight `fernWeight d u₀ u₂ ν` in two variables belongs to
`jacobianIdeal d 2` (`1 ≤ d`). -/
theorem fernWeight_mem_jacobianIdeal {d : ℕ} (hd : 1 ≤ d) (u₀ u₂ : Fin 2)
    (ν : LevelLabeling d 2 2) :
    fernWeight d u₀ u₂ ν ∈ jacobianIdeal d 2 := by
  fin_cases u₀
  · exact fernWeight_zero_mem_jacobianIdeal hd u₂ ν
  · have h := swapCoeffRing_mem_jacobianIdeal hd
      (fernWeight_zero_mem_jacobianIdeal hd (Equiv.swap 0 1 u₂)
        (fun i j ↦ Equiv.swap 0 1 (ν i j)))
    rw [swapCoeffRing_fernWeight] at h
    simpa [Equiv.swap_apply_left, Equiv.swap_apply_self] using h

end AllFernWeights

end Papers.arxiv_2111_10739

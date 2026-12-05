module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Reza Rastegar, "Pattern
   occurrences in k-ary words revisited: A few new and old observations", arXiv:2102.00443,
   https://arxiv.org/abs/2102.00443, DOI: https://doi.org/10.1016/j.jcta.2022.105596. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_00443.GrowthRates
public import Papers.arxiv_2102_00443.PermutationSieve

/-!
# Polynomial-Exponential Formulas for Word and Permutation Avoidance

Formalizes the repaired rational polynomial-exponential representations for `v`-avoiding `k`-ary
words (Theorem 1.1(c), `\label{BM_theorem}`, lines 187--188 and 491) and `v`-avoiding
permutations (Eq. (16), `\label{Sn_poly}`, lines 604--608) of
`main.tex` (`arXiv:2102.00443`) under standard Lean axioms, together
with concrete transition-matrix and growth-rate witnesses.

## Main declarations

- `exists_poly_exp_card_exactOccWords_zero_all`, `exists_poly_exp_card_exactOccPerm_zero`,
  `markovAsymptotics_witnesses`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2102.00443`):
- Theorem 1.1(c) (`\label{BM_theorem}`, lines 187--188, 491):
  `exists_poly_exp_card_exactOccWords_zero_all`.
- Eq. (16) (`\label{Sn_poly}`, lines 604--608): `exists_poly_exp_card_exactOccPerm_zero`.

## Formalization notes

See `Papers/arxiv-2102.00443/README.md` (`## Formalization Notes`, Sections 2--3): the source
misstates the summation range, exponent, coefficient ring (`ℚ[X]` vs `ℤ[X]`), `r`-dependence, and
finite transient from zero diagonal entries; repaired here with explicit transient cutoffs.
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2102_00443

open List

section PolyExpHelpers

variable {α : Type*} [LinearOrder α]

private lemma one_le_toFinset_card_of_ne_nil {v : List α} (hv : v ≠ []) :
    1 ≤ v.toFinset.card :=
  Finset.card_pos.mpr ⟨v[0]'(List.length_pos_of_ne_nil hv),
    List.mem_toFinset.mpr (List.getElem_mem _)⟩


end PolyExpHelpers

section PolyExpFormulas

variable {α : Type*} [LinearOrder α]

/-- Exact rational polynomial-exponential representation of `v`-avoiding `k`-ary word counts for
all `n : ℕ` (with explicit finite transient on `n < (avoidStates v k).card`), valid for every
nonempty `v` with `v.toFinset.card ≤ k`. -/
theorem exists_poly_exp_card_exactOccWords_zero_all {v : List α} (hv : v ≠ []) {k : ℕ}
    (hdk : v.toFinset.card ≤ k) :
    ∃ (p : ℕ → ℚ[X]) (c : Fin (avoidStates v k).card → ℚ),
      (∀ j, (p j).natDegree < (avoidStates v k).card ∨ p j = 0) ∧
      (∀ n : ℕ,
        ((exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card : ℚ) =
          (∑ j ∈ Finset.Ico 1 v.toFinset.card, (p j).eval (n : ℚ) * (j : ℚ) ^ n) +
            if h : n < (avoidStates v k).card then c ⟨n, h⟩ else 0) ∧
      (∀ n : ℕ, (avoidStates v k).card ≤ n →
        ((exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card : ℚ) =
          ∑ j ∈ Finset.Ico 1 v.toFinset.card, (p j).eval (n : ℚ) * (j : ℚ) ^ n) := by
  have hd := one_le_toFinset_card_of_ne_nil hv
  let M : Matrix ↥(avoidStates v k) ↥(avoidStates v k) ℚ := avoidSubmatrix ℚ v k
  have htri : M.IsUpperTriangular := avoidSubmatrix_isUpperTriangular ℚ v k
  let ξ₀ : ↥(avoidStates v k) := ⟨emptyState v k, emptyState_mem_avoidStates hv k⟩
  have hm_eq : Fintype.card ↥(avoidStates v k) = (avoidStates v k).card := Fintype.card_coe _
  have hm_pos : 1 ≤ (avoidStates v k).card :=
    Finset.card_pos.mpr ⟨_, emptyState_mem_avoidStates hv k⟩
  choose pη cη hp_supp hp_deg hp_all _ using fun η : ↥(avoidStates v k) ↦
    Matrix.exists_poly_exp_pow_apply_of_linearOrder htri ξ₀ η
  have hdiag_sub : M.diagSet.erase 0 ⊆
      (Finset.Ico 1 v.toFinset.card).image (fun j : ℕ ↦ (j : ℚ)) := by
    intro μ hμ
    obtain ⟨hμ0, hμd⟩ := Finset.mem_erase.mp hμ
    obtain ⟨ζ, rfl⟩ := Matrix.mem_diagSet.mp hμd
    change (automatonCountMatrix v k ζ.1 ζ.1 : ℚ) ∈ _
    have hle := automatonCountMatrix_diag_le hdk ζ.2
    have hne0 : automatonCountMatrix v k ζ.1 ζ.1 ≠ 0 := fun h0 ↦
      hμ0 (by change (automatonCountMatrix v k ζ.1 ζ.1 : ℚ) = 0; rw [h0, Nat.cast_zero])
    exact Finset.mem_image.mpr
      ⟨automatonCountMatrix v k ζ.1 ζ.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
  let p : ℕ → ℚ[X] := fun j ↦ ∑ η : ↥(avoidStates v k), pη η (j : ℚ)
  let c : Fin (avoidStates v k).card → ℚ := fun r ↦
    ∑ η : ↥(avoidStates v k), cη η (r.cast hm_eq.symm)
  have hp_deg_all : ∀ j, (p j).natDegree < (avoidStates v k).card ∨ p j = 0 := fun j ↦ by
    by_cases hp0 : p j = 0
    · exact Or.inr hp0
    · left
      have hle : (p j).natDegree ≤ (avoidStates v k).card - 1 :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun η _ ↦ by
          rcases hp_deg η (j : ℚ) with hlt | h0
          · rw [hm_eq] at hlt; omega
          · simp [h0]
      omega
  have hall : ∀ n : ℕ,
      ((exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card : ℚ) =
        (∑ j ∈ Finset.Ico 1 v.toFinset.card, (p j).eval (n : ℚ) * (j : ℚ) ^ n) +
          if h : n < (avoidStates v k).card then c ⟨n, h⟩ else 0 := fun n ↦ by
    rw [card_exactOccWords_zero_eq_sum_pow_countMatrix, Nat.cast_sum,
      ← Finset.sum_coe_sort (avoidStates v k)]
    rw [show ∑ η : ↥(avoidStates v k),
        ((automatonCountMatrix v k ^ n) (emptyState v k) η.1 : ℚ) =
        ∑ η : ↥(avoidStates v k),
          ((∑ μ ∈ M.diagSet.erase 0, (pη η μ).eval (n : ℚ) * μ ^ n) +
            if h : n < Fintype.card ↥(avoidStates v k) then cη η ⟨n, h⟩ else 0) from
      Finset.sum_congr rfl fun η _ ↦
        (@pow_avoidSubmatrix_apply _ _ ℚ _ v k n LinearOrder.toDecidableEq ξ₀ η).symm.trans
          (hp_all η n),
      Finset.sum_add_distrib]
    congr 1
    · have hext : ∀ η : ↥(avoidStates v k),
          ∑ μ ∈ M.diagSet.erase 0, (pη η μ).eval (n : ℚ) * μ ^ n =
            ∑ j ∈ Finset.Ico 1 v.toFinset.card, (pη η (j : ℚ)).eval (n : ℚ) * (j : ℚ) ^ n := by
        intro η
        rw [Finset.sum_subset hdiag_sub fun μ _ hμ ↦ by
            rw [hp_supp η μ hμ, Polynomial.eval_zero, zero_mul],
          Finset.sum_image (fun _ _ _ _ hab ↦ Nat.cast_injective hab)]
      simp_rw [hext]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [p, Polynomial.eval_finsetSum, Finset.sum_mul]
    · by_cases hn : n < (avoidStates v k).card
      · have hn' : n < Fintype.card ↥(avoidStates v k) := hm_eq.symm ▸ hn
        simp only [hn, hn', ↓reduceDIte, c]
        rfl
      · have hn' : ¬ n < Fintype.card ↥(avoidStates v k) := hm_eq.symm ▸ hn
        simp only [hn, hn', ↓reduceDIte, Finset.sum_const_zero]
  refine ⟨p, c, hp_deg_all, hall, fun n hn ↦ ?_⟩
  rw [hall n]; simp [not_lt.mpr hn]

private lemma card_exactOccWords_zero_of_lt_toFinset_card {v : List α} {k : ℕ}
    (hkd : k < v.toFinset.card) (n : ℕ) :
    (exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card = k ^ n := by
  have heq : exactOccWords v 0 (Finset.univ : Finset (Fin k)) n =
      wordsOn (Finset.univ : Finset (Fin k)) n := by
    ext w; simp only [mem_exactOccWords, ← avoidsWordPattern_def, and_iff_left_iff_imp]
    intro _; by_contra hnot
    obtain ⟨u, _⟩ := not_avoidsWordPattern_iff_exists_instance_sublist.mp hnot
    have := card_toFinset_of_mem_patternInstances u.2
    have : u.1.toFinset.card ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    omega
  rw [heq, card_wordsOn, Finset.card_univ, Fintype.card_fin]

/-- Exact rational polynomial-exponential inclusion-exclusion representation for `v`-avoiding
permutations (`r = 0`), valid for every nonempty `v` and all `1 ≤ n`, with explicit finite
transient `t k n` vanishing whenever `k < v.toFinset.card` or `(avoidStates v k).card ≤ n`. -/
theorem exists_poly_exp_card_exactOccPerm_zero {v : List α} (hv : v ≠ []) :
    ∃ (p : ℕ → ℕ → ℚ[X]) (t : ℕ → ℕ → ℚ),
      (∀ k j, 1 ≤ k → (p k j).natDegree < (avoidStates v k).card ∨ p k j = 0) ∧
      (∀ k n, (k < v.toFinset.card ∨ (avoidStates v k).card ≤ n) → t k n = 0) ∧
      (∀ k n : ℕ, 1 ≤ k →
        ((exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card : ℚ) =
          (∑ j ∈ Finset.Ico 1 v.toFinset.card, (p k j).eval (n : ℚ) * (j : ℚ) ^ n) + t k n) ∧
      (∀ n : ℕ, 1 ≤ n →
        ((exactOccPerm v 0 n).card : ℚ) =
          (∑ j ∈ Finset.Ico 1 v.toFinset.card,
            (∑ k ∈ Finset.Icc 1 n,
              (-1 : ℚ) ^ (n - k) * (n.choose k : ℚ) * (p k j).eval (n : ℚ)) * (j : ℚ) ^ n) +
            ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (n - k) * (n.choose k : ℚ) * t k n) := by
  have hrow : ∀ k : ℕ,
      ∃ (pk : ℕ → ℚ[X]) (tk : ℕ → ℚ),
        (1 ≤ k → ∀ j, (pk j).natDegree < (avoidStates v k).card ∨ pk j = 0) ∧
        (∀ n, (k < v.toFinset.card ∨ (avoidStates v k).card ≤ n) → tk n = 0) ∧
        (1 ≤ k → ∀ n : ℕ,
          ((exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card : ℚ) =
            (∑ j ∈ Finset.Ico 1 v.toFinset.card, (pk j).eval (n : ℚ) * (j : ℚ) ^ n) + tk n) := by
    intro k
    by_cases hdk : v.toFinset.card ≤ k
    · obtain ⟨pk, ck, hdeg, hall, _⟩ := exists_poly_exp_card_exactOccWords_zero_all hv hdk
      refine ⟨pk, fun n ↦ if h : n < (avoidStates v k).card then ck ⟨n, h⟩ else 0,
        fun _ ↦ hdeg, fun n hn ↦ ?_, fun _ ↦ hall⟩
      rcases hn with hlt | hge
      · omega
      · simp [not_lt.mpr hge]
    · have hkd : k < v.toFinset.card := not_le.mp hdk
      refine ⟨fun j ↦ if j = k then 1 else 0, fun _ ↦ 0, fun _ j ↦ ?_, fun _ _ ↦ rfl,
        fun hk1 n ↦ ?_⟩
      · by_cases hjk : j = k
        · left
          have hm_pos : 0 < (avoidStates v k).card :=
            Finset.card_pos.mpr ⟨_, emptyState_mem_avoidStates hv k⟩
          simp [hjk, hm_pos]
        · right; simp [hjk]
      · rw [add_zero, card_exactOccWords_zero_of_lt_toFinset_card hkd n, Nat.cast_pow]
        symm
        rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
          (fun hnot ↦ False.elim (hnot (Finset.mem_Ico.mpr ⟨hk1, hkd⟩)))]
        simp
  choose p t hp_deg ht_zero hword using hrow
  refine ⟨p, t, fun k j hk ↦ hp_deg k hk j, ht_zero, fun k n hk ↦ hword k hk n, fun n hn ↦ ?_⟩
  have halt : ((exactOccPerm v 0 n).card : ℚ) =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (n - k) * (n.choose k : ℚ) *
        ((exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card : ℚ) := by
    simpa [Int.cast_sum] using
      congrArg (Int.cast (R := ℚ)) (card_exactOccPerm_eq_alt_sum v 0 hn)
  rw [halt]
  have hsub : ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (n - k) * (n.choose k : ℚ) *
        ((exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card : ℚ) =
      ∑ k ∈ Finset.Icc 1 n,
        ((∑ j ∈ Finset.Ico 1 v.toFinset.card,
            (-1 : ℚ) ^ (n - k) * (n.choose k : ℚ) * (p k j).eval (n : ℚ) * (j : ℚ) ^ n) +
          (-1 : ℚ) ^ (n - k) * (n.choose k : ℚ) * t k n) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [hword k (Finset.mem_Icc.mp hk).1 n, mul_add, Finset.mul_sum]
      exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [hsub, Finset.sum_add_distrib]
  congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul ..).symm

end PolyExpFormulas

section Witnesses

/-- Concrete witnesses instantiating `automatonTransitionMatrix` (`P(ξ^ε, ξ^ε) = 1 / 3` for
`v = [0, 1]` over `Fin 3`), unconditional `r = 1` growth-rate limit `1` for `[0, 1]` over `Fin 3`,
and `d = 1` growth-rate limit `0` for `[0, 0]` over `Fin 2` at `r = 1`. -/
theorem markovAsymptotics_witnesses :
    automatonTransitionMatrix ([0, 1] : List (Fin 2)) 3
        (emptyState ([0, 1] : List (Fin 2)) 3) (emptyState ([0, 1] : List (Fin 2)) 3) =
        (1 : ℝ) / 3 ∧
      Filter.Tendsto
        (fun n : ℕ ↦
          ((exactOccWords ([0, 1] : List (Fin 2)) 1 (Finset.univ : Finset (Fin 3)) n).card : ℝ) ^
            ((n : ℝ)⁻¹))
        Filter.atTop (nhds (1 : ℝ)) ∧
      Filter.Tendsto
        (fun n : ℕ ↦
          ((exactOccWords ([0, 0] : List (Fin 1)) 1 (Finset.univ : Finset (Fin 2)) n).card : ℝ) ^
            ((n : ℝ)⁻¹))
        Filter.atTop (nhds (0 : ℝ)) := by
  have hd01 : ([0, 1] : List (Fin 2)).toFinset.card = 2 := by decide
  have hd00 : ([0, 0] : List (Fin 1)).toFinset.card = 1 := by decide
  refine ⟨?_, ?_, tendsto_card_exactOccWords_rpow_of_toFinset_card_eq_one (by decide) hd00
    (by decide) 1⟩
  · have h := automatonTransitionMatrix_emptyState_diag
      (v := ([0, 1] : List (Fin 2))) (k := 3) (by decide) (by omega)
    rw [hd01] at h; simpa using h
  · have h := tendsto_card_exactOccWords_rpow_of_nodup
      (v := ([0, 1] : List (Fin 2))) (k := 3) (by decide) (by decide) (by omega) 1
    rw [hd01] at h; simpa using h

end Witnesses

end Papers.arxiv_2102_00443

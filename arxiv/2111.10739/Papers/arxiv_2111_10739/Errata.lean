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
# Formalization Notes: Counterexamples and Sharp Repairs

This module formalizes concrete counterexamples to two misprinted equations in Mario DeFranco,
*Verification of the Jacobian Conjecture for $d$-linear maps in two variables*
(`arXiv:2111.10739v1`), together with the sharp algebraic repair of the second equation, under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_10739.jacCoeff_one_fin_two`: closed-form formula for
  $J_{1, (m, d - 1 - m)}$ in two variables.
- `Papers.arxiv_2111_10739.literalGenCH1Sum`,
  `Papers.arxiv_2111_10739.literalGenCH1SumGuarded`,
  `Papers.arxiv_2111_10739.not_literal_generalizationCH_one_d1_n1`,
  `Papers.arxiv_2111_10739.not_literal_generalizationCH_one_d2_n2`,
  `Papers.arxiv_2111_10739.not_literal_generalizationCH_one_guarded_d2_n2`: counterexamples to
  the literal printed form of Eq. `` (both unguarded and guarded by
  $\alpha_1 \le \alpha$); the sharp repair is `generalizationCH_one` in `GenCayleyHamilton.lean`.
- `Papers.arxiv_2111_10739.eq21sRHS`, `Papers.arxiv_2111_10739.eq21s_repaired`,
  `Papers.arxiv_2111_10739.fernWeight_zero_mem_jacobianIdeal_of_eq21s`,
  `Papers.arxiv_2111_10739.not_literal_eq21s_sign`,
  `Papers.arxiv_2111_10739.not_literal_eq21s_u_one_v_zero`: sharp repair of Eq. ``,
  its ideal-membership corollary, and counterexamples to both the sign and the $(u, v)$ endpoints
  of the literal printed equation.

## Source correspondence

- `arXiv:2111.10739v1`, Section 2, Theorem ``,
  Eq. `` (`main.tex:171`): `literalGenCH1Sum`,
  `not_literal_generalizationCH_one_d1_n1`, `not_literal_generalizationCH_one_d2_n2`.
- `arXiv:2111.10739v1`, Section 3, Eq. `` (`main.tex:392-402`):
  `jacCoeff_one_fin_two`, `eq21sRHS`, `eq21s_repaired`,
  `fernWeight_zero_mem_jacobianIdeal_of_eq21s`, `not_literal_eq21s_sign`,
  `not_literal_eq21s_u_one_v_zero`.

## Formalization Notes

1. Eq. `` (`main.tex:171`) prints `k` instead of `n - k` in both
   $I(\alpha - \alpha_1, k)$ and $z(\mathrm{fern}_{d,k}, (u_0, u_n; \nu))$; the proof
   (`main.tex:190`) and `generalizationCH_one` use `n - k`.
2. Eq. `` (`main.tex:399-400`) prints $+z(\mathrm{fern}_{d,2}, (u, v; \nu))$ with a
   free endpoint $v$ instead of $-z(\mathrm{fern}_{d,2}, (1, u; \nu))$ (0-indexed:
   `-fernWeight d 0 u ν`).
-/

public section

namespace Papers.arxiv_2111_10739

/-! ### 1. Closed Form of $J_{1, \alpha}$ in Two Variables -/

section JacCoeffFinTwo

private lemma fin_two_ne_zero_iff (x : Fin 2) : x ≠ 0 ↔ x = 1 := by
  fin_cases x <;> decide

private lemma prod_aVar_eq_pow_of_card (d : ℕ) (r : Fin 2) (f : Fin (d - 1) → Fin 2) {m : ℕ}
    (hm : (Finset.univ.filter fun j : Fin (d - 1) ↦ f j = 0).card = m) :
    (∏ j : Fin (d - 1), aVar r (f j)) = aVar r 0 ^ m * aVar r 1 ^ (d - 1 - m) := by
  classical
  let S₀ : Finset (Fin (d - 1)) := Finset.univ.filter fun j ↦ f j = 0
  have hS₀ : S₀.card = m := hm
  have hcompl : S₀ᶜ.card = d - 1 - m := by
    rw [Finset.card_compl, Fintype.card_fin, hS₀]
  rw [← Finset.prod_mul_prod_compl S₀]
  have h0 : ∏ j ∈ S₀, aVar r (f j) = aVar r 0 ^ m := by
    calc ∏ j ∈ S₀, aVar r (f j) = ∏ _j ∈ S₀, aVar r 0 :=
          Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
      _ = aVar r 0 ^ m := by rw [Finset.prod_const, hS₀]
  have h1 : ∏ j ∈ S₀ᶜ, aVar r (f j) = aVar r 1 ^ (d - 1 - m) := by
    calc ∏ j ∈ S₀ᶜ, aVar r (f j) = ∏ _j ∈ S₀ᶜ, aVar r 1 :=
          Finset.prod_congr rfl fun j hj ↦ by
            have hne : f j ≠ 0 := by simpa [S₀] using hj
            rw [(fin_two_ne_zero_iff (f j)).mp hne]
      _ = aVar r 1 ^ (d - 1 - m) := by rw [Finset.prod_const, hcompl]
  rw [h0, h1]

private lemma levelCount_one_eq_card {d n : ℕ} (ν : LevelLabeling d n 1) (r : Fin n) :
    levelCount ν r = (Finset.univ.filter fun j : Fin (d - 1) ↦ ν 0 j = r).card := by
  classical
  rw [levelCount_def]
  refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rwa [Fin.eq_zero p.1] at hp
  · exact Prod.ext ((Fin.eq_zero p₁.1).trans (Fin.eq_zero p₂.1).symm) h
  · refine ⟨(0, j), ?_, rfl⟩
    simpa using hj

private lemma card_levelLabelingsOfComp_one_fin_two (d m : ℕ) :
    (levelLabelingsOfComp d ![m, d - 1 - m] 1).card = Nat.choose (d - 1) m := by
  classical
  have hcard : (Finset.powersetCard m (Finset.univ : Finset (Fin (d - 1)))).card =
      Nat.choose (d - 1) m := by
    rw [Finset.card_powersetCard, Finset.card_fin]
  rw [← hcard]
  symm
  refine Finset.card_bij (fun (A : Finset (Fin (d - 1))) _ (_ : Fin 1) j ↦
      if j ∈ A then (0 : Fin 2) else 1) (fun A hA ↦ ?_) (fun A₁ _ A₂ _ h ↦ ?_) (fun ν hν ↦ ?_)
  · rw [Finset.mem_powersetCard] at hA
    rw [mem_levelLabelingsOfComp_iff]
    intro r
    rw [levelCount_one_eq_card]
    fin_cases r
    · have hfilt : (Finset.univ.filter fun j : Fin (d - 1) ↦
          (if j ∈ A then (0 : Fin 2) else 1) = 0) = A := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hj <;> simp [hj]
      simpa [hfilt] using hA.2
    · have hfilt : (Finset.univ.filter fun j : Fin (d - 1) ↦
          (if j ∈ A then (0 : Fin 2) else 1) = 1) = Aᶜ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
        split_ifs with hj <;> simp [hj]
      change (Finset.univ.filter fun j : Fin (d - 1) ↦
        (if j ∈ A then (0 : Fin 2) else 1) = 1).card = d - 1 - m
      rw [hfilt, Finset.card_compl, Fintype.card_fin, hA.2]
  · ext j
    have hj := congrFun (congrFun h 0) j
    by_cases h1 : j ∈ A₁ <;> by_cases h2 : j ∈ A₂ <;> simp [h1, h2] at hj ⊢
  · refine ⟨Finset.univ.filter fun j : Fin (d - 1) ↦ ν 0 j = 0, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      have h0 := mem_levelLabelingsOfComp_iff.mp hν 0
      rwa [levelCount_one_eq_card] at h0
    · funext i j
      rw [Fin.eq_zero i]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hj
      · exact hj.symm
      · exact ((fin_two_ne_zero_iff (ν 0 j)).mp hj).symm

private lemma sum_permLabelWeight_singleton_fin_two (d m : ℕ) (r : Fin 2) :
    (∑ σ : Equiv.Perm ({r} : Finset (Fin 2)),
        ∑ ν ∈ levelLabelingsOfComp d ![m, d - 1 - m] 1,
          permLabelWeight d {r} (Finset.card_singleton r) σ ν) =
      -((Nat.choose (d - 1) m : CoeffRing 2) *
        (aVar r r * (aVar r 0 ^ m * aVar r 1 ^ (d - 1 - m)))) := by
  classical
  have hσ_univ : (Finset.univ : Finset (Equiv.Perm ({r} : Finset (Fin 2)))) = {1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    refine Equiv.Perm.ext fun ⟨x, hx⟩ ↦ Subtype.ext ?_
    have hx' : x = r := Finset.mem_singleton.mp hx
    have hσx : (σ ⟨x, hx⟩).1 = r := Finset.mem_singleton.mp (σ ⟨x, hx⟩).2
    simpa [hx'] using hσx
  rw [hσ_univ, Finset.sum_singleton]
  have hterm : ∀ ν ∈ levelLabelingsOfComp d ![m, d - 1 - m] 1,
      permLabelWeight d {r} (Finset.card_singleton r) 1 ν =
        -(aVar r r * (aVar r 0 ^ m * aVar r 1 ^ (d - 1 - m))) := by
    intro ν hν
    rw [permLabelWeight_def, numCycles_one, Fintype.card_coe, Finset.card_singleton, pow_one,
      Fin.prod_univ_one]
    have hemb : ({r} : Finset (Fin 2)).orderEmbOfFin (Finset.card_singleton r) 0 = r :=
      Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem {r} (Finset.card_singleton r) 0)
    have h0 : (Finset.univ.filter fun j : Fin (d - 1) ↦ ν 0 j = 0).card = m := by
      simpa [levelCount_one_eq_card] using mem_levelLabelingsOfComp_iff.mp hν 0
    simp only [Equiv.Perm.one_apply, hemb]
    rw [prod_aVar_eq_pow_of_card d r (ν 0) h0]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_levelLabelingsOfComp_one_fin_two d m,
    nsmul_eq_mul]
  ring

/-- Closed-form formula for the degree-`1` combinatorial Jacobian coefficient in two variables:
$J_{1, (m, d - 1 - m)} = -\binom{d - 1}{m} \left(a_{0,0}^{m + 1} a_{0,1}^{d - 1 - m} +
a_{1,0}^m a_{1,1}^{d - 1 - m + 1}\right)$. -/
theorem jacCoeff_one_fin_two (d m : ℕ) :
    jacCoeff d 1 ![m, d - 1 - m] =
      -((Nat.choose (d - 1) m : CoeffRing 2) *
        (aVar 0 0 ^ (m + 1) * aVar 0 1 ^ (d - 1 - m) +
          aVar 1 0 ^ m * aVar 1 1 ^ (d - 1 - m + 1))) := by
  classical
  rw [jacCoeff_def]
  have huniv : (Finset.univ : Finset {S : Finset (Fin 2) // S.card = 1}) =
      {⟨{0}, Finset.card_singleton 0⟩, ⟨{1}, Finset.card_singleton 1⟩} := by
    ext ⟨S, hS⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff]
    rcases Finset.card_eq_one.mp hS with ⟨r, rfl⟩
    fin_cases r
    · left; rfl
    · right; rfl
  have hne : (⟨{0}, Finset.card_singleton 0⟩ : {S : Finset (Fin 2) // S.card = 1}) ≠
      ⟨{1}, Finset.card_singleton 1⟩ := by
    intro h
    have hval : ({0} : Finset (Fin 2)) = {1} := congrArg Subtype.val h
    have h01 : (0 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by
      rw [← hval]; exact Finset.mem_singleton_self 0
    simp at h01
  rw [huniv, Finset.sum_pair hne, sum_permLabelWeight_singleton_fin_two d m 0,
    sum_permLabelWeight_singleton_fin_two d m 1]
  ring

end JacCoeffFinTwo

/-! ### 2. Erratum 1: Literal Printed Sum of the First Generalized Cayley--Hamilton Identity -/

section ErratumOne

/-- The literal printed alternating fern--Jacobian sum in which both the level-labeling count and
the fern height use `k` instead of `n - k`. The sharp repair is `generalizationCH_one` in
`GenCayleyHamilton.lean`. -/
noncomputable def literalGenCH1Sum (d n : ℕ) (u₀ uₙ : Fin n) (α : Fin n → ℕ) : CoeffRing n :=
  ∑ k ∈ Finset.range (n + 1), ∑ α₁ ∈ compositions (k * (d - 1)) n,
    ∑ ν ∈ levelLabelingsOfComp d (α - α₁) k, fernWeight d u₀ uₙ ν * jacCoeff d k α₁

/-- Definitional expansion of `Papers.arxiv_2111_10739.literalGenCH1Sum`. -/
theorem literalGenCH1Sum_def (d n : ℕ) (u₀ uₙ : Fin n) (α : Fin n → ℕ) :
    literalGenCH1Sum d n u₀ uₙ α =
      ∑ k ∈ Finset.range (n + 1), ∑ α₁ ∈ compositions (k * (d - 1)) n,
        ∑ ν ∈ levelLabelingsOfComp d (α - α₁) k, fernWeight d u₀ uₙ ν * jacCoeff d k α₁ := by
  rw [literalGenCH1Sum]

/-- Pointwise-guarded (`α₁ ≤ α`) variant of `literalGenCH1Sum`, avoiding truncated `ℕ` subtraction
in `α - α₁`. -/
noncomputable def literalGenCH1SumGuarded (d n : ℕ) (u₀ uₙ : Fin n) (α : Fin n → ℕ) :
    CoeffRing n :=
  ∑ k ∈ Finset.range (n + 1), ∑ α₁ ∈ (compositions (k * (d - 1)) n).filter (· ≤ α),
    ∑ ν ∈ levelLabelingsOfComp d (α - α₁) k, fernWeight d u₀ uₙ ν * jacCoeff d k α₁

/-- Definitional expansion of `Papers.arxiv_2111_10739.literalGenCH1SumGuarded`. -/
theorem literalGenCH1SumGuarded_def (d n : ℕ) (u₀ uₙ : Fin n) (α : Fin n → ℕ) :
    literalGenCH1SumGuarded d n u₀ uₙ α =
      ∑ k ∈ Finset.range (n + 1), ∑ α₁ ∈ (compositions (k * (d - 1)) n).filter (· ≤ α),
        ∑ ν ∈ levelLabelingsOfComp d (α - α₁) k, fernWeight d u₀ uₙ ν * jacCoeff d k α₁ := by
  rw [literalGenCH1SumGuarded]

private lemma levelLabelingsOfComp_zero_zero (d n : ℕ) :
    levelLabelingsOfComp d (0 : Fin n → ℕ) 0 = {Fin.elim0} := by
  ext ν
  simp only [mem_levelLabelingsOfComp_iff, levelCount_def, Pi.zero_apply, Finset.mem_singleton]
  refine ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i, fun _ _ ↦ ?_⟩
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun p _ ↦ Fin.elim0 p.1

private lemma compositions_one_fin_two :
    compositions 1 2 = {![1, 0], ![0, 1]} := by
  ext α
  simp only [mem_compositions_iff, Fin.sum_univ_two, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    by_cases h0 : α 0 = 0
    · right
      ext i
      fin_cases i
      · simpa using h0
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; omega
    · left
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]; omega
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; omega
  · rintro (rfl | rfl) <;> norm_num

private lemma levelLabelingsOfComp_one_zero_fin_two :
    levelLabelingsOfComp 2 ![1, 0] 1 = {fun _ _ ↦ 0} := by
  ext ν
  simp only [mem_levelLabelingsOfComp_iff, Finset.mem_singleton]
  constructor
  · intro h
    have h0 : (Finset.univ.filter fun j : Fin 1 ↦ ν 0 j = 0).card = 1 := by
      simpa [levelCount_one_eq_card] using h 0
    have hmem : (0 : Fin 1) ∈ Finset.univ.filter fun j : Fin 1 ↦ ν 0 j = 0 := by
      rcases Finset.card_eq_one.mp h0 with ⟨j, hj⟩
      rw [hj, Fin.eq_zero j]; exact Finset.mem_singleton_self 0
    have hval : ν 0 0 = 0 := (Finset.mem_filter.mp hmem).2
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j, hval]
  · rintro rfl r
    rw [levelCount_one_eq_card]
    fin_cases r <;> decide

private lemma evalMatrix_one_jacCoeff_two_of_zero_two {α₁ : Fin 2 → ℕ}
    (h0 : α₁ 0 = 0) :
    evalMatrix (1 : Matrix (Fin 2) (Fin 2) ℚ) (jacCoeff 2 2 α₁) = 0 := by
  classical
  rw [jacCoeff_def, map_sum]
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun ρ hρ ↦ ?_
  have hemb0 : S.1.orderEmbOfFin S.2 0 = 0 := by
    have hlt : S.1.orderEmbOfFin S.2 0 < S.1.orderEmbOfFin S.2 1 :=
      (S.1.orderEmbOfFin S.2).strictMono (by decide)
    have hlt_val : (S.1.orderEmbOfFin S.2 0).1 < (S.1.orderEmbOfFin S.2 1).1 := hlt
    have hbound : (S.1.orderEmbOfFin S.2 1).1 < 2 := (S.1.orderEmbOfFin S.2 1).2
    exact Fin.ext (by omega)
  have hρ00 : ρ 0 0 = 1 := by
    have hc0 : levelCount ρ 0 = 0 := (mem_levelLabelingsOfComp_iff.mp hρ 0).trans h0
    rw [levelCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc0
    exact (fin_two_ne_zero_iff (ρ 0 0)).mp (hc0 (Finset.mem_univ ((0 : Fin 2), (0 : Fin 1))))
  have hzero_fac : evalMatrix (1 : Matrix (Fin 2) (Fin 2) ℚ)
      (aVar (S.1.orderEmbOfFin S.2 0) (ρ 0 0)) = 0 := by
    rw [hemb0, hρ00, evalMatrix_aVar]; decide
  rw [permLabelWeight_def, map_mul, map_prod, Fin.prod_univ_two, map_mul, map_prod,
    Fin.prod_univ_one, hzero_fac, mul_zero, zero_mul, mul_zero]

private lemma evalMatrix_one_k1_term :
    evalMatrix (1 : Matrix (Fin 2) (Fin 2) ℚ)
      (∑ ν ∈ levelLabelingsOfComp 2 (![2, 0] - ![1, 0]) 1,
        fernWeight 2 (0 : Fin 2) (0 : Fin 2) ν * jacCoeff 2 1 ![1, 0]) = -1 := by
  have hsub : (![2, 0] : Fin 2 → ℕ) - ![1, 0] = ![1, 0] := by
    ext i; fin_cases i <;> rfl
  rw [hsub, levelLabelingsOfComp_one_zero_fin_two, Finset.sum_singleton, fernWeight_one,
    Fin.prod_univ_one]
  have hjac := jacCoeff_one_fin_two 2 1
  have hcomp : (![1, 2 - 1 - 1] : Fin 2 → ℕ) = ![1, 0] := by
    ext i; fin_cases i <;> rfl
  rw [hcomp] at hjac
  rw [hjac]
  simp only [map_mul, map_neg, map_add, map_pow, map_natCast, evalMatrix_aVar,
    Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
  norm_num

/-- Counterexample (`d = 1, n = 1`) to the literal printed form of the first generalized
Cayley--Hamilton identity: `![0]` lies in `compositions (1 * (1 - 1)) 1`, yet `literalGenCH1Sum`
evaluates to `1 ≠ 0` at the zero `1 × 1` matrix. The sharp repair is `generalizationCH_one` in
`GenCayleyHamilton.lean`. -/
theorem not_literal_generalizationCH_one_d1_n1 :
    (![0] : Fin 1 → ℕ) ∈ compositions (1 * (1 - 1)) 1 ∧
      literalGenCH1Sum 1 1 (0 : Fin 1) (0 : Fin 1) ![0] ≠ 0 := by
  refine ⟨by rw [mem_compositions_iff]; simp, fun hzero ↦ ?_⟩
  have hev : evalMatrix (0 : Matrix (Fin 1) (Fin 1) ℚ)
      (literalGenCH1Sum 1 1 (0 : Fin 1) (0 : Fin 1) ![0]) = 1 := by
    rw [literalGenCH1Sum_def, Finset.sum_range_succ, Finset.sum_range_one, map_add]
    have hk0 : evalMatrix (0 : Matrix (Fin 1) (Fin 1) ℚ)
        (∑ α₁ ∈ compositions (0 * (1 - 1)) 1,
          ∑ ν ∈ levelLabelingsOfComp 1 ((![0] : Fin 1 → ℕ) - α₁) 0,
            fernWeight 1 (0 : Fin 1) (0 : Fin 1) ν * jacCoeff 1 0 α₁) = 1 := by
      have hsub : (![0] : Fin 1 → ℕ) - (0 : Fin 1 → ℕ) = 0 := by
        ext i; rw [Fin.eq_zero i]; rfl
      rw [Nat.zero_mul, compositions_zero, Finset.sum_singleton, hsub,
        levelLabelingsOfComp_zero_zero, Finset.sum_singleton, fernWeight_zero, jacCoeff_zero]
      simp
    have hk1 : evalMatrix (0 : Matrix (Fin 1) (Fin 1) ℚ)
        (∑ α₁ ∈ compositions (1 * (1 - 1)) 1,
          ∑ ν ∈ levelLabelingsOfComp 1 ((![0] : Fin 1 → ℕ) - α₁) 1,
            fernWeight 1 (0 : Fin 1) (0 : Fin 1) ν * jacCoeff 1 1 α₁) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun α₁ _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_eq_zero fun ν _ ↦ ?_
      rw [fernWeight_one, map_mul, map_mul, evalMatrix_aVar]
      simp
    rw [hk0, hk1, add_zero]
  rw [hzero, map_zero] at hev
  exact zero_ne_one hev

/-- Counterexample (`d = 2, n = 2`) to the literal printed form of the first generalized
Cayley--Hamilton identity: `![2, 0]` lies in `compositions (2 * (2 - 1)) 2`, yet
`literalGenCH1Sum` evaluates to `-1 ≠ 0` at the `2 × 2` identity matrix. The sharp repair is
`generalizationCH_one` in `GenCayleyHamilton.lean`. -/
theorem not_literal_generalizationCH_one_d2_n2 :
    (![2, 0] : Fin 2 → ℕ) ∈ compositions (2 * (2 - 1)) 2 ∧
      literalGenCH1Sum 2 2 (0 : Fin 2) (0 : Fin 2) ![2, 0] ≠ 0 := by
  refine ⟨by rw [mem_compositions_iff, Fin.sum_univ_two]; norm_num, fun hzero ↦ ?_⟩
  have hev : evalMatrix (1 : Matrix (Fin 2) (Fin 2) ℚ)
      (literalGenCH1Sum 2 2 (0 : Fin 2) (0 : Fin 2) ![2, 0]) = -1 := by
    rw [literalGenCH1Sum_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      map_add, map_add]
    have hk0 : evalMatrix (1 : Matrix (Fin 2) (Fin 2) ℚ)
        (∑ α₁ ∈ compositions (0 * (2 - 1)) 2,
          ∑ ν ∈ levelLabelingsOfComp 2 ((![2, 0] : Fin 2 → ℕ) - α₁) 0,
            fernWeight 2 (0 : Fin 2) (0 : Fin 2) ν * jacCoeff 2 0 α₁) = 0 := by
      rw [Nat.zero_mul, compositions_zero, Finset.sum_singleton, map_sum]
      refine Finset.sum_eq_zero fun ν hν ↦ ?_
      have hmem := mem_compositions_iff.mp (mem_compositions_of_mem_levelLabelingsOfComp hν)
      rw [Fin.sum_univ_two] at hmem
      simp at hmem
    have hk1 : evalMatrix (1 : Matrix (Fin 2) (Fin 2) ℚ)
        (∑ α₁ ∈ compositions (1 * (2 - 1)) 2,
          ∑ ν ∈ levelLabelingsOfComp 2 ((![2, 0] : Fin 2 → ℕ) - α₁) 1,
            fernWeight 2 (0 : Fin 2) (0 : Fin 2) ν * jacCoeff 2 1 α₁) = -1 := by
      have hne : (![1, 0] : Fin 2 → ℕ) ≠ ![0, 1] := fun h ↦ by
        have := congrFun h 0; simp at this
      rw [show 1 * (2 - 1) = 1 by rfl, compositions_one_fin_two, Finset.sum_pair hne, map_add]
      have h01 : evalMatrix (1 : Matrix (Fin 2) (Fin 2) ℚ)
          (∑ ν ∈ levelLabelingsOfComp 2 ((![2, 0] : Fin 2 → ℕ) - ![0, 1]) 1,
            fernWeight 2 (0 : Fin 2) (0 : Fin 2) ν * jacCoeff 2 1 ![0, 1]) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun ν hν ↦ ?_
        have hmem := mem_compositions_iff.mp (mem_compositions_of_mem_levelLabelingsOfComp hν)
        rw [Fin.sum_univ_two] at hmem
        simp at hmem
      rw [evalMatrix_one_k1_term, h01, add_zero]
    have hk2 : evalMatrix (1 : Matrix (Fin 2) (Fin 2) ℚ)
        (∑ α₁ ∈ compositions (2 * (2 - 1)) 2,
          ∑ ν ∈ levelLabelingsOfComp 2 ((![2, 0] : Fin 2 → ℕ) - α₁) 2,
            fernWeight 2 (0 : Fin 2) (0 : Fin 2) ν * jacCoeff 2 2 α₁) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun α₁ _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_eq_zero fun ν hν ↦ ?_
      have hmem := mem_compositions_iff.mp (mem_compositions_of_mem_levelLabelingsOfComp hν)
      rw [Fin.sum_univ_two] at hmem
      have hα₁0 : α₁ 0 = 0 := by simp at hmem; omega
      rw [map_mul, evalMatrix_one_jacCoeff_two_of_zero_two hα₁0, mul_zero]
    rw [hk0, hk1, hk2, zero_add, add_zero]
  rw [hzero, map_zero] at hev
  norm_num at hev

/-- Guarded counterexample (`d = 2, n = 2`) showing that restricting the literal printed sum to
`α₁ ≤ α` (eliminating truncated `ℕ`-subtraction) still evaluates to `-1 ≠ 0` at the `2 × 2`
identity matrix. -/
theorem not_literal_generalizationCH_one_guarded_d2_n2 :
    (![2, 0] : Fin 2 → ℕ) ∈ compositions (2 * (2 - 1)) 2 ∧
      literalGenCH1SumGuarded 2 2 (0 : Fin 2) (0 : Fin 2) ![2, 0] ≠ 0 := by
  refine ⟨by rw [mem_compositions_iff, Fin.sum_univ_two]; norm_num, fun hzero ↦ ?_⟩
  have hev : evalMatrix (1 : Matrix (Fin 2) (Fin 2) ℚ)
      (literalGenCH1SumGuarded 2 2 (0 : Fin 2) (0 : Fin 2) ![2, 0]) = -1 := by
    rw [literalGenCH1SumGuarded_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, map_add, map_add]
    have hk0 : evalMatrix (1 : Matrix (Fin 2) (Fin 2) ℚ)
        (∑ α₁ ∈ (compositions (0 * (2 - 1)) 2).filter (· ≤ ![2, 0]),
          ∑ ν ∈ levelLabelingsOfComp 2 ((![2, 0] : Fin 2 → ℕ) - α₁) 0,
            fernWeight 2 (0 : Fin 2) (0 : Fin 2) ν * jacCoeff 2 0 α₁) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun α₁ hα₁ ↦ ?_
      rw [Finset.mem_filter, Nat.zero_mul, compositions_zero, Finset.mem_singleton] at hα₁
      rw [hα₁.1, map_sum]
      refine Finset.sum_eq_zero fun ν hν ↦ ?_
      have hmem := mem_compositions_iff.mp (mem_compositions_of_mem_levelLabelingsOfComp hν)
      rw [Fin.sum_univ_two] at hmem; simp at hmem
    have hk1 : evalMatrix (1 : Matrix (Fin 2) (Fin 2) ℚ)
        (∑ α₁ ∈ (compositions (1 * (2 - 1)) 2).filter (· ≤ ![2, 0]),
          ∑ ν ∈ levelLabelingsOfComp 2 ((![2, 0] : Fin 2 → ℕ) - α₁) 1,
            fernWeight 2 (0 : Fin 2) (0 : Fin 2) ν * jacCoeff 2 1 α₁) = -1 := by
      have hfilt : (compositions (1 * (2 - 1)) 2).filter (· ≤ (![2, 0] : Fin 2 → ℕ)) =
          {![1, 0]} := by
        ext α₁
        rw [Finset.mem_filter, show 1 * (2 - 1) = 1 by rfl, compositions_one_fin_two,
          Finset.mem_insert, Finset.mem_singleton, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hle⟩
          · rfl
          · exfalso
            have h1 := hle 1
            simp at h1
        · rintro rfl
          refine ⟨Or.inl rfl, fun i ↦ ?_⟩
          fin_cases i <;> decide
      rw [hfilt, Finset.sum_singleton, evalMatrix_one_k1_term]
    have hk2 : evalMatrix (1 : Matrix (Fin 2) (Fin 2) ℚ)
        (∑ α₁ ∈ (compositions (2 * (2 - 1)) 2).filter (· ≤ ![2, 0]),
          ∑ ν ∈ levelLabelingsOfComp 2 ((![2, 0] : Fin 2 → ℕ) - α₁) 2,
            fernWeight 2 (0 : Fin 2) (0 : Fin 2) ν * jacCoeff 2 2 α₁) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun α₁ hα₁ ↦ ?_
      rw [Finset.mem_filter, mem_compositions_iff, Fin.sum_univ_two] at hα₁
      have hα₁_le := hα₁.2
      have h0 : α₁ 0 ≤ 2 := by simpa using hα₁_le 0
      have h1 : α₁ 1 ≤ 0 := by simpa using hα₁_le 1
      have hα₁0 : α₁ 0 = 2 := by omega
      rw [map_sum]
      refine Finset.sum_eq_zero fun ν hν ↦ ?_
      have hmem := mem_compositions_iff.mp (mem_compositions_of_mem_levelLabelingsOfComp hν)
      rw [Fin.sum_univ_two] at hmem
      simp [hα₁0] at hmem
    rw [hk0, hk1, hk2, zero_add, add_zero]
  rw [hzero, map_zero] at hev
  norm_num at hev

end ErratumOne

/-! ### 3. Erratum 2: Exact Repair and Counterexamples for the Two-Variable Height-2 Relation -/

section ErratumTwo

/-- Right-hand side of the two-variable height-`2` Jacobian relation, translated verbatim to
0-indexed coordinates (`Fin 2`). -/
noncomputable def eq21sRHS (d : ℕ) (u : Fin 2) (α₁ α₂ : Fin 2 → ℕ) : CoeffRing 2 :=
  let δ : ℕ := if u = 1 then 1 else 0
  let α₁' : Fin 2 → ℕ := ![α₁ 0 - δ, α₁ 1 + δ]
  let α₁'' : Fin 2 → ℕ := ![α₁ 0 - 1, α₁ 1 + 1]
  MvPolynomial.C ((Nat.choose (d - 1) (α₁ 0 - 1) : ℚ)⁻¹) *
      (aVar 1 u * aVar 1 0 ^ α₂ 0 * aVar 1 1 ^ α₂ 1) * jacCoeff d 1 α₁'' -
    MvPolynomial.C ((Nat.choose (d - 1) (α₁ 1 + δ) : ℚ)⁻¹) *
      (aVar 1 1 * aVar 1 0 ^ α₂ 0 * aVar 1 1 ^ α₂ 1) * jacCoeff d 1 α₁' +
    MvPolynomial.C ((Nat.choose (d - 1) (α₂ 0) : ℚ)⁻¹) *
      (aVar 0 u * aVar 0 0 ^ α₁ 0 * aVar 0 1 ^ α₁ 1) * jacCoeff d 1 α₂

/-- Definitional expansion of `Papers.arxiv_2111_10739.eq21sRHS`. -/
theorem eq21sRHS_def (d : ℕ) (u : Fin 2) (α₁ α₂ : Fin 2 → ℕ) :
    eq21sRHS d u α₁ α₂ =
      let δ : ℕ := if u = 1 then 1 else 0
      let α₁' : Fin 2 → ℕ := ![α₁ 0 - δ, α₁ 1 + δ]
      let α₁'' : Fin 2 → ℕ := ![α₁ 0 - 1, α₁ 1 + 1]
      MvPolynomial.C ((Nat.choose (d - 1) (α₁ 0 - 1) : ℚ)⁻¹) *
          (aVar 1 u * aVar 1 0 ^ α₂ 0 * aVar 1 1 ^ α₂ 1) * jacCoeff d 1 α₁'' -
        MvPolynomial.C ((Nat.choose (d - 1) (α₁ 1 + δ) : ℚ)⁻¹) *
          (aVar 1 1 * aVar 1 0 ^ α₂ 0 * aVar 1 1 ^ α₂ 1) * jacCoeff d 1 α₁' +
        MvPolynomial.C ((Nat.choose (d - 1) (α₂ 0) : ℚ)⁻¹) *
          (aVar 0 u * aVar 0 0 ^ α₁ 0 * aVar 0 1 ^ α₁ 1) * jacCoeff d 1 α₂ := by
  rw [eq21sRHS]

private lemma C_inv_natCast_mul_natCast {n k : ℕ} (hk : k ≠ 0) :
    (MvPolynomial.C ((k : ℚ)⁻¹) : CoeffRing n) * (k : CoeffRing n) = 1 := by
  rw [show (k : CoeffRing n) = MvPolynomial.C (k : ℚ) by simp, ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk), map_one]

private lemma choose_ne_zero_of_le {n k : ℕ} (hk : k ≤ n) : Nat.choose n k ≠ 0 :=
  Nat.ne_of_gt (Nat.choose_pos hk)

private lemma mul_neg_cancel {n : ℕ} {a b c d : CoeffRing n} (hab : a * b = 1) :
    a * c * -(b * d) = -(c * d) := by
  calc a * c * -(b * d) = -((a * b) * (c * d)) := by ring
    _ = -(c * d) := by rw [hab, one_mul]

/-- Sharp repair of the two-variable height-`2` Jacobian relation: for compositions
`α₁, α₂ ∈ compositions (d - 1) 2` with `1 ≤ α₁ 0` (which implies `2 ≤ d`), `u : Fin 2`, and a
`2`-level labeling `ν` whose levels have `α₁ 0` and `α₂ 0` occurrences of `0`, the right-hand side
`eq21sRHS d u α₁ α₂` equals `-fernWeight d 0 u ν`. -/
theorem eq21s_repaired {d : ℕ} {α₁ α₂ : Fin 2 → ℕ}
    (hα₁_comp : α₁ ∈ compositions (d - 1) 2) (hα₂_comp : α₂ ∈ compositions (d - 1) 2)
    (hα₁ : 1 ≤ α₁ 0) (u : Fin 2) {ν : LevelLabeling d 2 2}
    (hν0 : (Finset.univ.filter fun j : Fin (d - 1) ↦ ν 0 j = 0).card = α₁ 0)
    (hν1 : (Finset.univ.filter fun j : Fin (d - 1) ↦ ν 1 j = 0).card = α₂ 0) :
    -fernWeight d (0 : Fin 2) u ν = eq21sRHS d u α₁ α₂ := by
  have h1_sum : α₁ 0 + α₁ 1 = d - 1 := by
    simpa [Fin.sum_univ_two] using mem_compositions_iff.mp hα₁_comp
  have h2_sum : α₂ 0 + α₂ 1 = d - 1 := by
    simpa [Fin.sum_univ_two] using mem_compositions_iff.mp hα₂_comp
  obtain ⟨m₁, hm₁⟩ := Nat.exists_eq_add_of_le' hα₁
  set n₁ : ℕ := α₁ 1
  set m₂ : ℕ := α₂ 0
  set n₂ : ℕ := α₂ 1
  have hα₂_eq : α₂ = ![m₂, n₂] := by
    ext i; fin_cases i <;> simp [m₂, n₂]
  have hsub1 : d - 1 - (m₁ + 1) = n₁ := by omega
  have hsub1' : d - 1 - m₁ = n₁ + 1 := by omega
  have hsub2 : d - 1 - m₂ = n₂ := by omega
  have hjac_dd : jacCoeff d 1 ![m₁, n₁ + 1] =
      -((Nat.choose (d - 1) m₁ : CoeffRing 2) *
        (aVar 0 0 ^ (m₁ + 1) * aVar 0 1 ^ (n₁ + 1) +
          aVar 1 0 ^ m₁ * aVar 1 1 ^ (n₁ + 2))) := by
    simpa [hsub1'] using jacCoeff_one_fin_two d m₁
  have hjac_1 : jacCoeff d 1 ![m₁ + 1, n₁] =
      -((Nat.choose (d - 1) (m₁ + 1) : CoeffRing 2) *
        (aVar 0 0 ^ (m₁ + 2) * aVar 0 1 ^ n₁ +
          aVar 1 0 ^ (m₁ + 1) * aVar 1 1 ^ (n₁ + 1))) := by
    simpa [hsub1] using jacCoeff_one_fin_two d (m₁ + 1)
  have hjac_2 : jacCoeff d 1 ![m₂, n₂] =
      -((Nat.choose (d - 1) m₂ : CoeffRing 2) *
        (aVar 0 0 ^ (m₂ + 1) * aVar 0 1 ^ n₂ +
          aVar 1 0 ^ m₂ * aVar 1 1 ^ (n₂ + 1))) := by
    simpa [hsub2] using jacCoeff_one_fin_two d m₂
  have hc_m₁ : (MvPolynomial.C ((Nat.choose (d - 1) m₁ : ℚ)⁻¹) : CoeffRing 2) *
      (Nat.choose (d - 1) m₁ : CoeffRing 2) = 1 :=
    C_inv_natCast_mul_natCast (choose_ne_zero_of_le (by omega))
  have hc_m₁' : (MvPolynomial.C ((Nat.choose (d - 1) (m₁ + 1) : ℚ)⁻¹) : CoeffRing 2) *
      (Nat.choose (d - 1) (m₁ + 1) : CoeffRing 2) = 1 :=
    C_inv_natCast_mul_natCast (choose_ne_zero_of_le (by omega))
  have hc_m₂ : (MvPolynomial.C ((Nat.choose (d - 1) m₂ : ℚ)⁻¹) : CoeffRing 2) *
      (Nat.choose (d - 1) m₂ : CoeffRing 2) = 1 :=
    C_inv_natCast_mul_natCast (choose_ne_zero_of_le (by omega))
  have hsymm0 : Nat.choose (d - 1) n₁ = Nat.choose (d - 1) (m₁ + 1) := by
    rw [← hsub1, Nat.choose_symm (by omega)]
  have hsymm1 : Nat.choose (d - 1) (n₁ + 1) = Nat.choose (d - 1) m₁ := by
    rw [← hsub1', Nat.choose_symm (by omega)]
  have hfern : fernWeight d (0 : Fin 2) u ν =
      (aVar 0 0 * (aVar 0 0 ^ (m₁ + 1) * aVar 0 1 ^ n₁)) *
          (aVar 0 u * (aVar 0 0 ^ m₂ * aVar 0 1 ^ n₂)) +
        (aVar 0 1 * (aVar 0 0 ^ (m₁ + 1) * aVar 0 1 ^ n₁)) *
          (aVar 1 u * (aVar 1 0 ^ m₂ * aVar 1 1 ^ n₂)) := by
    rw [fernWeight_two, Fin.sum_univ_two]
    rw [prod_aVar_eq_pow_of_card d 0 (ν 0) (hm₁ ▸ hν0),
      prod_aVar_eq_pow_of_card d 0 (ν 1) hν1,
      prod_aVar_eq_pow_of_card d 1 (ν 1) hν1, hsub1, hsub2]
  rw [hfern, eq21sRHS_def]
  dsimp only
  rw [hm₁, show α₁ 1 = n₁ from rfl, show α₂ 0 = m₂ from rfl, show α₂ 1 = n₂ from rfl,
    Nat.add_sub_cancel, show α₂ = ![m₂, n₂] from hα₂_eq]
  fin_cases u
  · simp only [Fin.zero_eta, Fin.reduceEq, ↓reduceIte, Nat.sub_zero, Nat.add_zero, hsymm0]
    rw [hjac_dd, hjac_1, hjac_2, mul_neg_cancel hc_m₁, mul_neg_cancel hc_m₁',
      mul_neg_cancel hc_m₂]
    ring
  · simp only [Fin.mk_one, ↓reduceIte, Nat.add_sub_cancel, hsymm1]
    rw [hjac_dd, hjac_2, mul_neg_cancel hc_m₁, mul_neg_cancel hc_m₂]
    ring

/-- Ideal-membership corollary of `eq21s_repaired`: whenever `2 ≤ d` and the level-`0` labeling
tuple contains at least one `0`, `fernWeight d 0 u ν` belongs to `jacobianIdeal d 2`. -/
theorem fernWeight_zero_mem_jacobianIdeal_of_eq21s {d : ℕ} (hd : 2 ≤ d) {α₁ α₂ : Fin 2 → ℕ}
    (hα₁_comp : α₁ ∈ compositions (d - 1) 2) (hα₂_comp : α₂ ∈ compositions (d - 1) 2)
    (hα₁ : 1 ≤ α₁ 0) (u : Fin 2) {ν : LevelLabeling d 2 2}
    (hν0 : (Finset.univ.filter fun j : Fin (d - 1) ↦ ν 0 j = 0).card = α₁ 0)
    (hν1 : (Finset.univ.filter fun j : Fin (d - 1) ↦ ν 1 j = 0).card = α₂ 0) :
    fernWeight d (0 : Fin 2) u ν ∈ jacobianIdeal d 2 := by
  rw [← Ideal.neg_mem_iff, eq21s_repaired hα₁_comp hα₂_comp hα₁ u hν0 hν1, eq21sRHS_def]
  dsimp only
  refine Ideal.add_mem _ (Ideal.sub_mem _ ?_ ?_) ?_
  · exact Ideal.mul_mem_left _ _ (jacCoeff_mem_jacobianIdeal (by omega) le_rfl (by omega) _)
  · exact Ideal.mul_mem_left _ _ (jacCoeff_mem_jacobianIdeal (by omega) le_rfl (by omega) _)
  · exact Ideal.mul_mem_left _ _ (jacCoeff_mem_jacobianIdeal (by omega) le_rfl (by omega) _)

/-- Counterexample showing the overall sign error in the literal printed two-variable height-`2`
relation: at `d = 2`, `α₁ = α₂ = ![1, 0]`, `u = v = 0`, `ν = fun _ _ ↦ 0`, the left-hand side and
right-hand side evaluate to `1` and `-1` respectively at the `2 × 2` identity matrix. -/
theorem not_literal_eq21s_sign :
    fernWeight 2 (0 : Fin 2) (0 : Fin 2) (fun _ _ ↦ 0 : LevelLabeling 2 2 2) ≠
      eq21sRHS 2 0 ![1, 0] ![1, 0] := by
  intro heq
  have hcomp : (![1, 0] : Fin 2 → ℕ) ∈ compositions (2 - 1) 2 := by
    rw [mem_compositions_iff, Fin.sum_univ_two]; norm_num
  have hcard : (Finset.univ.filter fun j : Fin (2 - 1) ↦ (0 : Fin 2) = 0).card = 1 := by decide
  have hrep := eq21s_repaired (d := 2) hcomp hcomp (by simp) 0
    (ν := (fun _ _ ↦ 0 : LevelLabeling 2 2 2)) hcard hcard
  have hneg : fernWeight 2 (0 : Fin 2) (0 : Fin 2) (fun _ _ ↦ 0 : LevelLabeling 2 2 2) =
      -fernWeight 2 (0 : Fin 2) (0 : Fin 2) (fun _ _ ↦ 0 : LevelLabeling 2 2 2) :=
    heq.trans hrep.symm
  have hev := congrArg (evalMatrix (1 : Matrix (Fin 2) (Fin 2) ℚ)) hneg
  rw [fernWeight_two, Fin.sum_univ_two] at hev
  simp only [map_neg, map_add, map_mul, evalMatrix_aVar,
    Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at hev
  norm_num at hev

/-- Counterexample showing the endpoint-index error in the literal printed two-variable height-`2`
relation: at `d = 2`, `α₁ = α₂ = ![1, 0]`, `u = 1`, `v = 0`, `ν = fun _ _ ↦ 0`, neither
`fernWeight 2 1 0 ν` nor `-fernWeight 2 1 0 ν` equals `eq21sRHS 2 1 ![1, 0] ![1, 0]`. -/
theorem not_literal_eq21s_u_one_v_zero :
    fernWeight 2 (1 : Fin 2) (0 : Fin 2) (fun _ _ ↦ 0 : LevelLabeling 2 2 2) ≠
        eq21sRHS 2 1 ![1, 0] ![1, 0] ∧
      -fernWeight 2 (1 : Fin 2) (0 : Fin 2) (fun _ _ ↦ 0 : LevelLabeling 2 2 2) ≠
        eq21sRHS 2 1 ![1, 0] ![1, 0] := by
  let A : Matrix (Fin 2) (Fin 2) ℚ := ![![1, 1], ![0, 0]]
  have hcomp : (![1, 0] : Fin 2 → ℕ) ∈ compositions (2 - 1) 2 := by
    rw [mem_compositions_iff, Fin.sum_univ_two]; norm_num
  have hcard : (Finset.univ.filter fun j : Fin (2 - 1) ↦ (0 : Fin 2) = 0).card = 1 := by decide
  have hrep := eq21s_repaired (d := 2) hcomp hcomp (by simp) 1
    (ν := (fun _ _ ↦ 0 : LevelLabeling 2 2 2)) hcard hcard
  have hA_lhs : evalMatrix A
      (fernWeight 2 (1 : Fin 2) (0 : Fin 2) (fun _ _ ↦ 0 : LevelLabeling 2 2 2)) = 0 := by
    rw [fernWeight_two, Fin.sum_univ_two]
    simp only [map_add, map_mul, map_prod, evalMatrix_aVar]
    simp [A]
  have hA_rhs : evalMatrix A (eq21sRHS 2 1 ![1, 0] ![1, 0]) = -1 := by
    rw [← hrep, fernWeight_two, Fin.sum_univ_two]
    simp only [map_neg, map_add, map_mul, map_prod, evalMatrix_aVar]
    simp [A]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := congrArg (evalMatrix A) h
    rw [hA_lhs, hA_rhs] at this
    norm_num at this
  · have := congrArg (evalMatrix A) h
    rw [map_neg, hA_lhs, hA_rhs] at this
    norm_num at this

end ErratumTwo

end Papers.arxiv_2111_10739

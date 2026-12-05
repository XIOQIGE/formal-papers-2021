module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laia Amorós, Oleksandra Gasanova, Laura
   Jakobsson, "A machine learning approach to commutative algebra: Distinguishing table vs
   non-table ideals", arXiv:2109.11417, https://arxiv.org/abs/2109.11417. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11417.Algorithm

/-!
# Worked Classification Examples from §7

Formalization of all three worked examples from §7 of `arXiv:2109.11417v1`
(`main_arxiv2021-09-22.tex`, lines 1282–1424), including the non-table example with
`F(K) = ∅`, the parametric `0 < a < 6` example (`IsTableIdeal (ex6_2Ideal K a) ↔ a = 4`)
with its colon reduction and TikZ normal-form matrix, and the 5-variable `(4, 5)`-table
example with its colon chain and TikZ matrix.

## Main declarations

- `Papers.«arxiv-2109.11417».ex6_1Exps`, `Papers.«arxiv-2109.11417».ex6_1Ideal`,
  `Papers.«arxiv-2109.11417».ex6_1_possibleFirstVars_eq_empty`,
  `Papers.«arxiv-2109.11417».ex6_1Ideal_not_isTableIdeal`: §7 Example 7.1 (`L1282–1287`).
- `Papers.«arxiv-2109.11417».ex6_2Exps`, `Papers.«arxiv-2109.11417».ex6_2Ideal`,
  `Papers.«arxiv-2109.11417».ex6_2_colon_ideal`, `Papers.«arxiv-2109.11417».ex6_2Vars`,
  `Papers.«arxiv-2109.11417».ex6_2Table`,
  `Papers.«arxiv-2109.11417».ex6_2Ideal_isTableIdeal_iff`: §7 Example 7.2 (`L1288–1319`).
- `Papers.«arxiv-2109.11417».ex6_3Exps`, `Papers.«arxiv-2109.11417».ex6_3Ideal`,
  `Papers.«arxiv-2109.11417».ex6_3Table`, `Papers.«arxiv-2109.11417».ex6_3_isTableIdeal`,
  `Papers.«arxiv-2109.11417».ex6_3_isTableIdealFin_eq_true`: §7 Example 7.3 (`L1329–1424`).

## Source correspondence

Formalizes `arXiv:2109.11417v1` (`main_arxiv2021-09-22.tex`)
under standard Lean axioms: §7 Example 7.1 (L1282–1287), Example 7.2 (L1288–1319,
TikZ L1295–1313), and Example 7.3 (L1329–1424, TikZ L1339–1421).

## Formalization notes

None (minor syntactic typo in §7 Example 7.1 at `L1283` missing closing `)` in
`(x_1^4, x_2^5, x_3^6, x_1^2 x_2, x_1^3 x_3`).
-/

public section

namespace Papers.arxiv_2109_11417

open MvPolynomial

/-! ### 1. Monomial-ideal evaluation and colon helpers -/

section Helpers

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2

private lemma fin5_cases {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) : ∀ i : Fin 5, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3 | ⟨4, _⟩ => h4

private lemma fin3_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

private lemma fin4_eq (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp

private lemma fin5_eq (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> simp

private lemma X_eq_monomial_one {σ K : Type*} [CommSemiring K] (i : σ) :
    (X i : MvPolynomial σ K) = monomial (Finsupp.single i 1) 1 := by
  rw [← pow_one (X i), X_pow_eq_monomial]

private lemma finsupp_fin_ext {n : ℕ} (α : Fin n → ℕ) (γ : Fin n →₀ ℕ)
    (h : ∀ i : Fin n, α i = γ i) :
    expFunToFinsupp (List.finRange n) α = γ :=
  Finsupp.ext fun i ↦ (expFunToFinsupp_apply_of_mem α (List.mem_finRange i)).trans (h i)

private lemma monomial_expFun_fin3 (K : Type*) [CommSemiring K] (a b c : ℕ) :
    monomial (expFunToFinsupp (List.finRange 3) ![a, b, c]) (1 : K) =
      X 0 ^ a * X 1 ^ b * X 2 ^ c := by
  have heq : expFunToFinsupp (List.finRange 3) ![a, b, c] =
      Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c :=
    finsupp_fin_ext ![a, b, c] _ fun i ↦ by fin_cases i <;> simp
  rw [heq, X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
    monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul]

private lemma monomial_expFun_fin5 (K : Type*) [CommSemiring K] (a b c d e : ℕ) :
    monomial (expFunToFinsupp (List.finRange 5) ![a, b, c, d, e]) (1 : K) =
      X 0 ^ a * X 1 ^ b * X 2 ^ c * X 3 ^ d * X 4 ^ e := by
  have heq : expFunToFinsupp (List.finRange 5) ![a, b, c, d, e] =
      Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c +
        Finsupp.single 3 d + Finsupp.single 4 e :=
    finsupp_fin_ext ![a, b, c, d, e] _ fun i ↦ by fin_cases i <;> simp
  rw [heq, X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
    X_pow_eq_monomial, monomial_mul_monomial, monomial_mul_monomial, monomial_mul_monomial,
    monomial_mul_monomial, one_mul, one_mul, one_mul, one_mul]

private lemma colon_X_pow_expIdeal {n : ℕ} (K : Type*) [CommSemiring K]
    (B : List (Fin n → ℕ)) (v : Fin n) (c : ℕ) :
    (expIdeal (List.finRange n) K B).colon ({(X v : MvPolynomial (Fin n) K) ^ c}) =
      expIdeal (List.finRange n) K (B.map (subVar v c)) := by
  rw [X_pow_eq_monomial,
    (isMonomialIdeal_expIdeal (List.finRange n) K B).colon_singleton_monomial
      (Finsupp.single v c)]
  nth_rw 2 [expIdeal_def]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨δ, hδ, rfl⟩
    rcases subsingleton_or_nontrivial K with _ | _
    · change monomial (δ - Finsupp.single v c) (1 : K) ∈ _
      rw [Subsingleton.elim (monomial (δ - Finsupp.single v c) (1 : K)) 0]
      exact Ideal.zero_mem _
    obtain ⟨α, hαB, hle⟩ := (mem_monomialUpperSet_expIdeal_iff (K := K)).mp hδ
    refine monomial_one_mem_of_le (α := expFunToFinsupp (List.finRange n) (subVar v c α))
      (β := δ - Finsupp.single v c) ?_
      (Ideal.subset_span ⟨_, ⟨subVar v c α, List.mem_map.mpr ⟨α, hαB, rfl⟩, rfl⟩, rfl⟩)
    intro w
    rw [expFunToFinsupp_apply_of_mem _ (List.mem_finRange w), subVar_apply,
      Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hvw : v = w
    · subst hvw; simp only [↓reduceIte]
      exact Nat.sub_le_sub_right (by simpa [List.mem_finRange] using hle v) c
    · simp only [hvw, ↓reduceIte, Ne.symm hvw, Nat.sub_zero]
      simpa [List.mem_finRange] using hle w
  · rintro _ ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
    dsimp only
    obtain ⟨α, hαB, rfl⟩ := List.mem_map.mp hβ
    have hsub : expFunToFinsupp (List.finRange n) (subVar v c α) =
        expFunToFinsupp (List.finRange n) α - Finsupp.single v c := Finsupp.ext fun w ↦ by
      rw [Finsupp.tsub_apply, expFunToFinsupp_apply_of_mem _ (List.mem_finRange w),
        expFunToFinsupp_apply_of_mem _ (List.mem_finRange w), subVar_apply, Finsupp.single_apply]
      by_cases hvw : v = w
      · subst hvw; simp
      · simp [hvw, Ne.symm hvw]
    rw [hsub]
    refine Ideal.subset_span ⟨expFunToFinsupp (List.finRange n) α, ?_, rfl⟩
    exact mem_monomialUpperSet_iff.mpr
      (by rw [expIdeal_def]; exact Ideal.subset_span ⟨_, ⟨α, hαB, rfl⟩, rfl⟩)

private lemma expFun_mem_minimal_of_min {n : ℕ} (K : Type*) [CommSemiring K] [Nontrivial K]
    {B : List (Fin n → ℕ)} {α₀ : Fin n → ℕ} (hα₀ : α₀ ∈ B)
    (hmin : ∀ α ∈ B, (∀ i : Fin n, α i ≤ α₀ i) → ∀ i : Fin n, α₀ i ≤ α i) :
    expFunToFinsupp (List.finRange n) α₀ ∈
      minimalMonomialExponents (expIdeal (List.finRange n) K B) := by
  rw [mem_minimalMonomialExponents_iff]
  refine ⟨mem_monomialUpperSet_expIdeal_iff.mpr ⟨α₀, hα₀, le_rfl⟩, fun δ hδ hdle i ↦ ?_⟩
  obtain ⟨α, hαB, hαle⟩ := mem_monomialUpperSet_expIdeal_iff.mp hδ
  have hle : ∀ j : Fin n, α j ≤ α₀ j := fun j ↦ by
    have h1 := hαle j
    have h2 := hdle j
    rw [expFunToFinsupp_apply_of_mem _ (List.mem_finRange j)] at h1 h2
    exact h1.trans h2
  have hge := hmin α hαB hle i
  rw [expFunToFinsupp_apply_of_mem _ (List.mem_finRange i)]
  exact hge.trans (by simpa [List.mem_finRange] using hαle i)

private lemma mem_minimalMonomialExponents_expIdeal_imp {n : ℕ} (K : Type*) [CommSemiring K]
    [Nontrivial K] {B : List (Fin n → ℕ)} {γ : Fin n →₀ ℕ}
    (hγ : γ ∈ minimalMonomialExponents (expIdeal (List.finRange n) K B)) :
    ∃ α ∈ B, γ = expFunToFinsupp (List.finRange n) α := by
  rw [mem_minimalMonomialExponents_iff] at hγ
  obtain ⟨α, hα, hle⟩ := mem_monomialUpperSet_expIdeal_iff.mp hγ.1
  exact ⟨α, hα, le_antisymm
    (hγ.2 (mem_monomialUpperSet_expIdeal_iff.mpr ⟨α, hα, le_rfl⟩) hle) hle⟩

end Helpers

/-! ### 2. §7 Example 7.1 (`L1282–1287`): non-table ideal with `F(K) = ∅` -/

section Sec6Example1

/-- Generator exponent list for `K = (x₀⁴, x₁⁵, x₂⁶, x₀² x₁, x₀³ x₂)`. -/
@[expose] def ex6_1Exps : List (Fin 3 → ℕ) :=
  [ ![4, 0, 0], ![0, 5, 0], ![0, 0, 6], ![2, 1, 0], ![3, 0, 1] ]

/-- Ideal `K = (x₀⁴, x₁⁵, x₂⁶, x₀² x₁, x₀³ x₂)` in `MvPolynomial (Fin 3) K`. -/
noncomputable def ex6_1Ideal (K : Type*) [CommSemiring K] : Ideal (MvPolynomial (Fin 3) K) :=
  Ideal.span {(X 0 : MvPolynomial (Fin 3) K) ^ 4, X 1 ^ 5, X 2 ^ 6,
    X 0 ^ 2 * X 1, X 0 ^ 3 * X 2}

theorem ex6_1Ideal_eq_expIdeal (K : Type*) [CommSemiring K] :
    ex6_1Ideal K = expIdeal (List.finRange 3) K ex6_1Exps := by
  rw [ex6_1Ideal, expIdeal_def]
  congr 1; ext f
  have hp0 : (X 0 : MvPolynomial (Fin 3) K) ^ 4 =
      monomial (expFunToFinsupp (List.finRange 3) ![4, 0, 0]) 1 := by
    simpa using (monomial_expFun_fin3 K 4 0 0).symm
  have hp1 : (X 1 : MvPolynomial (Fin 3) K) ^ 5 =
      monomial (expFunToFinsupp (List.finRange 3) ![0, 5, 0]) 1 := by
    simpa using (monomial_expFun_fin3 K 0 5 0).symm
  have hp2 : (X 2 : MvPolynomial (Fin 3) K) ^ 6 =
      monomial (expFunToFinsupp (List.finRange 3) ![0, 0, 6]) 1 := by
    simpa using (monomial_expFun_fin3 K 0 0 6).symm
  have h01 : (X 0 : MvPolynomial (Fin 3) K) ^ 2 * X 1 =
      monomial (expFunToFinsupp (List.finRange 3) ![2, 1, 0]) 1 := by
    simpa using (monomial_expFun_fin3 K 2 1 0).symm
  have h02 : (X 0 : MvPolynomial (Fin 3) K) ^ 3 * X 2 =
      monomial (expFunToFinsupp (List.finRange 3) ![3, 0, 1]) 1 := by
    simpa using (monomial_expFun_fin3 K 3 0 1).symm
  simp only [Set.mem_image, Set.mem_ofPred_eq, ex6_1Exps, List.mem_cons, List.not_mem_nil,
    or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨_, ⟨![4, 0, 0], Or.inl rfl, rfl⟩, hp0.symm⟩
    · exact ⟨_, ⟨![0, 5, 0], Or.inr (Or.inl rfl), rfl⟩, hp1.symm⟩
    · exact ⟨_, ⟨![0, 0, 6], Or.inr (Or.inr (Or.inl rfl)), rfl⟩, hp2.symm⟩
    · exact ⟨_, ⟨![2, 1, 0], Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩, h01.symm⟩
    · exact ⟨_, ⟨![3, 0, 1], Or.inr (Or.inr (Or.inr (Or.inr rfl))), rfl⟩, h02.symm⟩
  · rintro ⟨_, ⟨α, rfl | rfl | rfl | rfl | rfl, rfl⟩, rfl⟩
    · exact Or.inl hp0.symm
    · exact Or.inr (Or.inl hp1.symm)
    · exact Or.inr (Or.inr (Or.inl hp2.symm))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h01.symm)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h02.symm)))

theorem ex6_1_table_size : maxSuppMinusOneOn (List.finRange 3) ex6_1Exps = 1 := by decide

theorem ex6_1_possibleFirstVarsOn_eq_nil :
    possibleFirstVarsOn (List.finRange 3) ex6_1Exps = [] := by decide

theorem ex6_1_chooseFirstVar_eq_none :
    chooseFirstVar (List.finRange 3) ex6_1Exps = none := by decide

theorem ex6_1_possibleFirstVars_eq_empty (K : Type*) [CommSemiring K] [Nontrivial K] :
    possibleFirstVars (ex6_1Ideal K) = ∅ := by
  rw [ex6_1Ideal_eq_expIdeal]
  let α₁ : Fin 3 → ℕ := ![2, 1, 0]
  let α₂ : Fin 3 → ℕ := ![3, 0, 1]
  have hmin₁ : expFunToFinsupp (List.finRange 3) α₁ ∈
      minimalMonomialExponents (expIdeal (List.finRange 3) K ex6_1Exps) := by
    refine expFun_mem_minimal_of_min K (by simp [ex6_1Exps, α₁]) fun α hα hle ↦ ?_
    simp only [ex6_1Exps, List.mem_cons, List.not_mem_nil, or_false] at hα
    rcases hα with rfl | rfl | rfl | rfl | rfl
    · have := hle 0; simp [α₁] at this
    · have := hle 1; simp [α₁] at this
    · have := hle 2; simp [α₁] at this
    · exact fun _ ↦ le_rfl
    · have := hle 0; simp [α₁] at this
  have hmin₂ : expFunToFinsupp (List.finRange 3) α₂ ∈
      minimalMonomialExponents (expIdeal (List.finRange 3) K ex6_1Exps) := by
    refine expFun_mem_minimal_of_min K (by simp [ex6_1Exps, α₂]) fun α hα hle ↦ ?_
    simp only [ex6_1Exps, List.mem_cons, List.not_mem_nil, or_false] at hα
    rcases hα with rfl | rfl | rfl | rfl | rfl
    · have := hle 0; simp [α₂] at this
    · have := hle 1; simp [α₂] at this
    · have := hle 2; simp [α₂] at this
    · have := hle 1; simp [α₂] at this
    · exact fun _ ↦ le_rfl
  have hs₁ : 1 < (expFunToFinsupp (List.finRange 3) α₁).support.card := by
    have hsub : ({0, 1} : Finset (Fin 3)) ⊆ (expFunToFinsupp (List.finRange 3) α₁).support := by
      intro x hx; rw [mem_support_expFunToFinsupp_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [α₁]
    exact lt_of_lt_of_le (by decide) (Finset.card_le_card hsub)
  have hs₂ : 1 < (expFunToFinsupp (List.finRange 3) α₂).support.card := by
    have hsub : ({0, 2} : Finset (Fin 3)) ⊆ (expFunToFinsupp (List.finRange 3) α₂).support := by
      intro x hx; rw [mem_support_expFunToFinsupp_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [α₂]
    exact lt_of_lt_of_le (by decide) (Finset.card_le_card hsub)
  ext v; simp only [Set.mem_empty_iff_false, iff_false]
  intro hv
  obtain ⟨c, hc⟩ := mem_possibleFirstVars_iff.mp hv
  have h1 := hc _ hmin₁ hs₁
  have h2 := hc _ hmin₂ hs₂
  rw [expFunToFinsupp_apply_of_mem _ (List.mem_finRange v)] at h1 h2
  fin_cases v <;> simp [α₁, α₂] at h1 h2 <;> omega

theorem ex6_1_isTableIdealFin_eq_false : isTableIdealFin 3 ex6_1Exps = false := by decide

/-- `ex6_1Ideal K = (x₀⁴, x₁⁵, x₂⁶, x₀² x₁, x₀³ x₂)` is not a table ideal over any nontrivial
commutative semiring `K`. -/
theorem ex6_1Ideal_not_isTableIdeal (K : Type*) [CommSemiring K] [Nontrivial K] :
    ¬ IsTableIdeal (ex6_1Ideal K) := by
  rw [ex6_1Ideal_eq_expIdeal, ← isTableIdealFin_eq_true_iff 3 ex6_1Exps K,
    ex6_1_isTableIdealFin_eq_false]
  exact Bool.false_ne_true

end Sec6Example1

/-! ### 3. §7 Example 7.2 (`L1288–1319`, TikZ `L1295–1313`): parametric `0 < a < 6` ideal -/

section Sec6Example2

/-- Generator exponent list for `K(a) = (x₀⁹, x₁⁵, x₂⁷, x₀⁶ x₁², x₀^a x₁² x₂)`. -/
@[expose] def ex6_2Exps (a : ℕ) : List (Fin 3 → ℕ) :=
  [ ![9, 0, 0], ![0, 5, 0], ![0, 0, 7], ![6, 2, 0], ![a, 2, 1] ]

/-- Parametric ideal `K(a) = (x₀⁹, x₁⁵, x₂⁷, x₀⁶ x₁², x₀^a x₁² x₂)` in
`MvPolynomial (Fin 3) K`. -/
noncomputable def ex6_2Ideal (K : Type*) [CommSemiring K] (a : ℕ) :
    Ideal (MvPolynomial (Fin 3) K) :=
  Ideal.span {(X 0 : MvPolynomial (Fin 3) K) ^ 9, X 1 ^ 5, X 2 ^ 7,
    X 0 ^ 6 * X 1 ^ 2, X 0 ^ a * X 1 ^ 2 * X 2}

theorem ex6_2Ideal_eq_expIdeal (K : Type*) [CommSemiring K] (a : ℕ) :
    ex6_2Ideal K a = expIdeal (List.finRange 3) K (ex6_2Exps a) := by
  rw [ex6_2Ideal, expIdeal_def]
  congr 1; ext f
  have hp0 : (X 0 : MvPolynomial (Fin 3) K) ^ 9 =
      monomial (expFunToFinsupp (List.finRange 3) ![9, 0, 0]) 1 := by
    simpa using (monomial_expFun_fin3 K 9 0 0).symm
  have hp1 : (X 1 : MvPolynomial (Fin 3) K) ^ 5 =
      monomial (expFunToFinsupp (List.finRange 3) ![0, 5, 0]) 1 := by
    simpa using (monomial_expFun_fin3 K 0 5 0).symm
  have hp2 : (X 2 : MvPolynomial (Fin 3) K) ^ 7 =
      monomial (expFunToFinsupp (List.finRange 3) ![0, 0, 7]) 1 := by
    simpa using (monomial_expFun_fin3 K 0 0 7).symm
  have h01 : (X 0 : MvPolynomial (Fin 3) K) ^ 6 * X 1 ^ 2 =
      monomial (expFunToFinsupp (List.finRange 3) ![6, 2, 0]) 1 := by
    simpa using (monomial_expFun_fin3 K 6 2 0).symm
  have h012 : (X 0 : MvPolynomial (Fin 3) K) ^ a * X 1 ^ 2 * X 2 =
      monomial (expFunToFinsupp (List.finRange 3) ![a, 2, 1]) 1 := by
    simpa using (monomial_expFun_fin3 K a 2 1).symm
  simp only [Set.mem_image, Set.mem_ofPred_eq, ex6_2Exps, List.mem_cons, List.not_mem_nil,
    or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨_, ⟨![9, 0, 0], Or.inl rfl, rfl⟩, hp0.symm⟩
    · exact ⟨_, ⟨![0, 5, 0], Or.inr (Or.inl rfl), rfl⟩, hp1.symm⟩
    · exact ⟨_, ⟨![0, 0, 7], Or.inr (Or.inr (Or.inl rfl)), rfl⟩, hp2.symm⟩
    · exact ⟨_, ⟨![6, 2, 0], Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩, h01.symm⟩
    · exact ⟨_, ⟨![a, 2, 1], Or.inr (Or.inr (Or.inr (Or.inr rfl))), rfl⟩, h012.symm⟩
  · rintro ⟨_, ⟨α, rfl | rfl | rfl | rfl | rfl, rfl⟩, rfl⟩
    · exact Or.inl hp0.symm
    · exact Or.inr (Or.inl hp1.symm)
    · exact Or.inr (Or.inr (Or.inl hp2.symm))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h01.symm)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h012.symm)))

/-- Exact colon ideal `ex6_2Ideal K a : (x₁²) = (x₀⁶, x₁³, x₂⁷, x₀^a x₂)`. -/
theorem ex6_2_colon_ideal (K : Type*) [CommSemiring K] (a : ℕ) :
    (ex6_2Ideal K a).colon ({(X 1 : MvPolynomial (Fin 3) K) ^ 2}) =
      Ideal.span {(X 0 : MvPolynomial (Fin 3) K) ^ 6, X 1 ^ 3, X 2 ^ 7, X 0 ^ a * X 2} := by
  rw [ex6_2Ideal_eq_expIdeal, colon_X_pow_expIdeal, expIdeal_def]
  have h1 : expFunToFinsupp (List.finRange 3) (subVar (1 : Fin 3) 2 ![9, 0, 0]) =
      Finsupp.single 0 9 :=
    finsupp_fin_ext _ _ fun i ↦ by fin_cases i <;> simp [subVar_apply]
  have h2 : expFunToFinsupp (List.finRange 3) (subVar (1 : Fin 3) 2 ![0, 5, 0]) =
      Finsupp.single 1 3 :=
    finsupp_fin_ext _ _ fun i ↦ by fin_cases i <;> simp [subVar_apply]
  have h3 : expFunToFinsupp (List.finRange 3) (subVar (1 : Fin 3) 2 ![0, 0, 7]) =
      Finsupp.single 2 7 :=
    finsupp_fin_ext _ _ fun i ↦ by fin_cases i <;> simp [subVar_apply]
  have h4 : expFunToFinsupp (List.finRange 3) (subVar (1 : Fin 3) 2 ![6, 2, 0]) =
      Finsupp.single 0 6 :=
    finsupp_fin_ext _ _ fun i ↦ by fin_cases i <;> simp [subVar_apply]
  have h5 : expFunToFinsupp (List.finRange 3) (subVar (1 : Fin 3) 2 ![a, 2, 1]) =
      Finsupp.single 0 a + Finsupp.single 2 1 :=
    finsupp_fin_ext _ _ fun i ↦ by fin_cases i <;> simp [subVar_apply]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
    dsimp only
    simp only [ex6_2Exps, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hβ
    rcases hβ with rfl | rfl | rfl | rfl | rfl
    · rw [h1, ← X_pow_eq_monomial, show (9 : ℕ) = 3 + 6 from rfl, pow_add]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
    · rw [h2, ← X_pow_eq_monomial]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · rw [h3, ← X_pow_eq_monomial]
      exact Ideal.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · rw [h4, ← X_pow_eq_monomial]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [h5, ← one_mul (1 : K), ← monomial_mul_monomial, ← X_pow_eq_monomial,
        ← X_eq_monomial_one]
      exact Ideal.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  · intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine Ideal.subset_span ⟨_, ⟨_, List.mem_map.mpr
        ⟨![6, 2, 0], by simp [ex6_2Exps], rfl⟩, rfl⟩, ?_⟩
      dsimp only; rw [h4, X_pow_eq_monomial]
    · refine Ideal.subset_span ⟨_, ⟨_, List.mem_map.mpr
        ⟨![0, 5, 0], by simp [ex6_2Exps], rfl⟩, rfl⟩, ?_⟩
      dsimp only; rw [h2, X_pow_eq_monomial]
    · refine Ideal.subset_span ⟨_, ⟨_, List.mem_map.mpr
        ⟨![0, 0, 7], by simp [ex6_2Exps], rfl⟩, rfl⟩, ?_⟩
      dsimp only; rw [h3, X_pow_eq_monomial]
    · refine Ideal.subset_span ⟨_, ⟨_, List.mem_map.mpr
        ⟨![a, 2, 1], by simp [ex6_2Exps], rfl⟩, rfl⟩, ?_⟩
      dsimp only
      rw [h5, ← one_mul (1 : K), ← monomial_mul_monomial, ← X_pow_eq_monomial,
        ← X_eq_monomial_one]

/-- Reduced exponent list on `{x₀, x₂}` representing `K₁ = (x₀⁶, x₂⁷, x₀^a x₂)`. -/
@[expose] def ex6_2Reduced1Exps (a : ℕ) : List (Fin 3 → ℕ) :=
  [ ![6, 0, 0], ![0, 0, 7], ![a, 0, 1] ]

theorem ex6_2_possibleFirstVars {K : Type*} [CommSemiring K] [Nontrivial K] {a : ℕ}
    (ha0 : 0 < a) (ha6 : a < 6) : possibleFirstVars (ex6_2Ideal K a) = {1} := by
  rw [ex6_2Ideal_eq_expIdeal]
  let α₁ : Fin 3 → ℕ := ![6, 2, 0]
  let α₂ : Fin 3 → ℕ := ![a, 2, 1]
  have hmin₁ : expFunToFinsupp (List.finRange 3) α₁ ∈
      minimalMonomialExponents (expIdeal (List.finRange 3) K (ex6_2Exps a)) := by
    refine expFun_mem_minimal_of_min K (by simp [ex6_2Exps, α₁]) fun α hα hle ↦ ?_
    simp only [ex6_2Exps, List.mem_cons, List.not_mem_nil, or_false] at hα
    rcases hα with rfl | rfl | rfl | rfl | rfl
    · have := hle 0; simp [α₁] at this
    · have := hle 1; simp [α₁] at this
    · have := hle 2; simp [α₁] at this
    · exact fun _ ↦ le_rfl
    · have := hle 2; simp [α₁] at this
  have hmin₂ : expFunToFinsupp (List.finRange 3) α₂ ∈
      minimalMonomialExponents (expIdeal (List.finRange 3) K (ex6_2Exps a)) := by
    refine expFun_mem_minimal_of_min K (by simp [ex6_2Exps, α₂]) fun α hα hle ↦ ?_
    simp only [ex6_2Exps, List.mem_cons, List.not_mem_nil, or_false] at hα
    rcases hα with rfl | rfl | rfl | rfl | rfl
    · have := hle 0; simp [α₂] at this; omega
    · have := hle 1; simp [α₂] at this
    · have := hle 2; simp [α₂] at this
    · have := hle 0; simp [α₂] at this; omega
    · exact fun _ ↦ le_rfl
  have hs₁ : 1 < (expFunToFinsupp (List.finRange 3) α₁).support.card := by
    have hsub : ({0, 1} : Finset (Fin 3)) ⊆ (expFunToFinsupp (List.finRange 3) α₁).support := by
      intro x hx; rw [mem_support_expFunToFinsupp_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [α₁]
    exact lt_of_lt_of_le (by decide) (Finset.card_le_card hsub)
  have hs₂ : 1 < (expFunToFinsupp (List.finRange 3) α₂).support.card := by
    have hsub : ({0, 1} : Finset (Fin 3)) ⊆ (expFunToFinsupp (List.finRange 3) α₂).support := by
      intro x hx; rw [mem_support_expFunToFinsupp_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp [α₂, ha0]
      · simp [α₂]
    exact lt_of_lt_of_le (by decide) (Finset.card_le_card hsub)
  ext v; simp only [Set.mem_singleton_iff]
  constructor
  · intro hv
    obtain ⟨c, hc⟩ := mem_possibleFirstVars_iff.mp hv
    have h1 := hc _ hmin₁ hs₁
    have h2 := hc _ hmin₂ hs₂
    rw [expFunToFinsupp_apply_of_mem _ (List.mem_finRange v)] at h1 h2
    fin_cases v
    · simp [α₁, α₂] at h1 h2; omega
    · rfl
    · simp [α₁, α₂] at h1 h2; omega
  · rintro rfl
    refine mem_possibleFirstVars_iff.mpr ⟨2, fun γ hγ hcard ↦ ?_⟩
    obtain ⟨α, hα, rfl⟩ := mem_minimalMonomialExponents_expIdeal_imp K hγ
    simp only [ex6_2Exps, List.mem_cons, List.not_mem_nil, or_false] at hα
    rcases hα with rfl | rfl | rfl | rfl | rfl
    · exfalso; have hsub : (expFunToFinsupp (List.finRange 3) ![9, 0, 0]).support ⊆ {0} := by
        intro x hx; rw [mem_support_expFunToFinsupp_iff] at hx
        fin_cases x <;> simp at hx ⊢
      have := (Finset.card_le_card hsub).trans (by decide : ({0} : Finset (Fin 3)).card ≤ 1)
      omega
    · exfalso; have hsub : (expFunToFinsupp (List.finRange 3) ![0, 5, 0]).support ⊆ {1} := by
        intro x hx; rw [mem_support_expFunToFinsupp_iff] at hx
        fin_cases x <;> simp at hx ⊢
      have := (Finset.card_le_card hsub).trans (by decide : ({1} : Finset (Fin 3)).card ≤ 1)
      omega
    · exfalso; have hsub : (expFunToFinsupp (List.finRange 3) ![0, 0, 7]).support ⊆ {2} := by
        intro x hx; rw [mem_support_expFunToFinsupp_iff] at hx
        fin_cases x <;> simp at hx ⊢
      have := (Finset.card_le_card hsub).trans (by decide : ({2} : Finset (Fin 3)).card ≤ 1)
      omega
    · simp
    · simp

private lemma prop_of_pos_lt_six (P : ℕ → Prop) (h : P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5)
    {a : ℕ} (ha0 : 0 < a) (ha6 : a < 6) : P a := by
  match a with
  | 1 => exact h.1
  | 2 => exact h.2.1
  | 3 => exact h.2.2.1
  | 4 => exact h.2.2.2.1
  | 5 => exact h.2.2.2.2
  | 0 | _ + 6 => omega

theorem ex6_2_step1_chooseFirstVar {a : ℕ} (ha0 : 0 < a) (ha6 : a < 6) :
    chooseFirstVar (List.finRange 3) (ex6_2Exps a) = some (1, 2) :=
  prop_of_pos_lt_six (fun k ↦ chooseFirstVar (List.finRange 3) (ex6_2Exps k) = some (1, 2))
    (by decide) ha0 ha6

theorem ex6_2_step1_secondVar {a : ℕ} (ha0 : 0 < a) (ha6 : a < 6) :
    chooseFirstVar [0, 2] (ex6_2Reduced1Exps a) = some (0, a) :=
  prop_of_pos_lt_six (fun k ↦ chooseFirstVar [0, 2] (ex6_2Reduced1Exps k) = some (0, k))
    (by decide) ha0 ha6

theorem ex6_2_findConstrainedOrder {a : ℕ} (ha0 : 0 < a) (ha6 : a < 6) :
    findConstrainedOrder 2 (List.finRange 3) (ex6_2Exps a) = some [1, 0] :=
  prop_of_pos_lt_six
    (fun k ↦ findConstrainedOrder 2 (List.finRange 3) (ex6_2Exps k) = some [1, 0])
    (by decide) ha0 ha6

/-- Replacing `x₂⁷` by `x₂⁶` makes `F(K₁) = {x₀, x₂}` fail strict uniqueness
(`chooseFirstVar [0, 2] ... = none`) and produces a non-table ideal. -/
theorem ex6_2_equal_purePower_tie (a : ℕ) :
    chooseFirstVar [0, 2] [ ![6, 0, 0], ![0, 0, 6], ![a, 0, 1] ] = none ∧
      isTableIdealFin 3 [ ![9, 0, 0], ![0, 5, 0], ![0, 0, 6], ![6, 2, 0], ![4, 2, 1] ] = false := by
  constructor
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · decide
    · have hpow : hasAllPurePowers [0, 2] [ ![6, 0, 0], ![0, 0, 6], ![a, 0, 1] ] = true := by
        rw [hasAllPurePowers_eq_true_iff]
        intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · refine ⟨![6, 0, 0], by simp, isPurePowerOfOn_eq_true_iff.mpr ⟨by decide, fun w hw ↦ ?_⟩⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> simp
        · refine ⟨![0, 0, 6], by simp, isPurePowerOfOn_eq_true_iff.mpr ⟨by decide, fun w hw ↦ ?_⟩⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> simp
      have hs0 : suppCardOn [0, 2] ![6, 0, 0] = 1 := by decide
      have hs2 : suppCardOn [0, 2] ![0, 0, 6] = 1 := by decide
      have hsa : suppCardOn [0, 2] ![a, 0, 1] = 2 := by simp [suppCardOn_def, ha]
      have hfilt : List.filter (fun α ↦ decide (1 < suppCardOn [0, 2] α))
          [ ![6, 0, 0], ![0, 0, 6], ![a, 0, 1] ] = [ ![a, 0, 1] ] := by
        simp [hs0, hs2, hsa]
      have hposs : possibleFirstVarsOn [0, 2] [ ![6, 0, 0], ![0, 0, 6], ![a, 0, 1] ] = [0, 2] := by
        rw [possibleFirstVarsOn_def, hfilt]; simp
      have hp0 : isPurePowerOfOn [0, 2] 0 ![a, 0, 1] = false :=
        Bool.eq_false_iff.mpr fun h ↦ by
          have := (isPurePowerOfOn_eq_true_iff.mp h).2 2 (by simp)
          simp at this
      have hp2 : isPurePowerOfOn [0, 2] 2 ![a, 0, 1] = false :=
        Bool.eq_false_iff.mpr fun h ↦ by
          have := (isPurePowerOfOn_eq_true_iff.mp h).2 0 (by simp)
          simp at this; omega
      have hdeg0 : purePowerDegOn [0, 2] [ ![6, 0, 0], ![0, 0, 6], ![a, 0, 1] ] 0 = 6 := by
        rw [purePowerDegOn_def]; simp [isPurePowerOfOn_eq_true_iff, hp0]
      have hdeg2 : purePowerDegOn [0, 2] [ ![6, 0, 0], ![0, 0, 6], ![a, 0, 1] ] 2 = 6 := by
        rw [purePowerDegOn_def]; simp [isPurePowerOfOn_eq_true_iff, hp2]
      rw [chooseFirstVar_def, hpow]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfilt]
      rw [uniqueMinPurePowerOn_def, hposs]
      simp only [List.foldl_cons, List.foldl_nil, hdeg0, hdeg2, min_self,
        List.filter_cons, decide_true, ↓reduceIte, List.filter_nil]
  · decide

/-- Variable renaming `![1, 0, 2] : Fin 3 ↪ Fin 3` (`y₀ = x₁`, `y₁ = x₀`, `y₂ = x₂`) for
`ex6_2Table`. -/
@[expose] def ex6_2Vars : Fin 3 ↪ Fin 3 :=
  ⟨![1, 0, 2], fun a b h ↦ by revert a b h; decide⟩

private lemma ex6_2Vars_eq_swap : (Equiv.swap (0 : Fin 3) 1).toEmbedding = ex6_2Vars :=
  Function.Embedding.ext fun i ↦ by fin_cases i <;> rfl

/-- The `(2, 3)`-table `[[5, 9, 7], [3, 3, 0], [0, 2, 6]]` witnessing `ex6_2Ideal K 4`. -/
@[expose] def ex6_2Table : Table 2 3 where
  lt_cols := by decide
  entry := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 5 | 0, 1 => 9 | 0, 2 => 7
    | 1, 0 => 3 | 1, 1 => 3 | 1, 2 => 0
    | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 6
  entry_eq_zero_of_gt := by decide
  col_sum_le := by decide
  color_sum_eq := by decide

theorem ex6_2Table_isNormalForm : ex6_2Table.IsNormalForm := by
  rw [Table.isNormalForm_iff_of_pos (by decide)]
  simp only [Table.diagAlpha_apply, Table.alpha_apply, ex6_2Table, Matrix.of_apply]; decide

theorem ex6_2Table_labeledIdeal (K : Type*) [CommSemiring K] :
    ex6_2Table.labeledIdeal K ex6_2Vars = ex6_2Ideal K 4 := by
  rw [Table.labeledIdeal_eq_span_monomial, ex6_2Ideal]
  have h00 : (ex6_2Table.genExp 0 0).embDomain ex6_2Vars = Finsupp.single 1 5 := by
    rw [Table.genExp_zero, Finsupp.embDomain_single]; rfl
  have h01 : (ex6_2Table.genExp 0 1).embDomain ex6_2Vars = Finsupp.single 0 9 := by
    rw [Table.genExp_zero, Finsupp.embDomain_single]; rfl
  have h02 : (ex6_2Table.genExp 0 2).embDomain ex6_2Vars = Finsupp.single 2 7 := by
    rw [Table.genExp_zero, Finsupp.embDomain_single]; rfl
  have hflt1 : (Finset.univ.filter fun u : Fin 2 ↦ u.1 < (1 : Fin 3).1) = {0} := by decide
  have hflt2 : (Finset.univ.filter fun u : Fin 2 ↦ u.1 < (2 : Fin 3).1) = {0, 1} := by decide
  have h11 : (ex6_2Table.genExp 1 1).embDomain ex6_2Vars =
      Finsupp.single 0 6 + Finsupp.single 1 2 := by
    refine Finsupp.ext (fin3_cases ?_ ?_ ?_)
    · change (ex6_2Table.genExp 1 1).embDomain ex6_2Vars (ex6_2Vars 1) = _
      rw [Finsupp.embDomain_apply_self, Table.genExp_apply, hflt1, Finset.sum_singleton]
      simp [ex6_2Table]
    · change (ex6_2Table.genExp 1 1).embDomain ex6_2Vars (ex6_2Vars 0) = _
      rw [Finsupp.embDomain_apply_self, Table.genExp_apply, hflt1, Finset.sum_singleton]
      simp [ex6_2Table]
    · change (ex6_2Table.genExp 1 1).embDomain ex6_2Vars (ex6_2Vars 2) = _
      rw [Finsupp.embDomain_apply_self, Table.genExp_apply, hflt1, Finset.sum_singleton]
      simp
  have h12 : (ex6_2Table.genExp 1 2).embDomain ex6_2Vars =
      Finsupp.single 1 2 + Finsupp.single 2 7 := by
    refine Finsupp.ext (fin3_cases ?_ ?_ ?_)
    · change (ex6_2Table.genExp 1 2).embDomain ex6_2Vars (ex6_2Vars 1) = _
      rw [Finsupp.embDomain_apply_self, Table.genExp_apply, hflt1, Finset.sum_singleton]
      simp
    · change (ex6_2Table.genExp 1 2).embDomain ex6_2Vars (ex6_2Vars 0) = _
      rw [Finsupp.embDomain_apply_self, Table.genExp_apply, hflt1, Finset.sum_singleton]
      simp [ex6_2Table]
    · change (ex6_2Table.genExp 1 2).embDomain ex6_2Vars (ex6_2Vars 2) = _
      rw [Finsupp.embDomain_apply_self, Table.genExp_apply, hflt1, Finset.sum_singleton]
      simp [ex6_2Table]
  have h22 : (ex6_2Table.genExp 2 2).embDomain ex6_2Vars =
      Finsupp.single 0 4 + Finsupp.single 1 2 + Finsupp.single 2 1 := by
    refine Finsupp.ext (fin3_cases ?_ ?_ ?_)
    · change (ex6_2Table.genExp 2 2).embDomain ex6_2Vars (ex6_2Vars 1) = _
      rw [Finsupp.embDomain_apply_self, Table.genExp_apply, hflt2, Finset.sum_pair (by decide)]
      simp [ex6_2Table]
    · change (ex6_2Table.genExp 2 2).embDomain ex6_2Vars (ex6_2Vars 0) = _
      rw [Finsupp.embDomain_apply_self, Table.genExp_apply, hflt2, Finset.sum_pair (by decide)]
      simp [ex6_2Table]
    · change (ex6_2Table.genExp 2 2).embDomain ex6_2Vars (ex6_2Vars 2) = _
      rw [Finsupp.embDomain_apply_self, Table.genExp_apply, hflt2, Finset.sum_pair (by decide)]
      simp [ex6_2Table]
  have h01_poly : (X 0 : MvPolynomial (Fin 3) K) ^ 6 * X 1 ^ 2 =
      monomial (Finsupp.single 0 6 + Finsupp.single 1 2) 1 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  have h012_poly : (X 0 : MvPolynomial (Fin 3) K) ^ 4 * X 1 ^ 2 * X 2 =
      monomial (Finsupp.single 0 4 + Finsupp.single 1 2 + Finsupp.single 2 1) 1 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, X_eq_monomial_one,
      monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨_, ⟨⟨⟨r, j⟩, hrj⟩, _, rfl⟩, rfl⟩
    dsimp only
    rcases fin3_eq r with rfl | rfl | rfl <;>
      rcases fin3_eq j with rfl | rfl | rfl
    · rw [h00, ← X_pow_eq_monomial]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · rw [h01, ← X_pow_eq_monomial]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [h02, ← X_pow_eq_monomial]
      exact Ideal.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · exact absurd hrj (by decide)
    · rw [h11, ← h01_poly]
      exact Ideal.subset_span (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
    · rw [h12, ← one_mul (1 : K), ← monomial_mul_monomial, ← X_pow_eq_monomial,
        ← X_pow_eq_monomial]
      exact Ideal.mul_mem_left _ _
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
    · exact absurd hrj (by decide)
    · exact absurd hrj (by decide)
    · rw [h22, ← h012_poly]
      exact Ideal.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))))
  · intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact Ideal.subset_span ⟨_, ⟨⟨(0, 1), by decide⟩, Set.mem_univ _, rfl⟩,
        by dsimp only; rw [h01, X_pow_eq_monomial]⟩
    · exact Ideal.subset_span ⟨_, ⟨⟨(0, 0), by decide⟩, Set.mem_univ _, rfl⟩,
        by dsimp only; rw [h00, X_pow_eq_monomial]⟩
    · exact Ideal.subset_span ⟨_, ⟨⟨(0, 2), by decide⟩, Set.mem_univ _, rfl⟩,
        by dsimp only; rw [h02, X_pow_eq_monomial]⟩
    · exact Ideal.subset_span ⟨_, ⟨⟨(1, 1), by decide⟩, Set.mem_univ _, rfl⟩,
        by dsimp only; rw [h11, ← h01_poly]⟩
    · exact Ideal.subset_span ⟨_, ⟨⟨(2, 2), by decide⟩, Set.mem_univ _, rfl⟩,
        by dsimp only; rw [h22, ← h012_poly]⟩

/-- For `0 < a < 6`, `ex6_2Ideal K a` is a table ideal over any nontrivial commutative semiring `K`
if and only if `a = 4`. -/
theorem ex6_2Ideal_isTableIdeal_iff {K : Type*} [CommSemiring K] [Nontrivial K] {a : ℕ}
    (ha0 : 0 < a) (ha6 : a < 6) : IsTableIdeal (ex6_2Ideal K a) ↔ a = 4 := by
  by_cases ha4 : a = 4
  · subst ha4
    exact ⟨fun _ ↦ rfl, fun _ ↦ isTableIdeal_iff.mpr
      ⟨GenTable.ofSingle ex6_2Table (Equiv.swap 0 1),
        (GenTable.ofSingle_ideal _ _ _).trans
          (ex6_2Vars_eq_swap ▸ ex6_2Table_labeledIdeal K)⟩⟩
  · rw [ex6_2Ideal_eq_expIdeal, ← isTableIdealFin_eq_true_iff 3 (ex6_2Exps a) K]
    have ha : a ∈ [1, 2, 3, 5] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    rcases List.mem_cons.mp ha with rfl | ha; · decide
    rcases List.mem_cons.mp ha with rfl | ha; · decide
    rcases List.mem_cons.mp ha with rfl | ha; · decide
    rcases List.mem_singleton.mp ha with rfl; decide

theorem ex6_2_classifyProperTableFin_4 :
    ∃ G : GenTable (Fin 3), classifyProperTableFin 3 (ex6_2Exps 4) = some G ∧
      G.IsNormalForm ∧ ∀ (K : Type*) [CommSemiring K], G.ideal K = ex6_2Ideal K 4 := by
  have hsome : (classifyProperTableFin 3 (ex6_2Exps 4)).isSome := by
    rw [classifyProperTableFin_isSome_iff 3 (ex6_2Exps 4) ℤ]
    exact (isProperTableIdeal_iff).mpr ⟨GenTable.ofSingle ex6_2Table (Equiv.swap 0 1),
      (GenTable.ofSingle_isProper_iff _ _).mpr ex6_2Table_isNormalForm.isProper,
      (GenTable.ofSingle_ideal _ _ _).trans
        ((ex6_2Vars_eq_swap ▸ ex6_2Table_labeledIdeal ℤ).trans (ex6_2Ideal_eq_expIdeal ℤ 4))⟩
  obtain ⟨G, hG⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨hGnf, hGid⟩ := classifyProperTableFin_sound hG
  exact ⟨G, hG, hGnf, fun K _ ↦ (hGid K).trans (ex6_2Ideal_eq_expIdeal K 4).symm⟩

end Sec6Example2

/-! ### 4. §7 Example 7.3 (`L1329–1424`, TikZ `L1339–1421`): 5-variable `(4, 5)`-table -/

section Sec6Example3

/-- Generator exponent list for `K = (x₀², x₁⁴, x₂⁷, x₃⁸, x₄¹⁰, x₀ x₁² x₂³ x₃ x₄²)`. -/
@[expose] def ex6_3Exps : List (Fin 5 → ℕ) :=
  [ ![2, 0, 0, 0, 0], ![0, 4, 0, 0, 0], ![0, 0, 7, 0, 0],
    ![0, 0, 0, 8, 0], ![0, 0, 0, 0, 10], ![1, 2, 3, 1, 2] ]

/-- Ideal `K = (x₀², x₁⁴, x₂⁷, x₃⁸, x₄¹⁰, x₀ x₁² x₂³ x₃ x₄²)` in `MvPolynomial (Fin 5) K`. -/
noncomputable def ex6_3Ideal (K : Type*) [CommSemiring K] : Ideal (MvPolynomial (Fin 5) K) :=
  Ideal.span {(X 0 : MvPolynomial (Fin 5) K) ^ 2, X 1 ^ 4, X 2 ^ 7, X 3 ^ 8, X 4 ^ 10,
    X 0 * X 1 ^ 2 * X 2 ^ 3 * X 3 * X 4 ^ 2}

theorem ex6_3Ideal_eq_expIdeal (K : Type*) [CommSemiring K] :
    ex6_3Ideal K = expIdeal (List.finRange 5) K ex6_3Exps := by
  rw [ex6_3Ideal, expIdeal_def]
  congr 1; ext f
  have hp0 : (X 0 : MvPolynomial (Fin 5) K) ^ 2 =
      monomial (expFunToFinsupp (List.finRange 5) ![2, 0, 0, 0, 0]) 1 := by
    simpa using (monomial_expFun_fin5 K 2 0 0 0 0).symm
  have hp1 : (X 1 : MvPolynomial (Fin 5) K) ^ 4 =
      monomial (expFunToFinsupp (List.finRange 5) ![0, 4, 0, 0, 0]) 1 := by
    simpa using (monomial_expFun_fin5 K 0 4 0 0 0).symm
  have hp2 : (X 2 : MvPolynomial (Fin 5) K) ^ 7 =
      monomial (expFunToFinsupp (List.finRange 5) ![0, 0, 7, 0, 0]) 1 := by
    simpa using (monomial_expFun_fin5 K 0 0 7 0 0).symm
  have hp3 : (X 3 : MvPolynomial (Fin 5) K) ^ 8 =
      monomial (expFunToFinsupp (List.finRange 5) ![0, 0, 0, 8, 0]) 1 := by
    simpa using (monomial_expFun_fin5 K 0 0 0 8 0).symm
  have hp4 : (X 4 : MvPolynomial (Fin 5) K) ^ 10 =
      monomial (expFunToFinsupp (List.finRange 5) ![0, 0, 0, 0, 10]) 1 := by
    simpa using (monomial_expFun_fin5 K 0 0 0 0 10).symm
  have hm : (X 0 : MvPolynomial (Fin 5) K) * X 1 ^ 2 * X 2 ^ 3 * X 3 * X 4 ^ 2 =
      monomial (expFunToFinsupp (List.finRange 5) ![1, 2, 3, 1, 2]) 1 := by
    simpa using (monomial_expFun_fin5 K 1 2 3 1 2).symm
  simp only [Set.mem_image, Set.mem_ofPred_eq, ex6_3Exps, List.mem_cons, List.not_mem_nil,
    or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨_, ⟨![2, 0, 0, 0, 0], Or.inl rfl, rfl⟩, hp0.symm⟩
    · exact ⟨_, ⟨![0, 4, 0, 0, 0], Or.inr (Or.inl rfl), rfl⟩, hp1.symm⟩
    · exact ⟨_, ⟨![0, 0, 7, 0, 0], Or.inr (Or.inr (Or.inl rfl)), rfl⟩, hp2.symm⟩
    · exact ⟨_, ⟨![0, 0, 0, 8, 0], Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩, hp3.symm⟩
    · exact ⟨_, ⟨![0, 0, 0, 0, 10], Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩,
        hp4.symm⟩
    · exact ⟨_, ⟨![1, 2, 3, 1, 2], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), rfl⟩, hm.symm⟩
  · rintro ⟨_, ⟨α, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩, rfl⟩
    · exact Or.inl hp0.symm
    · exact Or.inr (Or.inl hp1.symm)
    · exact Or.inr (Or.inr (Or.inl hp2.symm))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hp3.symm)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp4.symm))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hm.symm))))

/-- Colon ideal `ex6_3Ideal K : (x₀) = (x₀, x₁⁴, x₂⁷, x₃⁸, x₄¹⁰, x₁² x₂³ x₃ x₄²)`. -/
theorem ex6_3_colon0 (K : Type*) [CommSemiring K] :
    (ex6_3Ideal K).colon ({(X 0 : MvPolynomial (Fin 5) K)}) =
      Ideal.span {(X 0 : MvPolynomial (Fin 5) K), X 1 ^ 4, X 2 ^ 7, X 3 ^ 8, X 4 ^ 10,
        X 1 ^ 2 * X 2 ^ 3 * X 3 * X 4 ^ 2} := by
  rw [← pow_one (X 0 : MvPolynomial (Fin 5) K), ex6_3Ideal_eq_expIdeal,
    colon_X_pow_expIdeal, expIdeal_def]
  have h0 : expFunToFinsupp (List.finRange 5) (subVar (0 : Fin 5) 1 ![2, 0, 0, 0, 0]) =
      expFunToFinsupp (List.finRange 5) ![1, 0, 0, 0, 0] :=
    finsupp_fin_ext _ _ fun i ↦ by fin_cases i <;> simp [subVar_apply]
  have h1 : expFunToFinsupp (List.finRange 5) (subVar (0 : Fin 5) 1 ![0, 4, 0, 0, 0]) =
      expFunToFinsupp (List.finRange 5) ![0, 4, 0, 0, 0] :=
    finsupp_fin_ext _ _ fun i ↦ by fin_cases i <;> simp [subVar_apply]
  have h2 : expFunToFinsupp (List.finRange 5) (subVar (0 : Fin 5) 1 ![0, 0, 7, 0, 0]) =
      expFunToFinsupp (List.finRange 5) ![0, 0, 7, 0, 0] :=
    finsupp_fin_ext _ _ fun i ↦ by fin_cases i <;> simp [subVar_apply]
  have h3 : expFunToFinsupp (List.finRange 5) (subVar (0 : Fin 5) 1 ![0, 0, 0, 8, 0]) =
      expFunToFinsupp (List.finRange 5) ![0, 0, 0, 8, 0] :=
    finsupp_fin_ext _ _ fun i ↦ by fin_cases i <;> simp [subVar_apply]
  have h4 : expFunToFinsupp (List.finRange 5) (subVar (0 : Fin 5) 1 ![0, 0, 0, 0, 10]) =
      expFunToFinsupp (List.finRange 5) ![0, 0, 0, 0, 10] :=
    finsupp_fin_ext _ _ fun i ↦ by fin_cases i <;> simp [subVar_apply]
  have h5 : expFunToFinsupp (List.finRange 5) (subVar (0 : Fin 5) 1 ![1, 2, 3, 1, 2]) =
      expFunToFinsupp (List.finRange 5) ![0, 2, 3, 1, 2] :=
    finsupp_fin_ext _ _ fun i ↦ by fin_cases i <;> simp [subVar_apply]
  congr 1; ext f
  simp only [Set.mem_image, Set.mem_ofPred_eq, ex6_3Exps, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, ⟨β, ⟨α, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩, rfl⟩, rfl⟩
    · exact Or.inl (by simpa [h0] using monomial_expFun_fin5 K 1 0 0 0 0)
    · exact Or.inr (Or.inl (by simpa [h1] using monomial_expFun_fin5 K 0 4 0 0 0))
    · exact Or.inr (Or.inr (Or.inl (by simpa [h2] using monomial_expFun_fin5 K 0 0 7 0 0)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (by simpa [h3] using monomial_expFun_fin5 K 0 0 0 8 0))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (by simpa [h4] using monomial_expFun_fin5 K 0 0 0 0 10)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (by simpa [h5] using monomial_expFun_fin5 K 0 2 3 1 2)))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨_, ⟨_, ⟨![2, 0, 0, 0, 0], Or.inl rfl, rfl⟩, rfl⟩,
        by simpa [h0] using monomial_expFun_fin5 K 1 0 0 0 0⟩
    · exact ⟨_, ⟨_, ⟨![0, 4, 0, 0, 0], Or.inr (Or.inl rfl), rfl⟩, rfl⟩,
        by simpa [h1] using monomial_expFun_fin5 K 0 4 0 0 0⟩
    · exact ⟨_, ⟨_, ⟨![0, 0, 7, 0, 0], Or.inr (Or.inr (Or.inl rfl)), rfl⟩, rfl⟩,
        by simpa [h2] using monomial_expFun_fin5 K 0 0 7 0 0⟩
    · exact ⟨_, ⟨_, ⟨![0, 0, 0, 8, 0], Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩, rfl⟩,
        by simpa [h3] using monomial_expFun_fin5 K 0 0 0 8 0⟩
    · exact ⟨_, ⟨_, ⟨![0, 0, 0, 0, 10], Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩, rfl⟩,
        by simpa [h4] using monomial_expFun_fin5 K 0 0 0 0 10⟩
    · exact ⟨_, ⟨_, ⟨![1, 2, 3, 1, 2], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), rfl⟩, rfl⟩,
        by simpa [h5] using monomial_expFun_fin5 K 0 2 3 1 2⟩

/-- Colon reductions `(x₁⁴, x₂⁷, x₃⁸, x₄¹⁰, x₁² x₂³ x₃ x₄²) : (x₁²)` and
`(x₂⁷, x₃⁸, x₄¹⁰, x₂³ x₃ x₄²) : (x₂³)`. -/
theorem ex6_3_colon1_and_colon2 (K : Type*) [CommSemiring K] :
    (Ideal.span {(X 1 : MvPolynomial (Fin 5) K) ^ 4, X 2 ^ 7, X 3 ^ 8, X 4 ^ 10,
        X 1 ^ 2 * X 2 ^ 3 * X 3 * X 4 ^ 2}).colon ({(X 1 : MvPolynomial (Fin 5) K) ^ 2}) =
      Ideal.span {(X 1 : MvPolynomial (Fin 5) K) ^ 2, X 2 ^ 7, X 3 ^ 8, X 4 ^ 10,
        X 2 ^ 3 * X 3 * X 4 ^ 2} ∧
    (Ideal.span {(X 2 : MvPolynomial (Fin 5) K) ^ 7, X 3 ^ 8, X 4 ^ 10,
        X 2 ^ 3 * X 3 * X 4 ^ 2}).colon ({(X 2 : MvPolynomial (Fin 5) K) ^ 3}) =
      Ideal.span {(X 2 : MvPolynomial (Fin 5) K) ^ 4, X 3 ^ 8, X 4 ^ 10, X 3 * X 4 ^ 2} := by
  have hk1 : Ideal.span {(X 1 : MvPolynomial (Fin 5) K) ^ 4, X 2 ^ 7, X 3 ^ 8, X 4 ^ 10,
        X 1 ^ 2 * X 2 ^ 3 * X 3 * X 4 ^ 2} = expIdeal (List.finRange 5) K
      [ ![0, 4, 0, 0, 0], ![0, 0, 7, 0, 0], ![0, 0, 0, 8, 0], ![0, 0, 0, 0, 10],
        ![0, 2, 3, 1, 2] ] := by
    rw [expIdeal_def]; congr 1; ext f
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    have e1 := monomial_expFun_fin5 K 0 4 0 0 0
    have e2 := monomial_expFun_fin5 K 0 0 7 0 0
    have e3 := monomial_expFun_fin5 K 0 0 0 8 0
    have e4 := monomial_expFun_fin5 K 0 0 0 0 10
    have e5 := monomial_expFun_fin5 K 0 2 3 1 2
    simp only [pow_zero, pow_one, one_mul, mul_one] at e1 e2 e3 e4 e5
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨_, ⟨![0, 4, 0, 0, 0], Or.inl rfl, rfl⟩, e1⟩
      · exact ⟨_, ⟨![0, 0, 7, 0, 0], Or.inr (Or.inl rfl), rfl⟩, e2⟩
      · exact ⟨_, ⟨![0, 0, 0, 8, 0], Or.inr (Or.inr (Or.inl rfl)), rfl⟩, e3⟩
      · exact ⟨_, ⟨![0, 0, 0, 0, 10], Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩, e4⟩
      · exact ⟨_, ⟨![0, 2, 3, 1, 2], Or.inr (Or.inr (Or.inr (Or.inr rfl))), rfl⟩, e5⟩
    · rintro ⟨_, ⟨α, rfl | rfl | rfl | rfl | rfl, rfl⟩, rfl⟩
      · exact Or.inl e1
      · exact Or.inr (Or.inl e2)
      · exact Or.inr (Or.inr (Or.inl e3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl e4)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr e5)))
  have hk2 : Ideal.span {(X 2 : MvPolynomial (Fin 5) K) ^ 7, X 3 ^ 8, X 4 ^ 10,
        X 2 ^ 3 * X 3 * X 4 ^ 2} = expIdeal (List.finRange 5) K
      [ ![0, 0, 7, 0, 0], ![0, 0, 0, 8, 0], ![0, 0, 0, 0, 10], ![0, 0, 3, 1, 2] ] := by
    rw [expIdeal_def]; congr 1; ext f
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    have e1 := monomial_expFun_fin5 K 0 0 7 0 0
    have e2 := monomial_expFun_fin5 K 0 0 0 8 0
    have e3 := monomial_expFun_fin5 K 0 0 0 0 10
    have e4 := monomial_expFun_fin5 K 0 0 3 1 2
    simp only [pow_zero, pow_one, one_mul, mul_one] at e1 e2 e3 e4
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨_, ⟨![0, 0, 7, 0, 0], Or.inl rfl, rfl⟩, e1⟩
      · exact ⟨_, ⟨![0, 0, 0, 8, 0], Or.inr (Or.inl rfl), rfl⟩, e2⟩
      · exact ⟨_, ⟨![0, 0, 0, 0, 10], Or.inr (Or.inr (Or.inl rfl)), rfl⟩, e3⟩
      · exact ⟨_, ⟨![0, 0, 3, 1, 2], Or.inr (Or.inr (Or.inr rfl)), rfl⟩, e4⟩
    · rintro ⟨_, ⟨α, rfl | rfl | rfl | rfl, rfl⟩, rfl⟩
      · exact Or.inl e1
      · exact Or.inr (Or.inl e2)
      · exact Or.inr (Or.inr (Or.inl e3))
      · exact Or.inr (Or.inr (Or.inr e4))
  constructor
  · rw [hk1, colon_X_pow_expIdeal, expIdeal_def]
    congr 1; ext f
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hs1 : expFunToFinsupp (List.finRange 5) (subVar (1 : Fin 5) 2 ![0, 4, 0, 0, 0]) =
        expFunToFinsupp (List.finRange 5) ![0, 2, 0, 0, 0] :=
      finsupp_fin_ext _ _ fun i ↦ by fin_cases i <;> simp [subVar_apply]
    have hs2 : expFunToFinsupp (List.finRange 5) (subVar (1 : Fin 5) 2 ![0, 0, 7, 0, 0]) =
        expFunToFinsupp (List.finRange 5) ![0, 0, 7, 0, 0] :=
      finsupp_fin_ext _ _ fun i ↦ by fin_cases i <;> simp [subVar_apply]
    have hs3 : expFunToFinsupp (List.finRange 5) (subVar (1 : Fin 5) 2 ![0, 0, 0, 8, 0]) =
        expFunToFinsupp (List.finRange 5) ![0, 0, 0, 8, 0] :=
      finsupp_fin_ext _ _ fun i ↦ by fin_cases i <;> simp [subVar_apply]
    have hs4 : expFunToFinsupp (List.finRange 5) (subVar (1 : Fin 5) 2 ![0, 0, 0, 0, 10]) =
        expFunToFinsupp (List.finRange 5) ![0, 0, 0, 0, 10] :=
      finsupp_fin_ext _ _ fun i ↦ by fin_cases i <;> simp [subVar_apply]
    have hs5 : expFunToFinsupp (List.finRange 5) (subVar (1 : Fin 5) 2 ![0, 2, 3, 1, 2]) =
        expFunToFinsupp (List.finRange 5) ![0, 0, 3, 1, 2] :=
      finsupp_fin_ext _ _ fun i ↦ by fin_cases i <;> simp [subVar_apply]
    constructor
    · rintro ⟨_, ⟨β, ⟨α, rfl | rfl | rfl | rfl | rfl, rfl⟩, rfl⟩, rfl⟩
      · exact Or.inl (by simpa [hs1] using monomial_expFun_fin5 K 0 2 0 0 0)
      · exact Or.inr (Or.inl (by simpa [hs2] using monomial_expFun_fin5 K 0 0 7 0 0))
      · exact Or.inr (Or.inr (Or.inl
          (by simpa [hs3] using monomial_expFun_fin5 K 0 0 0 8 0)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          (by simpa [hs4] using monomial_expFun_fin5 K 0 0 0 0 10))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          (by simpa [hs5] using monomial_expFun_fin5 K 0 0 3 1 2))))
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨_, ⟨_, ⟨![0, 4, 0, 0, 0], Or.inl rfl, rfl⟩, rfl⟩,
          by simpa [hs1] using monomial_expFun_fin5 K 0 2 0 0 0⟩
      · exact ⟨_, ⟨_, ⟨![0, 0, 7, 0, 0], Or.inr (Or.inl rfl), rfl⟩, rfl⟩,
          by simpa [hs2] using monomial_expFun_fin5 K 0 0 7 0 0⟩
      · exact ⟨_, ⟨_, ⟨![0, 0, 0, 8, 0], Or.inr (Or.inr (Or.inl rfl)), rfl⟩, rfl⟩,
          by simpa [hs3] using monomial_expFun_fin5 K 0 0 0 8 0⟩
      · exact ⟨_, ⟨_, ⟨![0, 0, 0, 0, 10], Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩, rfl⟩,
          by simpa [hs4] using monomial_expFun_fin5 K 0 0 0 0 10⟩
      · exact ⟨_, ⟨_, ⟨![0, 2, 3, 1, 2], Or.inr (Or.inr (Or.inr (Or.inr rfl))), rfl⟩, rfl⟩,
          by simpa [hs5] using monomial_expFun_fin5 K 0 0 3 1 2⟩
  · rw [hk2, colon_X_pow_expIdeal, expIdeal_def]
    congr 1; ext f
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hs1 : expFunToFinsupp (List.finRange 5) (subVar (2 : Fin 5) 3 ![0, 0, 7, 0, 0]) =
        expFunToFinsupp (List.finRange 5) ![0, 0, 4, 0, 0] :=
      finsupp_fin_ext _ _ fun i ↦ by fin_cases i <;> simp [subVar_apply]
    have hs2 : expFunToFinsupp (List.finRange 5) (subVar (2 : Fin 5) 3 ![0, 0, 0, 8, 0]) =
        expFunToFinsupp (List.finRange 5) ![0, 0, 0, 8, 0] :=
      finsupp_fin_ext _ _ fun i ↦ by fin_cases i <;> simp [subVar_apply]
    have hs3 : expFunToFinsupp (List.finRange 5) (subVar (2 : Fin 5) 3 ![0, 0, 0, 0, 10]) =
        expFunToFinsupp (List.finRange 5) ![0, 0, 0, 0, 10] :=
      finsupp_fin_ext _ _ fun i ↦ by fin_cases i <;> simp [subVar_apply]
    have hs4 : expFunToFinsupp (List.finRange 5) (subVar (2 : Fin 5) 3 ![0, 0, 3, 1, 2]) =
        expFunToFinsupp (List.finRange 5) ![0, 0, 0, 1, 2] :=
      finsupp_fin_ext _ _ fun i ↦ by fin_cases i <;> simp [subVar_apply]
    constructor
    · rintro ⟨_, ⟨β, ⟨α, rfl | rfl | rfl | rfl, rfl⟩, rfl⟩, rfl⟩
      · exact Or.inl (by simpa [hs1] using monomial_expFun_fin5 K 0 0 4 0 0)
      · exact Or.inr (Or.inl (by simpa [hs2] using monomial_expFun_fin5 K 0 0 0 8 0))
      · exact Or.inr (Or.inr (Or.inl
          (by simpa [hs3] using monomial_expFun_fin5 K 0 0 0 0 10)))
      · exact Or.inr (Or.inr (Or.inr
          (by simpa [hs4] using monomial_expFun_fin5 K 0 0 0 1 2)))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨_, ⟨_, ⟨![0, 0, 7, 0, 0], Or.inl rfl, rfl⟩, rfl⟩,
          by simpa [hs1] using monomial_expFun_fin5 K 0 0 4 0 0⟩
      · exact ⟨_, ⟨_, ⟨![0, 0, 0, 8, 0], Or.inr (Or.inl rfl), rfl⟩, rfl⟩,
          by simpa [hs2] using monomial_expFun_fin5 K 0 0 0 8 0⟩
      · exact ⟨_, ⟨_, ⟨![0, 0, 0, 0, 10], Or.inr (Or.inr (Or.inl rfl)), rfl⟩, rfl⟩,
          by simpa [hs3] using monomial_expFun_fin5 K 0 0 0 0 10⟩
      · exact ⟨_, ⟨_, ⟨![0, 0, 3, 1, 2], Or.inr (Or.inr (Or.inr rfl)), rfl⟩, rfl⟩,
          by simpa [hs4] using monomial_expFun_fin5 K 0 0 0 1 2⟩

theorem ex6_3_findConstrainedOrder :
    findConstrainedOrder 4 (List.finRange 5) ex6_3Exps = some [0, 1, 2, 3] := by decide

/-- The `(4, 5)`-table with top row `[2, 4, 7, 8, 10]` and color matrix entries
`α₁₁ = 1, α₂₂ = 2, α₃₃ = 4, α₄₄ = 7, α₄₅ = 8`. -/
@[expose] def ex6_3Table : Table 4 5 where
  lt_cols := by decide
  entry := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 2 | 0, 1 => 4 | 0, 2 => 7 | 0, 3 => 8 | 0, 4 => 10
    | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 0 | 1, 3 => 0 | 1, 4 => 0
    | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 0 | 2, 3 => 0 | 2, 4 => 0
    | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 4 | 3, 3 => 0 | 3, 4 => 0
    | 4, 0 => 0 | 4, 1 => 0 | 4, 2 => 0 | 4, 3 => 7 | 4, 4 => 8
  entry_eq_zero_of_gt := by decide
  col_sum_le := by decide
  color_sum_eq := by decide

theorem ex6_3Table_isNormalForm : ex6_3Table.IsNormalForm := by
  rw [Table.isNormalForm_iff_of_pos (by decide)]
  simp only [Table.diagAlpha_apply, Table.alpha_apply, ex6_3Table, Matrix.of_apply]; decide

theorem ex6_3Table_ideal (K : Type*) [CommSemiring K] : ex6_3Table.ideal K = ex6_3Ideal K := by
  rw [Table.ideal_eq_span_monomial, ex6_3Ideal]
  have hflt4 : (Finset.univ.filter fun u : Fin 4 ↦ u.1 < (4 : Fin 5).1) = {0, 1, 2, 3} := by
    decide
  have h44 : ex6_3Table.genExp 4 4 = Finsupp.single 0 1 + Finsupp.single 1 2 +
      Finsupp.single 2 3 + Finsupp.single 3 1 + Finsupp.single 4 2 := by
    refine Finsupp.ext (fin5_cases ?_ ?_ ?_ ?_ ?_) <;>
    · rw [Table.genExp_apply, hflt4]
      simp [Finset.sum_insert, Finset.sum_singleton, ex6_3Table]
  have hm_poly : (X 0 : MvPolynomial (Fin 5) K) * X 1 ^ 2 * X 2 ^ 3 * X 3 * X 4 ^ 2 =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 2 + Finsupp.single 2 3 +
        Finsupp.single 3 1 + Finsupp.single 4 2) 1 := by
    rw [X_eq_monomial_one 0, X_pow_eq_monomial, X_pow_eq_monomial, X_eq_monomial_one 3,
      X_pow_eq_monomial, monomial_mul_monomial, monomial_mul_monomial, monomial_mul_monomial,
      monomial_mul_monomial, one_mul, one_mul, one_mul, one_mul]
  have h00 : ex6_3Table.genExp 0 0 = Finsupp.single 0 2 := by rw [Table.genExp_zero]; rfl
  have h01 : ex6_3Table.genExp 0 1 = Finsupp.single 1 4 := by rw [Table.genExp_zero]; rfl
  have h02 : ex6_3Table.genExp 0 2 = Finsupp.single 2 7 := by rw [Table.genExp_zero]; rfl
  have h03 : ex6_3Table.genExp 0 3 = Finsupp.single 3 8 := by rw [Table.genExp_zero]; rfl
  have h04 : ex6_3Table.genExp 0 4 = Finsupp.single 4 10 := by rw [Table.genExp_zero]; rfl
  have hdiag_mem : ∀ j : Fin 5, (X j : MvPolynomial (Fin 5) K) ^ ex6_3Table.entry 0 j ∈
      Ideal.span {(X 0 : MvPolynomial (Fin 5) K) ^ 2, X 1 ^ 4, X 2 ^ 7, X 3 ^ 8, X 4 ^ 10,
        X 0 * X 1 ^ 2 * X 2 ^ 3 * X 3 * X 4 ^ 2} := fun j ↦ by
    rcases fin5_eq j with rfl | rfl | rfl | rfl | rfl
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · exact Ideal.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · exact Ideal.subset_span (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨_, ⟨⟨⟨r, j⟩, hrj⟩, _, rfl⟩, rfl⟩
    dsimp only
    by_cases hr0 : r = 0
    · subst hr0
      rw [Table.genExp_zero, ← X_pow_eq_monomial]
      exact hdiag_mem j
    · by_cases hj4 : r = 4 ∧ j = 4
      · rcases hj4 with ⟨rfl, rfl⟩
        rw [h44, ← hm_poly]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))))
      · have hr4 : r.1 < 4 := by
          by_contra hrge
          dsimp only at hrj
          have hr5 := r.2; have hj5 := j.2
          exact hj4 ⟨Fin.ext (by change r.1 = 4; omega), Fin.ext (by change j.1 = 4; omega)⟩
        have hzero_col : ∀ u : Fin 4, u.1 < r.1 → ex6_3Table.entry u.succ j = 0 := by
          intro u hu
          have huj : u.1 < j.1 := hu.trans_le hrj
          have hu3 : u.1 < 3 := by omega
          rcases fin4_eq u with rfl | rfl | rfl | rfl <;>
            rcases fin5_eq j with rfl | rfl | rfl | rfl | rfl <;>
            first | exact absurd hu3 (by decide) | exact absurd huj (by decide) | rfl
        have hle_j : Finsupp.single j (ex6_3Table.entry 0 j) ≤ ex6_3Table.genExp r j := by
          rw [Finsupp.single_le_iff, Table.genExp_apply_self,
            Finset.sum_eq_zero (fun u hu ↦ hzero_col u (Finset.mem_filter.mp hu).2), Nat.sub_zero]
        refine monomial_one_mem_of_le hle_j ?_
        rw [← X_pow_eq_monomial]
        exact hdiag_mem j
  · intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Ideal.subset_span ⟨_, ⟨⟨(0, 0), by decide⟩, Set.mem_univ _, rfl⟩,
        by dsimp only; rw [h00, X_pow_eq_monomial]⟩
    · exact Ideal.subset_span ⟨_, ⟨⟨(0, 1), by decide⟩, Set.mem_univ _, rfl⟩,
        by dsimp only; rw [h01, X_pow_eq_monomial]⟩
    · exact Ideal.subset_span ⟨_, ⟨⟨(0, 2), by decide⟩, Set.mem_univ _, rfl⟩,
        by dsimp only; rw [h02, X_pow_eq_monomial]⟩
    · exact Ideal.subset_span ⟨_, ⟨⟨(0, 3), by decide⟩, Set.mem_univ _, rfl⟩,
        by dsimp only; rw [h03, X_pow_eq_monomial]⟩
    · exact Ideal.subset_span ⟨_, ⟨⟨(0, 4), by decide⟩, Set.mem_univ _, rfl⟩,
        by dsimp only; rw [h04, X_pow_eq_monomial]⟩
    · exact Ideal.subset_span ⟨_, ⟨⟨(4, 4), by decide⟩, Set.mem_univ _, rfl⟩,
        by dsimp only; rw [h44, ← hm_poly]⟩

theorem ex6_3_isTableIdeal (K : Type*) [CommSemiring K] : IsTableIdeal (ex6_3Ideal K) :=
  isTableIdeal_iff.mpr ⟨GenTable.ofTable ex6_3Table,
    (GenTable.ofTable_ideal K ex6_3Table).trans (ex6_3Table_ideal K)⟩

theorem ex6_3_isTableIdealFin_eq_true : isTableIdealFin 5 ex6_3Exps = true :=
  (isTableIdealFin_eq_true_iff 5 ex6_3Exps ℤ).mpr
    (ex6_3Ideal_eq_expIdeal ℤ ▸ ex6_3_isTableIdeal ℤ)

end Sec6Example3

end Papers.arxiv_2109_11417

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu Mondal, Krishnendu Paul, Shameek
   Paul, "On a different weighted zero-sum constant", arXiv:2110.02539,
   https://arxiv.org/abs/2110.02539. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.PrimePowerWeights

import Mathlib.Data.ZMod.Units

/-!
# Unit Weights and Consecutive Weighted Zero-Sum Constants over Modular Rings

Formalization of Section 1 (introductory consecutive zero-sum theory, general `R`-module bounds,
and `ZMod n \ {0}` evaluation) and Section 4 (unit weights `U(n)` over `ZMod n`,
supermultiplicativity, prime-power CRT and divisibility reductions, and exact evaluation
`C_{U(n)}(n) = 2 ^ Ω(n)` for odd `n`) of Santanu Mondal, Krishnendu Paul, and Shameek Paul,
*On a different weighted zero-sum constant* (`main.tex`).

## Main declarations

All public declarations live in `namespace Papers.arxiv_2110_02539`:
- **Ordered consecutive product-one pigeonhole & Davenport bound**:
  `exists_le_consec_prod_eq_one_of_card_le` and `seqDavenport_le_card_of_finite`.
- **Module weighted zero-sum bounds & cyclic groups**:
  `weighted_constants_pos_and_le_card` and `weightedConsecZeroSum_one_of_isAddCyclic`.
- **Nonzero weights `ZMod n \ {0}` and prime unit weights**:
  `compl_zero_nonempty_iff`, `weightedConsecZeroSum_compl_zero_one`,
  `weightedConsecZeroSum_compl_zero`, `weightedConsecZeroSum_unitPowSet_one_prime`, and
  `not_exists_infix_length_isWeightedZeroSum`.
- **Supermultiplicativity, CRT, and divisibility lifting**:
  `weightedConsecZeroSum_mul_ge_of_castHom_subset`,
  `weightedConsecZeroSum_unitPowSet_one_ge_two_pow_omega`,
  `weightedConsecZeroSum_unitPowSet_two_pow`,
  `isWeightedZeroSum_unitPowSet_one_iff_prime_dvd`,
  `isWeightedZeroSum_unitPowSet_iff_prime_dvd`,
  `exists_castHom_eq_of_mem_unitPowSet`,
  `castHom_div_val_eq`,
  `isWeightedZeroSum_unitPowSet_of_dvd`, and
  `isWeightedZeroSum_unitPowSet_one_and_two_of_dvd`.
- **Griffiths' lemma, odd-modulus exact formula, and composite witnesses**:
  `isWeightedZeroSum_unitPowSet_one_of_primePow_coprime_seq`,
  `weightedConsecZeroSum_unitPowSet_one_le_of_odd`,
  `weightedConsecZeroSum_unitPowSet_one_eq_of_odd`, and
  `odd_unit_weightedConsecZeroSum_composite_witnesses`.

## Source correspondence

Corresponds to Sections 1 and 4 of `main.tex`:
- Theorem 1 (L67–69): `exists_le_consec_prod_eq_one_of_card_le`
- Inequality `D(G) ≤ |G|` (L83): `seqDavenport_le_card_of_finite`
- Observation 1 (L102–104): `weighted_constants_pos_and_le_card`
- Corollary 1 (L111–113): `weightedConsecZeroSum_one_of_isAddCyclic`
- Theorem 2 (L119–120): `compl_zero_nonempty_iff`,
  `weightedConsecZeroSum_compl_zero_one`, `weightedConsecZeroSum_compl_zero`
- Prime remark (L127): `weightedConsecZeroSum_unitPowSet_one_prime`
- Section 1 Bullet 1 (L130): `weightedConsecZeroSum_unitPowSet_one_eq_of_odd`
- Section 1 Bullet 7 (L142): `weightedConsecZeroSum_mul_ge_of_castHom_subset`
- Observation 2 (L146): `not_exists_infix_length_isWeightedZeroSum`
- Lemma 3 (L297–299): `weightedConsecZeroSum_mul_ge_of_castHom_subset`
- Corollary 2 (L315–317): `weightedConsecZeroSum_unitPowSet_one_ge_two_pow_omega`
- Corollary 3 (L323–325): `weightedConsecZeroSum_unitPowSet_two_pow`
- Observation 3 (L333–335): `isWeightedZeroSum_unitPowSet_one_iff_prime_dvd`
- Observation 4 (L339–341): `isWeightedZeroSum_unitPowSet_iff_prime_dvd`
- Lemma 4 (L344–346): `exists_castHom_eq_of_mem_unitPowSet` (generalized to any divisor)
- Lemma 5 (L355–357): `castHom_div_val_eq`, `isWeightedZeroSum_unitPowSet_of_dvd`,
  `isWeightedZeroSum_unitPowSet_one_and_two_of_dvd` (generalized to any divisor)
- Lemma 6 (L368–370): `isWeightedZeroSum_unitPowSet_one_of_primePow_coprime_seq`
- Theorem 8 (L372–374): `weightedConsecZeroSum_unitPowSet_one_le_of_odd`
- Corollary 4 (L401–403): `weightedConsecZeroSum_unitPowSet_one_eq_of_odd`
- Non-vacuity composite & power-of-two witnesses:
  `odd_unit_weightedConsecZeroSum_composite_witnesses`
-/

@[expose] public section

open scoped BigOperators ArithmeticFunction.Omega

namespace Papers.arxiv_2110_02539

/-- In any finite group `G`, every sequence `S` of length `k ≥ |G|` admits indices `i ≤ j` such
that the contiguous slice `x_i x_{i+1} ⋯ x_j` multiplies to `1`. -/
theorem exists_le_consec_prod_eq_one_of_card_le {G : Type*} [Group G] [Finite G] {k : ℕ}
    (hk : Nat.card G ≤ k) {S : List G} (hS : S.length = k) :
    ∃ i j : Fin S.length, i ≤ j ∧ ((S.drop i.1).take (j.1 - i.1 + 1)).prod = 1 := by
  have hconsec : S.HasConsecProdOneSubseq := List.prefix_prod_pigeonhole (hS ▸ hk)
  rcases List.hasConsecProdOneSubseq_iff.mp hconsec with ⟨T, hTne, ⟨L, R, hLR⟩, hT⟩
  have hTpos : 0 < T.length := List.length_pos_iff.mpr hTne
  have hlen : L.length + T.length + R.length = S.length := by
    have h := congrArg List.length hLR
    simp only [List.length_append] at h
    omega
  let i : Fin S.length := ⟨L.length, by omega⟩
  let j : Fin S.length := ⟨L.length + T.length - 1, by omega⟩
  refine ⟨i, j, Fin.mk_le_mk.mpr (by omega), ?_⟩
  have hslice : (S.drop i.1).take (j.1 - i.1 + 1) = T := by
    have hsub : j.1 - i.1 + 1 = T.length := by dsimp [i, j]; omega
    rw [hsub]
    dsimp [i]
    rw [← hLR, List.append_assoc, List.drop_left, List.take_left]
  rw [hslice]
  exact List.isProdOne_iff.mp hT

/-- For every finite group `G`, the ordered sequence Davenport constant satisfies `D(G) ≤ |G|`. -/
theorem seqDavenport_le_card_of_finite (G : Type*) [Group G] [Finite G] :
    Group.seqDavenport G ≤ Nat.card G :=
  Group.seqDavenport_le_card G

/-- For any finite `R`-module `M` (over a ring `R`) and nonempty weight set `A ⊆ R`, both
weighted subsequence sets are nonempty, `0 < D_A(M)`, `D_A(M) ≤ C_A(M)`, and `C_A(M) ≤ |M|`. -/
theorem weighted_constants_pos_and_le_card {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Finite M] {A : Set R} (hA : A.Nonempty) :
    ({k : ℕ | 0 < k ∧ ∀ S : List M, S.length = k → S.HasWeightedZeroSumSubseq A}.Nonempty ∧
      {k : ℕ | 0 < k ∧ ∀ S : List M, S.length = k → S.HasWeightedConsecZeroSum A}.Nonempty) ∧
      0 < Module.weightedDavenport R M A ∧
      Module.weightedDavenport R M A ≤ Module.weightedConsecZeroSum R M A ∧
      Module.weightedConsecZeroSum R M A ≤ Nat.card M := by
  refine ⟨⟨⟨Nat.card M, Nat.card_pos, fun _ hS ↦
      List.hasWeightedZeroSumSubseq_of_card_le hA hS.ge⟩,
    ⟨Nat.card M, Nat.card_pos, fun _ hS ↦
      List.hasWeightedConsecZeroSum_of_card_le hA hS.ge⟩⟩,
    Module.weightedDavenport_pos R M hA,
    Module.weightedDavenport_le_weightedConsecZeroSum R M hA,
    Module.weightedConsecZeroSum_le_card R M hA⟩

/-- For any finite cyclic additive group `G`, the unweighted consecutive zero-sum constant
`C(G)` equals `|G|`. -/
theorem weightedConsecZeroSum_one_of_isAddCyclic (G : Type*) [AddCommGroup G] [Finite G]
    [IsAddCyclic G] :
    Module.weightedConsecZeroSum ℤ G ({1} : Set ℤ) = Nat.card G :=
  AddCommGroup.consecZeroSum_eq_card_of_isAddCyclic G

/-- The set `{x : ZMod n | x ≠ 0}` is nonempty if and only if `n ≠ 1`. -/
theorem compl_zero_nonempty_iff (n : ℕ) : ({x : ZMod n | x ≠ 0}).Nonempty ↔ n ≠ 1 := by
  constructor
  · rintro ⟨x, hx⟩ rfl
    exact hx (Subsingleton.elim x 0)
  · intro hn
    have hnt : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr hn
    exact ⟨1, one_ne_zero⟩

/-- When `n = 1`, `{x : ZMod 1 | x ≠ 0}` is empty and `C_A(1) = 0`. -/
theorem weightedConsecZeroSum_compl_zero_one :
    Module.weightedConsecZeroSum (ZMod 1) (ZMod 1) {x : ZMod 1 | x ≠ 0} = 0 := by
  have hempty : ({x : ZMod 1 | x ≠ 0} : Set (ZMod 1)) = ∅ := by
    ext x
    simp [Subsingleton.elim x 0]
  rw [hempty, Module.weightedConsecZeroSum_empty]

/-- For `2 ≤ n`, taking all nonzero weights `A = ZMod n \ {0}` yields `C_A(n) = 2`. -/
theorem weightedConsecZeroSum_compl_zero {n : ℕ} (hn : 2 ≤ n) :
    Module.weightedConsecZeroSum (ZMod n) (ZMod n) {x : ZMod n | x ≠ 0} = 2 := by
  have hnz : NeZero n := ⟨by omega⟩
  have hnt : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  let A : Set (ZMod n) := {x : ZMod n | x ≠ 0}
  have hA : A.Nonempty := (compl_zero_nonempty_iff n).mpr (by omega)
  have hgt : 1 < Module.weightedConsecZeroSum (ZMod n) (ZMod n) A := by
    rw [Module.lt_weightedConsecZeroSum_iff hA]
    refine ⟨[1], rfl, ?_⟩
    rw [List.hasWeightedConsecZeroSum_singleton]
    rintro ⟨a, ha, ha1⟩
    have ha0 : a ≠ 0 := ha
    exact ha0 (by simpa using ha1)
  have hle : Module.weightedConsecZeroSum (ZMod n) (ZMod n) A ≤ 2 := by
    rw [Module.weightedConsecZeroSum_le_iff hA]
    refine ⟨by omega, fun S hS ↦ ?_⟩
    rcases S with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hS
    rw [List.hasWeightedConsecZeroSum_pair]
    by_cases hx : x = 0
    · exact Or.inl ⟨1, one_ne_zero, by simp [hx]⟩
    · by_cases hy : y = 0
      · exact Or.inr (Or.inl ⟨1, one_ne_zero, by simp [hy]⟩)
      · refine Or.inr (Or.inr ⟨y, hy, -x, neg_ne_zero.mpr hx, ?_⟩)
        simp only [smul_eq_mul]
        ring
  exact le_antisymm hle hgt

/-- For every prime `p`, `C_{U(p)}(p) = 2`. -/
theorem weightedConsecZeroSum_unitPowSet_one_prime {p : ℕ} (hp : p.Prime) :
    Module.weightedConsecZeroSum (ZMod p) (ZMod p) (ZMod.unitPowSet p 1) = 2 := by
  rw [ZMod.unitPowSet_one_eq_ne_zero_of_prime hp]
  exact weightedConsecZeroSum_compl_zero hp.two_le

/-- For `1 ≤ m` and `A ⊆ ZMod n \ {0}`, the periodic sequence `(1, 0, …, 0, 1, 0, …, 0, …)` of
arbitrary length `L` has no `A`-weighted zero-sum consecutive subsequence of exact length `m`. -/
theorem not_exists_infix_length_isWeightedZeroSum {n m : ℕ} (hm : 1 ≤ m)
    {A : Set (ZMod n)} (hA : A ⊆ {x : ZMod n | x ≠ 0}) (L : ℕ) :
    let S : List (ZMod n) := List.ofFn fun i : Fin L ↦ if i.1 % m = 0 then 1 else 0
    ¬ ∃ T : List (ZMod n), T.length = m ∧ T <:+: S ∧ T.IsWeightedZeroSum A := by
  intro S
  rintro ⟨T, hTlen, ⟨L₁, L₂, hLR⟩, hTwzs⟩
  rcases List.isWeightedZeroSum_iff.mp hTwzs with ⟨a, ha, hsum⟩
  have hm0 : 0 < m := hm
  have hlen_le : L₁.length + T.length ≤ S.length := by
    have h := congrArg List.length hLR
    simp only [List.length_append] at h
    omega
  have hSlen : S.length = L := List.length_ofFn
  let j₀ : Fin T.length := ⟨(m - L₁.length % m) % m, by
    rw [hTlen]
    exact Nat.mod_lt _ hm0⟩
  have hmod_zero : (L₁.length + j₀.1) % m = 0 := by
    rcases Nat.eq_zero_or_pos (L₁.length % m) with hk0 | hkpos
    · have hj0 : j₀.1 = 0 := by simp [j₀, hk0]
      rw [hj0, add_zero]
      exact hk0
    · have hlt : L₁.length % m < m := Nat.mod_lt _ hm0
      have hj0 : j₀.1 = m - L₁.length % m := by
        dsimp [j₀]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hj0, Nat.add_mod, Nat.mod_eq_of_lt (by omega : m - L₁.length % m < m)]
      have hsum_m : L₁.length % m + (m - L₁.length % m) = m := by omega
      rw [hsum_m, Nat.mod_self]
  have hmod_ne : ∀ j : Fin T.length, j ≠ j₀ → (L₁.length + j.1) % m ≠ 0 := by
    intro j hne hzero
    have hj_lt : j.1 < m := hTlen ▸ j.2
    have hmod_add : (L₁.length % m + j.1) % m = 0 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hj_lt] at hzero
      exact hzero
    rcases Nat.eq_zero_or_pos (L₁.length % m) with hk0 | hkpos
    · rw [hk0, zero_add, Nat.mod_eq_of_lt hj_lt] at hmod_add
      apply hne
      ext
      simpa [j₀, hk0] using hmod_add
    · obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod_add
      have hlt_k : L₁.length % m < m := Nat.mod_lt _ hm0
      have hq1 : q = 1 := by nlinarith
      rw [hq1, mul_one] at hq
      have hj_eq : j.1 = m - L₁.length % m := by omega
      have hj0_eq : j₀.1 = m - L₁.length % m := by
        dsimp [j₀]
        exact Nat.mod_eq_of_lt (by omega)
      apply hne
      ext
      rw [hj_eq, hj0_eq]
  have hget : ∀ j : Fin T.length,
      T[j.1] = if (L₁.length + j.1) % m = 0 then (1 : ZMod n) else 0 := by
    intro j
    have hlt_S : L₁.length + j.1 < S.length := by omega
    have hlt_L : L₁.length + j.1 < L := by omega
    have hopt : some T[j.1] = some (S[L₁.length + j.1]'hlt_S) := by
      rw [← List.getElem?_eq_getElem hlt_S, ← hLR, List.append_assoc,
        List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_append_left j.2, List.getElem?_eq_getElem]
    have hT_get : T[j.1] = S[L₁.length + j.1]'hlt_S := Option.some.inj hopt
    rw [hT_get]
    dsimp [S]
    rw [List.getElem_ofFn]
  have hzero_term : ∀ j : Fin T.length, j ≠ j₀ → a j • T[j] = 0 := by
    intro j hne
    rw [Fin.getElem_fin, hget j]
    split_ifs with h
    · exact absurd h (hmod_ne j hne)
    · exact smul_zero _
  have hsum_single : ∑ j : Fin T.length, a j • T[j] = a j₀ • T[j₀] :=
    Finset.sum_eq_single j₀ (fun j _ hne ↦ hzero_term j hne) (fun h ↦ absurd (Finset.mem_univ j₀) h)
  have ha0 : a j₀ = 0 := by
    have h1 : a j₀ • T[j₀] = 0 := hsum_single.symm.trans hsum
    have hj0_val : T[j₀] = 1 := by
      rw [Fin.getElem_fin, hget j₀]
      simp [hmod_zero]
    rw [hj0_val, smul_eq_mul, mul_one] at h1
    exact h1
  have hne0 : a j₀ ≠ 0 := hA (ha j₀)
  exact hne0 ha0

/-- Supermultiplicativity of `C_A(n)`: if `n = m₁ * m₂` with `m₁, m₂ ≠ 0`, `A ⊆ ZMod n` is
nonempty, and `castHom` maps `A` into `A₁` and `A₂`, then `C_{A₁}(m₁) * C_{A₂}(m₂) ≤ C_A(n)`. -/
theorem weightedConsecZeroSum_mul_ge_of_castHom_subset {n m₁ m₂ : ℕ} (hm₁ : m₁ ≠ 0)
    (hm₂ : m₂ ≠ 0) (hn : n = m₁ * m₂) {A : Set (ZMod n)} (hA : A.Nonempty)
    {A₁ : Set (ZMod m₁)} {A₂ : Set (ZMod m₂)}
    (hf₁ : ZMod.castHom (hn ▸ dvd_mul_right m₁ m₂) (ZMod m₁) '' A ⊆ A₁)
    (hf₂ : ZMod.castHom (hn ▸ dvd_mul_left m₂ m₁) (ZMod m₂) '' A ⊆ A₂) :
    Module.weightedConsecZeroSum (ZMod m₁) (ZMod m₁) A₁ *
        Module.weightedConsecZeroSum (ZMod m₂) (ZMod m₂) A₂ ≤
      Module.weightedConsecZeroSum (ZMod n) (ZMod n) A := by
  subst hn
  have hm1_nz : NeZero m₁ := ⟨hm₁⟩
  have hm2_nz : NeZero m₂ := ⟨hm₂⟩
  have hA₁ : A₁.Nonempty := (hA.image _).mono hf₁
  have hA₂ : A₂.Nonempty := (hA.image _).mono hf₂
  exact ZMod.weightedConsecZeroSum_mul_ge hA hA₁ hA₂ hf₁ hf₂

/-- For every nonzero natural number `n`, `2 ^ Ω n ≤ C_{U(n)}(n)`. -/
theorem weightedConsecZeroSum_unitPowSet_one_ge_two_pow_omega {n : ℕ} (hn : n ≠ 0) :
    2 ^ Ω n ≤ Module.weightedConsecZeroSum (ZMod n) (ZMod n) (ZMod.unitPowSet n 1) :=
  ZMod.weightedConsecZeroSum_unitPowSet_one_ge_two_pow n hn

/-- For any power of two `n = 2 ^ k`, `C_{U(n)}(n) = C_{±1}(n) = n`. -/
theorem weightedConsecZeroSum_unitPowSet_two_pow {n k : ℕ} (hn : n = 2 ^ k) :
    Module.weightedConsecZeroSum (ZMod n) (ZMod n) (ZMod.unitPowSet n 1) = n ∧
      Module.weightedConsecZeroSum (ZMod n) (ZMod n) ({1, -1} : Set (ZMod n)) = n := by
  subst hn
  have hne0 : 2 ^ k ≠ 0 := pow_ne_zero k (by decide)
  have hnz : NeZero (2 ^ k) := ⟨hne0⟩
  have hΩ : Ω (2 ^ k) = k := by
    rw [ArithmeticFunction.cardFactors_pow,
      ArithmeticFunction.cardFactors_apply_prime Nat.prime_two, mul_one]
  have hlow : 2 ^ k ≤
      Module.weightedConsecZeroSum (ZMod (2 ^ k)) (ZMod (2 ^ k)) (ZMod.unitPowSet (2 ^ k) 1) := by
    simpa [hΩ] using weightedConsecZeroSum_unitPowSet_one_ge_two_pow_omega hne0
  have hsub₁ : ({1, -1} : Set (ZMod (2 ^ k))) ⊆ ZMod.unitPowSet (2 ^ k) 1 := by
    rintro x (rfl | rfl)
    · exact ZMod.one_mem_unitPowSet (2 ^ k) 1
    · exact ZMod.neg_one_mem_unitPowSet_of_odd odd_one
  have hsub₂ : ({1} : Set (ZMod (2 ^ k))) ⊆ ({1, -1} : Set (ZMod (2 ^ k))) := by simp
  have hmid :
      Module.weightedConsecZeroSum (ZMod (2 ^ k)) (ZMod (2 ^ k)) (ZMod.unitPowSet (2 ^ k) 1) ≤
        Module.weightedConsecZeroSum (ZMod (2 ^ k)) (ZMod (2 ^ k)) ({1, -1} : Set (ZMod (2 ^ k))) :=
    Module.weightedConsecZeroSum_antitone (ZMod (2 ^ k)) (ZMod (2 ^ k)) ⟨1, by simp⟩ hsub₁
  have hhigh :
      Module.weightedConsecZeroSum (ZMod (2 ^ k)) (ZMod (2 ^ k)) ({1, -1} : Set (ZMod (2 ^ k))) ≤
        Module.weightedConsecZeroSum (ZMod (2 ^ k)) (ZMod (2 ^ k)) ({1} : Set (ZMod (2 ^ k))) :=
    Module.weightedConsecZeroSum_antitone (ZMod (2 ^ k)) (ZMod (2 ^ k))
      (Set.singleton_nonempty 1) hsub₂
  have hone :
      Module.weightedConsecZeroSum (ZMod (2 ^ k)) (ZMod (2 ^ k)) ({1} : Set (ZMod (2 ^ k))) =
        2 ^ k :=
    ZMod.weightedConsecZeroSum_one (2 ^ k)
  omega

/-- A sequence `S` over `ZMod n` (`n ≠ 0`) is `U(n)^j`-weighted zero-sum if and only if for every
prime divisor `p` of `n`, its projection to `ZMod (p ^ v_p(n))` is `U(p ^ v_p(n))^j`-weighted
zero-sum. -/
theorem isWeightedZeroSum_unitPowSet_iff_prime_dvd {n : ℕ} (hn : n ≠ 0) (j : ℕ)
    {S : List (ZMod n)} :
    S.IsWeightedZeroSum (ZMod.unitPowSet n j) ↔
      ∀ p : ℕ, p.Prime → p ∣ n →
        (S.map (ZMod.castHom (Nat.ordProj_dvd n p)
          (ZMod (p ^ n.factorization p)))).IsWeightedZeroSum
            (ZMod.unitPowSet (p ^ n.factorization p) j) := by
  rw [ZMod.isWeightedZeroSum_unitPowSet_iff_forall_primeFactors hn j]
  simp only [Nat.mem_primeFactors, ne_eq, hn, not_false_eq_true, and_true, and_imp]

/-- A sequence `S` over `ZMod n` (`n ≠ 0`) is `U(n)`-weighted zero-sum if and only if for every
prime divisor `p` of `n`, its projection to `ZMod (p ^ v_p(n))` is `U(p ^ v_p(n))`-weighted
zero-sum. -/
theorem isWeightedZeroSum_unitPowSet_one_iff_prime_dvd {n : ℕ} (hn : n ≠ 0) {S : List (ZMod n)} :
    S.IsWeightedZeroSum (ZMod.unitPowSet n 1) ↔
      ∀ p : ℕ, p.Prime → p ∣ n →
        (S.map (ZMod.castHom (Nat.ordProj_dvd n p)
          (ZMod (p ^ n.factorization p)))).IsWeightedZeroSum
            (ZMod.unitPowSet (p ^ n.factorization p) 1) :=
  isWeightedZeroSum_unitPowSet_iff_prime_dvd hn 1

/-- If `n ≠ 0` and `p ∣ n`, every unit `c' ∈ U(n / p)` lifts along `castHom` to a unit
`c ∈ U(n)`. -/
theorem exists_castHom_eq_of_mem_unitPowSet {n p : ℕ} (hn : n ≠ 0) (hdvd : p ∣ n)
    {c' : ZMod (n / p)} (hc' : c' ∈ ZMod.unitPowSet (n / p) 1) :
    ∃ c ∈ ZMod.unitPowSet n 1,
      ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p)) c = c' := by
  have hnz : NeZero n := ⟨hn⟩
  have hmem : c' ∈ ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p)) ''
      ZMod.unitPowSet n 1 := by
    rw [ZMod.castHom_image_unitPowSet_eq (Nat.div_dvd_of_dvd hdvd)]
    exact hc'
  exact hmem

/-- Any lift `y : ZMod n` satisfying `(p : ZMod n) * y = x` (for `n ≠ 0` and `p ∣ n`) reduces
modulo `n / p` to `((x.val / p : ℕ) : ZMod (n / p))`. -/
theorem castHom_div_val_eq {n p : ℕ} (hn : n ≠ 0) (hdvd : p ∣ n)
    {x y : ZMod n} (hy : (p : ZMod n) * y = x) :
    ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p)) y =
      ((x.val / p : ℕ) : ZMod (n / p)) := by
  have hnz : NeZero n := ⟨hn⟩
  have hp0 : p ≠ 0 := ne_zero_of_dvd_ne_zero hn hdvd
  have hpx : p ∣ x.val := (ZMod.dvd_val_iff_prime_dvd hn hdvd x).mpr ⟨y, hy.symm⟩
  have heq_n : ((p * y.val : ℕ) : ZMod n) = ((p * (x.val / p) : ℕ) : ZMod n) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, hy, Nat.mul_div_cancel' hpx, ZMod.natCast_zmod_val]
  have hdvd_z : (n : ℤ) ∣ ((p * y.val : ℕ) : ℤ) - ((p * (x.val / p) : ℕ) : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [sub_eq_zero]
    exact_mod_cast heq_n
  have hnp : (n : ℤ) = (p : ℤ) * ((n / p : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  have hdvd_div : ((n / p : ℕ) : ℤ) ∣ (y.val : ℤ) - ((x.val / p : ℕ) : ℤ) := by
    rw [hnp] at hdvd_z
    have hmul : ((p * y.val : ℕ) : ℤ) - ((p * (x.val / p) : ℕ) : ℤ) =
        (p : ℤ) * ((y.val : ℤ) - ((x.val / p : ℕ) : ℤ)) := by
      push_cast
      ring
    rw [hmul] at hdvd_z
    exact Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.mpr hp0) hdvd_z
  have hcast_y : ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (n / p)) y =
      ((y.val : ℕ) : ZMod (n / p)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val y]
    rw [ZMod.castHom_apply, ZMod.cast_natCast (Nat.div_dvd_of_dvd hdvd)]
  rw [hcast_y]
  have hz_eq : ((y.val : ℤ) : ZMod (n / p)) = (((x.val / p : ℕ) : ℤ) : ZMod (n / p)) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (dvd_sub_comm.mp hdvd_div)
  simpa only [Int.cast_natCast] using hz_eq

/-- If `n ≠ 0`, `p ∣ n`, `(p : ZMod n) ∣ x` for every `x ∈ S`, and the divided sequence over
`ZMod (n / p)` is `U(n / p)^j`-weighted zero-sum, then `S` is `U(n)^j`-weighted zero-sum. -/
theorem isWeightedZeroSum_unitPowSet_of_dvd {n p j : ℕ} (hn : n ≠ 0) (hdvd : p ∣ n)
    {S : List (ZMod n)} (hdiv : ∀ x ∈ S, (p : ZMod n) ∣ x)
    (hS' : (S.map fun x ↦ ((x.val / p : ℕ) : ZMod (n / p))).IsWeightedZeroSum
      (ZMod.unitPowSet (n / p) j)) :
    S.IsWeightedZeroSum (ZMod.unitPowSet n j) := by
  have hdiv_val : ∀ x ∈ S, p ∣ x.val := fun x hx ↦
    (ZMod.dvd_val_iff_prime_dvd hn hdvd x).mpr (hdiv x hx)
  exact ZMod.isWeightedZeroSum_unitPowSet_of_dvd_val hn hdvd hdiv_val hS'

/-- Divisible-sequence lifting for both `U(n)` (`j = 1`) and `U(n)^2` (`j = 2`). -/
theorem isWeightedZeroSum_unitPowSet_one_and_two_of_dvd {n p : ℕ} (hn : n ≠ 0) (hdvd : p ∣ n)
    {S : List (ZMod n)} (hdiv : ∀ x ∈ S, (p : ZMod n) ∣ x) :
    ((S.map fun x ↦ ((x.val / p : ℕ) : ZMod (n / p))).IsWeightedZeroSum
        (ZMod.unitPowSet (n / p) 1) →
      S.IsWeightedZeroSum (ZMod.unitPowSet n 1)) ∧
    ((S.map fun x ↦ ((x.val / p : ℕ) : ZMod (n / p))).IsWeightedZeroSum
        (ZMod.unitPowSet (n / p) 2) →
      S.IsWeightedZeroSum (ZMod.unitPowSet n 2)) :=
  ⟨fun hS' ↦ isWeightedZeroSum_unitPowSet_of_dvd hn hdvd hdiv hS',
   fun hS' ↦ isWeightedZeroSum_unitPowSet_of_dvd hn hdvd hdiv hS'⟩

/-- If `p` is an odd prime and `S` over `ZMod (p ^ r)` has at least two terms coprime to `p`,
then `S` is a `U(p ^ r)`-weighted zero-sum sequence. -/
theorem isWeightedZeroSum_unitPowSet_one_of_primePow_coprime_seq {p : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) (r : ℕ) {S : List (ZMod (p ^ r))}
    (hunits : 2 ≤ S.countP (fun x ↦ decide (x.val.Coprime p))) :
    S.IsWeightedZeroSum (ZMod.unitPowSet (p ^ r) 1) := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd hp_odd (by decide)
  exact ZMod.isWeightedZeroSum_unitPowSet_one_of_primePow_coprime hp hp2 r hunits

/-- For any odd natural number `n`, `C_{U(n)}(n) ≤ 2 ^ Ω(n)`. -/
theorem weightedConsecZeroSum_unitPowSet_one_le_of_odd {n : ℕ} (hn : Odd n) :
    Module.weightedConsecZeroSum (ZMod n) (ZMod n) (ZMod.unitPowSet n 1) ≤ 2 ^ Ω n := by
  induction hΩ : Ω n generalizing n with
  | zero =>
    have hn0 : n ≠ 0 := hn.pos.ne'
    have hn1 : n = 1 :=
      (ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp hΩ).resolve_left hn0
    subst hn1
    have hnz : NeZero 1 := ⟨one_ne_zero⟩
    rw [pow_zero]
    exact (Module.weightedConsecZeroSum_le_card (ZMod 1) (ZMod 1)
      (ZMod.unitPowSet_nonempty 1 1)).trans_eq (Nat.card_zmod 1)
  | succ k ih =>
    have hn0 : n ≠ 0 := hn.pos.ne'
    have hnz : NeZero n := ⟨hn0⟩
    rw [Module.weightedConsecZeroSum_le_iff (ZMod.unitPowSet_nonempty n 1)]
    refine ⟨pow_pos (by decide) (k + 1), fun S hS ↦ ?_⟩
    by_cases hcase : ∀ p : ℕ, p.Prime → p ∣ n →
        2 ≤ S.countP (fun x ↦ decide (¬ p ∣ x.val))
    · refine List.HasWeightedConsecZeroSum.of_isWeightedZeroSum
          (List.length_pos_iff.mp (by rw [hS]; exact pow_pos (by decide) (k + 1))) ?_
      rw [isWeightedZeroSum_unitPowSet_one_iff_prime_dvd hn0]
      intro p hp hdvd
      have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn0⟩
      have hr_pos : 1 ≤ n.factorization p := Nat.Prime.factorization_pos_of_dvd hp hn0 hdvd
      have hp_odd : Odd p := hn.of_dvd_nat hdvd
      let φ := ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p))
      have hcnt : 2 ≤ (S.map φ).countP (fun y ↦ decide (y.val.Coprime p)) := by
        rw [List.countP_map]
        have hfun : (fun y : ZMod (p ^ n.factorization p) ↦ decide (y.val.Coprime p)) ∘ φ =
            fun x ↦ decide (¬ p ∣ x.val) := by
          ext x
          simp only [Function.comp_def, decide_eq_decide]
          rw [← ZMod.isUnit_iff_val_coprime_of_primePow hp hr_pos,
            ZMod.isUnit_castHom_primePow_iff_not_dvd hp_mem x]
        rw [hfun]
        exact hcase p hp hdvd
      exact isWeightedZeroSum_unitPowSet_one_of_primePow_coprime_seq hp hp_odd
        (n.factorization p) hcnt
    · push Not at hcase
      rcases hcase with ⟨p, hp, hdvd, hcnt⟩
      have hS_mul : S.length = 2 * 2 ^ k := by rw [hS, pow_succ']
      obtain ⟨T, hTlen, hTinf, hTdiv⟩ := List.exists_infix_forall_not_of_countP_lt
        (fun x : ZMod n ↦ ¬ p ∣ x.val) (by decide : 0 < 2) hS_mul hcnt
      have hTdiv' : ∀ x ∈ T, (p : ZMod n) ∣ x := fun x hx ↦
        (ZMod.dvd_val_iff_prime_dvd hn0 hdvd x).mp (not_not.mp (hTdiv x hx))
      let n' := n / p
      have hn'0 : n' ≠ 0 :=
        Nat.div_ne_zero_iff.mpr ⟨hp.ne_zero, Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd⟩
      have hpn' : p * n' = n := Nat.mul_div_cancel' hdvd
      have hn'_odd : Odd n' := hn.of_dvd_nat (Nat.div_dvd_of_dvd hdvd)
      have hΩ' : Ω n' = k := by
        have hmul_Ω : Ω (p * n') = 1 + Ω n' := by
          rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hn'0,
            ArithmeticFunction.cardFactors_apply_prime hp]
        rw [hpn', hΩ] at hmul_Ω
        omega
      have hC_le : Module.weightedConsecZeroSum (ZMod n') (ZMod n') (ZMod.unitPowSet n' 1) ≤
          2 ^ k := ih hn'_odd hΩ'
      let T' : List (ZMod n') := T.map fun x ↦ ((x.val / p : ℕ) : ZMod n')
      have hT'_consec : T'.HasWeightedConsecZeroSum (ZMod.unitPowSet n' 1) := by
        have hnz' : NeZero n' := ⟨hn'0⟩
        exact Module.hasWeightedConsecZeroSum_of_weightedConsecZeroSum_le
          (ZMod.unitPowSet_nonempty n' 1) (by simpa [T', List.length_map, hTlen] using hC_le)
      rcases List.hasWeightedConsecZeroSum_iff.mp hT'_consec with ⟨U', hU'ne, hU'inf, hU'wzs⟩
      obtain ⟨L', R', hLR'⟩ := hU'inf
      let U : List (ZMod n) := (T.drop L'.length).take U'.length
      have hU_inf : U <:+: T :=
        List.infix_iff_prefix_suffix.mpr
          ⟨T.drop L'.length, List.take_prefix _ _, List.drop_suffix _ _⟩
      have hU_map : U.map (fun x ↦ ((x.val / p : ℕ) : ZMod n')) = U' := by
        dsimp only [T'] at hLR'
        rw [List.map_take, List.map_drop, ← hLR', List.append_assoc, List.drop_left,
          List.take_left]
      have hU_ne : U ≠ [] := fun h ↦ hU'ne (by rw [← hU_map, h, List.map_nil])
      have hU_div : ∀ x ∈ U, (p : ZMod n) ∣ x := fun x hx ↦ hTdiv' x (hU_inf.subset hx)
      have hU_wzs : U.IsWeightedZeroSum (ZMod.unitPowSet n 1) :=
        (isWeightedZeroSum_unitPowSet_one_and_two_of_dvd hn0 hdvd hU_div).1
          (hU_map.symm ▸ hU'wzs)
      have hT_consec : T.HasWeightedConsecZeroSum (ZMod.unitPowSet n 1) :=
        ⟨U, hU_ne, hU_inf, hU_wzs⟩
      exact hT_consec.mono hTinf

/-- For any odd natural number `n`, `C_{U(n)}(n) = 2 ^ Ω(n)`. -/
theorem weightedConsecZeroSum_unitPowSet_one_eq_of_odd {n : ℕ} (hn : Odd n) :
    Module.weightedConsecZeroSum (ZMod n) (ZMod n) (ZMod.unitPowSet n 1) = 2 ^ Ω n :=
  le_antisymm (weightedConsecZeroSum_unitPowSet_one_le_of_odd hn)
    (weightedConsecZeroSum_unitPowSet_one_ge_two_pow_omega hn.pos.ne')

/-- Authentic composite non-squarefree (`45 = 3 ^ 2 * 5`), odd squarefree (`15 = 3 * 5`), and
power-of-two (`8 = 2 ^ 3`) witnesses for `C_{U(n)}(n)`. -/
theorem odd_unit_weightedConsecZeroSum_composite_witnesses :
    ¬ Squarefree (45 : ℕ) ∧
      Module.weightedConsecZeroSum (ZMod 45) (ZMod 45) (ZMod.unitPowSet 45 1) = 8 ∧
      Module.weightedConsecZeroSum (ZMod 15) (ZMod 15) (ZMod.unitPowSet 15 1) = 4 ∧
      Module.weightedConsecZeroSum (ZMod 8) (ZMod 8) (ZMod.unitPowSet 8 1) = 8 ∧
      Module.weightedConsecZeroSum (ZMod 8) (ZMod 8) ({1, -1} : Set (ZMod 8)) = 8 := by
  have hnsq : ¬ Squarefree (45 : ℕ) := by
    intro h
    have hd : 3 * 3 ∣ 45 := by decide
    have h3 : IsUnit (3 : ℕ) := h 3 hd
    simp at h3
  have h45_Ω : Ω (45 : ℕ) = 3 := by
    have h45 : (45 : ℕ) = 3 * 3 * 5 := by decide
    rw [h45, ArithmeticFunction.cardFactors_mul (by decide) (by decide),
      ArithmeticFunction.cardFactors_mul (by decide) (by decide),
      ArithmeticFunction.cardFactors_apply_prime Nat.prime_three,
      ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 5)]
  have h15_Ω : Ω (15 : ℕ) = 2 := by
    have h15 : (15 : ℕ) = 3 * 5 := by decide
    rw [h15, ArithmeticFunction.cardFactors_mul (by decide) (by decide),
      ArithmeticFunction.cardFactors_apply_prime Nat.prime_three,
      ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 5)]
  have h45_eq : Module.weightedConsecZeroSum (ZMod 45) (ZMod 45) (ZMod.unitPowSet 45 1) = 8 := by
    rw [weightedConsecZeroSum_unitPowSet_one_eq_of_odd (by decide : Odd 45), h45_Ω]
    decide
  have h15_eq : Module.weightedConsecZeroSum (ZMod 15) (ZMod 15) (ZMod.unitPowSet 15 1) = 4 := by
    rw [weightedConsecZeroSum_unitPowSet_one_eq_of_odd (by decide : Odd 15), h15_Ω]
    decide
  have h8 := weightedConsecZeroSum_unitPowSet_two_pow (n := 8) (k := 3) (by decide)
  exact ⟨hnsq, h45_eq, h15_eq, h8.1, h8.2⟩

end Papers.arxiv_2110_02539

end

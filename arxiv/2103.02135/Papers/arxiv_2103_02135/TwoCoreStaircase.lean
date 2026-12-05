module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert X.J. Hao, "Combinatorial proofs of
   the Ramanujan type congruences modulo 3", arXiv:2103.02135, https://arxiv.org/abs/2103.02135,
   DOI: https://doi.org/10.1016/j.disc.2022.112809. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.Abacus
public import PaperLib.Combinatorics.Young.FrobeniusSymbol

/-!
# 2-Core Staircase Characterization and Triangular Partitions

This module formalizes the $2$-core staircase characterization, staircase partitions, triangular
number uniqueness and modulo-$3$ congruence properties, and the concrete conjugate-partition
example from Section 3 of *Combinatorial proofs of the Ramanujan type congruences modulo 3*
(`arXiv:2103.02135`) under standard Lean axioms:

1. **2-core staircase characterization (`YoungDiagram`)**: `youngDiagram_betaSet_staircase`,
   `youngDiagram_isCore_two_staircase`, `youngDiagram_isCore_two_iff_exists_staircase`, and
   `youngDiagram_twoCoreEquivNat` prove via Anderson's step-order-ideal characterization that a
   Young diagram is a $2$-core if and only if it is a staircase diagram $\delta_m = (m, m - 1,
   \dots, 1)$.
2. **Staircase partitions, uniqueness, and mod-3 congruence (`Nat.Partition`)**:
   `StaircasePartition`, `staircasePartitionEquiv`, `card_staircasePartition_choose_two`,
   `staircase_choose_two_mod_three_ne_two`, and `mod_three_ne_two_of_staircasePartition` identify
   staircase partitions of $n$ with triangular representations $\binom{m + 1}{2} = n$, confirm
   there is a unique staircase partition of size $\binom{m + 1}{2}$, and prove
   $\binom{m + 1}{2} \not\equiv 2 \pmod{3}$.
3. **Conjugate partition example**: `figure1_conjugate_example` verifies that the conjugate of
   $4 + 4 + 2 + 2 + 1$ is $5 + 4 + 2 + 2$.

## Main declarations

- `Papers.arxiv_2103_02135.youngDiagram_betaSet_staircase`,
  `Papers.arxiv_2103_02135.youngDiagram_isCore_two_staircase`,
  `Papers.arxiv_2103_02135.youngDiagram_isCore_two_iff_exists_staircase`,
  `Papers.arxiv_2103_02135.youngDiagram_staircase_injective`,
  `Papers.arxiv_2103_02135.youngDiagram_staircase_inj`,
  `Papers.arxiv_2103_02135.youngDiagram_twoCoreEquivNat`,
  `Papers.arxiv_2103_02135.youngDiagram_twoCoreEquivNat_apply`,
  `Papers.arxiv_2103_02135.youngDiagram_twoCoreEquivNat_symm_apply_coe`: $2$-core staircase
  characterization and equivalence with $\mathbb{N}$.
- `Papers.arxiv_2103_02135.StaircasePartition`,
  `Papers.arxiv_2103_02135.instDecidableEqStaircasePartition`,
  `Papers.arxiv_2103_02135.partition_isCore_two_iff_exists_staircase`,
  `Papers.arxiv_2103_02135.staircasePartitionEquiv`,
  `Papers.arxiv_2103_02135.staircasePartitionEquiv_apply_coe`,
  `Papers.arxiv_2103_02135.ofPartition_staircasePartitionEquiv_symm`,
  `Papers.arxiv_2103_02135.instFintypeStaircasePartition`,
  `Papers.arxiv_2103_02135.card_staircasePartition_choose_two`: staircase partitions of $n$
  and generating-function count at triangular sizes.
- `Papers.arxiv_2103_02135.staircase_choose_two_mod_three_ne_two`,
  `Papers.arxiv_2103_02135.staircase_choose_two_mod_three`,
  `Papers.arxiv_2103_02135.mod_three_ne_two_of_staircasePartition`: modulo-$3$ congruence
  property $\binom{m + 1}{2} \not\equiv 2 \pmod{3}$.
- `Papers.arxiv_2103_02135.figure1_conjugate_example`: conjugate of $4 + 4 + 2 + 2 + 1$.

## Source correspondence

Source file: `main.tex` (Section 3):
- Lines 372–422 (Figure `\ref{fig:1}`, conjugate of $4 + 4 + 2 + 2 + 1$):
  `figure1_conjugate_example`.
- Lines 423–432 (2-core staircase characterization):
  `youngDiagram_isCore_two_iff_exists_staircase`, `youngDiagram_twoCoreEquivNat`,
  `StaircasePartition`, `partition_isCore_two_iff_exists_staircase`, `staircasePartitionEquiv`.
- Lines 520–526 (generating function $\sum_{n=0}^\infty q^{\binom{n+1}{2}}$):
  `card_staircasePartition_choose_two`.
- Lines 529–530 (triangular number congruence modulo $3$):
  `staircase_choose_two_mod_three_ne_two`, `staircase_choose_two_mod_three`,
  `mod_three_ne_two_of_staircasePartition`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_02135

/-! ### 2-core staircase characterization -/

private theorem mem_of_isStepOrderIdeal_two {B : Finset ℕ}
    (hB : YoungDiagram.IsStepOrderIdeal ({2} : Set ℕ) B) :
    ∀ k j : ℕ, 2 * k + 1 ∈ B → j ≤ k → 2 * j + 1 ∈ B
  | 0, j, hk, hjk => by
    obtain rfl : j = 0 := Nat.le_zero.mp hjk
    exact hk
  | k + 1, j, hk, hjk => by
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact hk
    · have hsub : (2 * (k + 1) + 1) - 2 ∈ B :=
        (YoungDiagram.isStepOrderIdeal_iff.mp hB).2 _ hk 2 (Set.mem_singleton 2) (by omega)
      have heq : 2 * (k + 1) + 1 - 2 = 2 * k + 1 := by omega
      exact mem_of_isStepOrderIdeal_two hB k j (heq ▸ hsub) (Nat.lt_succ_iff.mp hlt)

private theorem isStepOrderIdeal_two_eq (B : Finset ℕ)
    (hB : YoungDiagram.IsStepOrderIdeal ({2} : Set ℕ) B) :
    B = (Finset.range B.card).image (2 * · + 1) := by
  have hinj : Function.Injective (fun j : ℕ ↦ 2 * j + 1) := fun a b h ↦ by
    dsimp only at h
    omega
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
  · have hmem : x ∈ YoungDiagram.stepComplementSet ({2} : Set ℕ) :=
      (YoungDiagram.isStepOrderIdeal_iff.mp hB).1 hx
    rw [YoungDiagram.mem_stepComplementSet_singleton_iff] at hmem
    have hx_eq : x = 2 * (x / 2) + 1 := by
      obtain ⟨hpos, hndvd⟩ := hmem
      omega
    have hsub : (Finset.range (x / 2 + 1)).image (2 * · + 1) ⊆ B := by
      intro y hy
      simp only [Finset.mem_image, Finset.mem_range] at hy
      obtain ⟨j, hj, rfl⟩ := hy
      exact mem_of_isStepOrderIdeal_two hB (x / 2) j (hx_eq ▸ hx) (Nat.lt_succ_iff.mp hj)
    have hcard : x / 2 + 1 ≤ B.card := by
      simpa [Finset.card_image_of_injective _ hinj, Finset.card_range] using
        Finset.card_le_card hsub
    exact Finset.mem_image.mpr ⟨x / 2, Finset.mem_range.mpr (by omega), hx_eq.symm⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- The $\beta$-set of the staircase Young diagram $\delta_m = (m, m - 1, \dots, 1)$ equals
$\{1, 3, \dots, 2m - 1\}$. -/
@[simp, grind =]
theorem youngDiagram_betaSet_staircase (m : ℕ) :
    (YoungDiagram.staircase m).betaSet = (Finset.range m).image (2 * · + 1) := by
  ext x
  rw [YoungDiagram.mem_betaSet_iff, YoungDiagram.colLen_zero_staircase, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨m - 1 - i, Finset.mem_range.mpr (by omega), ?_⟩
    rw [YoungDiagram.firstColHook_eq_rowLen_add
        (by rw [YoungDiagram.colLen_zero_staircase]; exact hi),
      YoungDiagram.colLen_zero_staircase, YoungDiagram.staircase_def,
      YoungDiagram.rowLen_shiftedStaircase, ite_eq_left hi]
    omega
  · rintro ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    refine ⟨m - 1 - j, by omega, ?_⟩
    rw [YoungDiagram.firstColHook_eq_rowLen_add
        (by rw [YoungDiagram.colLen_zero_staircase]; omega),
      YoungDiagram.colLen_zero_staircase, YoungDiagram.staircase_def,
      YoungDiagram.rowLen_shiftedStaircase, ite_eq_left (by omega)]
    omega

private theorem isStepOrderIdeal_two_image (m : ℕ) :
    YoungDiagram.IsStepOrderIdeal ({2} : Set ℕ) ((Finset.range m).image (2 * · + 1)) := by
  rw [YoungDiagram.isStepOrderIdeal_iff]
  refine ⟨fun x hx ↦ ?_, fun y hy a ha hlt ↦ ?_⟩
  · simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨j, _, rfl⟩ := hx
    rw [YoungDiagram.mem_stepComplementSet_singleton_iff]
    exact ⟨by omega, fun hdvd ↦ by omega⟩
  · simp only [Finset.mem_image, Finset.mem_range] at hy ⊢
    rw [Set.mem_singleton_iff] at ha
    obtain ⟨j, hj, rfl⟩ := hy
    subst ha
    exact ⟨j - 1, by omega, by omega⟩

/-- Every staircase Young diagram `YoungDiagram.staircase m` is a $2$-core. -/
theorem youngDiagram_isCore_two_staircase (m : ℕ) : (YoungDiagram.staircase m).IsCore 2 := by
  rw [YoungDiagram.isCore_iff_isStepOrderIdeal, youngDiagram_betaSet_staircase]
  exact isStepOrderIdeal_two_image m

/-- **2-core staircase characterization**: a Young diagram `μ` is a $2$-core if and only if it is
a staircase diagram `YoungDiagram.staircase m` for some $m \in \mathbb{N}$. -/
theorem youngDiagram_isCore_two_iff_exists_staircase (μ : YoungDiagram) :
    μ.IsCore 2 ↔ ∃ m : ℕ, μ = YoungDiagram.staircase m := by
  refine ⟨fun hcore ↦ ?_, ?_⟩
  · have hideal : YoungDiagram.IsStepOrderIdeal ({2} : Set ℕ) μ.betaSet :=
      YoungDiagram.isCore_iff_isStepOrderIdeal.mp hcore
    refine ⟨μ.betaSet.card, YoungDiagram.eq_of_betaSet_eq ?_⟩
    rw [youngDiagram_betaSet_staircase]
    exact isStepOrderIdeal_two_eq μ.betaSet hideal
  · rintro ⟨m, rfl⟩
    exact youngDiagram_isCore_two_staircase m

/-- The map `YoungDiagram.staircase` is injective. -/
theorem youngDiagram_staircase_injective : Function.Injective YoungDiagram.staircase :=
  fun m₁ m₂ h ↦ by
    have hcol := congrArg (·.colLen 0) h
    simpa [YoungDiagram.colLen_zero_staircase] using hcol

/-- Two staircase diagrams `YoungDiagram.staircase m₁` and `YoungDiagram.staircase m₂` coincide if
and only if $m_1 = m_2$. -/
@[simp, grind =]
theorem youngDiagram_staircase_inj {m₁ m₂ : ℕ} :
    YoungDiagram.staircase m₁ = YoungDiagram.staircase m₂ ↔ m₁ = m₂ :=
  youngDiagram_staircase_injective.eq_iff

/-- Canonical equivalence between $2$-core Young diagrams and $\mathbb{N}$, identifying
`YoungDiagram.staircase m` with $m$. -/
def youngDiagram_twoCoreEquivNat : { μ : YoungDiagram // μ.IsCore 2 } ≃ ℕ where
  toFun μ := μ.1.colLen 0
  invFun m := ⟨YoungDiagram.staircase m, youngDiagram_isCore_two_staircase m⟩
  left_inv μ := Subtype.ext (by
    obtain ⟨m, hm⟩ := (youngDiagram_isCore_two_iff_exists_staircase μ.1).mp μ.2
    dsimp only
    rw [hm, YoungDiagram.colLen_zero_staircase])
  right_inv m := YoungDiagram.colLen_zero_staircase m

/-- Forward evaluation of `youngDiagram_twoCoreEquivNat` via `YoungDiagram.colLen`. -/
@[simp, grind =]
theorem youngDiagram_twoCoreEquivNat_apply (μ : { μ : YoungDiagram // μ.IsCore 2 }) :
    youngDiagram_twoCoreEquivNat μ = μ.1.colLen 0 := by rfl

/-- Inverse evaluation of `youngDiagram_twoCoreEquivNat` as `YoungDiagram.staircase`. -/
@[simp, grind =]
theorem youngDiagram_twoCoreEquivNat_symm_apply_coe (m : ℕ) :
    (youngDiagram_twoCoreEquivNat.symm m : YoungDiagram) = YoungDiagram.staircase m := by rfl

/-! ### Staircase partitions, triangular uniqueness, and modulo-3 congruence -/

/-- A **staircase partition** of $n$: an ordinary partition $p \vdash n$ whose Young diagram is a
staircase diagram `YoungDiagram.staircase m` for some $m \in \mathbb{N}$. -/
@[expose] def StaircasePartition (n : ℕ) : Type :=
  { p : Nat.Partition n // ∃ m : ℕ, YoungDiagram.ofPartition p = YoungDiagram.staircase m }

/-- Decidable equality on `StaircasePartition n`. -/
instance instDecidableEqStaircasePartition (n : ℕ) : DecidableEq (StaircasePartition n) :=
  inferInstanceAs (DecidableEq
    { p : Nat.Partition n // ∃ m : ℕ, YoungDiagram.ofPartition p = YoungDiagram.staircase m })

/-- An integer partition $p \vdash n$ is a $2$-core if and only if it is a staircase
partition. -/
theorem partition_isCore_two_iff_exists_staircase {n : ℕ} (p : Nat.Partition n) :
    p.IsCore 2 ↔ ∃ m : ℕ, YoungDiagram.ofPartition p = YoungDiagram.staircase m := by
  rw [Nat.Partition.isCore_iff, youngDiagram_isCore_two_iff_exists_staircase]

/-- Canonical equivalence between staircase partitions of $n$ and natural numbers $m$ satisfying
$\binom{m + 1}{2} = n$. -/
def staircasePartitionEquiv (n : ℕ) :
    StaircasePartition n ≃ { m : ℕ // (m + 1).choose 2 = n } where
  toFun p := ⟨p.1.parts.card, by
    obtain ⟨m, hm⟩ := p.2
    have hcol : p.1.parts.card = m := by
      rw [← YoungDiagram.colLen_zero_ofPartition, hm, YoungDiagram.colLen_zero_staircase]
    have hcard : (YoungDiagram.ofPartition p.1).card = n := YoungDiagram.card_ofPartition p.1
    rw [hm, YoungDiagram.card_staircase] at hcard
    rw [hcol, hcard]⟩
  invFun m := ⟨(YoungDiagram.staircase m.1).toPartition
    (by rw [YoungDiagram.card_staircase, m.2]),
    ⟨m.1, YoungDiagram.ofPartition_toPartition _⟩⟩
  left_inv p := by
    obtain ⟨p, m, hm⟩ := p
    refine Subtype.ext (YoungDiagram.ofPartition_injective ?_)
    have hcol : p.parts.card = m := by
      rw [← YoungDiagram.colLen_zero_ofPartition, hm, YoungDiagram.colLen_zero_staircase]
    dsimp only
    rw [YoungDiagram.ofPartition_toPartition, hcol, ← hm]
  right_inv m := Subtype.ext (by
    dsimp only
    rw [← YoungDiagram.colLen_zero_ofPartition, YoungDiagram.ofPartition_toPartition,
      YoungDiagram.colLen_zero_staircase])

/-- Forward evaluation of `staircasePartitionEquiv`. -/
@[simp, grind =]
theorem staircasePartitionEquiv_apply_coe (n : ℕ) (p : StaircasePartition n) :
    (staircasePartitionEquiv n p : ℕ) = p.1.parts.card := by rfl

/-- Underlying Young diagram of the inverse of `staircasePartitionEquiv`. -/
@[simp, grind =]
theorem ofPartition_staircasePartitionEquiv_symm (n : ℕ)
    (m : { m : ℕ // (m + 1).choose 2 = n }) :
    YoungDiagram.ofPartition ((staircasePartitionEquiv n).symm m).1 =
      YoungDiagram.staircase m.1 :=
  YoungDiagram.ofPartition_toPartition (by rw [YoungDiagram.card_staircase, m.2])

/-- Finiteness of `StaircasePartition n`. -/
instance instFintypeStaircasePartition (n : ℕ) : Fintype (StaircasePartition n) :=
  let e : { m : Fin (n + 1) // (m.1 + 1).choose 2 = n } ≃
      { m : ℕ // (m + 1).choose 2 = n } :=
    { toFun := fun m ↦ ⟨m.1.1, m.2⟩
      invFun := fun m ↦ ⟨⟨m.1, by
        have hle : ∀ k : ℕ, k ≤ (k + 1).choose 2 := fun k ↦ by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right]
            omega
        exact Nat.lt_succ_of_le ((hle m.1).trans_eq m.2)⟩, m.2⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  Fintype.ofEquiv _ (e.trans (staircasePartitionEquiv n).symm)

private theorem two_mul_choose_two_succ (m : ℕ) : 2 * (m + 1).choose 2 = (m + 1) * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right, mul_add, ih]
    simp only [Nat.add_mul, Nat.mul_add, one_mul, mul_one]
    omega

private theorem choose_two_succ_injective : Function.Injective (fun m : ℕ ↦ (m + 1).choose 2) := by
  intro a b hab
  dsimp only at hab
  have ha := two_mul_choose_two_succ a
  have hb := two_mul_choose_two_succ b
  have hmul : (a + 1) * a = (b + 1) * b := by omega
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hpos : 0 < b := Nat.pos_of_ne_zero (by omega)
    have h1 : (a + 1) * a ≤ b * a := Nat.mul_le_mul_right a hlt
    have h2 : b * a < b * (b + 1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_lt hlt) hpos
    rw [Nat.mul_comm b (b + 1)] at h2
    omega
  · rfl
  · have hpos : 0 < a := Nat.pos_of_ne_zero (by omega)
    have h1 : (b + 1) * b ≤ a * b := Nat.mul_le_mul_right b hgt
    have h2 : a * b < a * (a + 1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_lt hgt) hpos
    rw [Nat.mul_comm a (a + 1)] at h2
    omega

/-- For every $m \in \mathbb{N}$, there is a unique staircase partition of $\binom{m + 1}{2}$,
matching the generating-function coefficient of $q^{\binom{m + 1}{2}}$. -/
theorem card_staircasePartition_choose_two (m : ℕ) :
    Fintype.card (StaircasePartition ((m + 1).choose 2)) = 1 := by
  rw [Fintype.card_eq_one_iff]
  refine ⟨(staircasePartitionEquiv ((m + 1).choose 2)).symm ⟨m, rfl⟩, fun p ↦ ?_⟩
  apply (staircasePartitionEquiv ((m + 1).choose 2)).injective
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext (choose_two_succ_injective (staircasePartitionEquiv _ p).2)

/-- Triangular numbers never leave remainder $2$ modulo $3$:
$\binom{m + 1}{2} \bmod 3 \ne 2$ for every $m \in \mathbb{N}$. -/
theorem staircase_choose_two_mod_three_ne_two (m : ℕ) : (m + 1).choose 2 % 3 ≠ 2 := by
  intro hmod
  have h2 : 2 * (m + 1).choose 2 = (m + 1) * m := two_mul_choose_two_succ m
  have h3 : (2 * (m + 1).choose 2) % 3 = ((m + 1) * m) % 3 := congrArg (· % 3) h2
  rw [Nat.mul_mod, hmod] at h3
  have hr : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  conv_rhs at h3 => rw [Nat.mul_mod, Nat.add_mod]
  rcases hr with hm | hm | hm <;> simp [hm] at h3

/-- Triangular numbers satisfy $\binom{m + 1}{2} \equiv 0$ or $1 \pmod{3}$. -/
theorem staircase_choose_two_mod_three (m : ℕ) :
    (m + 1).choose 2 % 3 = 0 ∨ (m + 1).choose 2 % 3 = 1 := by
  have hlt : (m + 1).choose 2 % 3 < 3 := Nat.mod_lt _ (by decide)
  have hne : (m + 1).choose 2 % 3 ≠ 2 := staircase_choose_two_mod_three_ne_two m
  omega

/-- Whenever a staircase partition of $n$ exists, $n \not\equiv 2 \pmod{3}$. -/
theorem mod_three_ne_two_of_staircasePartition {n : ℕ} (p : StaircasePartition n) : n % 3 ≠ 2 := by
  obtain ⟨m, hm⟩ := staircasePartitionEquiv n p
  simpa [hm] using staircase_choose_two_mod_three_ne_two m

/-! ### Conjugate partition example -/

private theorem parts_ofSums_eq {n : ℕ} (l : List ℕ) (hl : (l : Multiset ℕ).sum = n)
    (hpos : ∀ a ∈ l, a ≠ 0) :
    (Nat.Partition.ofSums n (l : Multiset ℕ) hl).parts = (l : Multiset ℕ) := by
  rw [Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
  intro a ha
  exact hpos a (Multiset.mem_coe.mp ha)

/-- Concrete conjugate-partition example $\lambda = 4 + 4 + 2 + 2 + 1$ with conjugate
$\lambda' = 5 + 4 + 2 + 2$. -/
theorem figure1_conjugate_example :
    (Nat.Partition.ofSums 13 [4, 4, 2, 2, 1] rfl).conjugate.parts =
      ([5, 4, 2, 2] : Multiset ℕ) := by
  let p : Nat.Partition 13 := Nat.Partition.ofSums 13 [4, 4, 2, 2, 1] rfl
  have hp : p.parts = ([4, 4, 2, 2, 1] : Multiset ℕ) :=
    parts_ofSums_eq [4, 4, 2, 2, 1] rfl (by decide)
  have hrow0 : (YoungDiagram.ofPartition p).rowLen 0 = 4 := by
    rw [YoungDiagram.rowLen_ofPartition]
    have hsort : p.parts.sort (· ≥ ·) = [4, 4, 2, 2, 1] := by
      rw [hp, Multiset.coe_sort]
      exact List.mergeSort_eq_self _ (by decide)
    rw [hsort]
    decide
  rw [Nat.Partition.conjugate_parts, YoungDiagram.coe_rowLens, YoungDiagram.colLen_transpose, hrow0]
  have hmap : (Finset.range 4).val.map (YoungDiagram.ofPartition p).transpose.rowLen =
      (Finset.range 4).val.map (fun j ↦ (p.parts.filter (j < ·)).card) :=
    Multiset.map_congr rfl fun j _ ↦ by
      rw [YoungDiagram.rowLen_transpose, YoungDiagram.colLen_ofPartition]
  rw [hmap, hp]
  decide

end Papers.arxiv_2103_02135

end

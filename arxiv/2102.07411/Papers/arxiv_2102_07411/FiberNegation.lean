module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Elia, "On the Fiber Characters of
   $\mathbb F^*_{p^m}$ and related Polynomial Algebras", arXiv:2102.07411,
   https://arxiv.org/abs/2102.07411. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_07411.CharFibers

/-!
# Additive Negation in Character Fibers and Coset Invariance of Pair Counts

This module formalizes Section 2, Lemma 1 (``) and the first part of Lemma 2
(``) of Michele Elia, *On the Fiber Characters of $\mathbb F^*_{p^m}$ and related
Polynomial Algebras* (`arXiv:2102.07411v1`), establishing the negation action on multiplicative
character fibers across odd and even characteristic as well as the coset-invariance of additive
cyclotomic pair counts with respect to `Units.nthPowerSubgroup`.

## Main declarations

- **Finset partition and cast helpers**:
  `Papers.arxiv_2102_07411.natCast_div_natCard_sub_one`,
  `Papers.arxiv_2102_07411.pairwiseDisjoint_charFiber_toFinset`,
  `Papers.arxiv_2102_07411.biUnion_charFiber_toFinset`.
- **Additive negation in character fibers (``)**:
  `Papers.arxiv_2102_07411.even_of_odd_prime_odd_quot`,
  `Papers.arxiv_2102_07411.half_fin_ne_zero_of_odd_prime_odd_quot`,
  `Papers.arxiv_2102_07411.neg_one_mem_charFiber_zero_of_even`,
  `Papers.arxiv_2102_07411.neg_mem_charFiber_of_even`,
  `Papers.arxiv_2102_07411.exists_add_eq_zero_mem_charFiber_zero_of_even`,
  `Papers.arxiv_2102_07411.neg_one_mem_charFiber_half_of_odd`,
  `Papers.arxiv_2102_07411.exists_coset_add_eq_zero_of_odd`,
  `Papers.arxiv_2102_07411.existsUnique_ne_charFiber_neg_of_odd`,
  `Papers.arxiv_2102_07411.exists_ne_zero_charFiber_add_eq_zero_of_odd`,
  `Papers.arxiv_2102_07411.add_self_eq_zero_of_char_two`,
  `Papers.arxiv_2102_07411.add_ne_zero_of_mem_charFiber_ne`.
- **Cyclotomic pair counts and coset invariance (``)**:
  `Papers.arxiv_2102_07411.cyclotomicPairCount`,
  `Papers.arxiv_2102_07411.cyclotomicPairCount_def`,
  `Papers.arxiv_2102_07411.cyclotomicPairCount_comm`,
  `Papers.arxiv_2102_07411.cyclotomicPairCount_eq_card_toFinset_filter`,
  `Papers.arxiv_2102_07411.cyclotomicPairCount_eq_card_filter`,
  `Papers.arxiv_2102_07411.mul_nthPowerSubgroup_eq_charFiber`,
  `Papers.arxiv_2102_07411.cyclotomicPairCount_mul_of_mem_nthPowerSubgroup`,
  `Papers.arxiv_2102_07411.cyclotomicPairCount_eq_of_mem_charFiber`,
  `Papers.arxiv_2102_07411.exists_mem_charFiber_add_eq_of_mem_coset`,
  `Papers.arxiv_2102_07411.exists_mem_charFiber_add_eq_of_mem_charFiber`.

## Source correspondence

- Section 2, `` (`main.tex`, lines 188–228):
  `even_of_odd_prime_odd_quot`, `half_fin_ne_zero_of_odd_prime_odd_quot`,
  `neg_one_mem_charFiber_zero_of_even`, `neg_mem_charFiber_of_even`,
  `exists_add_eq_zero_mem_charFiber_zero_of_even`, `neg_one_mem_charFiber_half_of_odd`,
  `exists_coset_add_eq_zero_of_odd`, `existsUnique_ne_charFiber_neg_of_odd`,
  `exists_ne_zero_charFiber_add_eq_zero_of_odd`, `add_self_eq_zero_of_char_two`,
  `add_ne_zero_of_mem_charFiber_ne`.
- Section 2, `` (`main.tex`, lines 235–269):
  `cyclotomicPairCount`, `mul_nthPowerSubgroup_eq_charFiber`,
  `cyclotomicPairCount_mul_of_mem_nthPowerSubgroup`, `cyclotomicPairCount_eq_of_mem_charFiber`,
  `exists_mem_charFiber_add_eq_of_mem_coset`, `exists_mem_charFiber_add_eq_of_mem_charFiber`.
-/

public section

namespace Papers.arxiv_2102_07411

/-! ### Finset partition helpers for character fibers -/

/-- Integer cast compatibility for `(Nat.card F - 1) / n` on any finite field `F`. -/
theorem natCast_div_natCard_sub_one (F : Type*) [Field F] [Finite F] (n : ℕ) :
    (((Nat.card F - 1) / n : ℕ) : ℤ) = ((Nat.card F - 1) / n : ℤ) := by
  rw [Int.natCast_ediv, Int.ofNat_sub Finite.one_lt_card.le, Nat.cast_one]

private lemma primitiveRootUnity_pow_mod (n a : ℕ) :
    primitiveRootUnity n ^ (a % n) = primitiveRootUnity n ^ a := by
  conv_rhs => rw [← Nat.div_add_mod a n]
  rw [pow_add, pow_mul, primitiveRootUnity_pow_self, one_pow, one_mul]

/-- The finite sets `(charFiber γ hγ hn k).toFinite.toFinset` indexed by `k : Fin n` are pairwise
disjoint. -/
theorem pairwiseDisjoint_charFiber_toFinset {F : Type*} [Field F] [Finite F] (γ : Fˣ)
    (hγ : Subgroup.zpowers γ = ⊤) {n : ℕ} (hn : n ∣ Nat.card F - 1) :
    Set.PairwiseDisjoint (Finset.univ : Finset (Fin n))
      (fun k ↦ (charFiber γ hγ hn k).toFinite.toFinset) := by
  intro a _ b _ hab
  rw [Function.onFun, Finset.disjoint_left]
  intro β hβa hβb
  exact Set.disjoint_left.mp (pairwise_disjoint_charFiber γ hγ hn hab)
    (by simpa using hβa) (by simpa using hβb)

/-- The union of `(charFiber γ hγ hn k).toFinite.toFinset` over all `k : Fin n` equals
`Finset.univ.erase 0`. -/
theorem biUnion_charFiber_toFinset {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {n : ℕ} (hn : n ∣ Nat.card F - 1) :
    Finset.univ.biUnion (fun k : Fin n ↦ (charFiber γ hγ hn k).toFinite.toFinset) =
      Finset.univ.erase (0 : F) := by
  ext β
  simpa using Set.ext_iff.mp (iUnion_charFiber γ hγ hn) β

/-! ### Additive negation in character fibers -/

section OddCharacteristicNegation

variable (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Finite F] [CharP F p]

private lemma even_natCard_sub_one_of_odd_prime (hp : Odd p) : Even (Nat.card F - 1) := by
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  have hcard_odd : Odd (Nat.card F) := by
    rw [natCard_eq_pow_of_finrank p (F := F) rfl]
    exact hp.pow
  have hpos : 1 ≤ Nat.card F - 1 := one_le_natCard_sub_one F
  obtain ⟨t, ht⟩ := hcard_odd
  exact ⟨t, by omega⟩

private lemma pow_half_natCard_sub_one_eq_neg_one (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤)
    (hp : Odd p) : γ ^ ((Nat.card F - 1) / 2) = -1 := by
  have hq_pos : 1 ≤ Nat.card F - 1 := one_le_natCard_sub_one F
  obtain ⟨t, ht⟩ := even_natCard_sub_one_of_odd_prime p (F := F) hp
  have h2_mul : (Nat.card F - 1) / 2 * 2 = Nat.card F - 1 := by omega
  let u : Fˣ := γ ^ ((Nat.card F - 1) / 2)
  have hu_sq : u ^ 2 = 1 := by
    rw [← pow_mul, h2_mul, ← orderOf_eq_natCard_sub_one hγ, pow_orderOf_eq_one]
  have hu_ne_one : u ≠ 1 := by
    intro hu1
    have hdvd : orderOf γ ∣ (Nat.card F - 1) / 2 := orderOf_dvd_iff_pow_eq_one.mpr hu1
    rw [orderOf_eq_natCard_sub_one hγ] at hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hval_sq : (u : F) ^ 2 = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg (Units.val : Fˣ → F) hu_sq
  have hfac : ((u : F) - 1) * ((u : F) + 1) = 0 := by
    calc ((u : F) - 1) * ((u : F) + 1) = (u : F) ^ 2 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hval_sq
  rcases mul_eq_zero.mp hfac with hsub | hadd
  · exact absurd (Units.ext (sub_eq_zero.mp hsub)) hu_ne_one
  · exact Units.ext (eq_neg_of_add_eq_zero_left hadd)

/-- Over a finite field `F` of odd prime characteristic `p`, if `n ∣ Nat.card F - 1` and the
quotient `(Nat.card F - 1) / n` is odd, then `n` is even. -/
theorem even_of_odd_prime_odd_quot {n : ℕ} (hn : n ∣ Nat.card F - 1) (hp : Odd p)
    (hs : Odd ((Nat.card F - 1) / n)) : Even n := by
  have hq_even : Even (Nat.card F - 1) := even_natCard_sub_one_of_odd_prime p (F := F) hp
  rw [← Nat.mul_div_cancel' hn, Nat.even_mul] at hq_even
  exact hq_even.resolve_right (Nat.not_even_iff_odd.mpr hs)

/-- When `p` is odd and `(Nat.card F - 1) / n` is odd, the half-period index
`⟨n / 2, ...⟩ : Fin n` is nonzero. -/
theorem half_fin_ne_zero_of_odd_prime_odd_quot {n : ℕ} (hn : n ∣ Nat.card F - 1) (hp : Odd p)
    (hs : Odd ((Nat.card F - 1) / n)) :
    (⟨n / 2, Nat.div_lt_self (pos_of_dvd_natCard_sub_one hn) (by decide)⟩ : Fin n) ≠
      ⟨0, pos_of_dvd_natCard_sub_one hn⟩ := by
  have hn0 : 0 < n := pos_of_dvd_natCard_sub_one hn
  obtain ⟨m', hm'⟩ := even_of_odd_prime_odd_quot p (F := F) hn hp hs
  intro heq
  have hval : n / 2 = 0 := congrArg Fin.val heq
  omega

private lemma neg_one_unit_mem_nthPowerSubgroup_of_even {n : ℕ} (hn : n ∣ Nat.card F - 1)
    (hp : Odd p) (hs : Even ((Nat.card F - 1) / n)) :
    (-1 : Fˣ) ∈ Units.nthPowerSubgroup F n := by
  obtain ⟨γ, hγ⟩ := exists_zpowers_eq_top F
  obtain ⟨r, hr⟩ := hs
  have hns : n * ((Nat.card F - 1) / n) = Nat.card F - 1 := Nat.mul_div_cancel' hn
  have hdiv : (Nat.card F - 1) / 2 = n * r := by
    rw [show Nat.card F - 1 = n * r * 2 by rw [← hns, hr]; ring]
    exact Nat.mul_div_cancel _ (by decide)
  refine Units.mem_nthPowerSubgroup_iff.mpr ⟨γ ^ r, ?_⟩
  rw [← pow_mul, mul_comm r n, ← hdiv, pow_half_natCard_sub_one_eq_neg_one p γ hγ hp]

section WithGenerator

variable (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {n : ℕ} (hn : n ∣ Nat.card F - 1)

/-- When `p` is odd and `(Nat.card F - 1) / n` is even, `-1` belongs to the principal character
fiber `charFiber γ hγ hn ⟨0, pos_of_dvd_natCard_sub_one hn⟩` of $n$-th powers. -/
theorem neg_one_mem_charFiber_zero_of_even (hp : Odd p) (hs : Even ((Nat.card F - 1) / n)) :
    (-1 : F) ∈ charFiber γ hγ hn ⟨0, pos_of_dvd_natCard_sub_one hn⟩ :=
  (mem_charFiber_mk_zero_iff γ hγ hn _).mpr
    ⟨-1, neg_one_unit_mem_nthPowerSubgroup_of_even p hn hp hs, by simp⟩

/-- When `p` is odd and `(Nat.card F - 1) / n` is even, every character fiber `charFiber γ hγ hn k`
is closed under negation. -/
theorem neg_mem_charFiber_of_even (hp : Odd p) (hs : Even ((Nat.card F - 1) / n)) {k : Fin n}
    {β : F} (hβ : β ∈ charFiber γ hγ hn k) : -β ∈ charFiber γ hγ hn k := by
  simpa using mul_mem_charFiber_of_mem_nthPowerSubgroup
    (neg_one_unit_mem_nthPowerSubgroup_of_even p hn hp hs) hβ

/-- When `p` is odd and `(Nat.card F - 1) / n` is even, every element `β` of the principal fiber
`charFiber γ hγ hn ⟨0, pos_of_dvd_natCard_sub_one hn⟩` admits an additive inverse `α` in the same
fiber satisfying `β + α = 0`. -/
theorem exists_add_eq_zero_mem_charFiber_zero_of_even (hp : Odd p)
    (hs : Even ((Nat.card F - 1) / n)) {β : F}
    (hβ : β ∈ charFiber γ hγ hn ⟨0, pos_of_dvd_natCard_sub_one hn⟩) :
    ∃ α ∈ charFiber γ hγ hn ⟨0, pos_of_dvd_natCard_sub_one hn⟩, β + α = 0 :=
  ⟨-β, neg_mem_charFiber_of_even p γ hγ hn hp hs hβ, add_neg_cancel β⟩

/-- When `p` is odd and `(Nat.card F - 1) / n` is odd, `-1` belongs to the character fiber
`charFiber γ hγ hn ⟨n / 2, ...⟩`. -/
theorem neg_one_mem_charFiber_half_of_odd (hp : Odd p) (hs : Odd ((Nat.card F - 1) / n)) :
    (-1 : F) ∈ charFiber γ hγ hn
      ⟨n / 2, Nat.div_lt_self (pos_of_dvd_natCard_sub_one hn) (by decide)⟩ := by
  obtain ⟨m', hm'⟩ := even_of_odd_prime_odd_quot p (F := F) hn hp hs
  obtain ⟨t, ht⟩ := hs
  have hn_half : n / 2 = m' := by omega
  have hns : n * ((Nat.card F - 1) / n) = Nat.card F - 1 := Nat.mul_div_cancel' hn
  have hdiv : (Nat.card F - 1) / 2 = n / 2 + n * t := by
    rw [show Nat.card F - 1 = (n / 2 + n * t) * 2 by rw [← hns, ht, hn_half, hm']; ring]
    exact Nat.mul_div_cancel _ (by decide)
  rw [mem_charFiber_iff_coset]
  refine ⟨(γ ^ t) ^ n, Units.mem_nthPowerSubgroup_iff.mpr ⟨γ ^ t, rfl⟩, ?_⟩
  have hu : γ ^ (n / 2) * (γ ^ t) ^ n = -1 := by
    rw [← pow_mul, mul_comm t n, ← pow_add, ← hdiv, pow_half_natCard_sub_one_eq_neg_one p γ hγ hp]
  simpa using congrArg (Units.val : Fˣ → F) hu

/-- When `p` is odd and `(Nat.card F - 1) / n` is odd, there exists a unit `η` outside
`Units.nthPowerSubgroup F n` such that every `β` in `charFiber γ hγ hn ⟨0, ...⟩` has an additive
inverse `α` in the coset `η * Units.nthPowerSubgroup F n`. -/
theorem exists_coset_add_eq_zero_of_odd (hp : Odd p) (hs : Odd ((Nat.card F - 1) / n)) :
    ∃ η : Fˣ, η ∉ Units.nthPowerSubgroup F n ∧
      ∀ β ∈ charFiber γ hγ hn ⟨0, pos_of_dvd_natCard_sub_one hn⟩,
        ∃ α : F, (∃ u ∈ Units.nthPowerSubgroup F n, ((η * u : Fˣ) : F) = α) ∧
          β + α = 0 := by
  refine ⟨-1, ?_, ?_⟩
  · intro hmem
    have h0 : (-1 : F) ∈ charFiber γ hγ hn ⟨0, pos_of_dvd_natCard_sub_one hn⟩ :=
      (mem_charFiber_mk_zero_iff γ hγ hn _).mpr ⟨-1, hmem, by simp⟩
    exact Set.disjoint_left.mp
      (pairwise_disjoint_charFiber γ hγ hn (half_fin_ne_zero_of_odd_prime_odd_quot p hn hp hs))
      (neg_one_mem_charFiber_half_of_odd p γ hγ hn hp hs) h0
  · intro β hβ
    obtain ⟨u, hu, rfl⟩ := (mem_charFiber_mk_zero_iff γ hγ hn _).mp hβ
    exact ⟨-(u : F), ⟨u, hu, by simp⟩, add_neg_cancel _⟩

/-- When `p` is odd and `(Nat.card F - 1) / n` is odd, for every fiber index `i : Fin n` there
exists a unique fiber index `j : Fin n` with `j ≠ i` such that negation maps `charFiber γ hγ hn i`
into `charFiber γ hγ hn j`. -/
theorem existsUnique_ne_charFiber_neg_of_odd (hp : Odd p) (hs : Odd ((Nat.card F - 1) / n))
    (i : Fin n) : ∃! j : Fin n, j ≠ i ∧ ∀ β ∈ charFiber γ hγ hn i, -β ∈ charFiber γ hγ hn j := by
  have hn0 : 0 < n := pos_of_dvd_natCard_sub_one hn
  obtain ⟨m', hm'⟩ := even_of_odd_prime_odd_quot p (F := F) hn hp hs
  have hhalf_lt : n / 2 < n := Nat.div_lt_self hn0 (by decide)
  let j : Fin n := ⟨((i : ℕ) + n / 2) % n, Nat.mod_lt _ hn0⟩
  have hj_ne : j ≠ i := by
    intro hji
    have hval : ((i : ℕ) + n / 2) % n = (i : ℕ) := congrArg Fin.val hji
    have hi_lt : (i : ℕ) < n := i.isLt
    by_cases hlt : (i : ℕ) + n / 2 < n
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · rw [Nat.mod_eq_sub_mod (Nat.not_lt.mp hlt), Nat.mod_eq_of_lt (by omega)] at hval; omega
  have hj_neg : ∀ β ∈ charFiber γ hγ hn i, -β ∈ charFiber γ hγ hn j := by
    have hneg1 := (mem_charFiber_iff γ hγ hn ⟨n / 2, hhalf_lt⟩).mp
      (neg_one_mem_charFiber_half_of_odd p γ hγ hn hp hs)
    intro β hβ
    obtain ⟨hβ0, hχ⟩ := (mem_charFiber_iff γ hγ hn i).mp hβ
    refine (mem_charFiber_iff γ hγ hn j).mpr ⟨neg_ne_zero.mpr hβ0, ?_⟩
    calc fiberMulChar γ hγ n hn (-β)
        = fiberMulChar γ hγ n hn (-1) * fiberMulChar γ hγ n hn β := by rw [← map_mul, neg_one_mul]
      _ = primitiveRootUnity n ^ ((i : ℕ) + n / 2) := by rw [hneg1.2, hχ, ← pow_add, add_comm]
      _ = primitiveRootUnity n ^ (j : ℕ) := (primitiveRootUnity_pow_mod n _).symm
  refine ⟨j, ⟨hj_ne, hj_neg⟩, fun j' ⟨_, hj'_neg⟩ ↦ ?_⟩
  have hgen := pow_gen_mem_charFiber γ hγ hn i
  exact (existsUnique_mem_charFiber γ hγ hn (ne_zero_of_mem_charFiber (hj_neg _ hgen))).unique
    (hj'_neg _ hgen) (hj_neg _ hgen)

/-- When `p` is odd and `(Nat.card F - 1) / n` is odd, there exists a nonzero fiber index
`k ≠ ⟨0, ...⟩` such that every element of `charFiber γ hγ hn ⟨0, ...⟩` has an additive inverse in
`charFiber γ hγ hn k`. -/
theorem exists_ne_zero_charFiber_add_eq_zero_of_odd (hp : Odd p)
    (hs : Odd ((Nat.card F - 1) / n)) :
    ∃ k : Fin n, k ≠ ⟨0, pos_of_dvd_natCard_sub_one hn⟩ ∧
      ∀ β ∈ charFiber γ hγ hn ⟨0, pos_of_dvd_natCard_sub_one hn⟩,
        ∃ α ∈ charFiber γ hγ hn k, β + α = 0 := by
  obtain ⟨k, ⟨hk_ne, hk_neg⟩, _⟩ :=
    existsUnique_ne_charFiber_neg_of_odd p γ hγ hn hp hs ⟨0, pos_of_dvd_natCard_sub_one hn⟩
  exact ⟨k, hk_ne, fun β hβ ↦ ⟨-β, hk_neg β hβ, add_neg_cancel β⟩⟩

end WithGenerator

end OddCharacteristicNegation

section CharacteristicTwoNegation

/-- In any ring `E` of characteristic `2`, every element `β : E` satisfies `β + β = 0`. -/
theorem add_self_eq_zero_of_char_two {E : Type*} [Ring E] [CharP E 2] (β : E) : β + β = 0 :=
  CharTwo.add_self_eq_zero β

/-- Over a finite field `F` of characteristic `2`, the sum of two elements belonging to distinct
character fibers is always nonzero. -/
theorem add_ne_zero_of_mem_charFiber_ne {F : Type*} [Field F] [Finite F] [CharP F 2] (γ : Fˣ)
    (hγ : Subgroup.zpowers γ = ⊤) {n : ℕ} (hn : n ∣ Nat.card F - 1) {i j : Fin n} (hij : i ≠ j)
    {α β : F} (hα : α ∈ charFiber γ hγ hn i) (hβ : β ∈ charFiber γ hγ hn j) : α + β ≠ 0 := by
  intro hsum
  have heq : β = α := by
    calc β = α + α + β := by rw [add_self_eq_zero_of_char_two α, zero_add]
      _ = α := by rw [add_assoc, hsum, add_zero]
  exact Set.disjoint_left.mp (pairwise_disjoint_charFiber γ hγ hn hij) hα (heq ▸ hβ)

end CharacteristicTwoNegation

/-! ### Cyclotomic pair counts and coset invariance -/

section CyclotomicPairCount

/-- Number of ordered pairs `(α₁, α₂) ∈ F × F` with `α₁ ∈ charFiber γ hγ hn i`,
`α₂ ∈ charFiber γ hγ hn j`, and `α₁ + α₂ = u`. -/
noncomputable def cyclotomicPairCount {F : Type*} [Field F] [Finite F] (γ : Fˣ)
    (hγ : Subgroup.zpowers γ = ⊤) {n : ℕ} (hn : n ∣ Nat.card F - 1) (i j : Fin n) (u : F) : ℕ :=
  {xy : F × F |
    xy.1 ∈ charFiber γ hγ hn i ∧ xy.2 ∈ charFiber γ hγ hn j ∧ xy.1 + xy.2 = u}.ncard

theorem cyclotomicPairCount_def {F : Type*} [Field F] [Finite F] (γ : Fˣ)
    (hγ : Subgroup.zpowers γ = ⊤) {n : ℕ} (hn : n ∣ Nat.card F - 1) (i j : Fin n) (u : F) :
    cyclotomicPairCount γ hγ hn i j u =
      {xy : F × F |
        xy.1 ∈ charFiber γ hγ hn i ∧ xy.2 ∈ charFiber γ hγ hn j ∧ xy.1 + xy.2 = u}.ncard := by
  rw [cyclotomicPairCount]

/-- Symmetry of `cyclotomicPairCount` in the fiber indices `i` and `j`. -/
theorem cyclotomicPairCount_comm {F : Type*} [Field F] [Finite F] (γ : Fˣ)
    (hγ : Subgroup.zpowers γ = ⊤) {n : ℕ} (hn : n ∣ Nat.card F - 1) (i j : Fin n) (u : F) :
    cyclotomicPairCount γ hγ hn i j u = cyclotomicPairCount γ hγ hn j i u := by
  rw [cyclotomicPairCount_def, cyclotomicPairCount_def]
  have himg : Prod.swap '' {xy : F × F |
      xy.1 ∈ charFiber γ hγ hn i ∧ xy.2 ∈ charFiber γ hγ hn j ∧ xy.1 + xy.2 = u} =
      {xy : F × F |
        xy.1 ∈ charFiber γ hγ hn j ∧ xy.2 ∈ charFiber γ hγ hn i ∧ xy.1 + xy.2 = u} := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    exact ⟨fun ⟨a, b, ⟨ha, hb, hab⟩, h1, h2⟩ ↦ ⟨h1 ▸ hb, h2 ▸ ha, h1 ▸ h2 ▸ add_comm a b ▸ hab⟩,
      fun ⟨hx, hy, hxy⟩ ↦ ⟨y, x, ⟨hy, hx, add_comm x y ▸ hxy⟩, rfl, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Prod.swap_injective]

/-- `Finset.filter` expression for `cyclotomicPairCount` over the product of fiber `toFinset`s. -/
theorem cyclotomicPairCount_eq_card_toFinset_filter {F : Type*} [Field F] [Finite F]
    [DecidableEq F] (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {n : ℕ} (hn : n ∣ Nat.card F - 1)
    (i j : Fin n) (u : F) :
    cyclotomicPairCount γ hγ hn i j u =
      ((((charFiber γ hγ hn i).toFinite.toFinset ×ˢ
          (charFiber γ hγ hn j).toFinite.toFinset).filter
        fun xy : F × F ↦ xy.1 + xy.2 = u)).card := by
  rw [cyclotomicPairCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext ⟨x, y⟩
  simp [and_assoc]

/-- Computable `Finset.filter` formula for `cyclotomicPairCount` on a `Fintype` presentation of
`F`. -/
theorem cyclotomicPairCount_eq_card_filter {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {n : ℕ} (hn : n ∣ Nat.card F - 1) (i j : Fin n)
    (u : F) :
    cyclotomicPairCount γ hγ hn i j u =
      (Finset.univ.filter fun xy : F × F ↦
        (∃ x : F, x ≠ 0 ∧ (γ : F) ^ (i : ℕ) * x ^ n = xy.1) ∧
          (∃ y : F, y ≠ 0 ∧ (γ : F) ^ (j : ℕ) * y ^ n = xy.2) ∧ xy.1 + xy.2 = u).card := by
  rw [cyclotomicPairCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext ⟨x, y⟩
  have hmem (k : Fin n) (z : F) :
      z ∈ charFiber γ hγ hn k ↔ ∃ w : F, w ≠ 0 ∧ (γ : F) ^ (k : ℕ) * w ^ n = z := by
    rw [mem_charFiber_iff_coset]
    simp only [Units.mem_nthPowerSubgroup_iff]
    exact ⟨fun ⟨u, ⟨v, hv⟩, hz⟩ ↦ ⟨(v : F), v.ne_zero, by rw [← hz, ← hv]; push_cast; rfl⟩,
      fun ⟨w, hw, hz⟩ ↦ ⟨Units.mk0 w hw ^ n, ⟨Units.mk0 w hw, rfl⟩, by rw [← hz]; push_cast; rfl⟩⟩
  simp [hmem]

section StructureConstants

variable {F : Type*} [Field F] [Finite F] (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤)
  {n : ℕ} (hn : n ∣ Nat.card F - 1)

/-- For any element `u ∈ charFiber γ hγ hn k`, multiplying `u` by the subgroup of $n$-th powers
recovers the entire fiber `charFiber γ hγ hn k`. -/
theorem mul_nthPowerSubgroup_eq_charFiber {k : Fin n} {u : F} (hu : u ∈ charFiber γ hγ hn k) :
    {v : F | ∃ a ∈ Units.nthPowerSubgroup F n, u * (a : F) = v} = charFiber γ hγ hn k := by
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact mul_mem_charFiber_of_mem_nthPowerSubgroup' hu ha
  · intro hv
    obtain ⟨w₁, hw₁, rfl⟩ := (mem_charFiber_iff_coset γ hγ hn k).mp hu
    obtain ⟨w₂, hw₂, rfl⟩ := (mem_charFiber_iff_coset γ hγ hn k).mp hv
    refine ⟨w₁⁻¹ * w₂, mul_mem (inv_mem hw₁) hw₂, ?_⟩
    push_cast
    rw [mul_assoc, ← mul_assoc (w₁ : F), mul_inv_cancel₀ w₁.ne_zero, one_mul]

/-- Invariance of `cyclotomicPairCount` under multiplication of the target `u` by any $n$-th power
`a ∈ Units.nthPowerSubgroup F n`. -/
theorem cyclotomicPairCount_mul_of_mem_nthPowerSubgroup {a : Fˣ}
    (ha : a ∈ Units.nthPowerSubgroup F n) (i j : Fin n) (u : F) :
    cyclotomicPairCount γ hγ hn i j ((a : F) * u) = cyclotomicPairCount γ hγ hn i j u := by
  rw [cyclotomicPairCount_def, cyclotomicPairCount_def]
  let f : F × F → F × F := fun xy ↦ ((a : F) * xy.1, (a : F) * xy.2)
  have hinj : Function.Injective f := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h ↦
    Prod.ext (mul_left_cancel₀ a.ne_zero (Prod.mk.inj h).1)
      (mul_left_cancel₀ a.ne_zero (Prod.mk.inj h).2)
  have himg : f '' {xy : F × F |
      xy.1 ∈ charFiber γ hγ hn i ∧ xy.2 ∈ charFiber γ hγ hn j ∧ xy.1 + xy.2 = u} =
      {xy : F × F | xy.1 ∈ charFiber γ hγ hn i ∧ xy.2 ∈ charFiber γ hγ hn j ∧
        xy.1 + xy.2 = (a : F) * u} := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, Prod.exists, f, Prod.mk.injEq]
    constructor
    · rintro ⟨x₀, y₀, ⟨hx₀, hy₀, hsum⟩, rfl, rfl⟩
      exact ⟨mul_mem_charFiber_of_mem_nthPowerSubgroup ha hx₀,
        mul_mem_charFiber_of_mem_nthPowerSubgroup ha hy₀, by rw [← mul_add, hsum]⟩
    · rintro ⟨hx, hy, hsum⟩
      have hainv : a⁻¹ ∈ Units.nthPowerSubgroup F n := inv_mem ha
      have hcancel (z : F) : (a : F) * (((a⁻¹ : Fˣ) : F) * z) = z := by
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      refine ⟨((a⁻¹ : Fˣ) : F) * x, ((a⁻¹ : Fˣ) : F) * y,
        ⟨mul_mem_charFiber_of_mem_nthPowerSubgroup hainv hx,
          mul_mem_charFiber_of_mem_nthPowerSubgroup hainv hy, ?_⟩, hcancel x, hcancel y⟩
      rw [← mul_add, hsum, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  rw [← himg, Set.ncard_image_of_injective _ hinj]

/-- `cyclotomicPairCount γ hγ hn i j u` is constant across all `u` in a fixed character fiber
`charFiber γ hγ hn k`, where it equals `cyclotomicPairCount γ hγ hn i j ((γ : F) ^ (k : ℕ))`. -/
theorem cyclotomicPairCount_eq_of_mem_charFiber (i j : Fin n) {k : Fin n} {u : F}
    (hu : u ∈ charFiber γ hγ hn k) :
    cyclotomicPairCount γ hγ hn i j u = cyclotomicPairCount γ hγ hn i j ((γ : F) ^ (k : ℕ)) := by
  obtain ⟨a, ha, rfl⟩ := (mem_charFiber_iff_coset γ hγ hn k).mp hu
  rw [Units.val_mul, Units.val_pow_eq_pow_val, mul_comm,
    cyclotomicPairCount_mul_of_mem_nthPowerSubgroup γ hγ hn ha]

/-- If `u = α₁ + α₂` with `α₁ ∈ charFiber γ hγ hn i` and `α₂ ∈ charFiber γ hγ hn j`, then for
every $n$-th power `a ∈ Units.nthPowerSubgroup F n`, the coset element `u * (a : F)` is also a sum
of an element of `charFiber γ hγ hn i` and an element of `charFiber γ hγ hn j`. -/
theorem exists_mem_charFiber_add_eq_of_mem_coset {i j : Fin n} {α₁ α₂ u : F}
    (hα₁ : α₁ ∈ charFiber γ hγ hn i) (hα₂ : α₂ ∈ charFiber γ hγ hn j) (hu : α₁ + α₂ = u)
    {a : Fˣ} (ha : a ∈ Units.nthPowerSubgroup F n) :
    ∃ β₁ ∈ charFiber γ hγ hn i, ∃ β₂ ∈ charFiber γ hγ hn j, β₁ + β₂ = u * (a : F) :=
  ⟨α₁ * (a : F), mul_mem_charFiber_of_mem_nthPowerSubgroup' hα₁ ha,
    α₂ * (a : F), mul_mem_charFiber_of_mem_nthPowerSubgroup' hα₂ ha, by rw [← add_mul, hu]⟩

/-- If `u = α₁ + α₂` lies in `charFiber γ hγ hn k` with `α₁ ∈ charFiber γ hγ hn i` and
`α₂ ∈ charFiber γ hγ hn j`, then every element `v ∈ charFiber γ hγ hn k` is a sum of an element of
`charFiber γ hγ hn i` and an element of `charFiber γ hγ hn j`. -/
theorem exists_mem_charFiber_add_eq_of_mem_charFiber {i j k : Fin n} {α₁ α₂ u : F}
    (hα₁ : α₁ ∈ charFiber γ hγ hn i) (hα₂ : α₂ ∈ charFiber γ hγ hn j) (hu : α₁ + α₂ = u)
    (huk : u ∈ charFiber γ hγ hn k) :
    ∀ v ∈ charFiber γ hγ hn k,
      ∃ β₁ ∈ charFiber γ hγ hn i, ∃ β₂ ∈ charFiber γ hγ hn j, β₁ + β₂ = v := by
  obtain ⟨w₁, hw₁, rfl⟩ := (mem_charFiber_iff_coset γ hγ hn k).mp huk
  intro v hv
  obtain ⟨w₂, hw₂, rfl⟩ := (mem_charFiber_iff_coset γ hγ hn k).mp hv
  obtain ⟨β₁, hβ₁, β₂, hβ₂, hsum⟩ := exists_mem_charFiber_add_eq_of_mem_coset γ hγ hn hα₁ hα₂ hu
    (mul_mem (inv_mem hw₁) hw₂)
  exact ⟨β₁, hβ₁, β₂, hβ₂, by rw [hsum, ← Units.val_mul, mul_assoc, mul_inv_cancel_left]⟩

end StructureConstants

end CyclotomicPairCount

end Papers.arxiv_2102_07411

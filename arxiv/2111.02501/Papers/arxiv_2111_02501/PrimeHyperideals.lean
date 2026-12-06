module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elif Kaya, Melis Bolat, Serkan Onar, Bayram
   Ali Ersoy, Kostaq Hila, "$\phi$-$\delta$-Primary Hyperideals in Krasner Hyperrings",
   arXiv:2111.02501 (v2), https://arxiv.org/abs/2111.02501. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_02501.Defs
public import Mathlib.Data.List.TFAE

import Mathlib.Data.Nat.Find
import Mathlib.Tactic.TFAE

/-!
# $\phi$-Prime Hyperideals in Krasner Hyperrings

This module formalizes Section 2 ("Generalizations of Prime Hyperideals in Krasner Hyperrings")
of `arXiv:2111.02501v2`, proving the monotonicity hierarchy, square-inclusion primality criterion,
colon and hyperideal-product characterizations, radical absorption, quotient and localization
stability, idempotent decomposition of finitely generated $\phi$-prime hyperideals, and product
classification of $\phi$-prime hyperideals in commutative Krasner hyperrings.

## Main declarations
- `isPhiPrime_of_le`, `isWeaklyPrime_of_isPrime`, `isOmegaPrime_of_isWeaklyPrime`,
  `isNAlmostPrime_of_isOmegaPrime`, `isNAlmostPrime_of_succ`, `isAlmostPrime_of_isNAlmostPrime`,
  `isOmegaPrime_iff_forall_isNAlmostPrime`: monotonicity along reduction order and the
  $w$-prime / $n$-almost prime hierarchy.
- `pow_two_le_of_isPhiPrime_of_not_isPrime`, `isPrime_of_isPhiPrime_of_not_pow_two_le`,
  `isOmegaPrime_of_isPhiPrime_of_le_phiThree`: square-inclusion criterion for non-prime
  $\phi$-prime hyperideals and $w$-primality when $\phi \le \phi_3$.
- `isPhiPrime_iff_hyperideal_mul`, `isPhiPrime_tfae`,
  `mul_radical_le_of_isPhiPrime_of_not_isPrime`: four-way characterization of $\phi$-prime
  hyperideals and radical absorption.
- `isPhiPrime_quotient`, `isPhiPrime_localize`: preservation under quotients and localizations.
- `isPhiPrime_prod_top`, `fg_isPhiPrime_decomp`, `isPhiPrime_prod_iff`: product hyperideals
  $N \times Y$, finitely generated idempotent decomposition, and full product classification.

## Source correspondence
- Compiled source: `main.tex` (`arXiv:2111.02501v2`)
  - Section 2, lines 253–267: monotonicity and $w$-prime hierarchy.
  - Section 2, lines 289–294, 312–315: square-inclusion theorem and $\phi \le \phi_3$ corollary.
  - Section 2, lines 327–340, 373–376: four-way characterization theorem and radical corollary.
  - Section 2, lines 399–409: quotient and localization stability proposition.
  - Section 2, lines 429–440, 474–490: product $N \times Y$, finitely generated idempotent
    decomposition theorem, and product classification proposition.

## Formalization notes
- The compiled characterization theorem (lines 327–340), radical absorption corollary
  (lines 373–376), and product classification proposition (lines 474–490) implicitly assume the
  reduction containment $\phi(N) \subseteq N$ (and $\varphi_i(N_i) \subseteq N_i$); this module
  explicitly carries the corresponding `leReductionVal` / inclusion hypotheses where needed.
- Under `Hyperideal.IsPrime` (ideal-wise primality), `isWeaklyPrime_of_isPrime` requires
  commutativity (`CommKrasnerHyperring`), matching the standing Section 2 assumption.
-/

public section

namespace Papers.arxiv_2111_02501

/-! ### Monotonicity and the $w$-Prime Hierarchy -/

section Hierarchy

private lemma isPhiPrime_of_leReductionVal {R : Type*} [NonUnitalKrasnerHyperring R]
    {σ₁ σ₂ : Hyperideal R → Option (Hyperideal R)} {N : Hyperideal R}
    (hσ : leReductionVal (σ₁ N) (σ₂ N)) (hN : IsPhiPrime σ₁ N) : IsPhiPrime σ₂ N :=
  ⟨hN.1, fun a b hab hnot ↦ hN.2 a b hab fun hmem ↦ hnot (hσ hmem)⟩

/-- Monotonicity of `IsPhiPrime`: if `σ₁ ≤ σ₂` pointwise and `N` is `σ₁`-prime, then `N` is
`σ₂`-prime. -/
theorem isPhiPrime_of_le {R : Type*} [NonUnitalKrasnerHyperring R]
    {σ₁ σ₂ : Hyperideal R → Option (Hyperideal R)} {N : Hyperideal R}
    (hσ : LeReduction σ₁ σ₂) (hN : IsPhiPrime σ₁ N) : IsPhiPrime σ₂ N :=
  isPhiPrime_of_leReductionVal (hσ N) hN

/-- Every prime hyperideal of a commutative Krasner hyperring is weakly prime. -/
theorem isWeaklyPrime_of_isPrime {R : Type*} [CommKrasnerHyperring R] {N : Hyperideal R}
    (h : N.IsPrime) : IsWeaklyPrime N :=
  (isWeaklyPrime_iff_isPhiPrime_phiZero N).mpr
    (isPhiPrime_of_le (phiEmpty_le_phiZero R) ((isPrime_iff_isPhiPrime_phiEmpty N).mp h))

/-- Every weakly prime hyperideal of a unital Krasner hyperring is `w`-prime. -/
theorem isOmegaPrime_of_isWeaklyPrime {R : Type*} [KrasnerHyperring R] {N : Hyperideal R}
    (h : IsWeaklyPrime N) : IsOmegaPrime N :=
  isPhiPrime_of_le (phiZero_le_phiOmega R) ((isWeaklyPrime_iff_isPhiPrime_phiZero N).mp h)

/-- Every `w`-prime hyperideal is `n`-almost prime for all `1 ≤ n`. -/
theorem isNAlmostPrime_of_isOmegaPrime {R : Type*} [KrasnerHyperring R] {N : Hyperideal R}
    (h : IsOmegaPrime N) (n : ℕ) (hn : 1 ≤ n) : IsNAlmostPrime n hn N :=
  isPhiPrime_of_le (phiOmega_le_phiPow R n hn) h

/-- Every `(n + 1)`-almost prime hyperideal is `n`-almost prime (`1 ≤ n`). -/
theorem isNAlmostPrime_of_succ {R : Type*} [KrasnerHyperring R] {N : Hyperideal R} {n : ℕ}
    (hn : 1 ≤ n) (h : IsNAlmostPrime (n + 1) (Nat.le_succ_of_le hn) N) :
    IsNAlmostPrime n hn N :=
  isPhiPrime_of_le (phiPow_succ_le_phiPow R n hn) h

/-- Every `n`-almost prime hyperideal (`2 ≤ n`) is almost prime. -/
theorem isAlmostPrime_of_isNAlmostPrime {R : Type*} [KrasnerHyperring R] {N : Hyperideal R}
    {n : ℕ} (hn : 2 ≤ n) (h : IsNAlmostPrime n (le_trans (by decide) hn) N) :
    IsAlmostPrime N :=
  isPhiPrime_of_le (phiPow_le_phiTwo R hn) h

/-- A hyperideal `N` of a unital Krasner hyperring is `w`-prime if and only if it is `n`-almost
prime for every `n ≥ 2`. -/
theorem isOmegaPrime_iff_forall_isNAlmostPrime {R : Type*} [KrasnerHyperring R]
    (N : Hyperideal R) :
    IsOmegaPrime N ↔ ∀ n : ℕ, (hn : 2 ≤ n) → IsNAlmostPrime n (le_trans (by decide) hn) N := by
  refine ⟨fun h n hn ↦ isNAlmostPrime_of_isOmegaPrime h n (le_trans (by decide) hn), fun h ↦ ?_⟩
  refine ⟨(h 2 (by decide)).1, fun a b hab hnot ↦ ?_⟩
  rw [phiOmega_apply, reductionSet_some, SetLike.mem_coe, Hyperideal.mem_iInf] at hnot
  push Not at hnot
  obtain ⟨k, hk⟩ := hnot
  cases k with
  | zero =>
    rw [zero_add, Hyperideal.pow_one] at hk
    exact absurd hab hk
  | succ m =>
    have hm : 2 ≤ m + 2 := by omega
    exact (h (m + 2) hm).2 a b hab (by simpa [phiPow_apply] using hk)

end Hierarchy

/-! ### Square-Inclusion Criterion and $\phi \le \phi_3$ Corollary -/

section SquareCriterion

/-- Primality criterion for `ϕ`-prime hyperideals: if `T` is `ϕ`-prime and `T ^ 2` is not
contained in `ϕ T`, then `T` is prime. -/
theorem isPrime_of_isPhiPrime_of_not_pow_two_le {R : Type*} [CommKrasnerHyperring R]
    {ϕ : Hyperideal R → Option (Hyperideal R)} {T : Hyperideal R} (hT : IsPhiPrime ϕ T)
    (hnot : ¬ leReductionVal (some (T ^ 2)) (ϕ T)) : T.IsPrime := by
  rw [Hyperideal.isPrime_iff_mem]
  refine ⟨hT.1, fun x y hxy ↦ ?_⟩
  by_cases hxI : x * y ∈ reductionSet (ϕ T)
  · cases hϕ : ϕ T with
    | none =>
      rw [hϕ, reductionSet_none] at hxI
      exact False.elim hxI
    | some I =>
      rw [hϕ, reductionSet_some, SetLike.mem_coe] at hxI
      rw [hϕ, leReductionVal_some_iff, Hyperideal.pow_two_le_iff] at hnot
      push Not at hnot
      obtain ⟨n, hnT, k, hkT, hnk⟩ := hnot
      by_cases hxT : ∃ m ∈ T, x * m ∉ I
      · obtain ⟨m, hmT, hxm⟩ := hxT
        obtain ⟨z, hz⟩ := Polygroup.hadd_nonempty y m
        have hxz_mem : x * z ∈ HyperAdd.hadd (x * y) (x * m) :=
          NonUnitalKrasnerHyperring.mul_hadd x y m ▸ ⟨z, hz, rfl⟩
        have hxzT : x * z ∈ T := T.hadd_subset hxy (T.mul_left_mem x hmT) hxz_mem
        have hxzI : x * z ∉ reductionSet (ϕ T) := by
          rw [hϕ, reductionSet_some, SetLike.mem_coe]
          intro hmem
          exact hxm (I.hadd_subset (I.neg_mem hxI) hmem (Polygroup.mem_hadd_rev hxz_mem).2)
        rcases hT.2 x z hxzT hxzI with hx | hzT
        · exact .inl hx
        · exact .inr (T.hadd_subset hzT (T.neg_mem hmT) (Polygroup.mem_hadd_rev hz).1)
      · by_cases hyT : ∃ m ∈ T, m * y ∉ I
        · obtain ⟨m, hmT, hmy⟩ := hyT
          obtain ⟨z, hz⟩ := Polygroup.hadd_nonempty x m
          have hzy_mem : z * y ∈ HyperAdd.hadd (x * y) (m * y) :=
            NonUnitalKrasnerHyperring.hadd_mul x m y ▸ ⟨z, hz, rfl⟩
          have hzyT : z * y ∈ T := T.hadd_subset hxy (T.mul_right_mem y hmT) hzy_mem
          have hzyI : z * y ∉ reductionSet (ϕ T) := by
            rw [hϕ, reductionSet_some, SetLike.mem_coe]
            intro hmem
            exact hmy (I.hadd_subset (I.neg_mem hxI) hmem (Polygroup.mem_hadd_rev hzy_mem).2)
          rcases hT.2 z y hzyT hzyI with hzT | hy
          · exact .inl (T.hadd_subset hzT (T.neg_mem hmT) (Polygroup.mem_hadd_rev hz).1)
          · exact .inr hy
        · push Not at hxT hyT
          obtain ⟨u, hu⟩ := Polygroup.hadd_nonempty x n
          obtain ⟨v, hv⟩ := Polygroup.hadd_nonempty y k
          have huy : u * y ∈ HyperAdd.hadd (x * y) (n * y) :=
            NonUnitalKrasnerHyperring.hadd_mul x n y ▸ ⟨u, hu, rfl⟩
          have huk : u * k ∈ HyperAdd.hadd (x * k) (n * k) :=
            NonUnitalKrasnerHyperring.hadd_mul x n k ▸ ⟨u, hu, rfl⟩
          have huv : u * v ∈ HyperAdd.hadd (u * y) (u * k) :=
            NonUnitalKrasnerHyperring.mul_hadd u y k ▸ ⟨v, hv, rfl⟩
          have huvT : u * v ∈ T :=
            T.hadd_subset (T.hadd_subset hxy (T.mul_right_mem y hnT) huy)
              (T.mul_left_mem u hkT) huv
          have huyI : u * y ∈ I := I.hadd_subset hxI (hyT n hnT) huy
          have huvI : u * v ∉ reductionSet (ϕ T) := by
            rw [hϕ, reductionSet_some, SetLike.mem_coe]
            intro hmem
            have hukI : u * k ∈ I :=
              I.hadd_subset (I.neg_mem huyI) hmem (Polygroup.mem_hadd_rev huv).2
            exact hnk
              (I.hadd_subset (I.neg_mem (hxT k hkT)) hukI (Polygroup.mem_hadd_rev huk).2)
          rcases hT.2 u v huvT huvI with huT | hvT
          · exact .inl (T.hadd_subset huT (T.neg_mem hnT) (Polygroup.mem_hadd_rev hu).1)
          · exact .inr (T.hadd_subset hvT (T.neg_mem hkT) (Polygroup.mem_hadd_rev hv).1)
  · exact hT.2 x y hxy hxI

/-- If `T` is a non-prime `ϕ`-prime hyperideal of a commutative Krasner hyperring, then
`T ^ 2 ⊆ ϕ T`. -/
theorem pow_two_le_of_isPhiPrime_of_not_isPrime {R : Type*} [CommKrasnerHyperring R]
    {ϕ : Hyperideal R → Option (Hyperideal R)} {T : Hyperideal R} (hT : IsPhiPrime ϕ T)
    (hnot : ¬ T.IsPrime) : leReductionVal (some (T ^ 2)) (ϕ T) := by
  by_contra hle
  exact hnot (isPrime_of_isPhiPrime_of_not_pow_two_le hT hle)

/-- Every `ϕ`-prime hyperideal `T` with `ϕ ≤ ϕ_3` is `w`-prime. -/
theorem isOmegaPrime_of_isPhiPrime_of_le_phiThree {R : Type*} [CommKrasnerHyperring R]
    {ϕ : Hyperideal R → Option (Hyperideal R)} {T : Hyperideal R} (hT : IsPhiPrime ϕ T)
    (hϕ : LeReduction ϕ (phiPow R 3 (by decide))) : IsOmegaPrime T := by
  by_cases hprime : T.IsPrime
  · exact isOmegaPrime_of_isWeaklyPrime (isWeaklyPrime_of_isPrime hprime)
  · have h2le := pow_two_le_of_isPhiPrime_of_not_isPrime hT hprime
    have h23 : T ^ 2 ≤ T ^ 3 := leReductionVal_some_iff.mp (h2le.trans (hϕ T))
    have h32 : T ^ 3 ≤ T ^ 2 := Hyperideal.pow_le_pow_of_le_left (by decide) T
    have h2eq3 : T ^ 2 = T ^ 3 := le_antisymm h23 h32
    have h3le_inf : T ^ 3 ≤ ⨅ n : ℕ, T ^ (n + 1) := by
      refine le_iInf fun n ↦ ?_
      cases n with
      | zero =>
        rw [zero_add, Hyperideal.pow_one]
        exact Hyperideal.pow_le_self (by decide) T
      | succ m =>
        rw [← h2eq3]
        exact (Hyperideal.pow_eq_of_pow_two_eq_pow_three h2eq3 (by omega : 2 ≤ m + 2)).ge
    exact isPhiPrime_of_leReductionVal ((hϕ T).trans (leReductionVal_some_iff.mpr h3le_inf)) hT

end SquareCriterion

/-! ### Four-Way Characterization and Radical Absorption -/

section Characterization

/-- Unconditional equivalence between elementwise `ϕ`-primality and hyperideal-product
`ϕ`-primality for a proper hyperideal `N ≠ ⊤` in a commutative Krasner hyperring. -/
theorem isPhiPrime_iff_hyperideal_mul {R : Type*} [CommKrasnerHyperring R]
    {ϕ : Hyperideal R → Option (Hyperideal R)} {N : Hyperideal R} (hN : N ≠ ⊤) :
    IsPhiPrime ϕ N ↔
      ∀ K L : Hyperideal R, K * L ≤ N → ¬ leReductionVal (some (K * L)) (ϕ N) →
        K ≤ N ∨ L ≤ N := by
  constructor
  · intro hphi K L hKL hnot
    by_cases hKN : K ≤ N
    · exact .inl hKN
    · right
      have hexK : ∃ a ∈ K, a ∉ N := by
        by_contra hall
        push Not at hall
        exact hKN hall
      obtain ⟨a, haK, haN⟩ := hexK
      cases hϕ : ϕ N with
      | none =>
        intro b hbL
        exact (hphi.2 a b (hKL (Hyperideal.mul_mem_mul haK hbL)) (by simp [hϕ])).resolve_left haN
      | some I =>
        rw [hϕ, leReductionVal_some_iff, Hyperideal.mul_le] at hnot
        push Not at hnot
        obtain ⟨x, hxK, y, hyL, hxyI⟩ := hnot
        have hstep : ∀ c ∈ K, c ∉ N → (∃ y' ∈ L, c * y' ∉ I) → L ≤ N := by
          intro c hcK hcN ⟨y', hy'L, hcy'⟩ b hbL
          have hy'N : y' ∈ N :=
            (hphi.2 c y' (hKL (Hyperideal.mul_mem_mul hcK hy'L))
              (by rw [hϕ, reductionSet_some, SetLike.mem_coe]; exact hcy')).resolve_left hcN
          by_cases hcb : c * b ∈ I
          · obtain ⟨z, hz⟩ := Polygroup.hadd_nonempty b y'
            have hzL : z ∈ L := L.hadd_subset hbL hy'L hz
            have hcz : c * z ∈ HyperAdd.hadd (c * b) (c * y') :=
              NonUnitalKrasnerHyperring.mul_hadd c b y' ▸ ⟨z, hz, rfl⟩
            have hczI : c * z ∉ reductionSet (ϕ N) := by
              rw [hϕ, reductionSet_some, SetLike.mem_coe]
              intro hm
              exact hcy' (I.hadd_subset (I.neg_mem hcb) hm (Polygroup.mem_hadd_rev hcz).2)
            have hzN : z ∈ N :=
              (hphi.2 c z (hKL (Hyperideal.mul_mem_mul hcK hzL)) hczI).resolve_left hcN
            exact N.hadd_subset hzN (N.neg_mem hy'N) (Polygroup.mem_hadd_rev hz).1
          · exact (hphi.2 c b (hKL (Hyperideal.mul_mem_mul hcK hbL))
              (by rw [hϕ, reductionSet_some, SetLike.mem_coe]; exact hcb)).resolve_left hcN
        by_cases haL : ∃ y' ∈ L, a * y' ∉ I
        · exact hstep a haK haN haL
        · push Not at haL
          by_cases hxN : x ∈ N
          · obtain ⟨u, hu⟩ := Polygroup.hadd_nonempty a x
            have huK : u ∈ K := K.hadd_subset haK hxK hu
            have huN : u ∉ N := fun hm ↦
              haN (N.hadd_subset hm (N.neg_mem hxN) (Polygroup.mem_hadd_rev hu).1)
            have huy : u * y ∈ HyperAdd.hadd (a * y) (x * y) :=
              NonUnitalKrasnerHyperring.hadd_mul a x y ▸ ⟨u, hu, rfl⟩
            have huyI : u * y ∉ I := fun hm ↦
              hxyI (I.hadd_subset (I.neg_mem (haL y hyL)) hm (Polygroup.mem_hadd_rev huy).2)
            exact hstep u huK huN ⟨y, hyL, huyI⟩
          · exact hstep x hxK hxN ⟨y, hyL, hxyI⟩
  · intro h
    refine ⟨hN, fun a b hab hnot ↦ ?_⟩
    have hmul : Hyperideal.span ({a} : Set R) * Hyperideal.span ({b} : Set R) ≤ N := by
      rw [Hyperideal.span_singleton_mul_span_singleton, Hyperideal.span_le,
        Set.singleton_subset_iff]
      exact hab
    have hnot' : ¬ leReductionVal
        (some (Hyperideal.span ({a} : Set R) * Hyperideal.span ({b} : Set R))) (ϕ N) := by
      intro hle
      apply hnot
      apply hle
      rw [Hyperideal.span_singleton_mul_span_singleton]
      exact Hyperideal.subset_span (Set.mem_singleton (a * b))
    rcases h _ _ hmul hnot' with hK | hL
    · exact .inl (hK (Hyperideal.subset_span (Set.mem_singleton a)))
    · exact .inr (hL (Hyperideal.subset_span (Set.mem_singleton b)))

/-- Four-way characterization of `ϕ`-prime hyperideals `N ≠ ⊤` under the reduction containment
`ϕ N ≤ some N`. -/
theorem isPhiPrime_tfae {R : Type*} [CommKrasnerHyperring R]
    {ϕ : Hyperideal R → Option (Hyperideal R)} {N : Hyperideal R} (hN : N ≠ ⊤)
    (hϕ : leReductionVal (ϕ N) (some N)) :
    List.TFAE
      [IsPhiPrime ϕ N,
       ∀ a : R, a ∉ N → (N.colonElem a : Set R) = (N : Set R) ∪ colonOptionElem (ϕ N) a,
       ∀ a : R, a ∉ N →
         (N.colonElem a : Set R) = (N : Set R) ∨ (N.colonElem a : Set R) = colonOptionElem (ϕ N) a,
       ∀ K L : Hyperideal R, K * L ≤ N → ¬ leReductionVal (some (K * L)) (ϕ N) →
         K ≤ N ∨ L ≤ N] := by
  tfae_have 1 → 2 := by
    intro hphi a haN
    refine Set.Subset.antisymm (fun b hb ↦ ?_) (fun b hb ↦ ?_)
    · have habN : a * b ∈ N := by rw [mul_comm]; exact hb
      by_cases hab : a * b ∈ reductionSet (ϕ N)
      · right
        rw [mem_colonOptionElem_iff, mul_comm]
        exact hab
      · exact .inl ((hphi.2 a b habN hab).resolve_left haN)
    · rcases hb with hbN | hbcol
      · exact Hyperideal.le_colonElem hbN
      · exact hϕ hbcol
  tfae_have 2 → 3 := by
    intro h2 a haN
    have heq := h2 a haN
    cases hϕN : ϕ N with
    | none =>
      left
      simpa [hϕN] using heq
    | some I =>
      rw [hϕN, colonOptionElem_some] at heq
      rw [colonOptionElem_some]
      rcases Hyperideal.eq_or_eq_of_eq_union heq with hcol | hcol
      · exact .inl (congrArg SetLike.coe hcol)
      · exact .inr (congrArg SetLike.coe hcol)
  tfae_have 3 → 4 := by
    intro h3 K L hKL hnot
    by_cases hKN : K ≤ N
    · exact .inl hKN
    · right
      have hexK : ∃ a ∈ K, a ∉ N := by
        by_contra hall
        push Not at hall
        exact hKN hall
      obtain ⟨a, haK, haN⟩ := hexK
      have hsub_col : ∀ c ∈ K, L ≤ N.colonElem c := fun c hc b hb ↦ by
        change b * c ∈ N
        rw [mul_comm]
        exact hKL (Hyperideal.mul_mem_mul hc hb)
      rcases h3 a haN with heq | heq
      · intro b hbL
        have hb : b ∈ (N.colonElem a : Set R) := hsub_col a haK hbL
        rwa [heq] at hb
      · cases hϕN : ϕ N with
        | none =>
          have h0 : (0 : R) ∈ (N.colonElem a : Set R) := (N.colonElem a).zero_mem
          rw [heq, hϕN, colonOptionElem_none] at h0
          exact False.elim h0
        | some I =>
          rw [hϕN, colonOptionElem_some] at heq
          rw [hϕN, leReductionVal_some_iff, Hyperideal.mul_le] at hnot
          push Not at hnot
          obtain ⟨x, hxK, y, hyL, hxyI⟩ := hnot
          have ha_col : ∀ b ∈ L, a * b ∈ I := fun b hbL ↦ by
            have hb : b ∈ (N.colonElem a : Set R) := hsub_col a haK hbL
            rw [heq, SetLike.mem_coe, Hyperideal.mem_colonElem_iff, mul_comm] at hb
            exact hb
          have hstep : ∀ c ∈ K, c ∉ N → c * y ∉ I → L ≤ N := by
            intro c hcK hcN hcyI b hbL
            have hycol : y ∈ (N.colonElem c : Set R) := hsub_col c hcK hyL
            rcases h3 c hcN with hce | hce
            · have hb : b ∈ (N.colonElem c : Set R) := hsub_col c hcK hbL
              rwa [hce] at hb
            · exfalso
              rw [hce, hϕN, colonOptionElem_some, SetLike.mem_coe,
                Hyperideal.mem_colonElem_iff, mul_comm] at hycol
              exact hcyI hycol
          by_cases hxN : x ∈ N
          · obtain ⟨u, hu⟩ := Polygroup.hadd_nonempty a x
            have huK : u ∈ K := K.hadd_subset haK hxK hu
            have huN : u ∉ N := fun hm ↦
              haN (N.hadd_subset hm (N.neg_mem hxN) (Polygroup.mem_hadd_rev hu).1)
            have huy : u * y ∈ HyperAdd.hadd (a * y) (x * y) :=
              NonUnitalKrasnerHyperring.hadd_mul a x y ▸ ⟨u, hu, rfl⟩
            have huyI : u * y ∉ I := fun hm ↦
              hxyI (I.hadd_subset (I.neg_mem (ha_col y hyL)) hm (Polygroup.mem_hadd_rev huy).2)
            exact hstep u huK huN huyI
          · exact hstep x hxK hxN hxyI
  tfae_have 4 → 1 := (isPhiPrime_iff_hyperideal_mul hN).mpr
  tfae_finish

/-- Radical absorption for non-prime `ϕ`-prime hyperideals: if `T` is `ϕ`-prime and not prime,
with `ϕ T = some I` and `I ≤ T`, then `T * I.radical ≤ I`. -/
theorem mul_radical_le_of_isPhiPrime_of_not_isPrime {R : Type*} [CommKrasnerHyperring R]
    {ϕ : Hyperideal R → Option (Hyperideal R)} {T : Hyperideal R} (hT : IsPhiPrime ϕ T)
    (hnot : ¬ T.IsPrime) {I : Hyperideal R} (hϕ : ϕ T = some I) (hIT : I ≤ T) :
    T * I.radical ≤ I := by
  rw [Hyperideal.mul_le]
  intro t htT a haI
  by_cases haT : a ∈ T
  · have h2le : T ^ 2 ≤ I := by
      have h := pow_two_le_of_isPhiPrime_of_not_isPrime hT hnot
      rwa [hϕ, leReductionVal_some_iff] at h
    exact h2le (by rw [sq]; exact Hyperideal.mul_mem_mul htT haT)
  · have hϕle : leReductionVal (ϕ T) (some T) := by
      rw [hϕ, leReductionVal_some_iff]
      exact hIT
    have h13 := ((isPhiPrime_tfae hT.1 hϕle).out 1 3).mp hT
    rcases h13 a haT with heq | heq
    · exfalso
      have hex : ∃ k : ℕ, 0 < k ∧ a ^ k ∈ T := by
        have hIne : I ≠ ⊤ := fun hItop ↦ hT.1 (top_unique (hItop ▸ hIT))
        obtain ⟨n, hn, han⟩ := (Hyperideal.mem_radical_iff_of_ne_top hIne).mp haI
        exact ⟨n, hn, hIT han⟩
      classical
      let k := Nat.find hex
      have hk : 0 < k ∧ a ^ k ∈ T := Nat.find_spec hex
      have hk1 : k ≠ 1 := by
        intro h1
        rw [h1, pow_one] at hk
        exact haT hk.2
      have hk2 : 2 ≤ k := by omega
      have hm_mem : a ^ (k - 1) ∈ (T.colonElem a : Set R) := by
        change a ^ (k - 1) * a ∈ T
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
        exact hk.2
      rw [heq] at hm_mem
      exact Nat.find_min hex (Nat.sub_lt hk.1 Nat.one_pos) ⟨by omega, hm_mem⟩
    · rw [hϕ, colonOptionElem_some] at heq
      have htcol : t ∈ (T.colonElem a : Set R) := Hyperideal.le_colonElem htT
      rw [heq] at htcol
      exact htcol

end Characterization

/-! ### Quotient and Localization Stability -/

section QuotientLocalization

/-- Quotient stability of `ϕ`-prime hyperideals: if `T` is `ϕ`-prime and `M ≤ T`, then `T / M`
is `quotientReduction M ϕ`-prime in `R ⧸ M`. -/
theorem isPhiPrime_quotient {R : Type*} [CommKrasnerHyperring R]
    {ϕ : Hyperideal R → Option (Hyperideal R)} {T M : Hyperideal R} (hT : IsPhiPrime ϕ T)
    (hMT : M ≤ T) : IsPhiPrime (quotientReduction M ϕ) (T.map (Hyperideal.mkQ M)) := by
  have hcomap : (T.map (Hyperideal.mkQ M)).comap (Hyperideal.mkQ M) = T :=
    Hyperideal.comap_map_of_ker_le (Hyperideal.mkQ_surjective M)
      (by simpa [Hyperideal.ker_mkQ] using hMT)
  refine ⟨fun htop ↦ hT.1 ?_, fun x' y' hxy hnot ↦ ?_⟩
  · rw [← hcomap, htop]
    exact Hyperideal.eq_top_iff_one_mem.mpr trivial
  · obtain ⟨x, rfl⟩ := Hyperideal.mkQ_surjective M x'
    obtain ⟨y, rfl⟩ := Hyperideal.mkQ_surjective M y'
    have hxyT : x * y ∈ T := by
      rw [← hcomap, Hyperideal.mem_comap, (Hyperideal.mkQ M).map_mul]
      exact hxy
    have hxy_not : x * y ∉ reductionSet (ϕ T) := fun hmem ↦ by
      apply hnot
      rw [← (Hyperideal.mkQ M).map_mul]
      exact mem_quotientReduction_map_of_mem hMT ϕ hmem
    rcases hT.2 x y hxyT hxy_not with hx | hy
    · exact .inl ((Hyperideal.mem_map_of_surjective (Hyperideal.mkQ_surjective M)).mpr
        ⟨x, hx, rfl⟩)
    · exact .inr ((Hyperideal.mem_map_of_surjective (Hyperideal.mkQ_surjective M)).mpr
        ⟨y, hy, rfl⟩)

/-- Localization stability of `ϕ`-prime hyperideals: if `T` is `ϕ`-prime, disjoint from `S`, and
`localizeOpt S (ϕ T) ≤ ϕ_S (mapIdeal S T)`, then `mapIdeal S T` is `ϕ_S`-prime. -/
theorem isPhiPrime_localize {R : Type*} [CommKrasnerHyperring R]
    {ϕ : Hyperideal R → Option (Hyperideal R)} {T : Hyperideal R} (hT : IsPhiPrime ϕ T)
    (S : Submonoid R) (hdisj : Disjoint (T : Set R) S)
    (ϕ_S : Hyperideal (KrasnerLocalization S) → Option (Hyperideal (KrasnerLocalization S)))
    (hsub : leReductionVal (localizeOpt S (ϕ T)) (ϕ_S (KrasnerLocalization.mapIdeal S T))) :
    IsPhiPrime ϕ_S (KrasnerLocalization.mapIdeal S T) := by
  refine ⟨(KrasnerLocalization.mapIdeal_eq_top_iff S T).not.mpr (not_not.mpr hdisj),
    fun q₁ q₂ hq hnot ↦ ?_⟩
  have ⟨a, s, hq₁⟩ : ∃ (a : R) (s : S), KrasnerLocalization.mk S a s = q₁ :=
    KrasnerLocalization.ind (fun a s ↦ ⟨a, s, rfl⟩) q₁
  have ⟨b, t, hq₂⟩ : ∃ (b : R) (t : S), KrasnerLocalization.mk S b t = q₂ :=
    KrasnerLocalization.ind (fun b t ↦ ⟨b, t, rfl⟩) q₂
  subst hq₁ hq₂
  rw [KrasnerLocalization.mk_mul, KrasnerLocalization.mk_mem_mapIdeal_iff] at hq
  obtain ⟨p, hpab⟩ := hq
  have hpabT : ((p : R) * a) * b ∈ T := by rwa [mul_assoc]
  have hpab_not : ((p : R) * a) * b ∉ reductionSet (ϕ T) := fun hmem ↦ by
    apply hnot
    apply hsub
    have hmk : KrasnerLocalization.mk S (a * b) (s * t) =
        KrasnerLocalization.mk S (((p : R) * a) * b) ((s * t) * p) := by
      have hcomm : ((p : R) * a) * b = (a * b) * (p : R) := by ac_rfl
      rw [hcomm]
      exact (KrasnerLocalization.mk_mul_cancel S (a * b) (s * t) p).symm
    rw [KrasnerLocalization.mk_mul, hmk]
    exact mk_mem_localizeOpt hmem ((s * t) * p)
  rcases hT.2 ((p : R) * a) b hpabT hpab_not with hpaT | hbT
  · exact .inl (KrasnerLocalization.mk_mem_mapIdeal_iff.mpr ⟨p, hpaT⟩)
  · exact .inr (KrasnerLocalization.mk_mem_mapIdeal hbT t)

end QuotientLocalization

/-! ### Products and Finitely Generated Idempotent Decomposition -/

section ProductAndDecomposition

private lemma mul_left_eq_zero_of_mem_span {R : Type*} [CommKrasnerHyperring R]
    {m e x : R} (hme : m * e = 0) (hx : x ∈ Hyperideal.span ({e} : Set R)) :
    m * x = 0 := by
  rcases Hyperideal.mem_span_singleton_iff.mp hx with ⟨r, rfl⟩
  calc
    m * (r * e) = r * (m * e) := by ac_rfl
    _ = r * 0 := by rw [hme]
    _ = 0 := mul_zero r

private lemma mul_left_eq_self_of_mem_span {R : Type*} [CommKrasnerHyperring R]
    {e x : R} (hee : e * e = e) (hx : x ∈ Hyperideal.span ({e} : Set R)) :
    e * x = x := by
  rcases Hyperideal.mem_span_singleton_iff.mp hx with ⟨r, rfl⟩
  calc
    e * (r * e) = r * (e * e) := by ac_rfl
    _ = r * e := by rw [hee]

/-- For a weakly prime hyperideal `N` of `X`, the product hyperideal `N × ⊤` in `KrasnerProd X Y`
is `ϕ`-prime for every reduction `ϕ` with `ϕ_w ≤ ϕ`. -/
theorem isPhiPrime_prod_top {X Y : Type*} [CommKrasnerHyperring X] [CommKrasnerHyperring Y]
    {N : Hyperideal X} (hN : IsWeaklyPrime N)
    (ϕ : Hyperideal (KrasnerProd X Y) → Option (Hyperideal (KrasnerProd X Y)))
    (hϕ₁ : LeReduction (phiOmega (KrasnerProd X Y)) ϕ) :
    IsPhiPrime ϕ (Hyperideal.prod N ⊤) := by
  apply isPhiPrime_of_le hϕ₁
  refine ⟨fun htop ↦ hN.1 (Hyperideal.prod_eq_top_iff.mp htop).1, fun a b hab hnot ↦ ?_⟩
  have hfst_ne : a.fst * b.fst ≠ 0 := by
    intro h0
    apply hnot
    rw [phiOmega_apply, reductionSet_some, SetLike.mem_coe, Hyperideal.mem_iInf]
    intro n
    rw [Hyperideal.prod_pow, Hyperideal.mem_prod_iff]
    refine ⟨?_, ?_⟩
    · change a.fst * b.fst ∈ N ^ (n + 1)
      rw [h0]
      exact (N ^ (n + 1)).zero_mem
    · rw [← Hyperideal.one_eq_top, one_pow]
      trivial
  exact (hN.2 a.fst b.fst hab.1 hfst_ne).imp (fun ha ↦ ⟨ha, trivial⟩) (fun hb ↦ ⟨hb, trivial⟩)

/-- Idempotent decomposition of finitely generated `ϕ`-prime hyperideals with `ϕ ≤ ϕ_3`: either
`M` is weakly prime, or `M ^ 2 ≠ ⊥` is generated by a nonzero idempotent `m` whose orthogonal
complement `e` induces a direct decomposition `M = N ⊕ M ^ 2` with `N` weakly prime in
`Hyperideal.span {e}` (and a full Peirce isomorphism `R ≃ (span {e}) × (span {m})` when
hyperaddition is single-valued). -/
theorem fg_isPhiPrime_decomp {R : Type*} [CommKrasnerHyperring R]
    {ϕ : Hyperideal R → Option (Hyperideal R)} {M : Hyperideal R} (hM : M ≠ ⊤) (hfg : M.FG)
    (hMϕ : IsPhiPrime ϕ M) (hϕ : LeReduction ϕ (phiPow R 3 (by decide))) :
    IsWeaklyPrime M ∨
      ∃ (m e : R) (hm : m * m = m) (he : e ∈ HyperAdd.hadd 1 (-m)) (hme : m * e = 0),
        M ^ 2 ≠ ⊥ ∧ M ^ 2 * M ^ 2 = M ^ 2 ∧ M ^ 2 = Hyperideal.span ({m} : Set R) ∧
        @IsWeaklyPrime (Hyperideal.span ({e} : Set R))
          (CommKrasnerHyperring.idempotentSpanHyperring
            (CommKrasnerHyperring.idempotent_of_mem_hadd_one_neg
              he hme).1).toNonUnitalKrasnerHyperring
          (idempotentSubHyperideal
            (CommKrasnerHyperring.idempotent_of_mem_hadd_one_neg he hme).1 M) ∧
        (∀ a ∈ M,
          ∃ n ∈ idempotentSubHyperideal
            (CommKrasnerHyperring.idempotent_of_mem_hadd_one_neg he hme).1 M,
          ∃ y ∈ M ^ 2, a ∈ HyperAdd.hadd (n : R) y) ∧
        ((∀ x y : R, (HyperAdd.hadd x y).Subsingleton) →
          ∃ Φ : KrasnerEquiv R
            (KrasnerProd (Hyperideal.span ({e} : Set R)) (Hyperideal.span ({m} : Set R))),
          ∀ x : R, Φ x =
            ⟨⟨e * x, Hyperideal.mem_span_singleton_iff.mpr ⟨x, mul_comm x e⟩⟩,
             ⟨m * x, Hyperideal.mem_span_singleton_iff.mpr ⟨x, mul_comm x m⟩⟩⟩) := by
  by_cases hprime : M.IsPrime
  · exact .inl (isWeaklyPrime_of_isPrime hprime)
  · have h2le := pow_two_le_of_isPhiPrime_of_not_isPrime hMϕ hprime
    have h23 : M ^ 2 ≤ M ^ 3 := leReductionVal_some_iff.mp (h2le.trans (hϕ M))
    have h32 : M ^ 3 ≤ M ^ 2 := Hyperideal.pow_le_pow_of_le_left (by decide) M
    have h2eq3 : M ^ 2 = M ^ 3 := le_antisymm h23 h32
    by_cases hbot : M ^ 2 = ⊥
    · left
      rw [isWeaklyPrime_iff_isPhiPrime_phiZero]
      have h0 : leReductionVal (ϕ M) (phiZero R M) := by
        have h := hϕ M
        rwa [phiPow_apply, ← h2eq3, hbot] at h
      exact isPhiPrime_of_leReductionVal h0 hMϕ
    · right
      have hidem : M ^ 2 * M ^ 2 = M ^ 2 := by
        rw [← pow_add]
        exact Hyperideal.pow_eq_of_pow_two_eq_pow_three h2eq3 (by decide)
      obtain ⟨m, hm, hspan⟩ :=
        Hyperideal.exists_idempotent_eq_span_of_fg_of_mul_self (hfg.pow 2) hidem
      obtain ⟨e, ⟨he, hme⟩, _⟩ := CommKrasnerHyperring.exists_unique_orthogonal_idempotent hm
      obtain ⟨hee, h1em⟩ := CommKrasnerHyperring.idempotent_of_mem_hadd_one_neg he hme
      have hmM : m ∈ M := by
        have hm2 : m ∈ M ^ 2 := hspan ▸ Hyperideal.subset_span (Set.mem_singleton m)
        exact Hyperideal.pow_le_self (by decide) M hm2
      refine ⟨m, e, hm, he, hme, hbot, hidem, hspan, ?_, ?_, ?_⟩
      · refine ⟨fun htop ↦ hM ?_, fun a b hab hne ↦ ?_⟩
        · have he_top : (⟨e, Hyperideal.subset_span (Set.mem_singleton e)⟩ :
              Hyperideal.span ({e} : Set R)) ∈ idempotentSubHyperideal hee M := by
            rw [htop]
            exact @Hyperideal.mem_top _
              (CommKrasnerHyperring.idempotentSpanHyperring hee).toNonUnitalKrasnerHyperring _
          have heM : e ∈ M := he_top
          exact Hyperideal.eq_top_iff_one_mem.mpr (M.hadd_subset heM hmM h1em)
        · have hne_coe : a.1 * b.1 ≠ 0 := fun h0 ↦ hne (Subtype.ext h0)
          obtain ⟨u, hu⟩ := Polygroup.hadd_nonempty a.1 m
          obtain ⟨v, hv⟩ := Polygroup.hadd_nonempty b.1 m
          have hma : m * a.1 = 0 := mul_left_eq_zero_of_mem_span hme a.2
          have hmb : m * b.1 = 0 := mul_left_eq_zero_of_mem_span hme b.2
          have hea : e * a.1 = a.1 := mul_left_eq_self_of_mem_span hee a.2
          have heb : e * b.1 = b.1 := mul_left_eq_self_of_mem_span hee b.2
          have hub : u * b.1 = a.1 * b.1 := by
            have hmem : u * b.1 ∈ HyperAdd.hadd (a.1 * b.1) (m * b.1) :=
              NonUnitalKrasnerHyperring.hadd_mul a.1 m b.1 ▸ ⟨u, hu, rfl⟩
            rwa [hmb, Polygroup.hadd_zero, Set.mem_singleton_iff] at hmem
          have hum : u * m = m := by
            have hmem : u * m ∈ HyperAdd.hadd (a.1 * m) (m * m) :=
              NonUnitalKrasnerHyperring.hadd_mul a.1 m m ▸ ⟨u, hu, rfl⟩
            rwa [mul_comm a.1 m, hma, hm, Polygroup.zero_hadd, Set.mem_singleton_iff] at hmem
          have huv : u * v ∈ HyperAdd.hadd (a.1 * b.1) m := by
            have hmem : u * v ∈ HyperAdd.hadd (u * b.1) (u * m) :=
              NonUnitalKrasnerHyperring.mul_hadd u b.1 m ▸ ⟨v, hv, rfl⟩
            rwa [hub, hum] at hmem
          have huvM : u * v ∈ M := M.hadd_subset hab hmM huv
          have huv_not : u * v ∉ reductionSet (ϕ M) := by
            intro hmem
            have h3 : u * v ∈ M ^ 3 := (hϕ M) hmem
            rw [← h2eq3, hspan] at h3
            have he0 : e * (u * v) = 0 := mul_left_eq_zero_of_mem_span (mul_comm e m ▸ hme) h3
            have he_uv : e * (u * v) ∈ HyperAdd.hadd (e * (a.1 * b.1)) (e * m) :=
              NonUnitalKrasnerHyperring.mul_hadd e (a.1 * b.1) m ▸ ⟨u * v, huv, rfl⟩
            rw [← mul_assoc, hea, mul_comm e m, hme, Polygroup.hadd_zero, Set.mem_singleton_iff,
              he0] at he_uv
            exact hne_coe he_uv.symm
          rcases hMϕ.2 u v huvM huv_not with huM | hvM
          · exact .inl (M.hadd_subset huM (M.neg_mem hmM) (Polygroup.mem_hadd_rev hu).1)
          · exact .inr (M.hadd_subset hvM (M.neg_mem hmM) (Polygroup.mem_hadd_rev hv).1)
      · intro a haM
        refine ⟨⟨e * a, Hyperideal.mem_span_singleton_iff.mpr ⟨a, mul_comm a e⟩⟩,
          M.mul_left_mem e haM, m * a, ?_, ?_⟩
        · have hm2 : m ∈ M ^ 2 := hspan ▸ Hyperideal.subset_span (Set.mem_singleton m)
          exact (M ^ 2).mul_right_mem a hm2
        · have hmem : 1 * a ∈ (· * a) '' HyperAdd.hadd e m := ⟨1, h1em, rfl⟩
          rw [NonUnitalKrasnerHyperring.hadd_mul, one_mul] at hmem
          exact hmem
      · intro hsub
        have hm_hadd : m ∈ HyperAdd.hadd 1 (-e) := by
          have hrev := (Polygroup.mem_hadd_rev h1em).2
          rwa [AddCanonicalHypergroup.hadd_comm (-e) 1] at hrev
        have hem : e * m = 0 := (mul_comm e m).trans hme
        refine ⟨CommKrasnerHyperring.peirceEquiv hee hm_hadd hem hsub, fun x ↦ ?_⟩
        exact CommKrasnerHyperring.peirceEquiv_apply hee hm_hadd hem hsub x

/-- Product classification of `ϕ`-prime hyperideals in `R₁ × R₂`: under `φᵢ(Nᵢ) ⊆ Nᵢ`,
`N ≠ ⊤` is `(φ₁ × φ₂)`-prime if and only if either `N = N₁ × N₂` with `φᵢ(Nᵢ) = Nᵢ`, or
`N = N₁ × R₂` with `N₁` `φ₁`-prime (and prime if `φ₂(R₂) ≠ R₂`), or symmetrically
`N = R₁ × N₂`. -/
theorem isPhiPrime_prod_iff {R₁ R₂ : Type*} [CommKrasnerHyperring R₁] [CommKrasnerHyperring R₂]
    (φ₁ : Hyperideal R₁ → Option (Hyperideal R₁))
    (φ₂ : Hyperideal R₂ → Option (Hyperideal R₂))
    (N : Hyperideal (KrasnerProd R₁ R₂)) (hN : N ≠ ⊤)
    (hφ₁ : leReductionVal (φ₁ (Hyperideal.prodFst N)) (some (Hyperideal.prodFst N)))
    (hφ₂ : leReductionVal (φ₂ (Hyperideal.prodSnd N)) (some (Hyperideal.prodSnd N))) :
    IsPhiPrime (prodReduction φ₁ φ₂) N ↔
      (∃ (N₁ : Hyperideal R₁) (N₂ : Hyperideal R₂), N₁ ≠ ⊤ ∧ N₂ ≠ ⊤ ∧
        reductionSet (φ₁ N₁) = (N₁ : Set R₁) ∧ reductionSet (φ₂ N₂) = (N₂ : Set R₂) ∧
        N = Hyperideal.prod N₁ N₂) ∨
      (∃ N₁ : Hyperideal R₁, IsPhiPrime φ₁ N₁ ∧
        (reductionSet (φ₂ ⊤) ≠ (⊤ : Set R₂) → N₁.IsPrime) ∧ N = Hyperideal.prod N₁ ⊤) ∨
      (∃ N₂ : Hyperideal R₂, IsPhiPrime φ₂ N₂ ∧
        (reductionSet (φ₁ ⊤) ≠ (⊤ : Set R₁) → N₂.IsPrime) ∧ N = Hyperideal.prod ⊤ N₂) := by
  constructor
  · intro hphi
    set N₁ := Hyperideal.prodFst N
    set N₂ := Hyperideal.prodSnd N
    have hNeq : N = Hyperideal.prod N₁ N₂ := Hyperideal.eq_prod N
    by_cases h1 : N₁ = ⊤
    · by_cases h2 : N₂ = ⊤
      · exfalso
        apply hN
        rw [hNeq, h1, h2, Hyperideal.prod_top_top]
      · right; right
        refine ⟨N₂, ⟨h2, fun a b hab hnot ↦ ?_⟩, ?_, by rw [hNeq, h1]⟩
        · have hmem : (⟨0, a⟩ : KrasnerProd R₁ R₂) * ⟨0, b⟩ ∈ N := by
            rw [hNeq, Hyperideal.mem_prod_iff]
            exact ⟨by simp, hab⟩
          have hnot_prod :
              (⟨0, a⟩ : KrasnerProd R₁ R₂) * ⟨0, b⟩ ∉
                reductionSet (prodReduction φ₁ φ₂ N) := by
            rw [mem_reductionSet_prodReduction]
            exact fun ⟨_, h⟩ ↦ hnot h
          rcases hphi.2 ⟨0, a⟩ ⟨0, b⟩ hmem hnot_prod with ha | hb
          · rw [hNeq, Hyperideal.mem_prod_iff] at ha
            exact .inl ha.2
          · rw [hNeq, Hyperideal.mem_prod_iff] at hb
            exact .inr hb.2
        · intro hne
          rw [Hyperideal.isPrime_iff_mem]
          refine ⟨h2, fun a b hab ↦ ?_⟩
          have hex : ∃ m : R₁, m ∉ reductionSet (φ₁ ⊤) := by
            by_contra hall
            push Not at hall
            exact hne (Set.eq_univ_iff_forall.mpr hall)
          obtain ⟨m, hm⟩ := hex
          have hmem : (⟨1, a⟩ : KrasnerProd R₁ R₂) * ⟨m, b⟩ ∈ N := by
            rw [hNeq, h1, Hyperideal.mem_prod_iff]
            exact ⟨trivial, hab⟩
          have hnot_prod :
              (⟨1, a⟩ : KrasnerProd R₁ R₂) * ⟨m, b⟩ ∉
                reductionSet (prodReduction φ₁ φ₂ N) := by
            rw [mem_reductionSet_prodReduction, KrasnerProd.fst_mul, one_mul]
            change ¬ (m ∈ reductionSet (φ₁ N₁) ∧ _)
            rw [h1]
            exact fun ⟨hm', _⟩ ↦ hm hm'
          rcases hphi.2 ⟨1, a⟩ ⟨m, b⟩ hmem hnot_prod with ha | hb
          · rw [hNeq, Hyperideal.mem_prod_iff] at ha
            exact .inl ha.2
          · rw [hNeq, Hyperideal.mem_prod_iff] at hb
            exact .inr hb.2
    · by_cases h2 : N₂ = ⊤
      · right; left
        refine ⟨N₁, ⟨h1, fun a b hab hnot ↦ ?_⟩, ?_, by rw [hNeq, h2]⟩
        · have hmem : (⟨a, 0⟩ : KrasnerProd R₁ R₂) * ⟨b, 0⟩ ∈ N := by
            rw [hNeq, Hyperideal.mem_prod_iff]
            exact ⟨hab, by simp⟩
          have hnot_prod :
              (⟨a, 0⟩ : KrasnerProd R₁ R₂) * ⟨b, 0⟩ ∉
                reductionSet (prodReduction φ₁ φ₂ N) := by
            rw [mem_reductionSet_prodReduction]
            exact fun ⟨h, _⟩ ↦ hnot h
          rcases hphi.2 ⟨a, 0⟩ ⟨b, 0⟩ hmem hnot_prod with ha | hb
          · rw [hNeq, Hyperideal.mem_prod_iff] at ha
            exact .inl ha.1
          · rw [hNeq, Hyperideal.mem_prod_iff] at hb
            exact .inr hb.1
        · intro hne
          rw [Hyperideal.isPrime_iff_mem]
          refine ⟨h1, fun a b hab ↦ ?_⟩
          have hex : ∃ m : R₂, m ∉ reductionSet (φ₂ ⊤) := by
            by_contra hall
            push Not at hall
            exact hne (Set.eq_univ_iff_forall.mpr hall)
          obtain ⟨m, hm⟩ := hex
          have hmem : (⟨a, 1⟩ : KrasnerProd R₁ R₂) * ⟨b, m⟩ ∈ N := by
            rw [hNeq, h2, Hyperideal.mem_prod_iff]
            exact ⟨hab, trivial⟩
          have hnot_prod :
              (⟨a, 1⟩ : KrasnerProd R₁ R₂) * ⟨b, m⟩ ∉
                reductionSet (prodReduction φ₁ φ₂ N) := by
            rw [mem_reductionSet_prodReduction, KrasnerProd.snd_mul, one_mul]
            change ¬ (_ ∧ m ∈ reductionSet (φ₂ N₂))
            rw [h2]
            exact fun ⟨_, hm'⟩ ↦ hm hm'
          rcases hphi.2 ⟨a, 1⟩ ⟨b, m⟩ hmem hnot_prod with ha | hb
          · rw [hNeq, Hyperideal.mem_prod_iff] at ha
            exact .inl ha.1
          · rw [hNeq, Hyperideal.mem_prod_iff] at hb
            exact .inr hb.1
      · left
        have heq₁ : reductionSet (φ₁ N₁) = (N₁ : Set R₁) := by
          refine Set.Subset.antisymm hφ₁ fun b₁ hb₁ ↦ ?_
          by_contra hnot₁
          have hex₂ : ∃ b₂ : R₂, b₂ ∉ N₂ := by
            by_contra hall
            push Not at hall
            exact h2 (SetLike.ext fun y ↦ ⟨fun _ ↦ trivial, fun _ ↦ hall y⟩)
          obtain ⟨b₂, hb₂⟩ := hex₂
          have hmem : (⟨1, 0⟩ : KrasnerProd R₁ R₂) * ⟨b₁, b₂⟩ ∈ N := by
            rw [hNeq, Hyperideal.mem_prod_iff]
            exact ⟨by rw [KrasnerProd.fst_mul, one_mul]; exact hb₁, by simp⟩
          have hnot_prod :
              (⟨1, 0⟩ : KrasnerProd R₁ R₂) * ⟨b₁, b₂⟩ ∉
                reductionSet (prodReduction φ₁ φ₂ N) := by
            rw [mem_reductionSet_prodReduction, KrasnerProd.fst_mul, one_mul]
            exact fun ⟨h, _⟩ ↦ hnot₁ h
          rcases hphi.2 ⟨1, 0⟩ ⟨b₁, b₂⟩ hmem hnot_prod with h10 | h12
          · rw [hNeq, Hyperideal.mem_prod_iff] at h10
            exact h1 (Hyperideal.eq_top_iff_one_mem.mpr h10.1)
          · rw [hNeq, Hyperideal.mem_prod_iff] at h12
            exact hb₂ h12.2
        have heq₂ : reductionSet (φ₂ N₂) = (N₂ : Set R₂) := by
          refine Set.Subset.antisymm hφ₂ fun b₂ hb₂ ↦ ?_
          by_contra hnot₂
          have hex₁ : ∃ b₁ : R₁, b₁ ∉ N₁ := by
            by_contra hall
            push Not at hall
            exact h1 (SetLike.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ hall x⟩)
          obtain ⟨b₁, hb₁⟩ := hex₁
          have hmem : (⟨0, 1⟩ : KrasnerProd R₁ R₂) * ⟨b₁, b₂⟩ ∈ N := by
            rw [hNeq, Hyperideal.mem_prod_iff]
            exact ⟨by simp, by rw [KrasnerProd.snd_mul, one_mul]; exact hb₂⟩
          have hnot_prod :
              (⟨0, 1⟩ : KrasnerProd R₁ R₂) * ⟨b₁, b₂⟩ ∉
                reductionSet (prodReduction φ₁ φ₂ N) := by
            rw [mem_reductionSet_prodReduction, KrasnerProd.snd_mul, one_mul]
            exact fun ⟨_, h⟩ ↦ hnot₂ h
          rcases hphi.2 ⟨0, 1⟩ ⟨b₁, b₂⟩ hmem hnot_prod with h01 | h12
          · rw [hNeq, Hyperideal.mem_prod_iff] at h01
            exact h2 (Hyperideal.eq_top_iff_one_mem.mpr h01.2)
          · rw [hNeq, Hyperideal.mem_prod_iff] at h12
            exact hb₁ h12.1
        exact ⟨N₁, N₂, h1, h2, heq₁, heq₂, hNeq⟩
  · rintro (⟨N₁, N₂, h1, h2, heq₁, heq₂, rfl⟩ |
        ⟨N₁, hN₁, hprime, rfl⟩ | ⟨N₂, hN₂, hprime, rfl⟩)
    · refine ⟨hN, fun a b hab hnot ↦ ?_⟩
      exfalso
      apply hnot
      rw [mem_reductionSet_prodReduction, Hyperideal.prodFst_prod, Hyperideal.prodSnd_prod,
        heq₁, heq₂]
      exact hab
    · refine ⟨hN, fun a b hab hnot ↦ ?_⟩
      rw [mem_reductionSet_prodReduction, Hyperideal.prodFst_prod, Hyperideal.prodSnd_prod] at hnot
      by_cases htop₂ : reductionSet (φ₂ ⊤) = (⊤ : Set R₂)
      · have hnot₁ : a.fst * b.fst ∉ reductionSet (φ₁ N₁) := fun h ↦
          hnot ⟨h, htop₂.symm ▸ Set.mem_univ _⟩
        exact (hN₁.2 a.fst b.fst hab.1 hnot₁).imp
          (fun ha ↦ ⟨ha, trivial⟩) (fun hb ↦ ⟨hb, trivial⟩)
      · have hP := (Hyperideal.isPrime_iff_mem.mp (hprime htop₂)).2 a.fst b.fst hab.1
        exact hP.imp (fun ha ↦ ⟨ha, trivial⟩) (fun hb ↦ ⟨hb, trivial⟩)
    · refine ⟨hN, fun a b hab hnot ↦ ?_⟩
      rw [mem_reductionSet_prodReduction, Hyperideal.prodFst_prod, Hyperideal.prodSnd_prod] at hnot
      by_cases htop₁ : reductionSet (φ₁ ⊤) = (⊤ : Set R₁)
      · have hnot₂ : a.snd * b.snd ∉ reductionSet (φ₂ N₂) := fun h ↦
          hnot ⟨htop₁.symm ▸ Set.mem_univ _, h⟩
        exact (hN₂.2 a.snd b.snd hab.2 hnot₂).imp
          (fun ha ↦ ⟨trivial, ha⟩) (fun hb ↦ ⟨trivial, hb⟩)
      · have hP := (Hyperideal.isPrime_iff_mem.mp (hprime htop₁)).2 a.snd b.snd hab.2
        exact hP.imp (fun ha ↦ ⟨trivial, ha⟩) (fun hb ↦ ⟨trivial, hb⟩)

end ProductAndDecomposition

end Papers.arxiv_2111_02501

end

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

import Mathlib.Tactic.TFAE

/-!
# $\phi$-Primary Hyperideals in Commutative Krasner Hyperrings

This module formalizes the structural theory of $\phi$-primary hyperideals in commutative unital
Krasner hyperrings from `arXiv:2111.02501v2`:

1. **Reduction monotonicity and power-$w$-primary hierarchy (`isPhiPrimary_of_le`,
   `isWeaklyPrimary_of_isPrimary`, `isOmegaPrimary_of_isWeaklyPrimary`,
   `isNAlmostPrimary_of_isOmegaPrimary`, `isNAlmostPrimary_of_succ`,
   `isAlmostPrimary_of_isNAlmostPrimary`, `isOmegaPrimary_iff_forall_isNAlmostPrimary`)**:
   monotonicity of `IsPhiPrimary` under pointwise reduction inclusion and the full implication
   chain from primary through weakly primary, $w$-primary, and $n$-almost primary to almost
   primary hyperideals.
2. **Square-inclusion primary criterion (`pow_two_le_of_isPhiPrimary_of_not_isPrimary`,
   `isPrimary_of_isPhiPrimary_of_not_pow_two_le`,
   `isOmegaPrimary_of_isPhiPrimary_of_le_phiThree`)**: every non-primary $\phi$-primary
   hyperideal $T$ satisfies $T^2 \subseteq \phi(T)$, and any $\phi$-primary hyperideal with
   $\phi \le \phi_3$ is $w$-primary.
3. **Elementwise and hyperideal characterizations (`isPhiPrimary_iff_hyperideal_mul`,
   `isPhiPrimary_tfae`)**: four-way equivalence via element colons $(N : a)$ outside $\sqrt{N}$
   (assuming $\phi(N) \subseteq N$) and unconditional equivalence via hyperideal products
   $K \cdot L \subseteq N$ with $K \cdot L \nsubseteq \phi(N)$.
4. **Quotients and localizations (`isPhiPrimary_quotient`, `isPhiPrimary_localize`)**:
   preservation of $\phi$-primarity under quotient projections $R \to R \⧸ M$ ($M \subseteq T$)
   and localizations $S^{-1}R$ ($T \cap S = \emptyset$, $\phi(T)_S \subseteq \phi_S(T_S)$).
5. **Product decomposition and classification (`isPhiPrimary_prod_top`, `fg_isPhiPrimary_decomp`,
   `isPhiPrimary_prod_iff`)**: stability of $N \times Y$ for weakly primary $N$, idempotent
   splitting of finitely generated $\phi$-primary hyperideals ($\phi \le \phi_3$), and full
   three-branch classification of $(\varphi_1 \times \varphi_2)$-primary hyperideals in
   $R_1 \times R_2$.

## Main declarations
- `isPhiPrimary_of_le`, `isWeaklyPrimary_of_isPrimary`, `isOmegaPrimary_of_isWeaklyPrimary`,
  `isNAlmostPrimary_of_isOmegaPrimary`, `isNAlmostPrimary_of_succ`,
  `isAlmostPrimary_of_isNAlmostPrimary`, `isOmegaPrimary_iff_forall_isNAlmostPrimary`:
  monotonicity and primary specialization hierarchy.
- `pow_two_le_of_isPhiPrimary_of_not_isPrimary`, `isPrimary_of_isPhiPrimary_of_not_pow_two_le`,
  `isOmegaPrimary_of_isPhiPrimary_of_le_phiThree`: square-inclusion criterion and $\phi \le \phi_3$
  collapse to $w$-primary.
- `isPhiPrimary_iff_hyperideal_mul`, `isPhiPrimary_tfae`: hyperideal-product and colon
  characterizations of $\phi$-primary hyperideals.
- `isPhiPrimary_quotient`, `isPhiPrimary_localize`: quotient and localization transfer.
- `isPhiPrimary_prod_top`, `fg_isPhiPrimary_decomp`, `isPhiPrimary_prod_iff`: product
  transfer, finitely generated idempotent decomposition, and product hyperideal classification.

## Source correspondence
- Compiled source: `main.tex` (`arXiv:2111.02501v2`), Section 3:
  - Proposition (lines 578–592): `isPhiPrimary_of_le` through
    `isOmegaPrimary_iff_forall_isNAlmostPrimary`.
  - Square-inclusion theorem (lines 627–633): `pow_two_le_of_isPhiPrimary_of_not_isPrimary`,
    `isPrimary_of_isPhiPrimary_of_not_pow_two_le`.
  - $\phi \le \phi_3$ corollary (lines 665–668): `isOmegaPrimary_of_isPhiPrimary_of_le_phiThree`.
  - Characterization theorem (lines 676–689): `isPhiPrimary_iff_hyperideal_mul`,
    `isPhiPrimary_tfae`.
  - Quotient and localization proposition (lines 729–739): `isPhiPrimary_quotient`,
    `isPhiPrimary_localize`.
  - Product and finitely generated idempotent decomposition theorem (lines 769–780):
    `isPhiPrimary_prod_top`, `fg_isPhiPrimary_decomp`.
  - Product classification proposition (lines 824–841): `isPhiPrimary_prod_iff`.

## Formalization notes
In the compiled source, the four-way characterization theorem requires $\phi(N) \subseteq N$ for
the reverse inclusion $(N : a) \supseteq N \cup (\phi(N) : a)$, the product decomposition theorem
assumes single-valued hyperaddition to identify $R$ isomorphically with $X \times Y$, and the
product classification proposition requires $\varphi_i(N_i) \subseteq N_i$ on the factors. All
hypotheses are made explicit in the corresponding signatures below.
-/

@[expose] public section

namespace Papers.arxiv_2111_02501

/-! ### Private Helpers -/

private lemma isPhiPrimary_of_le_at {R : Type*} [CommKrasnerHyperring R]
    {σ₁ σ₂ : Hyperideal R → Option (Hyperideal R)} {N : Hyperideal R}
    (hσ : leReductionVal (σ₁ N) (σ₂ N)) (hN : IsPhiPrimary σ₁ N) : IsPhiPrimary σ₂ N :=
  ⟨hN.1, fun a b hab hnot ↦ hN.2 a b hab fun hmem ↦ hnot (hσ hmem)⟩

private lemma exists_mul_not_mem_of_not_le {R : Type*} [CommKrasnerHyperring R]
    {K L : Hyperideal R} {o : Option (Hyperideal R)}
    (hnot : ¬ leReductionVal (some (K * L)) o) :
    ∃ x ∈ K, ∃ y ∈ L, x * y ∉ reductionSet o := by
  cases o with
  | none =>
    exact ⟨0, K.zero_mem, 0, L.zero_mem, id⟩
  | some I =>
    by_contra hall
    push Not at hall
    exact hnot (Hyperideal.mul_le.mpr hall)

private lemma mkQ_pow {R : Type*} [CommKrasnerHyperring R] (M : Hyperideal R)
    (y : R) (k : ℕ) : Hyperideal.mkQ M (y ^ k) = (Hyperideal.mkQ M y) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [_root_.pow_succ, (Hyperideal.mkQ M).map_mul, ih, ← _root_.pow_succ]

private lemma coe_pow_succ_idempotentSpan {R : Type*} [CommKrasnerHyperring R]
    {e : R} (he : e * e = e) (b : Hyperideal.span ({e} : Set R)) (k : ℕ) :
    let _ := CommKrasnerHyperring.idempotentSpanHyperring he
    ((b ^ (k + 1) : Hyperideal.span ({e} : Set R)) : R) = b.1 ^ (k + 1) := by
  dsimp only
  let _ := CommKrasnerHyperring.idempotentSpanHyperring he
  induction k with
  | zero =>
    change e * b.1 = b.1 ^ 1
    rw [pow_one]
    rcases Hyperideal.mem_span_singleton_iff.mp b.2 with ⟨r, hr⟩
    rw [← hr, mul_comm e (r * e), mul_assoc, he]
  | succ k ih =>
    change ((b ^ (k + 1) * b : Hyperideal.span ({e} : Set R)) : R) = b.1 ^ (k + 2)
    rw [Hyperideal.coe_mul, ih, ← _root_.pow_succ]

private def prodSwapEquiv (A B : Type*) [HyperAdd A] [Zero A] [Mul A]
    [HyperAdd B] [Zero B] [Mul B] :
    KrasnerEquiv (KrasnerProd A B) (KrasnerProd B A) where
  toFun p := ⟨p.snd, p.fst⟩
  invFun p := ⟨p.snd, p.fst⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_zero' := rfl
  image_hadd' x y := by
    ext p
    simp only [Set.mem_image, KrasnerProd.mem_hadd_iff]
    constructor
    · rintro ⟨q, ⟨hq1, hq2⟩, hqp⟩
      subst hqp
      exact ⟨hq2, hq1⟩
    · rintro ⟨hp1, hp2⟩
      exact ⟨⟨p.snd, p.fst⟩, ⟨hp2, hp1⟩, rfl⟩
  map_mul' _ _ := rfl

/-! ### Monotonicity and the $w$-Primary Hierarchy -/

section MonotonicityAndHierarchy

/-- If `LeReduction σ₁ σ₂` and `N` is `σ₁`-primary, then `N` is `σ₂`-primary. -/
theorem isPhiPrimary_of_le {R : Type*} [CommKrasnerHyperring R]
    {σ₁ σ₂ : Hyperideal R → Option (Hyperideal R)} {N : Hyperideal R}
    (hσ : LeReduction σ₁ σ₂) (hN : IsPhiPrimary σ₁ N) : IsPhiPrimary σ₂ N :=
  isPhiPrimary_of_le_at (hσ N) hN

/-- Every primary hyperideal is weakly primary. -/
theorem isWeaklyPrimary_of_isPrimary {R : Type*} [CommKrasnerHyperring R]
    {N : Hyperideal R} (h : N.IsPrimary) : IsWeaklyPrimary N :=
  isPhiPrimary_of_le (phiEmpty_le_phiZero R) ((isPrimary_iff_isPhiPrimary_phiEmpty N).mp h)

/-- Every weakly primary hyperideal is `w`-primary. -/
theorem isOmegaPrimary_of_isWeaklyPrimary {R : Type*} [CommKrasnerHyperring R]
    {N : Hyperideal R} (h : IsWeaklyPrimary N) : IsOmegaPrimary N :=
  isPhiPrimary_of_le (phiZero_le_phiOmega R) h

/-- Every `w`-primary hyperideal is `n`-almost primary for any `1 ≤ n`. -/
theorem isNAlmostPrimary_of_isOmegaPrimary {R : Type*} [CommKrasnerHyperring R]
    {N : Hyperideal R} (h : IsOmegaPrimary N) (n : ℕ) (hn : 1 ≤ n) :
    IsNAlmostPrimary n hn N :=
  isPhiPrimary_of_le (phiOmega_le_phiPow R n hn) h

/-- Every `(n + 1)`-almost primary hyperideal (`1 ≤ n`) is `n`-almost primary. -/
theorem isNAlmostPrimary_of_succ {R : Type*} [CommKrasnerHyperring R]
    {N : Hyperideal R} {n : ℕ} (hn : 1 ≤ n)
    (h : IsNAlmostPrimary (n + 1) (Nat.le_succ_of_le hn) N) :
    IsNAlmostPrimary n hn N :=
  isPhiPrimary_of_le (phiPow_succ_le_phiPow R n hn) h

/-- Every `n`-almost primary hyperideal (`2 ≤ n`) is almost primary. -/
theorem isAlmostPrimary_of_isNAlmostPrimary {R : Type*} [CommKrasnerHyperring R]
    {N : Hyperideal R} {n : ℕ} (hn : 2 ≤ n)
    (h : IsNAlmostPrimary n (le_trans (by decide) hn) N) : IsAlmostPrimary N :=
  isPhiPrimary_of_le (phiPow_le_phiTwo R hn) h

/-- A hyperideal `N` is `w`-primary if and only if it is `n`-almost primary for every `n ≥ 2`. -/
theorem isOmegaPrimary_iff_forall_isNAlmostPrimary {R : Type*} [CommKrasnerHyperring R]
    (N : Hyperideal R) :
    IsOmegaPrimary N ↔
      ∀ n : ℕ, (hn : 2 ≤ n) → IsNAlmostPrimary n (le_trans (by decide) hn) N := by
  refine ⟨fun h n hn ↦ isNAlmostPrimary_of_isOmegaPrimary h n (le_trans (by decide) hn),
    fun h ↦ ⟨(h 2 le_rfl).1, fun a b hab hnot ↦ ?_⟩⟩
  rw [phiOmega_apply, reductionSet_some, SetLike.mem_coe, Hyperideal.mem_iInf] at hnot
  push Not at hnot
  obtain ⟨k, hk⟩ := hnot
  have hnot2 : a * b ∉ reductionSet
      (phiPow R (k + 2) (le_trans (by decide) (Nat.le_add_left 2 k)) N) := by
    rw [phiPow_apply, reductionSet_some, SetLike.mem_coe]
    exact fun hmem ↦ hk (Hyperideal.pow_le_pow_of_le_left (Nat.le_succ (k + 1)) N hmem)
  exact (h (k + 2) (Nat.le_add_left 2 k)).2 a b hab hnot2

end MonotonicityAndHierarchy

/-! ### Square-Inclusion Primary Criterion and $\phi \le \phi_3$ Collapse -/

section SquareCriterion

/-- If `T` is `ϕ`-primary and `T^2 ⊈ ϕ(T)`, then `T` is primary. -/
theorem isPrimary_of_isPhiPrimary_of_not_pow_two_le {R : Type*} [CommKrasnerHyperring R]
    {ϕ : Hyperideal R → Option (Hyperideal R)} {T : Hyperideal R}
    (hT : IsPhiPrimary ϕ T) (hnot : ¬ leReductionVal (some (T ^ 2)) (ϕ T)) : T.IsPrimary := by
  refine ⟨hT.1, fun x y hxy ↦ ?_⟩
  by_cases hxy_red : x * y ∈ reductionSet (ϕ T)
  · cases hϕ : ϕ T with
    | none =>
      rw [hϕ] at hxy_red
      exact False.elim hxy_red
    | some I =>
      rw [hϕ, reductionSet_some, SetLike.mem_coe] at hxy_red
      by_cases hxT : ∃ p₀ ∈ T, x * p₀ ∉ I
      · obtain ⟨p₀, hp₀, hxp₀⟩ := hxT
        obtain ⟨z, hz⟩ := Polygroup.hadd_nonempty y p₀
        have hxz_mem : x * z ∈ HyperAdd.hadd (x * y) (x * p₀) :=
          NonUnitalKrasnerHyperring.mul_hadd x y p₀ ▸ ⟨z, hz, rfl⟩
        have hxzT : x * z ∈ T := T.hadd_subset hxy (T.mul_left_mem x hp₀) hxz_mem
        have hxzI : x * z ∉ I := fun hmem ↦ hxp₀ <|
          I.hadd_subset (I.neg_mem hxy_red) hmem (Polygroup.mem_hadd_rev hxz_mem).2
        have hxz_red : x * z ∉ reductionSet (ϕ T) := by
          rwa [hϕ, reductionSet_some, SetLike.mem_coe]
        rcases hT.2 x z hxzT hxz_red with hx | ⟨k, hzk⟩
        · exact .inl hx
        · right
          refine ⟨k + 1, ?_⟩
          have hyz : y ∈ HyperAdd.hadd z (-p₀) := (Polygroup.mem_hadd_rev hz).1
          have hnp₀ : (-p₀) ^ 1 ∈ T := by simpa using T.neg_mem hp₀
          exact Hyperideal.hadd_pow_add_mem hzk hnp₀ hyz
      · push Not at hxT
        by_cases hyT : ∃ q₀ ∈ T, q₀ * y ∉ I
        · obtain ⟨q₀, hq₀, hq₀y⟩ := hyT
          obtain ⟨w, hw⟩ := Polygroup.hadd_nonempty x q₀
          have hwy_mem : w * y ∈ HyperAdd.hadd (x * y) (q₀ * y) :=
            NonUnitalKrasnerHyperring.hadd_mul x q₀ y ▸ ⟨w, hw, rfl⟩
          have hwyT : w * y ∈ T := T.hadd_subset hxy (T.mul_right_mem y hq₀) hwy_mem
          have hwyI : w * y ∉ I := fun hmem ↦ hq₀y <|
            I.hadd_subset (I.neg_mem hxy_red) hmem (Polygroup.mem_hadd_rev hwy_mem).2
          have hwy_red : w * y ∉ reductionSet (ϕ T) := by
            rwa [hϕ, reductionSet_some, SetLike.mem_coe]
          rcases hT.2 w y hwyT hwy_red with hwT | ⟨k, hyk⟩
          · left
            exact T.hadd_subset hwT (T.neg_mem hq₀) (Polygroup.mem_hadd_rev hw).1
          · exact .inr ⟨k, hyk⟩
        · push Not at hyT
          rw [sq] at hnot
          obtain ⟨p₁, hp₁, q₁, hq₁, hpq⟩ := exists_mul_not_mem_of_not_le hnot
          rw [hϕ, reductionSet_some, SetLike.mem_coe] at hpq
          obtain ⟨u, hu⟩ := Polygroup.hadd_nonempty x p₁
          obtain ⟨v, hv⟩ := Polygroup.hadd_nonempty y q₁
          have huv_mem : u * v ∈ HyperAdd.hadd (u * y) (u * q₁) :=
            NonUnitalKrasnerHyperring.mul_hadd u y q₁ ▸ ⟨v, hv, rfl⟩
          have huy_mem : u * y ∈ HyperAdd.hadd (x * y) (p₁ * y) :=
            NonUnitalKrasnerHyperring.hadd_mul x p₁ y ▸ ⟨u, hu, rfl⟩
          have huq_mem : u * q₁ ∈ HyperAdd.hadd (x * q₁) (p₁ * q₁) :=
            NonUnitalKrasnerHyperring.hadd_mul x p₁ q₁ ▸ ⟨u, hu, rfl⟩
          have huyT : u * y ∈ T := T.hadd_subset hxy (T.mul_right_mem y hp₁) huy_mem
          have huvT : u * v ∈ T := T.hadd_subset huyT (T.mul_left_mem u hq₁) huv_mem
          have huyI : u * y ∈ I := I.hadd_subset hxy_red (hyT p₁ hp₁) huy_mem
          have huqI : u * q₁ ∉ I := fun hmem ↦ hpq <|
            I.hadd_subset (I.neg_mem (hxT q₁ hq₁)) hmem (Polygroup.mem_hadd_rev huq_mem).2
          have huvI : u * v ∉ I := fun hmem ↦ huqI <|
            I.hadd_subset (I.neg_mem huyI) hmem (Polygroup.mem_hadd_rev huv_mem).2
          have huv_red : u * v ∉ reductionSet (ϕ T) := by
            rwa [hϕ, reductionSet_some, SetLike.mem_coe]
          rcases hT.2 u v huvT huv_red with huT | ⟨m, hvm⟩
          · left
            exact T.hadd_subset huT (T.neg_mem hp₁) (Polygroup.mem_hadd_rev hu).1
          · right
            refine ⟨m + 1, ?_⟩
            have hyv : y ∈ HyperAdd.hadd v (-q₁) := (Polygroup.mem_hadd_rev hv).1
            have hnq₁ : (-q₁) ^ 1 ∈ T := by simpa using T.neg_mem hq₁
            exact Hyperideal.hadd_pow_add_mem hvm hnq₁ hyv
  · rcases hT.2 x y hxy hxy_red with hx | ⟨k, hyk⟩
    · exact .inl hx
    · exact .inr ⟨k, hyk⟩

/-- If `T` is `ϕ`-primary and not primary, then `T^2 ⊆ ϕ(T)`. -/
theorem pow_two_le_of_isPhiPrimary_of_not_isPrimary {R : Type*} [CommKrasnerHyperring R]
    {ϕ : Hyperideal R → Option (Hyperideal R)} {T : Hyperideal R}
    (hT : IsPhiPrimary ϕ T) (hnot : ¬ T.IsPrimary) : leReductionVal (some (T ^ 2)) (ϕ T) := by
  by_contra hle
  exact hnot (isPrimary_of_isPhiPrimary_of_not_pow_two_le hT hle)

/-- Every `ϕ`-primary hyperideal `T` with `ϕ ≤ ϕ_3` is `w`-primary. -/
theorem isOmegaPrimary_of_isPhiPrimary_of_le_phiThree {R : Type*} [CommKrasnerHyperring R]
    {ϕ : Hyperideal R → Option (Hyperideal R)} {T : Hyperideal R}
    (hT : IsPhiPrimary ϕ T) (hϕ : LeReduction ϕ (phiPow R 3 (by decide))) :
    IsOmegaPrimary T := by
  by_cases hprim : T.IsPrimary
  · exact isOmegaPrimary_of_isWeaklyPrimary (isWeaklyPrimary_of_isPrimary hprim)
  · have h2ϕ : leReductionVal (some (T ^ 2)) (ϕ T) :=
      pow_two_le_of_isPhiPrimary_of_not_isPrimary hT hprim
    have h23 : T ^ 2 = T ^ 3 :=
      le_antisymm (leReductionVal_trans h2ϕ (hϕ T)) (Hyperideal.pow_le_pow_of_le_left (by decide) T)
    have hleω : leReductionVal (ϕ T) (phiOmega R T) := by
      refine leReductionVal_trans (hϕ T) (leReductionVal_some_iff.mpr (le_iInf fun k ↦ ?_))
      rcases k with _ | k
      · exact Hyperideal.pow_le_pow_of_le_left (by decide) T
      · exact (Hyperideal.pow_le_pow_of_le_left (by decide) T).trans_eq
          (Hyperideal.pow_eq_of_pow_two_eq_pow_three h23 (Nat.le_add_left 2 k)).symm
    exact isPhiPrimary_of_le_at hleω hT

end SquareCriterion

/-! ### Four-Way Characterization of $\phi$-Primary Hyperideals -/

section Characterizations

/-- A proper hyperideal `N` is `ϕ`-primary if and only if for all hyperideals `K, L` with
`K * L ≤ N` and `K * L ⊈ ϕ(N)`, either `K ≤ N` or `L ≤ √N`. -/
theorem isPhiPrimary_iff_hyperideal_mul {R : Type*} [CommKrasnerHyperring R]
    {ϕ : Hyperideal R → Option (Hyperideal R)} {N : Hyperideal R} (hN : N ≠ ⊤) :
    IsPhiPrimary ϕ N ↔
      ∀ K L : Hyperideal R, K * L ≤ N → ¬ leReductionVal (some (K * L)) (ϕ N) →
        K ≤ N ∨ L ≤ N.radical := by
  constructor
  · intro hP K L hKL hnot
    by_contra hor
    rw [not_or] at hor
    obtain ⟨hKN, hLN⟩ := hor
    have hexK : ∃ a ∈ K, a ∉ N := by
      by_contra hall
      push Not at hall
      exact hKN hall
    have hexL : ∃ b ∈ L, b ∉ N.radical := by
      by_contra hall
      push Not at hall
      exact hLN hall
    obtain ⟨a, haK, haN⟩ := hexK
    obtain ⟨b, hbL, hbN⟩ := hexL
    have hab_not : ∀ {x : R} {y : R}, x ∈ K → x ∉ N → y ∈ L → y ∉ N.radical →
        x * y ∈ reductionSet (ϕ N) := by
      intro x y hxK hxN hyL hyN
      by_contra hmem
      rcases hP.2 x y (hKL (Hyperideal.mul_mem_mul hxK hyL)) hmem with h1 | ⟨k, hk⟩
      · exact hxN h1
      · exact hyN ⟨k, hk⟩
    have hab_red : a * b ∈ reductionSet (ϕ N) := hab_not haK haN hbL hbN
    cases hϕ : ϕ N with
    | none =>
      rw [hϕ] at hab_red
      exact False.elim hab_red
    | some I =>
      rw [hϕ, reductionSet_some, SetLike.mem_coe] at hab_red
      have ha_all : ∀ y ∈ L, a * y ∈ I := by
        intro y hyL
        by_cases hyN : y ∈ N.radical
        · obtain ⟨w, hw⟩ := Polygroup.hadd_nonempty b y
          have hwL : w ∈ L := L.hadd_subset hbL hyL hw
          have hwN : w ∉ N.radical := fun hw_rad ↦
            hbN (N.radical.hadd_subset hw_rad (N.radical.neg_mem hyN) (Polygroup.mem_hadd_rev hw).1)
          have hawI : a * w ∈ I := by
            have := hab_not haK haN hwL hwN
            rwa [hϕ, reductionSet_some, SetLike.mem_coe] at this
          have haw_mem : a * w ∈ HyperAdd.hadd (a * b) (a * y) :=
            NonUnitalKrasnerHyperring.mul_hadd a b y ▸ ⟨w, hw, rfl⟩
          exact I.hadd_subset (I.neg_mem hab_red) hawI (Polygroup.mem_hadd_rev haw_mem).2
        · have := hab_not haK haN hyL hyN
          rwa [hϕ, reductionSet_some, SetLike.mem_coe] at this
      have hb_all : ∀ x ∈ K, x * b ∈ I := by
        intro x hxK
        by_cases hxN : x ∈ N
        · obtain ⟨u, hu⟩ := Polygroup.hadd_nonempty a x
          have huK : u ∈ K := K.hadd_subset haK hxK hu
          have huN : u ∉ N := fun hu_mem ↦
            haN (N.hadd_subset hu_mem (N.neg_mem hxN) (Polygroup.mem_hadd_rev hu).1)
          have hubI : u * b ∈ I := by
            have := hab_not huK huN hbL hbN
            rwa [hϕ, reductionSet_some, SetLike.mem_coe] at this
          have hub_mem : u * b ∈ HyperAdd.hadd (a * b) (x * b) :=
            NonUnitalKrasnerHyperring.hadd_mul a x b ▸ ⟨u, hu, rfl⟩
          exact I.hadd_subset (I.neg_mem hab_red) hubI (Polygroup.mem_hadd_rev hub_mem).2
        · have := hab_not hxK hxN hbL hbN
          rwa [hϕ, reductionSet_some, SetLike.mem_coe] at this
      obtain ⟨x, hxK, y, hyL, hxyI⟩ := exists_mul_not_mem_of_not_le hnot
      rw [hϕ, reductionSet_some, SetLike.mem_coe] at hxyI
      by_cases hxN : x ∈ N <;> by_cases hyN : y ∈ N.radical
      · obtain ⟨u, hu⟩ := Polygroup.hadd_nonempty a x
        obtain ⟨v, hv⟩ := Polygroup.hadd_nonempty b y
        have huK : u ∈ K := K.hadd_subset haK hxK hu
        have hvL : v ∈ L := L.hadd_subset hbL hyL hv
        have huN : u ∉ N := fun h ↦
          haN (N.hadd_subset h (N.neg_mem hxN) (Polygroup.mem_hadd_rev hu).1)
        have hvN : v ∉ N.radical := fun h ↦
          hbN (N.radical.hadd_subset h (N.radical.neg_mem hyN) (Polygroup.mem_hadd_rev hv).1)
        have huvI : u * v ∈ I := by
          have := hab_not huK huN hvL hvN
          rwa [hϕ, reductionSet_some, SetLike.mem_coe] at this
        have hub_mem : u * b ∈ HyperAdd.hadd (a * b) (x * b) :=
          NonUnitalKrasnerHyperring.hadd_mul a x b ▸ ⟨u, hu, rfl⟩
        have hubI : u * b ∈ I := I.hadd_subset hab_red (hb_all x hxK) hub_mem
        have huv_mem : u * v ∈ HyperAdd.hadd (u * b) (u * y) :=
          NonUnitalKrasnerHyperring.mul_hadd u b y ▸ ⟨v, hv, rfl⟩
        have huyI : u * y ∈ I :=
          I.hadd_subset (I.neg_mem hubI) huvI (Polygroup.mem_hadd_rev huv_mem).2
        have huy_mem : u * y ∈ HyperAdd.hadd (a * y) (x * y) :=
          NonUnitalKrasnerHyperring.hadd_mul a x y ▸ ⟨u, hu, rfl⟩
        exact hxyI
          (I.hadd_subset (I.neg_mem (ha_all y hyL)) huyI (Polygroup.mem_hadd_rev huy_mem).2)
      · obtain ⟨u, hu⟩ := Polygroup.hadd_nonempty a x
        have huK : u ∈ K := K.hadd_subset haK hxK hu
        have huN : u ∉ N := fun h ↦
          haN (N.hadd_subset h (N.neg_mem hxN) (Polygroup.mem_hadd_rev hu).1)
        have huyI : u * y ∈ I := by
          have := hab_not huK huN hyL hyN
          rwa [hϕ, reductionSet_some, SetLike.mem_coe] at this
        have huy_mem : u * y ∈ HyperAdd.hadd (a * y) (x * y) :=
          NonUnitalKrasnerHyperring.hadd_mul a x y ▸ ⟨u, hu, rfl⟩
        exact hxyI
          (I.hadd_subset (I.neg_mem (ha_all y hyL)) huyI (Polygroup.mem_hadd_rev huy_mem).2)
      · obtain ⟨v, hv⟩ := Polygroup.hadd_nonempty b y
        have hvL : v ∈ L := L.hadd_subset hbL hyL hv
        have hvN : v ∉ N.radical := fun h ↦
          hbN (N.radical.hadd_subset h (N.radical.neg_mem hyN) (Polygroup.mem_hadd_rev hv).1)
        have hxvI : x * v ∈ I := by
          have := hab_not hxK hxN hvL hvN
          rwa [hϕ, reductionSet_some, SetLike.mem_coe] at this
        have hxv_mem : x * v ∈ HyperAdd.hadd (x * b) (x * y) :=
          NonUnitalKrasnerHyperring.mul_hadd x b y ▸ ⟨v, hv, rfl⟩
        exact hxyI
          (I.hadd_subset (I.neg_mem (hb_all x hxK)) hxvI (Polygroup.mem_hadd_rev hxv_mem).2)
      · have := hab_not hxK hxN hyL hyN
        rw [hϕ, reductionSet_some, SetLike.mem_coe] at this
        exact hxyI this
  · intro hmul
    refine ⟨hN, fun a b hab hnot ↦ ?_⟩
    have hKL : Hyperideal.span ({a} : Set R) * Hyperideal.span ({b} : Set R) ≤ N := by
      rw [Hyperideal.span_singleton_mul_span_singleton, Hyperideal.span_le,
        Set.singleton_subset_iff]
      exact hab
    have hnot' :
        ¬ leReductionVal (some (Hyperideal.span ({a} : Set R) * Hyperideal.span ({b} : Set R)))
            (ϕ N) := by
      intro hle
      apply hnot
      refine hle ?_
      rw [Hyperideal.span_singleton_mul_span_singleton]
      exact Hyperideal.subset_span (Set.mem_singleton (a * b))
    rcases hmul _ _ hKL hnot' with ha | hb
    · exact .inl (ha (Hyperideal.subset_span (Set.mem_singleton a)))
    · exact .inr (hb (Hyperideal.subset_span (Set.mem_singleton b)))

/-- Four-way equivalence for `ϕ`-primary hyperideals (assuming `ϕ(N) ⊆ N`). -/
theorem isPhiPrimary_tfae {R : Type*} [CommKrasnerHyperring R]
    {ϕ : Hyperideal R → Option (Hyperideal R)} {N : Hyperideal R}
    (hN : N ≠ ⊤) (hϕ : leReductionVal (ϕ N) (some N)) :
    List.TFAE
      [IsPhiPrimary ϕ N,
       ∀ a : R, a ∉ N.radical →
         (N.colonElem a : Set R) = (N : Set R) ∪ colonOptionElem (ϕ N) a,
       ∀ a : R, a ∉ N.radical →
         (N.colonElem a : Set R) = (N : Set R) ∨
           (N.colonElem a : Set R) = colonOptionElem (ϕ N) a,
       ∀ K L : Hyperideal R, K * L ≤ N → ¬ leReductionVal (some (K * L)) (ϕ N) →
         K ≤ N ∨ L ≤ N.radical] := by
  tfae_have 1 → 2 := fun hP a ha ↦ by
    ext b
    simp only [SetLike.mem_coe, Hyperideal.mem_colonElem_iff, Set.mem_union,
      mem_colonOptionElem_iff]
    constructor
    · intro hba
      by_cases hred : b * a ∈ reductionSet (ϕ N)
      · exact .inr hred
      · left
        rcases hP.2 b a hba hred with hb | ⟨k, hk⟩
        · exact hb
        · exact absurd ⟨k, hk⟩ ha
    · rintro (hb | hred)
      · exact N.mul_right_mem a hb
      · exact hϕ hred
  tfae_have 2 → 3 := fun h a ha ↦ by
    have hunion := h a ha
    cases hϕN : ϕ N with
    | none =>
      left
      simpa [hϕN] using hunion
    | some I =>
      rw [hϕN] at hunion
      rw [colonOptionElem_some] at hunion ⊢
      rcases Hyperideal.eq_or_eq_of_eq_union hunion with heq | heq
      · exact .inl (congrArg SetLike.coe heq)
      · exact .inr (congrArg SetLike.coe heq)
  tfae_have 3 → 4 := fun h K L hKL hnot ↦ by
    by_cases hL : L ≤ N.radical
    · exact .inr hL
    · left
      have hexL : ∃ a ∈ L, a ∉ N.radical := by
        by_contra hall
        push Not at hall
        exact hL hall
      obtain ⟨a, haL, haN⟩ := hexL
      have hKa : ∀ k ∈ K, k ∈ N.colonElem a := fun k hk ↦ hKL (Hyperideal.mul_mem_mul hk haL)
      by_cases hsub_a : (K : Set R) ⊆ colonOptionElem (ϕ N) a
      · obtain ⟨k₀, hk₀K, x, hxL, hk₀x⟩ := exists_mul_not_mem_of_not_le hnot
        by_cases hxN : x ∈ N.radical
        · obtain ⟨w, hw⟩ := Polygroup.hadd_nonempty a x
          have hwL : w ∈ L := L.hadd_subset haL hxL hw
          have hwN : w ∉ N.radical := fun hw_rad ↦
            haN (N.radical.hadd_subset hw_rad (N.radical.neg_mem hxN) (Polygroup.mem_hadd_rev hw).1)
          have hKw : ∀ k ∈ K, k ∈ N.colonElem w := fun k hk ↦ hKL (Hyperideal.mul_mem_mul hk hwL)
          have hk₀_not : k₀ ∉ colonOptionElem (ϕ N) w := by
            intro hmem
            rw [mem_colonOptionElem_iff] at hmem
            have hk₀a : k₀ * a ∈ reductionSet (ϕ N) := hsub_a hk₀K
            cases hϕN : ϕ N with
            | none =>
              rw [hϕN] at hk₀a
              exact False.elim hk₀a
            | some I =>
              rw [hϕN, reductionSet_some, SetLike.mem_coe] at hk₀a hmem hk₀x
              have hmul : k₀ * w ∈ HyperAdd.hadd (k₀ * a) (k₀ * x) :=
                NonUnitalKrasnerHyperring.mul_hadd k₀ a x ▸ ⟨w, hw, rfl⟩
              exact hk₀x (I.hadd_subset (I.neg_mem hk₀a) hmem (Polygroup.mem_hadd_rev hmul).2)
          rcases h w hwN with heq | heq
          · intro k hk
            have hkmem : k ∈ (N.colonElem w : Set R) := hKw k hk
            rwa [heq] at hkmem
          · exfalso
            apply hk₀_not
            rw [← heq]
            exact hKw k₀ hk₀K
        · have hKx : ∀ k ∈ K, k ∈ N.colonElem x := fun k hk ↦ hKL (Hyperideal.mul_mem_mul hk hxL)
          rcases h x hxN with heq | heq
          · intro k hk
            have hkmem : k ∈ (N.colonElem x : Set R) := hKx k hk
            rwa [heq] at hkmem
          · exfalso
            apply hk₀x
            have hk₀mem : k₀ ∈ (N.colonElem x : Set R) := hKx k₀ hk₀K
            rwa [heq, mem_colonOptionElem_iff] at hk₀mem
      · rw [Set.not_subset] at hsub_a
        rcases hsub_a with ⟨k₀, hk₀K, hk₀_not⟩
        rcases h a haN with heq | heq
        · intro k hk
          have hkmem : k ∈ (N.colonElem a : Set R) := hKa k hk
          rwa [heq] at hkmem
        · exfalso
          apply hk₀_not
          have hk₀mem : k₀ ∈ (N.colonElem a : Set R) := hKa k₀ hk₀K
          rwa [heq] at hk₀mem
  tfae_have 4 → 1 := (isPhiPrimary_iff_hyperideal_mul hN).mpr
  tfae_finish

end Characterizations

/-! ### Quotient and Localization Transfer -/

section QuotientAndLocalization

/-- If `T` is `ϕ`-primary and `M ≤ T`, then `T / M` is `ϕ_M`-primary in `R ⧸ M`. -/
theorem isPhiPrimary_quotient {R : Type*} [CommKrasnerHyperring R]
    {ϕ : Hyperideal R → Option (Hyperideal R)} {T M : Hyperideal R}
    (hT : IsPhiPrimary ϕ T) (hMT : M ≤ T) :
    IsPhiPrimary (quotientReduction M ϕ) (T.map (Hyperideal.mkQ M)) := by
  have hcomap : (T.map (Hyperideal.mkQ M)).comap (Hyperideal.mkQ M) = T :=
    Hyperideal.comap_map_of_ker_le (Hyperideal.mkQ_surjective M)
      (by simpa [Hyperideal.ker_mkQ] using hMT)
  refine ⟨fun htop ↦ hT.1 ?_, fun qx qy hqxy hnot ↦ ?_⟩
  · rw [← hcomap, htop]
    ext x
    simp
  · obtain ⟨x, rfl⟩ := Hyperideal.mkQ_surjective M qx
    obtain ⟨y, rfl⟩ := Hyperideal.mkQ_surjective M qy
    have hxyT : x * y ∈ T := by
      rw [← hcomap, Hyperideal.mem_comap, (Hyperideal.mkQ M).map_mul]
      exact hqxy
    have hxy_not : x * y ∉ reductionSet (ϕ T) := fun hmem ↦ by
      apply hnot
      rw [← (Hyperideal.mkQ M).map_mul]
      exact mem_quotientReduction_map_of_mem hMT ϕ hmem
    rcases hT.2 x y hxyT hxy_not with hx | ⟨k, hyk⟩
    · exact .inl (Hyperideal.subset_span ⟨x, hx, rfl⟩)
    · refine .inr ⟨k, ?_⟩
      rw [← mkQ_pow M y k]
      exact Hyperideal.subset_span ⟨y ^ k, hyk, rfl⟩

/-- If `T` is `ϕ`-primary, `Disjoint (T : Set R) S`, and `ϕ(T)_S ⊆ ϕ_S(T_S)`, then `T_S` is
`ϕ_S`-primary in `KrasnerLocalization S`. -/
theorem isPhiPrimary_localize {R : Type*} [CommKrasnerHyperring R]
    {ϕ : Hyperideal R → Option (Hyperideal R)} {T : Hyperideal R}
    (hT : IsPhiPrimary ϕ T) (S : Submonoid R) (hdisj : Disjoint (T : Set R) S)
    (ϕS : Hyperideal (KrasnerLocalization S) → Option (Hyperideal (KrasnerLocalization S)))
    (hsub : leReductionVal (localizeOpt S (ϕ T)) (ϕS (KrasnerLocalization.mapIdeal S T))) :
    IsPhiPrimary ϕS (KrasnerLocalization.mapIdeal S T) := by
  refine ⟨(KrasnerLocalization.mapIdeal_eq_top_iff S T).not.mpr (not_not.mpr hdisj),
    fun qx qy hqxy hnot ↦ ?_⟩
  have ⟨a, s, hqx⟩ : ∃ (a : R) (s : S), KrasnerLocalization.mk S a s = qx :=
    KrasnerLocalization.ind (fun a s ↦ ⟨a, s, rfl⟩) qx
  have ⟨b, t, hqy⟩ : ∃ (b : R) (t : S), KrasnerLocalization.mk S b t = qy :=
    KrasnerLocalization.ind (fun b t ↦ ⟨b, t, rfl⟩) qy
  subst hqx hqy
  rw [KrasnerLocalization.mk_mul, KrasnerLocalization.mk_mem_mapIdeal_iff] at hqxy
  obtain ⟨p, hpab⟩ := hqxy
  have hpab' : ((p : R) * a) * b ∈ T := by rwa [mul_assoc]
  have hpab_not : ((p : R) * a) * b ∉ reductionSet (ϕ T) := by
    intro hmem
    apply hnot
    refine hsub ?_
    have hmk := mk_mem_localizeOpt (S := S) hmem ((s * t) * p)
    have hcomm : ((p : R) * a) * b = (a * b) * (p : R) := by ac_rfl
    rw [hcomm, KrasnerLocalization.mk_mul_cancel S (a * b) (s * t) p] at hmk
    exact hmk
  rcases hT.2 ((p : R) * a) b hpab' hpab_not with hpa | ⟨k, hbk⟩
  · exact .inl (KrasnerLocalization.mk_mem_mapIdeal_iff.mpr ⟨p, hpa⟩)
  · refine .inr ⟨k, ?_⟩
    rw [KrasnerLocalization.mk_pow]
    exact KrasnerLocalization.mk_mem_mapIdeal hbk (t ^ k)

end QuotientAndLocalization

/-! ### Product Hyperideals and Finitely Generated Idempotent Decomposition -/

section ProductsAndDecomp

/-- If `N` is weakly primary in `X`, then `Hyperideal.prod N ⊤` is `ϕ`-primary in
`KrasnerProd X Y` for every `ϕ` satisfying `ϕ_w ≤ ϕ ≤ ϕ_1`. -/
theorem isPhiPrimary_prod_top {X Y : Type*} [CommKrasnerHyperring X] [CommKrasnerHyperring Y]
    {N : Hyperideal X} (hN : IsWeaklyPrimary N)
    (ϕ : Hyperideal (KrasnerProd X Y) → Option (Hyperideal (KrasnerProd X Y)))
    (hϕ₁ : LeReduction (phiOmega (KrasnerProd X Y)) ϕ) :
    LeReduction ϕ (phiOne (KrasnerProd X Y)) → IsPhiPrimary ϕ (Hyperideal.prod N ⊤) := by
  intro _
  refine isPhiPrimary_of_le hϕ₁ ?_
  refine ⟨fun htop ↦ hN.1 (Hyperideal.prod_eq_top_iff.mp htop).1, fun p q hpq hnot ↦ ?_⟩
  have hnot_bot : p * q ∉ Hyperideal.prod (⊥ : Hyperideal X) (⊤ : Hyperideal Y) := by
    intro hmem
    apply hnot
    rw [phiOmega_apply, reductionSet_some, SetLike.mem_coe, Hyperideal.mem_iInf]
    intro k
    rw [Hyperideal.prod_pow]
    refine ⟨(bot_le : (⊥ : Hyperideal X) ≤ N ^ (k + 1)) hmem.1, ?_⟩
    have htop_pow : (⊤ : Hyperideal Y) ^ (k + 1) = ⊤ :=
      Hyperideal.eq_top_iff_one_mem.mpr (by
        simpa only [one_pow] using Hyperideal.pow_mem_pow (Hyperideal.mem_top (1 : Y)) (k + 1))
    rw [htop_pow]
    trivial
  rw [Hyperideal.mem_prod_iff, Hyperideal.mem_bot, KrasnerProd.fst_mul, not_and] at hnot_bot
  have hne0 : p.fst * q.fst ≠ 0 := fun h ↦ hnot_bot h trivial
  rcases hN.2 p.fst q.fst hpq.1 (by simpa using hne0) with hp | ⟨k, hqk⟩
  · exact .inl ⟨hp, trivial⟩
  · exact .inr ⟨k, ⟨hqk, trivial⟩⟩

/-- Structure theorem for finitely generated `ϕ`-primary hyperideals with `ϕ ≤ ϕ_3`: either `M`
is weakly primary, or `M^2 ≠ ⊥` is idempotent principal `(m)`, `M` restricts to a weakly primary
hyperideal on `span {e}` (`e ∈ 1 - m`, `m * e = 0`), `M` decomposes as sums from
`M ∩ span {e}` and `M^2`, and single-valued hyperaddition yields a Peirce isomorphism onto
`span {e} × span {m}`. -/
theorem fg_isPhiPrimary_decomp {R : Type*} [CommKrasnerHyperring R]
    {ϕ : Hyperideal R → Option (Hyperideal R)} {M : Hyperideal R}
    (hM : M ≠ ⊤) (hfg : M.FG) (hMϕ : IsPhiPrimary ϕ M)
    (hϕ : LeReduction ϕ (phiPow R 3 (by decide))) :
    IsWeaklyPrimary M ∨
      ∃ (m e : R) (hm : m * m = m) (he : e ∈ HyperAdd.hadd 1 (-m)) (hme : m * e = 0),
        M ^ 2 ≠ ⊥ ∧ M ^ 2 * M ^ 2 = M ^ 2 ∧ M ^ 2 = Hyperideal.span ({m} : Set R) ∧
        @IsWeaklyPrimary (Hyperideal.span ({e} : Set R))
          (CommKrasnerHyperring.idempotentSpanHyperring
            (CommKrasnerHyperring.idempotent_of_mem_hadd_one_neg he hme).1)
          (idempotentSubHyperideal
            (CommKrasnerHyperring.idempotent_of_mem_hadd_one_neg he hme).1 M) ∧
        (∀ a ∈ M,
          ∃ n ∈ idempotentSubHyperideal
              (CommKrasnerHyperring.idempotent_of_mem_hadd_one_neg he hme).1 M,
            ∃ y ∈ M ^ 2, a ∈ HyperAdd.hadd (n : R) y) ∧
        ((∀ x y : R, (HyperAdd.hadd x y).Subsingleton) →
          ∃ Φ : KrasnerEquiv R
              (KrasnerProd (Hyperideal.span ({e} : Set R)) (Hyperideal.span ({m} : Set R))),
            ∀ x : R,
              Φ x = ⟨⟨e * x, Hyperideal.mem_span_singleton_iff.mpr ⟨x, mul_comm x e⟩⟩,
                ⟨m * x, Hyperideal.mem_span_singleton_iff.mpr ⟨x, mul_comm x m⟩⟩⟩) := by
  by_cases hprim : M.IsPrimary
  · exact .inl (isWeaklyPrimary_of_isPrimary hprim)
  · have h2ϕ : leReductionVal (some (M ^ 2)) (ϕ M) :=
      pow_two_le_of_isPhiPrimary_of_not_isPrimary hMϕ hprim
    have h23 : M ^ 2 = M ^ 3 :=
      le_antisymm (leReductionVal_trans h2ϕ (hϕ M)) (Hyperideal.pow_le_pow_of_le_left (by decide) M)
    by_cases hbot : M ^ 2 = ⊥
    · have hle0 : leReductionVal (ϕ M) (phiZero R M) := by
        refine leReductionVal_trans (hϕ M) (leReductionVal_some_iff.mpr ?_)
        rw [← h23, hbot]
      exact .inl (isPhiPrimary_of_le_at hle0 hMϕ)
    · right
      have h22 : M ^ 2 * M ^ 2 = M ^ 2 := by
        rw [← pow_add]
        exact Hyperideal.pow_eq_of_pow_two_eq_pow_three h23 (by decide)
      obtain ⟨m, hm, hm_span⟩ :=
        Hyperideal.exists_idempotent_eq_span_of_fg_of_mul_self (hfg.pow 2) h22
      obtain ⟨e, ⟨he, hme⟩, _⟩ := CommKrasnerHyperring.exists_unique_orthogonal_idempotent hm
      have hee : e * e = e := (CommKrasnerHyperring.idempotent_of_mem_hadd_one_neg he hme).1
      have h1em : (1 : R) ∈ HyperAdd.hadd e m :=
        (CommKrasnerHyperring.idempotent_of_mem_hadd_one_neg he hme).2
      have hmM2 : m ∈ M ^ 2 := hm_span ▸ Hyperideal.subset_span (Set.mem_singleton m)
      have hmM : m ∈ M := Hyperideal.pow_le_self (by decide) M hmM2
      have hϕM2 : ∀ z ∈ reductionSet (ϕ M), z ∈ M ^ 2 := fun z hz ↦
        Hyperideal.pow_le_pow_of_le_left (by decide) M (hϕ M hz)
      refine ⟨m, e, hm, he, hme, hbot, h22, hm_span, ?_, ?_, ?_⟩
      · let _ := CommKrasnerHyperring.idempotentSpanHyperring hee
        have hN_ne_top : idempotentSubHyperideal hee M ≠ ⊤ := by
          intro htop
          have h1N : (1 : Hyperideal.span ({e} : Set R)) ∈ idempotentSubHyperideal hee M :=
            htop ▸ trivial
          have heM : e ∈ M := h1N
          exact hM (Hyperideal.eq_top_iff_one_mem.mpr (M.hadd_subset heM hmM h1em))
        refine ⟨hN_ne_top, fun a b hab hnot ↦ ?_⟩
        rw [phiZero_apply, reductionSet_some, SetLike.mem_coe, Hyperideal.mem_bot] at hnot
        have habM : a.1 * b.1 ∈ M := hab
        have hma : m * a.1 = 0 := by
          rcases Hyperideal.mem_span_singleton_iff.mp a.2 with ⟨r, hr⟩
          rw [← hr, mul_comm m (r * e), mul_assoc, mul_comm e m, hme, mul_zero]
        have hmb : m * b.1 = 0 := by
          rcases Hyperideal.mem_span_singleton_iff.mp b.2 with ⟨r, hr⟩
          rw [← hr, mul_comm m (r * e), mul_assoc, mul_comm e m, hme, mul_zero]
        have hea : e * a.1 = a.1 := by
          rcases Hyperideal.mem_span_singleton_iff.mp a.2 with ⟨r, hr⟩
          rw [← hr, mul_comm e (r * e), mul_assoc, hee]
        obtain ⟨u, hu⟩ := Polygroup.hadd_nonempty a.1 m
        obtain ⟨v, hv⟩ := Polygroup.hadd_nonempty b.1 m
        have hub : u * b.1 = a.1 * b.1 := by
          have hmem : u * b.1 ∈ HyperAdd.hadd (a.1 * b.1) (m * b.1) :=
            NonUnitalKrasnerHyperring.hadd_mul a.1 m b.1 ▸ ⟨u, hu, rfl⟩
          rw [hmb, Polygroup.hadd_zero, Set.mem_singleton_iff] at hmem
          exact hmem
        have hum : u * m = m := by
          have hmem : u * m ∈ HyperAdd.hadd (a.1 * m) (m * m) :=
            NonUnitalKrasnerHyperring.hadd_mul a.1 m m ▸ ⟨u, hu, rfl⟩
          rw [mul_comm a.1 m, hma, hm, Polygroup.zero_hadd, Set.mem_singleton_iff] at hmem
          exact hmem
        have huv_mem : u * v ∈ HyperAdd.hadd (a.1 * b.1) m := by
          have hmem : u * v ∈ HyperAdd.hadd (u * b.1) (u * m) :=
            NonUnitalKrasnerHyperring.mul_hadd u b.1 m ▸ ⟨v, hv, rfl⟩
          rwa [hub, hum] at hmem
        have huvM : u * v ∈ M := M.hadd_subset habM hmM huv_mem
        have huv_not : u * v ∉ reductionSet (ϕ M) := by
          intro hmem
          have huvM2 : u * v ∈ M ^ 2 := hϕM2 (u * v) hmem
          have habM2 : a.1 * b.1 ∈ M ^ 2 :=
            (M ^ 2).hadd_subset huvM2 ((M ^ 2).neg_mem hmM2) (Polygroup.mem_hadd_rev huv_mem).1
          rw [hm_span, Hyperideal.mem_span_singleton_iff] at habM2
          rcases habM2 with ⟨s, hs⟩
          have hab0 : a.1 * b.1 = 0 := by
            calc
              a.1 * b.1 = (e * a.1) * b.1 := by rw [hea]
              _ = e * (a.1 * b.1) := mul_assoc e a.1 b.1
              _ = e * (s * m) := by rw [← hs]
              _ = s * (m * e) := by ac_rfl
              _ = 0 := by rw [hme, mul_zero]
          exact hnot (Subtype.ext hab0)
        rcases hMϕ.2 u v huvM huv_not with huM | ⟨k, hvk⟩
        · exact .inl (M.hadd_subset huM (M.neg_mem hmM) (Polygroup.mem_hadd_rev hu).1)
        · refine .inr ⟨k + 1, ?_⟩
          change ((b ^ (k + 1) : Hyperideal.span ({e} : Set R)) : R) ∈ M
          rw [coe_pow_succ_idempotentSpan hee b k]
          have hbv : b.1 ∈ HyperAdd.hadd v (-m) := (Polygroup.mem_hadd_rev hv).1
          have hnm : (-m) ^ 1 ∈ M := by simpa using M.neg_mem hmM
          exact Hyperideal.hadd_pow_add_mem hvk hnm hbv
      · intro a haM
        have ha_mem : a ∈ HyperAdd.hadd (a * e) (a * m) := by
          have hmul : a * 1 ∈ (a * ·) '' HyperAdd.hadd e m := ⟨1, h1em, rfl⟩
          rwa [NonUnitalKrasnerHyperring.mul_hadd, mul_one] at hmul
        refine ⟨⟨a * e, Hyperideal.mem_span_singleton_iff.mpr ⟨a, rfl⟩⟩, M.mul_right_mem e haM,
          a * m, (M ^ 2).mul_left_mem a hmM2, ha_mem⟩
      · intro hsub
        refine ⟨(CommKrasnerHyperring.peirceEquiv hm he hme hsub).trans (prodSwapEquiv _ _),
          fun x ↦ rfl⟩

end ProductsAndDecomp

/-! ### Characterization of $(\varphi_1 \times \varphi_2)$-Primary Hyperideals in Products -/

section ProductCharacterization

private lemma isPhiPrimary_prod_top_left {R₁ R₂ : Type*} [CommKrasnerHyperring R₁]
    [CommKrasnerHyperring R₂] {φ₁ : Hyperideal R₁ → Option (Hyperideal R₁)}
    {φ₂ : Hyperideal R₂ → Option (Hyperideal R₂)} {N₁ : Hyperideal R₁}
    (h1 : N₁ ≠ ⊤) (hP : IsPhiPrimary (prodReduction φ₁ φ₂) (Hyperideal.prod N₁ ⊤)) :
    IsPhiPrimary φ₁ N₁ ∧ (reductionSet (φ₂ ⊤) ≠ (⊤ : Set R₂) → N₁.IsPrimary) := by
  refine ⟨⟨h1, fun a b hab hnot ↦ ?_⟩, fun hne ↦ ⟨h1, fun x m hxm ↦ ?_⟩⟩
  · have hmem : (⟨a, 0⟩ : KrasnerProd R₁ R₂) * ⟨b, 0⟩ ∈ Hyperideal.prod N₁ (⊤ : Hyperideal R₂) :=
      ⟨hab, trivial⟩
    have hnot' : (⟨a, 0⟩ : KrasnerProd R₁ R₂) * ⟨b, 0⟩ ∉
        reductionSet (prodReduction φ₁ φ₂ (Hyperideal.prod N₁ (⊤ : Hyperideal R₂))) := by
      rw [mem_reductionSet_prodReduction, Hyperideal.prodFst_prod]
      exact fun h ↦ hnot h.1
    rcases hP.2 ⟨a, 0⟩ ⟨b, 0⟩ hmem hnot' with ha | ⟨k, hbk⟩
    · exact .inl ha.1
    · exact .inr ⟨k, hbk.1⟩
  · have hex : ∃ m' : R₂, m' ∉ reductionSet (φ₂ ⊤) := by
      by_contra hall
      push Not at hall
      exact hne (Set.Subset.antisymm (fun y _ ↦ trivial) fun y _ ↦ hall y)
    obtain ⟨m', hm'⟩ := hex
    have hmem : (⟨x, 1⟩ : KrasnerProd R₁ R₂) * ⟨m, m'⟩ ∈ Hyperideal.prod N₁ (⊤ : Hyperideal R₂) :=
      ⟨hxm, trivial⟩
    have hnot' : (⟨x, 1⟩ : KrasnerProd R₁ R₂) * ⟨m, m'⟩ ∉
        reductionSet (prodReduction φ₁ φ₂ (Hyperideal.prod N₁ (⊤ : Hyperideal R₂))) := by
      rw [mem_reductionSet_prodReduction, Hyperideal.prodSnd_prod]
      exact fun h ↦ hm' (by simpa only [KrasnerProd.snd_mul, one_mul] using h.2)
    rcases hP.2 ⟨x, 1⟩ ⟨m, m'⟩ hmem hnot' with hx | ⟨k, hmk⟩
    · exact .inl hx.1
    · exact .inr ⟨k, hmk.1⟩

private lemma isPhiPrimary_prod_top_right {R₁ R₂ : Type*} [CommKrasnerHyperring R₁]
    [CommKrasnerHyperring R₂] {φ₁ : Hyperideal R₁ → Option (Hyperideal R₁)}
    {φ₂ : Hyperideal R₂ → Option (Hyperideal R₂)} {N₂ : Hyperideal R₂}
    (h2 : N₂ ≠ ⊤) (hP : IsPhiPrimary (prodReduction φ₁ φ₂) (Hyperideal.prod ⊤ N₂)) :
    IsPhiPrimary φ₂ N₂ ∧ (reductionSet (φ₁ ⊤) ≠ (⊤ : Set R₁) → N₂.IsPrimary) := by
  refine ⟨⟨h2, fun a b hab hnot ↦ ?_⟩, fun hne ↦ ⟨h2, fun x m hxm ↦ ?_⟩⟩
  · have hmem : (⟨0, a⟩ : KrasnerProd R₁ R₂) * ⟨0, b⟩ ∈ Hyperideal.prod (⊤ : Hyperideal R₁) N₂ :=
      ⟨trivial, hab⟩
    have hnot' : (⟨0, a⟩ : KrasnerProd R₁ R₂) * ⟨0, b⟩ ∉
        reductionSet (prodReduction φ₁ φ₂ (Hyperideal.prod (⊤ : Hyperideal R₁) N₂)) := by
      rw [mem_reductionSet_prodReduction, Hyperideal.prodSnd_prod]
      exact fun h ↦ hnot h.2
    rcases hP.2 ⟨0, a⟩ ⟨0, b⟩ hmem hnot' with ha | ⟨k, hbk⟩
    · exact .inl ha.2
    · exact .inr ⟨k, hbk.2⟩
  · have hex : ∃ m' : R₁, m' ∉ reductionSet (φ₁ ⊤) := by
      by_contra hall
      push Not at hall
      exact hne (Set.Subset.antisymm (fun y _ ↦ trivial) fun y _ ↦ hall y)
    obtain ⟨m', hm'⟩ := hex
    have hmem : (⟨1, x⟩ : KrasnerProd R₁ R₂) * ⟨m', m⟩ ∈ Hyperideal.prod (⊤ : Hyperideal R₁) N₂ :=
      ⟨trivial, hxm⟩
    have hnot' : (⟨1, x⟩ : KrasnerProd R₁ R₂) * ⟨m', m⟩ ∉
        reductionSet (prodReduction φ₁ φ₂ (Hyperideal.prod (⊤ : Hyperideal R₁) N₂)) := by
      rw [mem_reductionSet_prodReduction, Hyperideal.prodFst_prod]
      exact fun h ↦ hm' (by simpa only [KrasnerProd.fst_mul, one_mul] using h.1)
    rcases hP.2 ⟨1, x⟩ ⟨m', m⟩ hmem hnot' with hx | ⟨k, hmk⟩
    · exact .inl hx.2
    · exact .inr ⟨k, hmk.2⟩

/-- Classification of `(φ₁ × φ₂)`-primary hyperideals in a Cartesian product `KrasnerProd R₁ R₂`
(assuming `φ₁(prodFst N) ⊆ prodFst N` and `φ₂(prodSnd N) ⊆ prodSnd N`). -/
theorem isPhiPrimary_prod_iff {R₁ R₂ : Type*} [CommKrasnerHyperring R₁] [CommKrasnerHyperring R₂]
    (φ₁ : Hyperideal R₁ → Option (Hyperideal R₁))
    (φ₂ : Hyperideal R₂ → Option (Hyperideal R₂))
    (N : Hyperideal (KrasnerProd R₁ R₂)) (hN : N ≠ ⊤)
    (hφ₁ : leReductionVal (φ₁ (Hyperideal.prodFst N)) (some (Hyperideal.prodFst N)))
    (hφ₂ : leReductionVal (φ₂ (Hyperideal.prodSnd N)) (some (Hyperideal.prodSnd N))) :
    IsPhiPrimary (prodReduction φ₁ φ₂) N ↔
      (∃ (N₁ : Hyperideal R₁) (N₂ : Hyperideal R₂), N₁ ≠ ⊤ ∧ N₂ ≠ ⊤ ∧
        reductionSet (φ₁ N₁) = (N₁ : Set R₁) ∧
        reductionSet (φ₂ N₂) = (N₂ : Set R₂) ∧
        N = Hyperideal.prod N₁ N₂) ∨
      (∃ N₁ : Hyperideal R₁, IsPhiPrimary φ₁ N₁ ∧
        (reductionSet (φ₂ ⊤) ≠ (⊤ : Set R₂) → N₁.IsPrimary) ∧
        N = Hyperideal.prod N₁ ⊤) ∨
      (∃ N₂ : Hyperideal R₂, IsPhiPrimary φ₂ N₂ ∧
        (reductionSet (φ₁ ⊤) ≠ (⊤ : Set R₁) → N₂.IsPrimary) ∧
        N = Hyperideal.prod ⊤ N₂) := by
  constructor
  · intro hP
    set N₁ := Hyperideal.prodFst N
    set N₂ := Hyperideal.prodSnd N
    have hNeq : N = Hyperideal.prod N₁ N₂ := Hyperideal.eq_prod N
    have hN12 : N₁ ≠ ⊤ ∨ N₂ ≠ ⊤ := by
      by_contra hboth
      rw [not_or, not_not, not_not] at hboth
      apply hN
      rw [hNeq, hboth.1, hboth.2, Hyperideal.prod_top_top]
    by_cases h1 : reductionSet (φ₁ N₁) = (N₁ : Set R₁)
    · by_cases h2 : reductionSet (φ₂ N₂) = (N₂ : Set R₂)
      · by_cases hN2 : N₂ = ⊤
        · have hN1 : N₁ ≠ ⊤ := hN12.resolve_right (not_not.mpr hN2)
          rw [hN2] at hNeq
          have hres := isPhiPrimary_prod_top_left hN1 (hNeq ▸ hP)
          exact .inr (.inl ⟨N₁, hres.1, hres.2, hNeq⟩)
        · by_cases hN1 : N₁ = ⊤
          · rw [hN1] at hNeq
            have hres := isPhiPrimary_prod_top_right hN2 (hNeq ▸ hP)
            exact .inr (.inr ⟨N₂, hres.1, hres.2, hNeq⟩)
          · exact .inl ⟨N₁, N₂, hN1, hN2, h1, h2, hNeq⟩
      · have hex : ∃ b₂ ∈ N₂, b₂ ∉ reductionSet (φ₂ N₂) := by
          by_contra hall
          push Not at hall
          exact h2 (Set.Subset.antisymm hφ₂ hall)
        obtain ⟨b₂, hb₂, hb₂_not⟩ := hex
        have hmem : (⟨0, 1⟩ : KrasnerProd R₁ R₂) * ⟨1, b₂⟩ ∈ N := by
          rw [hNeq, ← KrasnerProd.mk_mul, zero_mul, one_mul]
          exact ⟨N₁.zero_mem, hb₂⟩
        have hnot : (⟨0, 1⟩ : KrasnerProd R₁ R₂) * ⟨1, b₂⟩ ∉
            reductionSet (prodReduction φ₁ φ₂ N) := by
          rw [mem_reductionSet_prodReduction, KrasnerProd.snd_mul, one_mul]
          exact fun h ↦ hb₂_not h.2
        have htop12 : N₁ = ⊤ ∨ N₂ = ⊤ := by
          rcases hP.2 ⟨0, 1⟩ ⟨1, b₂⟩ hmem hnot with h01 | ⟨k, hk⟩
          · right
            rw [hNeq] at h01
            exact Hyperideal.eq_top_iff_one_mem.mpr h01.2
          · left
            rw [hNeq] at hk
            exact Hyperideal.eq_top_iff_one_mem.mpr (by simpa using hk.1)
        rcases htop12 with hN1 | hN2
        · have hN2 : N₂ ≠ ⊤ := hN12.resolve_left (not_not.mpr hN1)
          rw [hN1] at hNeq
          have hres := isPhiPrimary_prod_top_right hN2 (hNeq ▸ hP)
          exact .inr (.inr ⟨N₂, hres.1, hres.2, hNeq⟩)
        · have hN1 : N₁ ≠ ⊤ := hN12.resolve_right (not_not.mpr hN2)
          rw [hN2] at hNeq
          have hres := isPhiPrimary_prod_top_left hN1 (hNeq ▸ hP)
          exact .inr (.inl ⟨N₁, hres.1, hres.2, hNeq⟩)
    · have hex : ∃ b₁ ∈ N₁, b₁ ∉ reductionSet (φ₁ N₁) := by
        by_contra hall
        push Not at hall
        exact h1 (Set.Subset.antisymm hφ₁ hall)
      obtain ⟨b₁, hb₁, hb₁_not⟩ := hex
      have hmem : (⟨1, 0⟩ : KrasnerProd R₁ R₂) * ⟨b₁, 1⟩ ∈ N := by
        rw [hNeq, ← KrasnerProd.mk_mul, one_mul, zero_mul]
        exact ⟨hb₁, N₂.zero_mem⟩
      have hnot : (⟨1, 0⟩ : KrasnerProd R₁ R₂) * ⟨b₁, 1⟩ ∉
          reductionSet (prodReduction φ₁ φ₂ N) := by
        rw [mem_reductionSet_prodReduction, KrasnerProd.fst_mul, one_mul]
        exact fun h ↦ hb₁_not h.1
      have htop12 : N₁ = ⊤ ∨ N₂ = ⊤ := by
        rcases hP.2 ⟨1, 0⟩ ⟨b₁, 1⟩ hmem hnot with h10 | ⟨k, hk⟩
        · left
          rw [hNeq] at h10
          exact Hyperideal.eq_top_iff_one_mem.mpr h10.1
        · right
          rw [hNeq] at hk
          exact Hyperideal.eq_top_iff_one_mem.mpr (by simpa using hk.2)
      rcases htop12 with hN1 | hN2
      · have hN2 : N₂ ≠ ⊤ := hN12.resolve_left (not_not.mpr hN1)
        rw [hN1] at hNeq
        have hres := isPhiPrimary_prod_top_right hN2 (hNeq ▸ hP)
        exact .inr (.inr ⟨N₂, hres.1, hres.2, hNeq⟩)
      · have hN1 : N₁ ≠ ⊤ := hN12.resolve_right (not_not.mpr hN2)
        rw [hN2] at hNeq
        have hres := isPhiPrimary_prod_top_left hN1 (hNeq ▸ hP)
        exact .inr (.inl ⟨N₁, hres.1, hres.2, hNeq⟩)
  · rintro (⟨N₁, N₂, _, _, h1, h2, rfl⟩ | ⟨N₁, hP₁, hprim₁, rfl⟩ | ⟨N₂, hP₂, hprim₂, rfl⟩)
    · refine ⟨hN, fun p q hpq hnot ↦ False.elim (hnot ?_)⟩
      rw [mem_reductionSet_prodReduction, Hyperideal.prodFst_prod, Hyperideal.prodSnd_prod, h1, h2]
      exact hpq
    · refine ⟨hN, fun p q hpq hnot ↦ ?_⟩
      by_cases h2 : reductionSet (φ₂ ⊤) = (⊤ : Set R₂)
      · have hnot1 : p.fst * q.fst ∉ reductionSet (φ₁ N₁) := by
          intro hmem
          apply hnot
          rw [mem_reductionSet_prodReduction, Hyperideal.prodFst_prod, Hyperideal.prodSnd_prod, h2]
          exact ⟨hmem, trivial⟩
        rcases hP₁.2 p.fst q.fst hpq.1 hnot1 with hp | ⟨k, hqk⟩
        · exact .inl ⟨hp, trivial⟩
        · exact .inr ⟨k, ⟨hqk, trivial⟩⟩
      · rcases (hprim₁ h2).2 p.fst q.fst hpq.1 with hp | hq
        · exact .inl ⟨hp, trivial⟩
        · obtain ⟨k, hqk⟩ := hq
          exact .inr ⟨k, ⟨hqk, trivial⟩⟩
    · refine ⟨hN, fun p q hpq hnot ↦ ?_⟩
      by_cases h1 : reductionSet (φ₁ ⊤) = (⊤ : Set R₁)
      · have hnot2 : p.snd * q.snd ∉ reductionSet (φ₂ N₂) := by
          intro hmem
          apply hnot
          rw [mem_reductionSet_prodReduction, Hyperideal.prodFst_prod, Hyperideal.prodSnd_prod, h1]
          exact ⟨trivial, hmem⟩
        rcases hP₂.2 p.snd q.snd hpq.2 hnot2 with hp | ⟨k, hqk⟩
        · exact .inl ⟨trivial, hp⟩
        · exact .inr ⟨k, ⟨trivial, hqk⟩⟩
      · rcases (hprim₂ h1).2 p.snd q.snd hpq.2 with hp | hq
        · exact .inl ⟨trivial, hp⟩
        · obtain ⟨k, hqk⟩ := hq
          exact .inr ⟨k, ⟨trivial, hqk⟩⟩

end ProductCharacterization

end Papers.arxiv_2111_02501

end

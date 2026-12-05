module
/-
Source paper attribution (adapted work):
- Marius Tărnăuceanu, "Isolated subgroups of finite abelian groups",
  arXiv:2102.04598 (v1, 2021), https://arxiv.org/abs/2102.04598.
- Copyright © 2021 Marius Tărnăuceanu; licensed under CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode), provided without
  warranties (Section 5, Disclaimer of Warranties and Limitation of Liability).
- Adapted work: Lean 4 formalization modified from the preprint above; no
  endorsement by the original author is implied.
-/

public import PaperLib.GroupTheory.ElementOrderSum.AbelianPrimary
public import PaperLib.GroupTheory.ElementOrderSum.Relative
public import PaperLib.GroupTheory.Subgroup.Isolated

/-!
# Element-Order-Sum Characterizations of Isolated Subgroups

Formalization of Section 1 ("Introduction", lines 49–100) of Marius Tărnăuceanu,
*Isolated subgroups of finite abelian groups* (`arXiv:2102.04598v1`, 2021).

For a finite group $G$ and subgroup $H \le G$, Section 1 connects the isolation condition
($\forall x \in G,\; x \in H \vee \langle x \rangle \cap H = 1$, formalized by
`Subgroup.IsIsolated`) to the sum of element orders $\psi(G)$ (`Monoid.elementOrderSum`) and the
relative sum of element orders $\psi_H(G)$ (`Subgroup.relElementOrderSum`):

1. **Complement-sum and difference characterizations**: $H$ is isolated in $G$ if and only if
   $\psi_H(G) = |H| + \sum_{x \in G \setminus H} o(x) = |H| + \psi(G) - \psi(H)$.
2. **Normal and abelian quotient criterion (Equation (1))**: when $H \unlhd G$ (in particular, for
   every subgroup $H$ of a finite abelian group $G$), $H$ is isolated in $G$ if and only if
   $\psi(G) - \psi(H) = |H|\bigl(\psi(G / H) - 1\bigr)$.
3. **Sylow multiplicativity and prime-power closed forms (Theorem 1.1 / Equation (2))**: on any
   finite abelian group $G$, $\psi(G)$ factors as the product of $\psi(P_p)$ over the Sylow
   subgroups of $G$; on a finite abelian $p$-group
   $\prod_{i : \mathrm{Fin}\,k} C_{p^{\alpha_i}}$ with $1 \le \alpha_0 \le \dots \le \alpha_{k-1}$,
   $\psi(G)$ satisfies Tărnăuceanu–Fodor's telescoping formula (Equation (2)), the
   summation-by-parts identity with leading exponent $(\sum_i \alpha_i) + \alpha_{k-1}$,
   evaluation by the monic integer polynomial `Polynomial.abelianPGroupOrderPoly` of degree
   $(\sum_i \alpha_i) + \alpha_{k-1}$, and the low-degree congruence
   $\psi(G) \equiv p^{k+1} - p + 1 \pmod{p^{k+2}}$.

## Main declarations

- `Papers.arxiv_2102_04598.relElementOrderSum_bot`: $\psi_1(G) = \psi(G)$.
- `Papers.arxiv_2102_04598.relElementOrderSum_eq_card_add_sum_orderOf_div`:
  $\psi_H(G) = |H| + \sum_{x \in G \setminus H} o(x) / |\langle x \rangle \cap H|$.
- `Papers.arxiv_2102_04598.isIsolated_iff_relElementOrderSum_eq_card_add_sum_compl`: $H \le G$
  is isolated iff $\psi_H(G) = |H| + \sum_{x \in G \setminus H} o(x)$.
- `Papers.arxiv_2102_04598.isIsolated_iff_relElementOrderSum_eq_card_add_sub`: $H \le G$ is
  isolated iff $\psi_H(G) = |H| + \psi(G) - \psi(H)$.
- `Papers.arxiv_2102_04598.relElementOrderSum_eq_card_mul_quotient`: for $H \unlhd G$,
  $\psi_H(G) = |H|\,\psi(G / H)$.
- `Papers.arxiv_2102_04598.isIsolated_iff_elementOrderSum_sub_eq_of_normal`: for $H \unlhd G$,
  $H$ is isolated iff $\psi(G) - \psi(H) = |H|\bigl(\psi(G / H) - 1\bigr)$ (Equation (1)).
- `Papers.arxiv_2102_04598.isIsolated_iff_elementOrderSum_sub_eq_of_commGroup`: Equation (1) for
  every subgroup $H$ of a finite abelian group $G$.
- `Papers.arxiv_2102_04598.elementOrderSum_commGroup_eq_prod_sylow`: Sylow product factorization
  $\psi(G) = \prod_{p \mid |G|} \psi(P_p)$ for a finite abelian group $G$.
- `Papers.arxiv_2102_04598.abelianPGroupOrderWeight_eq_of_le_first`,
  `Papers.arxiv_2102_04598.abelianPGroupOrderWeight_eq_of_mem_Icc`,
  `Papers.arxiv_2102_04598.abelianPGroupOrderWeight_eq_of_penultimate_le`: piecewise formulas for
  the weight $f_{(\alpha_1,\dots,\alpha_k)}(\alpha)$.
- `Papers.arxiv_2102_04598.elementOrderSum_pi_zmod_prime_pow_tarnauceanu`: Theorem 1.1 /
  Equation (2) together with its summation-by-parts form, monic polynomial representation of degree
  $(\sum_i \alpha_i) + \alpha_{k-1}$, and congruence modulo $p^{k+2}$.
- `Papers.arxiv_2102_04598.zmod_two_four_three_elementOrderCharacterization_witness`: concrete
  benchmark on $(C_2 \times C_4) \times C_3$ ($\psi = 161 = 23 \cdot 7$) contrasting failure of
  isolation and Equation (1) on $(C_2 \times 1) \times 1$ against isolation and equality
  $23 - 3 = 2(11 - 1)$ on $C_2 \times 1 \le C_2 \times C_4$.

## Source correspondence

Citing `arXiv:2102.04598v1`, Section 1 (lines 49–100):

- Lines 51–63 (definitions of isolated subgroups, $\psi(G)$, $\psi_H(G)$, $\psi_1(G) = \psi(G)$,
  and complement cyclic-intersection sum): `Subgroup.IsIsolated`, `Monoid.elementOrderSum`,
  `Subgroup.relElementOrderSum`, `Papers.arxiv_2102_04598.relElementOrderSum_bot`,
  `Papers.arxiv_2102_04598.relElementOrderSum_eq_card_add_sum_orderOf_div`.
- Lines 64–68 (complement-sum and difference characterizations of isolated subgroups):
  `Papers.arxiv_2102_04598.isIsolated_iff_relElementOrderSum_eq_card_add_sum_compl`,
  `Papers.arxiv_2102_04598.isIsolated_iff_relElementOrderSum_eq_card_add_sub`.
- Lines 68–74 ($\psi_H(G) = |H|\psi(G/H)$ and Equation (1) for normal subgroups and all subgroups
  of finite abelian groups): `Papers.arxiv_2102_04598.relElementOrderSum_eq_card_mul_quotient`,
  `Papers.arxiv_2102_04598.isIsolated_iff_elementOrderSum_sub_eq_of_normal`,
  `Papers.arxiv_2102_04598.isIsolated_iff_elementOrderSum_sub_eq_of_commGroup`.
- Line 92 (multiplicativity of $\psi$ on finite abelian groups via Sylow decomposition):
  `Papers.arxiv_2102_04598.elementOrderSum_commGroup_eq_prod_sylow`.
- Lines 76–97 (Theorem 1.1 / Equation (2), piecewise weight $f_{(\alpha_1,\dots,\alpha_k)}$,
  degree $2\alpha_k + \alpha_{k-1} + \dots + \alpha_1 = (\sum_i \alpha_i) + \alpha_{k-1}$,
  summation-by-parts closed form, and congruence modulo $p^{k+2}$):
  `Papers.arxiv_2102_04598.abelianPGroupOrderWeight_eq_of_le_first`,
  `Papers.arxiv_2102_04598.abelianPGroupOrderWeight_eq_of_mem_Icc`,
  `Papers.arxiv_2102_04598.abelianPGroupOrderWeight_eq_of_penultimate_le`,
  `Papers.arxiv_2102_04598.elementOrderSum_pi_zmod_prime_pow_tarnauceanu`.
- Non-vacuous intended-domain benchmark for Section 1:
  `Papers.arxiv_2102_04598.zmod_two_four_three_elementOrderCharacterization_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_04598

/-! ### 1. Relative and Quotient Element-Order-Sum Characterizations of Isolated Subgroups -/

/-- Relative sum of element orders at the trivial subgroup agrees with the ordinary sum of element
orders: `ψ_1(G) = ψ(G)`. -/
theorem relElementOrderSum_bot (G : Type*) [Group G] :
    (⊥ : Subgroup G).relElementOrderSum = Monoid.elementOrderSum G :=
  Subgroup.relElementOrderSum_bot G

/-- Decomposition of `ψ_H(G)` over `H` and its complement using cyclic intersections:
`ψ_H(G) = |H| + ∑_{x ∈ G \ H} o(x) / |⟨x⟩ ∩ H|`. -/
theorem relElementOrderSum_eq_card_add_sum_orderOf_div {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] :
    H.relElementOrderSum =
      Nat.card H +
        ∑ x ∈ Finset.univ.filter (· ∉ H), orderOf x / Nat.card ↥(Subgroup.zpowers x ⊓ H) :=
  H.relElementOrderSum_eq_card_add_sum_orderOf_div

/-- Complement-sum characterization of isolated subgroups in a finite group: `H ≤ G` is isolated in
`G` if and only if `ψ_H(G) = |H| + ∑_{x ∈ G \ H} o(x)`. -/
theorem isIsolated_iff_relElementOrderSum_eq_card_add_sum_compl {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] :
    H.IsIsolated ↔
      H.relElementOrderSum = Nat.card H + ∑ x ∈ Finset.univ.filter (· ∉ H), orderOf x := by
  rw [Subgroup.isIsolated_iff_inf_eq_bot_of_notMem, H.relElementOrderSum_eq_card_add_sum_compl,
    add_right_inj, Finset.sum_eq_sum_iff_of_le fun x _ ↦ H.relOrder_le_orderOf_of_finite x]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, H.relOrder_eq_orderOf_iff]

/-- Difference characterization of isolated subgroups in a finite group: `H ≤ G` is isolated in `G`
if and only if `ψ_H(G) = |H| + ψ(G) - ψ(H)`. -/
theorem isIsolated_iff_relElementOrderSum_eq_card_add_sub {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) :
    H.IsIsolated ↔
      H.relElementOrderSum =
        Nat.card H + Monoid.elementOrderSum G - Monoid.elementOrderSum H :=
  Subgroup.isIsolated_iff_inf_eq_bot_of_notMem.trans H.relElementOrderSum_eq_card_add_sub_iff.symm

/-- Quotient formula for the relative sum of element orders of a normal subgroup:
`ψ_H(G) = |H| * ψ(G / H)`. -/
theorem relElementOrderSum_eq_card_mul_quotient {G : Type*} [Group G] (H : Subgroup G)
    [H.Normal] :
    H.relElementOrderSum = Nat.card H * Monoid.elementOrderSum (G ⧸ H) :=
  H.relElementOrderSum_eq_card_mul_quotient

/-- Normal-subgroup element-order-sum characterization of isolation: a normal subgroup `H ◁ G` of a
finite group `G` is isolated in `G` if and only if `ψ(G) - ψ(H) = |H| * (ψ(G / H) - 1)`. -/
theorem isIsolated_iff_elementOrderSum_sub_eq_of_normal {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) [H.Normal] :
    H.IsIsolated ↔
      Monoid.elementOrderSum G - Monoid.elementOrderSum H =
        Nat.card H * (Monoid.elementOrderSum (G ⧸ H) - 1) :=
  Subgroup.isIsolated_iff_inf_eq_bot_of_notMem.trans
    Subgroup.elementOrderSum_sub_eq_card_mul_quotient_sub_one_iff.symm

/-- Abelian-group element-order-sum characterization of isolation: a subgroup `H` of a finite
abelian group `G` is isolated in `G` if and only if `ψ(G) - ψ(H) = |H| * (ψ(G / H) - 1)`. -/
theorem isIsolated_iff_elementOrderSum_sub_eq_of_commGroup {G : Type*} [CommGroup G] [Finite G]
    (H : Subgroup G) :
    H.IsIsolated ↔
      Monoid.elementOrderSum G - Monoid.elementOrderSum H =
        Nat.card H * (Monoid.elementOrderSum (G ⧸ H) - 1) :=
  isIsolated_iff_elementOrderSum_sub_eq_of_normal H

/-! ### 2. Sylow Multiplicativity and Prime-Power Formulas for Finite Abelian `p`-Groups -/

/-- Multiplicativity of the sum of element orders `ψ(G)` across Sylow subgroups of an arbitrary
finite abelian group. -/
theorem elementOrderSum_commGroup_eq_prod_sylow {G : Type*} [CommGroup G] [Finite G]
    (P : (p : ↥(Nat.card G).primeFactors) → Sylow p.1 G) :
    Monoid.elementOrderSum G =
      ∏ p : ↥(Nat.card G).primeFactors, Monoid.elementOrderSum (P p : Subgroup G) := by
  rw [← Monoid.elementOrderSum_congr (Group.IsNilpotent.sylowChoiceDirectProductEquiv P)]
  refine Monoid.elementOrderSum_pi_of_pairwise_coprime fun p q hpq ↦ ?_
  have : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  have : Fact q.1.Prime := ⟨Nat.prime_of_mem_primeFactors q.2⟩
  exact IsPGroup.coprime_card_of_ne p.1 q.1 (fun h ↦ hpq (Subtype.ext h)) _ _
    (P p).isPGroup (P q).isPGroup

/-- Initial piecewise formula for the abelian `p`-group order weight: when `0 < k`, `α` is monotone,
and `m ≤ α_0`, `f_α(m) = p ^ ((k - 1) * m)`. -/
theorem abelianPGroupOrderWeight_eq_of_le_first (p : ℕ) {k : ℕ} (hk : 0 < k)
    {α : Fin k → ℕ} (hmono : Monotone α) {m : ℕ} (hm : m ≤ α ⟨0, hk⟩) :
    Nat.abelianPGroupOrderWeight p α m = p ^ ((k - 1) * m) :=
  Nat.abelianPGroupOrderWeight_eq_of_le_first p hk hmono hm

/-- Intermediate piecewise formula for the abelian `p`-group order weight: when `α` is monotone and
`α_j ≤ m ≤ α_{j + 1}` with `j + 1 < k`, `f_α(m) = p ^ ((k - 2 - j) * m + ∑_{i ≤ j} α_i)`. -/
theorem abelianPGroupOrderWeight_eq_of_mem_Icc (p : ℕ) {k : ℕ} {α : Fin k → ℕ}
    (hmono : Monotone α) (j : Fin k) (hj : (j : ℕ) + 1 < k) {m : ℕ}
    (hlo : α j ≤ m) (hhi : m ≤ α ⟨(j : ℕ) + 1, hj⟩) :
    Nat.abelianPGroupOrderWeight p α m =
      p ^ ((k - 2 - (j : ℕ)) * m +
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) ≤ (j : ℕ)), α i) :=
  Nat.abelianPGroupOrderWeight_eq_of_mem_Icc p hmono j hj hlo hhi

/-- Terminal piecewise formula for the abelian `p`-group order weight: when `2 ≤ k`, `α` is
monotone, and `α_{k - 2} ≤ m`, `f_α(m) = p ^ (∑_{i + 1 < k} α_i)`. -/
theorem abelianPGroupOrderWeight_eq_of_penultimate_le (p : ℕ) {k : ℕ} (hk2 : 2 ≤ k)
    {α : Fin k → ℕ} (hmono : Monotone α) {m : ℕ} (hm : α ⟨k - 2, by omega⟩ ≤ m) :
    Nat.abelianPGroupOrderWeight p α m =
      p ^ ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) + 1 < k), α i :=
  Nat.abelianPGroupOrderWeight_eq_of_penultimate_le p hk2 hmono hm

private lemma two_mul_last_add_sum_filter_lt_eq {k : ℕ} (hk : 0 < k) (α : Fin k → ℕ) :
    2 * α ⟨k - 1, by omega⟩ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) + 1 < k), α i =
      (∑ i : Fin k, α i) + α ⟨k - 1, by omega⟩ := by
  have hfilt :
      Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) + 1 < k) =
        Finset.univ.erase ⟨k - 1, by omega⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, Fin.ext_iff,
      and_true]
    have := i.isLt
    omega
  have herase :=
    Finset.add_sum_erase (Finset.univ : Finset (Fin k)) α (Finset.mem_univ ⟨k - 1, by omega⟩)
  rw [hfilt]
  omega

/-- For a finite abelian `p`-group `G = ∏_{i : Fin k} C_{p^{α_i}}` with prime `p`, `0 < k`,
`1 ≤ α_i`, and monotone `α`, `ψ(G)` satisfies the Tărnăuceanu–Fodor telescoping sum, the
summation-by-parts formula with leading exponent `(∑ i, α i) + α_{k - 1}`, monic integer-polynomial
representation of degree `(∑ i, α i) + α_{k - 1}`, and `ψ(G) ≡ p^{k + 1} - p + 1 (mod p^{k + 2})`.
-/
theorem elementOrderSum_pi_zmod_prime_pow_tarnauceanu {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 0 < k)
    {α : Fin k → ℕ} (hpos : ∀ i, 1 ≤ α i) (hmono : Monotone α) :
    let G := ∀ i : Fin k, Multiplicative (ZMod (p ^ α i))
    Monoid.elementOrderSum G =
        1 + ∑ m ∈ Finset.Icc 1 (α ⟨k - 1, by omega⟩),
          (p ^ (2 * m) * Nat.abelianPGroupOrderWeight p α m -
            p ^ (2 * m - 1) * Nat.abelianPGroupOrderWeight p α (m - 1)) ∧
      Monoid.elementOrderSum G =
        p ^ ((∑ i : Fin k, α i) + α ⟨k - 1, by omega⟩) -
          (p - 1) * ∑ m ∈ Finset.range (α ⟨k - 1, by omega⟩),
            p ^ (2 * m) * Nat.abelianPGroupOrderWeight p α m ∧
      (Polynomial.abelianPGroupOrderPoly hk α).Monic ∧
      (Polynomial.abelianPGroupOrderPoly hk α).natDegree =
        (∑ i : Fin k, α i) + α ⟨k - 1, by omega⟩ ∧
      Polynomial.eval (p : ℤ) (Polynomial.abelianPGroupOrderPoly hk α) =
        (Monoid.elementOrderSum G : ℤ) ∧
      ((Monoid.elementOrderSum G : ℤ) ≡
        (p : ℤ) ^ (k + 1) - p + 1 [ZMOD (p : ℤ) ^ (k + 2)]) := by
  dsimp only
  refine ⟨Monoid.elementOrderSum_pi_zmod_prime_pow hp hk hmono, ?_,
    Polynomial.monic_abelianPGroupOrderPoly hk α, ?_,
    Polynomial.eval_abelianPGroupOrderPoly hp hk hmono,
    Monoid.elementOrderSum_pi_zmod_prime_pow_modEq_pow_add_two_of_one_le hp hk hmono hpos⟩
  · rw [Monoid.elementOrderSum_pi_zmod_prime_pow_eq_sub hp hk hmono,
      two_mul_last_add_sum_filter_lt_eq hk α]
  · rw [Polynomial.natDegree_abelianPGroupOrderPoly hk α,
      two_mul_last_add_sum_filter_lt_eq hk α]

/-! ### 3. Concrete Intended-Domain Benchmark on `(C_2 × C_4) × C_3` -/

/-- Concrete benchmark on the order-`24` finite abelian group
`G = (Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) × Multiplicative (ZMod 3)`:
`ψ(G) = 161 = 23 * 7`; the order-`2` subgroup `H = (⊤ × ⊥) × ⊥ ≤ G` is not isolated and satisfies
`ψ(G) - ψ(H) ≠ |H| * (ψ(G / H) - 1)`, whereas `K = ⊤ × ⊥ ≤ Multiplicative (ZMod 2) ×
Multiplicative (ZMod 4)` of order `2` is isolated with `23 - 3 = 2 * (11 - 1)`. -/
theorem zmod_two_four_three_elementOrderCharacterization_witness :
    let P₂ := Multiplicative (ZMod 2) × Multiplicative (ZMod 4)
    let G := P₂ × Multiplicative (ZMod 3)
    let K : Subgroup P₂ := Subgroup.prod ⊤ ⊥
    let H : Subgroup G := Subgroup.prod K ⊥
    Nat.card G = 24 ∧
      Monoid.elementOrderSum G = 161 ∧
      Nat.card H = 2 ∧
      ¬ H.IsIsolated ∧
      Monoid.elementOrderSum G - Monoid.elementOrderSum H ≠
        Nat.card H * (Monoid.elementOrderSum (G ⧸ H) - 1) ∧
      Nat.card K = 2 ∧
      K.IsIsolated ∧
      Monoid.elementOrderSum P₂ = 23 ∧
      Monoid.elementOrderSum K = 3 ∧
      Monoid.elementOrderSum (P₂ ⧸ K) = 11 ∧
      Monoid.elementOrderSum P₂ - Monoid.elementOrderSum K =
        Nat.card K * (Monoid.elementOrderSum (P₂ ⧸ K) - 1) := by
  dsimp only
  set P₂ := Multiplicative (ZMod 2) × Multiplicative (ZMod 4)
  set G := P₂ × Multiplicative (ZMod 3)
  set K : Subgroup P₂ := Subgroup.prod ⊤ ⊥
  set H : Subgroup G := Subgroup.prod K ⊥
  have hcardP₂ : Nat.card P₂ = 8 := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_multiplicative, Fintype.card_multiplicative, ZMod.card 2, ZMod.card 4]
  have hcardC₃ : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card 3]
  have hcardG : Nat.card G = 24 := by
    rw [Nat.card_prod, hcardP₂, hcardC₃]
  have hcop : (Nat.card P₂).Coprime (Nat.card (Multiplicative (ZMod 3))) := by
    rw [hcardP₂, hcardC₃]; decide
  have hpsiP₂ : Monoid.elementOrderSum P₂ = 23 := Monoid.elementOrderSum_zmod_two_prod_zmod_four
  have hpsiC₃ : Monoid.elementOrderSum (Multiplicative (ZMod 3)) = 7 := by
    rw [← Nat.cyclicElementOrderSum_def, Nat.cyclicElementOrderSum_three]
  have hpsiG : Monoid.elementOrderSum G = 161 := by
    rw [Monoid.elementOrderSum_prod_of_coprime hcop, hpsiP₂, hpsiC₃]
  have hcardK : Nat.card K = 2 := by
    rw [Nat.card_congr (Subgroup.prodEquiv (⊤ : Subgroup (Multiplicative (ZMod 2)))
      (⊥ : Subgroup (Multiplicative (ZMod 4)))).toEquiv, Nat.card_prod,
      Nat.card_congr Subgroup.topEquiv.toEquiv,
      (@Nat.card_unique ↥(⊥ : Subgroup (Multiplicative (ZMod 4))) _), mul_one,
      Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card 2]
  have hcardH : Nat.card H = 2 := by
    rw [Nat.card_congr (Subgroup.prodEquiv K (⊥ : Subgroup (Multiplicative (ZMod 3)))).toEquiv,
      Nat.card_prod, hcardK, Nat.card_unique, mul_one]
  obtain ⟨_, -, -, -, hK_iso, -⟩ := Subgroup.zmod_two_prod_zmod_four_isolated_witness
  have : IsCyclic K := isCyclic_of_prime_card hcardK
  have hpsiK : Monoid.elementOrderSum K = 3 := by
    rw [IsCyclic.elementOrderSum_eq K, hcardK, Nat.cyclicElementOrderSum_two]
  have hK_eq1 :
      Monoid.elementOrderSum P₂ - Monoid.elementOrderSum K =
        Nat.card K * (Monoid.elementOrderSum (P₂ ⧸ K) - 1) :=
    (isIsolated_iff_elementOrderSum_sub_eq_of_commGroup K).mp hK_iso
  have hQ_pos : 0 < Monoid.elementOrderSum (P₂ ⧸ K) := Monoid.elementOrderSum_pos (P₂ ⧸ K)
  have hpsiQ : Monoid.elementOrderSum (P₂ ⧸ K) = 11 := by
    have hlin := hK_eq1
    rw [hpsiP₂, hpsiK, hcardK] at hlin
    omega
  have : Nontrivial P₂ := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nontrivial (Multiplicative (ZMod 3)) :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hH_not_iso : ¬ H.IsIsolated := by
    rw [(areCoprimeMulTorsion_of_natCoprime_card hcop).isIsolated_iff_eq_bot_or_eq_top]
    rintro (hbot | htop)
    · have hc : Nat.card H = 1 := by rw [hbot]; exact Nat.card_unique
      omega
    · have hc : Nat.card H = 24 := by
        rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv, hcardG]
      omega
  have hH_ne :
      Monoid.elementOrderSum G - Monoid.elementOrderSum H ≠
        Nat.card H * (Monoid.elementOrderSum (G ⧸ H) - 1) :=
    mt (isIsolated_iff_elementOrderSum_sub_eq_of_commGroup H).mpr hH_not_iso
  exact ⟨hcardG, hpsiG, hcardH, hH_not_iso, hH_ne, hcardK, hK_iso, hpsiP₂, hpsiK, hpsiQ, hK_eq1⟩

end Papers.arxiv_2102_04598

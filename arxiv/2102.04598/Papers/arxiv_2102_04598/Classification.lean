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

public import PaperLib.GroupTheory.Subgroup.Isolated

import PaperLib.GroupTheory.ElementOrderSum.AbelianPrimary
import TauCeti.GroupTheory.PGroup

/-!
# Classification of Isolated Subgroups of Finite Abelian Groups

This module formalizes Section 2 of Marius Tărnăuceanu, *"Isolated subgroups of finite abelian
groups"*, `arXiv:2102.04598v1` (2021), establishing the reduction from finite abelian groups to
finite abelian $p$-groups and the classification of isolated subgroups across invariant-factor
decompositions $\prod_{i : \mathrm{Fin}\,k} C_{p^{\alpha_i}}$.

## Main declarations

- **Complements in commutative groups**:
  `Papers.arxiv_2102_04598.isComplement'_mulEquivOfComm`,
  `Papers.arxiv_2102_04598.isComplement'_mulEquivOfComm_def`,
  `Papers.arxiv_2102_04598.isComplement'_mulEquivOfComm_apply`.
- **Coprime direct products and Sylow reduction**:
  `Papers.arxiv_2102_04598.not_isIsolated_pi_zmod_two_zmod_three`,
  `Papers.arxiv_2102_04598.not_isIsolated_pi_zmod_two_four_zmod_three`,
  `Papers.arxiv_2102_04598.isIsolated_pi_univ_iff_of_pairwise_coprime_card`,
  `Papers.arxiv_2102_04598.isIsolated_iff_eq_bot_or_eq_top_of_two_le_primeFactors`.
- **Maximal isolated subgroups and $\Omega_1$-containment**:
  `Papers.arxiv_2102_04598.isElemAbelian_and_isComplement'_of_isCoatom_of_isIsolated`,
  `Papers.arxiv_2102_04598.zmod_three_three_coatom_witness`,
  `Papers.arxiv_2102_04598.lt_ohm_one_and_ssubset_pow_prime_eq_one_of_ne_top_of_isIsolated`,
  `Papers.arxiv_2102_04598.lt_ohm_one_of_ne_top_of_isIsolated_pi_zmod`,
  `Papers.arxiv_2102_04598.not_isIsolated_of_ne_bot_of_ne_top_pi_zmod`.
- **Tail subgroup `piTail`, order-$p$ counts, and cyclic/tail criteria**:
  `Papers.arxiv_2102_04598.piTail`, `Papers.arxiv_2102_04598.piTail_def`,
  `Papers.arxiv_2102_04598.mem_piTail_iff`, `Papers.arxiv_2102_04598.piTail_zero`,
  `Papers.arxiv_2102_04598.piTail_eq_bot_of_le`, `Papers.arxiv_2102_04598.piTailMulEquiv`,
  `Papers.arxiv_2102_04598.piTailMulEquiv_def`, `Papers.arxiv_2102_04598.piTailMulEquiv_apply`,
  `Papers.arxiv_2102_04598.piTailMulEquiv_symm_apply`,
  `Papers.arxiv_2102_04598.isIsolated_iff_forall_isCyclic_pow_two_not_le_of_card_eq_prime`,
  `Papers.arxiv_2102_04598.isIsolated_iff_not_le_piTail_of_card_eq_prime`,
  `Papers.arxiv_2102_04598.natCard_subgroup_card_eq_prime_pi_zmod`,
  `Papers.arxiv_2102_04598.natCard_subgroup_le_piTail_card_eq_prime`,
  `Papers.arxiv_2102_04598.natCard_isolated_subgroup_card_eq_prime_pi_zmod`,
  `Papers.arxiv_2102_04598.isIsolated_iff_eq_top_or_forall_le_piTail_card_eq_prime_not_le`.
- **Primary classification, elementary-abelian consequence, and benchmark witness**:
  `Papers.arxiv_2102_04598.isIsolated_top_and_inf_piTail_ne_bot_zmod_two_four`,
  `Papers.arxiv_2102_04598.isIsolated_iff_inf_piTail_eq_bot_of_ne_top`,
  `Papers.arxiv_2102_04598.isIsolated_pi_zmod_prime`,
  `Papers.arxiv_2102_04598.isIsolated_iff_eq_bot_or_eq_top_pi_zmod`,
  `Papers.arxiv_2102_04598.isIsolated_iff_eq_top_or_inf_piTail_eq_bot`,
  `Papers.arxiv_2102_04598.zmod_three_three_nine_classification_witness`.

## Source correspondence

Citing Marius Tărnăuceanu, `arXiv:2102.04598v1`, Section 2 (*Main results*, lines 101–184):

- Direct-factor isomorphism: `Papers.arxiv_2102_04598.isComplement'_mulEquivOfComm`,
  `Papers.arxiv_2102_04598.isComplement'_mulEquivOfComm_def`,
  `Papers.arxiv_2102_04598.isComplement'_mulEquivOfComm_apply`.
- Lemma 2.1 and Sylow reduction (lines 105–109):
  `Papers.arxiv_2102_04598.not_isIsolated_pi_zmod_two_zmod_three`,
  `Papers.arxiv_2102_04598.not_isIsolated_pi_zmod_two_four_zmod_three`,
  `Papers.arxiv_2102_04598.isIsolated_pi_univ_iff_of_pairwise_coprime_card`,
  `Papers.arxiv_2102_04598.isIsolated_iff_eq_bot_or_eq_top_of_two_le_primeFactors`.
- Lemma 2.2, Equation (3), and Lemma 2.3 (lines 111–131):
  `Papers.arxiv_2102_04598.isElemAbelian_and_isComplement'_of_isCoatom_of_isIsolated`,
  `Papers.arxiv_2102_04598.zmod_three_three_coatom_witness`,
  `Papers.arxiv_2102_04598.lt_ohm_one_and_ssubset_pow_prime_eq_one_of_ne_top_of_isIsolated`,
  `Papers.arxiv_2102_04598.lt_ohm_one_of_ne_top_of_isIsolated_pi_zmod`,
  `Papers.arxiv_2102_04598.not_isIsolated_of_ne_bot_of_ne_top_pi_zmod`.
- Order-$p$ isolated subgroups and counts (lines 157–166):
  `Papers.arxiv_2102_04598.piTail`, `Papers.arxiv_2102_04598.piTail_def`,
  `Papers.arxiv_2102_04598.mem_piTail_iff`, `Papers.arxiv_2102_04598.piTail_zero`,
  `Papers.arxiv_2102_04598.piTail_eq_bot_of_le`, `Papers.arxiv_2102_04598.piTailMulEquiv`,
  `Papers.arxiv_2102_04598.piTailMulEquiv_def`, `Papers.arxiv_2102_04598.piTailMulEquiv_apply`,
  `Papers.arxiv_2102_04598.piTailMulEquiv_symm_apply`,
  `Papers.arxiv_2102_04598.isIsolated_iff_forall_isCyclic_pow_two_not_le_of_card_eq_prime`,
  `Papers.arxiv_2102_04598.isIsolated_iff_not_le_piTail_of_card_eq_prime`,
  `Papers.arxiv_2102_04598.natCard_subgroup_card_eq_prime_pi_zmod`,
  `Papers.arxiv_2102_04598.natCard_subgroup_le_piTail_card_eq_prime`,
  `Papers.arxiv_2102_04598.natCard_isolated_subgroup_card_eq_prime_pi_zmod`,
  `Papers.arxiv_2102_04598.isIsolated_iff_eq_top_or_forall_le_piTail_card_eq_prime_not_le`.
- Lemma 2.4, elementary-abelian consequence, and Theorem 2.5 (lines 167–183):
  `Papers.arxiv_2102_04598.isIsolated_top_and_inf_piTail_ne_bot_zmod_two_four`,
  `Papers.arxiv_2102_04598.isIsolated_iff_inf_piTail_eq_bot_of_ne_top`,
  `Papers.arxiv_2102_04598.isIsolated_pi_zmod_prime`,
  `Papers.arxiv_2102_04598.isIsolated_iff_eq_bot_or_eq_top_pi_zmod`,
  `Papers.arxiv_2102_04598.isIsolated_iff_eq_top_or_inf_piTail_eq_bot`,
  `Papers.arxiv_2102_04598.zmod_three_three_nine_classification_witness`.

## Formalization Notes

Two minor boundary statement discrepancies in Section 2 of `arXiv:2102.04598v1` are recorded with
counterexamples alongside their repaired statements:

1. **Lemma 2.1 (coprime direct-product isolation)**: As written, Lemma 2.1 states that
   $H_1 \times \cdots \times H_m \le G_1 \times \cdots \times G_m$ (for pairwise-coprime finite
   abelian $G_i$) is isolated iff the nontrivial components $H_{i_j}$ are isolated in $G_{i_j}$ and
   all remaining components are trivial. Whenever some $H_i \neq 1$ and some $j \neq i$ satisfies
   $H_j \neq G_j$, choosing $1 \neq a \in H_i$ and $b \in G_j \setminus H_j$ gives $(a, b) \notin
   H_i \times H_j$ while $(a, b)^{|b|} = (a^{|b|}, 1) \neq (1, 1)$ since $\gcd(|a|, |b|) = 1$.
   Counterexamples on $C_2 \times C_3$
   (`Papers.arxiv_2102_04598.not_isIsolated_pi_zmod_two_zmod_three`) and with a nontrivial proper
   isolated factor $C_2 \times \{1\} < C_2 \times C_4$ paired with $C_3$
   (`Papers.arxiv_2102_04598.not_isIsolated_pi_zmod_two_four_zmod_three`) are proved alongside
   the repaired criterion $\forall i,\, H_i\text{ isolated}$ and
   $\forall i \neq j,\, H_i = \bot \lor H_j = \top$
   (`Papers.arxiv_2102_04598.isIsolated_pi_univ_iff_of_pairwise_coprime_card`) and Sylow collapse
   to $\{\bot, \top\}$ when $|G|$ has at least two prime divisors
   (`Papers.arxiv_2102_04598.isIsolated_iff_eq_bot_or_eq_top_of_two_le_primeFactors`).
2. **Lemma 2.4 ($H = G$ boundary case)**: Lemma 2.4 omits $H \neq G$ when stating that $H$ is
   isolated iff $H \cap A = 1$ for $A = \mathbb{Z}_{p^{\alpha_{r+1}}} \times \cdots \times
   \mathbb{Z}_{p^{\alpha_k}}$. When $r < k$, $H = G$ is isolated while $G \cap A = A \neq 1$
   (`Papers.arxiv_2102_04598.isIsolated_top_and_inf_piTail_ne_bot_zmod_two_four`). Adding
   $H \neq G$ yields `Papers.arxiv_2102_04598.isIsolated_iff_inf_piTail_eq_bot_of_ne_top`,
   matching Theorem 2.5(b) (`Papers.arxiv_2102_04598.isIsolated_iff_eq_top_or_inf_piTail_eq_bot`),
   which already lists $G$ separately.
-/

public section

namespace Papers.arxiv_2102_04598

/-! ### 1. Internal Direct-Factor Isomorphism for Complements in Commutative Groups -/

/-- In a commutative group `G`, any internal complement witness `Subgroup.IsComplement' H K`
induces the canonical multiplicative isomorphism `H × K ≃* G` given by `(h, k) ↦ h * k`. -/
noncomputable def isComplement'_mulEquivOfComm {G : Type*} [CommGroup G] {H K : Subgroup G}
    (hHK : Subgroup.IsComplement' H K) : H × K ≃* G :=
  MulEquiv.ofBijective
    ({ toFun := fun x ↦ (x.1 : G) * (x.2 : G)
       map_one' := mul_one 1
       map_mul' := fun x y ↦ mul_mul_mul_comm (x.1 : G) (y.1 : G) (x.2 : G) (y.2 : G) } :
      H × K →* G)
    (by rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_bijective] at hHK; exact hHK)

/-- Definitional underlying function of `isComplement'_mulEquivOfComm`. -/
theorem isComplement'_mulEquivOfComm_def {G : Type*} [CommGroup G] {H K : Subgroup G}
    (hHK : Subgroup.IsComplement' H K) :
    (isComplement'_mulEquivOfComm hHK : H × K → G) = fun x ↦ (x.1 : G) * (x.2 : G) := by rfl

/-- Evaluation of `isComplement'_mulEquivOfComm` multiplies the two subgroup elements. -/
@[simp, grind =]
theorem isComplement'_mulEquivOfComm_apply {G : Type*} [CommGroup G] {H K : Subgroup G}
    (hHK : Subgroup.IsComplement' H K) (x : H × K) :
    isComplement'_mulEquivOfComm hHK x = (x.1 : G) * (x.2 : G) := by rfl

/-! ### 2. Coprime Direct-Product Criterion, Counterexamples, and Sylow Reduction -/

private lemma pairwise_coprime_fin_two {G : Fin 2 → Type*}
    (h01 : Nat.Coprime (Nat.card (G 0)) (Nat.card (G 1))) :
    Pairwise (fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j))) := fun i j hij ↦ by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  exacts [(hij rfl).elim, h01, h01.symm, (hij rfl).elim]

private lemma not_isIsolated_pi_fin_two {G : Fin 2 → Type*} [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hcop : Pairwise (fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j))))
    {H : ∀ i, Subgroup (G i)} (h0 : H 0 ≠ ⊥) (h1 : H 1 = ⊥) [Nontrivial (G 1)] :
    ¬ (Subgroup.pi Set.univ H).IsIsolated := fun hiso ↦ by
  rcases ((arePairwiseCoprimeMulTorsion_of_pairwise_natCoprime_card hcop
    |>.isIsolated_pi_univ_iff).mp hiso).2 0 1 (by decide) with h0_bot | h1_top
  exacts [h0 h0_bot, bot_ne_top (h1.symm.trans h1_top)]

/-- On the two-factor family `G = ![Multiplicative (ZMod 2), Multiplicative (ZMod 3)]` of finite
nontrivial commutative groups of coprime orders `2` and `3`, the product subgroup `H` with
`H 0 = ⊤` and `H 1 = ⊥` is nontrivial and proper, has `H 0` isolated and every other coordinate
trivial, yet fails `Subgroup.IsIsolated`. -/
theorem not_isIsolated_pi_zmod_two_zmod_three :
    let G : Fin 2 → Type := ![Multiplicative (ZMod 2), Multiplicative (ZMod 3)]
    let _ : ∀ i, CommGroup (G i) :=
      Fin.cases (inferInstance : CommGroup (Multiplicative (ZMod 2)))
        (Fin.cases (inferInstance : CommGroup (Multiplicative (ZMod 3))) Fin.rec0)
    let H : ∀ i, Subgroup (G i) :=
      Fin.cases (⊤ : Subgroup (Multiplicative (ZMod 2)))
        (Fin.cases (⊥ : Subgroup (Multiplicative (ZMod 3))) Fin.rec0)
    (∀ i, Finite (G i)) ∧ (∀ i, Nontrivial (G i)) ∧
      Pairwise (fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j))) ∧
      H 0 = ⊤ ∧ H 1 = ⊥ ∧ Subgroup.pi Set.univ H ≠ ⊥ ∧ Subgroup.pi Set.univ H ≠ ⊤ ∧
      ((H 0).IsIsolated ∧ ∀ i : Fin 2, i ≠ 0 → H i = ⊥) ∧
      ¬ (Subgroup.pi Set.univ H).IsIsolated := by
  intro G instG H
  have hfin : ∀ i, Finite (G i) := fun i ↦ by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    exacts [(inferInstance : Finite (Multiplicative (ZMod 2))),
      (inferInstance : Finite (Multiplicative (ZMod 3)))]
  have hnt : ∀ i, Nontrivial (G i) := fun i ↦ by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    exacts [(⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩ :
        Nontrivial (Multiplicative (ZMod 2))),
      (⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩ :
        Nontrivial (Multiplicative (ZMod 3)))]
  have hcop : Pairwise (fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j))) := by
    refine pairwise_coprime_fin_two ?_
    change Nat.Coprime (Nat.card (Multiplicative (ZMod 2))) (Nat.card (Multiplicative (ZMod 3)))
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
      Fintype.card_multiplicative, ZMod.card 2, ZMod.card 3]; decide
  have hpi_ne_bot : Subgroup.pi Set.univ H ≠ ⊥ := fun hbot ↦ by
    let x : ∀ i, G i := Fin.cases (Multiplicative.ofAdd (1 : ZMod 2))
      (Fin.cases (1 : Multiplicative (ZMod 3)) Fin.rec0)
    have hx : x ∈ Subgroup.pi Set.univ H := fun i _ ↦ by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      exacts [Subgroup.mem_top _, Subgroup.mem_bot.mpr rfl]
    have hx1 : x = 1 := Subgroup.mem_bot.mp (hbot ▸ hx)
    exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) (congr_fun hx1 0)
  have hpi_ne_top : Subgroup.pi Set.univ H ≠ ⊤ := fun htop ↦ by
    let y : ∀ i, G i := Fin.cases (1 : Multiplicative (ZMod 2))
      (Fin.cases (Multiplicative.ofAdd (1 : ZMod 3)) Fin.rec0)
    have hy1 : Multiplicative.ofAdd (1 : ZMod 3) ∈ (⊥ : Subgroup (Multiplicative (ZMod 3))) :=
      (htop ▸ Subgroup.mem_top y) 1 trivial
    exact (by decide : Multiplicative.ofAdd (1 : ZMod 3) ≠ 1) (Subgroup.mem_bot.mp hy1)
  have hall_other : ∀ i : Fin 2, i ≠ 0 → H i = ⊥ := fun i hi ↦ by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl; exacts [(hi rfl).elim, rfl]
  have : Nontrivial (G 0) := hnt 0
  have : Nontrivial (G 1) := hnt 1
  exact ⟨hfin, hnt, hcop, rfl, rfl, hpi_ne_bot, hpi_ne_top,
    ⟨Subgroup.isIsolated_top, hall_other⟩, not_isIsolated_pi_fin_two hcop top_ne_bot rfl⟩

/-- On `G₀ = Multiplicative (ZMod 2) × Multiplicative (ZMod 4)` and
`G₁ = Multiplicative (ZMod 3)` (`G = ![G₀, G₁]`), the subgroup `H 0 = Subgroup.prod ⊤ ⊥` is a
nontrivial proper isolated subgroup of `G₀`, while `H 1 = ⊥`, yet `Subgroup.pi Set.univ H` fails
`Subgroup.IsIsolated` in `∀ i, G i`. -/
theorem not_isIsolated_pi_zmod_two_four_zmod_three :
    let G₀ := Multiplicative (ZMod 2) × Multiplicative (ZMod 4)
    let G₁ := Multiplicative (ZMod 3)
    let G : Fin 2 → Type := ![G₀, G₁]
    let _ : ∀ i, CommGroup (G i) :=
      Fin.cases (inferInstance : CommGroup G₀) (Fin.cases (inferInstance : CommGroup G₁) Fin.rec0)
    let H : ∀ i, Subgroup (G i) :=
      Fin.cases (Subgroup.prod (⊤ : Subgroup (Multiplicative (ZMod 2)))
        (⊥ : Subgroup (Multiplicative (ZMod 4))))
        (Fin.cases (⊥ : Subgroup G₁) Fin.rec0)
    Nat.Coprime (Nat.card G₀) (Nat.card G₁) ∧
      H 0 ≠ ⊥ ∧ H 0 ≠ ⊤ ∧ (H 0).IsIsolated ∧
      (∀ i : Fin 2, i ≠ 0 → H i = ⊥) ∧ ¬ (Subgroup.pi Set.univ H).IsIsolated := by
  intro G₀ G₁ G instG H
  have hfin : ∀ i, Finite (G i) := fun i ↦ by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    exacts [(inferInstance : Finite G₀), (inferInstance : Finite G₁)]
  have hcop01 : Nat.Coprime (Nat.card G₀) (Nat.card G₁) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_prod,
      Fintype.card_multiplicative, Fintype.card_multiplicative, Fintype.card_multiplicative,
      ZMod.card 2, ZMod.card 4, ZMod.card 3]; decide
  obtain ⟨_, -, hnt0, h0_ne_top, h0_iso, -⟩ := Subgroup.zmod_two_prod_zmod_four_isolated_witness
  have h0_ne_bot : H 0 ≠ ⊥ := fun hbot ↦ by
    change Subgroup.prod (⊤ : Subgroup (Multiplicative (ZMod 2)))
      (⊥ : Subgroup (Multiplicative (ZMod 4))) = ⊥ at hbot
    rw [hbot] at hnt0
    exact not_subsingleton _ (inferInstance : Subsingleton ↥(⊥ : Subgroup G₀))
  have hall_other : ∀ i : Fin 2, i ≠ 0 → H i = ⊥ := fun i hi ↦ by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl; exacts [(hi rfl).elim, rfl]
  have : Nontrivial (G 1) := (⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩ :
    Nontrivial (Multiplicative (ZMod 3)))
  exact ⟨hcop01, h0_ne_bot, h0_ne_top, h0_iso, hall_other,
    not_isIsolated_pi_fin_two (pairwise_coprime_fin_two hcop01) h0_ne_bot rfl⟩

/-- For a finite-indexed family `G : Fin m → Type*` of finite commutative groups of pairwise
coprime orders, `Subgroup.pi Set.univ H` is isolated in `∀ i, G i` if and only if every coordinate
factor `H i` is isolated in `G i` and `H i = ⊥ ∨ H j = ⊤` for all `i ≠ j`. -/
theorem isIsolated_pi_univ_iff_of_pairwise_coprime_card {m : ℕ} {G : Fin m → Type*}
    [∀ i, CommGroup (G i)] [∀ i, Finite (G i)]
    (hcop : Pairwise (fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j))))
    (H : ∀ i, Subgroup (G i)) :
    (Subgroup.pi Set.univ H).IsIsolated ↔
      (∀ i, (H i).IsIsolated) ∧ ∀ i j, i ≠ j → H i = ⊥ ∨ H j = ⊤ :=
  (arePairwiseCoprimeMulTorsion_of_pairwise_natCoprime_card hcop).isIsolated_pi_univ_iff

/-- In any finite commutative group `G` whose order `Nat.card G` is divisible by at least two
distinct primes, the only isolated subgroups are `⊥` and `⊤`. -/
theorem isIsolated_iff_eq_bot_or_eq_top_of_two_le_primeFactors {G : Type*} [CommGroup G]
    [Finite G] (hcard : 2 ≤ (Nat.card G).primeFactors.card) (H : Subgroup G) :
    H.IsIsolated ↔ H = ⊥ ∨ H = ⊤ :=
  Group.IsNilpotent.isIsolated_iff_eq_bot_or_eq_top hcard

/-! ### 3. Maximal Isolated Subgroups, Strict `Ω₁`-Containment, and Primary Collapse -/

private lemma finite_pi_zmod {p : ℕ} (hp : p.Prime) {k : ℕ} (α : Fin k → ℕ) :
    Finite (∀ i : Fin k, Multiplicative (ZMod (p ^ α i))) := by
  have : ∀ i : Fin k, NeZero (p ^ α i) := fun i ↦ ⟨pow_ne_zero (α i) hp.ne_zero⟩
  infer_instance

private lemma natCard_pi_zmod {p : ℕ} (hp : p.Prime) {k : ℕ} (α : Fin k → ℕ) :
    Nat.card (∀ i : Fin k, Multiplicative (ZMod (p ^ α i))) = p ^ ∑ i : Fin k, α i := by
  have : ∀ i : Fin k, NeZero (p ^ α i) := fun i ↦ ⟨pow_ne_zero (α i) hp.ne_zero⟩
  rw [Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

private lemma isPGroup_pi_zmod {p : ℕ} (hp : p.Prime) {k : ℕ} (α : Fin k → ℕ) :
    IsPGroup p (∀ i : Fin k, Multiplicative (ZMod (p ^ α i))) :=
  have := finite_pi_zmod hp α
  IsPGroup.of_card (natCard_pi_zmod hp α)

/-- If a finite abelian `p`-group `∀ i : Fin k, Multiplicative (ZMod (p ^ α i))` (`p` prime,
`1 ≤ α i`, `Monotone α`) admits a maximal isolated subgroup `H`, then every exponent `α i` equals
`1`, the ambient group is elementary abelian, and `H` admits an internal direct-factor complement
`K` inducing `H × K ≃* ∀ i : Fin k, Multiplicative (ZMod (p ^ α i))`. -/
theorem isElemAbelian_and_isComplement'_of_isCoatom_of_isIsolated {p : ℕ}
    (hp : p.Prime) {k : ℕ} {α : Fin k → ℕ} (hpos : ∀ i, 1 ≤ α i) (hmono : Monotone α)
    {H : Subgroup (∀ i : Fin k, Multiplicative (ZMod (p ^ α i)))} (hmax : IsCoatom H)
    (hiso : H.IsIsolated) :
    (∀ i : Fin k, α i = 1) ∧
      (⊤ : Subgroup (∀ i : Fin k, Multiplicative (ZMod (p ^ α i)))).IsElemAbelian p ∧
      ∃ K : Subgroup (∀ i : Fin k, Multiplicative (ZMod (p ^ α i))),
        Subgroup.IsComplement' H K ∧
          Nonempty (H × K ≃* ∀ i : Fin k, Multiplicative (ZMod (p ^ α i))) := by
  have := finite_pi_zmod hp α
  have hG := isPGroup_pi_zmod hp α
  have helem := hG.isElemAbelian_top_of_isCoatom_of_isIsolated hp hmax hiso
  obtain ⟨K, hHK⟩ := hG.exists_isComplement'_of_isCoatom_of_isIsolated hp hmax hiso
  refine ⟨fun i ↦ ?_, helem, K, hHK, ⟨isComplement'_mulEquivOfComm hHK⟩⟩
  let idx : Fin k := ⟨k - 1, by have := i.isLt; omega⟩
  have hlast_le : α idx ≤ 1 := by
    have : NeZero (p ^ α idx) := ⟨pow_ne_zero (α idx) hp.ne_zero⟩
    let x : ∀ j : Fin k, Multiplicative (ZMod (p ^ α j)) :=
      Pi.mulSingle idx (Multiplicative.ofAdd 1)
    have hxp : (Multiplicative.ofAdd (1 : ZMod (p ^ α idx))) ^ p = 1 := by
      simpa only [x, Pi.pow_apply, Pi.one_apply, Pi.mulSingle_eq_same] using
        congr_fun (helem.pow_eq_one (Subgroup.mem_top x)) idx
    rw [← ofAdd_nsmul, nsmul_one, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff,
      ZMod.natCast_eq_zero_iff] at hxp
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (by simpa only [pow_one] using hxp)
  exact le_antisymm
    ((hmono (Fin.le_def.mpr (show (i : ℕ) ≤ k - 1 by have := i.isLt; omega))).trans hlast_le)
    (hpos i)

/-- Non-degenerate joint-hypothesis witness for
`isElemAbelian_and_isComplement'_of_isCoatom_of_isIsolated`: on `α = ![1, 1]`,
`G = ∀ i : Fin 2, Multiplicative (ZMod (3 ^ α i))`, the subgroup
`H = Subgroup.pi {(1 : Fin 2)} fun _ ↦ ⊥` satisfies `Nat.Prime 3`, `∀ i, 1 ≤ α i`, `Monotone α`,
`IsCoatom H`, `H.IsIsolated`, and `H ≠ ⊥`. -/
theorem zmod_three_three_coatom_witness :
    let α : Fin 2 → ℕ := ![1, 1]
    let G := ∀ i : Fin 2, Multiplicative (ZMod (3 ^ α i))
    let H : Subgroup G := Subgroup.pi {(1 : Fin 2)} fun _ ↦ ⊥
    Nat.Prime 3 ∧ (∀ i : Fin 2, 1 ≤ α i) ∧ Monotone α ∧
      IsCoatom H ∧ H.IsIsolated ∧ H ≠ ⊥ := by
  intro α G H
  have hpos : ∀ i : Fin 2, 1 ≤ α i := fun i ↦ by fin_cases i <;> decide
  have hmono : Monotone α := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> revert hij <;> decide
  have := finite_pi_zmod Nat.prime_three α
  have hcardG : Nat.card G = 9 := by
    rw [natCard_pi_zmod Nat.prime_three α, Fin.sum_univ_two,
      (by decide : α 0 = 1), (by decide : α 1 = 1)]; norm_num
  have hcardH : Nat.card H = 3 := by
    let invH : Multiplicative (ZMod 3) → G := fun y i ↦ match i with | 0 => y | 1 => 1
    let eqvH : ↥H ≃ Multiplicative (ZMod 3) :=
      { toFun := fun x ↦ x.1 0
        invFun := fun y ↦ ⟨invH y, fun i hi ↦ by
          rw [Set.mem_singleton_iff.mp hi]; exact Subgroup.mem_bot.mpr rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| funext fun i ↦ by
          have hx1 : x 1 = 1 := Subgroup.mem_bot.mp (hx 1 (Set.mem_singleton 1))
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
          exacts [rfl, hx1.symm]
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eqvH, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card 3]
  have hH_ne_bot : H ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Subgroup.card_bot] at hcardH; omega
  have hH_ne_top : H ≠ ⊤ := fun htop ↦ by
    rw [htop, Subgroup.card_top, hcardG] at hcardH; omega
  have hcoatom : IsCoatom H := by
    refine ⟨hH_ne_top, fun K hHK ↦ ?_⟩
    have h3_dvd : 3 ∣ Nat.card K := by
      have h := Subgroup.card_dvd_of_le hHK.le
      rwa [hcardH] at h
    have hK_dvd : Nat.card K ∣ 9 := by
      have h := K.card_subgroup_dvd_card
      rwa [hcardG] at h
    have hK_ne3 : Nat.card K ≠ 3 := fun hc ↦
      hHK.ne (Subgroup.eq_of_le_of_card_ge hHK.le (by rw [hcardH, hc]))
    have hK_card : Nat.card K = 9 := by
      obtain ⟨q, hq⟩ := h3_dvd
      rw [hq] at hK_dvd hK_ne3 ⊢
      have hq_dvd : q ∣ 3 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) hK_dvd
      rcases (Nat.dvd_prime Nat.prime_three).mp hq_dvd with rfl | rfl
      · exact (hK_ne3 (by decide)).elim
      · norm_num
    exact Subgroup.eq_top_of_card_eq K (hK_card.trans hcardG.symm)
  have helem : (⊤ : Subgroup G).IsElemAbelian 3 := by
    rw [Subgroup.isElemAbelian_iff]
    refine ⟨inferInstance, fun x _ ↦ funext fun i ↦ ?_⟩
    rw [Pi.pow_apply, Pi.one_apply, ← ofAdd_toAdd (x i), ← ofAdd_nsmul,
      ← Nat.cast_smul_eq_nsmul (ZMod (3 ^ α i)) 3]
    have h30 : ((3 : ℕ) : ZMod (3 ^ α i)) = 0 :=
      (ZMod.natCast_eq_zero_iff 3 (3 ^ α i)).mpr (by fin_cases i <;> decide)
    rw [h30, zero_smul, ofAdd_zero]
  exact ⟨Nat.prime_three, hpos, hmono, hcoatom,
    helem.isIsolated Nat.prime_three H, hH_ne_bot⟩

/-- In a finite commutative `p`-group `G` (`p` prime), every proper isolated subgroup `H ≠ ⊤` is
strictly contained in `(⊤ : Subgroup G).ohm p 1` and strictly contained as a subset in
`{x : G | x ^ p = 1}`. -/
theorem lt_ohm_one_and_ssubset_pow_prime_eq_one_of_ne_top_of_isIsolated {G : Type*}
    [CommGroup G] [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) {H : Subgroup G}
    (hne : H ≠ ⊤) (hiso : H.IsIsolated) :
    H < (⊤ : Subgroup G).ohm p 1 ∧ (H : Set G) ⊂ {x : G | x ^ p = 1} := by
  have hlt := hG.lt_top_ohm_one_of_ne_top_of_isIsolated hp hne hiso
  have hset : ((⊤ : Subgroup G).ohm p 1 : Set G) = {x : G | x ^ p = 1} := by
    ext x; simp only [SetLike.mem_coe, Subgroup.mem_top_ohm_iff_pow_eq_one, pow_one, Set.mem_ofPred]
  exact ⟨hlt, hset ▸ SetLike.coe_ssubset_coe.mpr hlt⟩

/-- Every proper isolated subgroup `H ≠ ⊤` of `∀ i : Fin k, Multiplicative (ZMod (p ^ α i))`
(`p` prime) is strictly contained in `(⊤).ohm p 1` and strictly contained as a subset in
`{x | x ^ p = 1}`. -/
theorem lt_ohm_one_of_ne_top_of_isIsolated_pi_zmod {p : ℕ} (hp : p.Prime) {k : ℕ}
    (α : Fin k → ℕ) {H : Subgroup (∀ i : Fin k, Multiplicative (ZMod (p ^ α i)))}
    (hne : H ≠ ⊤) (hiso : H.IsIsolated) :
    H < (⊤ : Subgroup (∀ i : Fin k, Multiplicative (ZMod (p ^ α i)))).ohm p 1 ∧
      (H : Set (∀ i : Fin k, Multiplicative (ZMod (p ^ α i)))) ⊂ {x | x ^ p = 1} :=
  have := finite_pi_zmod hp α
  lt_ohm_one_and_ssubset_pow_prime_eq_one_of_ne_top_of_isIsolated hp
    (isPGroup_pi_zmod hp α) hne hiso

/-! ### 4. Absence of Nontrivial Proper Isolated Subgroups When `α₀ > 1` -/

private lemma exists_pow_prime_eq_of_pow_prime_eq_one_zmod {p a : ℕ} (hp : p.Prime)
    (ha : 2 ≤ a) {z : Multiplicative (ZMod (p ^ a))} (hz : z ^ p = 1) :
    ∃ w : Multiplicative (ZMod (p ^ a)), w ^ p = z := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  let u : ZMod (p ^ a) := Multiplicative.toAdd z
  have hzero : ((p * u.val : ℕ) : ZMod (p ^ a)) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, ← toAdd_pow, hz, toAdd_one]
  obtain ⟨m, hm⟩ := Nat.dvd_of_mul_dvd_mul_left hp.pos
    (sq p ▸ dvd_trans (Nat.pow_dvd_pow p ha) ((ZMod.natCast_eq_zero_iff _ _).mp hzero))
  exact ⟨Multiplicative.ofAdd (m : ZMod (p ^ a)), by
    rw [← ofAdd_nsmul, nsmul_eq_mul, ← Nat.cast_mul, ← hm, ZMod.natCast_zmod_val, ofAdd_toAdd]⟩

private lemma top_ohm_one_le_agemo_one_pi_zmod {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 0 < k)
    {α : Fin k → ℕ} (hmono : Monotone α) (hgt : 1 < α ⟨0, hk⟩) :
    (⊤ : Subgroup (∀ i : Fin k, Multiplicative (ZMod (p ^ α i)))).ohm p 1 ≤
      (⊤ : Subgroup (∀ i : Fin k, Multiplicative (ZMod (p ^ α i)))).agemo p 1 := by
  rw [Subgroup.ohm_le_iff]
  intro x _ hxp; rw [pow_one] at hxp
  have hex : ∀ i : Fin k, ∃ w : Multiplicative (ZMod (p ^ α i)), w ^ p = x i := fun i ↦
    exists_pow_prime_eq_of_pow_prime_eq_one_zmod hp
      (hgt.trans_le (hmono (Fin.le_def.mpr (Nat.zero_le _))))
      (by simpa only [Pi.pow_apply, Pi.one_apply] using congr_fun hxp i)
  choose y hy using hex
  exact Subgroup.mem_top_agemo_iff_exists_pow.mpr ⟨y, funext fun i ↦ by
    rw [pow_one, Pi.pow_apply, hy i]⟩

/-- When `0 < k`, `α : Fin k → ℕ` is monotone, and `1 < α ⟨0, hk⟩`, the finite abelian `p`-group
`∀ i : Fin k, Multiplicative (ZMod (p ^ α i))` (`p` prime) has no nontrivial proper isolated
subgroup. In the paper's classical convention, "proper subgroup" means nontrivial proper subgroup
(`H ≠ ⊥` and `H ≠ ⊤`, confirmed by line 154 `$m = 0$, a contradiction` and Theorem 2.5(a)). -/
theorem not_isIsolated_of_ne_bot_of_ne_top_pi_zmod {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 0 < k)
    {α : Fin k → ℕ} (hmono : Monotone α) (hgt : 1 < α ⟨0, hk⟩)
    {H : Subgroup (∀ i : Fin k, Multiplicative (ZMod (p ^ α i)))} (hbot : H ≠ ⊥)
    (htop : H ≠ ⊤) : ¬ H.IsIsolated := by
  have := finite_pi_zmod hp α
  rw [(isPGroup_pi_zmod hp α).isIsolated_iff_eq_bot_or_eq_top_of_top_ohm_one_le_agemo_one hp
    (top_ohm_one_le_agemo_one_pi_zmod hp hk hmono hgt)]
  exact not_or.mpr ⟨hbot, htop⟩

/-! ### 5. Tail Factor Subgroup `piTail`, Order-`p` Counts, and Tail Criteria -/

private lemma cast_apply {ι : Type*} (G : ι → Type*) {a b : ι} (h : a = b) (f : ∀ i, G i) :
    cast (congrArg G h) (f a) = f b := by subst h; rfl

private lemma cast_shift_apply {k r : ℕ} (G : Fin k → Type*) {j' j : Fin (k - r)} (hj : j' = j)
    (hG : G ⟨r + j'.1, by omega⟩ = G ⟨r + j.1, by omega⟩)
    (y : ∀ t : Fin (k - r), G ⟨r + t.1, by omega⟩) :
    cast hG (y j') = y j := by subst hj; cases hG; rfl

section PiTail
variable {k : ℕ} {G : Fin k → Type*} [∀ i, Group (G i)]

/-- The tail product subgroup `{x : ∀ i : Fin k, G i | ∀ i, (i : ℕ) < r → x i = 1}` vanishing on
the first `r` coordinates, representing `{1}^r × G_{r+1} × ⋯ × G_k`. -/
def piTail (r : ℕ) : Subgroup (∀ i : Fin k, G i) :=
  Subgroup.pi {i : Fin k | (i : ℕ) < r} fun _ ↦ ⊥

/-- Definitional presentation of `piTail`. -/
theorem piTail_def (r : ℕ) :
    piTail (G := G) r = Subgroup.pi {i : Fin k | (i : ℕ) < r} fun _ ↦ ⊥ := by rfl

/-- Membership criterion for `piTail r`: `x i = 1` for all `(i : ℕ) < r`. -/
@[simp, grind =]
theorem mem_piTail_iff {r : ℕ} {x : ∀ i : Fin k, G i} :
    x ∈ piTail r ↔ ∀ i : Fin k, (i : ℕ) < r → x i = 1 := by
  simp [piTail_def, Subgroup.mem_pi]

/-- At `r = 0`, `piTail 0` imposes no coordinate conditions and equals `⊤`. -/
@[simp]
theorem piTail_zero : piTail (G := G) 0 = ⊤ := by ext; simp

/-- When `k ≤ r`, all `k` coordinates vanish, so `piTail r = ⊥`. -/
theorem piTail_eq_bot_of_le {r : ℕ} (hr : k ≤ r) : piTail (G := G) r = ⊥ :=
  eq_bot_iff.mpr fun _ hx ↦ Subgroup.mem_bot.mpr (funext fun i ↦
    mem_piTail_iff.mp hx i (lt_of_lt_of_le i.isLt hr))

/-- Canonical group isomorphism between `↥(piTail r)` (`r ≤ k`) and the tail product
`∀ j : Fin (k - r), G ⟨r + j.1, _⟩`. -/
def piTailMulEquiv {r : ℕ} (hr : r ≤ k) :
    ↥(piTail (G := G) r) ≃* ∀ j : Fin (k - r), G ⟨r + j.1, by omega⟩ where
  toFun x j := (x : ∀ i : Fin k, G i) ⟨r + j.1, by omega⟩
  invFun y :=
    ⟨fun i ↦ if hi : (i : ℕ) < r then 1
      else cast (congrArg G (show (⟨r + ((i : ℕ) - r), by omega⟩ : Fin k) = i from
        Fin.ext (Nat.add_sub_of_le (Nat.not_lt.mp hi)))) (y ⟨(i : ℕ) - r, by omega⟩),
     mem_piTail_iff.mpr fun _ hi ↦ by simp only [hi, ↓reduceDIte]⟩
  left_inv x := Subtype.ext <| funext fun i ↦ by
    dsimp only; split_ifs with hi
    · exact (mem_piTail_iff.mp x.2 i hi).symm
    · exact cast_apply G (Fin.ext (Nat.add_sub_of_le (Nat.not_lt.mp hi))) x.1
  right_inv y := funext fun j ↦ by
    dsimp only; have hnot : ¬ (r + j.1 < r) := by omega
    simp only [hnot, ↓reduceDIte]
    exact cast_shift_apply G (Fin.ext (Nat.add_sub_cancel_left r j.1)) _ y
  map_mul' _ _ := rfl

/-- Definitional underlying function of `piTailMulEquiv`. -/
theorem piTailMulEquiv_def {r : ℕ} (hr : r ≤ k) :
    (piTailMulEquiv (G := G) hr :
        ↥(piTail (G := G) r) → ∀ j : Fin (k - r), G ⟨r + j.1, by omega⟩) =
      fun (x : ↥(piTail (G := G) r)) (j : Fin (k - r)) ↦
        (x : ∀ i : Fin k, G i) ⟨r + j.1, by omega⟩ := by rfl

/-- Evaluation of `piTailMulEquiv` shifts the coordinate index by `r`. -/
@[simp, grind =]
theorem piTailMulEquiv_apply {r : ℕ} (hr : r ≤ k)
    (x : ↥(piTail (G := G) r)) (j : Fin (k - r)) :
    piTailMulEquiv hr x j = (x : ∀ i : Fin k, G i) ⟨r + j.1, by omega⟩ := by rfl

/-- Evaluation of `(piTailMulEquiv hr).symm` extends by `1` on coordinates `< r`. -/
@[simp, grind =]
theorem piTailMulEquiv_symm_apply {r : ℕ} (hr : r ≤ k)
    (y : ∀ j : Fin (k - r), G ⟨r + j.1, by omega⟩) (i : Fin k) :
    ((piTailMulEquiv hr).symm y : ∀ i : Fin k, G i) i =
      if hi : (i : ℕ) < r then 1
      else cast (congrArg G (show (⟨r + ((i : ℕ) - r), by omega⟩ : Fin k) = i from
        Fin.ext (Nat.add_sub_of_le (Nat.not_lt.mp hi)))) (y ⟨(i : ℕ) - r, by omega⟩) := by rfl

end PiTail

private lemma natCard_subgroupOf_of_le {G : Type*} [Group G] {K H : Subgroup G} (hle : K ≤ H) :
    Nat.card ↥(K.subgroupOf H) = Nat.card ↥K :=
  Nat.card_congr ⟨fun x ↦ ⟨x.1.1, x.2⟩, fun y ↦ ⟨⟨y.1, hle y.2⟩, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma eq_bot_or_eq_of_le_of_natCard_prime {G : Type*} [Group G] {K H : Subgroup G}
    {p : ℕ} (hp : p.Prime) (hle : K ≤ H) (hcard : Nat.card H = p) :
    K = ⊥ ∨ K = H := by
  have : Finite H := Nat.finite_of_card_ne_zero (hcard ▸ hp.ne_zero)
  have hdvd : Nat.card ↥(K.subgroupOf H) ∣ p := hcard ▸ (K.subgroupOf H).card_subgroup_dvd_card
  rw [natCard_subgroupOf_of_le hle] at hdvd
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp'
  exacts [Or.inl (Subgroup.card_eq_one.mp h1),
    Or.inr (Subgroup.eq_of_le_of_card_ge hle (by rw [hp', hcard]))]

/-- In `G = ∀ i : Fin k, Multiplicative (ZMod (p ^ α i))` (`p` prime), a subgroup `H` of prime
order `p` is isolated in `G` if and only if `H` is contained in no cyclic subgroup `K ≤ G` of
order `p ^ s` with `s ≥ 2`. -/
theorem isIsolated_iff_forall_isCyclic_pow_two_not_le_of_card_eq_prime {p : ℕ} (hp : p.Prime)
    {k : ℕ} {α : Fin k → ℕ}
    {H : Subgroup (∀ i : Fin k, Multiplicative (ZMod (p ^ α i)))} (hcard : Nat.card H = p) :
    H.IsIsolated ↔
      ∀ K : Subgroup (∀ i : Fin k, Multiplicative (ZMod (p ^ α i))),
        IsCyclic K → (∃ s ≥ 2, Nat.card K = p ^ s) → ¬ (H ≤ K) := by
  have := finite_pi_zmod hp α
  refine ⟨fun hiso K hcyc ⟨s, hs2, hKcard⟩ hHK ↦ ?_, fun hno ↦ ?_⟩
  · obtain ⟨⟨x, hxK⟩, hgen⟩ := hcyc.exists_generator
    have hK_eq : K = Subgroup.zpowers x := le_antisymm
      (fun g hg ↦ let ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hgen ⟨g, hg⟩);
        ⟨n, congrArg Subtype.val hn⟩) (Subgroup.zpowers_le.mpr hxK)
    have hx_notMem : x ∉ H := fun hxH ↦ by
      have hle_card := Subgroup.card_le_of_le (hK_eq ▸ Subgroup.zpowers_le.mpr hxH)
      rw [hKcard, hcard] at hle_card
      exact (pow_one p ▸ Nat.pow_lt_pow_right hp.one_lt (by omega : 1 < s)).not_ge hle_card
    have hH_bot : H = ⊥ := (inf_eq_right.mpr hHK).symm.trans
      (hK_eq ▸ (Subgroup.isIsolated_iff.mp hiso x).resolve_left hx_notMem)
    rw [hH_bot, Subgroup.card_bot] at hcard; exact hp.ne_one hcard.symm
  · rw [Subgroup.isIsolated_iff]; intro x
    by_cases hxH : x ∈ H
    · exact Or.inl hxH
    · refine Or.inr ?_
      rcases eq_bot_or_eq_of_le_of_natCard_prime hp inf_le_right hcard with hbot | hEq
      · exact hbot
      · exfalso
        have hHK : H ≤ Subgroup.zpowers x := inf_eq_right.mp hEq
        obtain ⟨s, _, hKs⟩ := (Nat.dvd_prime_pow hp).mp
          (natCard_pi_zmod hp α ▸ (Subgroup.zpowers x).card_subgroup_dvd_card)
        have hs_ge1 : 1 ≤ s := by
          have hle_card := Subgroup.card_le_of_le hHK; rw [hcard, hKs] at hle_card
          by_contra hs0; rw [(by omega : s = 0), pow_zero] at hle_card
          exact hp.one_lt.not_ge hle_card
        have hs_ne1 : s ≠ 1 := fun hs1 ↦ by
          rw [hs1, pow_one] at hKs
          exact hxH (Subgroup.eq_of_le_of_card_ge hHK (by rw [hcard, hKs]) ▸ Subgroup.mem_zpowers x)
        exact hno (Subgroup.zpowers x) inferInstance ⟨s, by omega, hKs⟩ hHK

private lemma top_agemo_one_le_piTail {p : ℕ} {k r : ℕ} {α : Fin k → ℕ}
    (hone : ∀ i : Fin k, (i : ℕ) < r → α i = 1) :
    (⊤ : Subgroup (∀ i : Fin k, Multiplicative (ZMod (p ^ α i)))).agemo p 1 ≤
      piTail r := by
  rw [Subgroup.agemo_le_iff]; intro x _
  rw [mem_piTail_iff]; intro i hi
  rw [pow_one, Pi.pow_apply, ← ofAdd_toAdd (x i), ← ofAdd_nsmul,
    ← Nat.cast_smul_eq_nsmul (ZMod (p ^ α i)) p (Multiplicative.toAdd (x i))]
  have hp0 : (p : ZMod (p ^ α i)) = 0 :=
    (ZMod.natCast_eq_zero_iff p (p ^ α i)).mpr (by rw [hone i hi, pow_one])
  rw [hp0, zero_smul, ofAdd_zero]

/-- Under `1 = α_0 = ⋯ = α_{r - 1} < α_r ≤ ⋯ ≤ α_{k - 1}`, a subgroup `H` of prime order `p` in
`G = ∀ i : Fin k, Multiplicative (ZMod (p ^ α i))` is isolated if and only if `¬ (H ≤ piTail r)`,
equivalently `H ≠ H'` for every subgroup `H' ≤ piTail r` of order `p`. -/
theorem isIsolated_iff_not_le_piTail_of_card_eq_prime {p : ℕ} (hp : p.Prime) {k r : ℕ}
    (hr : r ≤ k) {α : Fin k → ℕ} (hmono : Monotone α)
    (hone : ∀ i : Fin k, (i : ℕ) < r → α i = 1) (hgt : ∀ i : Fin k, r ≤ (i : ℕ) → 1 < α i)
    {H : Subgroup (∀ i : Fin k, Multiplicative (ZMod (p ^ α i)))} (hcard : Nat.card H = p) :
    (H.IsIsolated ↔ ¬ (H ≤ piTail r)) ∧
      (H.IsIsolated ↔
        ∀ H' : Subgroup (∀ i : Fin k, Multiplicative (ZMod (p ^ α i))),
          H' ≤ piTail r → Nat.card H' = p → H ≠ H') := by
  have := finite_pi_zmod hp α
  have hiff1 : H.IsIsolated ↔ ¬ (H ≤ piTail r) := by
    refine ⟨fun hiso hle ↦ ?_, fun hnot_le ↦ ?_⟩
    · rcases eq_or_lt_of_le hr with rfl | hr_lt
      · rw [piTail_eq_bot_of_le le_rfl, le_bot_iff] at hle
        rw [hle, Subgroup.card_bot] at hcard; exact hp.ne_one hcard.symm
      · let β : Fin (k - r) → ℕ := fun j ↦ α ⟨r + j.1, by omega⟩
        have hmono_β : Monotone β := fun j₁ j₂ hj ↦
          hmono (Fin.mk_le_mk.mpr (Nat.add_le_add_left hj r))
        have hgt_β : 1 < β ⟨0, by omega⟩ := by simpa only [β, add_zero] using hgt ⟨r, hr_lt⟩ le_rfl
        let A := piTail (G := fun i : Fin k ↦ Multiplicative (ZMod (p ^ α i))) r
        let B := ∀ j : Fin (k - r), Multiplicative (ZMod (p ^ β j))
        let e : ↥A ≃* B := piTailMulEquiv hr
        let L : Subgroup B := (H.subgroupOf A).map (e : ↥A →* B)
        have hL_iso : L.IsIsolated :=
          (Subgroup.isIsolated_map_mulEquiv_iff e).mpr (hiso.subgroupOf A)
        have hL_card : Nat.card L = p := by
          rw [Subgroup.card_map_of_injective e.injective, natCard_subgroupOf_of_le hle, hcard]
        have hL_bot : L ≠ ⊥ := fun hb ↦ by
          rw [hb, Subgroup.card_bot] at hL_card; exact hp.ne_one hL_card.symm
        have hL_top : L ≠ ⊤ := fun ht ↦ by
          have htop_card : Nat.card L = p ^ ∑ j : Fin (k - r), β j := by
            rw [ht, Subgroup.card_top, natCard_pi_zmod hp β]
          have hsum_ge2 : 2 ≤ ∑ j : Fin (k - r), β j :=
            le_trans hgt_β (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ (⟨0, by omega⟩ : Fin (k - r))))
          exact (pow_one p ▸ Nat.pow_lt_pow_right hp.one_lt (by omega : 1 < ∑ j, β j)).ne
            (hL_card.symm.trans htop_card)
        exact not_isIsolated_of_ne_bot_of_ne_top_pi_zmod hp (by omega) hmono_β hgt_β
          hL_bot hL_top hL_iso
    · rw [(isPGroup_pi_zmod hp α).isIsolated_iff_eq_top_or_inf_top_agemo_one_eq_bot hp]
      refine Or.inr ?_
      rcases eq_bot_or_eq_of_le_of_natCard_prime hp inf_le_left hcard with hbot | hEq
      exacts [hbot, (hnot_le ((inf_eq_left.mp hEq).trans (top_agemo_one_le_piTail hone))).elim]
  exact ⟨hiff1, hiff1.trans ⟨fun hnot H' hH' _ hEq ↦ hnot (hEq ▸ hH'),
    fun hall hle ↦ hall H hle hcard rfl⟩⟩

private lemma natCard_subgroup_card_eq_prime_of_natCard_pow_eq_one {G : Type*} [Group G]
    [Finite G] {p n : ℕ} (hp : p.Prime) (hpow : Nat.card {x : G // x ^ p = 1} = n) :
    Nat.card {H : Subgroup G // Nat.card H = p} = (n - 1) / (p - 1) := by
  classical
  let _ := Fintype.ofFinite G
  let S : Finset G := Finset.univ.filter (fun x : G ↦ orderOf x = p)
  have hpow_set : Finset.univ.filter (fun x : G ↦ x ^ p = 1) = insert (1 : G) S := by
    ext x; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      ← orderOf_dvd_iff_pow_eq_one, Nat.dvd_prime hp, orderOf_eq_one_iff]
  have h1_notMem : (1 : G) ∉ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, orderOf_one]; exact hp.ne_one.symm
  have hpow_card : (Finset.univ.filter (fun x : G ↦ x ^ p = 1)).card = n := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hpow]
  have hS_card : S.card = n - 1 := by
    rw [hpow_set, Finset.card_insert_of_notMem h1_notMem] at hpow_card; omega
  let T := {H : Subgroup G // Nat.card H = p}
  let _ := Fintype.ofFinite T
  let f : G → Subgroup G := Subgroup.zpowers
  have hmaps : ∀ x ∈ S, f x ∈ (Finset.univ : Finset T).map ⟨Subtype.val, Subtype.val_injective⟩ :=
    fun x hx ↦ Finset.mem_map.mpr
      ⟨⟨Subgroup.zpowers x, by rw [Nat.card_zpowers, (Finset.mem_filter.mp hx).2]⟩,
        Finset.mem_univ _, rfl⟩
  have hfib_sum := Finset.card_eq_sum_card_fiberwise hmaps
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk] at hfib_sum
  have hfib_each : ∀ H : T, (S.filter (fun x ↦ f x = H.1)).card = p - 1 := fun ⟨H, hH⟩ ↦ by
    have hfilt : S.filter (fun x ↦ f x = H) =
        (Finset.univ.filter (fun x : G ↦ x ∈ H)).erase 1 := by
      ext x; simp only [S, f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
      refine ⟨fun ⟨hord, hzp⟩ ↦ ⟨fun hx1 ↦ hp.ne_one (by rw [← hord, hx1, orderOf_one]),
          hzp ▸ Subgroup.mem_zpowers x⟩, fun ⟨hne1, hxH⟩ ↦ ?_⟩
      rcases eq_bot_or_eq_of_le_of_natCard_prime hp (Subgroup.zpowers_le.mpr hxH) hH with hbot | hEq
      exacts [(hne1 (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers x))).elim,
        ⟨by rw [← Nat.card_zpowers, hEq, hH], hEq⟩]
    have hH_card : (Finset.univ.filter (fun x : G ↦ x ∈ H)).card = p := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact hH
    rw [hfilt, Finset.card_erase_of_mem (by simp [H.one_mem]), hH_card]
  rw [Finset.sum_congr rfl (fun H _ ↦ hfib_each H), Finset.sum_const, smul_eq_mul,
    Finset.card_univ, ← Nat.card_eq_fintype_card, hS_card] at hfib_sum
  rw [hfib_sum, Nat.mul_div_cancel _ (by have := hp.two_le; omega)]

/-- For prime `p` and exponents `α : Fin k → ℕ` with `1 ≤ α i` for all `i`, the finite abelian
`p`-group `∀ i : Fin k, Multiplicative (ZMod (p ^ α i))` has `(p ^ k - 1) / (p - 1)` subgroups of
order `p`. -/
theorem natCard_subgroup_card_eq_prime_pi_zmod {p : ℕ} (hp : p.Prime) {k : ℕ} {α : Fin k → ℕ}
    (hpos : ∀ i, 1 ≤ α i) :
    Nat.card {H : Subgroup (∀ i : Fin k, Multiplicative (ZMod (p ^ α i))) // Nat.card H = p} =
      (p ^ k - 1) / (p - 1) := by
  have := finite_pi_zmod hp α
  have hpow :
      Nat.card {x : ∀ i : Fin k, Multiplicative (ZMod (p ^ α i)) // x ^ p = 1} = p ^ k := by
    have h := Nat.card_pow_eq_one_pi_zmod_prime_pow hp α 1; rw [pow_one] at h
    rw [h, Finset.sum_congr rfl (fun i _ ↦ min_eq_left (hpos i)), Finset.sum_const,
      smul_eq_mul, mul_one, Finset.card_fin]
  exact natCard_subgroup_card_eq_prime_of_natCard_pow_eq_one hp hpow

/-- When `r ≤ k` and `1 < α i` for all `r ≤ i`, the tail subgroup `piTail r` inside
`G = ∀ i : Fin k, Multiplicative (ZMod (p ^ α i))` (`p` prime) contains
`(p ^ (k - r) - 1) / (p - 1)` subgroups of order `p`. -/
theorem natCard_subgroup_le_piTail_card_eq_prime {p : ℕ} (hp : p.Prime) {k r : ℕ} (hr : r ≤ k)
    {α : Fin k → ℕ} (hgt : ∀ i : Fin k, r ≤ (i : ℕ) → 1 < α i) :
    Nat.card {H : Subgroup (∀ i : Fin k, Multiplicative (ZMod (p ^ α i))) //
        H ≤ piTail r ∧ Nat.card H = p} =
      (p ^ (k - r) - 1) / (p - 1) := by
  let G := ∀ i : Fin k, Multiplicative (ZMod (p ^ α i))
  let A := piTail (G := fun i : Fin k ↦ Multiplicative (ZMod (p ^ α i))) r
  let β : Fin (k - r) → ℕ := fun j ↦ α ⟨r + j.1, by omega⟩
  let B := ∀ j : Fin (k - r), Multiplicative (ZMod (p ^ β j))
  let e : ↥A ≃* B := piTailMulEquiv hr
  let eqv : {H : Subgroup G // H ≤ A ∧ Nat.card H = p} ≃ {K : Subgroup B // Nat.card K = p} :=
    { toFun := fun H ↦ ⟨(H.1.subgroupOf A).map e.toMonoidHom, by
        rw [Subgroup.card_map_of_injective e.injective, natCard_subgroupOf_of_le H.2.1, H.2.2]⟩
      invFun := fun K ↦ ⟨(K.1.map e.symm.toMonoidHom).map A.subtype, fun _ ⟨a, _, ha⟩ ↦ ha ▸ a.2,
        by rw [Subgroup.card_map_of_injective A.subtype_injective,
            Subgroup.card_map_of_injective e.symm.injective, K.2]⟩
      left_inv := fun ⟨H, hle, _⟩ ↦ Subtype.ext <| by
        ext x; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype,
          MulEquiv.coe_toMonoidHom]
        refine ⟨?_, fun hx ↦ ⟨⟨x, hle hx⟩, ⟨e ⟨x, hle hx⟩, ⟨⟨x, hle hx⟩, hx, rfl⟩,
          e.symm_apply_apply _⟩, rfl⟩⟩
        rintro ⟨a, ⟨b, ⟨c, hcH, hcb⟩, hba⟩, hax⟩
        rw [← hcb, e.symm_apply_apply] at hba; rw [← hax, ← hba]; exact hcH
      right_inv := fun ⟨K, _⟩ ↦ Subtype.ext <| by
        ext y; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype,
          MulEquiv.coe_toMonoidHom]
        refine ⟨?_, fun hy ↦ ⟨e.symm y, ⟨e.symm y, ⟨y, hy, rfl⟩, rfl⟩, e.apply_symm_apply y⟩⟩
        rintro ⟨a, ⟨a', ⟨b, hbK, hba'⟩, ha'a⟩, hay⟩
        rw [← hay, ← A.subtype_injective ha'a, ← hba', e.apply_symm_apply]; exact hbK }
  rw [Nat.card_congr eqv]
  exact natCard_subgroup_card_eq_prime_pi_zmod hp
    (fun j ↦ (hgt ⟨r + j.1, by omega⟩ (Nat.le_add_right r j.1)).le)

private lemma prime_pow_geom_diff_div {p k r : ℕ} (hp : p.Prime) (hr : r ≤ k) :
    (p ^ k - 1) / (p - 1) - (p ^ (k - r) - 1) / (p - 1) =
      p ^ (k - r) * ((p ^ r - 1) / (p - 1)) := by
  have hdvd : ∀ n : ℕ, (p - 1) ∣ (p ^ n - 1) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      have hge1 : 1 ≤ p ^ n := Nat.one_le_pow n p hp.pos
      have hle : p ^ n ≤ p ^ n * p := Nat.le_mul_of_pos_right _ hp.pos
      exact ⟨p ^ n + c, by calc p ^ (n + 1) - 1
          = p ^ n * p - p ^ n + (p ^ n - 1) := by rw [pow_succ]; omega
        _ = (p - 1) * (p ^ n + c) := by rw [← Nat.mul_sub_one, hc]; ring⟩
  obtain ⟨q₁, hq₁⟩ := hdvd r; obtain ⟨q₂, hq₂⟩ := hdvd (k - r)
  have hp_pos : 0 < p - 1 := by have := hp.two_le; omega
  have hk_decomp : p ^ k - 1 = (p - 1) * (p ^ (k - r) * q₁ + q₂) := by
    have hk_pow : p ^ k = p ^ (k - r) * p ^ r := by rw [← pow_add, Nat.sub_add_cancel hr]
    have hge_r : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
    have hge_kr : 1 ≤ p ^ (k - r) := Nat.one_le_pow (k - r) p hp.pos
    have hle : p ^ (k - r) ≤ p ^ (k - r) * p ^ r := Nat.le_mul_of_pos_right _ hge_r
    calc p ^ k - 1
        = p ^ (k - r) * p ^ r - p ^ (k - r) + (p ^ (k - r) - 1) := by rw [hk_pow]; omega
      _ = (p - 1) * (p ^ (k - r) * q₁ + q₂) := by rw [← Nat.mul_sub_one, hq₁, hq₂]; ring
  rw [hq₁, hq₂, hk_decomp, Nat.mul_div_cancel_left _ hp_pos,
    Nat.mul_div_cancel_left _ hp_pos, Nat.mul_div_cancel_left _ hp_pos, Nat.add_sub_cancel]

/-- Under `1 = α_0 = ⋯ = α_{r - 1} < α_r ≤ ⋯ ≤ α_{k - 1}`, the number of isolated subgroups of
prime order `p` in `G = ∀ i : Fin k, Multiplicative (ZMod (p ^ α i))` equals
`(p ^ k - 1) / (p - 1) - (p ^ (k - r) - 1) / (p - 1) = p ^ (k - r) * ((p ^ r - 1) / (p - 1))`. -/
theorem natCard_isolated_subgroup_card_eq_prime_pi_zmod {p : ℕ} (hp : p.Prime) {k r : ℕ}
    (hr : r ≤ k) {α : Fin k → ℕ} (hmono : Monotone α)
    (hone : ∀ i : Fin k, (i : ℕ) < r → α i = 1) (hgt : ∀ i : Fin k, r ≤ (i : ℕ) → 1 < α i) :
    Nat.card {H : Subgroup (∀ i : Fin k, Multiplicative (ZMod (p ^ α i))) //
        Nat.card H = p ∧ H.IsIsolated} =
      (p ^ k - 1) / (p - 1) - (p ^ (k - r) - 1) / (p - 1) ∧
      (p ^ k - 1) / (p - 1) - (p ^ (k - r) - 1) / (p - 1) =
        p ^ (k - r) * ((p ^ r - 1) / (p - 1)) := by
  classical
  let G := ∀ i : Fin k, Multiplicative (ZMod (p ^ α i))
  have := finite_pi_zmod hp α
  let _ := Fintype.ofFinite (Subgroup G)
  have hpos : ∀ i : Fin k, 1 ≤ α i := fun i ↦
    if hi : (i : ℕ) < r then (hone i hi).ge else (hgt i (Nat.not_lt.mp hi)).le
  let U : Finset (Subgroup G) := Finset.univ.filter (fun H ↦ Nat.card H = p)
  have hU_card : U.card = (p ^ k - 1) / (p - 1) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact natCard_subgroup_card_eq_prime_pi_zmod hp hpos
  have htail_card : (U.filter (· ≤ piTail r)).card = (p ^ (k - r) - 1) / (p - 1) := by
    have heq : U.filter (· ≤ piTail r) =
        Finset.univ.filter (fun H : Subgroup G ↦ H ≤ piTail r ∧ Nat.card H = p) := by
      ext H; simp [U, and_comm]
    rw [heq, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact natCard_subgroup_le_piTail_card_eq_prime hp hr hgt
  have hiso_set : Finset.univ.filter (fun H : Subgroup G ↦ Nat.card H = p ∧ H.IsIsolated) =
      U \ U.filter (· ≤ piTail r) := by
    ext H; simp only [U, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hH, hiso⟩ ↦ ⟨hH, fun ⟨_, hle⟩ ↦
        (isIsolated_iff_not_le_piTail_of_card_eq_prime hp hr hmono hone hgt hH).1.mp hiso hle⟩,
      fun ⟨hH, hnot⟩ ↦ ⟨hH,
        (isIsolated_iff_not_le_piTail_of_card_eq_prime hp hr hmono hone hgt hH).1.mpr
          fun hle ↦ hnot ⟨hH, hle⟩⟩⟩
  have hsum := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (· ≤ piTail r) U)
  rw [hU_card, htail_card, ← hiso_set, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card] at hsum
  exact ⟨eq_tsub_of_add_eq hsum, prime_pow_geom_diff_div hp hr⟩

private lemma exists_subgroup_le_card_eq_prime_of_ne_bot {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) {K : Subgroup G} (hne : K ≠ ⊥) :
    ∃ H' : Subgroup G, H' ≤ K ∧ Nat.card H' = p := by
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial K := by
    obtain ⟨g, hgK, hg1⟩ : ∃ g ∈ K, g ≠ 1 := by
      by_contra hall; push Not at hall
      exact hne (eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr (hall x hx))
    exact ⟨⟨1, K.one_mem⟩, ⟨g, hgK⟩, fun h ↦ hg1 (congrArg Subtype.val h).symm⟩
  have hK : IsPGroup p K := hG.to_subgroup K
  obtain ⟨z, -, hz_ord⟩ := hK.exists_mem_center_orderOf_eq_prime
  exact ⟨Subgroup.zpowers (z : G), Subgroup.zpowers_le.mpr z.2, by
    rw [Nat.card_zpowers, Subgroup.orderOf_coe, hz_ord]⟩

/-- Under `1 = α_0 = ⋯ = α_{r - 1} < α_r ≤ ⋯ ≤ α_{k - 1}`, an arbitrary subgroup `H` of
`G = ∀ i : Fin k, Multiplicative (ZMod (p ^ α i))` (`p` prime) is isolated if and only if either
`H = ⊤` or `H` contains none of the order-`p` subgroups of `piTail r`. -/
theorem isIsolated_iff_eq_top_or_forall_le_piTail_card_eq_prime_not_le {p : ℕ} (hp : p.Prime)
    {k r : ℕ} (hr : r ≤ k) {α : Fin k → ℕ} (hmono : Monotone α)
    (hone : ∀ i : Fin k, (i : ℕ) < r → α i = 1) (hgt : ∀ i : Fin k, r ≤ (i : ℕ) → 1 < α i)
    (H : Subgroup (∀ i : Fin k, Multiplicative (ZMod (p ^ α i)))) :
    H.IsIsolated ↔
      H = ⊤ ∨
        ∀ H' : Subgroup (∀ i : Fin k, Multiplicative (ZMod (p ^ α i))),
          H' ≤ piTail r → Nat.card H' = p → ¬ (H' ≤ H) := by
  have := finite_pi_zmod hp α
  have hG := isPGroup_pi_zmod hp α
  refine ⟨fun hiso ↦ ?_, ?_⟩
  · by_cases htop : H = ⊤
    · exact Or.inl htop
    · refine Or.inr fun H' hH'tail hH'card hH'le ↦ ?_
      have hdisj : H ⊓ (⊤ : Subgroup _).agemo p 1 = ⊥ :=
        (hG.isIsolated_iff_eq_top_or_inf_top_agemo_one_eq_bot hp).mp hiso |>.resolve_left htop
      have hH'_iso : H'.IsIsolated :=
        (hG.isIsolated_iff_eq_top_or_inf_top_agemo_one_eq_bot hp).mpr
          (Or.inr (le_bot_iff.mp ((inf_le_inf_right _ hH'le).trans hdisj.le)))
      exact (isIsolated_iff_not_le_piTail_of_card_eq_prime hp hr hmono hone hgt hH'card).1.mp
        hH'_iso hH'tail
  · rintro (rfl | hall)
    · exact Subgroup.isIsolated_top
    · rw [hG.isIsolated_iff_eq_top_or_inf_top_agemo_one_eq_bot hp]; refine Or.inr ?_
      by_contra hne_bot
      obtain ⟨H', hH'le, hH'card⟩ := exists_subgroup_le_card_eq_prime_of_ne_bot hp hG hne_bot
      exact hall H' (hH'le.trans (inf_le_right.trans (top_agemo_one_le_piTail hone))) hH'card
        (hH'le.trans inf_le_left)

/-! ### 6. Repaired Tail-Intersection Criterion, Primary Classification, and Witness -/

/-- On `α = ![1, 2]`, `G = ∀ i : Fin 2, Multiplicative (ZMod (2 ^ α i))`, and `r = 1`, `α` is
monotone with `α 0 = 1` and `1 < α 1`, the improper subgroup `⊤ : Subgroup G` is isolated, yet
`(⊤ : Subgroup G) ⊓ piTail 1 ≠ ⊥`. -/
theorem isIsolated_top_and_inf_piTail_ne_bot_zmod_two_four :
    let α : Fin 2 → ℕ := ![1, 2]
    let G := ∀ i : Fin 2, Multiplicative (ZMod (2 ^ α i))
    Monotone α ∧ α 0 = 1 ∧ 1 < α 1 ∧
      (⊤ : Subgroup G).IsIsolated ∧ (⊤ : Subgroup G) ⊓ piTail 1 ≠ ⊥ := by
  intro α G
  have hmono : Monotone α := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> revert hij <;> decide
  have hne_bot : (⊤ : Subgroup G) ⊓ piTail 1 ≠ ⊥ := fun hbot ↦ by
    let x : G := Pi.mulSingle 1 (Multiplicative.ofAdd 1)
    have hx_mem : x ∈ (⊤ : Subgroup G) ⊓ piTail 1 :=
      ⟨Subgroup.mem_top x, mem_piTail_iff.mpr fun i hi ↦ by
        obtain rfl : i = 0 := Fin.ext (by omega); simp [x]⟩
    have hx1 : ((1 : ℕ) : ZMod (2 ^ α 1)) = 0 := by
      have h1 : x 1 = 1 := congr_fun (Subgroup.mem_bot.mp (hbot ▸ hx_mem)) 1
      simpa only [x, Pi.mulSingle_eq_same, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff,
        Nat.cast_one] using h1
    have hdvd : 2 ^ α 1 ∣ 1 := (ZMod.natCast_eq_zero_iff 1 (2 ^ α 1)).mp hx1
    rw [(by decide : α 1 = 2)] at hdvd; omega
  exact ⟨hmono, rfl, by decide, Subgroup.isIsolated_top, hne_bot⟩

/-- Under `1 = α_0 = ⋯ = α_{r - 1} < α_r ≤ ⋯ ≤ α_{k - 1}`, a proper subgroup `H ≠ ⊤` of
`G = ∀ i : Fin k, Multiplicative (ZMod (p ^ α i))` (`p` prime) is isolated if and only if
`H ⊓ piTail r = ⊥`. -/
theorem isIsolated_iff_inf_piTail_eq_bot_of_ne_top {p : ℕ} (hp : p.Prime) {k r : ℕ} (hr : r ≤ k)
    {α : Fin k → ℕ} (hmono : Monotone α) (hone : ∀ i : Fin k, (i : ℕ) < r → α i = 1)
    (hgt : ∀ i : Fin k, r ≤ (i : ℕ) → 1 < α i)
    {H : Subgroup (∀ i : Fin k, Multiplicative (ZMod (p ^ α i)))} (hne : H ≠ ⊤) :
    H.IsIsolated ↔ H ⊓ piTail r = ⊥ := by
  have := finite_pi_zmod hp α
  have hG := isPGroup_pi_zmod hp α
  rw [isIsolated_iff_eq_top_or_forall_le_piTail_card_eq_prime_not_le hp hr hmono hone hgt H,
    or_iff_right hne]
  refine ⟨fun hall ↦ ?_, fun hbot H' hH'tail hH'card hH'le ↦ ?_⟩
  · by_contra hne_bot
    obtain ⟨H', hH'le, hH'card⟩ := exists_subgroup_le_card_eq_prime_of_ne_bot hp hG hne_bot
    exact hall H' (hH'le.trans inf_le_right) hH'card (hH'le.trans inf_le_left)
  · have hH'_bot : H' = ⊥ := le_bot_iff.mp ((le_inf hH'le hH'tail).trans hbot.le)
    rw [hH'_bot, Subgroup.card_bot] at hH'card; exact hp.ne_one hH'card.symm

/-- When `0 < k`, `α : Fin k → ℕ` is monotone, and `1 < α ⟨0, hk⟩`, a subgroup `H` of
`∀ i : Fin k, Multiplicative (ZMod (p ^ α i))` (`p` prime) is isolated if and only if `H = ⊥` or
`H = ⊤`. -/
theorem isIsolated_iff_eq_bot_or_eq_top_pi_zmod {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 0 < k)
    {α : Fin k → ℕ} (hmono : Monotone α) (hgt : 1 < α ⟨0, hk⟩)
    (H : Subgroup (∀ i : Fin k, Multiplicative (ZMod (p ^ α i)))) :
    H.IsIsolated ↔ H = ⊥ ∨ H = ⊤ := by
  refine ⟨fun hiso ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  by_contra hnot; rcases not_or.mp hnot with ⟨hbot, htop⟩
  exact not_isIsolated_of_ne_bot_of_ne_top_pi_zmod hp hk hmono hgt hbot htop hiso

/-- Under `1 = α_0 = ⋯ = α_{r - 1} < α_r ≤ ⋯ ≤ α_{k - 1}`, a subgroup `H` of
`∀ i : Fin k, Multiplicative (ZMod (p ^ α i))` (`p` prime) is isolated if and only if `H = ⊤` or
`H ⊓ piTail r = ⊥`. -/
theorem isIsolated_iff_eq_top_or_inf_piTail_eq_bot {p : ℕ} (hp : p.Prime) {k r : ℕ} (hr : r ≤ k)
    {α : Fin k → ℕ} (hmono : Monotone α) (hone : ∀ i : Fin k, (i : ℕ) < r → α i = 1)
    (hgt : ∀ i : Fin k, r ≤ (i : ℕ) → 1 < α i)
    (H : Subgroup (∀ i : Fin k, Multiplicative (ZMod (p ^ α i)))) :
    H.IsIsolated ↔ H = ⊤ ∨ H ⊓ piTail r = ⊥ := by
  by_cases htop : H = ⊤
  · simp [htop]
  · rw [or_iff_right htop]
    exact isIsolated_iff_inf_piTail_eq_bot_of_ne_top hp hr hmono hone hgt htop

/-- Every subgroup `H` of the finite elementary abelian `p`-group
`Fin k → Multiplicative (ZMod p)` (`p` prime) is isolated. -/
theorem isIsolated_pi_zmod_prime {p : ℕ} (hp : p.Prime) {k : ℕ}
    (H : Subgroup (Fin k → Multiplicative (ZMod p))) : H.IsIsolated := by
  let e : (Fin k → Multiplicative (ZMod p)) ≃*
      (∀ i : Fin k, Multiplicative (ZMod (p ^ (fun _ : Fin k ↦ 1) i))) :=
    MulEquiv.piCongrRight fun _ ↦
      (ZMod.ringEquivCongr (pow_one p).symm).toAddEquiv.toMultiplicative
  rw [← Subgroup.isIsolated_map_mulEquiv_iff e,
    isIsolated_iff_eq_top_or_inf_piTail_eq_bot hp le_rfl monotone_const (fun _ _ ↦ rfl)
      (fun i hi ↦ absurd i.isLt (not_lt_of_ge hi)), piTail_eq_bot_of_le le_rfl]
  exact Or.inr (inf_bot_eq _)

/-- Concrete classification benchmark on
`G = ∀ i : Fin 3, Multiplicative (ZMod (3 ^ (![1, 1, 2] i)))` (`C_3 × C_3 × C_9`, order `81`,
with `p = 3`, `k = 3`, `r = 2`): verifies all hypotheses of the mixed-exponent classification,
confirms that `G` has `12` isolated subgroups of order `3`, and exhibits an explicit isolated
subgroup `H₉ = Subgroup.pi {(2 : Fin 3)} (fun _ ↦ ⊥)` of order `9` alongside a non-isolated
subgroup `H₃ = Subgroup.zpowers (Pi.mulSingle 2 (Multiplicative.ofAdd 3))` of order `3`. -/
theorem zmod_three_three_nine_classification_witness :
    let α : Fin 3 → ℕ := ![1, 1, 2]
    let G := ∀ i : Fin 3, Multiplicative (ZMod (3 ^ α i))
    let H₉ : Subgroup G := Subgroup.pi {(2 : Fin 3)} fun _ ↦ ⊥
    let H₃ : Subgroup G := Subgroup.zpowers (Pi.mulSingle 2 (Multiplicative.ofAdd 3))
    Nat.Prime 3 ∧ (2 ≤ 3) ∧ Monotone α ∧
      (∀ i : Fin 3, (i : ℕ) < 2 → α i = 1) ∧ (∀ i : Fin 3, 2 ≤ (i : ℕ) → 1 < α i) ∧
      Nat.card G = 81 ∧ Nat.card {H : Subgroup G // Nat.card H = 3 ∧ H.IsIsolated} = 12 ∧
      (Nat.card H₉ = 9 ∧ H₉.IsIsolated) ∧ (Nat.card H₃ = 3 ∧ ¬ H₃.IsIsolated) := by
  intro α G H₉ H₃
  have hle : 2 ≤ 3 := by decide
  have hmono : Monotone α := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> revert hij <;> decide
  have hone : ∀ i : Fin 3, (i : ℕ) < 2 → α i = 1 := fun i hi ↦ by
    fin_cases i <;> revert hi <;> decide
  have hgt : ∀ i : Fin 3, 2 ≤ (i : ℕ) → 1 < α i := fun i hi ↦ by
    fin_cases i <;> revert hi <;> decide
  have hcardG : Nat.card G = 81 := by
    rw [natCard_pi_zmod Nat.prime_three α, Fin.sum_univ_three,
      (by decide : α 0 = 1), (by decide : α 1 = 1), (by decide : α 2 = 2)]; norm_num
  have hcount : Nat.card {H : Subgroup G // Nat.card H = 3 ∧ H.IsIsolated} = 12 := by
    rw [(natCard_isolated_subgroup_card_eq_prime_pi_zmod Nat.prime_three hle hmono hone hgt).1]
    norm_num
  have hcardH₉ : Nat.card H₉ = 9 := by
    let inv₉ : Multiplicative (ZMod 3) × Multiplicative (ZMod 3) → G := fun y i ↦
      match i with | 0 => y.1 | 1 => y.2 | 2 => 1
    let eqv₉ : ↥H₉ ≃ Multiplicative (ZMod 3) × Multiplicative (ZMod 3) :=
      { toFun := fun x ↦ (x.1 0, x.1 1)
        invFun := fun y ↦ ⟨inv₉ y, fun i hi ↦ by
          rw [Set.mem_singleton_iff.mp hi]; exact Subgroup.mem_bot.mpr rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| funext fun i ↦ by
          have hx2 : x 2 = 1 := Subgroup.mem_bot.mp (hx 2 (Set.mem_singleton 2))
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
          exacts [rfl, rfl, hx2.symm]
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eqv₉, Nat.card_eq_fintype_card, Fintype.card_prod,
      Fintype.card_multiplicative, ZMod.card 3]
  have hisoH₉ : H₉.IsIsolated := by
    rw [isIsolated_iff_eq_top_or_inf_piTail_eq_bot Nat.prime_three hle hmono hone hgt]
    refine Or.inr (eq_bot_iff.mpr fun x ⟨hxH₉, hxTail⟩ ↦ Subgroup.mem_bot.mpr (funext fun i ↦ ?_))
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    exacts [mem_piTail_iff.mp hxTail 0 (by decide),
      mem_piTail_iff.mp hxTail 1 (by decide),
      Subgroup.mem_bot.mp (hxH₉ 2 (Set.mem_singleton 2))]
  let g : G := Pi.mulSingle 2 (Multiplicative.ofAdd 3)
  have hg_ne1 : g ≠ 1 := fun h ↦ by
    have h2 : g 2 = 1 := congr_fun h 2
    have hg2 : ((3 : ℕ) : ZMod (3 ^ α 2)) = 0 := by
      simpa only [g, Pi.mulSingle_eq_same, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff,
        Nat.cast_ofNat] using h2
    have hdvd : 3 ^ α 2 ∣ 3 := (ZMod.natCast_eq_zero_iff 3 (3 ^ α 2)).mp hg2
    rw [(by decide : α 2 = 2)] at hdvd; omega
  have hcardH₃ : Nat.card H₃ = 3 := by
    rw [Nat.card_zpowers]
    have hg3 : g ^ 3 = 1 := funext fun i ↦ by
      rw [Pi.pow_apply, Pi.one_apply]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · simp [g]
      · simp [g]
      · simp only [g, Pi.mulSingle_eq_same, ← ofAdd_nsmul, nsmul_eq_mul, ← ofAdd_zero,
          Multiplicative.ofAdd.injective.eq_iff]
        exact (ZMod.natCast_eq_zero_iff 9 (3 ^ α 2)).mpr (by rw [(by decide : α 2 = 2)]; decide)
    rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hg3) with h1 | h3
    exacts [(hg_ne1 (orderOf_eq_one_iff.mp h1)).elim, h3]
  have hnot_isoH₃ : ¬ H₃.IsIsolated := by
    rw [isIsolated_iff_eq_top_or_inf_piTail_eq_bot Nat.prime_three hle hmono hone hgt]
    rintro (htop | hbot)
    · have hc : Nat.card H₃ = 81 := by rw [htop, Subgroup.card_top, hcardG]
      omega
    · have hg_mem : g ∈ H₃ ⊓ piTail 2 :=
        ⟨Subgroup.mem_zpowers g, mem_piTail_iff.mpr fun i hi ↦
          Pi.mulSingle_eq_of_ne (fun h ↦ by subst h; omega) _⟩
      exact hg_ne1 (Subgroup.mem_bot.mp (hbot ▸ hg_mem))
  exact ⟨Nat.prime_three, hle, hmono, hone, hgt, hcardG, hcount, ⟨hcardH₉, hisoH₉⟩,
    ⟨hcardH₃, hnot_isoH₃⟩⟩

end Papers.arxiv_2102_04598

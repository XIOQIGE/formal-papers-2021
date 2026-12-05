module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Cameron, R. Raveendra Prathap, T.
   Tamizh Chelvam, "Subgroup sum graphs of finite abelian groups", arXiv:2111.05748,
   https://arxiv.org/abs/2111.05748, DOI: https://doi.org/10.1007/s00373-022-02515-w. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2111_05748.CliquesCocliques

import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Cliques, Cocliques, Chromatic Numbers, and Clique Covers for Prime Sum Graphs (Section 5.2)

This module specializes Section 5.1 to prime sum graphs $\Gamma_{G, pG}$ (`primeSumGraph G p` and
its extended counterpart $\Gamma^+_{G, pG}$), treating odd primes $p \neq 2$ (Section 5.2.1) and
the prime $p = 2$, i.e. the square graph $\Gamma_{sq}(G) = \Gamma_{G, 2G}$ (Section 5.2.2).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Section 5.2.1 (odd prime $p$): `twoTorsionCard_quotient_nsmulSubgroup_odd_prime`,
  `type2CosetCount_nsmulSubgroup_odd_prime`, `type3CosetCount_nsmulSubgroup_odd_prime`,
  `type1CosetCount_nsmulSubgroup_odd_prime`, `twoTorsionSubgroup_le_nsmulSubgroup_odd_prime`,
  `twoTorsionCard_nsmulSubgroup_odd_prime`,
  `twoTorsionCard_nsmulSubgroup_odd_prime_eq_card_iff`,
  `cliqueNum_extendedSubgroupSumGraph_nsmulSubgroup_odd_prime`,
  `chromaticNumber_extendedSubgroupSumGraph_nsmulSubgroup_odd_prime`,
  `indepNum_extendedSubgroupSumGraph_nsmulSubgroup_odd_prime`,
  `chromaticNumber_compl_extendedSubgroupSumGraph_nsmulSubgroup_odd_prime`,
  `cliqueNum_primeSumGraph_odd_prime`, `cliqueNum_primeSumGraph_odd_prime_of_pos_twoRank`,
  `cliqueNum_primeSumGraph_odd_prime_of_twoRank_zero`, `chromaticNumber_primeSumGraph_odd_prime`,
  `indepNum_primeSumGraph_odd_prime`, `chromaticNumber_compl_primeSumGraph_odd_prime`.
* Section 5.2.2 (prime $2$, square graph): `ulmInvariant_two_zero_le_pRank`,
  `twoTorsionCard_nsmulSubgroup_two`, `pRank_nsmulSubgroup_two`,
  `twoTorsionCard_quotient_nsmulSubgroup_two`, `type1CosetCount_nsmulSubgroup_two`,
  `type3CosetCount_nsmulSubgroup_two`, `type2CosetCount_nsmulSubgroup_two`,
  `twoTorsionCard_nsmulSubgroup_two_eq_card_iff`,
  `twoTorsionCard_nsmulSubgroup_two_eq_card_iff_exists`,
  `cliqueNum_extendedSubgroupSumGraph_nsmulSubgroup_two`,
  `chromaticNumber_extendedSubgroupSumGraph_nsmulSubgroup_two`,
  `indepNum_extendedSubgroupSumGraph_nsmulSubgroup_two`,
  `chromaticNumber_compl_extendedSubgroupSumGraph_nsmulSubgroup_two`,
  `cliqueNum_squareGraph`, `chromaticNumber_squareGraph`, `indepNum_squareGraph`,
  `chromaticNumber_compl_squareGraph`.

## Source correspondence

`main.tex` (`arXiv:2111.05748`), Section 5.2 (lines 264–293):
* Section 5.2.1 (`\subsubsection{Odd prime $p$}`, lines 267–277): odd-prime coset parameters,
  $s(pG) = 2^q$, elementary characterization $s(pG) = |pG| \iff G \cong C_2^q \times C_p^r$, and
  clique/independence/chromatic/clique-cover numbers of $\Gamma^+_{G, pG}$ and $\Gamma_{G, pG}$.
* Section 5.2.2 (`\subsubsection{The prime $2$}`, lines 278–293): Ulm-invariant formula
  $s(2G) = 2^{r - q}$ ($r = r_2(G)$, $q = u_2(0, G)$), coset counts $m_1 = 0$, $m_2 = 2^r - 2^q$,
  $m_3 = 2^q$, characterization $S(2G) = 2G \iff G \cong C_2^q \times C_4^{r-q}$, and
  unconditional clique/independence/chromatic/clique-cover numbers for $\Gamma^+_{G, 2G}$ and
  $\Gamma_{sq}(G)$.

## Formalization Notes

None in Section 5.2. Every formula in Section 5.2.2 holds unconditionally for all finite abelian
groups $G$ (including when $2G = \{0\}$).
-/

public section

namespace Papers.arxiv_2111_05748

open SimpleGraph

/-! ### 1. Group-splitting helpers for primary-decomposition characterizations -/

section ProductEquivHelpers

private def zmodAddEquivOfEq {a b : ℕ} (h : a = b) : ZMod a ≃+ ZMod b := by
  subst h
  exact AddEquiv.refl _

private def piFinCongr {n m : ℕ} (B : Type*) [AddCommGroup B] (h : n = m) :
    (Fin n → B) ≃+ (Fin m → B) := by
  subst h
  exact AddEquiv.refl _

private def piPartitionEquiv {ι : Type*} (A : ι → Type*) [∀ i, AddCommGroup (A i)]
    (P : ι → Prop) [DecidablePred P] :
    (∀ i : ι, A i) ≃+ (∀ i : {i : ι // P i}, A i.1) × (∀ i : {i : ι // ¬ P i}, A i.1) where
  toFun f := (fun i ↦ f i.1, fun i ↦ f i.1)
  invFun p i := if h : P i then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
  left_inv f := funext fun i ↦ by dsimp only; split_ifs <;> rfl
  right_inv p := Prod.ext
    (funext fun ⟨_, h⟩ ↦ by simp [h])
    (funext fun ⟨_, h⟩ ↦ by simp [h])
  map_add' _ _ := rfl

private noncomputable def piEquivFin {κ : Type*} [Finite κ] {B : Type*} [AddCommGroup B]
    {A : κ → Type*} [∀ i, AddCommGroup (A i)] (f : ∀ i, A i ≃+ B) :
    (∀ i : κ, A i) ≃+ (Fin (Nat.card κ) → B) :=
  let eκ : Fin (Nat.card κ) ≃ κ := (Finite.equivFinOfCardEq rfl).symm
  { toFun := fun x k ↦ f (eκ k) (x (eκ k))
    invFun := fun y i ↦ (f i).symm (y (eκ.symm i))
    left_inv := fun x ↦ funext fun i ↦ by
      have haux : ∀ j (_ : j = i), (f i).symm (f j (x j)) = x i := by
        rintro j rfl
        exact (f j).symm_apply_apply _
      exact haux _ (eκ.apply_symm_apply i)
    right_inv := fun y ↦ funext fun k ↦
      ((f (eκ k)).apply_symm_apply _).trans (congrArg y (eκ.symm_apply_apply k))
    map_add' := fun x₁ x₂ ↦ funext fun k ↦ map_add (f (eκ k)) _ _ }

private lemma twoTorsionCard_eq_card_iff_forall_two_nsmul {K : Type*} [AddCommGroup K]
    [Finite K] :
    twoTorsionCard K = Nat.card K ↔ ∀ x : K, (2 : ℕ) • x = 0 := by
  rw [twoTorsionCard_def]
  constructor
  · intro h x
    have htop : twoTorsionSubgroup K = ⊤ := AddSubgroup.eq_top_of_card_eq _ h
    have hx : x ∈ twoTorsionSubgroup K := by rw [htop]; trivial
    have hz : (2 : ℤ) • x = 0 := mem_twoTorsionSubgroup_iff.mp hx
    rwa [two_zsmul, ← two_nsmul] at hz
  · intro h
    have htop : twoTorsionSubgroup K = ⊤ := by
      rw [AddSubgroup.eq_top_iff']
      intro x
      rw [mem_twoTorsionSubgroup_iff, two_zsmul, ← two_nsmul]
      exact h x
    rw [htop, AddSubgroup.card_top]

end ProductEquivHelpers

/-! ### 2. Section 5.2.1 — Prime sum graphs for odd primes $p$ -/

section OddPrime

variable (G : Type*) [AddCommGroup G] [Finite G]

omit [Finite G] in
/-- For an odd prime $p$, the quotient $G / pG$ has $s(G / pG) = 1$ (no nontrivial $2$-torsion). -/
theorem twoTorsionCard_quotient_nsmulSubgroup_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    twoTorsionCard (G ⧸ AddCommGroup.nsmulSubgroup G p) = 1 := by
  have hbot : twoTorsionSubgroup (G ⧸ AddCommGroup.nsmulSubgroup G p) = ⊥ := by
    rw [AddSubgroup.eq_bot_iff_forall]
    intro q hq
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
    have h2 : (2 : ℕ) • (a : G ⧸ AddCommGroup.nsmulSubgroup G p) = 0 := by
      have hz := mem_twoTorsionSubgroup_iff.mp hq
      rwa [two_zsmul, ← two_nsmul] at hz
    have hpq : p • (a : G ⧸ AddCommGroup.nsmulSubgroup G p) = 0 := by
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      exact AddCommGroup.nsmul_mem_nsmulSubgroup p a
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have hp_eq : 2 * (p / 2) + 1 = p := by omega
    calc
      (a : G ⧸ AddCommGroup.nsmulSubgroup G p) =
          0 + (a : G ⧸ AddCommGroup.nsmulSubgroup G p) := (zero_add _).symm
      _ = (p / 2) • ((2 : ℕ) • (a : G ⧸ AddCommGroup.nsmulSubgroup G p)) +
            1 • (a : G ⧸ AddCommGroup.nsmulSubgroup G p) := by
          rw [h2, smul_zero, one_nsmul]
      _ = (2 * (p / 2) + 1) • (a : G ⧸ AddCommGroup.nsmulSubgroup G p) := by
          rw [add_nsmul, mul_comm 2 (p / 2), mul_nsmul']
      _ = p • (a : G ⧸ AddCommGroup.nsmulSubgroup G p) := by rw [hp_eq]
      _ = 0 := hpq
  rw [twoTorsionCard_def, hbot, AddSubgroup.card_bot]

/-- For an odd prime $p$, $pG$ has $m_2 = 0$ Type 2 cosets. -/
theorem type2CosetCount_nsmulSubgroup_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    type2CosetCount (AddCommGroup.nsmulSubgroup G p) = 0 := by
  have hs := type2_add_type3_eq_twoTorsionCard (AddCommGroup.nsmulSubgroup G p)
  rw [twoTorsionCard_quotient_nsmulSubgroup_odd_prime G hp hp2] at hs
  have hm3 := one_le_type3CosetCount (AddCommGroup.nsmulSubgroup G p)
  omega

/-- For an odd prime $p$, $pG$ has $m_3 = 1$ Type 3 coset. -/
theorem type3CosetCount_nsmulSubgroup_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    type3CosetCount (AddCommGroup.nsmulSubgroup G p) = 1 := by
  have hs := type2_add_type3_eq_twoTorsionCard (AddCommGroup.nsmulSubgroup G p)
  rw [twoTorsionCard_quotient_nsmulSubgroup_odd_prime G hp hp2] at hs
  have hm3 := one_le_type3CosetCount (AddCommGroup.nsmulSubgroup G p)
  omega

/-- For an odd prime $p$, $pG$ has $m_1 = p^{r_p(G)} - 1$ Type 1 cosets. -/
theorem type1CosetCount_nsmulSubgroup_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    type1CosetCount (AddCommGroup.nsmulSubgroup G p) = p ^ AddCommGroup.pRank G p - 1 := by
  have hsum := type1_add_type2_add_type3 (AddCommGroup.nsmulSubgroup G p)
  rw [card_quotient_nsmulSubgroup_prime G hp,
    type2CosetCount_nsmulSubgroup_odd_prime G hp hp2,
    type3CosetCount_nsmulSubgroup_odd_prime G hp hp2] at hsum
  omega

omit [Finite G] in
/-- For an odd prime $p$, every element of $S(G)$ lies in $pG$. -/
theorem twoTorsionSubgroup_le_nsmulSubgroup_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    twoTorsionSubgroup G ≤ AddCommGroup.nsmulSubgroup G p := by
  intro x hx
  have h2x : (2 : ℕ) • x = 0 := by
    have hz := mem_twoTorsionSubgroup_iff.mp hx
    rwa [two_zsmul, ← two_nsmul] at hz
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hp_eq : 2 * (p / 2) + 1 = p := by omega
  have hpx : p • x = x := by
    calc
      p • x = (2 * (p / 2) + 1) • x := by rw [hp_eq]
      _ = (2 * (p / 2)) • x + 1 • x := add_nsmul _ _ _
      _ = (p / 2) • ((2 : ℕ) • x) + x := by rw [mul_comm 2 (p / 2), mul_nsmul', one_nsmul]
      _ = x := by rw [h2x, smul_zero, zero_add]
  exact AddCommGroup.mem_nsmulSubgroup_iff.mpr ⟨x, hpx⟩

/-- For an odd prime $p$, $s(pG) = 2^{r_2(G)}$. -/
theorem twoTorsionCard_nsmulSubgroup_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    twoTorsionCard (AddCommGroup.nsmulSubgroup G p) = 2 ^ AddCommGroup.pRank G 2 := by
  have hm3 := type3CosetCount_mul_twoTorsionCard (AddCommGroup.nsmulSubgroup G p)
  rw [type3CosetCount_nsmulSubgroup_odd_prime G hp hp2, one_mul,
    twoTorsionCard_eq_pow_pRank G] at hm3
  exact hm3

/-- For an odd prime $p$, $s(pG) = |pG|$ if and only if
$G \cong (\mathbb{Z}/2\mathbb{Z})^q \times (\mathbb{Z}/p\mathbb{Z})^r$ where $q = r_2(G)$ and
$r = r_p(G)$. -/
theorem twoTorsionCard_nsmulSubgroup_odd_prime_eq_card_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    twoTorsionCard (AddCommGroup.nsmulSubgroup G p) =
        Nat.card (AddCommGroup.nsmulSubgroup G p) ↔
      Nonempty (G ≃+ (Fin (AddCommGroup.pRank G 2) → ZMod 2) ×
        (Fin (AddCommGroup.pRank G p) → ZMod p)) := by
  classical
  constructor
  · intro hcard
    have h2H : ∀ y : AddCommGroup.nsmulSubgroup G p, (2 : ℕ) • y = 0 :=
      twoTorsionCard_eq_card_iff_forall_two_nsmul.mp hcard
    have h2p : ∀ x : G, (2 * p) • x = 0 := by
      intro x
      have hy := congr_arg Subtype.val
        (h2H ⟨p • x, AddCommGroup.nsmul_mem_nsmulSubgroup p x⟩)
      simpa [mul_nsmul'] using hy
    obtain ⟨ι, ℓ, e, hfin, hℓ, he, ⟨iso⟩⟩ := AddCommGroup.exists_pi_zmod_prime_pow_pos_addEquiv G
    have : Finite ι := hfin
    have hmem : ∀ i : ι, (ℓ i = 2 ∨ ℓ i = p) ∧ e i = 1 := by
      intro i
      have : NeZero (ℓ i ^ e i) := ⟨pow_ne_zero _ (hℓ i).ne_zero⟩
      let x : ∀ j : ι, ZMod (ℓ j ^ e j) := Pi.single i (1 : ZMod (ℓ i ^ e i))
      have hx := congr_arg (fun g ↦ iso g i) (h2p (iso.symm x))
      have h0 : ((2 * p : ℕ) : ZMod (ℓ i ^ e i)) = 0 := by
        simpa [x, map_nsmul, AddEquiv.apply_symm_apply] using hx
      have hdvd : ℓ i ^ e i ∣ 2 * p := (ZMod.natCast_eq_zero_iff (2 * p) _).mp h0
      have hdvd1 : ℓ i ∣ 2 * p := dvd_trans (dvd_pow_self _ (he i).ne') hdvd
      have hℓ_cases : ℓ i = 2 ∨ ℓ i = p := by
        rcases ((hℓ i).dvd_mul).mp hdvd1 with h2 | hp'
        · exact Or.inl ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left (hℓ i).ne_one)
        · exact Or.inr ((Nat.dvd_prime hp).mp hp' |>.resolve_left (hℓ i).ne_one)
      refine ⟨hℓ_cases, ?_⟩
      rcases hℓ_cases with h2 | hp'
      · rw [h2] at hdvd
        have hcop : Nat.Coprime (2 ^ e i) p :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦
            hp2 ((Nat.dvd_prime hp).mp h |>.resolve_left (by decide)).symm).pow_left _
        have h2pow : 2 ^ e i ∣ 2 ^ 1 := by
          simpa using hcop.dvd_of_dvd_mul_right hdvd
        have hle : e i ≤ 1 := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp h2pow
        have hpos := he i
        omega
      · rw [hp'] at hdvd
        have hcop : Nat.Coprime (p ^ e i) 2 :=
          (hp.coprime_iff_not_dvd.mpr fun h ↦
            hp2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)).pow_left _
        have hppow : p ^ e i ∣ p ^ 1 := by
          rw [mul_comm 2 p] at hdvd
          simpa using hcop.dvd_of_dvd_mul_right hdvd
        have hle : e i ≤ 1 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hppow
        have hpos := he i
        omega
    let ePart := piPartitionEquiv (fun i : ι ↦ ZMod (ℓ i ^ e i)) (fun i ↦ ℓ i = 2)
    let eL : (∀ i : {i : ι // ℓ i = 2}, ZMod (ℓ i.1 ^ e i.1)) ≃+
        (Fin (Nat.card {i : ι // ℓ i = 2}) → ZMod 2) :=
      piEquivFin fun i ↦ zmodAddEquivOfEq (by rw [i.2, (hmem i.1).2, pow_one])
    let eR : (∀ i : {i : ι // ℓ i ≠ 2}, ZMod (ℓ i.1 ^ e i.1)) ≃+
        (Fin (Nat.card {i : ι // ℓ i ≠ 2}) → ZMod p) :=
      piEquivFin fun i ↦
        zmodAddEquivOfEq (by rw [(hmem i.1).1.resolve_left i.2, (hmem i.1).2, pow_one])
    let eProd : G ≃+ (Fin (Nat.card {i : ι // ℓ i = 2}) → ZMod 2) ×
        (Fin (Nat.card {i : ι // ℓ i ≠ 2}) → ZMod p) :=
      iso.trans (ePart.trans (AddEquiv.prodCongr eL eR))
    have : NeZero p := ⟨hp.ne_zero⟩
    have hq : AddCommGroup.pRank G 2 = Nat.card {i : ι // ℓ i = 2} := by
      rw [AddCommGroup.pRank_congr eProd 2, AddCommGroup.pRank_prod, AddCommGroup.pRank_pi,
        AddCommGroup.pRank_pi]
      have hnd : ¬ 2 ∣ p := fun h ↦
        hp2 ((Nat.dvd_prime hp).mp h |>.resolve_left (by decide)).symm
      simp [AddCommGroup.pRank_zmod Nat.prime_two, hnd]
    have hr : AddCommGroup.pRank G p = Nat.card {i : ι // ℓ i ≠ 2} := by
      rw [AddCommGroup.pRank_congr eProd p, AddCommGroup.pRank_prod, AddCommGroup.pRank_pi,
        AddCommGroup.pRank_pi]
      have hnd : ¬ p ∣ 2 := fun h ↦
        hp2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)
      simp [AddCommGroup.pRank_zmod hp, hnd]
    exact ⟨eProd.trans (AddEquiv.prodCongr (piFinCongr (ZMod 2) hq.symm)
      (piFinCongr (ZMod p) hr.symm))⟩
  · rintro ⟨e⟩
    rw [twoTorsionCard_eq_card_iff_forall_two_nsmul]
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := AddCommGroup.mem_nsmulSubgroup_iff.mp hy
    apply Subtype.ext
    change (2 : ℕ) • (p • x) = 0
    rw [← mul_nsmul']
    apply e.injective
    ext i
    · simp only [map_nsmul, map_zero, Prod.fst_zero, Pi.zero_apply]
      change (2 * p) • (e x).1 i = 0
      rw [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]
    · simp only [map_nsmul, map_zero, Prod.snd_zero, Pi.zero_apply]
      change (2 * p) • (e x).2 i = 0
      rw [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_mul]

/-- Section 5.2.1 (Clique number of $\Gamma^+_{G, pG}$): For an odd prime $p$ with $pG \neq \{0\}$,
$\omega(\Gamma^+_{G, pG}) = |G| / p^{r_p(G)}$. -/
theorem cliqueNum_extendedSubgroupSumGraph_nsmulSubgroup_odd_prime {p : ℕ} (hp : p.Prime)
    (hH : AddCommGroup.nsmulSubgroup G p ≠ ⊥) :
    (extendedSubgroupSumGraph G (AddCommGroup.nsmulSubgroup G p)).cliqueNum =
      Nat.card G / p ^ AddCommGroup.pRank G p := by
  rw [cliqueNum_extendedSubgroupSumGraph (AddCommGroup.nsmulSubgroup G p) hH,
    card_nsmulSubgroup_prime G hp]

/-- Section 5.2.1 (Chromatic number of $\Gamma^+_{G, pG}$): For an odd prime $p$ with
$pG \neq \{0\}$, $\chi(\Gamma^+_{G, pG}) = |G| / p^{r_p(G)}$. -/
theorem chromaticNumber_extendedSubgroupSumGraph_nsmulSubgroup_odd_prime {p : ℕ} (hp : p.Prime)
    (hH : AddCommGroup.nsmulSubgroup G p ≠ ⊥) :
    (extendedSubgroupSumGraph G (AddCommGroup.nsmulSubgroup G p)).chromaticNumber =
      ((Nat.card G / p ^ AddCommGroup.pRank G p : ℕ) : ℕ∞) := by
  rw [chromaticNumber_extendedSubgroupSumGraph (AddCommGroup.nsmulSubgroup G p) hH,
    card_nsmulSubgroup_prime G hp]

/-- Section 5.2.1 (Independence number of $\Gamma^+_{G, pG}$): For any odd prime $p$,
$\alpha(\Gamma^+_{G, pG}) = k(p^r - 1)/2 + 1$ where $k = |G|/p^r$ and $r = r_p(G)$. -/
theorem indepNum_extendedSubgroupSumGraph_nsmulSubgroup_odd_prime {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) :
    (extendedSubgroupSumGraph G (AddCommGroup.nsmulSubgroup G p)).indepNum =
      (Nat.card G / p ^ AddCommGroup.pRank G p * (p ^ AddCommGroup.pRank G p - 1)) / 2 + 1 := by
  rw [indepNum_extendedSubgroupSumGraph (AddCommGroup.nsmulSubgroup G p),
    card_nsmulSubgroup_prime G hp,
    type1CosetCount_nsmulSubgroup_odd_prime G hp hp2,
    type2CosetCount_nsmulSubgroup_odd_prime G hp hp2,
    type3CosetCount_nsmulSubgroup_odd_prime G hp hp2, add_zero]

/-- Section 5.2.1 (Clique cover number of $\Gamma^+_{G, pG}$): For any odd prime $p$,
$\theta(\Gamma^+_{G, pG}) = \chi(\overline{\Gamma}^+_{G, pG}) = k(p^r - 1)/2 + 1$. -/
theorem chromaticNumber_compl_extendedSubgroupSumGraph_nsmulSubgroup_odd_prime {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) :
    (extendedSubgroupSumGraph G (AddCommGroup.nsmulSubgroup G p))ᶜ.chromaticNumber =
      (((Nat.card G / p ^ AddCommGroup.pRank G p * (p ^ AddCommGroup.pRank G p - 1)) / 2 + 1 : ℕ) :
        ℕ∞) := by
  rw [chromaticNumber_compl_extendedSubgroupSumGraph (AddCommGroup.nsmulSubgroup G p),
    card_nsmulSubgroup_prime G hp,
    type1CosetCount_nsmulSubgroup_odd_prime G hp hp2,
    type2CosetCount_nsmulSubgroup_odd_prime G hp hp2,
    type3CosetCount_nsmulSubgroup_odd_prime G hp hp2, add_zero]

/-- Section 5.2.1 (Clique number of $\Gamma_{G, pG}$): For any odd prime $p$,
$\omega(\Gamma_{G, pG}) = (|G| / p^{r_p(G)} + 2^{r_2(G)}) / 2$. -/
theorem cliqueNum_primeSumGraph_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (primeSumGraph G p).cliqueNum =
      (Nat.card G / p ^ AddCommGroup.pRank G p + 2 ^ AddCommGroup.pRank G 2) / 2 := by
  rw [primeSumGraph_def, generalizedSumGraph_def,
    cliqueNum_subgroupSumGraph (AddCommGroup.nsmulSubgroup G p),
    card_nsmulSubgroup_prime G hp,
    twoTorsionCard_nsmulSubgroup_odd_prime G hp hp2]

/-- Section 5.2.1 (Clique number when $q = r_2(G) \ge 1$):
$\omega(\Gamma_{G, pG}) = k / 2 + 2^{q - 1}$. -/
theorem cliqueNum_primeSumGraph_odd_prime_of_pos_twoRank {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : 1 ≤ AddCommGroup.pRank G 2) :
    (primeSumGraph G p).cliqueNum =
      (Nat.card G / p ^ AddCommGroup.pRank G p) / 2 + 2 ^ (AddCommGroup.pRank G 2 - 1) := by
  have hdvd : 2 ^ AddCommGroup.pRank G 2 ∣ Nat.card G / p ^ AddCommGroup.pRank G p := by
    rw [← twoTorsionCard_nsmulSubgroup_odd_prime G hp hp2, ← card_nsmulSubgroup_prime G hp]
    exact twoTorsionCard_dvd_card
  have h2q : 2 ^ AddCommGroup.pRank G 2 = 2 * 2 ^ (AddCommGroup.pRank G 2 - 1) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : AddCommGroup.pRank G 2 ≠ 0)
    rw [hm, Nat.succ_sub_one, pow_succ']
  have hdvd2 : 2 ∣ Nat.card G / p ^ AddCommGroup.pRank G p :=
    dvd_trans ⟨2 ^ (AddCommGroup.pRank G 2 - 1), h2q⟩ hdvd
  obtain ⟨d, hd⟩ := hdvd2
  rw [cliqueNum_primeSumGraph_odd_prime G hp hp2, h2q, hd]
  omega

/-- Section 5.2.1 (Odd-order case $q = r_2(G) = 0$): $|G|$ and $k = |G|/p^r$ are odd, and
$\omega(\Gamma_{G, pG}) = (k + 1) / 2$. -/
theorem cliqueNum_primeSumGraph_odd_prime_of_twoRank_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : AddCommGroup.pRank G 2 = 0) :
    Odd (Nat.card G) ∧ Odd (Nat.card G / p ^ AddCommGroup.pRank G p) ∧
      (primeSumGraph G p).cliqueNum = (Nat.card G / p ^ AddCommGroup.pRank G p + 1) / 2 := by
  have hndvd : ¬ 2 ∣ Nat.card G := by
    intro h2
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := Fintype.ofFinite G
    have h2' : 2 ∣ Fintype.card G := by simpa [Nat.card_eq_fintype_card] using h2
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card 2 h2'
    have hxtor : x ∈ twoTorsionSubgroup G := by
      rw [mem_twoTorsionSubgroup_iff, two_zsmul, ← two_nsmul,
        ← addOrderOf_dvd_iff_nsmul_eq_zero, hx]
    have hx0 : (⟨x, hxtor⟩ : twoTorsionSubgroup G) ≠ 0 := by
      intro h
      have hv : x = 0 := congr_arg Subtype.val h
      rw [hv, addOrderOf_zero] at hx
      omega
    have hcard1 : Nat.card (twoTorsionSubgroup G) = 1 := by
      rw [← twoTorsionCard_def, twoTorsionCard_eq_pow_pRank, hq, pow_zero]
    have : Subsingleton (twoTorsionSubgroup G) := Finite.card_le_one_iff_subsingleton.mp hcard1.le
    exact hx0 (Subsingleton.elim _ _)
  have hoddG : Odd (Nat.card G) := Nat.not_even_iff_odd.mp fun he ↦ hndvd (even_iff_two_dvd.mp he)
  have hoddH : Odd (Nat.card G / p ^ AddCommGroup.pRank G p) := by
    apply Nat.not_even_iff_odd.mp
    intro he
    apply hndvd
    have hk : Nat.card (AddCommGroup.nsmulSubgroup G p) = Nat.card G / p ^ AddCommGroup.pRank G p :=
      card_nsmulSubgroup_prime G hp
    exact dvd_trans (even_iff_two_dvd.mp he) (hk ▸ AddSubgroup.card_addSubgroup_dvd_card _)
  refine ⟨hoddG, hoddH, ?_⟩
  rw [cliqueNum_primeSumGraph_odd_prime G hp hp2, hq, pow_zero]

/-- Section 5.2.1 (Chromatic number of $\Gamma_{G, pG}$): For any odd prime $p$,
$\chi(\Gamma_{G, pG}) = (|G| / p^{r_p(G)} + 2^{r_2(G)}) / 2$. -/
theorem chromaticNumber_primeSumGraph_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (primeSumGraph G p).chromaticNumber =
      (((Nat.card G / p ^ AddCommGroup.pRank G p + 2 ^ AddCommGroup.pRank G 2) / 2 : ℕ) : ℕ∞) := by
  rw [primeSumGraph_def, generalizedSumGraph_def,
    chromaticNumber_subgroupSumGraph (AddCommGroup.nsmulSubgroup G p),
    card_nsmulSubgroup_prime G hp,
    twoTorsionCard_nsmulSubgroup_odd_prime G hp hp2]

/-- Section 5.2.1 (Independence number of $\Gamma_{G, pG}$): For an odd prime $p$ with
$pG \neq \{0\}$, $\alpha(\Gamma_{G, pG}) = k(p^r - 1)/2 + 1$ if
$G \cong C_2^q \times C_p^r$, and $k(p^r - 1)/2 + 2$ otherwise. -/
theorem indepNum_primeSumGraph_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hH : AddCommGroup.nsmulSubgroup G p ≠ ⊥)
    [Decidable (Nonempty (G ≃+ (Fin (AddCommGroup.pRank G 2) → ZMod 2) ×
      (Fin (AddCommGroup.pRank G p) → ZMod p)))] :
    (primeSumGraph G p).indepNum =
      if Nonempty (G ≃+ (Fin (AddCommGroup.pRank G 2) → ZMod 2) ×
          (Fin (AddCommGroup.pRank G p) → ZMod p)) then
        (Nat.card G / p ^ AddCommGroup.pRank G p * (p ^ AddCommGroup.pRank G p - 1)) / 2 + 1
      else
        (Nat.card G / p ^ AddCommGroup.pRank G p * (p ^ AddCommGroup.pRank G p - 1)) / 2 + 2 := by
  rw [primeSumGraph_def, generalizedSumGraph_def,
    indepNum_subgroupSumGraph (AddCommGroup.nsmulSubgroup G p) hH]
  have hle : twoTorsionCard (AddCommGroup.nsmulSubgroup G p) ≤
      Nat.card (AddCommGroup.nsmulSubgroup G p) := twoTorsionCard_le_card _
  have hiff := twoTorsionCard_nsmulSubgroup_odd_prime_eq_card_iff G hp hp2
  rw [card_nsmulSubgroup_prime G hp] at hle hiff
  rw [card_nsmulSubgroup_prime G hp, type1CosetCount_nsmulSubgroup_odd_prime G hp hp2,
    type2CosetCount_nsmulSubgroup_odd_prime G hp hp2,
    type3CosetCount_nsmulSubgroup_odd_prime G hp hp2]
  split_ifs with hlt hiso hiso
  · exact absurd (hiff.mpr hiso) (by omega)
  · rfl
  · rfl
  · exact absurd (hiff.mp (by omega)) hiso

/-- Section 5.2.1 (Clique cover number of $\Gamma_{G, pG}$): For an odd prime $p$ with
$pG \neq \{0\}$,
$\theta(\Gamma_{G, pG}) = \chi(\overline{\Gamma}_{G, pG}) = \alpha(\Gamma_{G, pG})$. -/
theorem chromaticNumber_compl_primeSumGraph_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hH : AddCommGroup.nsmulSubgroup G p ≠ ⊥)
    [Decidable (Nonempty (G ≃+ (Fin (AddCommGroup.pRank G 2) → ZMod 2) ×
      (Fin (AddCommGroup.pRank G p) → ZMod p)))] :
    (primeSumGraph G p)ᶜ.chromaticNumber =
      ((if Nonempty (G ≃+ (Fin (AddCommGroup.pRank G 2) → ZMod 2) ×
            (Fin (AddCommGroup.pRank G p) → ZMod p)) then
          (Nat.card G / p ^ AddCommGroup.pRank G p * (p ^ AddCommGroup.pRank G p - 1)) / 2 + 1
        else
          (Nat.card G / p ^ AddCommGroup.pRank G p * (p ^ AddCommGroup.pRank G p - 1)) / 2 + 2 :
          ℕ) : ℕ∞) := by
  rw [primeSumGraph_def, generalizedSumGraph_def,
    chromaticNumber_compl_subgroupSumGraph (AddCommGroup.nsmulSubgroup G p) hH]
  have hle : twoTorsionCard (AddCommGroup.nsmulSubgroup G p) ≤
      Nat.card (AddCommGroup.nsmulSubgroup G p) := twoTorsionCard_le_card _
  have hiff := twoTorsionCard_nsmulSubgroup_odd_prime_eq_card_iff G hp hp2
  rw [card_nsmulSubgroup_prime G hp] at hle hiff
  rw [card_nsmulSubgroup_prime G hp, type1CosetCount_nsmulSubgroup_odd_prime G hp hp2,
    type2CosetCount_nsmulSubgroup_odd_prime G hp hp2,
    type3CosetCount_nsmulSubgroup_odd_prime G hp hp2]
  split_ifs with hlt hiso hiso
  · exact absurd (hiff.mpr hiso) (by omega)
  · rfl
  · rfl
  · exact absurd (hiff.mp (by omega)) hiso

end OddPrime

/-! ### 3. Section 5.2.2 — Prime sum graphs for the prime $2$ (`squareGraph G`) -/

section PrimeTwo

variable (G : Type*) [AddCommGroup G] [Finite G]

omit [Finite G] in
private lemma card_ulmSubgroup_two_zero_eq_mul :
    Nat.card (AddCommGroup.ulmSubgroup G 2 0) =
      Nat.card (AddCommGroup.UlmQuotient G 2 0) * Nat.card (AddCommGroup.ulmSubgroup G 2 1) := by
  let φ := AddCommGroup.ulmQuotientMk G 2 0
  have hsurj : Function.Surjective φ := AddCommGroup.ulmQuotientMk_surjective G 2 0
  have hker : φ.ker ≃+ AddCommGroup.ulmSubgroup G 2 1 :=
    { toFun := fun x ↦ ⟨x.1.1, (AddCommGroup.ulmQuotientMk_eq_zero_iff x.1).mp x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, AddCommGroup.ulmSubgroup_succ_le 2 0 y.2⟩,
        (AddCommGroup.ulmQuotientMk_eq_zero_iff _).mpr y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hquot : (AddCommGroup.ulmSubgroup G 2 0 ⧸ φ.ker) ≃+ AddCommGroup.UlmQuotient G 2 0 :=
    QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj
  have hcard := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
  rw [Nat.card_congr hquot.toEquiv, Nat.card_congr hker.toEquiv] at hcard
  exact hcard

private def twoTorsionSubgroup_nsmulSubgroup_two_equiv :
    twoTorsionSubgroup (AddCommGroup.nsmulSubgroup G 2) ≃+ AddCommGroup.ulmSubgroup G 2 1 :=
  { toFun := fun x ↦ ⟨x.1.1, AddCommGroup.mem_ulmSubgroup_iff.mpr
      ⟨by simpa only [pow_one] using AddCommGroup.mem_nsmulSubgroup_iff.mp x.1.2,
       by
         have hz : (2 : ℤ) • x.1 = 0 := mem_twoTorsionSubgroup_iff.mp x.2
         have hz' : (2 : ℤ) • x.1.1 = 0 := congr_arg Subtype.val hz
         rwa [two_zsmul, ← two_nsmul] at hz'⟩⟩
    invFun := fun y ↦
      ⟨⟨y.1, AddCommGroup.mem_nsmulSubgroup_iff.mpr
          (by simpa only [pow_one] using (AddCommGroup.mem_ulmSubgroup_iff.mp y.2).1)⟩,
        mem_twoTorsionSubgroup_iff.mpr (by
          ext
          change (2 : ℤ) • y.1 = 0
          rw [two_zsmul, ← two_nsmul]
          exact (AddCommGroup.mem_ulmSubgroup_iff.mp y.2).2)⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl }

private lemma two_pow_ulmInvariant_mul_twoTorsionCard :
    2 ^ AddCommGroup.ulmInvariant G 2 0 * twoTorsionCard (AddCommGroup.nsmulSubgroup G 2) =
      2 ^ AddCommGroup.pRank G 2 := by
  have h := card_ulmSubgroup_two_zero_eq_mul G
  rw [AddCommGroup.ulmSubgroup_zero_right,
    AddCommGroup.card_torsionBy_prime_eq_pow_pRank Nat.prime_two,
    AddCommGroup.card_ulmQuotient_eq_pow_ulmInvariant Nat.prime_two 0,
    ← Nat.card_congr (twoTorsionSubgroup_nsmulSubgroup_two_equiv G).toEquiv,
    ← twoTorsionCard_def] at h
  exact h.symm

/-- The number $q = u_2(0, G)$ of cyclic summands of order $2$ is at most $r = r_2(G)$. -/
theorem ulmInvariant_two_zero_le_pRank :
    AddCommGroup.ulmInvariant G 2 0 ≤ AddCommGroup.pRank G 2 := by
  have h := two_pow_ulmInvariant_mul_twoTorsionCard G
  have hdvd : 2 ^ AddCommGroup.ulmInvariant G 2 0 ∣ 2 ^ AddCommGroup.pRank G 2 :=
    ⟨twoTorsionCard (AddCommGroup.nsmulSubgroup G 2), h.symm⟩
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd

/-- Section 5.2.2: $s(2G) = 2^{r - q}$ where $r = r_2(G)$ and $q = u_2(0, G)$. -/
theorem twoTorsionCard_nsmulSubgroup_two :
    twoTorsionCard (AddCommGroup.nsmulSubgroup G 2) =
      2 ^ (AddCommGroup.pRank G 2 - AddCommGroup.ulmInvariant G 2 0) := by
  have h := two_pow_ulmInvariant_mul_twoTorsionCard G
  have hle := ulmInvariant_two_zero_le_pRank G
  have hrw : 2 ^ AddCommGroup.pRank G 2 =
      2 ^ AddCommGroup.ulmInvariant G 2 0 *
        2 ^ (AddCommGroup.pRank G 2 - AddCommGroup.ulmInvariant G 2 0) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [hrw] at h
  exact Nat.mul_left_cancel (pow_pos (by decide : 0 < 2) _) h

/-- Equivalently, $r_2(2G) = r_2(G) - u_2(0, G)$. -/
theorem pRank_nsmulSubgroup_two :
    AddCommGroup.pRank (AddCommGroup.nsmulSubgroup G 2) 2 =
      AddCommGroup.pRank G 2 - AddCommGroup.ulmInvariant G 2 0 := by
  have h := twoTorsionCard_nsmulSubgroup_two G
  rw [twoTorsionCard_eq_pow_pRank] at h
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) h

/-- The quotient $G / 2G$ is elementary abelian of order $2^{r_2(G)}$, so
$s(G / 2G) = 2^{r_2(G)}$. -/
theorem twoTorsionCard_quotient_nsmulSubgroup_two :
    twoTorsionCard (G ⧸ AddCommGroup.nsmulSubgroup G 2) = 2 ^ AddCommGroup.pRank G 2 := by
  have htop : twoTorsionSubgroup (G ⧸ AddCommGroup.nsmulSubgroup G 2) = ⊤ := by
    rw [AddSubgroup.eq_top_iff']
    intro q
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [mem_twoTorsionSubgroup_iff, two_zsmul, ← two_nsmul, ← QuotientAddGroup.mk_nsmul,
      QuotientAddGroup.eq_zero_iff]
    exact AddCommGroup.nsmul_mem_nsmulSubgroup 2 a
  rw [twoTorsionCard_def, htop, AddSubgroup.card_top,
    card_quotient_nsmulSubgroup_prime G Nat.prime_two]

/-- For $H = 2G$, every coset satisfies $2x \in 2G$, so $m_1 = 0$. -/
theorem type1CosetCount_nsmulSubgroup_two :
    type1CosetCount (AddCommGroup.nsmulSubgroup G 2) = 0 := by
  have hsum := type1_add_type2_add_type3 (AddCommGroup.nsmulSubgroup G 2)
  have h23 := type2_add_type3_eq_twoTorsionCard (AddCommGroup.nsmulSubgroup G 2)
  rw [card_quotient_nsmulSubgroup_prime G Nat.prime_two] at hsum
  rw [twoTorsionCard_quotient_nsmulSubgroup_two G] at h23
  omega

/-- For $H = 2G$, the number of Type 3 cosets is $m_3 = 2^q$ where $q = u_2(0, G)$. -/
theorem type3CosetCount_nsmulSubgroup_two :
    type3CosetCount (AddCommGroup.nsmulSubgroup G 2) = 2 ^ AddCommGroup.ulmInvariant G 2 0 := by
  have hm3 := type3CosetCount_mul_twoTorsionCard (AddCommGroup.nsmulSubgroup G 2)
  rw [twoTorsionCard_nsmulSubgroup_two G, twoTorsionCard_eq_pow_pRank G] at hm3
  have hle := ulmInvariant_two_zero_le_pRank G
  have hrw : 2 ^ AddCommGroup.pRank G 2 =
      2 ^ AddCommGroup.ulmInvariant G 2 0 *
        2 ^ (AddCommGroup.pRank G 2 - AddCommGroup.ulmInvariant G 2 0) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [hrw] at hm3
  exact Nat.mul_right_cancel (pow_pos (by decide : 0 < 2) _) hm3

/-- For $H = 2G$, the number of Type 2 cosets is $m_2 = 2^r - 2^q$. -/
theorem type2CosetCount_nsmulSubgroup_two :
    type2CosetCount (AddCommGroup.nsmulSubgroup G 2) =
      2 ^ AddCommGroup.pRank G 2 - 2 ^ AddCommGroup.ulmInvariant G 2 0 := by
  have h23 := type2_add_type3_eq_twoTorsionCard (AddCommGroup.nsmulSubgroup G 2)
  rw [twoTorsionCard_quotient_nsmulSubgroup_two G, type3CosetCount_nsmulSubgroup_two G] at h23
  omega

/-- Section 5.2.2: $S(2G) = 2G$ if and only if
$G \cong (\mathbb{Z}/2\mathbb{Z})^q \times (\mathbb{Z}/4\mathbb{Z})^{r - q}$ where
$q = u_2(0, G)$ and $r = r_2(G)$. -/
theorem twoTorsionCard_nsmulSubgroup_two_eq_card_iff :
    twoTorsionCard (AddCommGroup.nsmulSubgroup G 2) =
        Nat.card (AddCommGroup.nsmulSubgroup G 2) ↔
      Nonempty (G ≃+ (Fin (AddCommGroup.ulmInvariant G 2 0) → ZMod 2) ×
        (Fin (AddCommGroup.pRank G 2 - AddCommGroup.ulmInvariant G 2 0) → ZMod 4)) := by
  classical
  constructor
  · intro hcard
    have h2H : ∀ y : AddCommGroup.nsmulSubgroup G 2, (2 : ℕ) • y = 0 :=
      twoTorsionCard_eq_card_iff_forall_two_nsmul.mp hcard
    have h4 : ∀ x : G, (4 : ℕ) • x = 0 := by
      intro x
      have hy := congr_arg Subtype.val
        (h2H ⟨2 • x, AddCommGroup.nsmul_mem_nsmulSubgroup 2 x⟩)
      rw [show (4 : ℕ) = 2 * 2 by decide, mul_nsmul']
      exact hy
    obtain ⟨ι, ℓ, e, hfin, hℓ, he, ⟨iso⟩⟩ := AddCommGroup.exists_pi_zmod_prime_pow_pos_addEquiv G
    have : Finite ι := hfin
    have hmem : ∀ i : ι, ℓ i = 2 ∧ (e i = 1 ∨ e i = 2) := by
      intro i
      have : NeZero (ℓ i ^ e i) := ⟨pow_ne_zero _ (hℓ i).ne_zero⟩
      let x : ∀ j : ι, ZMod (ℓ j ^ e j) := Pi.single i (1 : ZMod (ℓ i ^ e i))
      have hx := congr_arg (fun g ↦ iso g i) (h4 (iso.symm x))
      have h0 : ((4 : ℕ) : ZMod (ℓ i ^ e i)) = 0 := by
        simpa [x, map_nsmul, AddEquiv.apply_symm_apply] using hx
      have hdvd : ℓ i ^ e i ∣ 2 * 2 := (ZMod.natCast_eq_zero_iff 4 _).mp h0
      have hdvd1 : ℓ i ∣ 2 * 2 := dvd_trans (dvd_pow_self _ (he i).ne') hdvd
      have hℓ2 : ℓ i = 2 := by
        rcases ((hℓ i).dvd_mul).mp hdvd1 with h2 | h2 <;>
          exact (Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left (hℓ i).ne_one
      have hle : e i ≤ 2 := by
        rw [hℓ2, show (2 * 2 : ℕ) = 2 ^ 2 by decide] at hdvd
        exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd
      exact ⟨hℓ2, by have := he i; omega⟩
    let ePart := piPartitionEquiv (fun i : ι ↦ ZMod (ℓ i ^ e i)) (fun i ↦ e i = 1)
    let eL : (∀ i : {i : ι // e i = 1}, ZMod (ℓ i.1 ^ e i.1)) ≃+
        (Fin (Nat.card {i : ι // e i = 1}) → ZMod 2) :=
      piEquivFin fun i ↦ zmodAddEquivOfEq (by rw [(hmem i.1).1, i.2, pow_one])
    let eR : (∀ i : {i : ι // e i ≠ 1}, ZMod (ℓ i.1 ^ e i.1)) ≃+
        (Fin (Nat.card {i : ι // e i ≠ 1}) → ZMod 4) :=
      piEquivFin fun i ↦ zmodAddEquivOfEq (by
        rw [(hmem i.1).1, (hmem i.1).2.resolve_left i.2]
        norm_num)
    let eProd : G ≃+ (Fin (Nat.card {i : ι // e i = 1}) → ZMod 2) ×
        (Fin (Nat.card {i : ι // e i ≠ 1}) → ZMod 4) :=
      iso.trans (ePart.trans (AddEquiv.prodCongr eL eR))
    have hq : AddCommGroup.ulmInvariant G 2 0 = Nat.card {i : ι // e i = 1} := by
      rw [AddCommGroup.ulmInvariant_congr eProd 2 0, AddCommGroup.ulmInvariant_prod Nat.prime_two 0,
        AddCommGroup.ulmInvariant_pi _ Nat.prime_two 0,
        AddCommGroup.ulmInvariant_pi _ Nat.prime_two 0]
      have hz2 : AddCommGroup.ulmInvariant (ZMod 2) 2 0 = 1 := by
        simpa using AddCommGroup.ulmInvariant_zmod_prime_pow Nat.prime_two Nat.prime_two 1 0
      simp [hz2, AddCommGroup.ulmInvariant_zmod_four_two_zero]
    have hr : AddCommGroup.pRank G 2 =
        Nat.card {i : ι // e i = 1} + Nat.card {i : ι // e i ≠ 1} := by
      rw [AddCommGroup.pRank_congr eProd 2, AddCommGroup.pRank_prod, AddCommGroup.pRank_pi,
        AddCommGroup.pRank_pi]
      simp [AddCommGroup.pRank_zmod Nat.prime_two]
    have hsub : AddCommGroup.pRank G 2 - AddCommGroup.ulmInvariant G 2 0 =
        Nat.card {i : ι // e i ≠ 1} := by
      omega
    exact ⟨eProd.trans (AddEquiv.prodCongr (piFinCongr (ZMod 2) hq.symm)
      (piFinCongr (ZMod 4) hsub.symm))⟩
  · rintro ⟨e⟩
    rw [twoTorsionCard_eq_card_iff_forall_two_nsmul]
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := AddCommGroup.mem_nsmulSubgroup_iff.mp hy
    apply Subtype.ext
    change (2 : ℕ) • (2 • x) = 0
    rw [← mul_nsmul']
    apply e.injective
    ext i
    · simp only [map_nsmul, map_zero, Prod.fst_zero, Pi.zero_apply]
      change (2 * 2) • (e x).1 i = 0
      rw [mul_nsmul', nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    · simp only [map_nsmul, map_zero, Prod.snd_zero, Pi.zero_apply]
      change (2 * 2) • (e x).2 i = 0
      rw [show 2 * 2 = 4 by decide, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- Equivalently, $S(2G) = 2G$ if and only if $G \cong (\mathbb{Z}/2\mathbb{Z})^a \times
(\mathbb{Z}/4\mathbb{Z})^b$ for some $a, b \in \mathbb{N}$. -/
theorem twoTorsionCard_nsmulSubgroup_two_eq_card_iff_exists :
    twoTorsionCard (AddCommGroup.nsmulSubgroup G 2) =
        Nat.card (AddCommGroup.nsmulSubgroup G 2) ↔
      ∃ a b : ℕ, Nonempty (G ≃+ (Fin a → ZMod 2) × (Fin b → ZMod 4)) := by
  constructor
  · intro h
    obtain ⟨e⟩ := (twoTorsionCard_nsmulSubgroup_two_eq_card_iff G).mp h
    exact ⟨_, _, ⟨e⟩⟩
  · rintro ⟨a, b, ⟨e⟩⟩
    rw [twoTorsionCard_eq_card_iff_forall_two_nsmul]
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := AddCommGroup.mem_nsmulSubgroup_iff.mp hy
    apply Subtype.ext
    change (2 : ℕ) • (2 • x) = 0
    rw [← mul_nsmul']
    apply e.injective
    ext i
    · simp only [map_nsmul, map_zero, Prod.fst_zero, Pi.zero_apply]
      change (2 * 2) • (e x).1 i = 0
      rw [mul_nsmul', nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    · simp only [map_nsmul, map_zero, Prod.snd_zero, Pi.zero_apply]
      change (2 * 2) • (e x).2 i = 0
      rw [show 2 * 2 = 4 by decide, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

omit [Finite G] in
private lemma extendedSubgroupSumGraph_nsmulSubgroup_two_eq_bot
    (hbot : AddCommGroup.nsmulSubgroup G 2 = ⊥) :
    extendedSubgroupSumGraph G (AddCommGroup.nsmulSubgroup G 2) = ⊥ := by
  rw [hbot]
  ext x y
  simp only [bot_adj, iff_false]
  rw [extendedSubgroupSumGraph_bot_adj, not_and_or]
  right
  rw [not_not, two_zsmul, ← two_nsmul]
  exact (nsmulSubgroup_eq_bot_iff G).mp hbot x

/-- Section 5.2.2 (Clique number of $\Gamma^+_{G, 2G}$): For every finite abelian group $G$,
$\omega(\Gamma^+_{G, 2G}) = |2G| = |G| / 2^{r_2(G)}$. -/
theorem cliqueNum_extendedSubgroupSumGraph_nsmulSubgroup_two :
    (extendedSubgroupSumGraph G (AddCommGroup.nsmulSubgroup G 2)).cliqueNum =
      Nat.card G / 2 ^ AddCommGroup.pRank G 2 := by
  by_cases hbot : AddCommGroup.nsmulSubgroup G 2 = ⊥
  · have hk1 : Nat.card G / 2 ^ AddCommGroup.pRank G 2 = 1 := by
      rw [← card_nsmulSubgroup_prime G Nat.prime_two, hbot, AddSubgroup.card_bot]
    rw [extendedSubgroupSumGraph_nsmulSubgroup_two_eq_bot G hbot, cliqueNum_bot, hk1]
  · rw [cliqueNum_extendedSubgroupSumGraph (AddCommGroup.nsmulSubgroup G 2) hbot,
      card_nsmulSubgroup_prime G Nat.prime_two]

/-- Section 5.2.2 (Chromatic number of $\Gamma^+_{G, 2G}$): For every finite abelian group $G$,
$\chi(\Gamma^+_{G, 2G}) = |2G| = |G| / 2^{r_2(G)}$. -/
theorem chromaticNumber_extendedSubgroupSumGraph_nsmulSubgroup_two :
    (extendedSubgroupSumGraph G (AddCommGroup.nsmulSubgroup G 2)).chromaticNumber =
      ((Nat.card G / 2 ^ AddCommGroup.pRank G 2 : ℕ) : ℕ∞) := by
  by_cases hbot : AddCommGroup.nsmulSubgroup G 2 = ⊥
  · have hk1 : Nat.card G / 2 ^ AddCommGroup.pRank G 2 = 1 := by
      rw [← card_nsmulSubgroup_prime G Nat.prime_two, hbot, AddSubgroup.card_bot]
    rw [extendedSubgroupSumGraph_nsmulSubgroup_two_eq_bot G hbot, chromaticNumber_bot, hk1,
      Nat.cast_one]
  · rw [chromaticNumber_extendedSubgroupSumGraph (AddCommGroup.nsmulSubgroup G 2) hbot,
      card_nsmulSubgroup_prime G Nat.prime_two]

/-- Section 5.2.2 (Independence number of $\Gamma^+_{G, 2G}$): For every finite abelian group
$G$, $\alpha(\Gamma^+_{G, 2G}) = 2^{r_2(G)}$. -/
theorem indepNum_extendedSubgroupSumGraph_nsmulSubgroup_two :
    (extendedSubgroupSumGraph G (AddCommGroup.nsmulSubgroup G 2)).indepNum =
      2 ^ AddCommGroup.pRank G 2 := by
  rw [indepNum_extendedSubgroupSumGraph (AddCommGroup.nsmulSubgroup G 2),
    type1CosetCount_nsmulSubgroup_two G, mul_zero, Nat.zero_div, zero_add,
    type2_add_type3_eq_twoTorsionCard, twoTorsionCard_quotient_nsmulSubgroup_two G]

/-- Section 5.2.2 (Clique cover number of $\Gamma^+_{G, 2G}$): For every finite abelian group
$G$, $\theta(\Gamma^+_{G, 2G}) = \chi(\overline{\Gamma}^+_{G, 2G}) = 2^{r_2(G)}$. -/
theorem chromaticNumber_compl_extendedSubgroupSumGraph_nsmulSubgroup_two :
    (extendedSubgroupSumGraph G (AddCommGroup.nsmulSubgroup G 2))ᶜ.chromaticNumber =
      ((2 ^ AddCommGroup.pRank G 2 : ℕ) : ℕ∞) := by
  rw [chromaticNumber_compl_extendedSubgroupSumGraph (AddCommGroup.nsmulSubgroup G 2),
    type1CosetCount_nsmulSubgroup_two G, mul_zero, Nat.zero_div, zero_add,
    type2_add_type3_eq_twoTorsionCard, twoTorsionCard_quotient_nsmulSubgroup_two G]

/-- Section 5.2.2 (Clique number of $\Gamma_{sq}(G)$): For every finite abelian group $G$,
$\omega(\Gamma_{sq}(G)) = (|G| / 2^{r_2(G)} + 2^{r_2(G) - u_2(0, G)}) / 2$. -/
theorem cliqueNum_squareGraph :
    (squareGraph G).cliqueNum =
      (Nat.card G / 2 ^ AddCommGroup.pRank G 2 +
        2 ^ (AddCommGroup.pRank G 2 - AddCommGroup.ulmInvariant G 2 0)) / 2 := by
  rw [squareGraph_def, generalizedSumGraph_def,
    cliqueNum_subgroupSumGraph (AddCommGroup.nsmulSubgroup G 2),
    card_nsmulSubgroup_prime G Nat.prime_two, twoTorsionCard_nsmulSubgroup_two G]

/-- Section 5.2.2 (Chromatic number of $\Gamma_{sq}(G)$): For every finite abelian group $G$,
$\chi(\Gamma_{sq}(G)) = (|G| / 2^{r_2(G)} + 2^{r_2(G) - u_2(0, G)}) / 2$. -/
theorem chromaticNumber_squareGraph :
    (squareGraph G).chromaticNumber =
      (((Nat.card G / 2 ^ AddCommGroup.pRank G 2 +
        2 ^ (AddCommGroup.pRank G 2 - AddCommGroup.ulmInvariant G 2 0)) / 2 : ℕ) : ℕ∞) := by
  rw [squareGraph_def, generalizedSumGraph_def,
    chromaticNumber_subgroupSumGraph (AddCommGroup.nsmulSubgroup G 2),
    card_nsmulSubgroup_prime G Nat.prime_two, twoTorsionCard_nsmulSubgroup_two G]

private lemma card_eq_two_pow_of_nsmulSubgroup_two_eq_bot
    (hbot : AddCommGroup.nsmulSubgroup G 2 = ⊥) :
    Nat.card G = 2 ^ AddCommGroup.pRank G 2 := by
  have hbot' := (nsmulSubgroup_eq_bot_iff G).mp hbot
  have htop : twoTorsionSubgroup G = ⊤ := by
    rw [AddSubgroup.eq_top_iff']
    intro x
    rw [mem_twoTorsionSubgroup_iff, two_zsmul, ← two_nsmul]
    exact hbot' x
  rw [← twoTorsionCard_eq_pow_pRank, twoTorsionCard_def, htop, AddSubgroup.card_top]

private lemma ulmInvariant_eq_pRank_of_nsmulSubgroup_two_eq_bot
    (hbot : AddCommGroup.nsmulSubgroup G 2 = ⊥) :
    AddCommGroup.ulmInvariant G 2 0 = AddCommGroup.pRank G 2 := by
  have h1 := twoTorsionCard_nsmulSubgroup_two G
  rw [hbot, twoTorsionCard_def] at h1
  have hbot2 : twoTorsionSubgroup (⊥ : AddSubgroup G) = ⊤ := by
    rw [AddSubgroup.eq_top_iff']
    intro x
    have hx : x = 0 := Subsingleton.elim x 0
    subst hx
    exact AddSubgroup.zero_mem _
  rw [hbot2, AddSubgroup.card_top, AddSubgroup.card_bot] at h1
  have hexp := Nat.pow_right_injective (by decide : 2 ≤ 2) (by simpa using h1.symm)
  have hle := ulmInvariant_two_zero_le_pRank G
  omega

/-- Section 5.2.2 (Independence number of $\Gamma_{sq}(G)$): For every finite abelian group $G$,
$\alpha(\Gamma_{sq}(G)) = 2^{r_2(G) + 1} - 2^{u_2(0, G)}$ if $G$ is a product of cyclic groups of
orders $2$ and $4$ only, and $2^{r_2(G) + 1}$ otherwise. -/
theorem indepNum_squareGraph
    [Decidable (Nonempty (G ≃+ (Fin (AddCommGroup.ulmInvariant G 2 0) → ZMod 2) ×
      (Fin (AddCommGroup.pRank G 2 - AddCommGroup.ulmInvariant G 2 0) → ZMod 4)))] :
    (squareGraph G).indepNum =
      if Nonempty (G ≃+ (Fin (AddCommGroup.ulmInvariant G 2 0) → ZMod 2) ×
          (Fin (AddCommGroup.pRank G 2 - AddCommGroup.ulmInvariant G 2 0) → ZMod 4)) then
        2 ^ (AddCommGroup.pRank G 2 + 1) - 2 ^ AddCommGroup.ulmInvariant G 2 0
      else
        2 ^ (AddCommGroup.pRank G 2 + 1) := by
  by_cases hbot : AddCommGroup.nsmulSubgroup G 2 = ⊥
  · have hiso : Nonempty (G ≃+ (Fin (AddCommGroup.ulmInvariant G 2 0) → ZMod 2) ×
        (Fin (AddCommGroup.pRank G 2 - AddCommGroup.ulmInvariant G 2 0) → ZMod 4)) := by
      refine (twoTorsionCard_nsmulSubgroup_two_eq_card_iff G).mp ?_
      have hbot2 : Nat.card (AddCommGroup.nsmulSubgroup G 2) = 1 := by
        rw [hbot, AddSubgroup.card_bot]
      have hle := twoTorsionCard_le_card (AddCommGroup.nsmulSubgroup G 2)
      have hs1 : 1 ≤ twoTorsionCard (AddCommGroup.nsmulSubgroup G 2) := one_le_twoTorsionCard
      omega
    have hq := ulmInvariant_eq_pRank_of_nsmulSubgroup_two_eq_bot G hbot
    have hcard := card_eq_two_pow_of_nsmulSubgroup_two_eq_bot G hbot
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hiso h, squareGraph_def, generalizedSumGraph_def, hbot,
      subgroupSumGraph_bot, indepNum_bot, hcard, hq, pow_succ']
    omega
  · rw [squareGraph_def, generalizedSumGraph_def,
      indepNum_subgroupSumGraph (AddCommGroup.nsmulSubgroup G 2) hbot]
    have hle := twoTorsionCard_le_card (AddCommGroup.nsmulSubgroup G 2)
    have hiff := twoTorsionCard_nsmulSubgroup_two_eq_card_iff G
    have hqle := ulmInvariant_two_zero_le_pRank G
    have h2pow : 2 ^ AddCommGroup.ulmInvariant G 2 0 ≤ 2 ^ AddCommGroup.pRank G 2 :=
      Nat.pow_le_pow_right (by decide) hqle
    rw [type1CosetCount_nsmulSubgroup_two G, type2CosetCount_nsmulSubgroup_two G,
      type3CosetCount_nsmulSubgroup_two G, mul_zero, Nat.zero_div, zero_add]
    split_ifs with hlt hiso hiso
    · exact absurd (hiff.mpr hiso) (by omega)
    · rw [Nat.sub_add_cancel h2pow, ← pow_succ']
    · have := hiff.mp (by omega)
      rw [pow_succ']
      omega
    · exact absurd (hiff.mp (by omega)) hiso

/-- Section 5.2.2 (Clique cover number of $\Gamma_{sq}(G)$): For every finite abelian group $G$,
$\theta(\Gamma_{sq}(G)) = \chi(\overline{\Gamma}_{sq}(G)) = \alpha(\Gamma_{sq}(G))$. -/
theorem chromaticNumber_compl_squareGraph
    [Decidable (Nonempty (G ≃+ (Fin (AddCommGroup.ulmInvariant G 2 0) → ZMod 2) ×
      (Fin (AddCommGroup.pRank G 2 - AddCommGroup.ulmInvariant G 2 0) → ZMod 4)))] :
    (squareGraph G)ᶜ.chromaticNumber =
      ((if Nonempty (G ≃+ (Fin (AddCommGroup.ulmInvariant G 2 0) → ZMod 2) ×
            (Fin (AddCommGroup.pRank G 2 - AddCommGroup.ulmInvariant G 2 0) → ZMod 4)) then
          2 ^ (AddCommGroup.pRank G 2 + 1) - 2 ^ AddCommGroup.ulmInvariant G 2 0
        else
          2 ^ (AddCommGroup.pRank G 2 + 1) : ℕ) : ℕ∞) := by
  by_cases hbot : AddCommGroup.nsmulSubgroup G 2 = ⊥
  · have hiso : Nonempty (G ≃+ (Fin (AddCommGroup.ulmInvariant G 2 0) → ZMod 2) ×
        (Fin (AddCommGroup.pRank G 2 - AddCommGroup.ulmInvariant G 2 0) → ZMod 4)) := by
      refine (twoTorsionCard_nsmulSubgroup_two_eq_card_iff G).mp ?_
      have hbot2 : Nat.card (AddCommGroup.nsmulSubgroup G 2) = 1 := by
        rw [hbot, AddSubgroup.card_bot]
      have hle := twoTorsionCard_le_card (AddCommGroup.nsmulSubgroup G 2)
      have hs1 : 1 ≤ twoTorsionCard (AddCommGroup.nsmulSubgroup G 2) := one_le_twoTorsionCard
      omega
    have hq := ulmInvariant_eq_pRank_of_nsmulSubgroup_two_eq_bot G hbot
    have hcard := card_eq_two_pow_of_nsmulSubgroup_two_eq_bot G hbot
    have : Fintype G := Fintype.ofFinite G
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hiso h, squareGraph_def, generalizedSumGraph_def, hbot,
      subgroupSumGraph_bot, compl_bot, chromaticNumber_top, ← Nat.card_eq_fintype_card, hcard, hq,
      pow_succ']
    congr 1
    omega
  · rw [squareGraph_def, generalizedSumGraph_def,
      chromaticNumber_compl_subgroupSumGraph (AddCommGroup.nsmulSubgroup G 2) hbot]
    have hle := twoTorsionCard_le_card (AddCommGroup.nsmulSubgroup G 2)
    have hiff := twoTorsionCard_nsmulSubgroup_two_eq_card_iff G
    have hqle := ulmInvariant_two_zero_le_pRank G
    have h2pow : 2 ^ AddCommGroup.ulmInvariant G 2 0 ≤ 2 ^ AddCommGroup.pRank G 2 :=
      Nat.pow_le_pow_right (by decide) hqle
    rw [type1CosetCount_nsmulSubgroup_two G, type2CosetCount_nsmulSubgroup_two G,
      type3CosetCount_nsmulSubgroup_two G, mul_zero, Nat.zero_div, zero_add]
    split_ifs with hlt hiso hiso
    · exact absurd (hiff.mpr hiso) (by omega)
    · rw [Nat.sub_add_cancel h2pow, ← pow_succ']
    · have := hiff.mp (by omega)
      rw [pow_succ']
      congr 1
      omega
    · exact absurd (hiff.mp (by omega)) hiso

end PrimeTwo

end Papers.arxiv_2111_05748

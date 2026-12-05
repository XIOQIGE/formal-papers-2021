module

public import PaperLib.NumberTheory.GaussSum.TraceExponentialSum
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.Trace.Basic
public import Papers.arxiv_2110_00805.QuadraticGaussSums

import PaperLib.FieldTheory.Finite.QuadraticSquareRoot
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.LinearAlgebra.Dimension.Free

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwei Zhu, Minjia Shi, Ferruh Ozbudak,
   "Complete b-symbol weight distribution of some irreducible cyclic codes", arXiv:2110.00805
   (v1), https://arxiv.org/abs/2110.00805. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Subgroup Multiplicities and Character Sums $Z(a)$

This module formalizes the multiplicative-subgroup multiplicity lemmas and character sum $Z(a)$
evaluation of Section 4 of Zhu, Shi, and Özbudak (*Complete $b$-symbol weight distribution of
some irreducible cyclic codes*, arXiv:2110.00805v1):

1. **Multiplicative subgroup $H \le \mathbb{F}_{q^r}^\times$ and product-map multiplicities**:
   defines `mulSubgroupH` ($H = \{x^N : x \in \mathbb{F}_{q^r}^\times\}$ of order $n$), the
   multiplication homomorphism `mulHomPhi` from $\mathbb{F}_q^\times \times H$ to
   $\mathbb{F}_{q^r}^\times$, and the intersection subgroup `mulSubgroupH0`
   ($H_0 = \mathbb{F}_q^\times \cap H$), determines $|\ker \phi| = |H_0| = \gcd(q - 1, n) =
   2(q - 1)/N$, and proves the exact multiset and character-sum multiplicity formulas for $a y z$
   ($y \in \mathbb{F}_q^\times$, $z \in H$).
2. **Character sum $Z(a)$ and extended trace-support count**:
   defines `zeroCountCharSum` ($Z(a)$), proves $Z(a) = |\{x \in \mathbb{F}_{q^r} :
   \mathrm{Tr}_{\mathbb{F}_{q^r}/\mathbb{F}_q}(a x^N) = 0\}|$ and the extended codeword weight
   relation $w(\hat{c}(a)) = q^r - Z(a)$, rewrites $Z(a)$ as a double character sum over
   $\mathbb{F}_q^\times \times H$, and evaluates $Z(a)$ and $w(\hat{c}(a))$ in all four cases
   determined by $p \bmod 4 \in \{1, 3\}$ and quadratic residuacity of $a$.

## Main declarations

- `Papers.arxiv_2110_00805.mulSubgroupH`, `Papers.arxiv_2110_00805.natCard_mulSubgroupH`,
  `Papers.arxiv_2110_00805.mulHomPhi`, `Papers.arxiv_2110_00805.mulSubgroupH0`,
  `Papers.arxiv_2110_00805.ker_mulHomPhi`, `Papers.arxiv_2110_00805.natCard_mulSubgroupH0`,
  `Papers.arxiv_2110_00805.natCard_ker_mulHomPhi`: subgroup $H \le E^\times$ and kernel order of
  $(y, z) \mapsto y z$.
- `Papers.arxiv_2110_00805.multiset_mulHomPhi_of_isSquare`,
  `Papers.arxiv_2110_00805.multiset_mulHomPhi_of_not_isSquare`,
  `Papers.arxiv_2110_00805.sum_mulHomPhi_traceAddChar_of_isSquare`,
  `Papers.arxiv_2110_00805.sum_mulHomPhi_traceAddChar_of_not_isSquare`: multiset and character-sum
  identities for $\{* a y z : y \in F^\times, z \in H *\}$.
- `Papers.arxiv_2110_00805.zeroCountCharSum`,
  `Papers.arxiv_2110_00805.zeroCountCharSum_eq_card_zero`,
  `Papers.arxiv_2110_00805.card_trace_mul_pow_N_ne_zero_eq_sub`,
  `Papers.arxiv_2110_00805.zeroCountCharSum_eq_sum_mulSubgroupH`,
  `Papers.arxiv_2110_00805.zeroCountCharSum_of_isSquare`,
  `Papers.arxiv_2110_00805.zeroCountCharSum_of_not_isSquare`,
  `Papers.arxiv_2110_00805.card_trace_mul_pow_N_ne_zero_of_isSquare`,
  `Papers.arxiv_2110_00805.card_trace_mul_pow_N_ne_zero_of_not_isSquare`: character sum $Z(a)$ and
  exact evaluation of $Z(a)$ and $w(\hat{c}(a))$.

## Source correspondence

`main.tex` (Section 4, lines 411–567):
- Eq. (7): `zeroCountCharSum`, `zeroCountCharSum_def`.
- Eq. (8): `zeroCountCharSum_eq_card_zero`,
  `card_trace_mul_pow_N_ne_zero_eq_sub`.
- Eq. (9): `mulSubgroupH`,
  `zeroCountCharSum_eq_sum_mulSubgroupH`.
- Lemma 4.1 (`\label{lemma1.proof.theorem.b.small}`, eqs. (12)–(15)): `mulHomPhi`,
  `mulSubgroupH0`, `ker_mulHomPhi`, `gcd_card_sub_one_eq`, `natCard_mulSubgroupH0`,
  `natCard_ker_mulHomPhi`.
- Lemma 4.2 (`\label{lemma2.proof.theorem.b.small}`, eq. (16)):
  `multiset_mulHomPhi_of_isSquare`, `multiset_mulHomPhi_of_not_isSquare`,
  `sum_mulHomPhi_traceAddChar_of_isSquare`, `sum_mulHomPhi_traceAddChar_of_not_isSquare`.
- Eq. (17): `zeroCountCharSum_of_isSquare`,
  `zeroCountCharSum_of_isSquare_of_mod_four_eq_one`,
  `zeroCountCharSum_of_isSquare_of_mod_four_eq_three`,
  `card_trace_mul_pow_N_ne_zero_of_isSquare` (and `ℕ` variants).
- Eq. (18): `zeroCountCharSum_of_not_isSquare`,
  `zeroCountCharSum_of_not_isSquare_of_mod_four_eq_one`,
  `zeroCountCharSum_of_not_isSquare_of_mod_four_eq_three`,
  `card_trace_mul_pow_N_ne_zero_of_not_isSquare` (and `ℕ` variants).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_00805

attribute [local instance] ZMod.algebra

/-! ### 1. Multiplicative subgroup `H ≤ Eˣ`, kernel order, and multiset multiplicities -/

section MultiplicativeSubgroupH

/-- The multiplicative subgroup $H = \{x^N : x \in E^\times\} \le E^\times$ of $N$-th powers. -/
def mulSubgroupH (E : Type*) [Field E] (N : ℕ) : Subgroup Eˣ :=
  (powMonoidHom (α := Eˣ) N).range

/-- Definitional unfolding of `mulSubgroupH`. -/
lemma mulSubgroupH_def (E : Type*) [Field E] (N : ℕ) :
    mulSubgroupH E N = (powMonoidHom (α := Eˣ) N).range :=
  rfl

/-- Decidability of membership in `mulSubgroupH E N` when `[DecidableEq E]` is available. -/
instance instDecidablePredMemMulSubgroupH (E : Type*) [Field E] [Fintype E] [DecidableEq E]
    (N : ℕ) : DecidablePred (· ∈ mulSubgroupH E N) :=
  fun _ ↦ Fintype.decidableExistsFintype

/-- A unit `u : Eˣ` lies in `mulSubgroupH E N` iff `u = x ^ N` for some `x : Eˣ`. -/
@[simp, grind =]
lemma mem_mulSubgroupH_iff_exists_pow {E : Type*} [Field E] {N : ℕ} {u : Eˣ} :
    u ∈ mulSubgroupH E N ↔ ∃ x : Eˣ, x ^ N = u :=
  Iff.rfl

private lemma card_pow_eq_one_cyclic {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    [IsCyclic G] (m : ℕ) :
    (Finset.univ.filter fun x : G ↦ x ^ m = 1).card = Nat.gcd m (Fintype.card G) := by
  let φ : G →* G := powMonoidHom m
  have hker_eq : (Finset.univ.filter fun x : G ↦ x ^ m = 1).card = Fintype.card φ.ker := by
    rw [Fintype.card_subtype]
    rfl
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hord_g : orderOf g = Fintype.card G := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
  have hrange_eq : φ.range = Subgroup.zpowers (g ^ m) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
      rw [← hj]
      change (g ^ j) ^ m ∈ Subgroup.zpowers (g ^ m)
      rw [← zpow_natCast (g ^ j) m, ← _root_.zpow_mul, mul_comm j (m : ℤ), _root_.zpow_mul,
        zpow_natCast]
      exact Subgroup.zpow_mem_zpowers (g ^ m) j
    · rw [Subgroup.zpowers_le]
      exact ⟨g, rfl⟩
  have hrange_card : Nat.card φ.range = Fintype.card G / Nat.gcd m (Fintype.card G) := by
    rw [hrange_eq, Nat.card_zpowers, orderOf_pow, hord_g, Nat.gcd_comm]
  have hprod : Fintype.card φ.ker * Nat.card φ.range = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card (α := φ.ker), ← Nat.card_eq_fintype_card (α := G)]
    have hcp := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    have hq := Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
    rw [hq, mul_comm] at hcp
    exact hcp.symm
  have hdvd_g : Nat.gcd m (Fintype.card G) ∣ Fintype.card G := Nat.gcd_dvd_right m (Fintype.card G)
  rw [hrange_card] at hprod
  have hprod2 : Nat.gcd m (Fintype.card G) * (Fintype.card G / Nat.gcd m (Fintype.card G)) =
      Fintype.card G := Nat.mul_div_cancel' hdvd_g
  rw [hker_eq]
  exact Nat.mul_right_cancel (by rw [← hrange_card]; exact Nat.card_pos) (hprod.trans hprod2.symm)

private lemma natCard_ker_powMonoidHom_units {E : Type*} [Field E] [Fintype E] {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1) :
    Nat.card (powMonoidHom (α := Eˣ) N).ker = N := by
  classical
  have hker_card : Nat.card (powMonoidHom (α := Eˣ) N).ker =
      (Finset.univ.filter fun u : Eˣ ↦ u ^ N = 1).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  rw [hker_card, card_pow_eq_one_cyclic, Fintype.card_units, ← hnN, Nat.gcd_mul_left_right]

/-- When `n * N = Fintype.card E - 1`, a unit `u : Eˣ` lies in `mulSubgroupH E N` iff
`u ^ n = 1`. -/
theorem mem_mulSubgroupH_iff_pow_eq_one {E : Type*} [Field E] [Fintype E] {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1) (u : Eˣ) :
    u ∈ mulSubgroupH E N ↔ u ^ n = 1 := by
  classical
  have hgt : 1 < Fintype.card E := Fintype.one_lt_card
  have hn_pos : 0 < n := by
    by_contra! h0
    interval_cases n
    omega
  constructor
  · rintro ⟨x, rfl⟩
    simp only [powMonoidHom_apply]
    rw [← pow_mul, mul_comm N n, hnN, ← Fintype.card_units (α := E)]
    exact pow_card_eq_one
  · intro hun
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
    have hord : orderOf g = n * N := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
        hnN]
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
    have hord_dvd : (orderOf g : ℤ) ∣ (n : ℤ) * j := by
      rw [orderOf_dvd_iff_zpow_eq_one, mul_comm (n : ℤ) j, _root_.zpow_mul, hj, zpow_natCast,
        hun]
    rw [hord] at hord_dvd
    have hj_div : (N : ℤ) ∣ j := by
      have hn_ne : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn_pos.ne'
      obtain ⟨t, ht⟩ := hord_dvd
      refine ⟨t, mul_left_cancel₀ hn_ne ?_⟩
      calc
        (n : ℤ) * j = ((n * N : ℕ) : ℤ) * t := ht
        _ = (n : ℤ) * ((N : ℤ) * t) := by push_cast; ring
    obtain ⟨t, rfl⟩ := hj_div
    refine ⟨g ^ t, ?_⟩
    simp only [powMonoidHom_apply]
    rw [← zpow_natCast (g ^ t) N, ← _root_.zpow_mul, mul_comm t (N : ℤ), hj]

/-- When `n * N = Fintype.card E - 1`, `mulSubgroupH E N` has cardinality `n`. -/
theorem natCard_mulSubgroupH {E : Type*} [Field E] [Fintype E] {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1) :
    Nat.card (mulSubgroupH E N) = n := by
  classical
  have hgt : 1 < Fintype.card E := Fintype.one_lt_card
  have hN_pos : 0 < N := by
    by_contra! h0
    interval_cases N
    omega
  let φ : Eˣ →* Eˣ := powMonoidHom N
  have hprod : Nat.card φ.range * Nat.card φ.ker = Fintype.card E - 1 := by
    have hcp := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    have hq := Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
    rw [hq, Nat.card_eq_fintype_card, Fintype.card_units] at hcp
    exact hcp.symm
  rw [natCard_ker_powMonoidHom_units hnN, ← hnN] at hprod
  exact Nat.mul_right_cancel hN_pos hprod

/-- The group homomorphism `(y, z) ↦ y * z` from `Fˣ × mulSubgroupH E N` into `Eˣ`. -/
def mulHomPhi (F E : Type*) [Field F] [Field E] [Algebra F E] (N : ℕ) :
    Fˣ × mulSubgroupH E N →* Eˣ :=
  (Units.map (algebraMap F E).toMonoidHom).comp (MonoidHom.fst Fˣ (mulSubgroupH E N)) *
    (mulSubgroupH E N).subtype.comp (MonoidHom.snd Fˣ (mulSubgroupH E N))

/-- Definitional unfolding of `mulHomPhi`. -/
lemma mulHomPhi_def (F E : Type*) [Field F] [Field E] [Algebra F E] (N : ℕ) :
    mulHomPhi F E N =
      (Units.map (algebraMap F E).toMonoidHom).comp (MonoidHom.fst Fˣ (mulSubgroupH E N)) *
        (mulSubgroupH E N).subtype.comp (MonoidHom.snd Fˣ (mulSubgroupH E N)) :=
  rfl

/-- Evaluation of `mulHomPhi` on a pair `q : Fˣ × mulSubgroupH E N`. -/
@[simp, grind =]
lemma mulHomPhi_apply {F E : Type*} [Field F] [Field E] [Algebra F E] (N : ℕ)
    (q : Fˣ × mulSubgroupH E N) :
    mulHomPhi F E N q = Units.map (algebraMap F E).toMonoidHom q.1 * (q.2 : Eˣ) :=
  rfl

/-- The intersection subgroup $H_0 = F^\times \cap H \le E^\times$. -/
def mulSubgroupH0 (F E : Type*) [Field F] [Field E] [Algebra F E] (N : ℕ) :
    Subgroup Eˣ :=
  (Units.map (algebraMap F E).toMonoidHom).range ⊓ mulSubgroupH E N

/-- Definitional unfolding of `mulSubgroupH0`. -/
lemma mulSubgroupH0_def (F E : Type*) [Field F] [Field E] [Algebra F E] (N : ℕ) :
    mulSubgroupH0 F E N =
      (Units.map (algebraMap F E).toMonoidHom).range ⊓ mulSubgroupH E N :=
  rfl

/-- Characterization of the kernel of `mulHomPhi`: `(y, z) ∈ ker φ` iff `y ∈ H₀` and `z = y⁻¹`. -/
theorem ker_mulHomPhi {F E : Type*} [Field F] [Field E] [Algebra F E] (N : ℕ)
    (y : Fˣ) (z : mulSubgroupH E N) :
    (y, z) ∈ (mulHomPhi F E N).ker ↔
      Units.map (algebraMap F E).toMonoidHom y ∈ mulSubgroupH0 F E N ∧
        (z : Eˣ) = (Units.map (algebraMap F E).toMonoidHom y)⁻¹ := by
  let ι : Fˣ →* Eˣ := Units.map (algebraMap F E).toMonoidHom
  rw [MonoidHom.mem_ker, mulHomPhi_apply]
  change ι y * (z : Eˣ) = 1 ↔ (ι y ∈ ι.range ⊓ mulSubgroupH E N) ∧ (z : Eˣ) = (ι y)⁻¹
  constructor
  · intro hyz
    have hz_eq : (z : Eˣ) = (ι y)⁻¹ := mul_eq_one_iff_eq_inv'.mp hyz
    refine ⟨⟨⟨y, rfl⟩, ?_⟩, hz_eq⟩
    rw [← inv_inv (ι y), ← hz_eq]
    exact (mulSubgroupH E N).inv_mem' z.2
  · rintro ⟨_, hz_eq⟩
    rw [hz_eq, mul_inv_cancel]

private lemma sub_one_dvd_pow_sub_one_nat {q : ℕ} (hq : 1 ≤ q) (r : ℕ) :
    q - 1 ∣ q ^ r - 1 := by
  induction r with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨s, hs⟩
    refine ⟨q * s + 1, ?_⟩
    have h1 : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
    have h2 : 1 ≤ q ^ (k + 1) := Nat.one_le_pow (k + 1) q (by omega)
    zify [h1, hq, h2] at hs ⊢
    calc
      (q : ℤ) ^ (k + 1) - 1 = q * (q ^ k - 1) + (q - 1) := by ring
      _ = q * ((q - 1) * s) + (q - 1) := by rw [hs]
      _ = (q - 1) * (q * s + 1) := by ring

private lemma half_N_dvd_card_sub_one {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {n N : ℕ} (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) :
    ∃ N' S' d : ℕ, N = 2 * N' ∧ (Fintype.card E - 1) / (Fintype.card F - 1) = 2 * S' ∧
      0 < N' ∧ Nat.Coprime S' N' ∧ Fintype.card F - 1 = N' * d ∧ n = d * S' := by
  set q := Fintype.card F
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hcardE : Fintype.card E = q ^ Module.finrank F E := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F),
      Nat.card_eq_fintype_card]
  have hdvd_qr : q - 1 ∣ Fintype.card E - 1 := by
    rw [hcardE]
    exact sub_one_dvd_pow_sub_one_nat hq_gt.le (Module.finrank F E)
  set S := (Fintype.card E - 1) / (q - 1)
  have hS_mul : (q - 1) * S = n * N := by
    rw [Nat.mul_div_cancel' hdvd_qr, hnN]
  rcases (hgcd ▸ Nat.gcd_dvd_left S N : 2 ∣ S) with ⟨S', hS'⟩
  rcases (hgcd ▸ Nat.gcd_dvd_right S N : 2 ∣ N) with ⟨N', hN'⟩
  have hN_pos : 0 < N := by
    have hE_gt : 1 < Fintype.card E := Fintype.one_lt_card
    by_contra! h0
    interval_cases N
    omega
  have hN'_pos : 0 < N' := by omega
  have hcop : Nat.Coprime S' N' := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hg2 : 2 * Nat.gcd S' N' = 2 := by
      calc
        2 * Nat.gcd S' N' = Nat.gcd (2 * S') (2 * N') := (Nat.gcd_mul_left 2 S' N').symm
        _ = Nat.gcd S N := by rw [← hS', ← hN']
        _ = 2 := hgcd
    omega
  have hmul' : (q - 1) * S' = n * N' := by
    have hmul2 : 2 * ((q - 1) * S') = 2 * (n * N') := by
      calc
        2 * ((q - 1) * S') = (q - 1) * (2 * S') := by ring
        _ = (q - 1) * S := by rw [← hS']
        _ = n * N := hS_mul
        _ = n * (2 * N') := by rw [hN']
        _ = 2 * (n * N') := by ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmul2
  obtain ⟨d, hd⟩ := hcop.symm.dvd_of_dvd_mul_right ⟨n, by rw [hmul', mul_comm]⟩
  have hn_eq : n = d * S' := by
    refine Nat.eq_of_mul_eq_mul_left hN'_pos ?_
    calc
      N' * n = n * N' := by ring
      _ = (q - 1) * S' := hmul'.symm
      _ = (N' * d) * S' := by rw [hd]
      _ = N' * (d * S') := by ring
  exact ⟨N', S', d, hN', hS', hN'_pos, hcop, hd, hn_eq⟩

/-- Arithmetic identity `Nat.gcd (Fintype.card F - 1) n = 2 * (Fintype.card F - 1) / N` under
`n * N = Fintype.card E - 1` and `Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2`. -/
theorem gcd_card_sub_one_eq {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {n N : ℕ} (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) :
    Nat.gcd (Fintype.card F - 1) n = 2 * (Fintype.card F - 1) / N := by
  obtain ⟨N', S', d, hN', _, hN'_pos, hcop, hd, hn_eq⟩ := half_N_dvd_card_sub_one hnN hgcd
  have hd_eq : 2 * (Fintype.card F - 1) / N = d := by
    rw [hd, hN', show 2 * (N' * d) = (2 * N') * d by ring,
      Nat.mul_div_cancel_left d (by omega)]
  rw [hd_eq, hd, hn_eq, mul_comm N' d, Nat.gcd_mul_left, hcop.symm.gcd_eq_one, mul_one]

/-- Under the standing hypotheses, `mulSubgroupH0 F E N` has cardinality
`2 * (Fintype.card F - 1) / N`. -/
theorem natCard_mulSubgroupH0 {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {n N : ℕ} (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) :
    Nat.card (mulSubgroupH0 F E N) = 2 * (Fintype.card F - 1) / N := by
  classical
  let ι : Fˣ →* Eˣ := Units.map (algebraMap F E).toMonoidHom
  have hι_inj : Function.Injective ι := fun a b h ↦
    Units.ext ((algebraMap F E).injective (congrArg Units.val h))
  let S : Finset Fˣ := Finset.univ.filter fun y : Fˣ ↦ y ^ n = 1
  have hcard_S : S.card = Nat.gcd (Fintype.card F - 1) n := by
    rw [card_pow_eq_one_cyclic, Fintype.card_units, Nat.gcd_comm]
  have hcard_H0 : Nat.card (mulSubgroupH0 F E N) = S.card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe S]
    refine Fintype.card_congr
      { toFun := fun ⟨u, hu⟩ ↦
          let y := Classical.choose hu.1
          ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hy_eq : ι y = u := Classical.choose_spec hu.1
            have hun : u ^ n = 1 := (mem_mulSubgroupH_iff_pow_eq_one hnN u).mp hu.2
            exact hι_inj (by rw [map_pow, hy_eq, hun, map_one])⟩⟩
        invFun := fun ⟨y, hy⟩ ↦
          ⟨ι y, ⟨y, rfl⟩, (mem_mulSubgroupH_iff_pow_eq_one hnN (ι y)).mpr (by
            rw [← map_pow, (Finset.mem_filter.mp hy).2, map_one])⟩
        left_inv := fun ⟨u, hu⟩ ↦ Subtype.ext (Classical.choose_spec hu.1)
        right_inv := fun ⟨y, _⟩ ↦
          Subtype.ext (hι_inj (Classical.choose_spec (⟨y, rfl⟩ : ι y ∈ ι.range))) }
  rw [hcard_H0, hcard_S, gcd_card_sub_one_eq hnN hgcd]

/-- Under the standing hypotheses, `(mulHomPhi F E N).ker` has cardinality
`2 * (Fintype.card F - 1) / N`. -/
theorem natCard_ker_mulHomPhi {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {n N : ℕ} (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) :
    Nat.card (mulHomPhi F E N).ker = 2 * (Fintype.card F - 1) / N := by
  let ι : Fˣ →* Eˣ := Units.map (algebraMap F E).toMonoidHom
  have hι_inj : Function.Injective ι := fun a b h ↦
    Units.ext ((algebraMap F E).injective (congrArg Units.val h))
  have hcongr : Nat.card (mulHomPhi F E N).ker = Nat.card (mulSubgroupH0 F E N) := by
    refine Nat.card_congr
      { toFun := fun ⟨⟨y, z⟩, hyz⟩ ↦ ⟨ι y, ((ker_mulHomPhi N y z).mp hyz).1⟩
        invFun := fun ⟨h, hh⟩ ↦
          let y := Classical.choose hh.1
          have hy_eq : ι y = h := Classical.choose_spec hh.1
          have hz_mem : (ι y)⁻¹ ∈ mulSubgroupH E N := by
            rw [hy_eq]
            exact (mulSubgroupH E N).inv_mem' hh.2
          ⟨(y, ⟨(ι y)⁻¹, hz_mem⟩), (ker_mulHomPhi N y ⟨(ι y)⁻¹, hz_mem⟩).mpr
            ⟨⟨⟨y, rfl⟩, by rw [hy_eq]; exact hh.2⟩, rfl⟩⟩
        left_inv := fun ⟨⟨y, z⟩, hyz⟩ ↦ by
          have hspec := (ker_mulHomPhi N y z).mp hyz
          have hy_eq : Classical.choose hspec.1.1 = y :=
            hι_inj (Classical.choose_spec hspec.1.1)
          refine Subtype.ext (Prod.ext hy_eq (Subtype.ext ?_))
          dsimp only
          rw [hy_eq, ← hspec.2]
        right_inv := fun ⟨h, hh⟩ ↦ Subtype.ext (Classical.choose_spec hh.1) }
  rw [hcongr, natCard_mulSubgroupH0 hnN hgcd]

private lemma card_fiber_hom {G H : Type*} [Group G] [Group H] [Fintype G] [DecidableEq H]
    (φ : G →* H) (x₀ : G) :
    (Finset.univ.filter fun x : G ↦ φ x = φ x₀).card = Nat.card φ.ker := by
  classical
  rw [← Fintype.card_coe (s := Finset.univ.filter fun x : G ↦ φ x = φ x₀),
    Nat.card_eq_fintype_card]
  refine Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x * x₀⁻¹, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [MonoidHom.mem_ker, map_mul, map_inv, hx, mul_inv_cancel]⟩
      invFun := fun ⟨k, hk⟩ ↦ ⟨k * x₀, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [map_mul, MonoidHom.mem_ker.mp hk, one_mul]⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (inv_mul_cancel_right x x₀)
      right_inv := fun ⟨k, _⟩ ↦ Subtype.ext (mul_inv_cancel_right k x₀) }

private lemma multiset_mulHomPhi_one {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E] (hE : ringChar E ≠ 2)
    (hr_even : Even (Module.finrank F E)) {n N : ℕ} (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) :
    (Finset.univ : Finset (Fˣ × mulSubgroupH E N)).val.map (mulHomPhi F E N) =
      (2 * (Fintype.card F - 1) / N) • (squareUnits E).val := by
  let φ : Fˣ × mulSubgroupH E N →* Eˣ := mulHomPhi F E N
  obtain ⟨N', _, d, hN', _, hN'_pos, _, hd, _⟩ := half_N_dvd_card_sub_one hnN hgcd
  have hmem_sq : ∀ q : Fˣ × mulSubgroupH E N, φ q ∈ squareUnits E := by
    rintro ⟨y, z⟩
    rw [mem_squareUnits_iff, mulHomPhi_apply, Units.val_mul]
    have hsq1 : IsSquare (algebraMap F E (y : F)) :=
      FiniteField.isSquare_algebraMap_of_two_dvd_finrank (even_iff_two_dvd.mp hr_even) (y : F)
    obtain ⟨x, hx⟩ := z.2
    have hsq2 : IsSquare ((z : Eˣ) : E) := by
      refine ⟨(x : E) ^ N', ?_⟩
      rw [← hx, powMonoidHom_apply, hN', mul_comm 2 N', Units.val_pow_eq_pow_val, pow_mul, sq]
    simpa using hsq1.mul hsq2
  have hker_card : Nat.card φ.ker = 2 * (Fintype.card F - 1) / N :=
    natCard_ker_mulHomPhi hnN hgcd
  have hker_pos : 0 < Nat.card φ.ker := Nat.card_pos
  have hrange_card : Nat.card φ.range = (Fintype.card E - 1) / 2 := by
    have hprod : Nat.card φ.range * Nat.card φ.ker = (Fintype.card F - 1) * n := by
      have hcp := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
      have hq := Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
      rw [hq, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_units,
        natCard_mulSubgroupH hnN] at hcp
      exact hcp.symm
    have hker_d : Nat.card φ.ker = d := by
      rw [hker_card, hd, hN', show 2 * (N' * d) = (2 * N') * d by ring,
        Nat.mul_div_cancel_left d (by omega)]
    rw [hker_d, hd] at hprod
    have hmul_2 : Nat.card φ.range * 2 = Fintype.card E - 1 := by
      have hd_pos : 0 < d := hker_d ▸ hker_pos
      have h1 : d * (Nat.card φ.range * 2) = d * (Fintype.card E - 1) := by
        calc
          d * (Nat.card φ.range * 2) = (Nat.card φ.range * d) * 2 := by ring
          _ = (N' * d * n) * 2 := by rw [hprod]
          _ = n * (2 * N') * d := by ring
          _ = d * (Fintype.card E - 1) := by rw [← hN', hnN, mul_comm]
      exact Nat.eq_of_mul_eq_mul_left hd_pos h1
    omega
  have hsub : (φ.range : Set Eˣ) ⊆ (squareUnits E : Set Eˣ) := by
    rintro _ ⟨q, rfl⟩
    exact hmem_sq q
  have heq_set : (φ.range : Set Eˣ) = (squareUnits E : Set Eˣ) := by
    refine Set.eq_of_subset_of_ncard_le hsub ?_
    rw [Set.ncard_coe_finset, card_squareUnits hE, ← Nat.card_coe_set_eq]
    exact hrange_card.ge
  ext u
  rw [Multiset.count_map, Multiset.count_nsmul]
  by_cases hu : u ∈ squareUnits E
  · have hu_range : u ∈ φ.range := by
      rw [← SetLike.mem_coe, heq_set]
      exact hu
    obtain ⟨q₀, rfl⟩ := hu_range
    have hcard_fib :
        (Multiset.filter (fun q ↦ φ q₀ = φ q) Finset.univ.val).card = Nat.card φ.ker := by
      have hfeq : (Multiset.filter (fun q ↦ φ q₀ = φ q) Finset.univ.val) =
          (Finset.univ.filter fun q ↦ φ q = φ q₀).val := by
        rw [Finset.filter_val]
        refine Multiset.filter_congr fun q _ ↦ eq_comm
      rw [hfeq, Finset.card_val, card_fiber_hom φ q₀]
    rw [hcard_fib, hker_card, Multiset.count_eq_one_of_mem (squareUnits E).nodup hu, mul_one]
  · have hu_not_range : u ∉ φ.range := by
      rw [← SetLike.mem_coe, heq_set]
      exact hu
    have hcard_zero : (Multiset.filter (fun q ↦ u = φ q) Finset.univ.val).card = 0 := by
      rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
      intro q _ hq
      exact hu_not_range ⟨q, hq.symm⟩
    rw [hcard_zero, Multiset.count_eq_zero_of_notMem (mt Finset.mem_val.mp hu), mul_zero]

/-- For a square unit `a : Eˣ`, the multiset `{* a * y * z : y ∈ Fˣ, z ∈ H *}` equals
`(2 * (Fintype.card F - 1) / N)` copies of `squareUnits E`. -/
theorem multiset_mulHomPhi_of_isSquare {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E] (hE : ringChar E ≠ 2)
    (hr_even : Even (Module.finrank F E)) {n N : ℕ} (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2)
    (a : Eˣ) (ha : IsSquare (a : E)) :
    (Finset.univ : Finset (Fˣ × mulSubgroupH E N)).val.map (fun q ↦ a * mulHomPhi F E N q) =
      (2 * (Fintype.card F - 1) / N) • (squareUnits E).val := by
  have hmap :
      (Finset.univ : Finset (Fˣ × mulSubgroupH E N)).val.map (fun q ↦ a * mulHomPhi F E N q) =
        ((Finset.univ : Finset (Fˣ × mulSubgroupH E N)).val.map (mulHomPhi F E N)).map
          (fun u ↦ a * u) := by
    rw [Multiset.map_map]
    rfl
  rw [hmap, multiset_mulHomPhi_one hE hr_even hnN hgcd, Multiset.map_nsmul]
  congr 1
  have himg : (squareUnits E).map ⟨(a * ·), mul_right_injective a⟩ = squareUnits E := by
    ext u
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_squareUnits_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Units.val_mul]
      exact ha.mul hx
    · intro hu
      refine ⟨a⁻¹ * u, ?_, mul_inv_cancel_left a u⟩
      rw [Units.val_mul, Units.val_inv_eq_inv_val]
      exact ha.inv.mul hu
  have hval := congrArg Finset.val himg
  simpa [Finset.map_val] using hval

/-- For a non-square unit `a : Eˣ`, the multiset `{* a * y * z : y ∈ Fˣ, z ∈ H *}` equals
`(2 * (Fintype.card F - 1) / N)` copies of `nonsquareUnits E`. -/
theorem multiset_mulHomPhi_of_not_isSquare {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E] (hE : ringChar E ≠ 2)
    (hr_even : Even (Module.finrank F E)) {n N : ℕ} (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2)
    (a : Eˣ) (ha : ¬ IsSquare (a : E)) :
    (Finset.univ : Finset (Fˣ × mulSubgroupH E N)).val.map (fun q ↦ a * mulHomPhi F E N q) =
      (2 * (Fintype.card F - 1) / N) • (nonsquareUnits E).val := by
  have hmap :
      (Finset.univ : Finset (Fˣ × mulSubgroupH E N)).val.map (fun q ↦ a * mulHomPhi F E N q) =
        ((Finset.univ : Finset (Fˣ × mulSubgroupH E N)).val.map (mulHomPhi F E N)).map
          (fun u ↦ a * u) := by
    rw [Multiset.map_map]
    rfl
  rw [hmap, multiset_mulHomPhi_one hE hr_even hnN hgcd, Multiset.map_nsmul]
  congr 1
  have hχa : quadraticChar E (a : E) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr ha
  have himg : (squareUnits E).map ⟨(a * ·), mul_right_injective a⟩ = nonsquareUnits E := by
    ext u
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_squareUnits_iff,
      mem_nonsquareUnits_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← quadraticChar_neg_one_iff_not_isSquare, Units.val_mul, map_mul, hχa,
        (quadraticChar_one_iff_isSquare x.ne_zero).mpr hx]
      norm_num
    · intro hu
      refine ⟨a⁻¹ * u, ?_, mul_inv_cancel_left a u⟩
      have hχu : quadraticChar E (u : E) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hu
      have hχainv : quadraticChar E ((a⁻¹ : Eˣ) : E) = -1 := by
        rw [quadraticChar_neg_one_iff_not_isSquare, Units.val_inv_eq_inv_val]
        intro hsq
        exact ha (by simpa using hsq.inv)
      rw [← quadraticChar_one_iff_isSquare (a⁻¹ * u).ne_zero, Units.val_mul, map_mul, hχainv, hχu]
      norm_num
  have hval := congrArg Finset.val himg
  simpa [Finset.map_val] using hval

private lemma sum_mulHomPhi_traceAddChar_aux {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Fintype E] [DecidableEq E] [Algebra F E] {p : ℕ} [Fact p.Prime]
    [CharP E p] (N : ℕ) (a : Eˣ) {s : Finset Eˣ}
    (hm : (Finset.univ : Finset (Fˣ × mulSubgroupH E N)).val.map (fun q ↦ a * mulHomPhi F E N q) =
      (2 * (Fintype.card F - 1) / N) • s.val) :
    ∑ y : Fˣ, ∑ z : mulSubgroupH E N,
        FiniteField.traceAddChar p E ((a : E) * algebraMap F E (y : F) * ((z : Eˣ) : E)) =
      ((2 * (Fintype.card F - 1) / N : ℕ) : ℂ) *
        ∑ u ∈ s, FiniteField.traceAddChar p E (u : E) := by
  have hsum := congrArg (fun m : Multiset Eˣ ↦ (m.map (fun u : Eˣ ↦
    FiniteField.traceAddChar p E (u : E))).sum) hm
  rw [Multiset.map_map, Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul] at hsum
  have hlhs :
      (Multiset.map ((fun u : Eˣ ↦ FiniteField.traceAddChar p E (u : E)) ∘
        fun q : Fˣ × mulSubgroupH E N ↦ a * mulHomPhi F E N q) Finset.univ.val).sum =
      ∑ y : Fˣ, ∑ z : mulSubgroupH E N,
        FiniteField.traceAddChar p E ((a : E) * algebraMap F E (y : F) * ((z : Eˣ) : E)) := by
    change ∑ q : Fˣ × mulSubgroupH E N,
        FiniteField.traceAddChar p E (((a * mulHomPhi F E N q : Eˣ) : E)) = _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    simp [mul_assoc]
  rw [← hlhs, hsum]
  rfl

/-- Character-sum form of the multiset multiplicity identity for a square unit `a : Eˣ`. -/
theorem sum_mulHomPhi_traceAddChar_of_isSquare {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Fintype E] [DecidableEq E] [Algebra F E] {p : ℕ} [Fact p.Prime]
    [CharP E p] (hp_odd : p ≠ 2) (hr_even : Even (Module.finrank F E)) {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2)
    (a : Eˣ) (ha : IsSquare (a : E)) :
    ∑ y : Fˣ, ∑ z : mulSubgroupH E N,
        FiniteField.traceAddChar p E ((a : E) * algebraMap F E (y : F) * ((z : Eˣ) : E)) =
      ((2 * (Fintype.card F - 1) / N : ℕ) : ℂ) *
        ∑ u ∈ squareUnits E, FiniteField.traceAddChar p E (u : E) := by
  have hE : ringChar E ≠ 2 := by rwa [ringChar.eq E p]
  exact sum_mulHomPhi_traceAddChar_aux N a
    (multiset_mulHomPhi_of_isSquare hE hr_even hnN hgcd a ha)

/-- Character-sum form of the multiset multiplicity identity for a non-square unit `a : Eˣ`. -/
theorem sum_mulHomPhi_traceAddChar_of_not_isSquare {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Fintype E] [DecidableEq E] [Algebra F E] {p : ℕ} [Fact p.Prime]
    [CharP E p] (hp_odd : p ≠ 2) (hr_even : Even (Module.finrank F E)) {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2)
    (a : Eˣ) (ha : ¬ IsSquare (a : E)) :
    ∑ y : Fˣ, ∑ z : mulSubgroupH E N,
        FiniteField.traceAddChar p E ((a : E) * algebraMap F E (y : F) * ((z : Eˣ) : E)) =
      ((2 * (Fintype.card F - 1) / N : ℕ) : ℂ) *
        ∑ u ∈ nonsquareUnits E, FiniteField.traceAddChar p E (u : E) := by
  have hE : ringChar E ≠ 2 := by rwa [ringChar.eq E p]
  exact sum_mulHomPhi_traceAddChar_aux N a
    (multiset_mulHomPhi_of_not_isSquare hE hr_even hnN hgcd a ha)

end MultiplicativeSubgroupH

/-! ### 2. Character sum $Z(a)$ and extended trace-support count -/

section CharacterSumZ

/-- The normalized character sum
$Z(a) = q^{-1} \sum_{y \in F} \sum_{x \in E} \psi_F(y\,\mathrm{Tr}_{E/F}(a x^N))$. -/
noncomputable def zeroCountCharSum (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] (p N : ℕ) [NeZero p] [CharP F p] (a : E) : ℂ :=
  ((Fintype.card F : ℂ))⁻¹ *
    ∑ y : F, ∑ x : E, FiniteField.traceAddChar p F (y * Algebra.trace F E (a * x ^ N))

/-- Definitional unfolding of `zeroCountCharSum`. -/
lemma zeroCountCharSum_def (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] (p N : ℕ) [NeZero p] [CharP F p] (a : E) :
    zeroCountCharSum F p N a =
      ((Fintype.card F : ℂ))⁻¹ *
        ∑ y : F, ∑ x : E, FiniteField.traceAddChar p F (y * Algebra.trace F E (a * x ^ N)) :=
  rfl

/-- `zeroCountCharSum F p N a` counts the elements `x : E` with
`Algebra.trace F E (a * x ^ N) = 0`. -/
theorem zeroCountCharSum_eq_card_zero {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Fintype E] [Algebra F E] {p : ℕ} [Fact p.Prime] [CharP F p] (N : ℕ) (a : E) :
    zeroCountCharSum F p N a =
      ((Finset.univ.filter fun x : E ↦ Algebra.trace F E (a * x ^ N) = 0).card : ℂ) := by
  rw [zeroCountCharSum_def, Finset.sum_comm]
  have hinner : ∀ x : E,
      (∑ y : F, FiniteField.traceAddChar p F (y * Algebra.trace F E (a * x ^ N))) =
        if Algebra.trace F E (a * x ^ N) = 0 then (Fintype.card F : ℂ) else 0 := fun x ↦ by
    have h := FiniteField.sum_traceAddChar_mul p (Algebra.trace F E (a * x ^ N))
    simpa [mul_comm] using h
  simp_rw [hinner]
  rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
  have hcard_ne : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_comm _ (Fintype.card F : ℂ), ← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]

/-- The extended codeword Hamming weight `# {j : Fin (#E - 1) | Tr(a * (η^N)^j) ≠ 0}` equals
`#E - zeroCountCharSum F p N a`. -/
theorem card_trace_mul_pow_N_ne_zero_eq_sub {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Fintype E] [Algebra F E] {p : ℕ} [Fact p.Prime] [CharP F p] {N : ℕ} (hN : 0 < N)
    {η : E} (hη : IsPrimitiveRoot η (Fintype.card E - 1)) (a : E) :
    ((Finset.univ.filter fun j : Fin (Fintype.card E - 1) ↦
        Algebra.trace F E (a * (η ^ N) ^ (j : ℕ)) ≠ 0).card : ℂ) =
      (Fintype.card E : ℂ) - zeroCountCharSum F p N a := by
  have hE_gt : 1 < Fintype.card E := Fintype.one_lt_card
  have hm_pos : 0 < Fintype.card E - 1 := by omega
  have hη_ne : η ≠ 0 := hη.ne_zero hm_pos.ne'
  have hcard_bij :
      (Finset.univ.filter fun j : Fin (Fintype.card E - 1) ↦
          Algebra.trace F E (a * (η ^ N) ^ (j : ℕ)) ≠ 0).card =
        (Finset.univ.filter fun x : E ↦ Algebra.trace F E (a * x ^ N) ≠ 0).card := by
    classical
    let powEquiv : Fin (Fintype.card E - 1) ≃ Eˣ :=
      Equiv.ofBijective (fun j ↦ Units.mk0 (η ^ (j : ℕ)) (pow_ne_zero _ hη_ne))
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun j₁ j₂ h ↦ Fin.ext (hη.pow_inj j₁.2 j₂.2 (congrArg Units.val h)),
            by rw [Fintype.card_fin, Fintype.card_units]⟩)
    refine Finset.card_bij (fun j _ ↦ ((powEquiv j : Eˣ) : E)) ?_ ?_ ?_
    · intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change Algebra.trace F E (a * (η ^ (j : ℕ)) ^ N) ≠ 0
      rwa [← pow_mul, mul_comm (j : ℕ) N, pow_mul]
    · intro j₁ _ j₂ _ h
      exact powEquiv.injective (Units.ext h)
    · intro x hx
      have hx' := (Finset.mem_filter.mp hx).2
      have hx0 : x ≠ 0 := by
        rintro rfl
        rw [zero_pow hN.ne', mul_zero, map_zero] at hx'
        exact hx' rfl
      let u : Eˣ := Units.mk0 x hx0
      refine ⟨powEquiv.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have heq : η ^ ((powEquiv.symm u : Fin (Fintype.card E - 1)) : ℕ) = x :=
          congrArg Units.val (powEquiv.apply_symm_apply u)
        rw [← pow_mul, mul_comm N _, pow_mul, heq]
        exact hx'
      · simp [u]
  have hpart :
      (Finset.univ.filter fun x : E ↦ Algebra.trace F E (a * x ^ N) = 0).card +
        (Finset.univ.filter fun j : Fin (Fintype.card E - 1) ↦
          Algebra.trace F E (a * (η ^ N) ^ (j : ℕ)) ≠ 0).card = Fintype.card E := by
    rw [hcard_bij]
    simpa [Finset.card_univ, ne_eq] using
      Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset E)) (p := fun x : E ↦ Algebra.trace F E (a * x ^ N) = 0)
  have hle : (Finset.univ.filter fun x : E ↦ Algebra.trace F E (a * x ^ N) = 0).card ≤
      Fintype.card E := Finset.card_le_univ _
  have hnat :
      (Finset.univ.filter fun j : Fin (Fintype.card E - 1) ↦
          Algebra.trace F E (a * (η ^ N) ^ (j : ℕ)) ≠ 0).card =
        Fintype.card E -
          (Finset.univ.filter fun x : E ↦ Algebra.trace F E (a * x ^ N) = 0).card :=
    Nat.eq_sub_of_add_eq' hpart
  rw [hnat, Nat.cast_sub hle, zeroCountCharSum_eq_card_zero]

private lemma traceAddChar_mul_trace_tower {F E : Type*} [Field F] [Finite F] [Field E]
    [Finite E] [Algebra F E] {p : ℕ} [Fact p.Prime] [CharP F p] [CharP E p] (y : F) (z : E) :
    FiniteField.traceAddChar p F (y * Algebra.trace F E z) =
      FiniteField.traceAddChar p E (algebraMap F E y * z) := by
  let _ : Module.Finite (ZMod p) F := Module.Finite.of_finite
  let _ : Module.Finite F E := Module.Finite.of_finite
  let _ : Module.Finite (ZMod p) E := Module.Finite.of_finite
  have : IsScalarTower (ZMod p) F E := IsScalarTower.of_algebraMap_eq fun x ↦ by
    change algebraMap (ZMod p) E x = algebraMap F E (algebraMap (ZMod p) F x)
    exact DFunLike.congr_fun
      (Subsingleton.elim (algebraMap (ZMod p) E) ((algebraMap F E).comp (algebraMap (ZMod p) F))) x
  have htr : Algebra.trace (ZMod p) F (y * Algebra.trace F E z) =
      Algebra.trace (ZMod p) E (algebraMap F E y * z) := by
    have hsm : Algebra.trace (ZMod p) F (y * Algebra.trace F E z) =
        Algebra.trace (ZMod p) F (Algebra.trace F E (algebraMap F E y * z)) := by
      rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
    exact hsm.trans (Algebra.trace_trace (R := ZMod p) (S := F) (T := E) (algebraMap F E y * z))
  simp only [FiniteField.traceAddChar_apply, htr]

/-- Double-sum expansion of `zeroCountCharSum` over `Fˣ × mulSubgroupH E N`. -/
theorem zeroCountCharSum_eq_sum_mulSubgroupH {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E] {p : ℕ} [Fact p.Prime] [CharP F p]
    [CharP E p] {n N : ℕ} (hnN : n * N = Fintype.card E - 1) (a : E) :
    zeroCountCharSum F p N a =
      ((Fintype.card F : ℂ))⁻¹ *
        ((Fintype.card E : ℂ) + ((Fintype.card F : ℂ) - 1) +
          (N : ℂ) * ∑ y : Fˣ, ∑ z : mulSubgroupH E N,
            FiniteField.traceAddChar p E (a * algebraMap F E (y : F) * ((z : Eˣ) : E))) := by
  have hE_gt : 1 < Fintype.card E := Fintype.one_lt_card
  have hF_gt : 1 < Fintype.card F := Fintype.one_lt_card
  have hN_pos : 0 < N := by
    by_contra! h0
    interval_cases N
    omega
  rw [zeroCountCharSum_def]
  congr 1
  have hy0 := Finset.add_sum_erase (Finset.univ : Finset F)
    (fun y : F ↦ ∑ x : E, FiniteField.traceAddChar p F (y * Algebra.trace F E (a * x ^ N)))
    (Finset.mem_univ (0 : F))
  rw [← hy0]
  have hsum_y0 :
      (∑ x : E, FiniteField.traceAddChar p F ((0 : F) * Algebra.trace F E (a * x ^ N))) =
        (Fintype.card E : ℂ) := by
    simp
  rw [hsum_y0, add_assoc]
  congr 1
  have herase_y :
      (∑ y ∈ (Finset.univ : Finset F).erase 0,
        ∑ x : E, FiniteField.traceAddChar p F (y * Algebra.trace F E (a * x ^ N))) =
      ∑ y : Fˣ, ∑ x : E,
        FiniteField.traceAddChar p F ((y : F) * Algebra.trace F E (a * x ^ N)) := by
    refine Finset.sum_bij (fun y hy ↦ Units.mk0 y (Finset.mem_erase.mp hy).1)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Units.val h)
      (fun u _ ↦ ⟨(u : F), Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩, Units.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [herase_y]
  have hsplit_x : ∀ y : Fˣ,
      (∑ x : E, FiniteField.traceAddChar p F ((y : F) * Algebra.trace F E (a * x ^ N))) =
        1 + (N : ℂ) * ∑ z : mulSubgroupH E N,
          FiniteField.traceAddChar p E (a * algebraMap F E (y : F) * ((z : Eˣ) : E)) := by
    intro y
    have hx0 := Finset.add_sum_erase (Finset.univ : Finset E)
      (fun x : E ↦ FiniteField.traceAddChar p F ((y : F) * Algebra.trace F E (a * x ^ N)))
      (Finset.mem_univ (0 : E))
    rw [zero_pow hN_pos.ne', mul_zero, map_zero, mul_zero, AddChar.map_zero_eq_one] at hx0
    rw [← hx0]
    congr 1
    have herase_x :
        (∑ x ∈ (Finset.univ : Finset E).erase 0,
          FiniteField.traceAddChar p F ((y : F) * Algebra.trace F E (a * x ^ N))) =
        ∑ x : Eˣ, FiniteField.traceAddChar p E
          (a * algebraMap F E (y : F) * ((x ^ N : Eˣ) : E)) := by
      refine Finset.sum_bij (fun x hx ↦ Units.mk0 x (Finset.mem_erase.mp hx).1)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Units.val h)
        (fun u _ ↦ ⟨(u : E), Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩, Units.ext rfl⟩)
        (fun x hx ↦ ?_)
      simp only [Units.val_mk0, Units.val_pow_eq_pow_val, traceAddChar_mul_trace_tower]
      congr 1
      ring
    rw [herase_x]
    let φ : Eˣ →* Eˣ := powMonoidHom N
    have hfib :
        (∑ x : Eˣ, FiniteField.traceAddChar p E
          (a * algebraMap F E (y : F) * ((x ^ N : Eˣ) : E))) =
        ∑ z : mulSubgroupH E N,
          ∑ x ∈ Finset.univ.filter (fun x : Eˣ ↦ φ x = (z : Eˣ)),
            FiniteField.traceAddChar p E (a * algebraMap F E (y : F) * ((x ^ N : Eˣ) : E)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := (Finset.univ : Finset (mulSubgroupH E N)))
        (g := fun x : Eˣ ↦ (⟨φ x, ⟨x, rfl⟩⟩ : mulSubgroupH E N)) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext x
      simp [Subtype.ext_iff]
    rw [hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    obtain ⟨x₀, hx₀⟩ := z.2
    have hcongr :
        (∑ x ∈ Finset.univ.filter (fun x : Eˣ ↦ φ x = (z : Eˣ)),
          FiniteField.traceAddChar p E (a * algebraMap F E (y : F) * ((x ^ N : Eˣ) : E))) =
        ∑ _x ∈ Finset.univ.filter (fun x : Eˣ ↦ φ x = (z : Eˣ)),
          FiniteField.traceAddChar p E (a * algebraMap F E (y : F) * ((z : Eˣ) : E)) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx_eq : x ^ N = (z : Eˣ) := (Finset.mem_filter.mp hx).2
      rw [hx_eq]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hfeq : (Finset.univ.filter (fun x : Eˣ ↦ φ x = (z : Eˣ))) =
        Finset.univ.filter (fun x : Eˣ ↦ φ x = φ x₀) := by
      ext x
      simp [φ, hx₀]
    rw [hfeq, card_fiber_hom φ x₀, natCard_ker_powMonoidHom_units hnN]
  simp_rw [hsplit_x, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_units, nsmul_eq_mul, mul_one, ← Finset.mul_sum, Nat.cast_sub hF_gt.le,
    Nat.cast_one]

private lemma mul_two_mul_card_sub_one_div {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {n N : ℕ} (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2) :
    (N : ℂ) * ((2 * (Fintype.card F - 1) / N : ℕ) : ℂ) = 2 * ((Fintype.card F : ℂ) - 1) := by
  obtain ⟨N', _, d, hN', _, _, _, hd, _⟩ := half_N_dvd_card_sub_one hnN hgcd
  have hN_dvd : N ∣ 2 * (Fintype.card F - 1) := ⟨d, by rw [hd, hN']; ring⟩
  have hnat : N * (2 * (Fintype.card F - 1) / N) = 2 * (Fintype.card F - 1) :=
    Nat.mul_div_cancel' hN_dvd
  have hq_gt : 1 < Fintype.card F := Fintype.one_lt_card
  have hcast := congrArg (Nat.cast : ℕ → ℂ) hnat
  push_cast [Nat.cast_sub hq_gt.le] at hcast
  exact hcast

private lemma zeroCountCharSum_of_unit_sum {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E] {p : ℕ} [Fact p.Prime] [CharP F p]
    [CharP E p] {n N : ℕ} (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2)
    (a : E) {S : ℂ}
    (hsum : (∑ y : Fˣ, ∑ z : mulSubgroupH E N,
        FiniteField.traceAddChar p E (a * algebraMap F E (y : F) * ((z : Eˣ) : E))) =
      ((2 * (Fintype.card F - 1) / N : ℕ) : ℂ) * S) :
    zeroCountCharSum F p N a =
      ((Fintype.card E : ℂ) + ((Fintype.card F : ℂ) - 1) * (1 + 2 * S)) /
        (Fintype.card F : ℂ) := by
  have hZ := zeroCountCharSum_eq_sum_mulSubgroupH (F := F) (E := E) (p := p) hnN a
  have hN_mul := mul_two_mul_card_sub_one_div (F := F) (E := E) hnN hgcd
  rw [hZ, hsum, ← mul_assoc, hN_mul, div_eq_inv_mul _ (Fintype.card F : ℂ)]
  congr 1
  ring

/-- Exact evaluation of `zeroCountCharSum` for nonzero square `a : E` when `p % 4 = 1`. -/
theorem zeroCountCharSum_of_isSquare_of_mod_four_eq_one {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {p : ℕ} [Fact p.Prime] [CharP F p] [CharP E p]
    (hp_mod : p % 4 = 1) {e r : ℕ} (hcardF : Fintype.card F = p ^ e)
    (hfin : Module.finrank F E = r) (hr_even : Even r) (hr_pos : 0 < r) {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2)
    {a : E} (ha : a ≠ 0) (hsq : IsSquare a) :
    zeroCountCharSum F p N a =
      ((Fintype.card E : ℂ) - ((Fintype.card F : ℂ) - 1) * (Fintype.card F : ℂ) ^ (r / 2)) /
        (Fintype.card F : ℂ) := by
  classical
  have hp_odd : p ≠ 2 := by omega
  let ua : Eˣ := Units.mk0 a ha
  have h1 : (∑ y : Fˣ, ∑ z : mulSubgroupH E N,
      FiniteField.traceAddChar p E (a * algebraMap F E (y : F) * ((z : Eˣ) : E))) =
    ((2 * (Fintype.card F - 1) / N : ℕ) : ℂ) *
      ∑ u ∈ squareUnits E, FiniteField.traceAddChar p E (u : E) := by
    simpa [ua] using sum_mulHomPhi_traceAddChar_of_isSquare (F := F) (E := E) (p := p) hp_odd
      (hfin ▸ hr_even) hnN hgcd ua hsq
  rw [zeroCountCharSum_of_unit_sum hnN hgcd a h1,
    sum_squareUnits_traceAddChar_of_mod_four_eq_one hp_mod hcardF hfin hr_even hr_pos]
  congr 1
  ring

/-- Exact evaluation of `zeroCountCharSum` for nonzero square `a : E` when `p % 4 = 3`. -/
theorem zeroCountCharSum_of_isSquare_of_mod_four_eq_three {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {p : ℕ} [Fact p.Prime] [CharP F p] [CharP E p]
    (hp_mod : p % 4 = 3) {e r : ℕ} (hcardF : Fintype.card F = p ^ e)
    (hfin : Module.finrank F E = r) (hr_even : Even r) (hr_pos : 0 < r) {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2)
    {a : E} (ha : a ≠ 0) (hsq : IsSquare a) :
    zeroCountCharSum F p N a =
      ((Fintype.card E : ℂ) -
          (-1 : ℂ) ^ (e * r / 2) * ((Fintype.card F : ℂ) - 1) * (Fintype.card F : ℂ) ^ (r / 2)) /
        (Fintype.card F : ℂ) := by
  classical
  have hp_odd : p ≠ 2 := by omega
  let ua : Eˣ := Units.mk0 a ha
  have h1 : (∑ y : Fˣ, ∑ z : mulSubgroupH E N,
      FiniteField.traceAddChar p E (a * algebraMap F E (y : F) * ((z : Eˣ) : E))) =
    ((2 * (Fintype.card F - 1) / N : ℕ) : ℂ) *
      ∑ u ∈ squareUnits E, FiniteField.traceAddChar p E (u : E) := by
    simpa [ua] using sum_mulHomPhi_traceAddChar_of_isSquare (F := F) (E := E) (p := p) hp_odd
      (hfin ▸ hr_even) hnN hgcd ua hsq
  rw [zeroCountCharSum_of_unit_sum hnN hgcd a h1,
    sum_squareUnits_traceAddChar_of_mod_four_eq_three hp_mod hcardF hfin hr_even hr_pos]
  congr 1
  ring

/-- Exact evaluation of `zeroCountCharSum` for non-square `a : E` when `p % 4 = 1`. -/
theorem zeroCountCharSum_of_not_isSquare_of_mod_four_eq_one {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {p : ℕ} [Fact p.Prime] [CharP F p] [CharP E p]
    (hp_mod : p % 4 = 1) {e r : ℕ} (hcardF : Fintype.card F = p ^ e)
    (hfin : Module.finrank F E = r) (hr_even : Even r) (hr_pos : 0 < r) {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2)
    {a : E} (hnsq : ¬ IsSquare a) :
    zeroCountCharSum F p N a =
      ((Fintype.card E : ℂ) + ((Fintype.card F : ℂ) - 1) * (Fintype.card F : ℂ) ^ (r / 2)) /
        (Fintype.card F : ℂ) := by
  classical
  have hp_odd : p ≠ 2 := by omega
  have ha : a ≠ 0 := by
    rintro rfl
    exact hnsq IsSquare.zero
  let ua : Eˣ := Units.mk0 a ha
  have h1 : (∑ y : Fˣ, ∑ z : mulSubgroupH E N,
      FiniteField.traceAddChar p E (a * algebraMap F E (y : F) * ((z : Eˣ) : E))) =
    ((2 * (Fintype.card F - 1) / N : ℕ) : ℂ) *
      ∑ u ∈ nonsquareUnits E, FiniteField.traceAddChar p E (u : E) := by
    simpa [ua] using sum_mulHomPhi_traceAddChar_of_not_isSquare (F := F) (E := E) (p := p) hp_odd
      (hfin ▸ hr_even) hnN hgcd ua hnsq
  rw [zeroCountCharSum_of_unit_sum hnN hgcd a h1,
    sum_nonsquareUnits_traceAddChar_of_mod_four_eq_one hp_mod hcardF hfin hr_even hr_pos]
  congr 1
  ring

/-- Exact evaluation of `zeroCountCharSum` for non-square `a : E` when `p % 4 = 3`. -/
theorem zeroCountCharSum_of_not_isSquare_of_mod_four_eq_three {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {p : ℕ} [Fact p.Prime] [CharP F p] [CharP E p]
    (hp_mod : p % 4 = 3) {e r : ℕ} (hcardF : Fintype.card F = p ^ e)
    (hfin : Module.finrank F E = r) (hr_even : Even r) (hr_pos : 0 < r) {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2)
    {a : E} (hnsq : ¬ IsSquare a) :
    zeroCountCharSum F p N a =
      ((Fintype.card E : ℂ) +
          (-1 : ℂ) ^ (e * r / 2) * ((Fintype.card F : ℂ) - 1) * (Fintype.card F : ℂ) ^ (r / 2)) /
        (Fintype.card F : ℂ) := by
  classical
  have hp_odd : p ≠ 2 := by omega
  have ha : a ≠ 0 := by
    rintro rfl
    exact hnsq IsSquare.zero
  let ua : Eˣ := Units.mk0 a ha
  have h1 : (∑ y : Fˣ, ∑ z : mulSubgroupH E N,
      FiniteField.traceAddChar p E (a * algebraMap F E (y : F) * ((z : Eˣ) : E))) =
    ((2 * (Fintype.card F - 1) / N : ℕ) : ℂ) *
      ∑ u ∈ nonsquareUnits E, FiniteField.traceAddChar p E (u : E) := by
    simpa [ua] using sum_mulHomPhi_traceAddChar_of_not_isSquare (F := F) (E := E) (p := p) hp_odd
      (hfin ▸ hr_even) hnN hgcd ua hnsq
  rw [zeroCountCharSum_of_unit_sum hnN hgcd a h1,
    sum_nonsquareUnits_traceAddChar_of_mod_four_eq_three hp_mod hcardF hfin hr_even hr_pos]
  congr 1
  ring

private lemma odd_prime_mod_four_cases {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) :
    p % 4 = 1 ∨ p % 4 = 3 := by
  have hp_prime : Nat.Prime p := Fact.out
  obtain ⟨m, rfl⟩ := hp_prime.odd_of_ne_two hp_odd
  omega

/-- Combined two-branch evaluation of `zeroCountCharSum` for nonzero square `a : E`. -/
theorem zeroCountCharSum_of_isSquare {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {p : ℕ} [Fact p.Prime] [CharP F p] [CharP E p]
    (hp_odd : p ≠ 2) {e r : ℕ} (hcardF : Fintype.card F = p ^ e)
    (hfin : Module.finrank F E = r) (hr_even : Even r) (hr_pos : 0 < r) {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2)
    {a : E} (ha : a ≠ 0) (hsq : IsSquare a) :
    zeroCountCharSum F p N a =
      if p % 4 = 1 then
        ((Fintype.card E : ℂ) - ((Fintype.card F : ℂ) - 1) * (Fintype.card F : ℂ) ^ (r / 2)) /
          (Fintype.card F : ℂ)
      else
        ((Fintype.card E : ℂ) -
            (-1 : ℂ) ^ (e * r / 2) * ((Fintype.card F : ℂ) - 1) * (Fintype.card F : ℂ) ^ (r / 2)) /
          (Fintype.card F : ℂ) := by
  rcases odd_prime_mod_four_cases hp_odd with h1 | h3
  · rw [ite_eq_left h1]
    exact zeroCountCharSum_of_isSquare_of_mod_four_eq_one h1 hcardF hfin hr_even hr_pos hnN hgcd
      ha hsq
  · rw [ite_eq_right (by omega)]
    exact zeroCountCharSum_of_isSquare_of_mod_four_eq_three h3 hcardF hfin hr_even hr_pos hnN hgcd
      ha hsq

/-- Combined two-branch evaluation of `zeroCountCharSum` for non-square `a : E`. -/
theorem zeroCountCharSum_of_not_isSquare {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {p : ℕ} [Fact p.Prime] [CharP F p] [CharP E p]
    (hp_odd : p ≠ 2) {e r : ℕ} (hcardF : Fintype.card F = p ^ e)
    (hfin : Module.finrank F E = r) (hr_even : Even r) (hr_pos : 0 < r) {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2)
    {a : E} (hnsq : ¬ IsSquare a) :
    zeroCountCharSum F p N a =
      if p % 4 = 1 then
        ((Fintype.card E : ℂ) + ((Fintype.card F : ℂ) - 1) * (Fintype.card F : ℂ) ^ (r / 2)) /
          (Fintype.card F : ℂ)
      else
        ((Fintype.card E : ℂ) +
            (-1 : ℂ) ^ (e * r / 2) * ((Fintype.card F : ℂ) - 1) * (Fintype.card F : ℂ) ^ (r / 2)) /
          (Fintype.card F : ℂ) := by
  rcases odd_prime_mod_four_cases hp_odd with h1 | h3
  · rw [ite_eq_left h1]
    exact zeroCountCharSum_of_not_isSquare_of_mod_four_eq_one h1 hcardF hfin hr_even hr_pos hnN
      hgcd hnsq
  · rw [ite_eq_right (by omega)]
    exact zeroCountCharSum_of_not_isSquare_of_mod_four_eq_three h3 hcardF hfin hr_even hr_pos hnN
      hgcd hnsq

/-- Rational evaluation of the extended codeword weight for nonzero square `a : E`. -/
theorem card_trace_mul_pow_N_ne_zero_of_isSquare {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Fintype E] [Algebra F E] {p : ℕ} [Fact p.Prime] [CharP F p]
    [CharP E p] (hp_odd : p ≠ 2) {e r : ℕ} (hcardF : Fintype.card F = p ^ e)
    (hfin : Module.finrank F E = r) (hr_even : Even r) (hr_pos : 0 < r) {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2)
    {η : E} (hη : IsPrimitiveRoot η (Fintype.card E - 1)) {a : E} (ha : a ≠ 0)
    (hsq : IsSquare a) :
    ((Finset.univ.filter fun j : Fin (Fintype.card E - 1) ↦
        Algebra.trace F E (a * (η ^ N) ^ (j : ℕ)) ≠ 0).card : ℚ) =
      if p % 4 = 1 then
        (Fintype.card E : ℚ) -
          ((Fintype.card E : ℚ) - ((Fintype.card F : ℚ) - 1) * (Fintype.card F : ℚ) ^ (r / 2)) /
            (Fintype.card F : ℚ)
      else
        (Fintype.card E : ℚ) -
          ((Fintype.card E : ℚ) -
              (-1 : ℚ) ^ (e * r / 2) * ((Fintype.card F : ℚ) - 1) *
                (Fintype.card F : ℚ) ^ (r / 2)) /
            (Fintype.card F : ℚ) := by
  have hN_pos : 0 < N := by
    have hE_gt : 1 < Fintype.card E := Fintype.one_lt_card
    by_contra! h0
    interval_cases N
    omega
  have hc := card_trace_mul_pow_N_ne_zero_eq_sub (F := F) (E := E) (p := p) hN_pos hη a
  rw [zeroCountCharSum_of_isSquare hp_odd hcardF hfin hr_even hr_pos hnN hgcd ha hsq] at hc
  apply Rat.cast_injective (α := ℂ)
  rw [Rat.cast_natCast, hc]
  split_ifs <;> push_cast <;> rfl

/-- Rational evaluation of the extended codeword weight for non-square `a : E`. -/
theorem card_trace_mul_pow_N_ne_zero_of_not_isSquare {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Fintype E] [Algebra F E] {p : ℕ} [Fact p.Prime] [CharP F p]
    [CharP E p] (hp_odd : p ≠ 2) {e r : ℕ} (hcardF : Fintype.card F = p ^ e)
    (hfin : Module.finrank F E = r) (hr_even : Even r) (hr_pos : 0 < r) {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2)
    {η : E} (hη : IsPrimitiveRoot η (Fintype.card E - 1)) {a : E} (hnsq : ¬ IsSquare a) :
    ((Finset.univ.filter fun j : Fin (Fintype.card E - 1) ↦
        Algebra.trace F E (a * (η ^ N) ^ (j : ℕ)) ≠ 0).card : ℚ) =
      if p % 4 = 1 then
        (Fintype.card E : ℚ) -
          ((Fintype.card E : ℚ) + ((Fintype.card F : ℚ) - 1) * (Fintype.card F : ℚ) ^ (r / 2)) /
            (Fintype.card F : ℚ)
      else
        (Fintype.card E : ℚ) -
          ((Fintype.card E : ℚ) +
              (-1 : ℚ) ^ (e * r / 2) * ((Fintype.card F : ℚ) - 1) *
                (Fintype.card F : ℚ) ^ (r / 2)) /
            (Fintype.card F : ℚ) := by
  have hN_pos : 0 < N := by
    have hE_gt : 1 < Fintype.card E := Fintype.one_lt_card
    by_contra! h0
    interval_cases N
    omega
  have hc := card_trace_mul_pow_N_ne_zero_eq_sub (F := F) (E := E) (p := p) hN_pos hη a
  rw [zeroCountCharSum_of_not_isSquare hp_odd hcardF hfin hr_even hr_pos hnN hgcd hnsq] at hc
  apply Rat.cast_injective (α := ℂ)
  rw [Rat.cast_natCast, hc]
  split_ifs <;> push_cast <;> rfl

private lemma card_dvd_sub_and_add_pow_half {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {r : ℕ} (hfin : Module.finrank F E = r)
    (hr_even : Even r) (hr_pos : 0 < r) :
    (Fintype.card F - 1) * Fintype.card F ^ (r / 2) ≤ Fintype.card E ∧
      Fintype.card F ∣ Fintype.card E - (Fintype.card F - 1) * Fintype.card F ^ (r / 2) ∧
      Fintype.card F ∣ Fintype.card E + (Fintype.card F - 1) * Fintype.card F ^ (r / 2) := by
  set q := Fintype.card F
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hcardE : Fintype.card E = q ^ r := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F),
      Nat.card_eq_fintype_card, hfin]
  rcases hr_even with ⟨m, rfl⟩
  have hm_pos : 0 < m := by omega
  have hr2 : (m + m) / 2 = m := by omega
  rw [hr2, hcardE]
  have hq_dvd_qm : q ∣ q ^ m := dvd_pow_self q hm_pos.ne'
  have hq_dvd_q2m : q ∣ q ^ (m + m) := dvd_pow_self q (by omega)
  have hle : (q - 1) * q ^ m ≤ q ^ (m + m) := by
    have h1 : (q - 1) * q ^ m ≤ q * q ^ m := Nat.mul_le_mul_right _ (by omega)
    have h2 : q * q ^ m = q ^ (m + 1) := (pow_succ' q m).symm
    have h3 : q ^ (m + 1) ≤ q ^ (m + m) := Nat.pow_le_pow_right hq_gt.le (by omega)
    omega
  exact ⟨hle, Nat.dvd_sub hq_dvd_q2m (dvd_mul_of_dvd_right hq_dvd_qm _),
    dvd_add hq_dvd_q2m (dvd_mul_of_dvd_right hq_dvd_qm _)⟩

/-- Natural-number evaluation of the extended codeword weight for nonzero square `a : E`. -/
theorem card_trace_mul_pow_N_ne_zero_nat_of_isSquare {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Fintype E] [Algebra F E] {p : ℕ} [Fact p.Prime] [CharP F p]
    [CharP E p] (hp_odd : p ≠ 2) {e r : ℕ} (hcardF : Fintype.card F = p ^ e)
    (hfin : Module.finrank F E = r) (hr_even : Even r) (hr_pos : 0 < r) {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2)
    {η : E} (hη : IsPrimitiveRoot η (Fintype.card E - 1)) {a : E} (ha : a ≠ 0)
    (hsq : IsSquare a) :
    (Finset.univ.filter fun j : Fin (Fintype.card E - 1) ↦
        Algebra.trace F E (a * (η ^ N) ^ (j : ℕ)) ≠ 0).card =
      Fintype.card E -
        if p % 4 = 1 ∨ Even (e * r / 2) then
          (Fintype.card E - (Fintype.card F - 1) * Fintype.card F ^ (r / 2)) / Fintype.card F
        else
          (Fintype.card E + (Fintype.card F - 1) * Fintype.card F ^ (r / 2)) / Fintype.card F := by
  have hrat := card_trace_mul_pow_N_ne_zero_of_isSquare hp_odd hcardF hfin hr_even hr_pos hnN hgcd
    hη ha hsq
  obtain ⟨hle_sub, hdvd_sub, hdvd_add⟩ := card_dvd_sub_and_add_pow_half hfin hr_even hr_pos
  have hq_gt : 1 < Fintype.card F := Fintype.one_lt_card
  have hq_le2 : 2 ≤ Fintype.card F := by omega
  have hq_ne : (Fintype.card F : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdiv_sub_le :
      (Fintype.card E - (Fintype.card F - 1) * Fintype.card F ^ (r / 2)) / Fintype.card F ≤
        Fintype.card E :=
    Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
  have hdiv_add_le :
      (Fintype.card E + (Fintype.card F - 1) * Fintype.card F ^ (r / 2)) / Fintype.card F ≤
        Fintype.card E := by
    apply Nat.div_le_of_le_mul
    calc
      Fintype.card E + (Fintype.card F - 1) * Fintype.card F ^ (r / 2)
          ≤ Fintype.card E + Fintype.card E := Nat.add_le_add_left hle_sub _
      _ = Fintype.card E * 2 := (mul_two _).symm
      _ ≤ Fintype.card E * Fintype.card F := Nat.mul_le_mul_left _ hq_le2
      _ = Fintype.card F * Fintype.card E := mul_comm _ _
  apply Nat.cast_injective (R := ℚ)
  rw [hrat]
  by_cases hp1 : p % 4 = 1
  · rw [ite_eq_left hp1, ite_eq_left (Or.inl hp1), Nat.cast_sub hdiv_sub_le,
      Nat.cast_div hdvd_sub hq_ne, Nat.cast_sub hle_sub, Nat.cast_mul, Nat.cast_sub hq_gt.le,
      Nat.cast_one, Nat.cast_pow]
  · rcases Nat.even_or_odd (e * r / 2) with hev | hodd
    · have hcond : p % 4 = 1 ∨ Even (e * r / 2) := Or.inr hev
      rw [ite_eq_right hp1, ite_eq_left hcond, Nat.cast_sub hdiv_sub_le,
        Nat.cast_div hdvd_sub hq_ne, Nat.cast_sub hle_sub, Nat.cast_mul, Nat.cast_sub hq_gt.le,
        Nat.cast_one, Nat.cast_pow, hev.neg_one_pow, one_mul]
    · have hcond : ¬ (p % 4 = 1 ∨ Even (e * r / 2)) := by
        rw [not_or, Nat.not_even_iff_odd]
        exact ⟨hp1, hodd⟩
      rw [ite_eq_right hp1, ite_eq_right hcond, Nat.cast_sub hdiv_add_le,
        Nat.cast_div hdvd_add hq_ne, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hq_gt.le,
        Nat.cast_one, Nat.cast_pow, hodd.neg_one_pow]
      ring

/-- Natural-number evaluation of the extended codeword weight for non-square `a : E`. -/
theorem card_trace_mul_pow_N_ne_zero_nat_of_not_isSquare {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Fintype E] [Algebra F E] {p : ℕ} [Fact p.Prime] [CharP F p]
    [CharP E p] (hp_odd : p ≠ 2) {e r : ℕ} (hcardF : Fintype.card F = p ^ e)
    (hfin : Module.finrank F E = r) (hr_even : Even r) (hr_pos : 0 < r) {n N : ℕ}
    (hnN : n * N = Fintype.card E - 1)
    (hgcd : Nat.gcd ((Fintype.card E - 1) / (Fintype.card F - 1)) N = 2)
    {η : E} (hη : IsPrimitiveRoot η (Fintype.card E - 1)) {a : E} (hnsq : ¬ IsSquare a) :
    (Finset.univ.filter fun j : Fin (Fintype.card E - 1) ↦
        Algebra.trace F E (a * (η ^ N) ^ (j : ℕ)) ≠ 0).card =
      Fintype.card E -
        if p % 4 = 1 ∨ Even (e * r / 2) then
          (Fintype.card E + (Fintype.card F - 1) * Fintype.card F ^ (r / 2)) / Fintype.card F
        else
          (Fintype.card E - (Fintype.card F - 1) * Fintype.card F ^ (r / 2)) / Fintype.card F := by
  have hrat := card_trace_mul_pow_N_ne_zero_of_not_isSquare hp_odd hcardF hfin hr_even hr_pos hnN
    hgcd hη hnsq
  obtain ⟨hle_sub, hdvd_sub, hdvd_add⟩ := card_dvd_sub_and_add_pow_half hfin hr_even hr_pos
  have hq_gt : 1 < Fintype.card F := Fintype.one_lt_card
  have hq_le2 : 2 ≤ Fintype.card F := by omega
  have hq_ne : (Fintype.card F : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdiv_sub_le :
      (Fintype.card E - (Fintype.card F - 1) * Fintype.card F ^ (r / 2)) / Fintype.card F ≤
        Fintype.card E :=
    Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
  have hdiv_add_le :
      (Fintype.card E + (Fintype.card F - 1) * Fintype.card F ^ (r / 2)) / Fintype.card F ≤
        Fintype.card E := by
    apply Nat.div_le_of_le_mul
    calc
      Fintype.card E + (Fintype.card F - 1) * Fintype.card F ^ (r / 2)
          ≤ Fintype.card E + Fintype.card E := Nat.add_le_add_left hle_sub _
      _ = Fintype.card E * 2 := (mul_two _).symm
      _ ≤ Fintype.card E * Fintype.card F := Nat.mul_le_mul_left _ hq_le2
      _ = Fintype.card F * Fintype.card E := mul_comm _ _
  apply Nat.cast_injective (R := ℚ)
  rw [hrat]
  by_cases hp1 : p % 4 = 1
  · rw [ite_eq_left hp1, ite_eq_left (Or.inl hp1), Nat.cast_sub hdiv_add_le,
      Nat.cast_div hdvd_add hq_ne, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hq_gt.le,
      Nat.cast_one, Nat.cast_pow]
  · rcases Nat.even_or_odd (e * r / 2) with hev | hodd
    · have hcond : p % 4 = 1 ∨ Even (e * r / 2) := Or.inr hev
      rw [ite_eq_right hp1, ite_eq_left hcond, Nat.cast_sub hdiv_add_le,
        Nat.cast_div hdvd_add hq_ne, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hq_gt.le,
        Nat.cast_one, Nat.cast_pow, hev.neg_one_pow, one_mul]
    · have hcond : ¬ (p % 4 = 1 ∨ Even (e * r / 2)) := by
        rw [not_or, Nat.not_even_iff_odd]
        exact ⟨hp1, hodd⟩
      rw [ite_eq_right hp1, ite_eq_right hcond, Nat.cast_sub hdiv_sub_le,
        Nat.cast_div hdvd_sub hq_ne, Nat.cast_sub hle_sub, Nat.cast_mul, Nat.cast_sub hq_gt.le,
        Nat.cast_one, Nat.cast_pow, hodd.neg_one_pow]
      ring

end CharacterSumZ

end Papers.arxiv_2110_00805

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Marius Tărnăuceanu, "A new Menon-type identity derived from group actions", arXiv:2105.12241,
   https://arxiv.org/abs/2105.12241. Original paper copyright (c) 2021 Marius Tărnăuceanu,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2105_12241.Action

import PaperLib.NumberTheory.ArithmeticFunction.Menon
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Positivity

/-!
# A New Menon-Type Identity Derived from Group Actions

This module formalizes Section 1 and completes Section 2 of Marius Tărnăuceanu, *A new Menon-type
identity derived from group actions*, `arXiv:2105.12241`
(`main.tex`).
Combining the weighted Cauchy–Frobenius–Burnside orbit-counting lemma with the natural unit-power
action $a \cdot g = g^a$ of $(\mathbb{Z}/|G|\mathbb{Z})^\times$ on a finite group $G$ from
`Papers/arxiv_2105_12241/Action.lean`, we prove the Menon-type identity connecting the subset
element-order sums $\psi(G_{\gcd(a - 1, |G|)})$ on power-solution loci $G_m = \{g \in G \mid
g^m = 1\}$ to the cyclic subgroup order sum $\sigma(G) = \sum_{H \in C(G)} |H|$, deduce its
divisor-totient expansion in terms of cyclic subgroup counts $n_d(G)$, specialize $G$ to the cyclic
group $\mathbb{Z}/n\mathbb{Z}$, and establish the resulting two-sided quadratic GCD sum bounds on
$\sigma_1(n)$ via the prime-divisor lower bound on $\psi(\mathbb{Z}/n\mathbb{Z})$.

## Main declarations

- **Classical Menon's identity (`Papers.arxiv_2105_12241`)**:
  - `Papers.arxiv_2105_12241.menon_identity`, `Papers.arxiv_2105_12241.menon_identity_Icc`:
    $\sum_{a \in (\mathbb{Z}/n\mathbb{Z})^\times} \gcd(a - 1, n) = \varphi(n)\,\tau(n)$ over
    $(\mathbb{Z}/n\mathbb{Z})^\times$ and over $\{a \in [1, n] \mid \gcd(a, n) = 1\}$.
- **Weighted form of Burnside's lemma and constant-weight specialization
  (`Papers.arxiv_2105_12241`)**:
  - `Papers.arxiv_2105_12241.weighted_burnside`,
    `Papers.arxiv_2105_12241.weighted_burnside_finsum`,
    `Papers.arxiv_2105_12241.weighted_burnside_field`:
    $\sum_{\omega \in X / G} w(\omega) = |G|^{-1} \sum_{g \in G} \sum_{x \in \mathrm{Fix}(g)}
    w(x)$ for orbit-invariant weights valued in a commutative $\mathbb{Q}$-algebra or a field of
    characteristic zero.
  - `Papers.arxiv_2105_12241.burnside_of_weighted_burnside`: constant-weight specialization
    $w = 1$ recovering $|X / G| = |G|^{-1} \sum_{g \in G} |\mathrm{Fix}(g)|$.
- **Main Menon-type group identity and divisor-count reformulation
  (`Papers.arxiv_2105_12241`)**:
  - `Papers.arxiv_2105_12241.theorem_one`, `Papers.arxiv_2105_12241.theorem_one_Icc`:
    $\sum_{a \in (\mathbb{Z}/|G|\mathbb{Z})^\times} \psi(G_{\gcd(a - 1, |G|)}) =
    \varphi(|G|)\,\sigma(G)$ over $(\mathbb{Z}/|G|\mathbb{Z})^\times$ and over coprime integers in
    $[1, |G|]$.
  - `Papers.arxiv_2105_12241.theorem_one_divisor_sum`:
    $\sum_{a \in (\mathbb{Z}/|G|\mathbb{Z})^\times} \sum_{d \mid \gcd(a - 1, |G|)}
    d\,\varphi(d)\,n_d(G) = \varphi(|G|)\,\sigma(G)$.
- **Cyclic specialization and Herzog–Longobardi–Maj two-sided divisor-sum bounds
  (`Papers.arxiv_2105_12241`)**:
  - `Papers.arxiv_2105_12241.corollary_two`, `Papers.arxiv_2105_12241.corollary_two_pos`,
    `Papers.arxiv_2105_12241.corollary_two_Icc`:
    $\sum_{a \in (\mathbb{Z}/n\mathbb{Z})^\times} \psi(\mathbb{Z}_{\gcd(a - 1, n)}) =
    \varphi(n)\,\sigma_1(n)$.
  - `Papers.arxiv_2105_12241.minFac_maxPrimeFac_isLeast_isGreatest`: verification that `n.minFac`
    and `n.maxPrimeFac` are the smallest and largest prime divisors of $n \ge 2$.
  - `Papers.arxiv_2105_12241.cyclicElementOrderSum_le_sq`,
    `Papers.arxiv_2105_12241.minFac_div_maxPrimeFac_add_one_mul_sq_le_cyclicElementOrderSum`:
    $\frac{q}{p + 1} n^2 \le \psi(\mathbb{Z}_n) \le n^2$ for $n \ge 2$ ($n \ge 1$ for the upper
    bound), where $q = \mathrm{minFac}(n)$ and $p = \mathrm{maxPrimeFac}(n)$.
  - `Papers.arxiv_2105_12241.corollary_three`, `Papers.arxiv_2105_12241.corollary_three_Icc`,
    `Papers.arxiv_2105_12241.corollary_three_real`:
    $\frac{q}{p + 1} \frac{1}{\varphi(n)} \sum_{a \in (\mathbb{Z}/n\mathbb{Z})^\times}
    \gcd(a - 1, n)^2 \le \sigma_1(n) \le \frac{1}{\varphi(n)}
    \sum_{a \in (\mathbb{Z}/n\mathbb{Z})^\times} \gcd(a - 1, n)^2$ for $n \ge 2$ over
    $\mathbb{Q}$ and $\mathbb{R}$.
- **Concrete intended-domain witnesses (`Papers.arxiv_2105_12241`)**:
  - `Papers.arxiv_2105_12241.theorem_one_witness_perm_fin_three`: verifies the main group identity
    and its divisor-sum form on the non-abelian symmetric group
    $S_3 = \mathrm{Equiv.Perm}\ (\mathrm{Fin}\ 3)$ ($20 = 2 \cdot 10$).
  - `Papers.arxiv_2105_12241.corollary_two_three_witness_six`: verifies the cyclic specialization
    ($24 = 2 \cdot 12$) and strictness on both sides of the two-sided $\sigma_1(n)$ bounds
    ($10 < 12 < 20$) at $n = 6$ ($q = 2, p = 3$).

## Source correspondence

- `main.tex` (`arXiv:2105.12241`):
  - Section 1 (`lines 54–60`, Menon's identity): `menon_identity`, `menon_identity_Icc`.
  - Section 1 (`lines 64–74`, Weighted Form of Burnside's Lemma, eq. `(1)` and `line 73` remark):
    `weighted_burnside`, `weighted_burnside_finsum`, `weighted_burnside_field`,
    `burnside_of_weighted_burnside`.
  - Section 1 (`lines 83–93`, eq. `(2)` and eq. `(3)`) and Section 2 (`lines 122–125`):
    `theorem_one`, `theorem_one_Icc`, `theorem_one_divisor_sum`.
  - Section 1 (`lines 96–102`, eq. `(4)`): `corollary_two`, `corollary_two_pos`,
    `corollary_two_Icc`.
  - Section 1 (`lines 105–111`, cyclic element-order bounds and eq. `(5)`):
    `minFac_maxPrimeFac_isLeast_isGreatest`, `cyclicElementOrderSum_le_sq`,
    `minFac_div_maxPrimeFac_add_one_mul_sq_le_cyclicElementOrderSum`, `corollary_three`,
    `corollary_three_Icc`, `corollary_three_real`.
  - Concrete non-abelian and composite intended-domain witnesses:
    `theorem_one_witness_perm_fin_three`, `corollary_two_three_witness_six`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_12241

open scoped UnitsPowAction

/-! ### 1. Classical Menon's Identity and Coprime-Interval Transport -/

section Menon

private lemma sum_units_eq_sum_Icc_coprime {M : Type*} [AddCommMonoid M] {n : ℕ} [NeZero n]
    (f : ℕ → M) :
    ∑ a : (ZMod n)ˣ, f (Nat.gcd ((a : ZMod n) - 1).val n) =
      ∑ a ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), f (Nat.gcd (a - 1) n) := by
  rcases eq_or_ne n 1 with rfl | hn1
  · have hfilter : (Finset.Icc 1 1).filter (Nat.Coprime · 1) = {1} := by decide
    rw [Finset.univ_unique, Finset.sum_singleton, hfilter, Finset.sum_singleton]
    have h0 : ((default : (ZMod 1)ˣ) : ZMod 1) - 1 = 0 := Subsingleton.elim _ _
    simp [h0]
  · refine Finset.sum_bij (fun (u : (ZMod n)ˣ) _ ↦ (u : ZMod n).val) ?_ ?_ ?_ ?_
    · intro u _
      have hcop : Nat.Coprime (u : ZMod n).val n := ZMod.val_coe_unit_coprime u
      have hne0 : (u : ZMod n).val ≠ 0 :=
        fun h0 ↦ hn1 (by rwa [h0, Nat.coprime_zero_left] at hcop)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hne0, (ZMod.val_lt _).le⟩, hcop⟩
    · intro u₁ _ u₂ _ h
      exact Units.ext (ZMod.val_injective n h)
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haIcc, hcop⟩
      rcases Finset.mem_Icc.mp haIcc with ⟨_, han⟩
      have halt : a < n :=
        lt_of_le_of_ne han fun heq ↦ hn1 (by rwa [heq, Nat.coprime_self] at hcop)
      refine ⟨ZMod.unitOfCoprime a hcop, Finset.mem_univ _, ?_⟩
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt halt]
    · intro u _
      rw [Nat.gcd_zmod_unit_sub_one_eq]

/-- **Menon's identity** (`(ZMod n)ˣ` form): for every positive integer `n` (`[NeZero n]`),
`∑ a : (ZMod n)ˣ, Nat.gcd ((a : ZMod n) - 1).val n = n.totient * n.divisors.card`. -/
theorem menon_identity {n : ℕ} [NeZero n] :
    ∑ a : (ZMod n)ˣ, Nat.gcd ((a : ZMod n) - 1).val n = n.totient * n.divisors.card :=
  Nat.sum_gcd_zmod_unit_sub_one

/-- **Menon's identity** (`Finset.Icc` coprime-residue form): for every positive integer `n`,
`∑ a ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), Nat.gcd (a - 1) n = n.totient * n.divisors.card`.
-/
theorem menon_identity_Icc {n : ℕ} (hn : 0 < n) :
    ∑ a ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), Nat.gcd (a - 1) n =
      n.totient * n.divisors.card :=
  Nat.sum_Icc_coprime_gcd_sub_one hn

end Menon

/-! ### 2. Weighted Form of Burnside's Lemma and Constant-Weight Specialization -/

section WeightedBurnside

/-- **Weighted Form of Burnside's Lemma** (`Fintype` commutative `ℚ`-algebra form): for a finite
group `G` acting on `X` with finite orbit space and finite fixed-point sets, and a weight function
`w : X → R` into a commutative `ℚ`-algebra `R` that is constant along `G`-orbits, the sum of orbit
weights equals `|G|⁻¹` times the sum over `g : G` of the weights of points fixed by `g`. -/
theorem weighted_burnside {G X R : Type*} [Group G] [Fintype G] [MulAction G X]
    [Fintype (MulAction.orbitRel.Quotient G X)] [∀ g : G, Fintype (MulAction.fixedBy X g)]
    [CommRing R] [Algebra ℚ R] (w : X → R) (hw : ∀ g : G, ∀ x : X, w (g • x) = w x) :
    ∑ ω : MulAction.orbitRel.Quotient G X, MulAction.orbitWeight w hw ω =
      algebraMap ℚ R (Fintype.card G : ℚ)⁻¹ * ∑ g : G, ∑ x : MulAction.fixedBy X g, w x :=
  MulAction.sum_orbitWeight_eq_inv_card_mul_sum_fixedBy w hw

/-- **Weighted Form of Burnside's Lemma** (`Finite` / `finsum` commutative `ℚ`-algebra form): for a
finite group `G` acting on a finite type `X` and an orbit-invariant weight `w : X → R` into a
commutative `ℚ`-algebra `R`, the `finsum` of orbit weights equals `|G|⁻¹` times the iterated
`finsum` of fixed-point weights. -/
theorem weighted_burnside_finsum {G X R : Type*} [Group G] [Finite G] [MulAction G X] [Finite X]
    [CommRing R] [Algebra ℚ R] (w : X → R) (hw : ∀ g : G, ∀ x : X, w (g • x) = w x) :
    ∑ᶠ ω : MulAction.orbitRel.Quotient G X, MulAction.orbitWeight w hw ω =
      algebraMap ℚ R (Nat.card G : ℚ)⁻¹ * ∑ᶠ g : G, ∑ᶠ x : MulAction.fixedBy X g, w x :=
  MulAction.finsum_orbitWeight_eq_inv_card_mul_sum_fixedBy w hw

/-- **Weighted Form of Burnside's Lemma** (`Fintype` characteristic-zero field form): for a finite
group `G` acting on `X` with finite orbit space and finite fixed-point sets, and an orbit-invariant
weight `w : X → F` valued in a characteristic-zero field `F`, the sum of orbit weights equals
`(1 / |G|) * ∑ g : G, ∑ x : MulAction.fixedBy X g, w x`. -/
theorem weighted_burnside_field {G X F : Type*} [Group G] [Fintype G] [MulAction G X]
    [Fintype (MulAction.orbitRel.Quotient G X)] [∀ g : G, Fintype (MulAction.fixedBy X g)]
    [Field F] [CharZero F] (w : X → F) (hw : ∀ g : G, ∀ x : X, w (g • x) = w x) :
    ∑ ω : MulAction.orbitRel.Quotient G X, MulAction.orbitWeight w hw ω =
      (1 / (Fintype.card G : F)) * ∑ g : G, ∑ x : MulAction.fixedBy X g, w x :=
  MulAction.sum_orbitWeight_eq_div_card_mul_sum_fixedBy w hw

/-- **Ordinary Burnside's Lemma from Weighted Burnside's Lemma**: specializing `weighted_burnside`
to the constant weight `w = 1` over a commutative `ℚ`-algebra `R` expresses the orbit count
`(Fintype.card (X / G) : R)` as `|G|⁻¹ * ∑ g : G, |Fix(g)|`. -/
theorem burnside_of_weighted_burnside {G X R : Type*} [Group G] [Fintype G] [MulAction G X]
    [Fintype (MulAction.orbitRel.Quotient G X)] [∀ g : G, Fintype (MulAction.fixedBy X g)]
    [CommRing R] [Algebra ℚ R] :
    (Fintype.card (MulAction.orbitRel.Quotient G X) : R) =
      algebraMap ℚ R (Fintype.card G : ℚ)⁻¹ *
        ∑ g : G, (Fintype.card (MulAction.fixedBy X g) : R) := by
  have h := weighted_burnside (G := G) (X := X) (fun _ : X ↦ (1 : R)) (fun _ _ ↦ rfl)
  have horb : ∀ ω : MulAction.orbitRel.Quotient G X,
      MulAction.orbitWeight (G := G) (fun _ : X ↦ (1 : R)) (fun _ _ ↦ rfl) ω = 1 :=
    fun ω ↦ Quotient.inductionOn' ω fun _ ↦ rfl
  simpa [horb] using h

end WeightedBurnside

/-! ### 3. Main Menon-Type Identity for Finite Groups -/

section MainIdentity

/-- **Menon-type element-order and cyclic-subgroup-order identity**: for every finite group `G` of
order `n = Nat.card G`, summing the subset element-order sum `ψ(G_{gcd(a - 1, n)})` over all units
`a : (ZMod n)ˣ` equals `φ(n) * σ(G)`, proved by applying `weighted_burnside` to the unit-power
action `UnitsPowAction.instMulActionUnitsZModCard` with weight `g ↦ (orderOf g : ℚ)`. -/
theorem theorem_one {G : Type*} [Group G] [Finite G] :
    ∑ a : (ZMod (Nat.card G))ˣ,
      Monoid.setElementOrderSum
        (Monoid.powSolSet (Nat.gcd ((a : ZMod (Nat.card G)) - 1).val (Nat.card G)) G) =
      (Nat.card G).totient * Group.cyclicSubgroupOrderSum G := by
  classical
  have hne : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  let _ : Fintype (MulAction.orbitRel.Quotient (ZMod (Nat.card G))ˣ G) :=
    Fintype.ofFinite (MulAction.orbitRel.Quotient (ZMod (Nat.card G))ˣ G)
  let _ (a : (ZMod (Nat.card G))ˣ) : Fintype (MulAction.fixedBy G a) :=
    Fintype.ofFinite (MulAction.fixedBy G a)
  have hw : ∀ (a : (ZMod (Nat.card G))ˣ) (g : G), (orderOf (a • g) : ℚ) = (orderOf g : ℚ) :=
    fun a g ↦ by exact_mod_cast orderOf_unitsPow_smul a g
  have hwb := weighted_burnside (G := (ZMod (Nat.card G))ˣ) (X := G) (R := ℚ)
    (fun g : G ↦ (orderOf g : ℚ)) hw
  rw [sum_orbitWeight_orderOf_eq_cyclicSubgroupOrderSum hw,
    ZMod.card_units_eq_totient (Nat.card G), Algebra.algebraMap_self, RingHom.id_apply] at hwb
  have hrhs : (∑ a : (ZMod (Nat.card G))ˣ, ∑ g : MulAction.fixedBy G a, (orderOf g.1 : ℚ)) =
      ∑ a : (ZMod (Nat.card G))ˣ,
        (Monoid.setElementOrderSum
          (Monoid.powSolSet (Nat.gcd ((a : ZMod (Nat.card G)) - 1).val (Nat.card G)) G) : ℚ) :=
    Finset.sum_congr rfl fun a _ ↦ sum_fixedBy_orderOf_eq_setElementOrderSum_powSolSet_gcd a
  rw [hrhs] at hwb
  have htot_ne : ((Nat.card G).totient : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr Nat.card_pos).ne'
  have hmul : ((Nat.card G).totient : ℚ) * (Group.cyclicSubgroupOrderSum G : ℚ) =
      ∑ a : (ZMod (Nat.card G))ˣ,
        (Monoid.setElementOrderSum
          (Monoid.powSolSet (Nat.gcd ((a : ZMod (Nat.card G)) - 1).val (Nat.card G)) G) : ℚ) := by
    rw [hwb, ← mul_assoc, mul_inv_cancel₀ htot_ne, one_mul]
  exact_mod_cast hmul.symm

/-- **Menon-type element-order identity (`Finset.Icc` coprime-residue form)**: for every finite
group `G` of order `n = Nat.card G`, summing `ψ(G_{gcd(a - 1, n)})` over
`a ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n)` equals `φ(n) * σ(G)`. -/
theorem theorem_one_Icc {G : Type*} [Group G] [Finite G] :
    ∑ a ∈ (Finset.Icc 1 (Nat.card G)).filter (Nat.Coprime · (Nat.card G)),
      Monoid.setElementOrderSum (Monoid.powSolSet (Nat.gcd (a - 1) (Nat.card G)) G) =
      (Nat.card G).totient * Group.cyclicSubgroupOrderSum G := by
  have hne : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  rw [← sum_units_eq_sum_Icc_coprime (fun m ↦ Monoid.setElementOrderSum (Monoid.powSolSet m G)),
    theorem_one]

/-- **Divisor-count reformulation of the Menon-type group identity**: for every finite group `G` of
order `n = Nat.card G`,
`∑ a : (ZMod n)ˣ, ∑ d ∈ gcd(a - 1, n).divisors, d * φ(d) * n_d(G) = φ(n) * σ(G)`, where `n_d(G)` is
`Group.cyclicSubgroupCount G d`. -/
theorem theorem_one_divisor_sum {G : Type*} [Group G] [Finite G] :
    ∑ a : (ZMod (Nat.card G))ˣ,
      ∑ d ∈ (Nat.gcd ((a : ZMod (Nat.card G)) - 1).val (Nat.card G)).divisors,
        d * d.totient * Group.cyclicSubgroupCount G d =
      (Nat.card G).totient * Group.cyclicSubgroupOrderSum G := by
  rw [← theorem_one]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hgcd_ne : Nat.gcd ((a : ZMod (Nat.card G)) - 1).val (Nat.card G) ≠ 0 :=
    (Nat.gcd_pos_of_pos_right _ Nat.card_pos).ne'
  exact (Group.setElementOrderSum_powSolSet_eq_sum_divisors hgcd_ne).symm

end MainIdentity

/-! ### 4. Cyclic Specialization and Two-Sided Divisor-Sum Inequalities -/

section Corollaries

/-- **Cyclic specialization of the Menon-type identity** (`[NeZero n]` form): for every positive
modulus `n`, summing the cyclic element-order sum `ψ(ℤ_{gcd(a - 1, n)})` over `a : (ZMod n)ˣ`
equals `φ(n) * σ₁(n)`. -/
theorem corollary_two {n : ℕ} [NeZero n] :
    ∑ a : (ZMod n)ˣ, Nat.cyclicElementOrderSum (Nat.gcd ((a : ZMod n) - 1).val n) =
      n.totient * ArithmeticFunction.sigma 1 n := by
  have h1 := theorem_one_Icc (G := Multiplicative (ZMod n))
  have hcard : Nat.card (Multiplicative (ZMod n)) = n := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [hcard, Group.cyclicSubgroupOrderSum_multiplicative_zmod] at h1
  rw [sum_units_eq_sum_Icc_coprime Nat.cyclicElementOrderSum, ← h1]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Monoid.setElementOrderSum_powSolSet_multiplicative_zmod,
    Nat.gcd_eq_left (Nat.gcd_dvd_right _ _)]

/-- **Cyclic specialization of the Menon-type identity** (`0 < n` `finsum` form over `(ZMod n)ˣ`):
for every positive integer `n`,
`∑ᶠ a : (ZMod n)ˣ, Nat.cyclicElementOrderSum (Nat.gcd ((a : ZMod n) - 1).val n) =
n.totient * ArithmeticFunction.sigma 1 n`. -/
theorem corollary_two_pos {n : ℕ} (hn : 0 < n) :
    ∑ᶠ a : (ZMod n)ˣ, Nat.cyclicElementOrderSum (Nat.gcd ((a : ZMod n) - 1).val n) =
      n.totient * ArithmeticFunction.sigma 1 n := by
  have hne : NeZero n := ⟨hn.ne'⟩
  rw [finsum_eq_sum_of_fintype, corollary_two]

/-- **Cyclic specialization of the Menon-type identity** (`Finset.Icc` coprime-residue form): for
every positive integer `n`,
`∑ a ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), Nat.cyclicElementOrderSum (Nat.gcd (a - 1) n) =
n.totient * ArithmeticFunction.sigma 1 n`. -/
theorem corollary_two_Icc {n : ℕ} (hn : 0 < n) :
    ∑ a ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n),
      Nat.cyclicElementOrderSum (Nat.gcd (a - 1) n) =
      n.totient * ArithmeticFunction.sigma 1 n := by
  have hne : NeZero n := ⟨hn.ne'⟩
  rw [← sum_units_eq_sum_Icc_coprime Nat.cyclicElementOrderSum, corollary_two]

/-- Characterization confirming that for every integer `n ≥ 2`, `n.minFac` is the least prime
divisor of `n` and `n.maxPrimeFac` is the greatest prime divisor of `n`. -/
theorem minFac_maxPrimeFac_isLeast_isGreatest {n : ℕ} (hn : 2 ≤ n) :
    IsLeast {r : ℕ | r.Prime ∧ r ∣ n} n.minFac ∧
      IsGreatest {r : ℕ | r.Prime ∧ r ∣ n} n.maxPrimeFac := by
  refine ⟨⟨⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n⟩, ?_⟩,
    ⟨⟨Nat.prime_maxPrimeFac_of_one_lt hn, Nat.maxPrimeFac_dvd⟩, ?_⟩⟩
  · rintro r ⟨hr, hrn⟩
    exact Nat.minFac_le_of_dvd hr.two_le hrn
  · rintro r ⟨hr, hrn⟩
    exact Nat.le_maxPrimeFac (by omega) hr hrn

/-- Upper bound `ψ(ℤ_n) ≤ n ^ 2` on the cyclic element-order sum for every positive integer `n`,
proved via `ψ(ℤ_n) = ∑_{d ∣ n} d * φ(d) ≤ n * ∑_{d ∣ n} φ(d) = n ^ 2`. -/
theorem cyclicElementOrderSum_le_sq {n : ℕ} (hn : 0 < n) :
    Nat.cyclicElementOrderSum n ≤ n ^ 2 := by
  rw [Nat.cyclicElementOrderSum_eq_sum_divisors hn]
  calc
    ∑ d ∈ n.divisors, d * d.totient
        ≤ ∑ d ∈ n.divisors, n * d.totient :=
          Finset.sum_le_sum fun d hd ↦
            Nat.mul_le_mul_right _ (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd))
    _ = n * ∑ d ∈ n.divisors, d.totient := (Finset.mul_sum _ _ _).symm
    _ = n * n := by rw [Nat.sum_totient]
    _ = n ^ 2 := (sq n).symm

/-- **Herzog–Longobardi–Maj prime-divisor lower bound on `ψ(ℤ_n)`**: for every integer `n ≥ 2`,
`((n.minFac : ℚ) / ((n.maxPrimeFac : ℚ) + 1)) * (n : ℚ) ^ 2 ≤ (Nat.cyclicElementOrderSum n : ℚ)`,
where `n.minFac` and `n.maxPrimeFac` are the smallest and largest prime divisors of `n`. -/
theorem minFac_div_maxPrimeFac_add_one_mul_sq_le_cyclicElementOrderSum {n : ℕ} (hn : 2 ≤ n) :
    ((n.minFac : ℚ) / ((n.maxPrimeFac : ℚ) + 1)) * (n : ℚ) ^ 2 ≤
      (Nat.cyclicElementOrderSum n : ℚ) :=
  Nat.div_mul_sq_le_cyclicElementOrderSum hn

private lemma minFac_div_maxPrimeFac_add_one_mul_sq_le_cyclicElementOrderSum_divisor
    {d n : ℕ} (hn : 2 ≤ n) (hd_pos : 0 < d) (hdn : d ∣ n) :
    ((n.minFac : ℚ) / ((n.maxPrimeFac : ℚ) + 1)) * (d : ℚ) ^ 2 ≤
      (Nat.cyclicElementOrderSum d : ℚ) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_pos) with rfl | hd2
  · rw [Nat.cyclicElementOrderSum_one, Nat.cast_one, one_pow, mul_one]
    have hmn : n.minFac ≤ n.maxPrimeFac :=
      Nat.le_maxPrimeFac (by omega) (Nat.minFac_prime (by omega)) (Nat.minFac_dvd n)
    have hle : (n.minFac : ℚ) ≤ (n.maxPrimeFac : ℚ) + 1 :=
      le_trans (Nat.cast_le.mpr hmn) (le_add_of_nonneg_right zero_le_one)
    exact (div_le_one (by positivity)).mpr hle
  · have hq : n.minFac ≤ d.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le (dvd_trans (Nat.minFac_dvd d) hdn)
    have hp : d.maxPrimeFac ≤ n.maxPrimeFac :=
      Nat.le_maxPrimeFac (by omega) (Nat.prime_maxPrimeFac_of_one_lt hd2)
        (dvd_trans Nat.maxPrimeFac_dvd hdn)
    have hfrac : (n.minFac : ℚ) / ((n.maxPrimeFac : ℚ) + 1) ≤
        (d.minFac : ℚ) / ((d.maxPrimeFac : ℚ) + 1) :=
      div_le_div₀ (by positivity) (Nat.cast_le.mpr hq) (by positivity)
        (add_le_add_left (Nat.cast_le.mpr hp) 1)
    exact le_trans (mul_le_mul_of_nonneg_right hfrac (sq_nonneg _))
      (minFac_div_maxPrimeFac_add_one_mul_sq_le_cyclicElementOrderSum hd2)

/-- **Two-sided quadratic GCD sum bounds on `σ₁(n)` over `ℚ`** (`(ZMod n)ˣ` form): for every
integer `n ≥ 2` (`[NeZero n]`), with `q = n.minFac` and `p = n.maxPrimeFac`,
`(q / (p + 1)) * (1 / φ(n)) * ∑ a : (ZMod n)ˣ, gcd(a - 1, n)^2 ≤ σ₁(n) ≤
(1 / φ(n)) * ∑ a : (ZMod n)ˣ, gcd(a - 1, n)^2`. -/
theorem corollary_three {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ((n.minFac : ℚ) / ((n.maxPrimeFac : ℚ) + 1)) * (1 / (n.totient : ℚ)) *
        ∑ a : (ZMod n)ˣ, (Nat.gcd ((a : ZMod n) - 1).val n : ℚ) ^ 2 ≤
      (ArithmeticFunction.sigma 1 n : ℚ) ∧
    (ArithmeticFunction.sigma 1 n : ℚ) ≤
      (1 / (n.totient : ℚ)) * ∑ a : (ZMod n)ˣ, (Nat.gcd ((a : ZMod n) - 1).val n : ℚ) ^ 2 := by
  have hn_pos : 0 < n := by omega
  have htot_pos : (0 : ℚ) < (n.totient : ℚ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn_pos)
  have hc2 :
      (∑ a : (ZMod n)ˣ, (Nat.cyclicElementOrderSum (Nat.gcd ((a : ZMod n) - 1).val n) : ℚ)) =
      (n.totient : ℚ) * (ArithmeticFunction.sigma 1 n : ℚ) := by
    exact_mod_cast corollary_two (n := n)
  have hlow_sum : ((n.minFac : ℚ) / ((n.maxPrimeFac : ℚ) + 1)) *
        ∑ a : (ZMod n)ˣ, (Nat.gcd ((a : ZMod n) - 1).val n : ℚ) ^ 2 ≤
      ∑ a : (ZMod n)ˣ, (Nat.cyclicElementOrderSum (Nat.gcd ((a : ZMod n) - 1).val n) : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    exact minFac_div_maxPrimeFac_add_one_mul_sq_le_cyclicElementOrderSum_divisor hn
      (Nat.gcd_pos_of_pos_right _ hn_pos) (Nat.gcd_dvd_right _ _)
  have hupp_sum : ∑ a : (ZMod n)ˣ,
        (Nat.cyclicElementOrderSum (Nat.gcd ((a : ZMod n) - 1).val n) : ℚ) ≤
      ∑ a : (ZMod n)ˣ, (Nat.gcd ((a : ZMod n) - 1).val n : ℚ) ^ 2 := by
    refine Finset.sum_le_sum fun a _ ↦ ?_
    exact_mod_cast cyclicElementOrderSum_le_sq (Nat.gcd_pos_of_pos_right _ hn_pos)
  constructor
  · rw [hc2] at hlow_sum
    have hmul := mul_le_mul_of_nonneg_left hlow_sum (by positivity : (0 : ℚ) ≤ 1 / (n.totient : ℚ))
    calc
      ((n.minFac : ℚ) / ((n.maxPrimeFac : ℚ) + 1)) * (1 / (n.totient : ℚ)) *
          ∑ a : (ZMod n)ˣ, (Nat.gcd ((a : ZMod n) - 1).val n : ℚ) ^ 2
          = (1 / (n.totient : ℚ)) * (((n.minFac : ℚ) / ((n.maxPrimeFac : ℚ) + 1)) *
              ∑ a : (ZMod n)ˣ, (Nat.gcd ((a : ZMod n) - 1).val n : ℚ) ^ 2) := by ring
      _ ≤ (1 / (n.totient : ℚ)) * ((n.totient : ℚ) * (ArithmeticFunction.sigma 1 n : ℚ)) := hmul
      _ = (ArithmeticFunction.sigma 1 n : ℚ) := by
            rw [← mul_assoc, one_div_mul_cancel htot_pos.ne', one_mul]
  · rw [hc2] at hupp_sum
    have hmul := mul_le_mul_of_nonneg_left hupp_sum (by positivity : (0 : ℚ) ≤ 1 / (n.totient : ℚ))
    calc
      (ArithmeticFunction.sigma 1 n : ℚ)
          = (1 / (n.totient : ℚ)) * ((n.totient : ℚ) * (ArithmeticFunction.sigma 1 n : ℚ)) := by
              rw [← mul_assoc, one_div_mul_cancel htot_pos.ne', one_mul]
      _ ≤ (1 / (n.totient : ℚ)) * ∑ a : (ZMod n)ˣ, (Nat.gcd ((a : ZMod n) - 1).val n : ℚ) ^ 2 :=
            hmul

/-- **Two-sided quadratic GCD sum bounds on `σ₁(n)` over `ℚ`** (`Finset.Icc` coprime-residue form):
for every integer `n ≥ 2`, with `q = n.minFac` and `p = n.maxPrimeFac`,
`(q / (p + 1)) * (1 / φ(n)) * ∑_{1 ≤ a ≤ n, gcd(a, n) = 1} gcd(a - 1, n)^2 ≤ σ₁(n) ≤
(1 / φ(n)) * ∑_{1 ≤ a ≤ n, gcd(a, n) = 1} gcd(a - 1, n)^2`. -/
theorem corollary_three_Icc {n : ℕ} (hn : 2 ≤ n) :
    ((n.minFac : ℚ) / ((n.maxPrimeFac : ℚ) + 1)) * (1 / (n.totient : ℚ)) *
        ∑ a ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), (Nat.gcd (a - 1) n : ℚ) ^ 2 ≤
      (ArithmeticFunction.sigma 1 n : ℚ) ∧
    (ArithmeticFunction.sigma 1 n : ℚ) ≤
      (1 / (n.totient : ℚ)) *
        ∑ a ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), (Nat.gcd (a - 1) n : ℚ) ^ 2 := by
  have hne : NeZero n := ⟨by omega⟩
  rw [← sum_units_eq_sum_Icc_coprime (fun m : ℕ ↦ (m : ℚ) ^ 2)]
  exact corollary_three hn

/-- **Two-sided quadratic GCD sum bounds on `σ₁(n)` over `ℝ`** (`(ZMod n)ˣ` form): real-valued
statement of `corollary_three` for every integer `n ≥ 2` (`[NeZero n]`). -/
theorem corollary_three_real {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ((n.minFac : ℝ) / ((n.maxPrimeFac : ℝ) + 1)) * (1 / (n.totient : ℝ)) *
        ∑ a : (ZMod n)ˣ, (Nat.gcd ((a : ZMod n) - 1).val n : ℝ) ^ 2 ≤
      (ArithmeticFunction.sigma 1 n : ℝ) ∧
    (ArithmeticFunction.sigma 1 n : ℝ) ≤
      (1 / (n.totient : ℝ)) * ∑ a : (ZMod n)ˣ, (Nat.gcd ((a : ZMod n) - 1).val n : ℝ) ^ 2 := by
  obtain ⟨hlow, hupp⟩ := corollary_three hn
  have hlow_r : (((((n.minFac : ℚ) / ((n.maxPrimeFac : ℚ) + 1)) * (1 / (n.totient : ℚ)) *
      ∑ a : (ZMod n)ˣ, (Nat.gcd ((a : ZMod n) - 1).val n : ℚ) ^ 2) : ℚ) : ℝ) ≤
      ((ArithmeticFunction.sigma 1 n : ℚ) : ℝ) := Rat.cast_le.mpr hlow
  have hupp_r : ((ArithmeticFunction.sigma 1 n : ℚ) : ℝ) ≤
      ((((1 / (n.totient : ℚ)) *
        ∑ a : (ZMod n)ˣ, (Nat.gcd ((a : ZMod n) - 1).val n : ℚ) ^ 2) : ℚ) : ℝ) :=
    Rat.cast_le.mpr hupp
  push_cast at hlow_r hupp_r
  exact ⟨hlow_r, hupp_r⟩

end Corollaries

/-! ### 5. Concrete Intended-Domain Witnesses -/

section Witnesses

/-- Concrete non-abelian witness on `Equiv.Perm (Fin 3)` (order `6`, non-commutative): verifies
that both the power-solution sum of `theorem_one` and the divisor-totient sum of
`theorem_one_divisor_sum` evaluate to `20 = φ(6) * σ(S_3) = 2 * 10`. -/
theorem theorem_one_witness_perm_fin_three :
    (∃ g h : Equiv.Perm (Fin 3), g * h ≠ h * g) ∧
    (∑ a : (ZMod (Nat.card (Equiv.Perm (Fin 3))))ˣ,
      Monoid.setElementOrderSum
        (Monoid.powSolSet (Nat.gcd
          ((a : ZMod (Nat.card (Equiv.Perm (Fin 3)))) - 1).val
          (Nat.card (Equiv.Perm (Fin 3)))) (Equiv.Perm (Fin 3)))) = 20 ∧
    (∑ a : (ZMod (Nat.card (Equiv.Perm (Fin 3))))ˣ,
      ∑ d ∈ (Nat.gcd ((a : ZMod (Nat.card (Equiv.Perm (Fin 3)))) - 1).val
          (Nat.card (Equiv.Perm (Fin 3)))).divisors,
        d * d.totient * Group.cyclicSubgroupCount (Equiv.Perm (Fin 3)) d) = 20 ∧
    (Nat.card (Equiv.Perm (Fin 3))).totient *
      Group.cyclicSubgroupOrderSum (Equiv.Perm (Fin 3)) = 20 ∧
    (Nat.card (Equiv.Perm (Fin 3))).totient = 2 ∧
    Group.cyclicSubgroupOrderSum (Equiv.Perm (Fin 3)) = 10 := by
  have hnoncomm : ∃ g h : Equiv.Perm (Fin 3), g * h ≠ h * g :=
    ⟨Equiv.swap 0 1, Equiv.swap 1 2, by decide⟩
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have htot : (Nat.card (Equiv.Perm (Fin 3))).totient = 2 := by
    rw [hcard]; decide
  have hsig : Group.cyclicSubgroupOrderSum (Equiv.Perm (Fin 3)) = 10 :=
    Group.cyclicSubgroupOrderSum_perm_fin_three
  have hrhs : (Nat.card (Equiv.Perm (Fin 3))).totient *
      Group.cyclicSubgroupOrderSum (Equiv.Perm (Fin 3)) = 20 := by
    rw [htot, hsig]
  refine ⟨hnoncomm, ?_, ?_, hrhs, htot, hsig⟩
  · rw [theorem_one, hrhs]
  · rw [theorem_one_divisor_sum, hrhs]

/-- Concrete composite witness at `n = 6` (`q = 2`, `p = 3`, `φ(6) = 2`, `σ₁(6) = 12`): verifies
`corollary_two` (`21 + 3 = 24 = 2 * 12`) and demonstrates strictness on both sides of
`corollary_three` (`10 < 12 < 20`). -/
theorem corollary_two_three_witness_six :
    (6 : ℕ).minFac = 2 ∧
    (6 : ℕ).maxPrimeFac = 3 ∧
    (∑ a : (ZMod 6)ˣ, Nat.cyclicElementOrderSum (Nat.gcd ((a : ZMod 6) - 1).val 6)) = 24 ∧
    (6 : ℕ).totient * ArithmeticFunction.sigma 1 6 = 24 ∧
    (((6 : ℕ).minFac : ℚ) / (((6 : ℕ).maxPrimeFac : ℚ) + 1)) * (1 / ((6 : ℕ).totient : ℚ)) *
      ∑ a : (ZMod 6)ˣ, (Nat.gcd ((a : ZMod 6) - 1).val 6 : ℚ) ^ 2 = 10 ∧
    (ArithmeticFunction.sigma 1 6 : ℚ) = 12 ∧
    (1 / ((6 : ℕ).totient : ℚ)) *
      ∑ a : (ZMod 6)ˣ, (Nat.gcd ((a : ZMod 6) - 1).val 6 : ℚ) ^ 2 = 20 ∧
    (((6 : ℕ).minFac : ℚ) / (((6 : ℕ).maxPrimeFac : ℚ) + 1)) * (1 / ((6 : ℕ).totient : ℚ)) *
      ∑ a : (ZMod 6)ˣ, (Nat.gcd ((a : ZMod 6) - 1).val 6 : ℚ) ^ 2 <
        (ArithmeticFunction.sigma 1 6 : ℚ) ∧
    (ArithmeticFunction.sigma 1 6 : ℚ) <
      (1 / ((6 : ℕ).totient : ℚ)) *
        ∑ a : (ZMod 6)ˣ, (Nat.gcd ((a : ZMod 6) - 1).val 6 : ℚ) ^ 2 := by
  have hmin : (6 : ℕ).minFac = 2 := by decide
  have hmax : (6 : ℕ).maxPrimeFac = 3 := by
    have hle : (6 : ℕ).maxPrimeFac ≤ 3 := by
      have hp : (6 : ℕ).maxPrimeFac.Prime := Nat.prime_maxPrimeFac_of_one_lt (by decide : 1 < 6)
      have hdvd : (6 : ℕ).maxPrimeFac ∣ 2 * 3 := Nat.maxPrimeFac_dvd
      rcases hp.dvd_mul.mp hdvd with h2 | h3
      · exact le_trans (Nat.le_of_dvd (by decide) h2) (by decide)
      · exact Nat.le_of_dvd (by decide) h3
    exact le_antisymm hle
      (Nat.le_maxPrimeFac (by decide) (by decide : Nat.Prime 3) (by decide : 3 ∣ 6))
  have htot : (6 : ℕ).totient = 2 := by decide
  have hsig : ArithmeticFunction.sigma 1 6 = 12 := by decide
  have hsq_nat : ∑ a : (ZMod 6)ˣ, (Nat.gcd ((a : ZMod 6) - 1).val 6) ^ 2 = 40 := by decide
  have hsq : ∑ a : (ZMod 6)ˣ, (Nat.gcd ((a : ZMod 6) - 1).val 6 : ℚ) ^ 2 = 40 := by
    exact_mod_cast hsq_nat
  have hlow : (((6 : ℕ).minFac : ℚ) / (((6 : ℕ).maxPrimeFac : ℚ) + 1)) *
      (1 / ((6 : ℕ).totient : ℚ)) *
      ∑ a : (ZMod 6)ˣ, (Nat.gcd ((a : ZMod 6) - 1).val 6 : ℚ) ^ 2 = 10 := by
    rw [hmin, hmax, htot, hsq]; norm_num
  have hmid : (ArithmeticFunction.sigma 1 6 : ℚ) = 12 := by
    rw [hsig]; norm_num
  have hupp : (1 / ((6 : ℕ).totient : ℚ)) *
      ∑ a : (ZMod 6)ˣ, (Nat.gcd ((a : ZMod 6) - 1).val 6 : ℚ) ^ 2 = 20 := by
    rw [htot, hsq]; norm_num
  have hc2_rhs : (6 : ℕ).totient * ArithmeticFunction.sigma 1 6 = 24 := by
    rw [htot, hsig]
  have hc2_lhs :
      (∑ a : (ZMod 6)ˣ, Nat.cyclicElementOrderSum (Nat.gcd ((a : ZMod 6) - 1).val 6)) = 24 := by
    rw [corollary_two, hc2_rhs]
  refine ⟨hmin, hmax, hc2_lhs, hc2_rhs, hlow, hmid, hupp, ?_, ?_⟩
  · rw [hlow, hmid]; norm_num
  · rw [hmid, hupp]; norm_num

end Witnesses

end Papers.arxiv_2105_12241

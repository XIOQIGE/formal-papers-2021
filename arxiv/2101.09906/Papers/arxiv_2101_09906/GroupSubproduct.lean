module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carl Pomerance, "A note on Carmichael
   numbers in residue classes", arXiv:2101.09906 (v1), https://arxiv.org/abs/2101.09906.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.CarmichaelNumber.Progression
public import PaperLib.NumberTheory.CarmichaelNumber.SubgroupSubproduct

import Mathlib.Data.Nat.ChineseRemainder

/-!
# Modular Unit Subgroup Subproducts and Carmichael Counting for `arXiv:2101.09906v1`

This module formalizes the group-theoretic subset-product reduction in Section 2 of Carl Pomerance,
*"A note on Carmichael numbers in residue classes"*, `arXiv:2101.09906v1`
(`main.tex`, lines 166–207 and 259–328, including Equation (6)), proved under standard Lean axioms.

Specifically:
1. **Modular unit subgroup $G \le (\mathbb{Z}/(kML)\mathbb{Z})^\times$** (`main.tex`, lines
   259–272): we define `Papers.arxiv_2101_09906.modUnitSubgroup k M L` as the kernel of
   reduction modulo $k$, establish $|G| \le ML$, nontriviality for $L \ge 3$ coprime to $k$ and
   $M$, the exponent bound $\mathrm{exp}(G) \le M\lambda(L)$, the squarefree odd formula
   $\lambda(L) = \mathrm{lcm}_{q \mid L}(q - 1)$, and smooth real upper bounds on the
   Baker–Schmidt threshold $B_{\mathrm{BS}}(G)$ and Davenport's constant $D(G)$.
2. **From prime pool $\mathcal{P}$ to Carmichael count $C_{a, M}(Z^t)$** (`main.tex`, lines
   289–328): given a finite pool $\mathcal{P}$ of primes $p \equiv 1 \pmod k$, $p \equiv a \pmod M$
   with $p - 1 \mid kL$, $\gcd(p, L) = 1$, and $p$ a quadratic residue modulo every prime
   $q \mid L$, we embed $\mathcal{P}$ injectively into $G \setminus \{1\}$ (using $M \ge 2$ to rule
   out $1 \pmod{kML}$ automatically) and combine the Baker–Schmidt subgroup theorem with the
   binomial subproduct counting bound and Korselt's criterion to prove
   $$C_{a, M}(Z^t) \ge \left(\frac{|\mathcal{P}| - B_{\mathrm{BS}}(G)}{t}\right)^{t -
     B_{\mathrm{BS}}(G) - D(G)}.$$
3. **Threshold comparisons for the exceptional-modulus step** (`main.tex`, lines 166–174 and
   188–207): we record arithmetic comparisons showing that at modulus $n = ML$ with $M \ge 2$ and
   $d \mid L$, the cutoff $d x^{1 - B}$ lies strictly below the Alford–Granville–Pomerance
   threshold $ML x^{1 - B}$ (and, at $d = 1$ for $B \in (5/17, 5/12)$, below $ML (x')^{1 - B'}$ for
   every rescaled pair $(x', B')$ with $B' \in (0, 5/12)$ and $ML \le (x')^{B'}$).

## Main declarations

* `Papers.arxiv_2101_09906.modUnitSubgroup`, `Papers.arxiv_2101_09906.modUnitSubgroup_def`,
  `Papers.arxiv_2101_09906.mem_modUnitSubgroup_iff`,
  `Papers.arxiv_2101_09906.mem_modUnitSubgroup_iff_modEq`,
  `Papers.arxiv_2101_09906.instDecidablePredMemModUnitSubgroup`.
* `Papers.arxiv_2101_09906.card_modUnitSubgroup_le`,
  `Papers.arxiv_2101_09906.nontrivial_modUnitSubgroup`,
  `Papers.arxiv_2101_09906.exponent_modUnitSubgroup_le`,
  `Papers.arxiv_2101_09906.carmichael_eq_lcm_primeFactors_sub_one`,
  `Papers.arxiv_2101_09906.two_dvd_carmichael_of_odd`,
  `Papers.arxiv_2101_09906.bakerSchmidtBound_modUnitSubgroup_le_real`,
  `Papers.arxiv_2101_09906.davenportConstant_modUnitSubgroup_le_real`.
* `Papers.arxiv_2101_09906.coprime_of_modEq_one_of_modEq_of_coprime`,
  `Papers.arxiv_2101_09906.primeToModUnit`, `Papers.arxiv_2101_09906.primeToModUnit_coe_val`,
  `Papers.arxiv_2101_09906.primeToModUnit_ne_one`,
  `Papers.arxiv_2101_09906.primeToModUnit_injective`,
  `Papers.arxiv_2101_09906.carmichaelCountMod_ge_of_primePool`.
* `Papers.arxiv_2101_09906.pomerance_cutoff_lt_agp_threshold`,
  `Papers.arxiv_2101_09906.pomerance_rescaled_cutoff_lt_agp_threshold`,
  `Papers.arxiv_2101_09906.pomerance_d_eq_one_cutoff_lt_forall_agp_scale`.

## Source correspondence

`main.tex` (`arXiv:2101.09906v1`, Section 2):
* Lines 259–272 (Equation (6)): `Papers.arxiv_2101_09906.modUnitSubgroup`,
  `Papers.arxiv_2101_09906.card_modUnitSubgroup_le`,
  `Papers.arxiv_2101_09906.exponent_modUnitSubgroup_le`,
  `Papers.arxiv_2101_09906.davenportConstant_modUnitSubgroup_le_real`.
* Lines 274–287: `Papers.arxiv_2101_09906.bakerSchmidtBound_modUnitSubgroup_le_real`.
* Lines 289–328: `Papers.arxiv_2101_09906.carmichaelCountMod_ge_of_primePool`.
* Lines 166–174 and 188–207: `Papers.arxiv_2101_09906.pomerance_cutoff_lt_agp_threshold`,
  `Papers.arxiv_2101_09906.pomerance_rescaled_cutoff_lt_agp_threshold`,
  `Papers.arxiv_2101_09906.pomerance_d_eq_one_cutoff_lt_forall_agp_scale`.

## Formalization notes

See `README.md#formalization-notes` for the prime-cutoff threshold discrepancy at
`main.tex:188-207`, addressed here by `Papers.arxiv_2101_09906.pomerance_cutoff_lt_agp_threshold`
and `Papers.arxiv_2101_09906.pomerance_d_eq_one_cutoff_lt_forall_agp_scale`.
-/

public section

open PaperLib

namespace Papers.arxiv_2101_09906

/-! ### 1. Modular unit subgroup $G \le (\mathbb{Z}/(kML)\mathbb{Z})^\times$ -/

section ModUnitSubgroup

/-- The subgroup $G \le (\mathbb{Z}/(kML)\mathbb{Z})^\times$ of residue classes congruent to $1$
modulo $k$, defined as the kernel of `ZMod.unitsMap` from modulus $kML$ to modulus $k$
(`main.tex`, lines 259–260). -/
def modUnitSubgroup (k M L : ℕ) : Subgroup (ZMod (k * M * L))ˣ :=
  (ZMod.unitsMap (dvd_mul_of_dvd_left (dvd_mul_right k M) L)).ker

/-- Definitional unfolding of `Papers.arxiv_2101_09906.modUnitSubgroup`. -/
theorem modUnitSubgroup_def (k M L : ℕ) :
    modUnitSubgroup k M L = (ZMod.unitsMap (dvd_mul_of_dvd_left (dvd_mul_right k M) L)).ker := by
  rfl

/-- Membership in `Papers.arxiv_2101_09906.modUnitSubgroup` via `ZMod.unitsMap`. -/
@[simp, grind =]
theorem mem_modUnitSubgroup_iff {k M L : ℕ} {u : (ZMod (k * M * L))ˣ} :
    u ∈ modUnitSubgroup k M L ↔
      ZMod.unitsMap (dvd_mul_of_dvd_left (dvd_mul_right k M) L) u = 1 := by
  rfl

/-- Computable decidable membership in `Papers.arxiv_2101_09906.modUnitSubgroup`. -/
scoped instance instDecidablePredMemModUnitSubgroup (k M L : ℕ) :
    DecidablePred (· ∈ modUnitSubgroup k M L) := fun u ↦
  decidable_of_iff (ZMod.unitsMap (dvd_mul_of_dvd_left (dvd_mul_right k M) L) u = 1)
    mem_modUnitSubgroup_iff.symm

/-- Congruence characterization of `Papers.arxiv_2101_09906.modUnitSubgroup`: a unit $u$ modulo
$kML$ lies in $G$ if and only if its canonical representative in $\{0, \dots, kML - 1\}$ satisfies
$u \equiv 1 \pmod k$. -/
theorem mem_modUnitSubgroup_iff_modEq {k M L : ℕ} [NeZero (k * M * L)]
    {u : (ZMod (k * M * L))ˣ} :
    u ∈ modUnitSubgroup k M L ↔ ((u : ZMod (k * M * L)).val) ≡ 1 [MOD k] := by
  have hd : k ∣ k * M * L := dvd_mul_of_dvd_left (dvd_mul_right k M) L
  rw [mem_modUnitSubgroup_iff, Units.ext_iff, ZMod.unitsMap_def, Units.coe_map, Units.val_one,
    MonoidHom.coe_ofClass]
  conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod (k * M * L))]
  rw [map_natCast, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]

private lemma card_ker_unitsMap_le (k m : ℕ) [NeZero (k * m)] :
    Fintype.card (ZMod.unitsMap (dvd_mul_right k m)).ker ≤ m := by
  have hkm : 0 < k * m := Nat.pos_of_ne_zero (NeZero.ne _)
  have hk : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hkm
  have hm : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by simp [hm0] at hkm
  let f : (ZMod.unitsMap (dvd_mul_right k m)).ker → Fin m := fun u ↦
    ⟨((u.1 : ZMod (k * m)).val) / k, Nat.div_lt_of_lt_mul (ZMod.val_lt (u.1 : ZMod (k * m)))⟩
  have hf : Function.Injective f := by
    intro u₁ u₂ heq
    have hdiv : ((u₁.1 : ZMod (k * m)).val) / k = ((u₂.1 : ZMod (k * m)).val) / k :=
      Fin.mk.inj heq
    have hmod_iff : ∀ u : (ZMod (k * m))ˣ, u ∈ (ZMod.unitsMap (dvd_mul_right k m)).ker ↔
        ((u : ZMod (k * m)).val) % k = 1 % k := by
      intro u
      rw [MonoidHom.mem_ker, Units.ext_iff, ZMod.unitsMap_def, Units.coe_map, Units.val_one,
        MonoidHom.coe_ofClass]
      conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod (k * m))]
      rw [map_natCast, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff, Nat.ModEq]
    have hm₁ : ((u₁.1 : ZMod (k * m)).val) % k = 1 % k := (hmod_iff u₁.1).mp u₁.2
    have hm₂ : ((u₂.1 : ZMod (k * m)).val) % k = 1 % k := (hmod_iff u₂.1).mp u₂.2
    have hval : (u₁.1 : ZMod (k * m)).val = (u₂.1 : ZMod (k * m)).val := by
      rw [← Nat.div_add_mod ((u₁.1 : ZMod (k * m)).val) k,
        ← Nat.div_add_mod ((u₂.1 : ZMod (k * m)).val) k, hdiv, hm₁, hm₂]
    exact Subtype.ext (Units.ext (ZMod.val_injective _ hval))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf

/-- Upper bound $|G| \le ML$ on the order of `Papers.arxiv_2101_09906.modUnitSubgroup k M L`
(`main.tex`, line 260). -/
theorem card_modUnitSubgroup_le (k M L : ℕ) [NeZero (k * M * L)] :
    Fintype.card (modUnitSubgroup k M L) ≤ M * L := by
  have hN : k * M * L = k * (M * L) := mul_assoc k M L
  have : NeZero (k * (M * L)) := hN ▸ ‹NeZero (k * M * L)›
  let eZ : ZMod (k * M * L) ≃+* ZMod (k * (M * L)) := ZMod.ringEquivCongr hN
  let eU : (ZMod (k * M * L))ˣ ≃* (ZMod (k * (M * L)))ˣ := Units.mapEquiv eZ.toMulEquiv
  have hmem : ∀ u : (ZMod (k * M * L))ˣ,
      u ∈ modUnitSubgroup k M L ↔ eU u ∈ (ZMod.unitsMap (dvd_mul_right k (M * L))).ker := by
    intro u
    rw [mem_modUnitSubgroup_iff_modEq, MonoidHom.mem_ker, Units.ext_iff, ZMod.unitsMap_def,
      Units.coe_map, Units.val_one, MonoidHom.coe_ofClass]
    have hcast : ((eU u : (ZMod (k * (M * L)))ˣ) : ZMod (k * (M * L))) =
        (((u : ZMod (k * M * L)).val : ℕ) : ZMod (k * (M * L))) := by
      change eZ (u : ZMod (k * M * L)) = _
      conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod (k * M * L))]
      exact map_natCast eZ _
    rw [hcast, map_natCast]
    simpa only [Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff ((u : ZMod (k * M * L)).val) 1 k).symm
  let eSub : modUnitSubgroup k M L ≃ (ZMod.unitsMap (dvd_mul_right k (M * L))).ker :=
    { toFun := fun u ↦ ⟨eU u.1, (hmem u.1).mp u.2⟩
      invFun := fun v ↦ ⟨eU.symm v.1, (hmem (eU.symm v.1)).mpr (by simp [v.2])⟩
      left_inv := fun u ↦ Subtype.ext (eU.symm_apply_apply u.1)
      right_inv := fun v ↦ Subtype.ext (eU.apply_symm_apply v.1) }
  rw [Fintype.card_congr eSub]
  exact card_ker_unitsMap_le k (M * L)

private noncomputable def zmodUnitsProdMulEquiv {m n : ℕ} [NeZero (m * n)] (hcop : m.Coprime n) :
    (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ := by
  have hmn : m * n ≠ 0 := NeZero.ne _
  have : NeZero m := ⟨left_ne_zero_of_mul hmn⟩
  have : NeZero n := ⟨right_ne_zero_of_mul hmn⟩
  let φ : (ZMod (m * n))ˣ →* (ZMod m)ˣ × (ZMod n)ˣ :=
    MonoidHom.prod (ZMod.unitsMap (dvd_mul_right m n)) (ZMod.unitsMap (dvd_mul_left n m))
  have hinj : Function.Injective φ := by
    intro u₁ u₂ heq
    rcases Prod.mk.inj heq with ⟨h₁, h₂⟩
    have hm_mod : (u₁ : ZMod (m * n)).val ≡ (u₂ : ZMod (m * n)).val [MOD m] := by
      rw [Units.ext_iff, ZMod.unitsMap_def, Units.coe_map, Units.coe_map,
        MonoidHom.coe_ofClass] at h₁
      conv_lhs at h₁ => rw [← ZMod.natCast_zmod_val (u₁ : ZMod (m * n))]
      conv_rhs at h₁ => rw [← ZMod.natCast_zmod_val (u₂ : ZMod (m * n))]
      rw [map_natCast, map_natCast, ZMod.natCast_eq_natCast_iff] at h₁
      exact h₁
    have hn_mod : (u₁ : ZMod (m * n)).val ≡ (u₂ : ZMod (m * n)).val [MOD n] := by
      rw [Units.ext_iff, ZMod.unitsMap_def, Units.coe_map, Units.coe_map,
        MonoidHom.coe_ofClass] at h₂
      conv_lhs at h₂ => rw [← ZMod.natCast_zmod_val (u₁ : ZMod (m * n))]
      conv_rhs at h₂ => rw [← ZMod.natCast_zmod_val (u₂ : ZMod (m * n))]
      rw [map_natCast, map_natCast, ZMod.natCast_eq_natCast_iff] at h₂
      exact h₂
    have hmn_mod := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm_mod, hn_mod⟩
    have hcast := (ZMod.natCast_eq_natCast_iff _ _ (m * n)).mpr hmn_mod
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hcast
    exact Units.ext hcast
  have hcard : Fintype.card (ZMod (m * n))ˣ = Fintype.card ((ZMod m)ˣ × (ZMod n)ˣ) := by
    rw [Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
      ZMod.card_units_eq_totient, Nat.totient_mul hcop]
  exact MulEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard⟩)

private lemma zmodUnitsProdMulEquiv_fst {m n : ℕ} [NeZero (m * n)] (hcop : m.Coprime n)
    (u : (ZMod (m * n))ˣ) :
    (zmodUnitsProdMulEquiv hcop u).1 = ZMod.unitsMap (dvd_mul_right m n) u :=
  rfl

private noncomputable def modUnitSubgroupProdMulEquiv {k M L : ℕ} [NeZero (k * M * L)]
    (hLM : L.Coprime M) (hLk : L.Coprime k) :
    modUnitSubgroup k M L ≃* (ZMod.unitsMap (dvd_mul_right k M)).ker × (ZMod L)ˣ := by
  have hkML : k * M * L ≠ 0 := NeZero.ne _
  have hcop : (k * M).Coprime L := (hLk.symm).mul_left hLM.symm
  let e := zmodUnitsProdMulEquiv hcop
  have hmem : ∀ u : (ZMod (k * M * L))ˣ,
      u ∈ modUnitSubgroup k M L ↔ (e u).1 ∈ (ZMod.unitsMap (dvd_mul_right k M)).ker := by
    intro u
    rw [mem_modUnitSubgroup_iff, MonoidHom.mem_ker, zmodUnitsProdMulEquiv_fst,
      ← MonoidHom.comp_apply, ZMod.unitsMap_comp]
  exact
    { toFun := fun u ↦ (⟨(e u.1).1, (hmem u.1).mp u.2⟩, (e u.1).2)
      invFun := fun p ↦ ⟨e.symm (p.1.1, p.2), (hmem _).mpr (by simp [p.1.2])⟩
      left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.1)
      right_inv := fun ⟨⟨u₁, hu₁⟩, u₂⟩ ↦ by
        simp only [MulEquiv.apply_symm_apply]
      map_mul' := fun ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ by
        simp only [Subgroup.coe_mul, map_mul, Prod.fst_mul, Prod.snd_mul, Prod.mk_mul_mk]
        rfl }

/-- When $L \ge 3$ is coprime to $M$ and $k$, the modular unit subgroup
`Papers.arxiv_2101_09906.modUnitSubgroup k M L` is nontrivial (`main.tex`, lines 259–261). -/
theorem nontrivial_modUnitSubgroup {k M L : ℕ} [NeZero (k * M * L)] (hL : 3 ≤ L)
    (hLM : L.Coprime M) (hLk : L.Coprime k) :
    Nontrivial (modUnitSubgroup k M L) := by
  have : Fact (2 < L) := ⟨by omega⟩
  have hntL : Nontrivial (ZMod L)ˣ := by
    refine ⟨⟨1, -1, ?_⟩⟩
    intro heq
    exact ZMod.neg_one_ne_one (Units.ext_iff.mp heq.symm)
  let e := modUnitSubgroupProdMulEquiv (k := k) hLM hLk
  exact ⟨⟨e.symm (1, 1), e.symm (1, -1), fun heq ↦ by
    have hprod := e.symm.injective heq
    exact ZMod.neg_one_ne_one (Units.ext_iff.mp (Prod.mk.inj hprod).2.symm)⟩⟩

/-- Upper bound $\mathrm{exp}(G) \le M\lambda(L)$ on the group exponent of
`Papers.arxiv_2101_09906.modUnitSubgroup k M L` (`main.tex`, lines
260–261). -/
theorem exponent_modUnitSubgroup_le {k M L : ℕ} [NeZero (k * M * L)]
    (hLM : L.Coprime M) (hLk : L.Coprime k) :
    Monoid.exponent (modUnitSubgroup k M L) ≤ M * ArithmeticFunction.carmichael L := by
  have hkML : k * M * L ≠ 0 := NeZero.ne _
  have hkM : k * M ≠ 0 := left_ne_zero_of_mul hkML
  have hL0 : L ≠ 0 := right_ne_zero_of_mul hkML
  have : NeZero (k * M) := ⟨hkM⟩
  have : NeZero L := ⟨hL0⟩
  rw [Monoid.exponent_eq_of_mulEquiv (modUnitSubgroupProdMulEquiv hLM hLk), Monoid.exponent_prod,
    ← ArithmeticFunction.carmichael_eq_exponent' L]
  let G₀ := (ZMod.unitsMap (dvd_mul_right k M)).ker
  have hexpG₀ : Monoid.exponent G₀ ≤ M := by
    have hdvd : Monoid.exponent G₀ ∣ Fintype.card G₀ := Group.exponent_dvd_card
    exact (Nat.le_of_dvd Fintype.card_pos hdvd).trans (card_ker_unitsMap_le k M)
  calc Nat.lcm (Monoid.exponent G₀) (ArithmeticFunction.carmichael L)
    _ ≤ Monoid.exponent G₀ * ArithmeticFunction.carmichael L := Nat.div_le_self _ _
    _ ≤ M * ArithmeticFunction.carmichael L := Nat.mul_le_mul_right _ hexpG₀

/-- For an odd squarefree positive integer $L$, Carmichael's function $\lambda(L)$ equals
$\mathrm{lcm}_{q \in L.\mathrm{primeFactors}}(q - 1)$ (`main.tex`, lines 261–263). -/
theorem carmichael_eq_lcm_primeFactors_sub_one {L : ℕ} (hOdd : Odd L) (hSq : Squarefree L) :
    ArithmeticFunction.carmichael L = L.primeFactors.lcm (· - 1) := by
  have hL0 : L ≠ 0 := hSq.ne_zero
  have : NeZero L := ⟨hL0⟩
  rw [ArithmeticFunction.carmichael_factorization L]
  refine Finset.lcm_congr rfl fun q hq ↦ ?_
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_dvd : q ∣ L := Nat.dvd_of_mem_primeFactors hq
  have hq_odd : Odd q := hOdd.of_dvd_nat hq_dvd
  have hq_ne2 : q ≠ 2 := fun h2 ↦ by rw [h2] at hq_odd; exact absurd hq_odd (by decide)
  rw [Nat.factorization_eq_one_of_squarefree hSq hq_pr hq_dvd,
    ArithmeticFunction.carmichael_pow_of_prime_ne_two 1 hq_pr hq_ne2, pow_one,
    Nat.totient_prime hq_pr]

/-- Every odd integer $L \ge 3$ satisfies $2 \mid \lambda(L)$. -/
theorem two_dvd_carmichael_of_odd {L : ℕ} (hL : 3 ≤ L) (hOdd : Odd L) :
    2 ∣ ArithmeticFunction.carmichael L := by
  let q := L.minFac
  have hq_pr : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ L := Nat.minFac_dvd L
  have hq_odd : Odd q := hOdd.of_dvd_nat hq_dvd
  have hq_ne2 : q ≠ 2 := fun h2 ↦ by rw [h2] at hq_odd; exact absurd hq_odd (by decide)
  have h2_sub : 2 ∣ q - 1 := even_iff_two_dvd.mp (Nat.Odd.sub_odd hq_odd odd_one)
  have hsub_lam : q - 1 ∣ ArithmeticFunction.carmichael L := by
    have hcq : ArithmeticFunction.carmichael q = q - 1 := by
      simpa [pow_one, Nat.totient_prime hq_pr] using
        ArithmeticFunction.carmichael_pow_of_prime_ne_two 1 hq_pr hq_ne2
    rw [← hcq]
    exact ArithmeticFunction.carmichael_dvd hq_dvd
  exact h2_sub.trans hsub_lam

/-- Smooth real upper bound on `CommGroup.bakerSchmidtBound (modUnitSubgroup k M L)` in terms of
$M$, $L$, and $\lambda(L)$ (`main.tex`, lines 260–286). -/
theorem bakerSchmidtBound_modUnitSubgroup_le_real {k M L : ℕ} [NeZero (k * M * L)]
    (hLM : L.Coprime M) (hLk : L.Coprime k) :
    (CommGroup.bakerSchmidtBound (modUnitSubgroup k M L) : ℝ) ≤
      (((M : ℝ) * ArithmeticFunction.carmichael L) ^ 2 + 8) *
        (Real.log (2 * (M : ℝ) * L) + 4) ^ 2 := by
  let G := modUnitSubgroup k M L
  have h1 := CommGroup.bakerSchmidtBound_le_real G
  have hexp : (Monoid.exponent G : ℝ) ≤ (M : ℝ) * ArithmeticFunction.carmichael L := by
    exact_mod_cast exponent_modUnitSubgroup_le hLM hLk
  have hcard : (Fintype.card G : ℝ) ≤ (M : ℝ) * L := by
    exact_mod_cast card_modUnitSubgroup_le k M L
  have hG_pos : 1 ≤ Fintype.card G := Fintype.card_pos
  have hlog_nonneg : 0 ≤ Real.log (2 * (Fintype.card G : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * Fintype.card G))
  have hlog : Real.log (2 * (Fintype.card G : ℝ)) ≤ Real.log (2 * (M : ℝ) * L) := by
    refine Real.log_le_log (by positivity) ?_
    linarith
  refine h1.trans ?_
  gcongr

/-- Smooth real upper bound on `CommGroup.davenportConstant (modUnitSubgroup k M L)` in terms of
$M$, $L$, and $\lambda(L)$ (`main.tex`, lines 260–272, Equation (6)). -/
theorem davenportConstant_modUnitSubgroup_le_real {k M L : ℕ} [NeZero (k * M * L)]
    (hLM : L.Coprime M) (hLk : L.Coprime k) :
    (CommGroup.davenportConstant (modUnitSubgroup k M L) : ℝ) ≤
      (((M : ℝ) * ArithmeticFunction.carmichael L) ^ 2 + 8) *
        (Real.log (2 * (M : ℝ) * L) + 4) ^ 2 + 1 := by
  have h1 : (CommGroup.davenportConstant (modUnitSubgroup k M L) : ℝ) ≤
      (CommGroup.bakerSchmidtBound (modUnitSubgroup k M L) : ℝ) + 1 := by
    exact_mod_cast CommGroup.davenportConstant_le_bakerSchmidtBound_add_one (modUnitSubgroup k M L)
  linarith [bakerSchmidtBound_modUnitSubgroup_le_real (k := k) hLM hLk]

end ModUnitSubgroup

/-! ### 2. From prime pool $\mathcal{P}$ to Carmichael count $C_{a, M}(Z^t)$ -/

section PrimePoolToCarmichael

/-- An integer $p$ with $p \equiv 1 \pmod k$, $p \equiv a \pmod M$ ($\gcd(a, M) = 1$), and
$\gcd(p, L) = 1$ is coprime to $kML$. -/
theorem coprime_of_modEq_one_of_modEq_of_coprime {k M L a p : ℕ}
    (hpk : p ≡ 1 [MOD k]) (hpM : p ≡ a [MOD M]) (haM : a.Coprime M) (hpL : p.Coprime L) :
    p.Coprime (k * M * L) := by
  have hcop_k : p.Coprime k := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec k p, show p % k = 1 % k from hpk, ← Nat.gcd_rec k 1]
    exact Nat.gcd_one_right k
  have hcop_M : p.Coprime M := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec M p, show p % M = a % M from hpM,
      ← Nat.gcd_rec M a, Nat.gcd_comm]
    exact haM
  exact (hcop_k.mul_right hcop_M).mul_right hpL

/-- Canonical embedding of an integer $p \equiv 1 \pmod k$ coprime to $kML$ into
`Papers.arxiv_2101_09906.modUnitSubgroup k M L`. -/
def primeToModUnit {k M L p : ℕ} (hpk : p ≡ 1 [MOD k])
    (hcop : p.Coprime (k * M * L)) : modUnitSubgroup k M L :=
  ⟨ZMod.unitOfCoprime p hcop, by
    rw [mem_modUnitSubgroup_iff, Units.ext_iff, ZMod.unitsMap_def, Units.coe_map, Units.val_one,
      MonoidHom.coe_ofClass, ZMod.coe_unitOfCoprime, map_natCast, ← Nat.cast_one,
      ZMod.natCast_eq_natCast_iff]
    exact hpk⟩

@[simp]
theorem primeToModUnit_coe_val {k M L p : ℕ} (hpk : p ≡ 1 [MOD k])
    (hcop : p.Coprime (k * M * L)) :
    (((primeToModUnit hpk hcop : modUnitSubgroup k M L) : (ZMod (k * M * L))ˣ) :
      ZMod (k * M * L)) = (p : ZMod (k * M * L)) :=
  ZMod.coe_unitOfCoprime p hcop

/-- Because $M \ge 2$ and $p - 1 \mid kL$, every prime $p$ in the pool satisfies
$0 < p - 1 \le kL < kML$, so its image `primeToModUnit` in $G$ is strictly non-identity. -/
theorem primeToModUnit_ne_one {k M L p : ℕ} [NeZero (k * M * L)] (hM : 2 ≤ M) (hp : 2 ≤ p)
    (hdvd : p - 1 ∣ k * L) (hpk : p ≡ 1 [MOD k]) (hcop : p.Coprime (k * M * L)) :
    primeToModUnit hpk hcop ≠ 1 := by
  intro heq
  have hcast : (p : ZMod (k * M * L)) = ((1 : ℕ) : ZMod (k * M * L)) := by
    simpa using congrArg (fun u : modUnitSubgroup k M L ↦ ((u : (ZMod (k * M * L))ˣ) :
      ZMod (k * M * L))) heq
  have hmod : p ≡ 1 [MOD k * M * L] := (ZMod.natCast_eq_natCast_iff p 1 (k * M * L)).mp hcast
  have hdvd_full : k * M * L ∣ p - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
  have hkML_pos : 0 < k * M * L := Nat.pos_of_ne_zero (NeZero.ne _)
  have hkL_pos : 0 < k * L := Nat.pos_of_ne_zero fun h0 ↦ by
    have : k * M * L = (k * L) * M := by ring
    rw [h0, zero_mul] at this
    exact hkML_pos.ne' this
  have hle1 : k * M * L ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd_full
  have hle2 : p - 1 ≤ k * L := Nat.le_of_dvd hkL_pos hdvd
  have hlt : k * L < k * M * L := by
    have heq' : k * M * L = (k * L) * M := by ring
    rw [heq']
    nlinarith
  omega

/-- Injectivity of `primeToModUnit` on integers $p \ge 2$ satisfying $p - 1 \mid kL$ when
$M \ge 2$. -/
theorem primeToModUnit_injective {k M L p₁ p₂ : ℕ} [NeZero (k * M * L)] (hM : 2 ≤ M)
    (hp₁ : 2 ≤ p₁) (hp₂ : 2 ≤ p₂) (hd₁ : p₁ - 1 ∣ k * L) (hd₂ : p₂ - 1 ∣ k * L)
    (hpk₁ : p₁ ≡ 1 [MOD k]) (hpk₂ : p₂ ≡ 1 [MOD k])
    (hcop₁ : p₁.Coprime (k * M * L)) (hcop₂ : p₂.Coprime (k * M * L))
    (heq : primeToModUnit hpk₁ hcop₁ = primeToModUnit hpk₂ hcop₂) :
    p₁ = p₂ := by
  have hcast : (p₁ : ZMod (k * M * L)) = (p₂ : ZMod (k * M * L)) := by
    simpa using congrArg (fun u : modUnitSubgroup k M L ↦ ((u : (ZMod (k * M * L))ˣ) :
      ZMod (k * M * L))) heq
  have hmod : p₁ ≡ p₂ [MOD k * M * L] := (ZMod.natCast_eq_natCast_iff p₁ p₂ (k * M * L)).mp hcast
  have hkML_pos : 0 < k * M * L := Nat.pos_of_ne_zero (NeZero.ne _)
  have hkL_pos : 0 < k * L := Nat.pos_of_ne_zero fun h0 ↦ by
    have : k * M * L = (k * L) * M := by ring
    rw [h0, zero_mul] at this
    exact hkML_pos.ne' this
  have hkL_lt : k * L < k * M * L := by
    have heq' : k * M * L = (k * L) * M := by ring
    rw [heq']
    nlinarith
  rcases le_total p₁ p₂ with hle | hle
  · have hdvd_diff : k * M * L ∣ p₂ - p₁ := (Nat.modEq_iff_dvd' hle).mp hmod
    have hdiff_lt : p₂ - p₁ < k * M * L := by
      have h2 : p₂ - 1 ≤ k * L := Nat.le_of_dvd hkL_pos hd₂
      omega
    have hzero : p₂ - p₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_diff hdiff_lt
    omega
  · have hdvd_diff : k * M * L ∣ p₁ - p₂ := (Nat.modEq_iff_dvd' hle).mp hmod.symm
    have hdiff_lt : p₁ - p₂ < k * M * L := by
      have h1 : p₁ - 1 ≤ k * L := Nat.le_of_dvd hkL_pos hd₁
      omega
    have hzero : p₁ - p₂ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_diff hdiff_lt
    omega

private lemma isSquare_pow_half_eq_one_mod_odd_prime {q p₀ : ℕ} (hq : q.Prime) (hodd : Odd q)
    (hcop : p₀.Coprime q) (hsq : IsSquare (p₀ : ZMod q)) :
    (p₀ : ZMod q) ^ ((q - 1) / 2) = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  rcases hsq with ⟨y, hy⟩
  have hp₀_ne : (p₀ : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ p₀ := (ZMod.natCast_eq_zero_iff p₀ q).mp h0
    exact hq.not_dvd_one (hcop.symm.dvd_of_dvd_mul_left (by simpa using hdvd))
  have hy_ne : y ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hy
    exact hp₀_ne hy
  have h2 : 2 * ((q - 1) / 2) = q - 1 :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.Odd.sub_odd hodd odd_one))
  calc (p₀ : ZMod q) ^ ((q - 1) / 2)
    _ = (y ^ 2) ^ ((q - 1) / 2) := by rw [hy, sq]
    _ = y ^ (2 * ((q - 1) / 2)) := (pow_mul y 2 ((q - 1) / 2)).symm
    _ = y ^ (q - 1) := by rw [h2]
    _ = 1 := ZMod.pow_card_sub_one_eq_one hy_ne

private lemma pow_modEq_one_of_qr_primeFactors {L p₀ m : ℕ} (hOdd : Odd L) (hSq : Squarefree L)
    (hp₀_pos : 1 ≤ p₀) (hcopL : p₀.Coprime L)
    (hqr : ∀ q ∈ L.primeFactors, IsSquare (p₀ : ZMod q))
    (hm : ArithmeticFunction.carmichael L / 2 ∣ m) :
    p₀ ^ m ≡ 1 [MOD L] := by
  have hp₀m_pos : 1 ≤ p₀ ^ m := Nat.one_le_pow m p₀ hp₀_pos
  have hprod_dvd : ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime ∧ q ∣ p₀ ^ m - 1) →
      (∏ q ∈ s, q) ∣ p₀ ^ m - 1 := by
    intro s
    induction s using Finset.induction with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs
      rw [Finset.prod_insert ha]
      have ha_pr : a.Prime := (hs a (Finset.mem_insert_self a s)).1
      have ha_dvd : a ∣ p₀ ^ m - 1 := (hs a (Finset.mem_insert_self a s)).2
      have hs_dvd : (∏ q ∈ s, q) ∣ p₀ ^ m - 1 :=
        ih fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
      have hcop : a.Coprime (∏ q ∈ s, q) :=
        Nat.Coprime.prod_right fun q hq ↦
          (Nat.coprime_primes ha_pr (hs q (Finset.mem_insert_of_mem hq)).1).mpr
            (fun h ↦ ha (h ▸ hq))
      exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' hp₀m_pos, ← Nat.prod_primeFactors_of_squarefree hSq]
  refine hprod_dvd L.primeFactors fun q hq ↦ ⟨Nat.prime_of_mem_primeFactors hq, ?_⟩
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_dvd : q ∣ L := Nat.dvd_of_mem_primeFactors hq
  have hq_odd : Odd q := hOdd.of_dvd_nat hq_dvd
  have hq_ne2 : q ≠ 2 := fun h2 ↦ by rw [h2] at hq_odd; exact absurd hq_odd (by decide)
  have hcop_q : p₀.Coprime q := hcopL.coprime_dvd_right hq_dvd
  have heuler := isSquare_pow_half_eq_one_mod_odd_prime hq_pr hq_odd hcop_q (hqr q hq)
  have hhalf_dvd : (q - 1) / 2 ∣ m := by
    have hsub_lam : q - 1 ∣ ArithmeticFunction.carmichael L := by
      have hcq : ArithmeticFunction.carmichael q = q - 1 := by
        simpa [pow_one, Nat.totient_prime hq_pr] using
          ArithmeticFunction.carmichael_pow_of_prime_ne_two 1 hq_pr hq_ne2
      rw [← hcq]
      exact ArithmeticFunction.carmichael_dvd hq_dvd
    have h2_q : 2 ∣ q - 1 := even_iff_two_dvd.mp (Nat.Odd.sub_odd hq_odd odd_one)
    have hdiv_lam : (q - 1) / 2 ∣ ArithmeticFunction.carmichael L / 2 := by
      obtain ⟨c, hc⟩ := hsub_lam
      refine ⟨c, ?_⟩
      calc ArithmeticFunction.carmichael L / 2
        _ = (2 * ((q - 1) / 2 * c)) / 2 := by
          rw [← mul_assoc, Nat.mul_div_cancel' h2_q, hc]
        _ = (q - 1) / 2 * c := Nat.mul_div_cancel_left _ zero_lt_two
    exact hdiv_lam.trans hm
  obtain ⟨d, rfl⟩ := hhalf_dvd
  have hcast1 : ((p₀ ^ (((q - 1) / 2) * d) : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
    push_cast
    rw [pow_mul, heuler, one_pow]
  have hmod_q : p₀ ^ (((q - 1) / 2) * d) ≡ 1 [MOD q] :=
    (ZMod.natCast_eq_natCast_iff _ _ q).mp hcast1
  exact (Nat.modEq_iff_dvd' hp₀m_pos).mp hmod_q.symm

private lemma pow_modEq_self_of_modEq_one_totient {a M m : ℕ} (haM : a.Coprime M)
    (hm : m ≡ 1 [MOD M.totient]) : a ^ m ≡ a [MOD M] := by
  have heuler : a ^ M.totient ≡ 1 [MOD M] := Nat.ModEq.pow_totient haM
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hdvd1 : M.totient ∣ 1 := (Nat.modEq_iff_dvd' (by omega)).mp hm
    have htot1 : M.totient = 1 := Nat.eq_one_of_dvd_one hdvd1
    rw [htot1, pow_one] at heuler
    simpa using heuler.symm
  · obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hm_pos).mp hm.symm
    have hm_eq : m = M.totient * q + 1 := by omega
    rw [hm_eq, pow_add, pow_mul, pow_one]
    simpa only [one_pow, one_mul] using (heuler.pow q).mul_right a

private lemma ratio_pow_mono_of_sub {N B D s t : ℕ} (hD : 1 ≤ D) (hsB : s ≤ B)
    (hBDt : B + D ≤ t) (htN : t ≤ N) :
    (((N - B : ℕ) : ℝ) / (t : ℝ)) ^ (t - B - D) ≤
      (((N - s : ℕ) : ℝ) / ((t - s : ℕ) : ℝ)) ^ (t - s - D) := by
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hts_pos : (0 : ℝ) < (t - s : ℕ) := by exact_mod_cast (by omega : 0 < t - s)
  have hv_one : (1 : ℝ) ≤ ((N - s : ℕ) : ℝ) / ((t - s : ℕ) : ℝ) := by
    rw [le_div_iff₀ hts_pos, one_mul]
    exact_mod_cast (by omega : t - s ≤ N - s)
  have huv : (((N - B : ℕ) : ℝ) / (t : ℝ)) ≤ ((N - s : ℕ) : ℝ) / ((t - s : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ ht_pos hts_pos]
    have hnat : (N - B) * (t - s) ≤ (N - s) * t := by
      rcases le_or_gt B N with hBN | hBN
      · zify [hBN, (by omega : s ≤ t), (by omega : s ≤ N)]
        have h1 : (0 : ℤ) ≤ (s : ℤ) * ((N : ℤ) - t) :=
          mul_nonneg (by positivity) (by omega)
        have h2 : (0 : ℤ) ≤ (B : ℤ) * ((t : ℤ) - s) :=
          mul_nonneg (by positivity) (by omega)
        linarith
      · rw [Nat.sub_eq_zero_of_le hBN.le, zero_mul]
        exact Nat.zero_le _
    exact_mod_cast hnat
  calc (((N - B : ℕ) : ℝ) / (t : ℝ)) ^ (t - B - D)
    _ ≤ (((N - s : ℕ) : ℝ) / ((t - s : ℕ) : ℝ)) ^ (t - B - D) :=
      pow_le_pow_left₀ (by positivity) huv _
    _ ≤ (((N - s : ℕ) : ℝ) / ((t - s : ℕ) : ℝ)) ^ (t - s - D) :=
      pow_le_pow_right₀ hv_one (by omega)

/-- **Prime-pool to Carmichael counting theorem** (`main.tex`,
lines 289–328): let $G = \mathrm{modUnitSubgroup}\,k\,M\,L$, $B_G = B_{\mathrm{BS}}(G)$, and
$D_G = D(G)$. If $\mathcal{P}$ is a finite set of primes $p \le Z$ satisfying $p - 1 \mid kL$,
$p \equiv 1 \pmod k$, $p \equiv a \pmod M$, $\gcd(p, L) = 1$, and $p$ is a square modulo every
prime $q \mid L$, and if $B_G + D_G \le t \le |\mathcal{P}|$, then
$$C_{a, M}(Z^t) \ge \left(\frac{|\mathcal{P}| - B_G}{t}\right)^{t - B_G - D_G}.$$ -/
theorem carmichaelCountMod_ge_of_primePool
    {k M L a t : ℕ} [NeZero (k * M * L)] {Z : ℝ} (hM : 2 ≤ M) (hL : 3 ≤ L)
    (hOdd : Odd L) (hSq : Squarefree L) (hLM : L.Coprime M) (hLk : L.Coprime k)
    (haM : a.Coprime M)
    (hcop_lam : Nat.Coprime (ArithmeticFunction.carmichael L / 2) M.totient)
    (calP : Finset ℕ)
    (hprime : ∀ p ∈ calP, p.Prime)
    (hdvd : ∀ p ∈ calP, p - 1 ∣ k * L)
    (hmod_k : ∀ p ∈ calP, p ≡ 1 [MOD k])
    (hmod_M : ∀ p ∈ calP, p ≡ a [MOD M])
    (hcop_L : ∀ p ∈ calP, p.Coprime L)
    (hqr : ∀ p ∈ calP, ∀ q ∈ L.primeFactors, IsSquare (p : ZMod q))
    (ht_low : CommGroup.bakerSchmidtBound (modUnitSubgroup k M L) +
        CommGroup.davenportConstant (modUnitSubgroup k M L) ≤ t)
    (ht_up : t ≤ calP.card)
    (hZ : ∀ p ∈ calP, (p : ℝ) ≤ Z) :
    (((calP.card - CommGroup.bakerSchmidtBound (modUnitSubgroup k M L) : ℕ) : ℝ) / (t : ℝ)) ^
        (t - CommGroup.bakerSchmidtBound (modUnitSubgroup k M L) -
          CommGroup.davenportConstant (modUnitSubgroup k M L)) ≤
      (Nat.carmichaelCountMod a M (Z ^ t) : ℝ) := by
  let G := modUnitSubgroup k M L
  set B_G := CommGroup.bakerSchmidtBound G
  set D_G := CommGroup.davenportConstant G
  have hntG : Nontrivial G := nontrivial_modUnitSubgroup hL hLM hLk
  have hBG_pos : 1 ≤ B_G := CommGroup.one_le_bakerSchmidtBound G
  have hDG_pos : 1 ≤ D_G := CommGroup.one_le_davenportConstant G
  have hcop_full : ∀ p ∈ calP, p.Coprime (k * M * L) := fun p hp ↦
    coprime_of_modEq_one_of_modEq_of_coprime (hmod_k p hp) (hmod_M p hp) haM (hcop_L p hp)
  let f : ℕ → G := fun p ↦
    if hp : p ∈ calP then primeToModUnit (hmod_k p hp) (hcop_full p hp) else 1
  have hf_coe : ∀ p (hp : p ∈ calP),
      (((f p : G) : (ZMod (k * M * L))ˣ) : ZMod (k * M * L)) = (p : ZMod (k * M * L)) := by
    intro p hp
    simp only [f, dite_eq_left hp, primeToModUnit_coe_val]
  have hf_ne_one : ∀ p ∈ calP, f p ≠ 1 := by
    intro p hp
    simp only [f, dite_eq_left hp]
    exact primeToModUnit_ne_one hM (hprime p hp).two_le (hdvd p hp) (hmod_k p hp) (hcop_full p hp)
  obtain ⟨P₀, hP₀_sub, hP₀_card⟩ := Finset.exists_subset_card_eq (by omega : B_G ≤ calP.card)
  obtain ⟨H, -, hHrep⟩ := CommGroup.exists_nontrivial_subgroup_subset_nonemptySubprodSet P₀ f
    (by omega) (fun p hp ↦ hf_ne_one p (hP₀_sub hp)) (by omega)
  obtain ⟨J₀, hJ₀_sub, ⟨p₀, hp₀J₀⟩, hJ₀H, -⟩ := hHrep 1 H.one_mem
  have hp₀_calP : p₀ ∈ calP := hP₀_sub (hJ₀_sub hp₀J₀)
  have hu₀H : f p₀ ∈ H := hJ₀H p₀ hp₀J₀
  let cr := Nat.chineseRemainder hcop_lam 0 1
  let m : ℕ := cr.val
  have hm_dvd : ArithmeticFunction.carmichael L / 2 ∣ m :=
    Nat.dvd_of_mod_eq_zero cr.2.1
  have hm_tot : m ≡ 1 [MOD M.totient] := cr.2.2
  let g₀ : G := f p₀ ^ m
  have hg₀H : g₀ ∈ H := pow_mem hu₀H m
  obtain ⟨S₀, hS₀_P₀, hS₀_ne, -, hS₀_prod⟩ := hHrep g₀ hg₀H
  have hS₀_calP : S₀ ⊆ calP := hS₀_P₀.trans hP₀_sub
  have hS₀_le_BG : S₀.card ≤ B_G := (Finset.card_le_card hS₀_P₀).trans_eq hP₀_card
  set r := t - S₀.card
  have hsubprod := CommGroup.rpow_le_card_subprod_eq_of_subset f hS₀_calP hS₀_ne hS₀_prod
    (by omega : D_G ≤ r) (by omega : r ≤ calP.card - S₀.card)
  have hadd_r : S₀.card + r = t := by omega
  rw [hadd_r] at hsubprod
  have hratio : (((calP.card - B_G : ℕ) : ℝ) / (t : ℝ)) ^ (t - B_G - D_G) ≤
      (((calP.card - S₀.card : ℕ) : ℝ) / (r : ℝ)) ^ (r - D_G) :=
    ratio_pow_mono_of_sub hDG_pos hS₀_le_BG ht_low ht_up
  refine (hratio.trans hsubprod).trans ?_
  have hp₀m_L : p₀ ^ m ≡ 1 [MOD L] :=
    pow_modEq_one_of_qr_primeFactors hOdd hSq (hprime p₀ hp₀_calP).one_le (hcop_L p₀ hp₀_calP)
      (hqr p₀ hp₀_calP) hm_dvd
  have hp₀m_M : p₀ ^ m ≡ a [MOD M] :=
    ((hmod_M p₀ hp₀_calP).pow m).trans (pow_modEq_self_of_modEq_one_totient haM hm_tot)
  have hp₀m_k : p₀ ^ m ≡ 1 [MOD k] := by
    simpa using (hmod_k p₀ hp₀_calP).pow m
  have hZ1 : (1 : ℝ) ≤ Z := by
    have hp₀2 : (2 : ℝ) ≤ (p₀ : ℝ) := by exact_mod_cast (hprime p₀ hp₀_calP).two_le
    linarith [hZ p₀ hp₀_calP]
  let calF := calP.powerset.filter fun S ↦ 2 ≤ S.card ∧ S.card ≤ t ∧ ∏ p ∈ S, f p = g₀
  have hinj : calF.card ≤ (Nat.carmichaelInAPFinset a M (Z ^ t)).card := by
    refine Finset.card_le_card_of_injOn (fun S ↦ ∏ p ∈ S, p) ?_ ?_
    · intro S hS
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset, calF] at hS ⊢
      rcases hS with ⟨hScalP, hS2, hSt, hSprod⟩
      have hprod_cast : ((∏ p ∈ S, p : ℕ) : ZMod (k * M * L)) =
          ((p₀ ^ m : ℕ) : ZMod (k * M * L)) := by
        have hval := congrArg (fun u : G ↦ ((u : (ZMod (k * M * L))ˣ) : ZMod (k * M * L))) hSprod
        have hlhs : ((((∏ p ∈ S, f p : G) : (ZMod (k * M * L))ˣ)) : ZMod (k * M * L)) =
            ((∏ p ∈ S, p : ℕ) : ZMod (k * M * L)) := by
          have hsub_prod : ((∏ p ∈ S, f p : G) : (ZMod (k * M * L))ˣ) =
              ∏ p ∈ S, (f p : (ZMod (k * M * L))ˣ) := map_prod G.subtype f S
          rw [hsub_prod, Units.coe_prod, Nat.cast_prod]
          exact Finset.prod_congr rfl fun p hp ↦ hf_coe p (hScalP hp)
        have hrhs : (((g₀ : G) : (ZMod (k * M * L))ˣ) : ZMod (k * M * L)) =
            ((p₀ ^ m : ℕ) : ZMod (k * M * L)) := by
          simp only [g₀, Subgroup.coe_pow, Units.val_pow_eq_pow_val, hf_coe p₀ hp₀_calP,
            Nat.cast_pow]
        exact hlhs.symm.trans (hval.trans hrhs)
      have hmod_full : (∏ p ∈ S, p) ≡ p₀ ^ m [MOD k * M * L] :=
        (ZMod.natCast_eq_natCast_iff _ _ (k * M * L)).mp hprod_cast
      have hmod_Sk : (∏ p ∈ S, p) ≡ 1 [MOD k] :=
        (hmod_full.of_dvd (dvd_mul_of_dvd_left (dvd_mul_right k M) L)).trans hp₀m_k
      have hmod_SL : (∏ p ∈ S, p) ≡ 1 [MOD L] :=
        (hmod_full.of_dvd (dvd_mul_left L (k * M))).trans hp₀m_L
      have hmod_SkL : (∏ p ∈ S, p) ≡ 1 [MOD k * L] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hLk.symm).mp ⟨hmod_Sk, hmod_SL⟩
      have hmod_SM : (∏ p ∈ S, p) ≡ a [MOD M] :=
        (hmod_full.of_dvd (dvd_mul_of_dvd_left (dvd_mul_left M k) L)).trans hp₀m_M
      have hCarm : (∏ p ∈ S, p).IsCarmichael :=
        Nat.isCarmichael_prod_of_prime_of_dvd hS2 (fun p hp ↦ hprime p (hScalP hp))
          (fun p hp ↦ hdvd p (hScalP hp)) hmod_SkL
      have hbound : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ Z ^ t := by
        rw [Nat.cast_prod]
        calc ∏ p ∈ S, (p : ℝ)
          _ ≤ ∏ _p ∈ S, Z := by
            gcongr with p hp
            exact hZ p (hScalP hp)
          _ = Z ^ S.card := by simp
          _ ≤ Z ^ t := pow_le_pow_right₀ hZ1 hSt
      exact Nat.mem_carmichaelInAPFinset_iff.mpr ⟨hCarm, hbound, hmod_SM⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      have hsub₁ : S₁ ⊆ calP := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1
      have hsub₂ : S₂ ⊆ calP := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1
      exact Nat.eq_of_prod_prime_eq (fun p hp ↦ hprime p (hsub₁ hp))
        (fun p hp ↦ hprime p (hsub₂ hp)) heq
  rw [Nat.carmichaelCountMod_def]
  exact_mod_cast hinj

end PrimePoolToCarmichael

/-! ### 3. Threshold comparisons for the exceptional-modulus prime count -/

section ThresholdComparisons

/-- Direct comparison of the prime cutoff $d x^{1 - B}$ (`main.tex`, line 192) against the
Alford–Granville–Pomerance threshold $ML x^{1 - B}$ (`main.tex`, lines 171 and 202) for modulus
$n = ML$ when $M \ge 2$, $L \ge 1$, $d \mid L$, and $x > 0$: since $d \le L < ML$, one has
$d x^{1 - B} < ML x^{1 - B}$. -/
theorem pomerance_cutoff_lt_agp_threshold {M L d : ℕ} (hM : 2 ≤ M) (hL : 1 ≤ L) (hd : d ∣ L)
    (B : ℝ) {x : ℝ} (hx : 0 < x) :
    (d : ℝ) * x ^ (1 - B) < (M * L : ℝ) * x ^ (1 - B) ∧
      ¬ ((M * L : ℝ) * x ^ (1 - B) ≤ (d : ℝ) * x ^ (1 - B)) := by
  have hd_le : d ≤ L := Nat.le_of_dvd hL hd
  have hd_lt : d < M * L := by nlinarith
  have hd_real : (d : ℝ) < (M * L : ℝ) := by exact_mod_cast hd_lt
  have hxpow : 0 < x ^ (1 - B) := Real.rpow_pos_of_pos hx (1 - B)
  have hlt : (d : ℝ) * x ^ (1 - B) < (M * L : ℝ) * x ^ (1 - B) :=
    mul_lt_mul_of_pos_right hd_real hxpow
  exact ⟨hlt, not_le_of_gt hlt⟩

/-- Rescaled threshold comparison: for any modulus $ML$ ($M \ge 2$, $L \ge 1$), any
$d \in \mathbb{N}$, and any alternative scale $(x', B')$ with $x' > 0$, $0 < B' < 1$, and
$ML \le (x')^{B'}$, if $d x^{1 - B} < (ML)^{1 / B'}$ then $d x^{1 - B} < ML (x')^{1 - B'}$. -/
theorem pomerance_rescaled_cutoff_lt_agp_threshold {M L d : ℕ} (hM : 2 ≤ M) (hL : 1 ≤ L)
    {B B' x x' : ℝ} (hx' : 0 < x') (hB'0 : 0 < B') (hB'1 : B' < 1)
    (hML_le : (M * L : ℝ) ≤ x' ^ B') (hlt : (d : ℝ) * x ^ (1 - B) < (M * L : ℝ) ^ (1 / B')) :
    (d : ℝ) * x ^ (1 - B) < (M * L : ℝ) * x' ^ (1 - B') := by
  have hML_pos : (0 : ℝ) < (M * L : ℝ) := by
    have : 0 < M * L := Nat.mul_pos (by omega) hL
    exact_mod_cast this
  have hexp_nonneg : 0 ≤ (1 - B') / B' := div_nonneg (by linarith) hB'0.le
  have hrpow_le : (M * L : ℝ) ^ ((1 - B') / B') ≤ x' ^ (1 - B') := by
    calc (M * L : ℝ) ^ ((1 - B') / B')
      _ ≤ (x' ^ B') ^ ((1 - B') / B') := Real.rpow_le_rpow hML_pos.le hML_le hexp_nonneg
      _ = x' ^ (B' * ((1 - B') / B')) := (Real.rpow_mul hx'.le B' ((1 - B') / B')).symm
      _ = x' ^ (1 - B') := by
        congr 1
        field_simp [hB'0.ne']
  have hprod_eq : (M * L : ℝ) ^ (1 / B') = (M * L : ℝ) * (M * L : ℝ) ^ ((1 - B') / B') := by
    calc (M * L : ℝ) ^ (1 / B')
      _ = (M * L : ℝ) ^ (1 + (1 - B') / B') := by
        congr 1
        field_simp [hB'0.ne']
        ring
      _ = (M * L : ℝ) ^ (1 : ℝ) * (M * L : ℝ) ^ ((1 - B') / B') := Real.rpow_add hML_pos _ _
      _ = (M * L : ℝ) * (M * L : ℝ) ^ ((1 - B') / B') := by rw [Real.rpow_one]
  calc (d : ℝ) * x ^ (1 - B)
    _ < (M * L : ℝ) ^ (1 / B') := hlt
    _ = (M * L : ℝ) * (M * L : ℝ) ^ ((1 - B') / B') := hprod_eq
    _ ≤ (M * L : ℝ) * x' ^ (1 - B') := mul_le_mul_of_nonneg_left hrpow_le hML_pos.le

/-- Uniform scale obstruction at $d = 1$: for every $B \in (5/17, 5/12)$, $M \ge 2$, $L \ge 1$,
and $x > 1$ satisfying $x^{(B + \frac{5}{12}(1 - B))/2} \le ML$ (where
$\frac{5}{12}(1 - B) < (B + \frac{5}{12}(1 - B))/2 < B$), the $d = 1$ cutoff $1 \cdot x^{1 - B}$
is strictly smaller than $ML (x')^{1 - B'}$ for every rescaled parameter $B' \in (0, 5/12)$ and
every $x' > 0$ with $ML \le (x')^{B'}$. -/
theorem pomerance_d_eq_one_cutoff_lt_forall_agp_scale {M L : ℕ} (hM : 2 ≤ M) (hL : 1 ≤ L)
    {B x : ℝ} (hB : B ∈ Set.Ioo (5 / 17 : ℝ) (5 / 12)) (hx : 1 < x)
    (hML_low : x ^ ((B + 5 / 12 * (1 - B)) / 2) ≤ (M * L : ℝ))
    {B' x' : ℝ} (hB' : B' ∈ Set.Ioo (0 : ℝ) (5 / 12)) (hx' : 0 < x')
    (hML_up : (M * L : ℝ) ≤ x' ^ B') :
    (1 : ℝ) * x ^ (1 - B) < (M * L : ℝ) * x' ^ (1 - B') := by
  rcases hB with ⟨hB_low, hB_up⟩
  rcases hB' with ⟨hB'_pos, hB'_up⟩
  set B₀ : ℝ := (B + 5 / 12 * (1 - B)) / 2
  have hB₀_gt : 5 / 12 * (1 - B) < B₀ := by
    simp only [B₀]
    linarith
  have hexp_lt : 1 - B < B₀ / B' := by
    rw [lt_div_iff₀ hB'_pos]
    have h1B_pos : 0 < 1 - B := by linarith
    have hmul : (1 - B) * B' < (1 - B) * (5 / 12) :=
      mul_lt_mul_of_pos_left hB'_up h1B_pos
    linarith
  have hx_pos : 0 < x := zero_lt_one.trans hx
  have hlt : ((1 : ℕ) : ℝ) * x ^ (1 - B) < (M * L : ℝ) ^ (1 / B') := by
    calc ((1 : ℕ) : ℝ) * x ^ (1 - B)
      _ = x ^ (1 - B) := by simp
      _ < x ^ (B₀ / B') := Real.rpow_lt_rpow_of_exponent_lt hx hexp_lt
      _ = (x ^ B₀) ^ (1 / B') := by
        rw [← Real.rpow_mul hx_pos.le, div_eq_mul_one_div]
      _ ≤ (M * L : ℝ) ^ (1 / B') :=
        Real.rpow_le_rpow (Real.rpow_nonneg hx_pos.le B₀) hML_low (by positivity)
  simpa only [Nat.cast_one] using
    pomerance_rescaled_cutoff_lt_agp_threshold (d := 1) hM hL hx' hB'_pos (by linarith) hML_up hlt

end ThresholdComparisons

end Papers.arxiv_2101_09906

end

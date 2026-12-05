module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu Mondal, Krishnendu Paul, Shameek
   Paul, "Zero-sum constants related to the Jacobi symbol", arXiv:2111.14477,
   https://arxiv.org/abs/2111.14477. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_14477.Defs

import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Ring

/-!
# Jacobi Symbol CRT, Projection, and Lifting Lemmas for `arXiv:2111.14477v3`

This module establishes the Chinese Remainder Theorem unit constructions, projection inclusions,
and divisibility lifting lemmas used across Sections 2–5 of
`main.tex` (`arXiv:2111.14477v3`).

## Main declarations

- **Observation & CRT unit tools**: `obs`, `exists_unit_crt`, `exists_unit_jacobiSym_neg_one`.
- **Divisibility & CRT lifting**: `u2s`, `lifts'`, `s2l`, `u2l`, `obs3`, `crt_jacobiAltKernel`,
  `gl'`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2111.14477v3`):
- Section 2 (`main.tex:192-212`): Observation `\label{obs}` (`main.tex:192-194`), Lemma
  `\label{u2s}` (`main.tex:197-199`), and Lemma `\label{lifts'}` (`main.tex:206-208`).
- Section 4 (`main.tex:397-431`): Lemma `\label{s2l}` (`main.tex:397-399`), Lemma `\label{u2l}`
  (`main.tex:415-417`), Observation `\label{obs3}` (`main.tex:425-427`), and Lemma `\label{gl'}`
  (`main.tex:429-431`) via `crt_jacobiAltKernel` and `gl'`.

## Formalization notes

None in this module (the Section 5 `\label{gl}` omitted `7 ≤ p` condition in the second
disjunct is handled in `DavenportAlt`).
-/

public section

namespace Papers.arxiv_2111_14477

open scoped BigOperators ArithmeticFunction.Omega NumberTheorySymbols

/-- Observation `\label{obs}`: for odd squarefree `n` and `u ∈ U(n)`, `u ∈ S(n)` if and only if
an even number of prime divisors `p ∣ n` have `u mod p ∉ Q_p`. -/
theorem obs {n : ℕ} (hn : Odd n) (hsq : Squarefree n) (u : (ZMod n)ˣ) :
    (u : ZMod n) ∈ jacobiKernel n ↔
      Even (Nat.card {p : n.primeFactors //
        ((u : ZMod n).val : ZMod p.1) ∉ ZMod.unitPowSet p.1 2}) := by
  classical
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hprod : J((u : ZMod n).val | n) = ∏ p ∈ n.primeFactors, J((u : ZMod n).val | p) := by
    rw [jacobiSym_eq_prod_primeFactors hn.pos.ne']
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [Nat.factorization_eq_one_of_squarefree hsq (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp), pow_one]
  let Sneg : Finset ℕ :=
    n.primeFactors.filter fun p ↦ ((u : ZMod n).val : ZMod p) ∉ ZMod.unitPowSet p 2
  let Spos : Finset ℕ :=
    n.primeFactors.filter fun p ↦ ((u : ZMod n).val : ZMod p) ∈ ZMod.unitPowSet p 2
  have hcard_eq : Nat.card {p : n.primeFactors //
      ((u : ZMod n).val : ZMod p.1) ∉ ZMod.unitPowSet p.1 2} = Sneg.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hattach : (Finset.univ.filter fun p : n.primeFactors ↦
        ((u : ZMod n).val : ZMod p.1) ∉ ZMod.unitPowSet p.1 2).map
          ⟨Subtype.val, Subtype.val_injective⟩ = Sneg := by
      ext q
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Subtype.exists, Sneg]
      constructor
      · rintro ⟨a, ha, hnot, rfl⟩; exact ⟨ha, hnot⟩
      · rintro ⟨hq, hnot⟩; exact ⟨q, hq, hnot, rfl⟩
    rw [← hattach, Finset.card_map]
  have hsplit : n.primeFactors = Sneg ∪ Spos := by
    ext p; simp only [Sneg, Spos, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint Sneg Spos :=
    Finset.disjoint_filter.mpr fun _ _ hnot hmem ↦ hnot hmem
  have hunit_p : ∀ p ∈ n.primeFactors, ∃ up : (ZMod p)ˣ,
      (up : ZMod p) = ((u : ZMod n).val : ZMod p) := fun p hp ↦ by
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hu_cast : IsUnit (((u : ZMod n).val : ℕ) : ZMod p) := by
      have h := (ZMod.unitsMap hp_dvd u).isUnit
      rwa [ZMod.unitsMap_val, ← ZMod.natCast_zmod_val (u : ZMod n), ZMod.cast_natCast hp_dvd] at h
    exact ⟨hu_cast.unit, hu_cast.unit_spec⟩
  have hneg : ∀ p ∈ n.primeFactors,
      ((u : ZMod n).val : ZMod p) ∉ ZMod.unitPowSet p 2 → J((u : ZMod n).val | p) = -1 := by
    intro p hp hnot
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have : NeZero p := ⟨hp_prime.ne_zero⟩
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    have hcop : ((u : ZMod n).val : ℤ).gcd p = 1 := by
      rw [Int.gcd_natCast_natCast]
      exact (ZMod.val_coe_unit_coprime u).coprime_dvd_right hp_dvd
    rcases jacobiSym.eq_one_or_neg_one hcop with h1 | hm1
    · exfalso
      apply hnot
      rw [← jacobiKernel_prime hp_prime]
      obtain ⟨up, hup⟩ := hunit_p p hp
      rw [← hup, coe_mem_jacobiKernel_iff]
      have hmod : ((up : ZMod p).val : ℤ) % p = ((u : ZMod n).val : ℤ) % p := by
        have heq : ((up : ZMod p).val : ZMod p) = ((u : ZMod n).val : ZMod p) := by
          rw [ZMod.natCast_zmod_val, hup]
        exact (ZMod.intCast_eq_intCast_iff' ((up : ZMod p).val : ℤ) (u : ZMod n).val p).mp
          (by push_cast; exact heq)
      rwa [jacobiSym.mod_left' hmod]
    · exact hm1
  have hpos : ∀ p ∈ n.primeFactors,
      ((u : ZMod n).val : ZMod p) ∈ ZMod.unitPowSet p 2 → J((u : ZMod n).val | p) = 1 := by
    intro p hp hmem
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have : NeZero p := ⟨hp_prime.ne_zero⟩
    rw [← jacobiKernel_prime hp_prime] at hmem
    obtain ⟨up, hup⟩ := hunit_p p hp
    rw [← hup, coe_mem_jacobiKernel_iff] at hmem
    have hmod : ((up : ZMod p).val : ℤ) % p = ((u : ZMod n).val : ℤ) % p := by
      have heq : ((up : ZMod p).val : ZMod p) = ((u : ZMod n).val : ZMod p) := by
        rw [ZMod.natCast_zmod_val, hup]
      exact (ZMod.intCast_eq_intCast_iff' ((up : ZMod p).val : ℤ) (u : ZMod n).val p).mp
        (by push_cast; exact heq)
    rwa [jacobiSym.mod_left' hmod] at hmem
  have heval : J((u : ZMod n).val | n) = (-1 : ℤ) ^ Sneg.card := by
    rw [hprod]
    conv_lhs => rw [hsplit]
    rw [Finset.prod_union hdisj]
    have h1 : ∏ p ∈ Sneg, J((u : ZMod n).val | p) = (-1 : ℤ) ^ Sneg.card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun p hp ↦
        hneg p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
    have h2 : ∏ p ∈ Spos, J((u : ZMod n).val | p) = 1 :=
      Finset.prod_eq_one fun p hp ↦
        hpos p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
    rw [h1, h2, mul_one]
  rw [coe_mem_jacobiKernel_iff, heval, hcard_eq]
  exact neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤ) ≠ 1)

/-- Chinese remainder unit construction: given `m₁ * m₂ = n` with `m₁.Coprime m₂`, any pair of
units `(b, c) : (ZMod m₁)ˣ × (ZMod m₂)ˣ` lifts to a unit `a : (ZMod n)ˣ` projecting to `b` and
`c`. -/
theorem exists_unit_crt {n m₁ m₂ : ℕ} (hmul : m₁ * m₂ = n) (hcop : m₁.Coprime m₂)
    (h₁ : m₁ ∣ n) (h₂ : m₂ ∣ n) (b : (ZMod m₁)ˣ) (c : (ZMod m₂)ˣ) :
    ∃ a : (ZMod n)ˣ,
      ZMod.castHom h₁ (ZMod m₁) (a : ZMod n) = b ∧
      ZMod.castHom h₂ (ZMod m₂) (a : ZMod n) = c := by
  let e : ZMod n ≃+* ZMod m₁ × ZMod m₂ :=
    (ZMod.ringEquivCongr hmul.symm).trans (ZMod.chineseRemainder hcop)
  let a : (ZMod n)ˣ :=
    { val := e.symm ((b : ZMod m₁), (c : ZMod m₂))
      inv := e.symm (((b⁻¹ : (ZMod m₁)ˣ) : ZMod m₁), ((c⁻¹ : (ZMod m₂)ˣ) : ZMod m₂))
      val_inv := by
        rw [← map_mul, Prod.mk_mul_mk, Units.mul_inv, Units.mul_inv, Prod.mk_one_one, map_one]
      inv_val := by
        rw [← map_mul, Prod.mk_mul_mk, Units.inv_mul, Units.inv_mul, Prod.mk_one_one, map_one] }
  have hfst : RingHom.comp (RingHom.fst (ZMod m₁) (ZMod m₂)) e.toRingHom =
      ZMod.castHom h₁ (ZMod m₁) := Subsingleton.elim _ _
  have hsnd : RingHom.comp (RingHom.snd (ZMod m₁) (ZMod m₂)) e.toRingHom =
      ZMod.castHom h₂ (ZMod m₂) := Subsingleton.elim _ _
  refine ⟨a, ?_, ?_⟩
  · have h := congrArg Prod.fst (e.apply_symm_apply ((b : ZMod m₁), (c : ZMod m₂)))
    exact (RingHom.congr_fun hfst (a : ZMod n)).symm.trans h
  · have h := congrArg Prod.snd (e.apply_symm_apply ((b : ZMod m₁), (c : ZMod m₂)))
    exact (RingHom.congr_fun hsnd (a : ZMod n)).symm.trans h

/-- For an odd non-square integer `d`, there exists a unit `b : (ZMod d)ˣ` with
`J(b.val | d) = -1`. -/
theorem exists_unit_jacobiSym_neg_one {d : ℕ} (hd : Odd d) (hnsq : ¬ IsSquare d) :
    ∃ b : (ZMod d)ˣ, J((b : ZMod d).val | d) = -1 := by
  have hd_ne : d ≠ 0 := hd.pos.ne'
  have : NeZero d := ⟨hd_ne⟩
  have hex_odd : ∃ p ∈ d.primeFactors, Odd (d.factorization p) := by
    by_contra hall
    push Not at hall
    apply hnsq
    have heven : ∀ p ∈ d.primeFactors, Even (d.factorization p) := hall
    let k := ∏ p ∈ d.primeFactors, p ^ (d.factorization p / 2)
    refine ⟨k, ?_⟩
    calc
      d = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
          Nat.prod_primeFactors_pow_factorization hd_ne
      _ = ∏ p ∈ d.primeFactors, p ^ (2 * (d.factorization p / 2)) := by
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          congr 1
          rcases even_iff_two_dvd.mp (heven p hp) with ⟨m, hm⟩
          omega
      _ = ∏ p ∈ d.primeFactors, (p ^ (d.factorization p / 2)) ^ 2 := by
          refine Finset.prod_congr rfl fun p _ ↦ by ring
      _ = (∏ p ∈ d.primeFactors, p ^ (d.factorization p / 2)) ^ 2 :=
          Finset.prod_pow d.primeFactors 2 fun p ↦ p ^ (d.factorization p / 2)
      _ = k * k := sq k
  obtain ⟨p, hp, hp_odd⟩ := hex_odd
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := fun h ↦ by
    subst h
    have : 2 ∣ d := hp_dvd
    obtain ⟨m, hm⟩ := this
    rcases hd with ⟨r, hr⟩
    omega
  obtain ⟨g₀, hg₀⟩ := ZMod.exists_unit_notMem_unitPowSet_two_of_primePow hp_prime hp2 (le_refl 1)
  let ep : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
  let gp : (ZMod p)ˣ := Units.map ep.toMonoidHom g₀
  have hgp_not : (gp : ZMod p) ∉ ZMod.unitPowSet p 2 := by
    rintro ⟨u, hu⟩
    apply hg₀
    refine ⟨Units.map ep.symm.toMonoidHom u, ?_⟩
    have heq := congrArg ep.symm hu
    simpa [gp, ← map_pow] using heq
  have hgp_sym : J(((gp : ZMod p).val : ℤ) | p) = -1 := by
    have : NeZero p := ⟨hp_prime.ne_zero⟩
    have hcop : ((gp : ZMod p).val : ℤ).gcd p = 1 := by
      rw [Int.gcd_natCast_natCast]; exact ZMod.val_coe_unit_coprime gp
    rcases jacobiSym.eq_one_or_neg_one hcop with h1 | hm1
    · exfalso; apply hgp_not
      rw [← jacobiKernel_prime hp_prime]
      exact (coe_mem_jacobiKernel_iff gp).mpr h1
    · exact hm1
  let pr := p ^ d.factorization p
  let m := ordCompl[p] d
  have hmul : pr * m = d := Nat.ordProj_mul_ordCompl_eq_self d p
  have hcop : pr.Coprime m := (Nat.coprime_ordCompl hp_prime hd_ne).pow_left _
  have : NeZero pr := ⟨pow_ne_zero _ hp_prime.ne_zero⟩
  obtain ⟨bp, hbp⟩ := ZMod.unitsMap_surjective (dvd_pow_self p (Nat.Prime.factorization_pos_of_dvd
    hp_prime hd_ne hp_dvd).ne') gp
  obtain ⟨b, hb_pr, hb_m⟩ := exists_unit_crt hmul hcop (Nat.ordProj_dvd d p)
    (Nat.ordCompl_dvd d p) bp 1
  refine ⟨b, ?_⟩
  have hj_pr : J((b : ZMod d).val | pr) = -1 := by
    have hcast_pr : ZMod.castHom (Nat.ordProj_dvd d p) (ZMod pr) (b : ZMod d) = bp := hb_pr
    have hcast_p : ZMod.castHom hp_dvd (ZMod p) (b : ZMod d) = gp := by
      have hcomp : ZMod.castHom hp_dvd (ZMod p) =
          RingHom.comp (ZMod.castHom (dvd_pow_self p (Nat.Prime.factorization_pos_of_dvd
            hp_prime hd_ne hp_dvd).ne') (ZMod p)) (ZMod.castHom (Nat.ordProj_dvd d p) (ZMod pr)) :=
        Subsingleton.elim _ _
      rw [hcomp, RingHom.comp_apply, hcast_pr]
      have hu := congrArg (Units.val : (ZMod p)ˣ → ZMod p) hbp
      simpa [ZMod.unitsMap_def] using hu
    rw [jacobiSym.pow_right, ← jacobiSym_castHom_eq hp_dvd (b : ZMod d), hcast_p, hgp_sym]
    exact hp_odd.neg_one_pow
  have hj_m : J((b : ZMod d).val | m) = 1 := by
    rw [← jacobiSym_castHom_eq (Nat.ordCompl_dvd d p) (b : ZMod d), hb_m]
    rcases eq_or_ne m 1 with hm1 | hm1
    · exact (congrArg (fun k ↦ J(((1 : (ZMod m)ˣ) : ZMod m).val | k)) hm1).trans
        (jacobiSym.one_right _)
    · have : NeZero m := ⟨Nat.ordCompl_pos p hd_ne |>.ne'⟩
      rw [Units.val_one, ZMod.val_one'' hm1, Nat.cast_one, jacobiSym.one_left]
  rw [jacobiSym_mul_of_eq hmul (pow_ne_zero _ hp_prime.ne_zero)
    (Nat.ordCompl_pos p hd_ne).ne', hj_pr, hj_m, mul_one]

/-- Lemma `\label{u2s}`: if `n` is odd, `d ∣ n` is non-square and coprime to `n' = n / d`, then
`U(n') ⊆ f(S(n))`. -/
theorem u2s {n d : ℕ} (hn : Odd n) (hd : d ∣ n) (hnsq : ¬ IsSquare d)
    (hcop : d.Coprime (n / d)) :
    ZMod.unitPowSet (n / d) 1 ⊆
      ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d)) '' jacobiKernel n := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hd_odd : Odd d := hn.of_dvd_nat hd
  have hmul : (n / d) * d = n := Nat.div_mul_cancel hd
  have hdiv_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn.pos hd) hd_odd.pos
  obtain ⟨c, hc⟩ := exists_unit_jacobiSym_neg_one hd_odd hnsq
  intro x hx
  rcases ZMod.unitPowSet_one_exponent (n / d) ▸ hx with ⟨b, rfl⟩
  have hb_cop : ((b : ZMod (n / d)).val : ℤ).gcd ((n / d : ℕ) : ℤ) = 1 := by
    have : NeZero (n / d) := ⟨hdiv_pos.ne'⟩
    rw [Int.gcd_natCast_natCast]; exact ZMod.val_coe_unit_coprime b
  rcases jacobiSym.eq_one_or_neg_one hb_cop with hb1 | hbm1
  · obtain ⟨a, ha1, ha2⟩ := exists_unit_crt hmul hcop.symm (Nat.div_dvd_of_dvd hd) hd b 1
    refine ⟨(a : ZMod n), (coe_mem_jacobiKernel_iff a).mpr ?_, ha1⟩
    have hj2 : J((a : ZMod n).val | d) = 1 := by
      rw [← jacobiSym_castHom_eq hd (a : ZMod n), ha2]
      rcases eq_or_ne d 1 with rfl | hd1
      · exact False.elim (hnsq ⟨1, rfl⟩)
      · have : NeZero d := ⟨hd_odd.pos.ne'⟩
        rw [Units.val_one, ZMod.val_one'' hd1, Nat.cast_one, jacobiSym.one_left]
    rw [jacobiSym_mul_of_eq hmul hdiv_pos.ne' hd_odd.pos.ne',
      ← jacobiSym_castHom_eq (Nat.div_dvd_of_dvd hd) (a : ZMod n), ha1, hb1, hj2, one_mul]
  · obtain ⟨a, ha1, ha2⟩ := exists_unit_crt hmul hcop.symm (Nat.div_dvd_of_dvd hd) hd b c
    refine ⟨(a : ZMod n), (coe_mem_jacobiKernel_iff a).mpr ?_, ha1⟩
    rw [jacobiSym_mul_of_eq hmul hdiv_pos.ne' hd_odd.pos.ne',
      ← jacobiSym_castHom_eq (Nat.div_dvd_of_dvd hd) (a : ZMod n), ha1, hbm1,
      ← jacobiSym_castHom_eq hd (a : ZMod n), ha2, hc]
    norm_num

/-- Lemma `\label{lifts'}`: lifting a weighted zero-sum from `ZMod (n / d)` when `d ∣ n`,
`d.Coprime (n / d)`, every element of `S` is divisible by `d`, and `A' ⊆ f(A)`. -/
theorem lifts' {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) (hcop : d.Coprime (n / d))
    {S : List (ZMod n)} (hdiv : ∀ x ∈ S, d ∣ x.val)
    {A : Set (ZMod n)} {A' : Set (ZMod (n / d))}
    (hA : A' ⊆ ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d)) '' A)
    (hS' : (S.map (ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d)))).IsWeightedZeroSum A') :
    S.IsWeightedZeroSum A := by
  classical
  have : NeZero n := ⟨hn⟩
  set n' := n / d
  set f := ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod n')
  rcases hS' with ⟨a', ha', hzero'⟩
  have hlen : (S.map f).length = S.length := List.length_map _
  have ha_ex : ∀ i : Fin S.length, ∃ a ∈ A, f a = a' (i.cast hlen.symm) := fun i ↦
    hA (ha' (i.cast hlen.symm))
  choose a ha hcast using ha_ex
  refine ⟨a, ha, ?_⟩
  let x : ZMod n := ∑ i : Fin S.length, a i • S[i]
  have hfx : f x = 0 := by
    calc
      f x = ∑ i : Fin S.length, f (a i) * f S[i] := by simp [x, map_sum, map_mul, smul_eq_mul]
      _ = ∑ i : Fin S.length, a' (i.cast hlen.symm) • (S.map f)[i.1] := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hcast i, smul_eq_mul, List.getElem_map, Fin.getElem_fin]
      _ = ∑ j : Fin (S.map f).length, a' j • (S.map f)[j] :=
          Fintype.sum_equiv (finCongr hlen.symm) _ _ fun j ↦ by simp
      _ = 0 := hzero'
  have hn'dvd : n' ∣ x.val := by
    have hx0 : ((x.val : ℕ) : ZMod n') = 0 := by
      conv_lhs at hfx => rw [← ZMod.natCast_zmod_val x]
      rwa [ZMod.castHom_apply, ZMod.cast_natCast (Nat.div_dvd_of_dvd hd)] at hfx
    exact (ZMod.natCast_eq_zero_iff x.val n').mp hx0
  have hddvd : d ∣ x.val := by
    rw [ZMod.dvd_val_iff_prime_dvd hn hd x]
    dsimp only [x]
    refine Finset.sum_induction _ (fun y ↦ (d : ZMod n) ∣ y) (fun _ _ ↦ dvd_add)
      (dvd_zero _) fun i _ ↦ ?_
    rw [smul_eq_mul]
    exact dvd_mul_of_dvd_right
      ((ZMod.dvd_val_iff_prime_dvd hn hd S[i]).mp (hdiv _ (List.getElem_mem _))) _
  have hndvd : n ∣ x.val := by
    conv_lhs => rw [← Nat.mul_div_cancel' hd]
    exact hcop.mul_dvd_of_dvd_of_dvd hddvd hn'dvd
  have hxz : x = 0 := by
    rw [← ZMod.natCast_zmod_val x, ZMod.natCast_eq_zero_iff]
    exact hndvd
  exact hxz

/-- Lemma `\label{s2l}`: when `n` is odd, `p' ∣ n` is prime, and `p ∣ n` is a prime coprime to
`n / p`, we have `S(n / p) ⊆ f(L(n; p'))`. -/
theorem s2l {n p' p : ℕ} (hn : Odd n) (hp' : p'.Prime) (hp'd : p' ∣ n)
    (hp : p.Prime) (hpd : p ∣ n) (hcop : p.Coprime (n / p)) :
    jacobiKernel (n / p) ⊆
      ZMod.castHom (Nat.div_dvd_of_dvd hpd) (ZMod (n / p)) '' jacobiAltKernel n p' := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hmul : (n / p) * p = n := Nat.div_mul_cancel hpd
  have hdiv_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn.pos hpd) hp.pos
  have hp_odd : Odd p := hn.of_dvd_nat hpd
  intro x hx
  rcases mem_jacobiKernel_iff.mp hx with ⟨b, rfl, hb⟩
  by_cases hpeq : p' = p
  · subst hpeq
    obtain ⟨a, ha1, ha2⟩ := exists_unit_crt hmul hcop.symm (Nat.div_dvd_of_dvd hpd) hpd b 1
    refine ⟨(a : ZMod n), (coe_mem_jacobiAltKernel_iff a).mpr ?_, ha1⟩
    have hj_p : J((a : ZMod n).val | p') = 1 := by
      rw [← jacobiSym_castHom_eq hpd (a : ZMod n), ha2]
      have : NeZero p' := ⟨hp.ne_zero⟩
      rw [Units.val_one, ZMod.val_one'' hp.ne_one, Nat.cast_one, jacobiSym.one_left]
    rw [jacobiSym_mul_of_eq hmul hdiv_pos.ne' hp.ne_zero,
      ← jacobiSym_castHom_eq (Nat.div_dvd_of_dvd hpd) (a : ZMod n), ha1, hb, hj_p, mul_one]
  · have hp'_dvd : p' ∣ n / p := by
      have hcop' : p'.Coprime p := (Nat.coprime_primes hp' hp).mpr hpeq
      exact hcop'.dvd_of_dvd_mul_right (hmul.symm ▸ hp'd)
    have hb_p' : J((b : ZMod (n / p)).val | p') = 1 ∨ J((b : ZMod (n / p)).val | p') = -1 := by
      have : NeZero (n / p) := ⟨hdiv_pos.ne'⟩
      have hcop_b : ((b : ZMod (n / p)).val : ℤ).gcd p' = 1 := by
        rw [Int.gcd_natCast_natCast]
        exact (ZMod.val_coe_unit_coprime b).coprime_dvd_right hp'_dvd
      exact jacobiSym.eq_one_or_neg_one hcop_b
    obtain ⟨c, hc⟩ : ∃ c : (ZMod p)ˣ,
        J((c : ZMod p).val | p) = J((b : ZMod (n / p)).val | p') := by
      rcases hb_p' with h1 | hm1
      · refine ⟨1, ?_⟩
        have : NeZero p := ⟨hp.ne_zero⟩
        rw [Units.val_one, ZMod.val_one'' hp.ne_one, Nat.cast_one, jacobiSym.one_left, h1]
      · obtain ⟨c, hc⟩ := exists_unit_jacobiSym_neg_one hp_odd (hp.not_isSquare)
        exact ⟨c, hc.trans hm1.symm⟩
    obtain ⟨a, ha1, ha2⟩ := exists_unit_crt hmul hcop.symm (Nat.div_dvd_of_dvd hpd) hpd b c
    refine ⟨(a : ZMod n), (coe_mem_jacobiAltKernel_iff a).mpr ?_, ha1⟩
    have hj_n' : J((a : ZMod n).val | n / p) = 1 := by
      rw [← jacobiSym_castHom_eq (Nat.div_dvd_of_dvd hpd) (a : ZMod n), ha1, hb]
    have hj_p : J((a : ZMod n).val | p) = J((b : ZMod (n / p)).val | p') := by
      rw [← jacobiSym_castHom_eq hpd (a : ZMod n), ha2, hc]
    have hj_p' : J((a : ZMod n).val | p') = J((b : ZMod (n / p)).val | p') := by
      have : NeZero (n / p) := ⟨hdiv_pos.ne'⟩
      have hcomp : ZMod.castHom hp'd (ZMod p') =
          RingHom.comp (ZMod.castHom hp'_dvd (ZMod p'))
            (ZMod.castHom (Nat.div_dvd_of_dvd hpd) (ZMod (n / p))) := Subsingleton.elim _ _
      rw [← jacobiSym_castHom_eq hp'd (a : ZMod n), hcomp, RingHom.comp_apply, ha1,
        jacobiSym_castHom_eq hp'_dvd (b : ZMod (n / p))]
    rw [jacobiSym_mul_of_eq hmul hdiv_pos.ne' hp.ne_zero, hj_n', one_mul, hj_p, hj_p']

/-- Lemma `\label{u2l}`: when `n` is odd, `p' ∣ n` is prime and coprime to `n / p'`, we have
`U(p') ⊆ f(L(n; p'))` where `f : ZMod n →+* ZMod p'`. -/
theorem u2l {n p' : ℕ} (hn : Odd n) (hp' : p'.Prime) (hp'd : p' ∣ n) (hcop : p'.Coprime (n / p')) :
    ZMod.unitPowSet p' 1 ⊆ ZMod.castHom hp'd (ZMod p') '' jacobiAltKernel n p' := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hmul : (n / p') * p' = n := Nat.div_mul_cancel hp'd
  have hdiv_pos : 0 < n / p' := Nat.div_pos (Nat.le_of_dvd hn.pos hp'd) hp'.pos
  intro x hx
  rcases ZMod.unitPowSet_one_exponent p' ▸ hx with ⟨b, rfl⟩
  obtain ⟨a, ha1, ha2⟩ := exists_unit_crt hmul hcop.symm (Nat.div_dvd_of_dvd hp'd) hp'd 1 b
  refine ⟨(a : ZMod n), (coe_mem_jacobiAltKernel_iff a).mpr ?_, ha2⟩
  have hj_n' : J((a : ZMod n).val | n / p') = 1 := by
    rw [← jacobiSym_castHom_eq (Nat.div_dvd_of_dvd hp'd) (a : ZMod n), ha1]
    rcases eq_or_ne (n / p') 1 with h1 | hne1
    · rw [h1, jacobiSym.one_right]
    · have : NeZero (n / p') := ⟨hdiv_pos.ne'⟩
      rw [Units.val_one, ZMod.val_one'' hne1, Nat.cast_one, jacobiSym.one_left]
  rw [jacobiSym_mul_of_eq hmul hdiv_pos.ne' hp'.ne_zero, hj_n', one_mul]

/-- Observation `\label{obs3}`: CRT gluing of weighted zero-sum certificates for `n = m₁ * m₂`
with `m₁.Coprime m₂`. -/
theorem obs3 {n m₁ m₂ : ℕ} (hmul : m₁ * m₂ = n) (hcop : m₁.Coprime m₂)
    (h₁ : m₁ ∣ n) (h₂ : m₂ ∣ n)
    {A : Set (ZMod n)} {A₁ : Set (ZMod m₁)} {A₂ : Set (ZMod m₂)}
    (hcrt : ∀ a₁ ∈ A₁, ∀ a₂ ∈ A₂, ∃ a ∈ A,
      ZMod.castHom h₁ (ZMod m₁) a = a₁ ∧ ZMod.castHom h₂ (ZMod m₂) a = a₂)
    {S : List (ZMod n)}
    (hS₁ : (S.map (ZMod.castHom h₁ (ZMod m₁))).IsWeightedZeroSum A₁)
    (hS₂ : (S.map (ZMod.castHom h₂ (ZMod m₂))).IsWeightedZeroSum A₂) :
    S.IsWeightedZeroSum A := by
  classical
  rcases hS₁ with ⟨w₁, hw₁, hsum₁⟩
  rcases hS₂ with ⟨w₂, hw₂, hsum₂⟩
  have hlen₁ : (S.map (ZMod.castHom h₁ (ZMod m₁))).length = S.length := List.length_map _
  have hlen₂ : (S.map (ZMod.castHom h₂ (ZMod m₂))).length = S.length := List.length_map _
  have hex : ∀ i : Fin S.length, ∃ a ∈ A,
      ZMod.castHom h₁ (ZMod m₁) a = w₁ (i.cast hlen₁.symm) ∧
      ZMod.castHom h₂ (ZMod m₂) a = w₂ (i.cast hlen₂.symm) := fun i ↦
    hcrt _ (hw₁ _) _ (hw₂ _)
  choose a ha hcast₁ hcast₂ using hex
  refine ⟨a, ha, ?_⟩
  let e : ZMod n ≃+* ZMod m₁ × ZMod m₂ :=
    (ZMod.ringEquivCongr hmul.symm).trans (ZMod.chineseRemainder hcop)
  have hfst : RingHom.comp (RingHom.fst (ZMod m₁) (ZMod m₂)) e.toRingHom =
      ZMod.castHom h₁ (ZMod m₁) := Subsingleton.elim _ _
  have hsnd : RingHom.comp (RingHom.snd (ZMod m₁) (ZMod m₂)) e.toRingHom =
      ZMod.castHom h₂ (ZMod m₂) := Subsingleton.elim _ _
  apply e.injective
  rw [map_zero, Prod.ext_iff]
  constructor
  · change RingHom.comp (RingHom.fst (ZMod m₁) (ZMod m₂)) e.toRingHom _ = 0
    rw [hfst, map_sum]
    calc
      ∑ i : Fin S.length, ZMod.castHom h₁ (ZMod m₁) (a i • S[i])
          = ∑ i : Fin S.length, w₁ (i.cast hlen₁.symm) •
              (S.map (ZMod.castHom h₁ (ZMod m₁)))[i.1] := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_eq_mul, map_mul, hcast₁ i, smul_eq_mul, List.getElem_map, Fin.getElem_fin]
      _ = ∑ j : Fin (S.map (ZMod.castHom h₁ (ZMod m₁))).length,
            w₁ j • (S.map (ZMod.castHom h₁ (ZMod m₁)))[j] :=
          Fintype.sum_equiv (finCongr hlen₁.symm) _ _ fun j ↦ by simp
      _ = 0 := hsum₁
  · change RingHom.comp (RingHom.snd (ZMod m₁) (ZMod m₂)) e.toRingHom _ = 0
    rw [hsnd, map_sum]
    calc
      ∑ i : Fin S.length, ZMod.castHom h₂ (ZMod m₂) (a i • S[i])
          = ∑ i : Fin S.length, w₂ (i.cast hlen₂.symm) •
              (S.map (ZMod.castHom h₂ (ZMod m₂)))[i.1] := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_eq_mul, map_mul, hcast₂ i, smul_eq_mul, List.getElem_map, Fin.getElem_fin]
      _ = ∑ j : Fin (S.map (ZMod.castHom h₂ (ZMod m₂))).length,
            w₂ j • (S.map (ZMod.castHom h₂ (ZMod m₂)))[j] :=
          Fintype.sum_equiv (finCongr hlen₂.symm) _ _ fun j ↦ by simp
      _ = 0 := hsum₂

/-- CRT subgroup inclusion `S(n') × U(p') ⊆ ψ(L(n; p'))` when `n = n' * p'` and `n'.Coprime p'`. -/
theorem crt_jacobiAltKernel {n n' p' : ℕ} (hn : Odd n) (hp' : p'.Prime) (hmul : n' * p' = n)
    (hcop : n'.Coprime p') (hn'd : n' ∣ n) (hp'd : p' ∣ n)
    {b : ZMod n'} {c : ZMod p'} (hb : b ∈ jacobiKernel n') (hc : c ∈ ZMod.unitPowSet p' 1) :
    ∃ a ∈ jacobiAltKernel n p',
      ZMod.castHom hn'd (ZMod n') a = b ∧ ZMod.castHom hp'd (ZMod p') a = c := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  rcases mem_jacobiKernel_iff.mp hb with ⟨ub, rfl, hjb⟩
  rcases ZMod.unitPowSet_one_exponent p' ▸ hc with ⟨uc, rfl⟩
  have hn'_pos : 0 < n' := Nat.pos_of_ne_zero fun h ↦ by
    subst h; rw [zero_mul] at hmul; subst hmul; exact absurd hn (by decide)
  obtain ⟨ua, ha1, ha2⟩ := exists_unit_crt hmul hcop hn'd hp'd ub uc
  refine ⟨(ua : ZMod n), (coe_mem_jacobiAltKernel_iff ua).mpr ?_, ha1, ha2⟩
  rw [jacobiSym_mul_of_eq hmul hn'_pos.ne' hp'.ne_zero,
    ← jacobiSym_castHom_eq hn'd (ua : ZMod n), ha1, hjb, one_mul]

/-- Lemma `\label{gl'}`: for odd squarefree `n` and prime `p' ∈ n.primeFactors`, letting
`n' = n / p'` and `ψ : ZMod n ≃+* ZMod n' × ZMod p'` be the CRT isomorphism, we have
`S(n') × U(p') ⊆ ψ(L(n; p'))`. -/
theorem gl' {n p' : ℕ} (hn : Odd n) (hsq : Squarefree n) (hp' : p' ∈ n.primeFactors) :
    let n' := n / p'
    let hmul : n' * p' = n := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp')
    let hcop : n'.Coprime p' := Nat.coprime_of_squarefree_mul (hmul.symm ▸ hsq)
    let ψ : ZMod n ≃+* ZMod n' × ZMod p' :=
      (ZMod.ringEquivCongr hmul.symm).trans (ZMod.chineseRemainder hcop)
    ∀ b ∈ jacobiKernel n', ∀ c ∈ ZMod.unitPowSet p' 1,
      ∃ a ∈ jacobiAltKernel n p', ψ a = (b, c) := by
  intro n' hmul hcop ψ b hb c hc
  have hp'_prime : p'.Prime := Nat.prime_of_mem_primeFactors hp'
  have hp'd : p' ∣ n := Nat.dvd_of_mem_primeFactors hp'
  have hn'd : n' ∣ n := Nat.div_dvd_of_dvd hp'd
  obtain ⟨a, ha, ha1, ha2⟩ := crt_jacobiAltKernel hn hp'_prime hmul hcop hn'd hp'd hb hc
  refine ⟨a, ha, Prod.ext ?_ ?_⟩
  · have hfst : RingHom.comp (RingHom.fst (ZMod n') (ZMod p')) ψ.toRingHom =
        ZMod.castHom hn'd (ZMod n') := Subsingleton.elim _ _
    exact (RingHom.congr_fun hfst a).trans ha1
  · have hsnd : RingHom.comp (RingHom.snd (ZMod n') (ZMod p')) ψ.toRingHom =
        ZMod.castHom hp'd (ZMod p') := Subsingleton.elim _ _
    exact (RingHom.congr_fun hsnd a).trans ha2

end Papers.arxiv_2111_14477

end

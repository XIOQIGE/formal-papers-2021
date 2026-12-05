module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad El-Hindi, Therrar Kadri, "On The
   Generalized Multiplicative Euler Phi Function", arXiv:2111.13474,
   https://arxiv.org/abs/2111.13474. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_13474.Defs
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.RingTheory.ZMod.UnitsTwoPow

/-!
# Structure of Iterated Unit Groups and Explicit Formula for $\varphi^k(n)$

This module establishes the prime-power structural decomposition of the $k$-th iterated group of
units $U^k(\mathbb{Z}/n\mathbb{Z})$, the cyclicity classification for $U^2(\mathbb{Z}/n\mathbb{Z})$,
the multiplicativity and closed-form prime-power evaluation of $\varphi^k(n)$, and concrete
counterexamples documenting the errata in Theorem 1 ($p = 2, 2k < \alpha$) and Examples 2 and 5
($n = 1080000$) under standard Lean axioms.

## Main declarations

- `iteratedUnits_zmod_two_pow_subsingleton_of_lt`, `iteratedUnits_zmod_two_pow_equiv_punit`,
  `iteratedUnits_zmod_two_pow_equiv_two_of_eq`, `iteratedUnits_zmod_two_pow_equiv_prod_of_lt`:
  structural classification of $U^k(\mathbb{Z}/2^\alpha\mathbb{Z})$ (`\label{thm}`).
- `not_isCyclic_iteratedUnits_one_eight`, `not_isCyclic_iteratedUnits_two_thirtyTwo`,
  `isEmpty_iteratedUnits_two_thirtyTwo_mulEquiv_zmod_four`: counterexamples to cyclicity of
  $U^k(\mathbb{Z}/2^\alpha\mathbb{Z})$ when $2k < \alpha$.
- `iteratedUnits_zmod_odd_prime_succ`, `iteratedUnits_zmod_odd_prime_pow_succ`,
  `iteratedUnits_zmod_odd_prime_pow_of_lt`, `iteratedUnits_zmod_odd_prime_pow_of_eq`,
  `iteratedUnits_zmod_odd_prime_pow_of_gt`: decompositions of $U^k(\mathbb{Z}/p^\alpha\mathbb{Z})$
  for odd primes $p$ (`\label{thm}`).
- `isCyclic_iteratedUnits_two_iff`: cyclicity criterion for $U^2(\mathbb{Z}/n\mathbb{Z})$
  (`\label{cycliccase}`).
- `genTotient_mul`, `isMultiplicative_genTotientArith`, `genTotient_eq_prod_primeFactors`,
  `genTotient_prime_succ`, `genTotient_odd_prime`, `genTotient_two_pow`,
  `genTotient_odd_prime_pow_of_lt`, `genTotient_odd_prime_pow_of_ge`: multiplicativity and explicit
  formulas for $\varphi^k(n)$, plus $k = 2, 3$ specializations.
- `iteratedUnits_three_1080000_equiv`, `genTotient_three_1080000`,
  `genTotient_three_1080000_ne_320`, `genTotient_two_7000`, `iterTotient_two_7000`,
  `genTotient_two_7000_ne_iterTotient_two_7000`: worked examples.

## Source correspondence

- `main.tex` (`arXiv:2111.13474`):
  - Section 2 (`\label{thm}`, `main.tex:154-180`): `iteratedUnits_zmod_two_pow_*`,
    `iteratedUnits_zmod_odd_prime_*`.
  - Section 2 Example 2 (`\label{example}`, `main.tex:182-203`) and Section 3 Example 5
    (`main.tex:243-252`): `iteratedUnits_three_1080000_equiv`, `genTotient_three_1080000`.
  - Section 2 (`\label{cycliccase}`, `main.tex:207-219`): `isCyclic_iteratedUnits_two_iff`.
  - Section 3 (`\label{phk}`, Proposition, `\label{phi}`, `main.tex:254-464`): `genTotient_mul`,
    `isMultiplicative_genTotientArith`, `genTotient_odd_prime`, `genTotient_two_pow`,
    `genTotient_odd_prime_pow_of_lt`, `genTotient_odd_prime_pow_of_ge`, and $k = 2, 3$ forms.
  - Section 3--4 (`main.tex:455-476`): `genTotient_two_7000`, `iterTotient_two_7000`.
-/

public section

namespace Papers.arxiv_2111_13474

open scoped BigOperators

section Helpers

private def mulEquivOfSubsingletonLeft (M N : Type*) [CommGroup M] [CommGroup N]
    [Subsingleton M] : M × N ≃* N where
  toFun := Prod.snd; invFun y := (1, y)
  left_inv x := Prod.ext (Subsingleton.elim 1 x.1) rfl; right_inv _ := rfl; map_mul' _ _ := rfl

private def mulEquivOfSubsingletonRight (M N : Type*) [CommGroup M] [CommGroup N]
    [Subsingleton N] : M × N ≃* M where
  toFun := Prod.fst; invFun x := (x, 1)
  left_inv x := Prod.ext rfl (Subsingleton.elim 1 x.2); right_inv _ := rfl; map_mul' _ _ := rfl

private def mulEquivProdAssoc (M N P : Type*) [CommGroup M] [CommGroup N] [CommGroup P] :
    M × (N × P) ≃* (M × N) × P where
  toFun x := ((x.1, x.2.1), x.2.2); invFun y := (y.1.1, (y.1.2, y.2))
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl

private noncomputable def iteratedUnitsCast {a b : ℕ} (h : a = b) (R : Type*)
    [CommRing R] [Finite R] : iteratedUnits a R ≃* iteratedUnits b R :=
  h ▸ MulEquiv.refl _

private noncomputable def piFinSuccIteratedUnits (k n : ℕ) (R : Type*)
    [CommRing R] [Finite R] :
    (∀ i : Fin (n + 1), iteratedUnits (k + 1 - i.1) R) ≃*
      iteratedUnits (k + 1) R × (∀ j : Fin n, iteratedUnits (k - j.1) R) :=
  let eR : (∀ j : Fin n, iteratedUnits (k + 1 - j.succ.1) R) ≃*
      (∀ j : Fin n, iteratedUnits (k - j.1) R) :=
    MulEquiv.piCongrRight fun j ↦ iteratedUnitsCast (Nat.succ_sub_succ_eq_sub k j.1) R
  { toFun := fun f ↦ (f 0, eR (fun j ↦ f j.succ))
    invFun := fun p i ↦ Fin.cases p.1 (eR.symm p.2) i
    left_inv := fun f ↦ funext fun i ↦ by
      cases i using Fin.cases with | zero => rfl | succ j => simp
    right_inv := fun p ↦ Prod.ext rfl
      (by change eR (eR.symm p.2) = p.2; exact eR.apply_symm_apply p.2)
    map_mul' := fun _ _ ↦ Prod.ext rfl (map_mul eR _ _) }

private noncomputable def piFinOneIteratedUnits (k : ℕ) (R : Type*)
    [CommRing R] [Finite R] :
    (∀ i : Fin 1, iteratedUnits (k - i.1) R) ≃* iteratedUnits k R where
  toFun f := f 0
  invFun x i := iteratedUnitsCast (by simp [Subsingleton.elim i 0]) R x
  left_inv f := funext fun i ↦ by obtain rfl := Subsingleton.elim i 0; simp [iteratedUnitsCast]
  right_inv x := by simp [iteratedUnitsCast]
  map_mul' _ _ := rfl

private lemma subsingleton_of_natCard_eq_one {α : Type*} (h : Nat.card α = 1) : Subsingleton α :=
  (Nat.card_eq_one_iff_unique.mp h).1

private lemma natCard_iteratedUnits_zmod (k n : ℕ) [NeZero n] :
    Nat.card (iteratedUnits k (ZMod n)) = genTotient k n :=
  (genTotient_eq_natCard k n).symm

private lemma isCyclic_iteratedUnits_zmod_congr {a b : ℕ} [NeZero a] [NeZero b]
    (h : a = b) (k : ℕ) :
    IsCyclic (iteratedUnits k (ZMod a)) ↔ IsCyclic (iteratedUnits k (ZMod b)) :=
  (iteratedUnits_congr (ZMod.ringEquivCongr h) k).some.isCyclic

end Helpers

section TwoPowStructure

private lemma subsingleton_iteratedUnits_zmod_two {k : ℕ} (hk : 1 ≤ k) :
    Subsingleton (iteratedUnits k (ZMod 2)) := by
  have h2u : Subsingleton (ZMod 2)ˣ := subsingleton_of_natCard_eq_one <| by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_two]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  cases m with
  | zero => exact (iteratedUnitsOneEquiv (ZMod 2)).injective.subsingleton
  | succ m =>
      have : Subsingleton (canonicalRing (ZMod 2)ˣ) := subsingleton_canonicalRing_of_subsingleton _
      have : Subsingleton (ULift.{0} (canonicalRing (ZMod 2)ˣ)) := ULift.down_injective.subsingleton
      have : Subsingleton (iteratedUnits (m + 1) (ULift.{0} (canonicalRing (ZMod 2)ˣ))) :=
        subsingleton_iteratedUnits_of_subsingleton (m + 1)
      exact (iteratedUnitsSuccTwoEquiv m (ZMod 2)).injective.subsingleton

private lemma iteratedUnits_zmod_two_pow_step {k : ℕ} (hk : 1 ≤ k) (e : ℕ) :
    Nonempty (iteratedUnits (k + 1) (ZMod (2 ^ (e + 2))) ≃*
      iteratedUnits k (ZMod (2 ^ e))) := by
  have : NeZero (2 ^ (e + 2)) := ⟨pow_ne_zero _ two_ne_zero⟩
  have : NeZero (2 ^ e) := ⟨pow_ne_zero _ two_ne_zero⟩
  obtain ⟨e1⟩ := iteratedUnits_succ_equiv_zmod_prod (TauCeti.ZMod.unitsTwoPowEquiv e) k
  have : Subsingleton (iteratedUnits k (ZMod 2)) := subsingleton_iteratedUnits_zmod_two hk
  exact ⟨e1.trans (mulEquivOfSubsingletonLeft _ _)⟩

/-- For $k \ge 1$ and $\alpha < 2k$, $U^k(\mathbb{Z}/2^\alpha\mathbb{Z})$ is trivial. -/
theorem iteratedUnits_zmod_two_pow_subsingleton_of_lt {k α : ℕ} (hk : 1 ≤ k)
    (hα : α < 2 * k) : Subsingleton (iteratedUnits k (ZMod (2 ^ α))) := by
  induction k generalizing α with
  | zero => omega
  | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · interval_cases α
        · simpa using subsingleton_iteratedUnits_of_subsingleton (R := ZMod 1) 1
        · simpa using subsingleton_iteratedUnits_zmod_two hk
      · have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0)
        rcases α with _ | _ | e
        · simpa using subsingleton_iteratedUnits_of_subsingleton (R := ZMod 1) (k + 1)
        · simpa using subsingleton_iteratedUnits_zmod_two hk
        · obtain ⟨es⟩ := iteratedUnits_zmod_two_pow_step hk1 e
          have : Subsingleton (iteratedUnits k (ZMod (2 ^ e))) := ih hk1 (by omega)
          exact es.injective.subsingleton

/-- For $k \ge 1$ and $\alpha < 2k$, $U^k(\mathbb{Z}/2^\alpha\mathbb{Z})$ is isomorphic to
`PUnit`. -/
theorem iteratedUnits_zmod_two_pow_equiv_punit {k α : ℕ} (hk : 1 ≤ k) (hα : α < 2 * k) :
    Nonempty (iteratedUnits k (ZMod (2 ^ α)) ≃* PUnit) := by
  have : Subsingleton (iteratedUnits k (ZMod (2 ^ α))) :=
    iteratedUnits_zmod_two_pow_subsingleton_of_lt hk hα
  exact ⟨{ toFun := fun _ ↦ PUnit.unit, invFun := fun _ ↦ 1
           left_inv := fun x ↦ Subsingleton.elim 1 x
           right_inv := fun x ↦ Subsingleton.elim PUnit.unit x, map_mul' := fun _ _ ↦ rfl }⟩

/-- For $k \ge 1$ and $\alpha = 2k$, $U^k(\mathbb{Z}/2^\alpha\mathbb{Z}) \simeq^*
\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$. -/
theorem iteratedUnits_zmod_two_pow_equiv_two_of_eq {k α : ℕ} (hk : 1 ≤ k) (hα : α = 2 * k) :
    Nonempty (iteratedUnits k (ZMod (2 ^ α)) ≃* Multiplicative (ZMod 2)) := by
  subst hα
  induction k with
  | zero => omega
  | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · have e0 := TauCeti.ZMod.unitsTwoPowEquiv 0
        have : Subsingleton (Multiplicative (ZMod 1)) := inferInstance
        exact ⟨(iteratedUnitsOneEquiv _).trans <| e0.trans <|
          (MulEquiv.prodMultiplicative (ZMod 2) (ZMod 1)).trans (mulEquivOfSubsingletonRight _ _)⟩
      · have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0)
        exact ⟨(iteratedUnits_zmod_two_pow_step hk1 (2 * k)).some.trans (ih hk1).some⟩

/-- For $k \ge 1$ and $2k < \alpha$, $U^k(\mathbb{Z}/2^\alpha\mathbb{Z}) \simeq^*
\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2^{\alpha - 2k}\mathbb{Z})$. -/
theorem iteratedUnits_zmod_two_pow_equiv_prod_of_lt {k α : ℕ} (hk : 1 ≤ k) (hα : 2 * k < α) :
    Nonempty (iteratedUnits k (ZMod (2 ^ α)) ≃*
      Multiplicative (ZMod 2 × ZMod (2 ^ (α - 2 * k)))) := by
  induction k generalizing α with
  | zero => omega
  | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · obtain ⟨e, rfl⟩ : ∃ e, α = e + 2 := ⟨α - 2, by omega⟩
        simpa using ⟨(iteratedUnitsOneEquiv _).trans (TauCeti.ZMod.unitsTwoPowEquiv e)⟩
      · have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0)
        obtain ⟨e, rfl⟩ : ∃ e, α = e + 2 := ⟨α - 2, by omega⟩
        exact ⟨(iteratedUnits_zmod_two_pow_step hk1 e).some.trans
          ((by omega : e - 2 * k = e + 2 - 2 * (k + 1)) ▸ (ih (α := e) hk1 (by omega)).some)⟩

private lemma not_isCyclic_iteratedUnits_two_pow_of_lt {k α : ℕ} (hk : 1 ≤ k) (hα : 2 * k < α) :
    ¬ IsCyclic (iteratedUnits k (ZMod (2 ^ α))) := by
  intro hcyc
  obtain ⟨e⟩ := iteratedUnits_zmod_two_pow_equiv_prod_of_lt hk hα
  have hcop := (Group.isCyclic_prod_iff.mp
    ((e.trans (MulEquiv.prodMultiplicative (ZMod 2) _)).isCyclic.mp hcyc)).2.2
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod, Nat.card_zmod] at hcop
  have hdvd : 2 ∣ Nat.gcd 2 (2 ^ (α - 2 * k)) := Nat.dvd_gcd dvd_rfl (dvd_pow_self 2 (by omega))
  rw [hcop.gcd_eq_one] at hdvd; omega

/-- Counterexample at $k = 1, \alpha = 3$: $U^1(\mathbb{Z}/8\mathbb{Z})$ is not cyclic. -/
theorem not_isCyclic_iteratedUnits_one_eight : ¬ IsCyclic (iteratedUnits 1 (ZMod (2 ^ 3))) :=
  not_isCyclic_iteratedUnits_two_pow_of_lt le_rfl (by decide)

/-- Counterexample at $k = 2, \alpha = 5$: $U^2(\mathbb{Z}/32\mathbb{Z})$ is not cyclic. -/
theorem not_isCyclic_iteratedUnits_two_thirtyTwo : ¬ IsCyclic (iteratedUnits 2 (ZMod (2 ^ 5))) :=
  not_isCyclic_iteratedUnits_two_pow_of_lt (by decide) (by decide)

/-- Non-isomorphism witness at $k = 2, \alpha = 5$: $U^2(\mathbb{Z}/32\mathbb{Z}) \not\simeq^*
\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$. -/
theorem isEmpty_iteratedUnits_two_thirtyTwo_mulEquiv_zmod_four :
    IsEmpty (iteratedUnits 2 (ZMod (2 ^ 5)) ≃* Multiplicative (ZMod (2 ^ (5 - 2 * 2 + 1)))) :=
  ⟨fun e ↦ not_isCyclic_iteratedUnits_two_thirtyTwo
    (e.isCyclic.mpr (isCyclic_multiplicative_iff.mpr inferInstance))⟩

end TwoPowStructure

section OddPrimePowStructure

/-- For any prime $p$ and $k \in \mathbb{N}$, $U^{k+1}(\mathbb{Z}/p\mathbb{Z}) \simeq^*
U^k(\mathbb{Z}/(p-1)\mathbb{Z})$. -/
theorem iteratedUnits_zmod_odd_prime_succ {p : ℕ} (hp : p.Prime) (k : ℕ) :
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero (p - 1) := ⟨by have := hp.one_lt; omega⟩
    Nonempty (iteratedUnits (k + 1) (ZMod p) ≃* iteratedUnits k (ZMod (p - 1))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p - 1) := ⟨by have := hp.one_lt; omega⟩
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have e : (ZMod p)ˣ ≃* Multiplicative (ZMod (p - 1)) :=
    (zmodCyclicMulEquiv (ZMod.isCyclic_units_prime hp)).symm.trans
      (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hcard).toAddEquiv)
  exact iteratedUnits_succ_equiv_zmod e k

private lemma iteratedUnits_zmod_odd_prime_pow_succ_aux {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    {α : ℕ} (hα : 1 ≤ α) (k : ℕ) [NeZero (p ^ α)] [NeZero p] [NeZero (p ^ (α - 1))] :
    Nonempty (iteratedUnits (k + 1) (ZMod (p ^ α)) ≃*
      iteratedUnits (k + 1) (ZMod p) × iteratedUnits k (ZMod (p ^ (α - 1)))) := by
  have hp2 : p ≠ 2 := by rintro rfl; exact (by decide : ¬ Odd 2) hp_odd
  have : NeZero (p - 1) := ⟨by have := hp.one_lt; omega⟩
  have hcard : Nat.card (ZMod (p ^ α))ˣ = (p - 1) * p ^ (α - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp hα, mul_comm]
  have hcop : (p - 1).Coprime (p ^ (α - 1)) :=
    (((Nat.coprime_self_sub_right hp.pos).mpr (by simp)).pow_left (α - 1)).symm
  have eUnits : (ZMod (p ^ α))ˣ ≃* Multiplicative (ZMod (p - 1) × ZMod (p ^ (α - 1))) :=
    (zmodCyclicMulEquiv (ZMod.isCyclic_units_of_prime_pow p hp hp2 α)).symm.trans <|
      AddEquiv.toMultiplicative <|
        (ZMod.ringEquivCongr hcard).toAddEquiv.trans (ZMod.chineseRemainder hcop).toAddEquiv
  obtain ⟨e1⟩ := iteratedUnits_succ_equiv_zmod_prod eUnits k
  obtain ⟨ep⟩ := iteratedUnits_zmod_odd_prime_succ hp k
  exact ⟨e1.trans (MulEquiv.prodCongr ep.symm (MulEquiv.refl _))⟩

/-- Recursion for odd prime powers: for an odd prime $p$, $\alpha \ge 1$, and $k \ge 1$,
$U^{k+1}(\mathbb{Z}/p^\alpha\mathbb{Z}) \simeq^*
U^{k+1}(\mathbb{Z}/p\mathbb{Z}) \times U^k(\mathbb{Z}/p^{\alpha-1}\mathbb{Z})$. -/
theorem iteratedUnits_zmod_odd_prime_pow_succ {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    {α k : ℕ} (hα : 1 ≤ α) (hk : 1 ≤ k) :
    have : NeZero (p ^ α) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero (p ^ (α - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    Nonempty (iteratedUnits (k + 1) (ZMod (p ^ α)) ≃*
      iteratedUnits (k + 1) (ZMod p) × iteratedUnits k (ZMod (p ^ (α - 1)))) := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (α - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact iteratedUnits_zmod_odd_prime_pow_succ_aux hp hp_odd hα (m + 1)

private lemma iteratedUnits_zmod_odd_prime_pow_of_le {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    ∀ {α k : ℕ}, 1 ≤ α → α ≤ k →
      have : NeZero (p ^ α) := ⟨pow_ne_zero _ hp.ne_zero⟩
      have : NeZero p := ⟨hp.ne_zero⟩
      Nonempty (iteratedUnits k (ZMod (p ^ α)) ≃*
        ∀ i : Fin α, iteratedUnits (k - i.1) (ZMod p))
  | 0, _, hα, _ => absurd hα (by omega)
  | 1, k, _, _ => by
      have : NeZero (p ^ 1) := ⟨pow_ne_zero _ hp.ne_zero⟩; have : NeZero p := ⟨hp.ne_zero⟩
      exact ⟨(iteratedUnits_congr (ZMod.ringEquivCongr (pow_one p)) k).some.trans
        (piFinOneIteratedUnits k (ZMod p)).symm⟩
  | α + 2, 0, _, hk => absurd hk (by omega)
  | α + 2, 1, _, hk => absurd hk (by omega)
  | α + 2, k + 2, _, hk => by
      have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero (p ^ (α + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
      have : NeZero (p ^ (α + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
      obtain ⟨eStep⟩ := iteratedUnits_zmod_odd_prime_pow_succ hp hp_odd
        (by omega : 1 ≤ α + 2) (by omega : 1 ≤ k + 1)
      obtain ⟨eIH⟩ := iteratedUnits_zmod_odd_prime_pow_of_le hp hp_odd
        (α := α + 1) (k := k + 1) (by omega) (by omega)
      exact ⟨eStep.trans <| (MulEquiv.prodCongr (MulEquiv.refl _) eIH).trans
        (piFinSuccIteratedUnits (k + 1) (α + 1) (ZMod p)).symm⟩

/-- Odd prime power case $\alpha < k$. -/
theorem iteratedUnits_zmod_odd_prime_pow_of_lt {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    {α k : ℕ} (hα : 1 ≤ α) (hk : α < k) :
    have : NeZero (p ^ α) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    Nonempty (iteratedUnits k (ZMod (p ^ α)) ≃* ∀ i : Fin α, iteratedUnits (k - i.1) (ZMod p)) :=
  iteratedUnits_zmod_odd_prime_pow_of_le hp hp_odd hα hk.le

/-- Odd prime power case $\alpha = k$. -/
theorem iteratedUnits_zmod_odd_prime_pow_of_eq {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    {k : ℕ} (hk : 1 ≤ k) :
    have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    Nonempty (iteratedUnits k (ZMod (p ^ k)) ≃* ∀ i : Fin k, iteratedUnits (k - i.1) (ZMod p)) :=
  iteratedUnits_zmod_odd_prime_pow_of_le hp hp_odd hk le_rfl

/-- Odd prime power case $k < \alpha$. -/
theorem iteratedUnits_zmod_odd_prime_pow_of_gt {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    ∀ {α k : ℕ}, 1 ≤ k → k < α →
      have : NeZero (p ^ α) := ⟨pow_ne_zero _ hp.ne_zero⟩
      have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero (p ^ (α - k)) := ⟨pow_ne_zero _ hp.ne_zero⟩
      Nonempty (iteratedUnits k (ZMod (p ^ α)) ≃*
        (∀ i : Fin k, iteratedUnits (k - i.1) (ZMod p)) ×
          Multiplicative (ZMod (p ^ (α - k))))
  | _, 0, hk, _ => absurd hk (by omega)
  | α, 1, _, hα => by
      have : NeZero (p ^ α) := ⟨pow_ne_zero _ hp.ne_zero⟩; have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero (p ^ (α - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
      obtain ⟨e1⟩ := iteratedUnits_zmod_odd_prime_pow_succ_aux hp hp_odd (by omega : 1 ≤ α) 0
      exact ⟨e1.trans (MulEquiv.prodCongr (piFinOneIteratedUnits 1 (ZMod p)).symm
        (iteratedUnitsZeroEquiv _))⟩
  | 0, k + 2, _, hα => absurd hα (by omega)
  | α + 1, k + 2, _, hα => by
      have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero (p ^ (α + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
      have : NeZero (p ^ α) := ⟨pow_ne_zero _ hp.ne_zero⟩
      have : NeZero (p ^ (α - (k + 1))) := ⟨pow_ne_zero _ hp.ne_zero⟩
      obtain ⟨eStep⟩ := iteratedUnits_zmod_odd_prime_pow_succ hp hp_odd
        (by omega : 1 ≤ α + 1) (by omega : 1 ≤ k + 1)
      obtain ⟨eIH⟩ := iteratedUnits_zmod_odd_prime_pow_of_gt hp hp_odd
        (α := α) (k := k + 1) (by omega) (by omega)
      have hsub : α - (k + 1) = α + 1 - (k + 2) := by omega
      exact ⟨eStep.trans <| (MulEquiv.prodCongr (MulEquiv.refl _) (hsub ▸ eIH)).trans <|
        (mulEquivProdAssoc _ _ _).trans (MulEquiv.prodCongr
          (piFinSuccIteratedUnits (k + 1) (k + 1) (ZMod p)).symm (MulEquiv.refl _))⟩

end OddPrimePowStructure

section GenTotientFormulas

/-- Multiplicativity of `genTotient k`. -/
theorem genTotient_mul (k : ℕ) {m n : ℕ} (h : m.Coprime n) :
    genTotient k (m * n) = genTotient k m * genTotient k n := by
  rcases eq_or_ne m 0 with rfl | hm; · simp
  rcases eq_or_ne n 0 with rfl | hn; · simp
  have : NeZero m := ⟨hm⟩; have : NeZero n := ⟨hn⟩; have : NeZero (m * n) := ⟨mul_ne_zero hm hn⟩
  obtain ⟨e⟩ := iteratedUnits_zmod_mul_equiv h k
  rw [genTotient_eq_natCard, genTotient_eq_natCard, genTotient_eq_natCard,
    Nat.card_congr e.toEquiv, Nat.card_prod]

/-- `genTotientArith k` is multiplicative. -/
theorem isMultiplicative_genTotientArith (k : ℕ) : (genTotientArith k).IsMultiplicative :=
  ⟨by simp [genTotientArith_apply], fun h ↦ by simp [genTotientArith_apply, genTotient_mul k h]⟩

/-- Prime-power product decomposition of `genTotient k n` for `n ≠ 0`. -/
theorem genTotient_eq_prod_primeFactors (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    genTotient k n = ∏ p ∈ n.primeFactors, genTotient k (p ^ n.factorization p) := by
  rw [← genTotientArith_apply k n,
    (isMultiplicative_genTotientArith k).multiplicative_factorization (genTotientArith k) hn,
    Finsupp.prod, Nat.support_factorization]
  simp

/-- Prime step reduction: for any prime `p` and `k ≥ 1`,
`genTotient k p = genTotient (k - 1) (p - 1)`. -/
theorem genTotient_prime_succ {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) :
    genTotient k p = genTotient (k - 1) (p - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have : NeZero p := ⟨hp.ne_zero⟩; have : NeZero (p - 1) := ⟨by have := hp.one_lt; omega⟩
  rw [genTotient_eq_natCard, genTotient_eq_natCard, Nat.add_sub_cancel,
    Nat.card_congr (iteratedUnits_zmod_odd_prime_succ hp m).some.toEquiv]

/-- Odd prime step reduction for `genTotient`. -/
theorem genTotient_odd_prime {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) {k : ℕ} (hk : 1 ≤ k) :
    genTotient k p = genTotient (k - 1) (p - 1) := by
  have hp2 : p ≠ 2 := by rintro rfl; exact (by decide : ¬ Odd 2) hp_odd
  have : NeZero p := ⟨hp.ne_zero⟩; have : NeZero (p - 1) := ⟨by have := hp.one_lt; omega⟩
  have hcyc : IsCyclic (ZMod p)ˣ := (Units.mapEquiv
    (ZMod.ringEquivCongr (pow_one p)).toMulEquiv).isCyclic.mp
    (ZMod.isCyclic_units_of_prime_pow p hp hp2 1)
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have e : (ZMod p)ˣ ≃* Multiplicative (ZMod (p - 1)) :=
    (zmodCyclicMulEquiv hcyc).symm.trans
      (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hcard).toAddEquiv)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [genTotient_eq_natCard, genTotient_eq_natCard, Nat.add_sub_cancel,
    Nat.card_congr (iteratedUnits_succ_equiv_zmod e m).some.toEquiv]

/-- Explicit formula for `genTotient k (2 ^ α)` when `k ≥ 1`. -/
theorem genTotient_two_pow {k : ℕ} (hk : 1 ≤ k) (α : ℕ) :
    genTotient k (2 ^ α) = if α < 2 * k then 1 else 2 ^ (α - 2 * k + 1) := by
  have : NeZero (2 ^ α) := ⟨pow_ne_zero _ two_ne_zero⟩
  rcases lt_trichotomy α (2 * k) with hlt | heq | hgt
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), genTotient_eq_natCard]
    have : Subsingleton (iteratedUnits k (ZMod (2 ^ α))) :=
      iteratedUnits_zmod_two_pow_subsingleton_of_lt hk hlt
    exact Nat.card_unique
  · subst heq
    obtain ⟨e⟩ := iteratedUnits_zmod_two_pow_equiv_two_of_eq hk rfl
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)), Nat.sub_self, zero_add, pow_one,
      genTotient_eq_natCard, Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), genTotient_eq_natCard]
    obtain ⟨e⟩ := iteratedUnits_zmod_two_pow_equiv_prod_of_lt hk hgt
    rw [Nat.card_congr (e.trans (MulEquiv.prodMultiplicative (ZMod 2) _)).toEquiv, Nat.card_prod,
      Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod, Nat.card_zmod, pow_succ']

private lemma prod_fin_sub_eq_Icc (f : ℕ → ℕ) {n k : ℕ} (hn : n ≤ k) (hk : 1 ≤ k) :
    ∏ j : Fin n, f (k - (j.1 + 1)) = ∏ i ∈ Finset.Icc (k - n) (k - 1), f i := by
  refine Finset.prod_bij (fun j _ ↦ k - (j.1 + 1)) ?_ ?_ ?_ ?_
  · intro j _; have := j.isLt; simp only [Finset.mem_Icc]; omega
  · intro a _ b _ hab; have := a.isLt; have := b.isLt; ext; omega
  · intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    refine ⟨⟨k - 1 - i, by omega⟩, Finset.mem_univ _, ?_⟩; dsimp; omega
  · intro _ _; rfl

/-- Explicit formula for `genTotient k (p ^ α)` when `p` is an odd prime and `1 ≤ α < k`. -/
theorem genTotient_odd_prime_pow_of_lt {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    {α k : ℕ} (hα : 1 ≤ α) (hk : α < k) :
    genTotient k (p ^ α) =
      genTotient (k - 1) (p - 1) * ∏ i ∈ Finset.Icc (k - α + 1) (k - 1), genTotient i p := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero _ hp.ne_zero⟩; have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨e⟩ := iteratedUnits_zmod_odd_prime_pow_of_lt hp hp_odd hα hk
  rw [genTotient_eq_natCard, Nat.card_congr e.toEquiv, Nat.card_pi]
  simp_rw [natCard_iteratedUnits_zmod]
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hα
  rw [Fin.prod_univ_succ]; simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ]
  rw [genTotient_odd_prime hp hp_odd (by omega),
    prod_fin_sub_eq_Icc (fun i ↦ genTotient i p) (by omega) (by omega),
    show k - a = k - (a + 1) + 1 by omega]

/-- Explicit formula for `genTotient k (p ^ α)` when `p` is an odd prime and `1 ≤ k ≤ α`. -/
theorem genTotient_odd_prime_pow_of_ge {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    {α k : ℕ} (hk : 1 ≤ k) (hκα : k ≤ α) :
    genTotient k (p ^ α) =
      genTotient (k - 1) (p - 1) * p ^ (α - k) * ∏ i ∈ Finset.Icc 1 (k - 1), genTotient i p := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero _ hp.ne_zero⟩; have : NeZero p := ⟨hp.ne_zero⟩
  have hprod : genTotient k (p ^ α) = (∏ i : Fin k, genTotient (k - i.1) p) * p ^ (α - k) := by
    rcases eq_or_lt_of_le hκα with rfl | hlt
    · obtain ⟨e⟩ := iteratedUnits_zmod_odd_prime_pow_of_eq hp hp_odd hk
      rw [genTotient_eq_natCard, Nat.card_congr e.toEquiv, Nat.card_pi, Nat.sub_self, pow_zero,
        mul_one]; simp_rw [natCard_iteratedUnits_zmod]
    · have : NeZero (p ^ (α - k)) := ⟨pow_ne_zero _ hp.ne_zero⟩
      obtain ⟨e⟩ := iteratedUnits_zmod_odd_prime_pow_of_gt hp hp_odd hk hlt
      rw [genTotient_eq_natCard, Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_pi,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; simp_rw [natCard_iteratedUnits_zmod]
  rw [hprod]; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Fin.prod_univ_succ]; simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ]
  rw [genTotient_odd_prime hp hp_odd hk, prod_fin_sub_eq_Icc (fun i ↦ genTotient i p) (by omega) hk,
    show m + 1 - m = 1 by omega, show m + 1 - 1 = m by omega]; ring

/-- Closed form of `genTotient 2 (2 ^ α)`. -/
@[simp] theorem genTotient_two_two_pow (α : ℕ) :
    genTotient 2 (2 ^ α) = if α < 4 then 1 else 2 ^ (α - 3) := by
  rw [genTotient_two_pow (by decide : 1 ≤ 2) α]; split_ifs with h <;> [rfl; (congr 1; omega)]

/-- Closed form of `genTotient 2 p` for an odd prime `p`. -/
theorem genTotient_two_odd_prime {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    genTotient 2 p = Nat.totient (p - 1) := by
  rw [genTotient_odd_prime hp hp_odd (by decide)]; simp

/-- Closed form of `genTotient 2 (p ^ α)` for an odd prime `p` and `α ≥ 2`. -/
theorem genTotient_two_odd_prime_pow_ge_two {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    {α : ℕ} (hα : 2 ≤ α) :
    genTotient 2 (p ^ α) = Nat.totient (p - 1) * (p - 1) * p ^ (α - 2) := by
  rw [genTotient_odd_prime_pow_of_ge hp hp_odd (by decide : 1 ≤ 2) hα]
  simp [Nat.totient_prime hp]; ring

/-- Closed form of `genTotient 3 (2 ^ α)`. -/
@[simp] theorem genTotient_three_two_pow (α : ℕ) :
    genTotient 3 (2 ^ α) = if α < 6 then 1 else 2 ^ (α - 5) := by
  rw [genTotient_two_pow (by decide : 1 ≤ 3) α]; split_ifs with h <;> [rfl; (congr 1; omega)]

/-- Closed form of `genTotient 3 p` for an odd prime `p`. -/
theorem genTotient_three_odd_prime {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    genTotient 3 p = genTotient 2 (p - 1) :=
  genTotient_odd_prime hp hp_odd (by decide)

/-- Closed form of `genTotient 3 (p ^ 2)` for an odd prime `p`. -/
theorem genTotient_three_odd_prime_sq {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    genTotient 3 (p ^ 2) = genTotient 2 (p - 1) * Nat.totient (p - 1) := by
  rw [genTotient_odd_prime_pow_of_lt hp hp_odd (by decide : 1 ≤ 2) (by decide : 2 < 3)]
  simp [genTotient_two_odd_prime hp hp_odd]

/-- Closed form of `genTotient 3 (p ^ α)` for an odd prime `p` and `α ≥ 3`. -/
theorem genTotient_three_odd_prime_pow_ge_three {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    {α : ℕ} (hα : 3 ≤ α) :
    genTotient 3 (p ^ α) =
      genTotient 2 (p - 1) * Nat.totient (p - 1) * (p - 1) * p ^ (α - 3) := by
  rw [genTotient_odd_prime_pow_of_ge hp hp_odd (by decide : 1 ≤ 3) hα]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [show (3 - 1 : ℕ) = 2 by decide, hIcc, Finset.prod_pair (by decide),
    genTotient_one_left, Nat.totient_prime hp, genTotient_two_odd_prime hp hp_odd]; ring

end GenTotientFormulas

section Examples

private lemma subsingleton_iteratedUnits_zmod_three_two :
    Subsingleton (iteratedUnits 2 (ZMod 3)) := by
  have : Subsingleton (iteratedUnits 1 (ZMod (2 ^ 1))) :=
    iteratedUnits_zmod_two_pow_subsingleton_of_lt (by decide) (by decide)
  exact (iteratedUnits_zmod_odd_prime_succ (by decide : Nat.Prime 3) 1).some.injective.subsingleton

/-- Structural decomposition of $U^3(\mathbb{Z}/1080000\mathbb{Z})$. -/
theorem iteratedUnits_three_1080000_equiv :
    Nonempty (iteratedUnits 3 (ZMod 1080000) ≃*
      Multiplicative (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 4 × ZMod 5)) := by
  have heq : 1080000 = 2 ^ 6 * (3 ^ 3 * 5 ^ 4) := by norm_num
  have eSplit : iteratedUnits 3 (ZMod 1080000) ≃*
      iteratedUnits 3 (ZMod (2 ^ 6)) ×
        (iteratedUnits 3 (ZMod (3 ^ 3)) × iteratedUnits 3 (ZMod (5 ^ 4))) :=
    (iteratedUnits_congr (ZMod.ringEquivCongr heq) 3).some.trans <|
      (iteratedUnits_zmod_mul_equiv (by decide : (2 ^ 6).Coprime (3 ^ 3 * 5 ^ 4)) 3).some.trans <|
        MulEquiv.prodCongr (MulEquiv.refl _)
          (iteratedUnits_zmod_mul_equiv (by decide : (3 ^ 3).Coprime (5 ^ 4)) 3).some
  obtain ⟨e2⟩ := iteratedUnits_zmod_two_pow_equiv_two_of_eq (k := 3) (α := 6) (by decide) rfl
  have : Subsingleton (iteratedUnits 3 (ZMod 3)) := by
    have : Subsingleton (iteratedUnits 2 (ZMod (2 ^ 1))) :=
      iteratedUnits_zmod_two_pow_subsingleton_of_lt (by decide) (by decide)
    exact (iteratedUnits_zmod_odd_prime_succ
      (by decide : Nat.Prime 3) 2).some.injective.subsingleton
  have := subsingleton_iteratedUnits_zmod_three_two
  have e3 : iteratedUnits 3 (ZMod (3 ^ 3)) ≃* Multiplicative (ZMod 2) :=
    (iteratedUnits_zmod_odd_prime_pow_of_eq (by decide : Nat.Prime 3) (by decide)
      (by decide : 1 ≤ 3)).some.trans <|
      (piFinSuccIteratedUnits 2 2 (ZMod 3)).trans <| (mulEquivOfSubsingletonLeft _ _).trans <|
        (piFinSuccIteratedUnits 1 1 (ZMod 3)).trans <| (mulEquivOfSubsingletonLeft _ _).trans <|
          (piFinOneIteratedUnits 1 (ZMod 3)).trans <|
            (iteratedUnits_zmod_odd_prime_succ (by decide : Nat.Prime 3) 0).some.trans
              (iteratedUnitsZeroEquiv (ZMod 2))
  have : Subsingleton (iteratedUnits 3 (ZMod 5)) := by
    have : Subsingleton (iteratedUnits 2 (ZMod (2 ^ 2))) :=
      iteratedUnits_zmod_two_pow_subsingleton_of_lt (by decide) (by decide)
    exact (iteratedUnits_zmod_odd_prime_succ
      (by decide : Nat.Prime 5) 2).some.injective.subsingleton
  have e5_2 := (iteratedUnits_zmod_odd_prime_succ (by decide : Nat.Prime 5) 1).some.trans
    (iteratedUnits_zmod_two_pow_equiv_two_of_eq (k := 1) (α := 2) (by decide) rfl).some
  have e5_1 := (iteratedUnits_zmod_odd_prime_succ (by decide : Nat.Prime 5) 0).some.trans
    (iteratedUnitsZeroEquiv (ZMod 4))
  have e5 : iteratedUnits 3 (ZMod (5 ^ 4)) ≃*
      Multiplicative (ZMod 2) × (Multiplicative (ZMod 4) × Multiplicative (ZMod 5)) :=
    (iteratedUnits_zmod_odd_prime_pow_of_gt (by decide : Nat.Prime 5) (by decide)
      (by decide : 1 ≤ 3) (by decide)).some.trans <|
      (MulEquiv.prodCongr
        ((piFinSuccIteratedUnits 2 2 (ZMod 5)).trans <| (mulEquivOfSubsingletonLeft _ _).trans <|
          (piFinSuccIteratedUnits 1 1 (ZMod 5)).trans <|
            MulEquiv.prodCongr e5_2 ((piFinOneIteratedUnits 1 (ZMod 5)).trans e5_1))
        ((iteratedUnits_congr (ZMod.ringEquivCongr (pow_one 5)) 0).some.trans
          (iteratedUnitsZeroEquiv (ZMod 5)))).trans (mulEquivProdAssoc _ _ _).symm
  have eMult : Multiplicative (ZMod 2) × (Multiplicative (ZMod 2) ×
        (Multiplicative (ZMod 2) × (Multiplicative (ZMod 4) × Multiplicative (ZMod 5)))) ≃*
      Multiplicative (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 4 × ZMod 5) :=
    (MulEquiv.prodCongr (MulEquiv.refl _) <| (MulEquiv.prodCongr (MulEquiv.refl _) <|
      (MulEquiv.prodCongr (MulEquiv.refl _) (MulEquiv.prodMultiplicative (ZMod 4) (ZMod 5)).symm
        ).trans (MulEquiv.prodMultiplicative (ZMod 2) _).symm).trans
      (MulEquiv.prodMultiplicative (ZMod 2) _).symm).trans
      (MulEquiv.prodMultiplicative (ZMod 2) _).symm
  exact ⟨(eSplit.trans (MulEquiv.prodCongr e2 (MulEquiv.prodCongr e3 e5))).trans eMult⟩

/-- Exact value $\varphi^3(1080000) = 160$. -/
theorem genTotient_three_1080000 : genTotient 3 1080000 = 160 := by
  obtain ⟨e⟩ := iteratedUnits_three_1080000_equiv
  rw [genTotient_eq_natCard, Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd]
  simp

/-- Erratum witness: $\varphi^3(1080000) = 160 \neq 320$. -/
theorem genTotient_three_1080000_ne_320 : genTotient 3 1080000 ≠ 320 := by
  rw [genTotient_three_1080000]; decide

/-- Concrete evaluation $\varphi^2(7000) = 80$. -/
theorem genTotient_two_7000 : genTotient 2 7000 = 80 := by
  rw [show 7000 = 2 ^ 3 * (5 ^ 3 * 7) by norm_num, genTotient_mul 2 (by decide),
    genTotient_mul 2 (by decide), genTotient_two_two_pow,
    genTotient_two_odd_prime_pow_ge_two (by decide) (by decide) (by decide),
    genTotient_two_odd_prime (by decide) (by decide)]
  norm_num [show Nat.totient 4 = 2 by decide, show Nat.totient 6 = 2 by decide]

/-- Concrete evaluation $\Phi^2(7000) = 640$. -/
theorem iterTotient_two_7000 : iterTotient 2 7000 = 640 := by
  have h1 : Nat.totient 7000 = 2400 := by
    rw [show 7000 = 2 ^ 3 * (5 ^ 3 * 7) by norm_num, Nat.totient_mul (by decide),
      Nat.totient_mul (by decide), Nat.totient_prime_pow Nat.prime_two (by decide),
      Nat.totient_prime_pow (by decide : Nat.Prime 5) (by decide),
      Nat.totient_prime (by decide : Nat.Prime 7)]
    norm_num
  have h2 : Nat.totient 2400 = 640 := by
    rw [show 2400 = 2 ^ 5 * (3 * 5 ^ 2) by norm_num, Nat.totient_mul (by decide),
      Nat.totient_mul (by decide), Nat.totient_prime_pow Nat.prime_two (by decide),
      Nat.totient_prime (by decide : Nat.Prime 3),
      Nat.totient_prime_pow (by decide : Nat.Prime 5) (by decide)]
    norm_num
  rw [iterTotient_succ, iterTotient_one, h1, h2]

/-- Comparison witness: $\varphi^2(7000) \neq \Phi^2(7000)$. -/
theorem genTotient_two_7000_ne_iterTotient_two_7000 : genTotient 2 7000 ≠ iterTotient 2 7000 := by
  rw [genTotient_two_7000, iterTotient_two_7000]; decide

end Examples

section CyclicCaseTwo

private lemma factorization_eq_zero_of_not_mem {n r : ℕ} (hr : r ∉ n.primeFactors) :
    n.factorization r = 0 :=
  Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])

private lemma dvd_two_pow_mul_three_pow_iff {n a b : ℕ} (hn : n ≠ 0) :
    n ∣ 2 ^ a * 3 ^ b ↔
      n.factorization 2 ≤ a ∧ n.factorization 3 ≤ b ∧ ∀ r ∈ n.primeFactors, r = 2 ∨ r = 3 := by
  have hm : 2 ^ a * 3 ^ b ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ (by decide))
  have hf : (2 ^ a * 3 ^ b).factorization = Finsupp.single 2 a + Finsupp.single 3 b := by
    rw [Nat.factorization_mul (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ (by decide)),
      Nat.Prime.factorization_pow Nat.prime_two,
      Nat.Prime.factorization_pow (by decide : Nat.Prime 3)]
  constructor
  · intro hdvd
    have hle := (Nat.factorization_le_iff_dvd hn hm).mpr hdvd
    refine ⟨by simpa [hf] using hle 2, by simpa [hf] using hle 3, fun r hr ↦ ?_⟩
    have hrp := Nat.prime_of_mem_primeFactors hr
    rcases hrp.dvd_mul.mp (dvd_trans (Nat.dvd_of_mem_primeFactors hr) hdvd) with h2 | h3
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp (hrp.dvd_of_dvd_pow h2))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hrp (by decide)).mp (hrp.dvd_of_dvd_pow h3))
  · rintro ⟨hv2, hv3, hall⟩
    refine (Nat.factorization_le_iff_dvd hn hm).mp fun r ↦ ?_
    by_cases hrmem : r ∈ n.primeFactors
    · rcases hall r hrmem with rfl | rfl <;> simp [hf, hv2, hv3]
    · rw [factorization_eq_zero_of_not_mem hrmem]; exact Nat.zero_le _

private lemma dvd_twentyFour_mul_prime_iff {n p : ℕ} (hn : n ≠ 0)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    n ∣ 24 * p ↔
      n.factorization 2 ≤ 3 ∧ n.factorization 3 ≤ 1 ∧ n.factorization p ≤ 1 ∧
        ∀ r ∈ n.primeFactors, r = 2 ∨ r = 3 ∨ r = p := by
  have hm : 24 * p ≠ 0 := mul_ne_zero (by decide) hp.ne_zero
  have hp1 : p.factorization = Finsupp.single p 1 := by
    simpa using Nat.Prime.factorization_pow (k := 1) hp
  have hf : (24 * p).factorization =
      Finsupp.single 2 3 + Finsupp.single 3 1 + Finsupp.single p 1 := by
    rw [Nat.factorization_mul (by decide) hp.ne_zero, show (24 : ℕ) = 2 ^ 3 * 3 ^ 1 by decide,
      Nat.factorization_mul (by decide) (by decide), Nat.Prime.factorization_pow Nat.prime_two,
      Nat.Prime.factorization_pow (by decide : Nat.Prime 3), hp1]
  constructor
  · intro hdvd
    have hle := (Nat.factorization_le_iff_dvd hn hm).mpr hdvd
    refine ⟨by simpa [hf, hp2.symm] using hle 2, by simpa [hf, hp3.symm] using hle 3,
      by simpa [hf, hp2, hp3] using hle p, fun r hr ↦ ?_⟩
    have hrp := Nat.prime_of_mem_primeFactors hr
    rcases hrp.dvd_mul.mp (dvd_trans (Nat.dvd_of_mem_primeFactors hr) hdvd) with h24 | hp_d
    · rw [show (24 : ℕ) = 2 ^ 3 * 3 by decide] at h24
      rcases hrp.dvd_mul.mp h24 with h2 | h3
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp (hrp.dvd_of_dvd_pow h2))
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hrp (by decide)).mp h3))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hrp hp).mp hp_d))
  · rintro ⟨hv2, hv3, hvp, hall⟩
    refine (Nat.factorization_le_iff_dvd hn hm).mp fun r ↦ ?_
    by_cases hrmem : r ∈ n.primeFactors
    · rcases hall r hrmem with rfl | rfl | rfl <;>
        simp [hf, hv2, hv3, hvp, hp2, hp2.symm, hp3, hp3.symm]
    · rw [factorization_eq_zero_of_not_mem hrmem]; exact Nat.zero_le _

private lemma not_isCyclic_of_even_prod_even {M N : Type*} [Group M] [Group N]
    (hM : Even (Nat.card M)) (hN : Even (Nat.card N)) :
    ¬ IsCyclic (M × N) := by
  intro h
  have hcop := (Group.isCyclic_prod_iff.mp h).2.2
  have h2 : 2 ∣ Nat.gcd (Nat.card M) (Nat.card N) :=
    Nat.dvd_gcd (even_iff_two_dvd.mp hM) (even_iff_two_dvd.mp hN)
  rw [hcop.gcd_eq_one] at h2; omega

private lemma isCyclic_iteratedUnits_two_two_pow_iff (α : ℕ) :
    IsCyclic (iteratedUnits 2 (ZMod (2 ^ α))) ↔ α ≤ 4 := by
  rcases le_or_gt α 4 with hle | hgt
  · refine iff_of_true ?_ hle
    rcases lt_or_eq_of_le hle with hlt | rfl
    · have : Subsingleton (iteratedUnits 2 (ZMod (2 ^ α))) :=
        iteratedUnits_zmod_two_pow_subsingleton_of_lt (by decide) (by omega)
      exact isCyclic_of_subsingleton
    · exact (iteratedUnits_zmod_two_pow_equiv_two_of_eq (by decide : 1 ≤ 2) rfl).some.isCyclic.mpr
        (isCyclic_multiplicative_iff.mpr inferInstance)
  · exact iff_of_false (not_isCyclic_iteratedUnits_two_pow_of_lt (by decide) (by omega)) (by omega)

private lemma isCyclic_iteratedUnits_two_three_pow (α : ℕ) :
    IsCyclic (iteratedUnits 2 (ZMod (3 ^ α))) := by
  rcases α with _ | _ | α
  · have : Subsingleton (iteratedUnits 2 (ZMod 1)) := subsingleton_iteratedUnits_of_subsingleton 2
    have : NeZero (3 ^ 0) := ⟨by decide⟩
    rw [isCyclic_iteratedUnits_zmod_congr (pow_zero 3) 2]; exact isCyclic_of_subsingleton
  · have : NeZero (3 ^ 1) := ⟨by decide⟩; have : NeZero 3 := ⟨by decide⟩
    rw [isCyclic_iteratedUnits_zmod_congr (pow_one 3) 2]
    have := subsingleton_iteratedUnits_zmod_three_two; exact isCyclic_of_subsingleton
  · have h3p : Nat.Prime 3 := by decide
    have h3o : Odd 3 := by decide
    have := subsingleton_iteratedUnits_zmod_three_two
    have eU1 :=
      (iteratedUnits_zmod_odd_prime_succ h3p 0).some.trans (iteratedUnitsZeroEquiv (ZMod 2))
    rcases α with _ | α
    · exact ((iteratedUnits_zmod_odd_prime_pow_of_eq h3p h3o (by decide : 1 ≤ 2)).some.trans <|
        (piFinSuccIteratedUnits 1 1 (ZMod 3)).trans <| (mulEquivOfSubsingletonLeft _ _).trans <|
          (piFinOneIteratedUnits 1 (ZMod 3)).trans eU1).isCyclic.mpr
            (isCyclic_multiplicative_iff.mpr inferInstance)
    · have eIso := (iteratedUnits_zmod_odd_prime_pow_of_gt h3p h3o (by decide : 1 ≤ 2)
        (by omega : 2 < α + 3)).some.trans <| MulEquiv.prodCongr
          ((piFinSuccIteratedUnits 1 1 (ZMod 3)).trans <| (mulEquivOfSubsingletonLeft _ _).trans <|
            (piFinOneIteratedUnits 1 (ZMod 3)).trans eU1) (MulEquiv.refl _)
      rw [eIso.isCyclic, Group.isCyclic_prod_iff]
      refine ⟨isCyclic_multiplicative_iff.mpr inferInstance,
        isCyclic_multiplicative_iff.mpr inferInstance, ?_⟩
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
        Nat.card_zmod, Nat.card_zmod]
      exact Nat.coprime_two_left.mpr (Odd.pow (by decide))

private lemma isCyclic_iteratedUnits_two_prime_iff {p : ℕ} [NeZero p] (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    IsCyclic (iteratedUnits 2 (ZMod p)) ↔
      p = 5 ∨ ∃ q α, q.Prime ∧ Odd q ∧ 1 ≤ α ∧ p = 2 * q ^ α + 1 := by
  have hp5 : 5 ≤ p := by
    obtain ⟨k, rfl⟩ := hp.eq_two_or_odd'.resolve_left hp2; have := hp.two_le; omega
  have : NeZero (p - 1) := ⟨by omega⟩
  obtain ⟨ep⟩ := iteratedUnits_zmod_odd_prime_succ hp 1
  rw [ep.isCyclic, (iteratedUnitsOneEquiv (ZMod (p - 1))).isCyclic, ZMod.isCyclic_units_iff]
  constructor
  · rintro (h | h | h | h | ⟨q, α, hq, hqo, hα, h1 | h2⟩)
    · omega
    · omega
    · omega
    · exact Or.inl (by omega)
    · have hpar : Even (p - 1) := by
        obtain ⟨k, rfl⟩ := hp.eq_two_or_odd'.resolve_left hp2; exact ⟨k, by omega⟩
      exact absurd (h1 ▸ hpar) (Nat.not_even_iff_odd.mpr (Odd.pow hqo))
    · exact Or.inr ⟨q, α, hq, hqo, hα, by omega⟩
  · rintro (rfl | ⟨q, α, hq, hqo, hα, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q, α, hq, hqo, hα, Or.inr (by omega)⟩)))

private lemma even_genTotient_two_prime_pow_of_ge_five {p α : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) (hα : 1 ≤ α) : Even (genTotient 2 (p ^ α)) := by
  have hp_odd := hp.eq_two_or_odd'.resolve_left hp2
  have hp5 : 5 ≤ p := by obtain ⟨k, rfl⟩ := hp_odd; have := hp.two_le; omega
  have hev : Even (Nat.totient (p - 1)) := Nat.totient_even (by omega)
  rcases eq_or_lt_of_le hα with rfl | _
  · rw [pow_one, genTotient_two_odd_prime hp hp_odd]; exact hev
  · rw [genTotient_two_odd_prime_pow_ge_two hp hp_odd (by omega : 2 ≤ α), mul_assoc]
    exact hev.mul_right _

private lemma not_isCyclic_iteratedUnits_two_prime_pow_of_ge_two {p α : ℕ} [NeZero (p ^ α)]
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hα : 2 ≤ α) :
    ¬ IsCyclic (iteratedUnits 2 (ZMod (p ^ α))) := by
  have hp_odd := hp.eq_two_or_odd'.resolve_left hp2
  have hp5 : 5 ≤ p := by obtain ⟨k, rfl⟩ := hp_odd; have := hp.two_le; omega
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcard1 : Even (Nat.card (iteratedUnits 2 (ZMod p))) := by
    rw [natCard_iteratedUnits_zmod, genTotient_two_odd_prime hp hp_odd]
    exact Nat.totient_even (by omega)
  have hcard2 : Even (Nat.card (iteratedUnits 1 (ZMod p))) := by
    rw [natCard_iteratedUnits_zmod, genTotient_one_left, Nat.totient_prime hp]
    exact Nat.Prime.even_sub_one hp hp2
  rcases eq_or_lt_of_le hα with rfl | _
  · have eProd :=
      (iteratedUnits_zmod_odd_prime_pow_of_eq hp hp_odd (by decide : 1 ≤ 2)).some.trans <|
      (piFinSuccIteratedUnits 1 1 (ZMod p)).trans <|
        MulEquiv.prodCongr (MulEquiv.refl _) (piFinOneIteratedUnits 1 (ZMod p))
    rw [eProd.isCyclic]; exact not_isCyclic_of_even_prod_even hcard1 hcard2
  · have eProd := (iteratedUnits_zmod_odd_prime_pow_of_gt hp hp_odd (by decide : 1 ≤ 2)
      (by omega : 2 < α)).some.trans <| MulEquiv.prodCongr
        ((piFinSuccIteratedUnits 1 1 (ZMod p)).trans <|
          MulEquiv.prodCongr (MulEquiv.refl _) (piFinOneIteratedUnits 1 (ZMod p))) (MulEquiv.refl _)
    exact fun hcyc ↦ not_isCyclic_of_even_prod_even hcard1 hcard2
      (Group.isCyclic_prod_iff.mp (eProd.isCyclic.mp hcyc)).1

private lemma even_genTotient_two_prime_pow_of_one_lt {p α : ℕ} (hp : p.Prime)
    (hα : 1 ≤ α) (hgt : 1 < genTotient 2 (p ^ α)) : Even (genTotient 2 (p ^ α)) := by
  by_cases hp2 : p = 2
  · subst hp2; rw [genTotient_two_two_pow] at hgt ⊢
    split_ifs at hgt ⊢ with hlt
    · omega
    · rw [show α - 3 = (α - 4) + 1 by omega, pow_succ']
      exact even_two_mul (2 ^ (α - 4))
  · by_cases hp3 : p = 3
    · subst hp3
      rcases eq_or_lt_of_le hα with rfl | hlt
      · rw [pow_one, genTotient_two_odd_prime (p := 3) (by decide) (by decide)] at hgt
        norm_num [show Nat.totient 2 = 1 by decide] at hgt
      · rw [genTotient_two_odd_prime_pow_ge_two (p := 3) (by decide) (by decide) hlt]; norm_num
    · exact even_genTotient_two_prime_pow_of_ge_five hp hp2 hp3 hα

private lemma genTotient_two_three_pow_eq_one_of_le {α : ℕ} (hα : α ≤ 1) :
    genTotient 2 (3 ^ α) = 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hα with rfl | rfl
  · simp
  · rw [pow_one, genTotient_two_odd_prime (p := 3) (by decide) (by decide)]; decide

private lemma isCyclic_of_factor_bound {n : ℕ} [NeZero n] (p₀ : ℕ)
    (hcyc : ∀ (r : ℕ) (hr : r ∈ n.primeFactors),
      have : NeZero (r ^ n.factorization r) :=
        ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors hr).ne_zero⟩
      IsCyclic (iteratedUnits 2 (ZMod (r ^ n.factorization r))))
    (htriv : ∀ r ∈ n.primeFactors, r ≠ p₀ → genTotient 2 (r ^ n.factorization r) = 1) :
    IsCyclic (iteratedUnits 2 (ZMod n)) := by
  classical
  let F : n.primeFactors → Type := fun p ↦
    have : NeZero (p.1 ^ n.factorization p) :=
      ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
    iteratedUnits 2 (ZMod (p.1 ^ n.factorization p))
  obtain ⟨ePi⟩ := iteratedUnits_zmod_equiv_pi (n := n) 2
  rw [ePi.isCyclic]
  change IsCyclic (∀ p : n.primeFactors, F p)
  have huniq : ∀ p q : n.primeFactors, Nontrivial (F p) → Nontrivial (F q) → p = q := by
    intro p q hp_nt hq_nt
    have h_eq : ∀ t : n.primeFactors, Nontrivial (F t) → t.1 = p₀ := fun t ht ↦ by
      by_contra hne
      have : Subsingleton (F t) := subsingleton_of_natCard_eq_one <| by
        have : NeZero (t.1 ^ n.factorization t) :=
          ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors t.2).ne_zero⟩
        rw [natCard_iteratedUnits_zmod, htriv t.1 t.2 hne]
      exact absurd this (not_subsingleton_iff_nontrivial.mpr ht)
    exact Subtype.ext ((h_eq p hp_nt).trans (h_eq q hq_nt).symm)
  by_cases htrivAll : ∀ i, Subsingleton (F i)
  · exact isCyclic_of_subsingleton
  · push Not at htrivAll
    obtain ⟨i₀, hi₀⟩ := htrivAll
    let e : (∀ i, F i) ≃* F i₀ :=
      { toFun := fun f ↦ f i₀
        invFun := Function.update (1 : ∀ i, F i) i₀
        left_inv := fun f ↦ funext fun i ↦ by
          by_cases hi : i = i₀
          · subst hi; simp
          · have : Subsingleton (F i) := by
              by_contra hnt; exact hi (huniq i i₀ (not_subsingleton_iff_nontrivial.mp hnt) hi₀)
            exact Subsingleton.elim _ _
        right_inv := fun x ↦ by simp
        map_mul' := fun _ _ ↦ rfl }
    exact e.isCyclic.mpr (hcyc i₀.1 i₀.2)

/-- Characterization of cyclic $U^2(\mathbb{Z}/n\mathbb{Z})$ for $n \ge 1$. -/
theorem isCyclic_iteratedUnits_two_iff (n : ℕ) [NeZero n] :
    IsCyclic (iteratedUnits 2 (ZMod n)) ↔
      (∃ p, p.Prime ∧ Odd p ∧
        (p = 5 ∨ ∃ q α, q.Prime ∧ Odd q ∧ 1 ≤ α ∧ p = 2 * q ^ α + 1) ∧ n ∣ 24 * p) ∨
      (∃ β : ℕ, n ∣ 8 * 3 ^ β) ∨ n ∣ 48 := by
  classical
  have hn0 : n ≠ 0 := NeZero.ne n
  let F : n.primeFactors → Type := fun p ↦
    have : NeZero (p.1 ^ n.factorization p) :=
      ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
    iteratedUnits 2 (ZMod (p.1 ^ n.factorization p))
  have hfact : ∀ p : n.primeFactors, NeZero (p.1 ^ n.factorization p) := fun p ↦
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  constructor
  · intro hcycN
    obtain ⟨ePi⟩ := iteratedUnits_zmod_equiv_pi (n := n) 2
    have hcyc : IsCyclic (∀ p : n.primeFactors, F p) := ePi.isCyclic.mp hcycN
    have hfactor : ∀ p : n.primeFactors, IsCyclic (F p) := fun p ↦
      isCyclic_of_surjective (Pi.evalMonoidHom F p)
        fun x ↦ ⟨Pi.mulSingle p x, Pi.mulSingle_eq_same p x⟩
    have huniq : ∀ p q : n.primeFactors, Nontrivial (F p) → Nontrivial (F q) → p = q := by
      intro p q hp_nt hq_nt; by_contra hne
      let φ : (∀ r : n.primeFactors, F r) →* F p × F q :=
        (Pi.evalMonoidHom F p).prod (Pi.evalMonoidHom F q)
      have hsurj : Function.Surjective φ := fun ⟨a, b⟩ ↦
        ⟨Pi.mulSingle p a * Pi.mulSingle q b, Prod.ext
          (by simp [φ, Pi.mulSingle_eq_of_ne hne])
          (by simp [φ, Pi.mulSingle_eq_of_ne (Ne.symm hne)])⟩
      have hp_pos := Nat.Prime.factorization_pos_of_dvd
        (Nat.prime_of_mem_primeFactors p.2) hn0 (Nat.dvd_of_mem_primeFactors p.2)
      have hq_pos := Nat.Prime.factorization_pos_of_dvd
        (Nat.prime_of_mem_primeFactors q.2) hn0 (Nat.dvd_of_mem_primeFactors q.2)
      exact not_isCyclic_of_even_prod_even
        (by rw [natCard_iteratedUnits_zmod]
            exact even_genTotient_two_prime_pow_of_one_lt (Nat.prime_of_mem_primeFactors p.2)
              hp_pos (by rw [← natCard_iteratedUnits_zmod]
                         exact Finite.one_lt_card_iff_nontrivial.mpr hp_nt))
        (by rw [natCard_iteratedUnits_zmod]
            exact even_genTotient_two_prime_pow_of_one_lt (Nat.prime_of_mem_primeFactors q.2)
              hq_pos (by rw [← natCard_iteratedUnits_zmod]
                         exact Finite.one_lt_card_iff_nontrivial.mpr hq_nt))
        (isCyclic_of_surjective φ hsurj)
    have hprime_ge5 : ∀ (r : ℕ) (hrmem : r ∈ n.primeFactors), r ≠ 2 → r ≠ 3 →
        n.factorization r = 1 ∧
          (r = 5 ∨ ∃ q α, q.Prime ∧ Odd q ∧ 1 ≤ α ∧ r = 2 * q ^ α + 1) ∧
          Nontrivial (F ⟨r, hrmem⟩) := by
      intro r hrmem hr2 hr3
      have hr := Nat.prime_of_mem_primeFactors hrmem
      have hr_pos := Nat.Prime.factorization_pos_of_dvd hr hn0 (Nat.dvd_of_mem_primeFactors hrmem)
      have : NeZero (r ^ n.factorization r) := ⟨pow_ne_zero _ hr.ne_zero⟩
      have hr_cyc : IsCyclic (iteratedUnits 2 (ZMod (r ^ n.factorization r))) := hfactor ⟨r, hrmem⟩
      have hr_le1 : n.factorization r ≤ 1 := by
        by_contra hgt
        exact not_isCyclic_iteratedUnits_two_prime_pow_of_ge_two hr hr2 hr3 (by omega) hr_cyc
      have hreq1 : n.factorization r = 1 := by omega
      have hnt : Nontrivial (F ⟨r, hrmem⟩) := by
        change Nontrivial (iteratedUnits 2 (ZMod (r ^ n.factorization r)))
        refine Finite.one_lt_card_iff_nontrivial.mp ?_
        rw [natCard_iteratedUnits_zmod]
        have hev := even_genTotient_two_prime_pow_of_ge_five hr hr2 hr3 hr_pos
        have := genTotient_pos (pow_pos hr.pos (n.factorization r)) 2
        rcases Nat.lt_trichotomy 1 (genTotient 2 (r ^ n.factorization r)) with hlt | h1 | hlt
        · exact hlt
        · exact absurd (h1 ▸ hev) (by decide)
        · omega
      have : NeZero r := ⟨hr.ne_zero⟩
      have hcyc_r : IsCyclic (iteratedUnits 2 (ZMod r)) :=
        (isCyclic_iteratedUnits_zmod_congr (a := r ^ n.factorization r) (b := r)
          (by rw [hreq1, pow_one]) 2).mp hr_cyc
      exact ⟨hreq1, (isCyclic_iteratedUnits_two_prime_iff hr hr2 hr3).mp hcyc_r, hnt⟩
    have hv2_of_nt : ∀ q : n.primeFactors, q.1 ≠ 2 → Nontrivial (F q) → n.factorization 2 ≤ 3 := by
      intro q hq2 hq_nt
      by_cases h2 : 2 ∈ n.primeFactors
      · by_contra h4
        have h2_nt : Nontrivial (F ⟨2, h2⟩) := by
          change Nontrivial (iteratedUnits 2 (ZMod (2 ^ n.factorization 2)))
          refine Finite.one_lt_card_iff_nontrivial.mp ?_
          rw [natCard_iteratedUnits_zmod, genTotient_two_two_pow,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
          exact Nat.one_lt_pow (by omega) (by decide)
        exact hq2 (congrArg Subtype.val (huniq ⟨2, h2⟩ q h2_nt hq_nt)).symm
      · rw [factorization_eq_zero_of_not_mem h2]; omega
    have hv3_of_nt : ∀ q : n.primeFactors, q.1 ≠ 3 → Nontrivial (F q) → n.factorization 3 ≤ 1 := by
      intro q hq3 hq_nt
      by_cases h3 : 3 ∈ n.primeFactors
      · by_contra h2
        have h3_nt : Nontrivial (F ⟨3, h3⟩) := by
          change Nontrivial (iteratedUnits 2 (ZMod (3 ^ n.factorization 3)))
          refine Finite.one_lt_card_iff_nontrivial.mp ?_
          rw [natCard_iteratedUnits_zmod,
            genTotient_two_odd_prime_pow_ge_two (p := 3) (by decide) (by decide) (by omega)]
          have : 1 ≤ 3 ^ (n.factorization 3 - 2) := Nat.one_le_pow _ _ (by decide)
          norm_num [show Nat.totient 2 = 1 by decide]; omega
        exact hq3 (congrArg Subtype.val (huniq ⟨3, h3⟩ q h3_nt hq_nt)).symm
      · rw [factorization_eq_zero_of_not_mem h3]; omega
    by_cases h5 : ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 3
    · obtain ⟨p, hpmem, hp2, hp3⟩ := h5
      have hp := Nat.prime_of_mem_primeFactors hpmem
      obtain ⟨hpeq1, hform, hp_nt⟩ := hprime_ge5 p hpmem hp2 hp3
      refine Or.inl ⟨p, hp, hp.eq_two_or_odd'.resolve_left hp2, hform,
        (dvd_twentyFour_mul_prime_iff hn0 hp hp2 hp3).mpr ⟨hv2_of_nt ⟨p, hpmem⟩ hp2 hp_nt,
          hv3_of_nt ⟨p, hpmem⟩ hp3 hp_nt, hpeq1.le, fun r hrmem ↦ ?_⟩⟩
      by_cases hr2 : r = 2
      · exact Or.inl hr2
      · by_cases hr3 : r = 3
        · exact Or.inr (Or.inl hr3)
        · exact Or.inr (Or.inr (congrArg Subtype.val
            (huniq ⟨r, hrmem⟩ ⟨p, hpmem⟩ (hprime_ge5 r hrmem hr2 hr3).2.2 hp_nt)))
    · push Not at h5
      have honly23 : ∀ r ∈ n.primeFactors, r = 2 ∨ r = 3 := fun r hr ↦ by
        by_contra hnot; exact hnot (Or.inr (h5 r hr (fun h ↦ hnot (Or.inl h))))
      have hv2_le4 : n.factorization 2 ≤ 4 := by
        by_cases h2 : 2 ∈ n.primeFactors
        · exact (isCyclic_iteratedUnits_two_two_pow_iff _).mp (hfactor ⟨2, h2⟩)
        · rw [factorization_eq_zero_of_not_mem h2]; omega
      by_cases hv3 : n.factorization 3 ≤ 1
      · refine Or.inr (Or.inr ?_)
        rw [show (48 : ℕ) = 2 ^ 4 * 3 ^ 1 by decide]
        exact (dvd_two_pow_mul_three_pow_iff hn0).mpr ⟨hv2_le4, hv3, honly23⟩
      · have h3mem : 3 ∈ n.primeFactors := by
          by_contra h3; rw [factorization_eq_zero_of_not_mem h3] at hv3; omega
        have h3_nt : Nontrivial (F ⟨3, h3mem⟩) := by
          change Nontrivial (iteratedUnits 2 (ZMod (3 ^ n.factorization 3)))
          refine Finite.one_lt_card_iff_nontrivial.mp ?_
          rw [natCard_iteratedUnits_zmod,
            genTotient_two_odd_prime_pow_ge_two (p := 3) (by decide) (by decide) (by omega)]
          have : 1 ≤ 3 ^ (n.factorization 3 - 2) := Nat.one_le_pow _ _ (by decide)
          norm_num [show Nat.totient 2 = 1 by decide]; omega
        refine Or.inr (Or.inl ⟨n.factorization 3, ?_⟩)
        rw [show (8 : ℕ) = 2 ^ 3 by decide]
        exact (dvd_two_pow_mul_three_pow_iff hn0).mpr
          ⟨hv2_of_nt ⟨3, h3mem⟩ (fun h ↦ by cases h) h3_nt, le_rfl, honly23⟩
  · rintro (⟨p, hp, hp_odd, hform, hdvd⟩ | ⟨β, hdvd⟩ | hdvd)
    · have hp2 : p ≠ 2 := by rintro rfl; exact (by decide : ¬ Odd 2) hp_odd
      have hp3 : p ≠ 3 := by
        rintro rfl; rcases hform with h5 | ⟨q, α, hq, hqo, hα, h3⟩
        · omega
        · obtain ⟨k, rfl⟩ := hqo; have := hq.two_le
          have := Nat.le_self_pow (by omega : α ≠ 0) (2 * k + 1); omega
      obtain ⟨hv2, hv3, hvp, hall⟩ := (dvd_twentyFour_mul_prime_iff hn0 hp hp2 hp3).mp hdvd
      refine isCyclic_of_factor_bound p (fun r hrmem ↦ ?_) (fun r hrmem hrp ↦ ?_)
      · rcases hall r hrmem with rfl | rfl | hrp_eq
        · exact (isCyclic_iteratedUnits_two_two_pow_iff _).mpr (by omega)
        · exact isCyclic_iteratedUnits_two_three_pow _
        · subst r
          have : NeZero p := ⟨hp.ne_zero⟩
          have hp_pos := Nat.Prime.factorization_pos_of_dvd hp hn0
            (Nat.dvd_of_mem_primeFactors hrmem)
          have hpeq1 : n.factorization p = 1 := by omega
          rw [isCyclic_iteratedUnits_zmod_congr (a := p ^ n.factorization p) (b := p)
            (by rw [hpeq1, pow_one]) 2]
          exact (isCyclic_iteratedUnits_two_prime_iff hp hp2 hp3).mpr hform
      · rcases hall r hrmem with rfl | rfl | rfl
        · rw [genTotient_two_two_pow, ite_eq_left_iff.mpr (fun h ↦ absurd h (by omega))]
        · exact genTotient_two_three_pow_eq_one_of_le hv3
        · exact absurd rfl hrp
    · rw [show (8 : ℕ) = 2 ^ 3 by decide] at hdvd
      obtain ⟨hv2, _, hall⟩ := (dvd_two_pow_mul_three_pow_iff hn0).mp hdvd
      refine isCyclic_of_factor_bound 3 (fun r hrmem ↦ ?_) (fun r hrmem hr3 ↦ ?_)
      · rcases hall r hrmem with rfl | rfl
        · exact (isCyclic_iteratedUnits_two_two_pow_iff _).mpr (by omega)
        · exact isCyclic_iteratedUnits_two_three_pow _
      · rcases hall r hrmem with rfl | rfl
        · rw [genTotient_two_two_pow, ite_eq_left_iff.mpr (fun h ↦ absurd h (by omega))]
        · exact absurd rfl hr3
    · rw [show (48 : ℕ) = 2 ^ 4 * 3 ^ 1 by decide] at hdvd
      obtain ⟨hv2, hv3, hall⟩ := (dvd_two_pow_mul_three_pow_iff hn0).mp hdvd
      refine isCyclic_of_factor_bound 2 (fun r hrmem ↦ ?_) (fun r hrmem hr2 ↦ ?_)
      · rcases hall r hrmem with rfl | rfl
        · exact (isCyclic_iteratedUnits_two_two_pow_iff _).mpr hv2
        · exact isCyclic_iteratedUnits_two_three_pow _
      · rcases hall r hrmem with rfl | rfl
        · exact absurd rfl hr2
        · exact genTotient_two_three_pow_eq_one_of_le hv3

end CyclicCaseTwo

end Papers.arxiv_2111_13474

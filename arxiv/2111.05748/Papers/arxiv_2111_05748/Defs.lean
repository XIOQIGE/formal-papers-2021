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

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm

import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Definitions and Basic Properties of Subgroup Sum Graphs

This module introduces the subgroup sum graph $\Gamma_{G,H}$, the extended subgroup sum graph
$\Gamma^+_{G,H}$, the generalized subgroup sum graph $\Gamma_{G;H,K}$, the generalized sum graph
$\Gamma_{gsg}(G)$, prime sum graphs $\Gamma_{psg}(G)$, square and cubic power graphs, the
$2$-torsion subgroup $S(G)$ and its cardinality $s(G)$, and the three coset types in $G / H$.

All results are proved under standard Lean axioms.

## Main declarations

* Graph constructors: `extendedSubgroupSumGraph`, `subgroupSumGraph`,
  `generalizedSubgroupSumGraph`, `generalizedSumGraph`, `primeSumGraph`, `squareGraph`,
  `cubicPowerGraph`.
* Generalized identities: `generalizedSubgroupSumGraph_eq_inf`,
  `generalizedSubgroupSumGraph_bot`, `generalizedSubgroupSumGraph_top`.
* $2$-torsion invariants: `twoTorsionSubgroup`, `twoTorsionCard`,
  `twoTorsionCard_eq_pow_pRank`, `twoTorsionCard_eq_two_pow_of_addEquiv`.
* Prime-multiple characterizations and trivial subgroup cases: `nsmulSubgroup_eq_bot_iff`,
  `nsmulSubgroup_prime_eq_bot_iff_addEquiv`, `nsmulSubgroup_prime_eq_top_iff`,
  `subgroupSumGraph_bot`, `extendedSubgroupSumGraph_bot_adj`, `extendedSubgroupSumGraph_top`,
  `subgroupSumGraph_top_adj`, `subgroupSumGraph_eq_deleteEdges`.
* Coset types: `IsType1Coset`, `IsType2Coset`, `IsType3Coset`, `type1CosetCount`,
  `type2CosetCount`, `type3CosetCount`.

## Source correspondence

`main.tex` (`arXiv:2111.05748`), Sections 1, 3, and 9:
* Section 1: `generalizedSumGraph`, `primeSumGraph`, `squareGraph`, `cubicPowerGraph`.
* Section 3, `\label{t:trivial}`: `subgroupSumGraph_bot`, `extendedSubgroupSumGraph_bot_adj`,
  `extendedSubgroupSumGraph_top`, `subgroupSumGraph_top_adj`.
* Section 3 (prime multiples & $2$-torsion): `nsmulSubgroup_prime_eq_bot_iff_addEquiv`,
  `nsmulSubgroup_prime_eq_top_iff`, `twoTorsionSubgroup`, `twoTorsionCard`,
  `twoTorsionCard_eq_two_pow_of_addEquiv`.
* Section 9: `generalizedSubgroupSumGraph`, `generalizedSubgroupSumGraph_eq_inf`,
  `generalizedSubgroupSumGraph_bot`, `generalizedSubgroupSumGraph_top`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2111_05748

/-! ### 1. Graph definitions and basic adjacency API -/

section GraphDefs

variable (G : Type*) [AddCommGroup G] (H K : AddSubgroup G)

/-- The extended subgroup sum graph $\Gamma^+_{G,H}$ on an additive abelian group $G$ with
subgroup $H$, where distinct vertices $x$ and $y$ are adjacent iff $x + y \in H$. -/
def extendedSubgroupSumGraph : SimpleGraph G where
  Adj x y := x ≠ y ∧ x + y ∈ H
  symm := ⟨fun (x y : G) h ↦ ⟨h.1.symm, add_comm x y ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `extendedSubgroupSumGraph`. -/
theorem extendedSubgroupSumGraph_def :
    extendedSubgroupSumGraph G H =
      { Adj := fun x y ↦ x ≠ y ∧ x + y ∈ H
        symm := ⟨fun (x y : G) h ↦ ⟨h.1.symm, add_comm x y ▸ h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

variable {G H} in
/-- Two vertices $x, y \in G$ are adjacent in `extendedSubgroupSumGraph G H` iff $x \neq y$ and
$x + y \in H$. -/
@[simp, grind =]
theorem extendedSubgroupSumGraph_adj {x y : G} :
    (extendedSubgroupSumGraph G H).Adj x y ↔ x ≠ y ∧ x + y ∈ H := Iff.rfl

/-- The subgroup sum graph $\Gamma_{G,H}$ on an additive abelian group $G$ with subgroup $H$,
where distinct vertices $x$ and $y$ are adjacent iff $x + y \in H \setminus \{0\}$. -/
def subgroupSumGraph : SimpleGraph G where
  Adj x y := x ≠ y ∧ x + y ∈ H ∧ x + y ≠ 0
  symm := ⟨fun (x y : G) h ↦ ⟨h.1.symm, add_comm x y ▸ h.2.1, add_comm x y ▸ h.2.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `subgroupSumGraph`. -/
theorem subgroupSumGraph_def :
    subgroupSumGraph G H =
      { Adj := fun x y ↦ x ≠ y ∧ x + y ∈ H ∧ x + y ≠ 0
        symm := ⟨fun (x y : G) h ↦ ⟨h.1.symm, add_comm x y ▸ h.2.1, add_comm x y ▸ h.2.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

variable {G H} in
/-- Two vertices $x, y \in G$ are adjacent in `subgroupSumGraph G H` iff $x \neq y$,
$x + y \in H$, and $x + y \neq 0$. -/
@[simp, grind =]
theorem subgroupSumGraph_adj {x y : G} :
    (subgroupSumGraph G H).Adj x y ↔ x ≠ y ∧ x + y ∈ H ∧ x + y ≠ 0 := Iff.rfl

/-- `subgroupSumGraph G H` is a spanning subgraph of `extendedSubgroupSumGraph G H`. -/
theorem subgroupSumGraph_le_extendedSubgroupSumGraph :
    subgroupSumGraph G H ≤ extendedSubgroupSumGraph G H :=
  fun _ _ h ↦ ⟨h.1, h.2.1⟩

/-- The generalized subgroup sum graph $\Gamma_{G;H,K}$ with vertex set $G$, where distinct
vertices $x$ and $y$ are adjacent iff $x + y \in H$ and $x + y \notin K$. -/
def generalizedSubgroupSumGraph : SimpleGraph G where
  Adj x y := x ≠ y ∧ x + y ∈ H ∧ x + y ∉ K
  symm := ⟨fun (x y : G) h ↦ ⟨h.1.symm, add_comm x y ▸ h.2.1, add_comm x y ▸ h.2.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `generalizedSubgroupSumGraph`. -/
theorem generalizedSubgroupSumGraph_def :
    generalizedSubgroupSumGraph G H K =
      { Adj := fun x y ↦ x ≠ y ∧ x + y ∈ H ∧ x + y ∉ K
        symm := ⟨fun (x y : G) h ↦ ⟨h.1.symm, add_comm x y ▸ h.2.1, add_comm x y ▸ h.2.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

variable {G H K} in
/-- Two vertices $x, y \in G$ are adjacent in `generalizedSubgroupSumGraph G H K` iff $x \neq y$,
$x + y \in H$, and $x + y \notin K$. -/
@[simp, grind =]
theorem generalizedSubgroupSumGraph_adj {x y : G} :
    (generalizedSubgroupSumGraph G H K).Adj x y ↔ x ≠ y ∧ x + y ∈ H ∧ x + y ∉ K := Iff.rfl

/-- The generalized sum graph $\Gamma_{gsg}(G)$ for $n \in \mathbb{N}$, equal to the subgroup
sum graph $\Gamma_{G, nG}$. -/
def generalizedSumGraph (n : ℕ) : SimpleGraph G :=
  subgroupSumGraph G (AddCommGroup.nsmulSubgroup G n)

/-- Definitional unfolding of `generalizedSumGraph` as `subgroupSumGraph G (nsmulSubgroup G n)`. -/
theorem generalizedSumGraph_def (n : ℕ) :
    generalizedSumGraph G n = subgroupSumGraph G (AddCommGroup.nsmulSubgroup G n) := by rfl

variable {G} in
/-- Two vertices $x, y \in G$ are adjacent in `generalizedSumGraph G n` iff $x \neq y$,
$x + y = n \cdot t$ for some $t \in G$, and $x + y \neq 0$. -/
@[simp, grind =]
theorem generalizedSumGraph_adj {n : ℕ} {x y : G} :
    (generalizedSumGraph G n).Adj x y ↔ x ≠ y ∧ (∃ t : G, n • t = x + y) ∧ x + y ≠ 0 := by
  simp [generalizedSumGraph_def, AddCommGroup.mem_nsmulSubgroup_iff]

/-- The prime sum graph $\Gamma_{psg}(G)$ for a prime $p$ (defined for any $p \in \mathbb{N}$). -/
def primeSumGraph (p : ℕ) : SimpleGraph G :=
  generalizedSumGraph G p

/-- Definitional unfolding of `primeSumGraph` as `generalizedSumGraph G p`. -/
theorem primeSumGraph_def (p : ℕ) :
    primeSumGraph G p = generalizedSumGraph G p := by rfl

variable {G} in
/-- Adjacency in `primeSumGraph G p`. -/
@[simp, grind =]
theorem primeSumGraph_adj {p : ℕ} {x y : G} :
    (primeSumGraph G p).Adj x y ↔ x ≠ y ∧ (∃ t : G, p • t = x + y) ∧ x + y ≠ 0 := by
  simp [primeSumGraph_def]

/-- The square graph $\Gamma_{sq}(G)$ of $G$, corresponding to $n = 2$ in `generalizedSumGraph`. -/
def squareGraph : SimpleGraph G :=
  generalizedSumGraph G 2

/-- Definitional unfolding of `squareGraph` as `generalizedSumGraph G 2`. -/
theorem squareGraph_def : squareGraph G = generalizedSumGraph G 2 := by rfl

variable {G} in
/-- Adjacency in `squareGraph G`. -/
@[simp, grind =]
theorem squareGraph_adj {x y : G} :
    (squareGraph G).Adj x y ↔ x ≠ y ∧ (∃ t : G, 2 • t = x + y) ∧ x + y ≠ 0 := by
  simp [squareGraph_def]

/-- The cubic power graph $\Gamma_{cpg}(G)$ of $G$, corresponding to $n = 3$ in
`generalizedSumGraph`. -/
def cubicPowerGraph : SimpleGraph G :=
  generalizedSumGraph G 3

/-- Definitional unfolding of `cubicPowerGraph` as `generalizedSumGraph G 3`. -/
theorem cubicPowerGraph_def : cubicPowerGraph G = generalizedSumGraph G 3 := by rfl

variable {G} in
/-- Adjacency in `cubicPowerGraph G`. -/
@[simp, grind =]
theorem cubicPowerGraph_adj {x y : G} :
    (cubicPowerGraph G).Adj x y ↔ x ≠ y ∧ (∃ t : G, 3 • t = x + y) ∧ x + y ≠ 0 := by
  simp [cubicPowerGraph_def]

end GraphDefs

/-! ### 2. Section 9 identities for generalized subgroup sum graphs -/

section GeneralizedIdentities

variable (G : Type*) [AddCommGroup G] (H K : AddSubgroup G)

/-- Without loss of generality $K \le H$, since $\Gamma_{G;H,K} = \Gamma_{G;H, H \cap K}$. -/
theorem generalizedSubgroupSumGraph_eq_inf :
    generalizedSubgroupSumGraph G H K = generalizedSubgroupSumGraph G H (H ⊓ K) := by
  ext x y
  simp only [generalizedSubgroupSumGraph_adj, AddSubgroup.mem_inf]
  tauto

/-- When $K = \{0\}$, the generalized subgroup sum graph $\Gamma_{G;H,\{0\}}$ is $\Gamma_{G,H}$. -/
theorem generalizedSubgroupSumGraph_bot :
    generalizedSubgroupSumGraph G H ⊥ = subgroupSumGraph G H := by
  ext x y
  simp

/-- When $H = G$, the generalized subgroup sum graph $\Gamma_{G;G,K}$ is the complement of
$\Gamma^+_{G,K}$. -/
theorem generalizedSubgroupSumGraph_top :
    generalizedSubgroupSumGraph G ⊤ K = (extendedSubgroupSumGraph G K)ᶜ := by
  ext x y
  simp only [generalizedSubgroupSumGraph_adj, AddSubgroup.mem_top, true_and,
    SimpleGraph.compl_adj, extendedSubgroupSumGraph_adj]
  tauto

end GeneralizedIdentities

/-! ### 3. The 2-torsion subgroup S(G) and parameter s(G) -/

section TwoTorsion

variable (G : Type*) [AddCommGroup G]

/-- The subgroup $S(G) = \{x \in G \mid 2x = 0\}$ of elements of order dividing $2$. -/
def twoTorsionSubgroup : AddSubgroup G :=
  AddSubgroup.torsionBy G (2 : ℤ)

/-- Definitional unfolding of `twoTorsionSubgroup` as `AddSubgroup.torsionBy G (2 : ℤ)`. -/
theorem twoTorsionSubgroup_def :
    twoTorsionSubgroup G = AddSubgroup.torsionBy G (2 : ℤ) := by rfl

section MemTwoTorsion

variable {G}

/-- Membership in `twoTorsionSubgroup G` is equivalent to $2x = 0$. -/
@[simp, grind =]
theorem mem_twoTorsionSubgroup_iff {x : G} :
    x ∈ twoTorsionSubgroup G ↔ (2 : ℤ) • x = 0 := Iff.rfl

/-- Equivalently, $x \in S(G)$ iff $x + x = 0$. -/
theorem mem_twoTorsionSubgroup_iff_add_self {x : G} :
    x ∈ twoTorsionSubgroup G ↔ x + x = 0 := by
  simp [two_zsmul]

/-- Equivalently, $x \in S(G)$ iff $-x = x$. -/
theorem mem_twoTorsionSubgroup_iff_neg_eq {x : G} :
    x ∈ twoTorsionSubgroup G ↔ -x = x := by
  rw [mem_twoTorsionSubgroup_iff_add_self, neg_eq_iff_add_eq_zero]

end MemTwoTorsion

/-- The number $s(G) = |S(G)|$ of solutions to $2x = 0$ in $G$. -/
noncomputable def twoTorsionCard : ℕ :=
  Nat.card (twoTorsionSubgroup G)

/-- Definitional unfolding of `twoTorsionCard`. -/
theorem twoTorsionCard_def : twoTorsionCard G = Nat.card (twoTorsionSubgroup G) := by rfl

variable {G} in
/-- For a finite abelian group $G$, $1 \le s(G)$. -/
theorem one_le_twoTorsionCard [Finite G] : 1 ≤ twoTorsionCard G :=
  Nat.card_pos

variable {G} in
/-- $s(G) \mid |G|$ for any additive abelian group $G$. -/
theorem twoTorsionCard_dvd_card : twoTorsionCard G ∣ Nat.card G :=
  AddSubgroup.card_addSubgroup_dvd_card (twoTorsionSubgroup G)

/-- For a finite abelian group $G$, $s(G) = 2^{\mathrm{pRank}\,G\,2}$. -/
theorem twoTorsionCard_eq_pow_pRank [Finite G] :
    twoTorsionCard G = 2 ^ AddCommGroup.pRank G 2 := by
  rw [twoTorsionCard_def, twoTorsionSubgroup_def]
  exact AddCommGroup.card_torsionBy_prime_eq_pow_pRank Nat.prime_two

end TwoTorsion

/-- An isomorphism of additive abelian groups preserves `twoTorsionCard`. -/
theorem twoTorsionCard_congr {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) : twoTorsionCard G = twoTorsionCard H := by
  rw [twoTorsionCard_def, twoTorsionCard_def]
  refine Nat.card_congr ?_
  refine Equiv.ofBijective
    (fun x ↦ ⟨e x.1, by
      have hx : x.1 + x.1 = 0 := mem_twoTorsionSubgroup_iff_add_self.mp x.2
      rw [mem_twoTorsionSubgroup_iff_add_self, ← map_add, hx, map_zero]⟩)
    ⟨fun x y h ↦ ?_, fun y ↦ ?_⟩
  · ext
    exact e.injective (Subtype.ext_iff.mp h)
  · refine ⟨⟨e.symm y.1, ?_⟩, ?_⟩
    · have hy : y.1 + y.1 = 0 := mem_twoTorsionSubgroup_iff_add_self.mp y.2
      rw [mem_twoTorsionSubgroup_iff_add_self, ← map_add, hy, map_zero]
    · ext; simp

/-- If $G \cong C_{2^{k_1}} \times \cdots \times C_{2^{k_r}} \times A$ with $|A|$ odd and
$k_1, \ldots, k_r > 0$, then $s(G) = 2^r$. -/
theorem twoTorsionCard_eq_two_pow_of_addEquiv {G A : Type*} [AddCommGroup G] [AddCommGroup A]
    [Finite G] [Finite A] {r : ℕ} {k : Fin r → ℕ} (hk : ∀ i, 0 < k i)
    (hA : Odd (Nat.card A)) (e : G ≃+ ((i : Fin r) → ZMod (2 ^ k i)) × A) :
    twoTorsionCard G = 2 ^ r := by
  rw [twoTorsionCard_eq_pow_pRank, AddCommGroup.pRank_congr e 2, AddCommGroup.pRank_prod,
    AddCommGroup.pRank_pi]
  have hA2 : AddCommGroup.pRank A 2 = 0 := by
    by_contra hne
    have hdvd : 2 ∣ Nat.card A := by
      have hc := AddCommGroup.card_torsionBy_prime_eq_pow_pRank (G := A) Nat.prime_two
      have hd := AddSubgroup.card_addSubgroup_dvd_card (AddSubgroup.torsionBy A (2 : ℤ))
      change Nat.card (AddSubgroup.torsionBy A ((2 : ℕ) : ℤ)) ∣ Nat.card A at hd
      rw [hc] at hd
      exact dvd_trans (dvd_pow_self 2 hne) hd
    exact (Nat.not_even_iff_odd.mpr hA) (even_iff_two_dvd.mpr hdvd)
  have hsum : (∑ i : Fin r, AddCommGroup.pRank (ZMod (2 ^ k i)) 2) = r := by
    have hterm : ∀ i : Fin r, AddCommGroup.pRank (ZMod (2 ^ k i)) 2 = 1 := by
      intro i
      have : NeZero (2 ^ k i) := ⟨pow_ne_zero _ two_ne_zero⟩
      rw [AddCommGroup.pRank_zmod Nat.prime_two,
        ite_eq_left_iff.mpr (fun h ↦ absurd (dvd_pow_self 2 (Nat.ne_of_gt (hk i))) h)]
    simp [hterm]
  rw [hsum, hA2, add_zero]

/-! ### 4. Prime-multiple triviality characterizations and Theorem 3.1 -/

section PrimeAndTrivial

variable (G : Type*) [AddCommGroup G]

private def zmodAddEquivOfEq {a b : ℕ} (h : a = b) : ZMod a ≃+ ZMod b := by
  subst h
  exact AddEquiv.refl _

/-- For $n \in \mathbb{N}$, $nG = \{0\}$ iff $n \cdot x = 0$ for all $x \in G$. -/
theorem nsmulSubgroup_eq_bot_iff {n : ℕ} :
    AddCommGroup.nsmulSubgroup G n = ⊥ ↔ ∀ x : G, n • x = 0 := by
  simp [AddSubgroup.eq_bot_iff_forall, AddCommGroup.mem_nsmulSubgroup_iff]

/-- For a prime $p$ and finite abelian group $G$, $pG = \{0\}$ iff $G$ is an elementary abelian
$p$-group (isomorphic to $C_p^r$ for some $r$). -/
theorem nsmulSubgroup_prime_eq_bot_iff_addEquiv [Finite G] {p : ℕ} (hp : p.Prime) :
    AddCommGroup.nsmulSubgroup G p = ⊥ ↔ ∃ r : ℕ, Nonempty (G ≃+ (Fin r → ZMod p)) := by
  constructor
  · intro hbot
    rw [nsmulSubgroup_eq_bot_iff] at hbot
    obtain ⟨ι, q, e, hfin, hq, he, ⟨iso⟩⟩ :=
      AddCommGroup.exists_pi_zmod_prime_pow_pos_addEquiv G
    have : Finite ι := hfin
    obtain ⟨r, ⟨er⟩⟩ := Finite.exists_equiv_fin ι
    have hqe : ∀ i : ι, q i ^ e i = p := by
      intro i
      classical
      let x : ∀ j : ι, ZMod (q j ^ e j) := Pi.single i (1 : ZMod (q i ^ e i))
      have hx := congr_arg (fun g ↦ iso g i) (hbot (iso.symm x))
      have hp0 : (p : ZMod (q i ^ e i)) = 0 := by
        simpa [x, map_nsmul, AddEquiv.apply_symm_apply] using hx
      have hdvd : q i ^ e i ∣ p := (ZMod.natCast_eq_zero_iff p (q i ^ e i)).mp hp0
      have hne1 : q i ^ e i ≠ 1 := (one_lt_pow₀ (hq i).one_lt (he i).ne').ne'
      exact ((Nat.dvd_prime hp).mp hdvd).resolve_left hne1
    let hpi : ((i : ι) → ZMod (q i ^ e i)) ≃+ (Fin r → ZMod p) :=
      { toFun := fun f k ↦ zmodAddEquivOfEq (hqe (er.symm k)) (f (er.symm k))
        invFun := fun g i ↦ (zmodAddEquivOfEq (hqe i)).symm (g (er i))
        left_inv := fun f ↦ by
          funext i
          have haux : ∀ j (_ : j = i) (h1 : q i ^ e i = p) (h2 : q j ^ e j = p),
              (zmodAddEquivOfEq h1).symm (zmodAddEquivOfEq h2 (f j)) = f i := by
            rintro j rfl _ _; simp
          exact haux (er.symm (er i)) (er.symm_apply_apply i) _ _
        right_inv := fun g ↦ by
          funext k
          simp
        map_add' := fun f₁ f₂ ↦ by
          funext k
          simp }
    exact ⟨r, ⟨iso.trans hpi⟩⟩
  · rintro ⟨r, ⟨iso⟩⟩
    rw [nsmulSubgroup_eq_bot_iff]
    intro x
    apply iso.injective
    funext i
    rw [map_nsmul, map_zero, Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul,
      ZMod.natCast_self, zero_mul]

/-- For a prime $p$ and finite abelian group $G$, $pG = G$ iff $p \nmid |G|$. -/
theorem nsmulSubgroup_prime_eq_top_iff [Finite G] {p : ℕ} (hp : p.Prime) :
    AddCommGroup.nsmulSubgroup G p = ⊤ ↔ ¬ p ∣ Nat.card G := by
  have hmul := AddCommGroup.card_nsmulSubgroup_mul_card_torsionBy G p
  have htor := AddCommGroup.card_torsionBy_prime_eq_pow_pRank (G := G) hp
  rw [htor] at hmul
  have hpos : 0 < Nat.card G := Nat.card_pos
  constructor
  · intro htop hdvd
    rw [htop, AddSubgroup.card_top] at hmul
    have hpow : p ^ AddCommGroup.pRank G p = 1 :=
      Nat.eq_of_mul_eq_mul_left hpos (by simpa using hmul)
    have hr : AddCommGroup.pRank G p = 0 := by
      by_contra hne
      have : 1 < p ^ AddCommGroup.pRank G p := one_lt_pow₀ hp.one_lt hne
      omega
    have : Fintype G := Fintype.ofFinite G
    have : Fact p.Prime := ⟨hp⟩
    have hdvd' : p ∣ Fintype.card G := by simpa [Nat.card_eq_fintype_card] using hdvd
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hdvd'
    have hxtor : x ∈ AddSubgroup.torsionBy G (p : ℤ) := by
      change (p : ℤ) • x = 0
      rw [natCast_zsmul, ← addOrderOf_dvd_iff_nsmul_eq_zero, hx]
    have hx0 : (⟨x, hxtor⟩ : AddSubgroup.torsionBy G (p : ℤ)) ≠ 0 := by
      intro h
      have hval : x = 0 := congr_arg Subtype.val h
      rw [hval, addOrderOf_zero] at hx
      exact hp.ne_one hx.symm
    have : Fintype (AddSubgroup.torsionBy G (p : ℤ)) := Fintype.ofFinite _
    have hcard_one : Fintype.card (AddSubgroup.torsionBy G (p : ℤ)) = 1 := by
      rw [← Nat.card_eq_fintype_card, htor, hr, pow_zero]
    have hsub : Subsingleton (AddSubgroup.torsionBy G (p : ℤ)) :=
      Fintype.card_le_one_iff_subsingleton.mp hcard_one.le
    exact hx0 (Subsingleton.elim _ _)
  · intro hndvd
    have hcard_tor : Nat.card (AddSubgroup.torsionBy G (p : ℤ)) = 1 := by
      have hd := AddSubgroup.card_addSubgroup_dvd_card (AddSubgroup.torsionBy G (p : ℤ))
      rw [htor] at hd
      by_contra hne
      have hr : AddCommGroup.pRank G p ≠ 0 := by
        intro h0
        apply hne
        rw [htor, h0, pow_zero]
      exact hndvd (dvd_trans (dvd_pow_self p hr) hd)
    rw [hcard_tor] at htor
    rw [← htor, mul_one] at hmul
    exact AddSubgroup.eq_top_of_card_eq _ hmul

/-- Theorem 3.1 (a): For $H = \{0\}$, $\Gamma_{G,\{0\}}$ is the null graph on $G$. -/
theorem subgroupSumGraph_bot : subgroupSumGraph G ⊥ = ⊥ := by
  ext x y
  simp [add_eq_zero_iff_eq_neg]

/-- Theorem 3.1 (a): For $H = \{0\}$, distinct $x, y \in G$ are adjacent in $\Gamma^+_{G,\{0\}}$ iff
$y = -x$ and $2x \neq 0$. -/
theorem extendedSubgroupSumGraph_bot_adj {x y : G} :
    (extendedSubgroupSumGraph G ⊥).Adj x y ↔ y = -x ∧ (2 : ℤ) • x ≠ 0 := by
  rw [extendedSubgroupSumGraph_adj, AddSubgroup.mem_bot, add_eq_zero_iff_eq_neg, two_zsmul]
  constructor
  · rintro ⟨hne, hxy⟩
    have hyx : y = -x := by rw [hxy, neg_neg]
    refine ⟨hyx, fun h ↦ hne ?_⟩
    rw [hyx]
    exact (neg_eq_iff_add_eq_zero.mpr h).symm
  · rintro ⟨rfl, h2⟩
    refine ⟨fun h ↦ h2 ?_, (neg_neg x).symm⟩
    exact neg_eq_iff_add_eq_zero.mp h.symm

/-- Theorem 3.1 (b): For $H = G$, $\Gamma^+_{G,G}$ is the complete graph on $G$. -/
theorem extendedSubgroupSumGraph_top : extendedSubgroupSumGraph G ⊤ = ⊤ := by
  ext x y
  simp

/-- Theorem 3.1 (b): For $H = G$, $x, y \in G$ are adjacent in $\Gamma_{G,G}$ iff $x \neq y$ and
$y \neq -x$. -/
theorem subgroupSumGraph_top_adj {x y : G} :
    (subgroupSumGraph G ⊤).Adj x y ↔ x ≠ y ∧ y ≠ -x := by
  simp only [subgroupSumGraph_adj, AddSubgroup.mem_top, true_and, ne_eq, add_eq_zero_iff_eq_neg]
  rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero]

/-- For every subgroup $H \le G$, $\Gamma_{G,H}$ is obtained from $\Gamma^+_{G,H}$ by deleting the
partial matching of edges $\{x, -x\}$ for $x \in G$ with $2x \neq 0$. -/
theorem subgroupSumGraph_eq_deleteEdges (H : AddSubgroup G) :
    subgroupSumGraph G H =
      (extendedSubgroupSumGraph G H).deleteEdges
        {e | ∃ x : G, (2 : ℤ) • x ≠ 0 ∧ e = s(x, -x)} := by
  ext u v
  simp only [subgroupSumGraph_adj, SimpleGraph.deleteEdges_adj, extendedSubgroupSumGraph_adj,
    Set.mem_ofPred_eq, Sym2.eq_iff]
  constructor
  · rintro ⟨hne, hH, hne0⟩
    refine ⟨⟨hne, hH⟩, ?_⟩
    rintro ⟨x, _, h | h⟩
    · rcases h with ⟨rfl, rfl⟩
      exact hne0 (add_neg_cancel _)
    · rcases h with ⟨rfl, rfl⟩
      exact hne0 (neg_add_cancel _)
  · rintro ⟨⟨hne, hH⟩, hdel⟩
    refine ⟨hne, hH, fun h0 ↦ hdel ?_⟩
    have huv : v = -u := eq_neg_of_add_eq_zero_right h0
    refine ⟨u, ?_, Or.inl ⟨rfl, huv⟩⟩
    intro h2
    apply hne
    rw [huv]
    exact (neg_eq_iff_add_eq_zero.mpr (by simpa [two_zsmul] using h2)).symm

end PrimeAndTrivial

/-! ### 5. Coset Types 1, 2, 3 and their counts -/

section CosetTypes

variable {G : Type*} [AddCommGroup G] (H : AddSubgroup G)

/-- A coset $q \in G / H$ has Type 1 iff $2q \neq 0$ in $G / H$ (i.e., $H + a \neq H - a$). -/
def IsType1Coset (q : G ⧸ H) : Prop :=
  (2 : ℤ) • q ≠ 0

/-- Definitional unfolding of `IsType1Coset`. -/
theorem isType1Coset_def (q : G ⧸ H) : IsType1Coset H q ↔ (2 : ℤ) • q ≠ 0 := by rfl

/-- A coset $H + a$ has Type 1 iff $2a \notin H$. -/
@[simp, grind =]
theorem isType1Coset_mk_iff (a : G) :
    IsType1Coset H (a : G ⧸ H) ↔ (2 : ℤ) • a ∉ H := by
  rw [IsType1Coset, ← QuotientAddGroup.mk_zsmul, ne_eq, QuotientAddGroup.eq_zero_iff]

/-- A coset $q \in G / H$ has Type 2 iff $2q = 0$ in $G / H$ and $q$ contains no solution of
$2x = 0$ in $G$. -/
def IsType2Coset (q : G ⧸ H) : Prop :=
  (2 : ℤ) • q = 0 ∧ ¬ ∃ x : G, (x : G ⧸ H) = q ∧ (2 : ℤ) • x = 0

/-- Definitional unfolding of `IsType2Coset`. -/
theorem isType2Coset_def (q : G ⧸ H) :
    IsType2Coset H q ↔ (2 : ℤ) • q = 0 ∧ ¬ ∃ x : G, (x : G ⧸ H) = q ∧ (2 : ℤ) • x = 0 := by
  rfl

/-- Characterization of Type 2 cosets. -/
@[simp, grind =]
theorem isType2Coset_iff {q : G ⧸ H} :
    IsType2Coset H q ↔ (2 : ℤ) • q = 0 ∧ ∀ x : G, (x : G ⧸ H) = q → (2 : ℤ) • x ≠ 0 := by
  simp [IsType2Coset]

/-- A coset $q \in G / H$ has Type 3 iff $2q = 0$ in $G / H$ and $q$ contains a solution of
$2x = 0$ in $G$. -/
def IsType3Coset (q : G ⧸ H) : Prop :=
  (2 : ℤ) • q = 0 ∧ ∃ x : G, (x : G ⧸ H) = q ∧ (2 : ℤ) • x = 0

/-- Definitional unfolding of `IsType3Coset`. -/
theorem isType3Coset_def (q : G ⧸ H) :
    IsType3Coset H q ↔ (2 : ℤ) • q = 0 ∧ ∃ x : G, (x : G ⧸ H) = q ∧ (2 : ℤ) • x = 0 := by
  rfl

/-- A coset $q \in G / H$ has Type 3 iff it contains at least one element of $S(G)$. -/
@[simp, grind =]
theorem isType3Coset_iff {q : G ⧸ H} :
    IsType3Coset H q ↔ ∃ x : G, (x : G ⧸ H) = q ∧ (2 : ℤ) • x = 0 := by
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨x, rfl, hx⟩
    exact ⟨by rw [← QuotientAddGroup.mk_zsmul, hx]; rfl, x, rfl, hx⟩

/-- Every coset $q \in G / H$ is either Type 1, Type 2, or Type 3. -/
theorem isType1_or_isType2_or_isType3 (q : G ⧸ H) :
    IsType1Coset H q ∨ IsType2Coset H q ∨ IsType3Coset H q := by
  by_cases h1 : (2 : ℤ) • q = 0
  · by_cases h3 : ∃ x : G, (x : G ⧸ H) = q ∧ (2 : ℤ) • x = 0
    · exact Or.inr (Or.inr ⟨h1, h3⟩)
    · exact Or.inr (Or.inl ⟨h1, h3⟩)
  · exact Or.inl h1

/-- The number $m_1$ of Type 1 cosets of $H$ in $G$. -/
noncomputable def type1CosetCount : ℕ :=
  Nat.card {q : G ⧸ H // IsType1Coset H q}

/-- Definitional unfolding of `type1CosetCount`. -/
theorem type1CosetCount_def :
    type1CosetCount H = Nat.card {q : G ⧸ H // IsType1Coset H q} := by rfl

/-- The number $m_2$ of Type 2 cosets of $H$ in $G$. -/
noncomputable def type2CosetCount : ℕ :=
  Nat.card {q : G ⧸ H // IsType2Coset H q}

/-- Definitional unfolding of `type2CosetCount`. -/
theorem type2CosetCount_def :
    type2CosetCount H = Nat.card {q : G ⧸ H // IsType2Coset H q} := by rfl

/-- The number $m_3$ of Type 3 cosets of $H$ in $G$. -/
noncomputable def type3CosetCount : ℕ :=
  Nat.card {q : G ⧸ H // IsType3Coset H q}

/-- Definitional unfolding of `type3CosetCount`. -/
theorem type3CosetCount_def :
    type3CosetCount H = Nat.card {q : G ⧸ H // IsType3Coset H q} := by rfl

end CosetTypes

end Papers.arxiv_2111_05748

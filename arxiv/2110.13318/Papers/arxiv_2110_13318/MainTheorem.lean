module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "Generalizing the
   Lehmer's totient problem", arXiv:2110.13318, https://arxiv.org/abs/2110.13318. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13318.AbelianPGroup
public import Papers.arxiv_2110_13318.LehmerGroup

import PaperLib.GroupTheory.Automorphism.Outer
import PaperLib.GroupTheory.FiniteAbelian.HillarRhea

/-!
# Classification of Finite Groups Satisfying $|\mathrm{Aut}(G)| \mid |G| - 1$

This module formalizes Theorem 1.1 and its proof from Marius Tărnăuceanu's *Generalizing the
Lehmer's totient problem* (`arXiv:2110.13318v1`) under standard Lean axioms, building on
`Papers.arxiv_2110_13318.LehmerGroup`, `Papers.arxiv_2110_13318.AbelianPGroup`,
`PaperLib.GroupTheory.Automorphism.Outer`, and
`PaperLib.GroupTheory.FiniteAbelian.HillarRhea`:

1. **Abelianness step**: every finite group $G$ satisfying `IsAutLehmerGroup G` has
   $Z(G) = \top$ (`center_eq_top_of_isAutLehmerGroup`, `isMulCommutative_of_isAutLehmerGroup`)
   via $G / Z(G) \simeq_* \mathrm{Inn}(G) \le \mathrm{Aut}(G)$.
2. **Primary decomposition and cyclicity**: decomposing `Additive G` into its prime-primary
   components, `AddCommGroup.card_addAut_eq_prod_primaryComponent` and Corollary 2.2 imply
   $G_{(p)} \simeq_+ \mathbb{Z}_p$ for each prime $p \mid |G|$, hence `IsCyclic G`
   (`isCyclic_of_isAutLehmerGroup`).
3. **Main classification theorem (Theorem 1.1)**:
   - Repaired equivalence for nontrivial finite groups
     (`isAutLehmerGroup_iff_isCyclic_and_prime_or_lehmer`).
   - Exact unconditional characterizations for all finite groups
     (`isAutLehmerGroup_iff_subsingleton_or`,
     `isAutLehmerGroup_iff_isCyclic_and_eq_one_or_prime_or_lehmer`).
   - Conditional prime-order equivalences assuming `LehmerTotientProblem`.
   - Trivial-group counterexamples (`PUnit`, `Multiplicative (ZMod 1)`) and non-degenerate
     witnesses (`Multiplicative (ZMod 5)`, `Multiplicative (ZMod 2 × ZMod 4)`).

## Main declarations

- `center_eq_top_of_isAutLehmerGroup`, `isMulCommutative_of_isAutLehmerGroup`,
  `isCyclic_of_isAutLehmerGroup`.
- `isAutLehmerGroup_iff_isCyclic_and_prime_or_lehmer`,
  `isAutLehmerGroup_iff_subsingleton_or`,
  `isAutLehmerGroup_iff_isCyclic_and_eq_one_or_prime_or_lehmer`,
  `isAutLehmerGroup_iff_isCyclic_and_prime_of_lehmerTotientProblem`,
  `isAutLehmerGroup_iff_subsingleton_or_of_lehmerTotientProblem`.
- `isAutLehmerGroup_punit_and_not_prime_or_lehmer`,
  `isAutLehmerGroup_multiplicative_zmod_one_and_not_prime_or_lehmer`,
  `isAutLehmerGroup_multiplicative_zmod_five`,
  `card_addAut_zmod_two_prod_zmod_four_eq_eight`,
  `not_isAutLehmerGroup_multiplicative_zmod_two_prod_zmod_four`.

## Source correspondence

- `main.tex` (`arXiv:2110.13318v1`):
  - Section 1, Theorem 1.1 (lines 63–65) and Section 2, Proof of Theorem 1.1 (lines 105–115):
    `center_eq_top_of_isAutLehmerGroup`, `isMulCommutative_of_isAutLehmerGroup`,
    `isCyclic_of_isAutLehmerGroup`, `isAutLehmerGroup_iff_isCyclic_and_prime_or_lehmer`,
    `isAutLehmerGroup_iff_subsingleton_or`,
    `isAutLehmerGroup_iff_isCyclic_and_eq_one_or_prime_or_lehmer`,
    `isAutLehmerGroup_punit_and_not_prime_or_lehmer`,
    `isAutLehmerGroup_multiplicative_zmod_one_and_not_prime_or_lehmer`.

## Formalization Notes

The forward implication of Theorem 1.1 (lines 63–65) omits excluding the trivial group
$|G| = 1$: any trivial group satisfies $|\mathrm{Aut}(G)| \mid |G| - 1 = 0$ and is cyclic, yet
$|G| = 1$ is neither prime nor a Lehmer number. Both `[Nontrivial G]`-repaired and unconditional
classifications are proved alongside `PUnit` and `Multiplicative (ZMod 1)` counterexamples
(`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2110_13318

/-! ### Proof of the Main Classification Theorem -/

section MainClassification

/-- Every finite group $G$ satisfying $|\mathrm{Aut}(G)| \mid |G| - 1$ has trivial central
quotient $Z(G) = \top$: otherwise any prime dividing $|G / Z(G)|$ would divide both
$|\mathrm{Aut}(G)|$ (via $G / Z(G) \simeq_* \mathrm{Inn}(G) \le \mathrm{Aut}(G)$) and $|G|$,
contradicting $|\mathrm{Aut}(G)| \mid |G| - 1$. -/
theorem center_eq_top_of_isAutLehmerGroup {G : Type*} [Group G] [Finite G]
    (h : IsAutLehmerGroup G) : Subgroup.center G = ⊤ := by
  by_contra hcenter
  have hnt : Nontrivial (G ⧸ Subgroup.center G) := by
    rw [nontrivial_iff]
    by_contra hsub
    push Not at hsub
    apply hcenter
    rw [eq_top_iff]
    intro g _
    have h1 : (g : G ⧸ Subgroup.center G) = 1 := hsub (g : G ⧸ Subgroup.center G) 1
    exact (QuotientGroup.eq_one_iff g).mp h1
  have hcard_gt : 1 < Nat.card (G ⧸ Subgroup.center G) := Finite.one_lt_card
  let p : ℕ := (Nat.card (G ⧸ Subgroup.center G)).minFac
  have hp : p.Prime := Nat.minFac_prime hcard_gt.ne'
  have hp_quot : p ∣ Nat.card (G ⧸ Subgroup.center G) := Nat.minFac_dvd _
  have hquot_inn :
      Nat.card (G ⧸ Subgroup.center G) = Nat.card (MulAut.innerAut G) :=
    Nat.card_congr (MulAut.quotientCenterMulEquivInnerAut G).toEquiv
  have hinn_aut : Nat.card (MulAut.innerAut G) ∣ Nat.card (MulAut G) :=
    Subgroup.card_subgroup_dvd_card (MulAut.innerAut G)
  have hp_aut : p ∣ Nat.card (MulAut G) := hp_quot.trans (hquot_inn ▸ hinn_aut)
  have hp_sub : p ∣ Nat.card G - 1 := hp_aut.trans (isAutLehmerGroup_iff.mp h)
  have hquot_card : Nat.card (G ⧸ Subgroup.center G) ∣ Nat.card G :=
    ⟨Nat.card (Subgroup.center G),
      Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)⟩
  have hp_card : p ∣ Nat.card G := hp_quot.trans hquot_card
  have hp_one : p ∣ 1 := (Nat.dvd_sub_iff_right Nat.card_pos hp_card).mp hp_sub
  exact hp.not_dvd_one hp_one

/-- Every finite group $G$ satisfying $|\mathrm{Aut}(G)| \mid |G| - 1$ is commutative. -/
theorem isMulCommutative_of_isAutLehmerGroup {G : Type*} [Group G] [Finite G]
    (h : IsAutLehmerGroup G) : IsMulCommutative G :=
  Subgroup.center_eq_top_iff.mp (center_eq_top_of_isAutLehmerGroup h)

private lemma isAddCyclic_pi_finset {ι : Type*} (B : ι → Type*) [∀ i, AddGroup (B i)]
    (s : Finset ι) (hcyc : ∀ i ∈ s, IsAddCyclic (B i))
    (hcop : Set.Pairwise (s : Set ι) fun i j ↦ Nat.Coprime (Nat.card (B i)) (Nat.card (B j))) :
    IsAddCyclic (∀ i : s, B i.1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : Subsingleton (∀ i : (∅ : Finset ι), B i.1) :=
      ⟨fun _ _ ↦ funext fun ⟨_, hi⟩ ↦ nomatch hi⟩
    exact isAddCyclic_of_subsingleton
  | @insert a s ha ih =>
    let split : (∀ i : (insert a s : Finset ι), B i.1) ≃+ B a × (∀ i : s, B i.1) :=
      { toFun := fun f ↦ (f ⟨a, Finset.mem_insert_self a s⟩,
          fun j ↦ f ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
        invFun := fun p i ↦
          if hi : i.1 = a then cast (congrArg B hi.symm) p.1
          else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hi⟩
        left_inv := fun f ↦ funext fun ⟨i, hi⟩ ↦ by
          dsimp only
          split_ifs with hia
          · subst hia; rfl
          · rfl
        right_inv := fun ⟨x, g⟩ ↦ Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by
          have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
          simp [hja])
        map_add' := fun _ _ ↦ rfl }
    have ha_cyc : IsAddCyclic (B a) := hcyc a (Finset.mem_insert_self a s)
    have hs_cyc : IsAddCyclic (∀ i : s, B i.1) :=
      ih (fun i hi ↦ hcyc i (Finset.mem_insert_of_mem hi))
        (hcop.mono fun _ hi ↦ Finset.mem_insert_of_mem hi)
    have hcop_as : Nat.Coprime (Nat.card (B a)) (Nat.card (∀ i : s, B i.1)) := by
      rw [Nat.card_pi]
      exact Nat.Coprime.prod_right fun j _ ↦
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem j.2) (fun h ↦ ha (h ▸ j.2))
    exact split.symm.isAddCyclic.mp (AddGroup.isAddCyclic_prod_iff.mpr ⟨ha_cyc, hs_cyc, hcop_as⟩)

/-- Every finite group $G$ satisfying $|\mathrm{Aut}(G)| \mid |G| - 1$ is cyclic: $G$ is abelian,
and each prime-power primary component $G_{(p)}$ satisfies $p \nmid |\mathrm{Aut}(G_{(p)})|$ and
hence $G_{(p)} \cong \mathbb{Z}_p$, so $G \cong \prod_p \mathbb{Z}_p$ is cyclic. -/
theorem isCyclic_of_isAutLehmerGroup {G : Type*} [Group G] [Finite G]
    (h : IsAutLehmerGroup G) : IsCyclic G := by
  have hcomm := isMulCommutative_of_isAutLehmerGroup h
  let _ : CommGroup G := { ‹Group G› with mul_comm := hcomm.is_comm.comm }
  have hcard_eq : Nat.card (Additive G) = Nat.card G := Nat.card_congr Additive.toMul
  have haut_eq : Nat.card (AddAut (Additive G)) = Nat.card (MulAut G) :=
    (Nat.card_congr ((AddAutAdditive G).toEquiv.trans Additive.toMul).symm).symm
  have hdvd_add : Nat.card (AddAut (Additive G)) ∣ Nat.card (Additive G) - 1 := by
    rw [haut_eq, hcard_eq]
    exact isAutLehmerGroup_iff.mp h
  have hprod_aut := AddCommGroup.card_addAut_eq_prod_primaryComponent (Additive G)
  have hcomp_iso : ∀ p ∈ (Nat.card (Additive G)).primeFactors,
      Nonempty (AddCommGroup.primaryComponent (Additive G) p ≃+ ZMod p) := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ Nat.card (Additive G) := Nat.dvd_of_mem_primeFactors hp_mem
    have hp_ndvd_sub : ¬ p ∣ Nat.card (Additive G) - 1 := fun hd ↦
      hp.not_dvd_one ((Nat.dvd_sub_iff_right Nat.card_pos hp_dvd).mp hd)
    have hp_ndvd_aut : ¬ p ∣ Nat.card (AddAut (Additive G)) :=
      fun hd ↦ hp_ndvd_sub (hd.trans hdvd_add)
    have hp_ndvd_comp :
        ¬ p ∣ Nat.card (AddAut (AddCommGroup.primaryComponent (Additive G) p)) := by
      intro hd
      apply hp_ndvd_aut
      rw [hprod_aut]
      exact hd.trans (Finset.dvd_prod_of_mem _ hp_mem)
    have hcard_comp : Nat.card (AddCommGroup.primaryComponent (Additive G) p) =
        p ^ (Nat.card (Additive G)).factorization p :=
      TauCeti.AddCommGroup.natCard_primaryComponent (Additive G) hp
    have hval_pos : 1 ≤ (Nat.card (Additive G)).factorization p :=
      hp.factorization_pos_of_dvd Nat.card_pos.ne' hp_dvd
    have hcard_gt : 1 < Nat.card (AddCommGroup.primaryComponent (Additive G) p) := by
      rw [hcard_comp]
      exact one_lt_pow₀ hp.one_lt (by omega)
    have : Nontrivial (AddCommGroup.primaryComponent (Additive G) p) :=
      Finite.one_lt_card_iff_nontrivial.mp hcard_gt
    have hp_comp : IsAddPGroup p (AddCommGroup.primaryComponent (Additive G) p) :=
      IsAddPGroup.of_card_dvd_pow (n := (Nat.card (Additive G)).factorization p) hcard_comp.dvd
    exact nonempty_addEquiv_zmod_prime_of_not_dvd_card_addAut hp hp_comp hp_ndvd_comp
  have hcyc_pi : IsAddCyclic
      (∀ p : (Nat.card (Additive G)).primeFactors,
        AddCommGroup.primaryComponent (Additive G) p.1) := by
    let B : (Nat.card (Additive G)).primeFactors → Type _ :=
      fun p ↦ AddCommGroup.primaryComponent (Additive G) p.1
    have hcyc_each : ∀ p ∈ (Finset.univ : Finset (Nat.card (Additive G)).primeFactors),
        IsAddCyclic (B p) := by
      intro p _
      obtain ⟨ep⟩ := hcomp_iso p.1 p.2
      have : NeZero p.1 := ⟨(Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
      exact ep.symm.isAddCyclic.mp inferInstance
    have hcop_each : Set.Pairwise (Finset.univ : Finset (Nat.card (Additive G)).primeFactors)
        fun p q ↦ Nat.Coprime (Nat.card (B p)) (Nat.card (B q)) := by
      intro p _ q _ hpq
      have hp' := Nat.prime_of_mem_primeFactors p.2
      have hq' := Nat.prime_of_mem_primeFactors q.2
      obtain ⟨ep⟩ := hcomp_iso p.1 p.2
      obtain ⟨eq⟩ := hcomp_iso q.1 q.2
      have : NeZero p.1 := ⟨hp'.ne_zero⟩
      have : NeZero q.1 := ⟨hq'.ne_zero⟩
      rw [Nat.card_congr ep.toEquiv, Nat.card_congr eq.toEquiv, Nat.card_zmod, Nat.card_zmod]
      exact (Nat.coprime_primes hp' hq').mpr (Subtype.coe_ne_coe.mpr hpq)
    let full : (∀ p : (Nat.card (Additive G)).primeFactors, B p) ≃+
        ∀ p : (Finset.univ : Finset (Nat.card (Additive G)).primeFactors), B p.1 :=
      { toFun := fun f p ↦ f p.1
        invFun := fun g p ↦ g ⟨p, Finset.mem_univ p⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    exact full.symm.isAddCyclic.mp (isAddCyclic_pi_finset B Finset.univ hcyc_each hcop_each)
  have hcyc_add : IsAddCyclic (Additive G) :=
    (TauCeti.AddCommGroup.primaryDecomposition (Additive G)).isAddCyclic.mp hcyc_pi
  exact isAddCyclic_additive_iff.mp hcyc_add

/-- **Main classification theorem (repaired under `[Nontrivial G]`)**: a nontrivial finite group
$G$ satisfies $|\mathrm{Aut}(G)| \mid |G| - 1$ if and only if $G$ is cyclic and $|G|$ is either a
prime or a Lehmer number. -/
theorem isAutLehmerGroup_iff_isCyclic_and_prime_or_lehmer
    {G : Type*} [Group G] [Finite G] [Nontrivial G] :
    IsAutLehmerGroup G ↔
      IsCyclic G ∧ ((Nat.card G).Prime ∨ IsLehmerNumber (Nat.card G)) := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hord⟩ ↦ isAutLehmerGroup_of_isCyclic_of_prime_or_lehmer hord⟩
  have hcyc := isCyclic_of_isAutLehmerGroup h
  have h2 : 2 ≤ Nat.card G := Finite.one_lt_card
  exact ⟨hcyc, (isAutLehmerGroup_of_isCyclic_iff h2).mp h⟩

/-- **Unconditional classification for arbitrary finite groups (disjunctive form)**: a finite
group $G$ satisfies $|\mathrm{Aut}(G)| \mid |G| - 1$ if and only if $G$ is trivial
(`Subsingleton G`) or $G$ is cyclic of prime or Lehmer order. -/
theorem isAutLehmerGroup_iff_subsingleton_or {G : Type*} [Group G] [Finite G] :
    IsAutLehmerGroup G ↔
      Subsingleton G ∨ (IsCyclic G ∧ ((Nat.card G).Prime ∨ IsLehmerNumber (Nat.card G))) := by
  by_cases hsub : Subsingleton G
  · exact ⟨fun _ ↦ Or.inl hsub, fun _ ↦ isAutLehmerGroup_of_subsingleton G⟩
  · have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
    rw [isAutLehmerGroup_iff_isCyclic_and_prime_or_lehmer]
    exact ⟨Or.inr, fun h ↦ h.resolve_left hsub⟩

/-- **Unconditional classification for arbitrary finite groups (cyclic-order form)**: a finite
group $G$ satisfies $|\mathrm{Aut}(G)| \mid |G| - 1$ if and only if $G$ is cyclic and $|G| = 1$,
$|G|$ is prime, or $|G|$ is a Lehmer number. -/
theorem isAutLehmerGroup_iff_isCyclic_and_eq_one_or_prime_or_lehmer
    {G : Type*} [Group G] [Finite G] :
    IsAutLehmerGroup G ↔
      IsCyclic G ∧ (Nat.card G = 1 ∨ (Nat.card G).Prime ∨ IsLehmerNumber (Nat.card G)) := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hord⟩ ↦ ?_⟩
  · have hcyc := isCyclic_of_isAutLehmerGroup h
    exact ⟨hcyc, isAutLehmerGroup_of_isCyclic_iff_eq_one_or.mp h⟩
  · exact isAutLehmerGroup_of_isCyclic_iff_eq_one_or.mpr hord

/-- Conditional prime-order characterization assuming `LehmerTotientProblem`: if no Lehmer number
exists, then a nontrivial finite group $G$ satisfies $|\mathrm{Aut}(G)| \mid |G| - 1$ if and only
if $G$ is cyclic of prime order. -/
theorem isAutLehmerGroup_iff_isCyclic_and_prime_of_lehmerTotientProblem
    (hL : LehmerTotientProblem) {G : Type*} [Group G] [Finite G] [Nontrivial G] :
    IsAutLehmerGroup G ↔ IsCyclic G ∧ (Nat.card G).Prime := by
  rw [lehmerTotientProblem_iff] at hL
  rw [isAutLehmerGroup_iff_isCyclic_and_prime_or_lehmer]
  simp only [hL (Nat.card G), or_false]

/-- Unconditional form under `LehmerTotientProblem`: if no Lehmer number exists, a finite group
$G$ satisfies $|\mathrm{Aut}(G)| \mid |G| - 1$ if and only if $G$ is trivial or cyclic of prime
order. -/
theorem isAutLehmerGroup_iff_subsingleton_or_of_lehmerTotientProblem
    (hL : LehmerTotientProblem) {G : Type*} [Group G] [Finite G] :
    IsAutLehmerGroup G ↔ Subsingleton G ∨ (IsCyclic G ∧ (Nat.card G).Prime) := by
  rw [lehmerTotientProblem_iff] at hL
  rw [isAutLehmerGroup_iff_subsingleton_or]
  simp only [hL (Nat.card G), or_false]

/-- Trivial-group counterexample (`PUnit`) to the unguarded claim that every finite group
satisfying $|\mathrm{Aut}(G)| \mid |G| - 1$ has prime or Lehmer order: `PUnit` satisfies
`IsAutLehmerGroup` and is cyclic, yet $|\mathrm{PUnit}| = 1$ is neither prime nor a Lehmer
number. -/
theorem isAutLehmerGroup_punit_and_not_prime_or_lehmer :
    IsAutLehmerGroup PUnit ∧ IsCyclic PUnit ∧
      ¬ ((Nat.card PUnit).Prime ∨ IsLehmerNumber (Nat.card PUnit)) := by
  refine ⟨isAutLehmerGroup_of_subsingleton PUnit, isCyclic_of_subsingleton, ?_⟩
  simp only [Nat.card_unique]
  rintro (hp | hl)
  · exact Nat.not_prime_one hp
  · exact not_isLehmerNumber_one hl

/-- Concrete cyclic order-$1$ counterexample `Multiplicative (ZMod 1)` satisfying
`IsAutLehmerGroup` without having prime or Lehmer order. -/
theorem isAutLehmerGroup_multiplicative_zmod_one_and_not_prime_or_lehmer :
    IsAutLehmerGroup (Multiplicative (ZMod 1)) ∧ IsCyclic (Multiplicative (ZMod 1)) ∧
      ¬ ((Nat.card (Multiplicative (ZMod 1))).Prime ∨
        IsLehmerNumber (Nat.card (Multiplicative (ZMod 1)))) := by
  have : Subsingleton (Multiplicative (ZMod 1)) :=
    Multiplicative.toAdd.subsingleton
  refine ⟨isAutLehmerGroup_of_subsingleton _, isCyclic_of_subsingleton, ?_⟩
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rintro (hp | hl)
  · exact Nat.not_prime_one hp
  · exact not_isLehmerNumber_one hl

/-- Concrete nontrivial witness: $\mathrm{Multiplicative}(\mathbb{Z}/5\mathbb{Z})$ is cyclic of
prime order $5$ and satisfies `IsAutLehmerGroup`. -/
theorem isAutLehmerGroup_multiplicative_zmod_five :
    IsAutLehmerGroup (Multiplicative (ZMod 5)) :=
  isAutLehmerGroup_multiplicative_zmod_of_prime (by decide : Nat.Prime 5)

/-- Concrete mixed-exponent witness for the automorphism formula:
$|\mathrm{AddAut}(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z})| = 8$. -/
theorem card_addAut_zmod_two_prod_zmod_four_eq_eight :
    Nat.card (AddAut (ZMod 2 × ZMod 4)) = 8 :=
  AddCommGroup.card_addAut_zmod_two_prod_zmod_four

/-- Concrete finite abelian $2$-group non-witness: $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z}
\times \mathbb{Z}/4\mathbb{Z})$ has automorphism group order $8$, which does not divide
$8 - 1 = 7$. -/
theorem not_isAutLehmerGroup_multiplicative_zmod_two_prod_zmod_four :
    ¬ IsAutLehmerGroup (Multiplicative (ZMod 2 × ZMod 4)) := by
  rw [isAutLehmerGroup_iff]
  have haut : Nat.card (MulAut (Multiplicative (ZMod 2 × ZMod 4))) = 8 := by
    have h1 : Nat.card (MulAut (Multiplicative (ZMod 2 × ZMod 4))) =
        Nat.card (AddAut (ZMod 2 × ZMod 4)) :=
      (Nat.card_congr (Multiplicative.ofAdd.trans
        (MulAutMultiplicative (ZMod 2 × ZMod 4)).symm.toEquiv)).symm
    rw [h1, card_addAut_zmod_two_prod_zmod_four_eq_eight]
  have hcard : Nat.card (Multiplicative (ZMod 2 × ZMod 4)) = 8 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  rw [haut, hcard]
  omega

end MainClassification

end Papers.arxiv_2110_13318

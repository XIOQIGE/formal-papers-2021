module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramesh Prasad Panda, Kamal Lochan Patra,
   Binod Kumar Sahoo, "On the minimum degree of power graphs of finite nilpotent groups",
   arXiv:2108.06088v1, https://arxiv.org/abs/2108.06088, DOI:
   https://doi.org/10.1080/00927872.2022.2098968. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import PaperLib.GroupTheory.PowerGraph.Basic
public import Mathlib.GroupTheory.Nilpotent

import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.LinearCombination

/-!
# Canonical Sylow-Component Decomposition for Finite Nilpotent Groups

This module builds the canonical Sylow-component decomposition API for finite nilpotent groups `G`
needed for the minimum degree analysis of power graphs of finite nilpotent groups:

1. **Unique Sylow subgroups and direct-product isomorphism**:
   establishes uniqueness of Sylow `p`-subgroups (`sylow_unique`), defines `sylowSubgroup G p`,
   and constructs `sylowDirectProductEquiv G` with single-coordinate and membership lemmas.
2. **Canonical Sylow projections `sylowProj`, `p`-components `sylowComp`, and partial Sylow
   products `sylowProdSubgroup`**:
   defines the endomorphisms `sylowProj I : G →* G` and `sylowComp p : G →* G` and the partial
   product subgroup `sylowProdSubgroup G I = (sylowProj I).range`, together with idempotence,
   disjoint factorization, commutation, cardinality, and direct-product isomorphism APIs.
3. **Support $\tau_x$, orders, cyclic subgroups, and maximal cyclic subgroups**:
   defines `sylowSupport x`, proves order and prime-power factorization identities, characterizes
   `x ∈ Subgroup.zpowers y`, `Subgroup.zpowers x = Subgroup.zpowers y`, `IsCyclic G`,
   `Group.IsMaximalCyclicSubgroup`, unique maximal cyclic subgroup containment, and minimum-order
   maximal cyclic subgroups coordinatewise across Sylow subgroups and partial products.
4. **Finite $p$-group structural helpers**:
   proves `exists_mem_center_orderOf_eq_prime_not_mem` and
   `exists_pow_prime_eq_of_not_isMaximalCyclicSubgroup`.

## Main declarations

- `Papers.arxiv_2108_06088.sylow_unique`, `Papers.arxiv_2108_06088.sylowSubgroup`,
  `Papers.arxiv_2108_06088.sylowSubgroup_def`,
  `Papers.arxiv_2108_06088.sylowSubgroup_eq_sylow`,
  `Papers.arxiv_2108_06088.sylowSubgroup_normal`,
  `Papers.arxiv_2108_06088.sylowSubgroup_isPGroup`,
  `Papers.arxiv_2108_06088.card_sylowSubgroup`,
  `Papers.arxiv_2108_06088.sylowSubgroup_ne_bot_of_mem_primeFactors`,
  `Papers.arxiv_2108_06088.sylowDirectProductEquiv`,
  `Papers.arxiv_2108_06088.sylowDirectProductEquiv_apply_single`,
  `Papers.arxiv_2108_06088.sylowDirectProductEquiv_symm_of_mem_sylowSubgroup`.
- `Papers.arxiv_2108_06088.sylowProj`, `Papers.arxiv_2108_06088.sylowProj_def`,
  `Papers.arxiv_2108_06088.sylowProj_empty`, `Papers.arxiv_2108_06088.sylowProj_primeFactors`,
  `Papers.arxiv_2108_06088.sylowProj_inter`, `Papers.arxiv_2108_06088.sylowProj_idemp`,
  `Papers.arxiv_2108_06088.sylowProj_mul_disjoint`,
  `Papers.arxiv_2108_06088.sylowProj_commute_disjoint`,
  `Papers.arxiv_2108_06088.sylowComp`, `Papers.arxiv_2108_06088.sylowComp_def`,
  `Papers.arxiv_2108_06088.sylowComp_mem`, `Papers.arxiv_2108_06088.sylowComp_eq_self_of_mem`,
  `Papers.arxiv_2108_06088.sylowComp_eq_one_of_mem_ne`,
  `Papers.arxiv_2108_06088.sylowComp_sylowProj`,
  `Papers.arxiv_2108_06088.sylowComp_commute`,
  `Papers.arxiv_2108_06088.eq_of_forall_sylowComp_eq`,
  `Papers.arxiv_2108_06088.sylowProj_eq_noncommProd`,
  `Papers.arxiv_2108_06088.eq_noncommProd_sylowComp`,
  `Papers.arxiv_2108_06088.sylowProdSubgroup`, `Papers.arxiv_2108_06088.sylowProdSubgroup_def`,
  `Papers.arxiv_2108_06088.mem_sylowProdSubgroup_iff`,
  `Papers.arxiv_2108_06088.sylowProj_mem_sylowProdSubgroup`,
  `Papers.arxiv_2108_06088.sylowProj_eq_self_of_mem`,
  `Papers.arxiv_2108_06088.sylowProdSubgroup_singleton`,
  `Papers.arxiv_2108_06088.sylowProdSubgroup_primeFactors`,
  `Papers.arxiv_2108_06088.sylowProdSubgroupEquiv`,
  `Papers.arxiv_2108_06088.sylowProdSubgroupEquiv_symm_apply`,
  `Papers.arxiv_2108_06088.card_sylowProdSubgroup`.
- `Papers.arxiv_2108_06088.sylowSupport`, `Papers.arxiv_2108_06088.sylowSupport_def`,
  `Papers.arxiv_2108_06088.mem_sylowSupport_iff`, `Papers.arxiv_2108_06088.sylowSupport_subset`,
  `Papers.arxiv_2108_06088.sylowSupport_eq_empty_iff`,
  `Papers.arxiv_2108_06088.sylowSupport_sylowProj`,
  `Papers.arxiv_2108_06088.mem_sylowProdSubgroup_iff_sylowSupport_subset`,
  `Papers.arxiv_2108_06088.orderOf_eq_prod_sylowComp`,
  `Papers.arxiv_2108_06088.orderOf_eq_prod_sylowSupport`,
  `Papers.arxiv_2108_06088.orderOf_sylowComp_eq_prime_pow`,
  `Papers.arxiv_2108_06088.mem_sylowSupport_iff_dvd_orderOf`,
  `Papers.arxiv_2108_06088.one_le_factorization_orderOf_iff_mem_sylowSupport`,
  `Papers.arxiv_2108_06088.mem_zpowers_iff_forall_sylowComp`,
  `Papers.arxiv_2108_06088.zpowers_eq_iff_forall_sylowComp`,
  `Papers.arxiv_2108_06088.isCyclic_iff_forall_isCyclic_sylowSubgroup`,
  `Papers.arxiv_2108_06088.isMaximalCyclicSubgroup_zpowers_iff`,
  `Papers.arxiv_2108_06088.isMaximalCyclicSubgroup_sylowProdSubgroup_iff`,
  `Papers.arxiv_2108_06088.sylowSupport_eq_primeFactors_of_isMaximalCyclicSubgroup`,
  `Papers.arxiv_2108_06088.factorization_orderOf_le_card`,
  `Papers.arxiv_2108_06088.factorization_orderOf_lt_card_of_not_isCyclic`,
  `Papers.arxiv_2108_06088.factorization_orderOf_eq_card_of_isCyclic`,
  `Papers.arxiv_2108_06088.unique_isMaximalCyclicSubgroup_iff_forall_sylowComp`,
  `Papers.arxiv_2108_06088.unique_isMaximalCyclicSubgroup_sylowProdSubgroup_iff`,
  `Papers.arxiv_2108_06088.isMaximalCyclicSubgroup_min_order_iff`.
- `Papers.arxiv_2108_06088.exists_mem_center_orderOf_eq_prime_not_mem`,
  `Papers.arxiv_2108_06088.exists_pow_prime_eq_of_not_isMaximalCyclicSubgroup`.

## Source correspondence

- `main.tex` (`arXiv:2108.06088v1`, Sections 1.4, 2, 3, 4, 5):
  - Section 1.4 & Section 2: `sylow_unique`, `sylowSubgroup`, `sylowDirectProductEquiv`,
    `sylowProj`, `sylowComp`, `sylowProdSubgroup`, `sylowSupport`, `orderOf_eq_prod_sylowComp`,
    `orderOf_eq_prod_sylowSupport`, `isMaximalCyclicSubgroup_zpowers_iff`,
    `isMaximalCyclicSubgroup_sylowProdSubgroup_iff`,
    `unique_isMaximalCyclicSubgroup_iff_forall_sylowComp`,
    `unique_isMaximalCyclicSubgroup_sylowProdSubgroup_iff`,
    `isMaximalCyclicSubgroup_min_order_iff`.
  - Section 4 (`` & proof of ``, ``) and
    Section 5 (proof of ``): `exists_mem_center_orderOf_eq_prime_not_mem`,
    `exists_pow_prime_eq_of_not_isMaximalCyclicSubgroup`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_06088

/-! ### Unique Sylow Subgroups and Direct Product Decomposition -/

section SylowDecomposition

variable {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]

/-- In a finite nilpotent group `G`, the Sylow `p`-subgroup is unique for every prime `p`. -/
theorem sylow_unique {p : ℕ} [Fact p.Prime] : Subsingleton (Sylow p G) := by
  have _ : Unique (Sylow p G) := Sylow.unique_of_normal (default : Sylow p G) inferInstance
  infer_instance

variable (G) in
/-- The unique Sylow `p`-subgroup of `G` when `p` is prime, and `⊥` otherwise. -/
noncomputable def sylowSubgroup (p : ℕ) : Subgroup G :=
  if hp : p.Prime then have : Fact p.Prime := ⟨hp⟩; ((default : Sylow p G) : Subgroup G) else ⊥

variable (G) in
/-- Definitional expansion of `sylowSubgroup`. -/
lemma sylowSubgroup_def (p : ℕ) :
    sylowSubgroup G p =
      if hp : p.Prime then have : Fact p.Prime := ⟨hp⟩; ((default : Sylow p G) : Subgroup G)
      else ⊥ := by
  let _ := ‹Finite G›; let _ := ‹Group.IsNilpotent G›; rfl

/-- For a prime `p`, `sylowSubgroup G p` coincides with any Sylow `p`-subgroup `P : Sylow p G`. -/
theorem sylowSubgroup_eq_sylow {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    sylowSubgroup G p = (P : Subgroup G) := by
  have hp : p.Prime := Fact.out
  rw [sylowSubgroup_def]; simp only [hp, ↓reduceDIte]
  have _ : Subsingleton (Sylow p G) := sylow_unique
  exact congrArg (fun Q : Sylow p G ↦ (Q : Subgroup G)) (Subsingleton.elim _ P)

/-- Every `sylowSubgroup G p` is normal in `G`. -/
instance sylowSubgroup_normal (p : ℕ) : (sylowSubgroup G p).Normal := by
  rw [sylowSubgroup_def]; split_ifs with hp
  · have : Fact p.Prime := ⟨hp⟩; infer_instance
  · infer_instance

/-- For prime `p`, `sylowSubgroup G p` is a `p`-group. -/
theorem sylowSubgroup_isPGroup {p : ℕ} (hp : p.Prime) : IsPGroup p (sylowSubgroup G p) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [sylowSubgroup_eq_sylow (default : Sylow p G)]; exact (default : Sylow p G).isPGroup

/-- For prime `p`, `Nat.card (sylowSubgroup G p) = p ^ (Nat.card G).factorization p`. -/
theorem card_sylowSubgroup {p : ℕ} (hp : p.Prime) :
    Nat.card (sylowSubgroup G p) = p ^ (Nat.card G).factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [sylowSubgroup_eq_sylow (default : Sylow p G)]
  exact (default : Sylow p G).card_eq_multiplicity

/-- For every `p ∈ (Nat.card G).primeFactors`, `sylowSubgroup G p ≠ ⊥`. -/
theorem sylowSubgroup_ne_bot_of_mem_primeFactors {p : ℕ} (hp : p ∈ (Nat.card G).primeFactors) :
    sylowSubgroup G p ≠ ⊥ := by
  intro hbot
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpos := hprime.factorization_pos_of_dvd Nat.card_pos.ne' (Nat.dvd_of_mem_primeFactors hp)
  have hcard : Nat.card (sylowSubgroup G p) = 1 := hbot ▸ Nat.card_unique
  rw [card_sylowSubgroup hprime] at hcard
  have hgt : 1 < p ^ (Nat.card G).factorization p := one_lt_pow₀ hprime.one_lt hpos.ne'
  omega

/-- Pairwise commutation of distinct Sylow subgroups in a finite nilpotent group. -/
theorem pairwise_commute_sylowSubgroup :
    Pairwise fun p₁ p₂ : (Nat.card G).primeFactors ↦
      ∀ x y : G, x ∈ sylowSubgroup G p₁.1 → y ∈ sylowSubgroup G p₂.1 → Commute x y := by
  intro p₁ p₂ hne
  have : Fact p₁.1.Prime := ⟨Nat.prime_of_mem_primeFactors p₁.2⟩
  have : Fact p₂.1.Prime := ⟨Nat.prime_of_mem_primeFactors p₂.2⟩
  exact Subgroup.commute_of_normal_of_disjoint _ _ (sylowSubgroup_normal _) (sylowSubgroup_normal _)
    (IsPGroup.disjoint_of_ne p₁.1 p₂.1 (fun h ↦ hne (Subtype.ext h)) _ _
      (sylowSubgroup_isPGroup Fact.out) (sylowSubgroup_isPGroup Fact.out))

/-- Bijectivity of `Subgroup.noncommPiCoprod` on the Sylow subgroups of `G`. -/
theorem bijective_noncommPiCoprod_sylowSubgroup :
    Function.Bijective (Subgroup.noncommPiCoprod (pairwise_commute_sylowSubgroup (G := G))) := by
  have _ : ∀ p : (Nat.card G).primeFactors, Fintype (sylowSubgroup G p.1) :=
    fun _ ↦ Fintype.ofFinite _
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · apply Subgroup.injective_noncommPiCoprod_of_iSupIndep
    refine Subgroup.independent_of_coprime_order (pairwise_commute_sylowSubgroup (G := G))
      fun p₁ p₂ hne ↦ ?_
    have : Fact p₁.1.Prime := ⟨Nat.prime_of_mem_primeFactors p₁.2⟩
    have : Fact p₂.1.Prime := ⟨Nat.prime_of_mem_primeFactors p₂.2⟩
    simpa [Nat.card_eq_fintype_card] using
      IsPGroup.coprime_card_of_ne p₁.1 p₂.1 (fun h ↦ hne (Subtype.ext h))
        (sylowSubgroup G p₁.1) (sylowSubgroup G p₂.1)
        (sylowSubgroup_isPGroup Fact.out) (sylowSubgroup_isPGroup Fact.out)
  · rw [Nat.card_pi]
    have hcard : ∀ p : (Nat.card G).primeFactors,
        Nat.card (sylowSubgroup G p.1) = p.1 ^ (Nat.card G).factorization p.1 := fun p ↦
      card_sylowSubgroup (Nat.prime_of_mem_primeFactors p.2)
    simp_rw [hcard, Finset.univ_eq_attach]
    rw [Finset.prod_attach (Nat.card G).primeFactors (fun p ↦ p ^ (Nat.card G).factorization p)]
    exact (Nat.prod_primeFactors_pow_factorization Nat.card_pos.ne').symm

variable (G) in
/-- Canonical direct-product isomorphism between the Sylow `p`-subgroups of `G` and `G`. -/
noncomputable def sylowDirectProductEquiv :
    (∀ p : (Nat.card G).primeFactors, sylowSubgroup G p.1) ≃* G :=
  MulEquiv.ofBijective (Subgroup.noncommPiCoprod (pairwise_commute_sylowSubgroup (G := G)))
    (bijective_noncommPiCoprod_sylowSubgroup (G := G))

/-- Applying `sylowDirectProductEquiv G` to a single-coordinate element recovers `(x : G)`. -/
@[simp, grind =]
theorem sylowDirectProductEquiv_apply_single
    (p : (Nat.card G).primeFactors) (x : sylowSubgroup G p.1) :
    sylowDirectProductEquiv G (Pi.mulSingle p x) = (x : G) := by
  change Subgroup.noncommPiCoprod (pairwise_commute_sylowSubgroup (G := G)) (Pi.mulSingle p x) = x
  exact Subgroup.noncommPiCoprod_mulSingle
    (hcomm := pairwise_commute_sylowSubgroup (G := G)) p x

/-- Inverse of `sylowDirectProductEquiv G` on elements of `sylowSubgroup G p`. -/
theorem sylowDirectProductEquiv_symm_of_mem_sylowSubgroup
    {p : ℕ} (hp : p ∈ (Nat.card G).primeFactors) {x : G} (hx : x ∈ sylowSubgroup G p) :
    (sylowDirectProductEquiv G).symm x = Pi.mulSingle ⟨p, hp⟩ ⟨x, hx⟩ := by
  apply (sylowDirectProductEquiv G).injective
  rw [MulEquiv.apply_symm_apply, sylowDirectProductEquiv_apply_single]

end SylowDecomposition

/-! ### Canonical Sylow Projections, Components, and Partial Products -/

section SylowProjections

variable {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]

/-- Canonical projection endomorphism onto the product of Sylow `p`-subgroups for `p ∈ I`. -/
noncomputable def sylowProj (I : Finset ℕ) : G →* G :=
  (sylowDirectProductEquiv G).toMonoidHom.comp
    (({ toFun := fun f p ↦ if p.1 ∈ I then f p else 1
        map_one' := by ext p; simp
        map_mul' := fun f g ↦ by ext p; by_cases hp : p.1 ∈ I <;> simp [hp] } :
      (∀ p : (Nat.card G).primeFactors, sylowSubgroup G p.1) →*
        (∀ p : (Nat.card G).primeFactors, sylowSubgroup G p.1)).comp
      (sylowDirectProductEquiv G).symm.toMonoidHom)

/-- Definitional expansion of `sylowProj`. -/
lemma sylowProj_def (I : Finset ℕ) (x : G) :
    sylowProj I x =
      sylowDirectProductEquiv G
        (fun p ↦ if p.1 ∈ I then (sylowDirectProductEquiv G).symm x p else 1) := by
  let _ := ‹Finite G›; let _ := ‹Group.IsNilpotent G›; rfl

private lemma sylowDirectProductEquiv_symm_sylowProj (I : Finset ℕ) (x : G)
    (p : (Nat.card G).primeFactors) :
    (sylowDirectProductEquiv G).symm (sylowProj I x) p =
      if p.1 ∈ I then (sylowDirectProductEquiv G).symm x p else 1 := by
  rw [sylowProj_def, (sylowDirectProductEquiv G).symm_apply_apply]

/-- Projection onto the empty set of primes is trivial. -/
@[simp, grind =]
theorem sylowProj_empty (x : G) : sylowProj ∅ x = 1 := by
  apply (sylowDirectProductEquiv G).symm.injective; ext p
  simp [sylowDirectProductEquiv_symm_sylowProj]

/-- Projection onto `(Nat.card G).primeFactors` is the identity. -/
@[simp, grind =]
theorem sylowProj_primeFactors (x : G) : sylowProj (Nat.card G).primeFactors x = x := by
  apply (sylowDirectProductEquiv G).symm.injective; ext p
  simp [sylowDirectProductEquiv_symm_sylowProj, p.2]

/-- Composing two Sylow projections yields the projection onto their intersection. -/
@[simp, grind =]
theorem sylowProj_inter (I J : Finset ℕ) (x : G) :
    sylowProj I (sylowProj J x) = sylowProj (I ∩ J) x := by
  apply (sylowDirectProductEquiv G).symm.injective; ext p
  simp only [sylowDirectProductEquiv_symm_sylowProj, Finset.mem_inter]; split_ifs <;> simp_all

/-- Every Sylow projection `sylowProj I` is idempotent. -/
theorem sylowProj_idemp (I : Finset ℕ) (x : G) :
    sylowProj I (sylowProj I x) = sylowProj I x := by rw [sylowProj_inter, Finset.inter_self]

/-- For disjoint `I` and `J`, `sylowProj (I ∪ J) x = sylowProj I x * sylowProj J x`. -/
theorem sylowProj_mul_disjoint {I J : Finset ℕ} (hIJ : Disjoint I J) (x : G) :
    sylowProj (I ∪ J) x = sylowProj I x * sylowProj J x := by
  apply (sylowDirectProductEquiv G).symm.injective; ext p
  simp only [map_mul, Pi.mul_apply, sylowDirectProductEquiv_symm_sylowProj, Finset.mem_union]
  by_cases hI : p.1 ∈ I
  · simp [hI, Finset.disjoint_left.mp hIJ hI]
  · by_cases hJ : p.1 ∈ J <;> simp [hI, hJ]

/-- Elements projected onto disjoint sets of primes commute. -/
theorem sylowProj_commute_disjoint {I J : Finset ℕ} (hIJ : Disjoint I J) (x y : G) :
    Commute (sylowProj I x) (sylowProj J y) := by
  rw [Commute, SemiconjBy]; apply (sylowDirectProductEquiv G).symm.injective; ext p
  simp only [map_mul, Pi.mul_apply, sylowDirectProductEquiv_symm_sylowProj]
  by_cases hI : p.1 ∈ I
  · simp [hI, Finset.disjoint_left.mp hIJ hI]
  · by_cases hJ : p.1 ∈ J <;> simp [hI, hJ]

/-- The canonical Sylow `p`-component homomorphism `sylowComp p : G →* G`. -/
noncomputable def sylowComp (p : ℕ) : G →* G := sylowProj {p}

/-- Definitional expansion of `sylowComp`. -/
lemma sylowComp_def (p : ℕ) : sylowComp (G := G) p = sylowProj {p} := by
  let _ := ‹Finite G›; let _ := ‹Group.IsNilpotent G›; rfl

private lemma sylowComp_eq_coe_symm {p : ℕ} (hp : p ∈ (Nat.card G).primeFactors) (x : G) :
    sylowComp p x = ((sylowDirectProductEquiv G).symm x ⟨p, hp⟩ : G) := by
  rw [sylowComp_def, sylowProj_def]
  have hfun : (fun q : (Nat.card G).primeFactors ↦
        if q.1 ∈ ({p} : Finset ℕ) then (sylowDirectProductEquiv G).symm x q else 1) =
      Pi.mulSingle ⟨p, hp⟩ ((sylowDirectProductEquiv G).symm x ⟨p, hp⟩) := by
    ext q; by_cases hq : q = ⟨p, hp⟩
    · subst hq; simp
    · simp [hq, show q.1 ≠ p from fun h ↦ hq (Subtype.ext h)]
  rw [hfun, sylowDirectProductEquiv_apply_single]

private lemma sylowComp_eq_one_of_not_mem_primeFactors {p : ℕ}
    (hp : p ∉ (Nat.card G).primeFactors) (x : G) : sylowComp p x = 1 := by
  apply (sylowDirectProductEquiv G).symm.injective; ext q
  simp [sylowComp_def, sylowDirectProductEquiv_symm_sylowProj,
    show q.1 ≠ p from fun h ↦ hp (h ▸ q.2)]

/-- Every `p`-component `sylowComp p x` lies in `sylowSubgroup G p`. -/
theorem sylowComp_mem (p : ℕ) (x : G) : sylowComp p x ∈ sylowSubgroup G p := by
  by_cases hp : p ∈ (Nat.card G).primeFactors
  · rw [sylowComp_eq_coe_symm hp x]; exact ((sylowDirectProductEquiv G).symm x ⟨p, hp⟩).2
  · rw [sylowComp_eq_one_of_not_mem_primeFactors hp x]; exact one_mem _

/-- On elements of `sylowSubgroup G p`, `sylowComp p` acts as the identity. -/
theorem sylowComp_eq_self_of_mem {p : ℕ} {x : G} (hx : x ∈ sylowSubgroup G p) :
    sylowComp p x = x := by
  by_cases hp : p ∈ (Nat.card G).primeFactors
  · rw [sylowComp_eq_coe_symm hp x, sylowDirectProductEquiv_symm_of_mem_sylowSubgroup hp hx]; simp
  · rw [sylowComp_eq_one_of_not_mem_primeFactors hp x]
    by_cases hprime : p.Prime
    · have hndvd : ¬ p ∣ Nat.card G := fun hdvd ↦
        hp (Nat.mem_primeFactors.mpr ⟨hprime, hdvd, Nat.card_pos.ne'⟩)
      have hcard : Nat.card (sylowSubgroup G p) = 1 := by
        rw [card_sylowSubgroup hprime, Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero]
      have _ : Subsingleton (sylowSubgroup G p) := Finite.card_le_one_iff_subsingleton.mp hcard.le
      exact (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : sylowSubgroup G p) 1)).symm
    · rw [sylowSubgroup_def] at hx; simp only [hprime, ↓reduceDIte, Subgroup.mem_bot] at hx
      exact hx.symm

/-- For `p ≠ q`, `sylowComp p` annihilates `sylowSubgroup G q`. -/
theorem sylowComp_eq_one_of_mem_ne {p q : ℕ} (hpq : p ≠ q) {x : G} (hx : x ∈ sylowSubgroup G q) :
    sylowComp p x = 1 := by
  by_cases hp : p ∈ (Nat.card G).primeFactors
  · by_cases hq : q ∈ (Nat.card G).primeFactors
    · rw [sylowComp_eq_coe_symm hp x, sylowDirectProductEquiv_symm_of_mem_sylowSubgroup hq hx]
      simp [Pi.mulSingle_eq_of_ne (show (⟨p, hp⟩ : (Nat.card G).primeFactors) ≠ ⟨q, hq⟩ from
        fun h ↦ hpq (congrArg Subtype.val h))]
    · have hx1 : x = 1 := by
        have h := sylowComp_eq_self_of_mem hx
        rwa [sylowComp_eq_one_of_not_mem_primeFactors hq x, eq_comm] at h
      rw [hx1, map_one]
  · exact sylowComp_eq_one_of_not_mem_primeFactors hp x

/-- The `p`-component of `sylowProj I x` is `sylowComp p x` if `p ∈ I` and `1` otherwise. -/
@[simp, grind =]
theorem sylowComp_sylowProj (p : ℕ) (I : Finset ℕ) (x : G) :
    sylowComp p (sylowProj I x) = if p ∈ I then sylowComp p x else 1 := by
  rw [sylowComp_def, sylowProj_inter]
  split_ifs with hp
  · rw [Finset.singleton_inter_of_mem hp]
  · rw [Finset.singleton_inter_of_notMem hp, sylowProj_empty]

/-- Distinct Sylow components of any two elements commute. -/
theorem sylowComp_commute {p q : ℕ} (hpq : p ≠ q) (x y : G) :
    Commute (sylowComp p x) (sylowComp q y) :=
  sylowProj_commute_disjoint (Finset.disjoint_singleton.mpr hpq) x y

/-- Two elements of `G` are equal if all their Sylow components agree. -/
theorem eq_of_forall_sylowComp_eq {x y : G}
    (h : ∀ p ∈ (Nat.card G).primeFactors, sylowComp p x = sylowComp p y) : x = y := by
  apply (sylowDirectProductEquiv G).symm.injective; ext p
  have hEq := h p.1 p.2
  rwa [sylowComp_eq_coe_symm p.2 x, sylowComp_eq_coe_symm p.2 y] at hEq

/-- Every projection `sylowProj I x` equals the product of `sylowComp p x` over `p ∈ I`. -/
theorem sylowProj_eq_noncommProd (I : Finset ℕ) (x : G) :
    sylowProj I x =
      I.noncommProd (fun p ↦ sylowComp p x) (fun _ _ _ _ hpq ↦ sylowComp_commute hpq x x) := by
  induction I using Finset.induction_on with
  | empty => rw [sylowProj_empty]; exact (Finset.noncommProd_empty _ _).symm
  | @insert p s hps ih =>
    have hcomm : (↑(insert p s) : Set ℕ).Pairwise (Function.onFun Commute fun q ↦ sylowComp q x) :=
      fun _ _ _ _ hpq ↦ sylowComp_commute hpq x x
    have hmul : sylowProj (insert p s) x = sylowComp p x * sylowProj s x := by
      rw [← Finset.singleton_union, sylowProj_mul_disjoint (Finset.disjoint_singleton_left.mpr hps)]
      rfl
    rw [hmul, ih, Finset.noncommProd_insert_of_notMem s p (fun q ↦ sylowComp q x) hcomm hps]

/-- Every element `x : G` equals the product of its Sylow components. -/
theorem eq_noncommProd_sylowComp (x : G) :
    x = (Nat.card G).primeFactors.noncommProd (fun p ↦ sylowComp p x)
      (fun _ _ _ _ hpq ↦ sylowComp_commute hpq x x) := by
  rw [← sylowProj_eq_noncommProd, sylowProj_primeFactors]

variable (G) in
/-- Partial Sylow product subgroup `∏_{p ∈ I} P_p` defined as `(sylowProj I).range`. -/
noncomputable def sylowProdSubgroup (I : Finset ℕ) : Subgroup G := (sylowProj (G := G) I).range

variable (G) in
/-- Definitional expansion of `sylowProdSubgroup`. -/
lemma sylowProdSubgroup_def (I : Finset ℕ) :
    sylowProdSubgroup G I = (sylowProj (G := G) I).range := by
  let _ := ‹Finite G›; let _ := ‹Group.IsNilpotent G›; rfl

/-- Membership in `sylowProdSubgroup G I` iff all components outside `I` vanish. -/
@[simp, grind =]
theorem mem_sylowProdSubgroup_iff {I : Finset ℕ} {x : G} :
    x ∈ sylowProdSubgroup G I ↔
      ∀ p ∈ (Nat.card G).primeFactors, p ∉ I → sylowComp p x = 1 := by
  rw [sylowProdSubgroup_def, MonoidHom.mem_range]
  refine ⟨?_, fun h ↦ ⟨x, ?_⟩⟩
  · rintro ⟨y, rfl⟩ p _ hpI; rw [sylowComp_sylowProj]; simp only [hpI, ↓reduceIte]
  · apply eq_of_forall_sylowComp_eq; intro p hp; rw [sylowComp_sylowProj]
    split_ifs with hpI
    · rfl
    · exact (h p hp hpI).symm

/-- Every projected element `sylowProj I x` belongs to `sylowProdSubgroup G I`. -/
theorem sylowProj_mem_sylowProdSubgroup (I : Finset ℕ) (x : G) :
    sylowProj I x ∈ sylowProdSubgroup G I := by
  let _ := ‹Finite G›; let _ := ‹Group.IsNilpotent G›; exact ⟨x, rfl⟩

/-- `sylowProj I` fixes every element of `sylowProdSubgroup G I`. -/
theorem sylowProj_eq_self_of_mem {I : Finset ℕ} {x : G} (hx : x ∈ sylowProdSubgroup G I) :
    sylowProj I x = x := by obtain ⟨y, rfl⟩ := hx; exact sylowProj_idemp I y

/-- `sylowProdSubgroup G {p} = sylowSubgroup G p`. -/
@[simp, grind =]
theorem sylowProdSubgroup_singleton (p : ℕ) :
    sylowProdSubgroup G {p} = sylowSubgroup G p := by
  ext x; rw [sylowProdSubgroup_def, MonoidHom.mem_range]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ sylowComp_mem p y, fun hx ↦ ⟨x, sylowComp_eq_self_of_mem hx⟩⟩

/-- The full Sylow product subgroup over `(Nat.card G).primeFactors` equals `⊤`. -/
@[simp, grind =]
theorem sylowProdSubgroup_primeFactors :
    sylowProdSubgroup G (Nat.card G).primeFactors = ⊤ := by
  ext x; rw [mem_sylowProdSubgroup_iff]
  exact ⟨fun _ ↦ Subgroup.mem_top x, fun _ _ hp hnp ↦ (hnp hp).elim⟩

/-- Direct-product isomorphism `(∀ p : I, sylowSubgroup G p.1) ≃* sylowProdSubgroup G I`. -/
noncomputable def sylowProdSubgroupEquiv {I : Finset ℕ} (hI : I ⊆ (Nat.card G).primeFactors) :
    (∀ p : I, sylowSubgroup G p.1) ≃* sylowProdSubgroup G I where
  toFun f :=
    ⟨sylowDirectProductEquiv G (fun q ↦ if hq : q.1 ∈ I then f ⟨q.1, hq⟩ else 1), by
      rw [mem_sylowProdSubgroup_iff]; intro p hp hpI
      rw [sylowComp_eq_coe_symm hp, (sylowDirectProductEquiv G).symm_apply_apply]; simp [hpI]⟩
  invFun x p := ⟨sylowComp p.1 x.1, sylowComp_mem p.1 x.1⟩
  left_inv f := by
    ext p; change sylowComp p.1 (sylowDirectProductEquiv G _) = (f p : G)
    rw [sylowComp_eq_coe_symm (hI p.2), (sylowDirectProductEquiv G).symm_apply_apply]; simp [p.2]
  right_inv x := by
    apply Subtype.ext; apply eq_of_forall_sylowComp_eq; intro p hp
    change sylowComp p (sylowDirectProductEquiv G _) = sylowComp p x.1
    rw [sylowComp_eq_coe_symm hp, (sylowDirectProductEquiv G).symm_apply_apply]
    by_cases hpI : p ∈ I
    · simp [hpI]
    · simp [hpI, (mem_sylowProdSubgroup_iff.mp x.2 p hp hpI).symm]
  map_mul' f g := by
    apply Subtype.ext
    change sylowDirectProductEquiv G _ = sylowDirectProductEquiv G _ * sylowDirectProductEquiv G _
    rw [← map_mul]; congr 1; ext q; by_cases hq : q.1 ∈ I <;> simp [hq]

/-- Coordinate projection of the inverse of `sylowProdSubgroupEquiv`. -/
@[simp, grind =]
theorem sylowProdSubgroupEquiv_symm_apply {I : Finset ℕ} (hI : I ⊆ (Nat.card G).primeFactors)
    (x : sylowProdSubgroup G I) (p : I) :
    ((sylowProdSubgroupEquiv hI).symm x p : G) = sylowComp p.1 x.1 := rfl

/-- Cardinality of `sylowProdSubgroup G I` for `I ⊆ (Nat.card G).primeFactors`. -/
theorem card_sylowProdSubgroup {I : Finset ℕ} (hI : I ⊆ (Nat.card G).primeFactors) :
    Nat.card (sylowProdSubgroup G I) = ∏ p ∈ I, p ^ (Nat.card G).factorization p := by
  rw [← Nat.card_congr (sylowProdSubgroupEquiv hI).toEquiv, Nat.card_pi]
  have hcard : ∀ p : I, Nat.card (sylowSubgroup G p.1) = p.1 ^ (Nat.card G).factorization p.1 :=
    fun p ↦ card_sylowSubgroup (Nat.prime_of_mem_primeFactors (hI p.2))
  simp_rw [hcard, Finset.univ_eq_attach]
  exact Finset.prod_attach I (fun p ↦ p ^ (Nat.card G).factorization p)

end SylowProjections

/-! ### Support, Orders, Cyclic Subgroups, and Maximal Cyclic Subgroups -/

section SupportAndCyclic

variable {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]

/-- The Sylow support `τ_x`: prime factors `p` of `Nat.card G` with `sylowComp p x ≠ 1`. -/
noncomputable def sylowSupport (x : G) : Finset ℕ := by
  classical exact (Nat.card G).primeFactors.filter (fun p ↦ sylowComp p x ≠ 1)

/-- Definitional expansion of `sylowSupport`. -/
lemma sylowSupport_def (x : G) [DecidablePred (fun p ↦ sylowComp p x ≠ 1)] :
    sylowSupport x = (Nat.card G).primeFactors.filter (fun p ↦ sylowComp p x ≠ 1) := by
  let _ := ‹Finite G›; let _ := ‹Group.IsNilpotent G›; unfold sylowSupport; congr!

/-- Characterization of membership in `sylowSupport x`. -/
@[simp, grind =]
theorem mem_sylowSupport_iff {x : G} {p : ℕ} :
    p ∈ sylowSupport x ↔ p ∈ (Nat.card G).primeFactors ∧ sylowComp p x ≠ 1 := by
  classical rw [sylowSupport_def, Finset.mem_filter]

/-- The Sylow support of any element is a subset of `(Nat.card G).primeFactors`. -/
theorem sylowSupport_subset (x : G) : sylowSupport x ⊆ (Nat.card G).primeFactors :=
  fun _ hp ↦ (mem_sylowSupport_iff.mp hp).1

/-- An element has empty Sylow support if and only if it is `1`. -/
@[simp, grind =]
theorem sylowSupport_eq_empty_iff {x : G} : sylowSupport x = ∅ ↔ x = 1 := by
  rw [Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun h ↦ eq_of_forall_sylowComp_eq fun p hp ↦ ?_, ?_⟩
  · rw [map_one]; by_contra hne; exact h p (mem_sylowSupport_iff.mpr ⟨hp, hne⟩)
  · rintro rfl p hp; exact (mem_sylowSupport_iff.mp hp).2 (map_one _)

/-- The Sylow support of `sylowProj I x` equals `sylowSupport x ∩ I`. -/
@[simp, grind =]
theorem sylowSupport_sylowProj (I : Finset ℕ) (x : G) :
    sylowSupport (sylowProj I x) = sylowSupport x ∩ I := by
  ext p; simp only [mem_sylowSupport_iff, Finset.mem_inter, sylowComp_sylowProj]
  by_cases hpI : p ∈ I <;> simp [hpI]

/-- Membership in `sylowProdSubgroup G I` is equivalent to `sylowSupport x ⊆ I`. -/
theorem mem_sylowProdSubgroup_iff_sylowSupport_subset {I : Finset ℕ} {x : G} :
    x ∈ sylowProdSubgroup G I ↔ sylowSupport x ⊆ I := by
  rw [mem_sylowProdSubgroup_iff, Finset.subset_iff]
  refine ⟨fun h p hp ↦ ?_, fun h p hp hpI ↦ ?_⟩
  · by_contra hpI; exact (mem_sylowSupport_iff.mp hp).2 (h p (mem_sylowSupport_iff.mp hp).1 hpI)
  · by_contra hne; exact hpI (h (mem_sylowSupport_iff.mpr ⟨hp, hne⟩))

private lemma orderOf_sylowComp_dvd_prime_pow {p : ℕ} (hp : p.Prime) (x : G) :
    ∃ k : ℕ, orderOf (sylowComp p x) = p ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp (sylowSubgroup_isPGroup hp))
    ⟨sylowComp p x, sylowComp_mem p x⟩
  exact ⟨k, by simpa [Subgroup.orderOf_coe] using hk⟩

private lemma coprime_orderOf_sylowComp {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (x y : G) : Nat.Coprime (orderOf (sylowComp p x)) (orderOf (sylowComp q y)) := by
  obtain ⟨a, ha⟩ := orderOf_sylowComp_dvd_prime_pow hp x
  obtain ⟨b, hb⟩ := orderOf_sylowComp_dvd_prime_pow hq y
  rw [ha, hb]; exact ((Nat.coprime_primes hp hq).mpr hpq).pow a b

private lemma orderOf_sylowProj_eq_prod {I : Finset ℕ} (hI : I ⊆ (Nat.card G).primeFactors)
    (x : G) : orderOf (sylowProj I x) = ∏ p ∈ I, orderOf (sylowComp p x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp := Nat.prime_of_mem_primeFactors (hI (Finset.mem_insert_self p s))
    have hs := Finset.Subset.trans (Finset.subset_insert p s) hI
    rw [Finset.prod_insert hps, ← ih hs, ← Finset.singleton_union,
      sylowProj_mul_disjoint (Finset.disjoint_singleton_left.mpr hps)]
    have hcop : Nat.Coprime (orderOf (sylowComp p x)) (orderOf (sylowProj s x)) := by
      rw [ih hs]
      exact Nat.Coprime.prod_right fun q hq ↦
        coprime_orderOf_sylowComp hp (Nat.prime_of_mem_primeFactors (hs hq))
          (fun h ↦ hps (h ▸ hq)) x x
    exact (sylowProj_commute_disjoint (Finset.disjoint_singleton_left.mpr hps) x x
      ).orderOf_mul_eq_mul_orderOf_of_coprime hcop

/-- `orderOf x` equals the product of `orderOf (sylowComp p x)` over `(Nat.card G).primeFactors`. -/
theorem orderOf_eq_prod_sylowComp (x : G) :
    orderOf x = ∏ p ∈ (Nat.card G).primeFactors, orderOf (sylowComp p x) := by
  simpa [sylowProj_primeFactors] using orderOf_sylowProj_eq_prod Finset.Subset.rfl x

/-- `orderOf x` equals the product of `orderOf (sylowComp p x)` over `sylowSupport x`. -/
theorem orderOf_eq_prod_sylowSupport (x : G) :
    orderOf x = ∏ p ∈ sylowSupport x, orderOf (sylowComp p x) := by
  rw [orderOf_eq_prod_sylowComp]; symm
  refine Finset.prod_subset (sylowSupport_subset x) fun p hp hps ↦ ?_
  have h1 : sylowComp p x = 1 := by_contra fun hne ↦ hps (mem_sylowSupport_iff.mpr ⟨hp, hne⟩)
  rw [h1, orderOf_one]

/-- For `p ∈ (Nat.card G).primeFactors`,
`orderOf (sylowComp p x) = p ^ (orderOf x).factorization p`. -/
theorem orderOf_sylowComp_eq_prime_pow {p : ℕ} (hp : p ∈ (Nat.card G).primeFactors) (x : G) :
    orderOf (sylowComp p x) = p ^ (orderOf x).factorization p := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨k, hk⟩ := orderOf_sylowComp_dvd_prime_pow hprime x
  rw [hk]; congr 1; rw [orderOf_eq_prod_sylowComp x]
  rw [Nat.factorization_prod_apply (fun q _ ↦ (orderOf_pos _).ne'), Finset.sum_eq_single p]
  · rw [hk, hprime.factorization_pow, Finsupp.single_eq_same]
  · intro q hq hqp
    obtain ⟨m, hm⟩ := orderOf_sylowComp_dvd_prime_pow (Nat.prime_of_mem_primeFactors hq) x
    rw [hm, (Nat.prime_of_mem_primeFactors hq).factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
  · intro hnp; exact (hnp hp).elim

/-- For `p ∈ (Nat.card G).primeFactors`, `p ∈ sylowSupport x ↔ p ∣ orderOf x`. -/
theorem mem_sylowSupport_iff_dvd_orderOf {p : ℕ} (hp : p ∈ (Nat.card G).primeFactors) (x : G) :
    p ∈ sylowSupport x ↔ p ∣ orderOf x := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  rw [mem_sylowSupport_iff, and_iff_right hp]
  refine ⟨fun hne ↦ ?_, fun hdvd h1 ↦ ?_⟩
  · have hpos : 0 < (orderOf x).factorization p := by
      by_contra h0
      have hord1 : orderOf (sylowComp p x) = 1 := by
        rw [orderOf_sylowComp_eq_prime_pow hp x, show (orderOf x).factorization p = 0 by omega,
          pow_zero]
      exact hne (orderOf_eq_one_iff.mp hord1)
    exact (hprime.dvd_iff_one_le_factorization (orderOf_pos x).ne').mpr hpos
  · have hpos := (hprime.dvd_iff_one_le_factorization (orderOf_pos x).ne').mp hdvd
    have hord := orderOf_sylowComp_eq_prime_pow hp x
    rw [h1, orderOf_one] at hord
    have hgt : 1 < p ^ (orderOf x).factorization p := one_lt_pow₀ hprime.one_lt (by omega)
    omega

/-- For `p ∈ (Nat.card G).primeFactors`, `1 ≤ (orderOf x).factorization p ↔ p ∈ sylowSupport x`. -/
theorem one_le_factorization_orderOf_iff_mem_sylowSupport
    {p : ℕ} (hp : p ∈ (Nat.card G).primeFactors) (x : G) :
    1 ≤ (orderOf x).factorization p ↔ p ∈ sylowSupport x := by
  rw [mem_sylowSupport_iff_dvd_orderOf hp x,
    (Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization (orderOf_pos x).ne']

/-- Elementwise cyclic containment holds if and only if it holds on every Sylow component. -/
theorem mem_zpowers_iff_forall_sylowComp {x y : G} :
    x ∈ Subgroup.zpowers y ↔
      ∀ p ∈ (Nat.card G).primeFactors, sylowComp p x ∈ Subgroup.zpowers (sylowComp p y) := by
  refine ⟨fun hxy p _ ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hxy
    exact ⟨k, (map_zpow (sylowComp p) y k).symm⟩
  · rw [eq_noncommProd_sylowComp x]; refine Subgroup.noncommProd_mem _ _ fun p hp ↦ ?_
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hall p hp)
    set M : ℕ := ∏ q ∈ (Nat.card G).primeFactors.erase p, orderOf (sylowComp q y)
    have hrest_cop : Nat.Coprime (orderOf (sylowComp p y)) M :=
      Nat.Coprime.prod_right fun q hq ↦
        coprime_orderOf_sylowComp (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq))
          (Finset.ne_of_mem_erase hq).symm y y
    have hbez : (1 : ℤ) =
        (orderOf (sylowComp p y) : ℤ) * Nat.gcdA (orderOf (sylowComp p y)) M +
          (M : ℤ) * Nat.gcdB (orderOf (sylowComp p y)) M := by
      have h := Nat.gcd_eq_gcd_ab (orderOf (sylowComp p y)) M
      rwa [hrest_cop.gcd_eq_one, Nat.cast_one] at h
    let m : ℤ := k * ((M : ℤ) * Nat.gcdB (orderOf (sylowComp p y)) M)
    refine Subgroup.mem_zpowers_iff.mpr ⟨m, eq_of_forall_sylowComp_eq fun q hq ↦ ?_⟩
    rw [map_zpow]
    by_cases hqp : q = p
    · subst hqp; rw [sylowComp_eq_self_of_mem (sylowComp_mem q x), ← hk]
      have hdiff : m - k =
          (orderOf (sylowComp q y) : ℤ) * (-k * Nat.gcdA (orderOf (sylowComp q y)) M) := by
        dsimp only [m]; linear_combination -k * hbez
      rw [← mul_inv_eq_one, ← zpow_sub, hdiff, zpow_mul, zpow_natCast,
        pow_orderOf_eq_one, one_zpow]
    · rw [sylowComp_eq_one_of_mem_ne hqp (sylowComp_mem p x)]
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun r ↦ orderOf (sylowComp r y))
        (Finset.mem_erase.mpr ⟨hqp, hq⟩)
      have hm_dvd : m = (orderOf (sylowComp q y) : ℤ) *
          ((c : ℤ) * (k * Nat.gcdB (orderOf (sylowComp p y)) M)) := by
        dsimp only [m]; rw [show M = orderOf (sylowComp q y) * c from hc, Nat.cast_mul]; ring
      rw [hm_dvd, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]

/-- `Subgroup.zpowers x = Subgroup.zpowers y` iff Sylow components generate equal subgroups. -/
theorem zpowers_eq_iff_forall_sylowComp {x y : G} :
    Subgroup.zpowers x = Subgroup.zpowers y ↔
      ∀ p ∈ (Nat.card G).primeFactors,
        Subgroup.zpowers (sylowComp p x) = Subgroup.zpowers (sylowComp p y) := by
  simp only [le_antisymm_iff, Subgroup.zpowers_le]
  rw [mem_zpowers_iff_forall_sylowComp, mem_zpowers_iff_forall_sylowComp]
  exact ⟨fun ⟨h1, h2⟩ p hp ↦ ⟨h1 p hp, h2 p hp⟩,
    fun h ↦ ⟨fun p hp ↦ (h p hp).1, fun p hp ↦ (h p hp).2⟩⟩

/-- `G` is cyclic if and only if every Sylow `p`-subgroup of `G` is cyclic. -/
theorem isCyclic_iff_forall_isCyclic_sylowSubgroup :
    IsCyclic G ↔ ∀ p ∈ (Nat.card G).primeFactors, IsCyclic (sylowSubgroup G p) := by
  refine ⟨fun hG p _ ↦ inferInstance, fun hall ↦ ?_⟩
  choose g hg using fun p : (Nat.card G).primeFactors ↦
    isCyclic_iff_exists_zpowers_eq_top.mp (hall p.1 p.2)
  let x : G := sylowDirectProductEquiv G g
  rw [isCyclic_iff_exists_zpowers_eq_top]
  refine ⟨x, (Subgroup.eq_top_iff' _).mpr fun y ↦ ?_⟩
  refine mem_zpowers_iff_forall_sylowComp.mpr fun p hp ↦ ?_
  have hx : sylowComp p x = (g ⟨p, hp⟩ : G) := by rw [sylowComp_eq_coe_symm hp x]; simp [x]
  have hmem : (⟨sylowComp p y, sylowComp_mem p y⟩ : sylowSubgroup G p) ∈
      Subgroup.zpowers (g ⟨p, hp⟩) := hg ⟨p, hp⟩ ▸ Subgroup.mem_top _
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, hx ▸ congrArg Subtype.val hk⟩

omit [Finite G] [Group.IsNilpotent G] in
private lemma isMaximalCyclicSubgroup_zpowers_subtype_iff {H : Subgroup G} {x : H} :
    Group.IsMaximalCyclicSubgroup (Subgroup.zpowers x) ↔
      ∀ y : H, x ∈ Subgroup.zpowers y → Subgroup.zpowers x = Subgroup.zpowers y := by
  refine ⟨fun hM y hxy ↦
    hM.eq_of_le (Subgroup.isCyclic_zpowers y) (Subgroup.zpowers_le.mpr hxy), fun hall ↦
    ⟨Subgroup.isCyclic_zpowers x, fun K hK hle ↦ ?_⟩⟩
  obtain ⟨y, rfl⟩ := K.isCyclic_iff_exists_zpowers_eq.mp hK
  exact hall y (hle (Subgroup.mem_zpowers x))

omit [Finite G] [Group.IsNilpotent G] in
private lemma mem_zpowers_subtype_iff {H : Subgroup G} {x y : H} :
    x ∈ Subgroup.zpowers y ↔ (x : G) ∈ Subgroup.zpowers (y : G) := by
  simp only [Subgroup.mem_zpowers_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, congrArg Subtype.val hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩⟩

omit [Finite G] [Group.IsNilpotent G] in
private lemma zpowers_subtype_eq_iff {H : Subgroup G} {x y : H} :
    Subgroup.zpowers x = Subgroup.zpowers y ↔
      Subgroup.zpowers (x : G) = Subgroup.zpowers (y : G) := by
  simp only [le_antisymm_iff, Subgroup.zpowers_le, mem_zpowers_subtype_iff]

private noncomputable def replaceSylowComp (x : G) {p : ℕ}
    (hp : p ∈ (Nat.card G).primeFactors) (y : sylowSubgroup G p) : G :=
  sylowDirectProductEquiv G (Function.update ((sylowDirectProductEquiv G).symm x) ⟨p, hp⟩ y)

private lemma sylowComp_replaceSylowComp (x : G) {p q : ℕ}
    (hp : p ∈ (Nat.card G).primeFactors) (hq : q ∈ (Nat.card G).primeFactors)
    (y : sylowSubgroup G p) :
    sylowComp q (replaceSylowComp x hp y) = if q = p then (y : G) else sylowComp q x := by
  rw [replaceSylowComp, sylowComp_eq_coe_symm hq, MulEquiv.symm_apply_apply]
  by_cases hqp : q = p
  · subst hqp; simp
  · have hne : (⟨q, hq⟩ : (Nat.card G).primeFactors) ≠ ⟨p, hp⟩ :=
      fun h ↦ hqp (congrArg Subtype.val h)
    rw [Function.update_of_ne hne, sylowComp_eq_coe_symm hq x]; simp only [hqp, ↓reduceIte]

private noncomputable def replaceSylowProdComp {I : Finset ℕ}
    (hI : I ⊆ (Nat.card G).primeFactors) (x : sylowProdSubgroup G I)
    {p : ℕ} (hp : p ∈ I) (y : sylowSubgroup G p) : sylowProdSubgroup G I :=
  sylowProdSubgroupEquiv hI (Function.update ((sylowProdSubgroupEquiv hI).symm x) ⟨p, hp⟩ y)

private lemma sylowComp_replaceSylowProdComp {I : Finset ℕ}
    (hI : I ⊆ (Nat.card G).primeFactors) (x : sylowProdSubgroup G I)
    {p q : ℕ} (hp : p ∈ I) (hq : q ∈ I) (y : sylowSubgroup G p) :
    sylowComp q (replaceSylowProdComp hI x hp y).1 =
      if q = p then (y : G) else sylowComp q x.1 := by
  rw [← sylowProdSubgroupEquiv_symm_apply hI _ ⟨q, hq⟩, replaceSylowProdComp,
    MulEquiv.symm_apply_apply]
  by_cases hqp : q = p
  · subst hqp; simp
  · have hne : (⟨q, hq⟩ : I) ≠ ⟨p, hp⟩ := fun h ↦ hqp (congrArg Subtype.val h)
    rw [Function.update_of_ne hne, sylowProdSubgroupEquiv_symm_apply]; simp only [hqp, ↓reduceIte]

private lemma mem_zpowers_sylowProdSubgroup_iff {I : Finset ℕ}
    (hI : I ⊆ (Nat.card G).primeFactors) (u v : sylowProdSubgroup G I) :
    u ∈ Subgroup.zpowers v ↔ ∀ p ∈ I, sylowComp p u.1 ∈ Subgroup.zpowers (sylowComp p v.1) := by
  rw [mem_zpowers_subtype_iff, mem_zpowers_iff_forall_sylowComp]
  refine ⟨fun h p hp ↦ h p (hI hp), fun h p hp ↦ ?_⟩
  by_cases hpI : p ∈ I
  · exact h p hpI
  · rw [mem_sylowProdSubgroup_iff.mp u.2 p hp hpI]; exact one_mem _

private lemma zpowers_sylowProdSubgroup_eq_iff {I : Finset ℕ}
    (hI : I ⊆ (Nat.card G).primeFactors) (u v : sylowProdSubgroup G I) :
    Subgroup.zpowers u = Subgroup.zpowers v ↔
      ∀ p ∈ I, Subgroup.zpowers (sylowComp p u.1) = Subgroup.zpowers (sylowComp p v.1) := by
  simp only [le_antisymm_iff, Subgroup.zpowers_le, mem_zpowers_sylowProdSubgroup_iff hI]
  exact ⟨fun ⟨h1, h2⟩ p hp ↦ ⟨h1 p hp, h2 p hp⟩,
    fun h ↦ ⟨fun p hp ↦ (h p hp).1, fun p hp ↦ (h p hp).2⟩⟩

omit [Finite G] [Group.IsNilpotent G] in
private lemma isMaximalCyclicSubgroup_zpowers_iff_of_replace {α : Type*} [Group α] {S : Finset ℕ}
    (comp : ℕ → α → G) (mem_comp : ∀ p x, comp p x ∈ sylowSubgroup G p)
    (hmem_iff : ∀ u v : α, u ∈ Subgroup.zpowers v ↔ ∀ p ∈ S, comp p u ∈ Subgroup.zpowers (comp p v))
    (heq_iff : ∀ u v : α, Subgroup.zpowers u = Subgroup.zpowers v ↔
      ∀ p ∈ S, Subgroup.zpowers (comp p u) = Subgroup.zpowers (comp p v))
    (rep : α → ∀ p ∈ S, sylowSubgroup G p → α)
    (hrep : ∀ x p (hp : p ∈ S) (y : sylowSubgroup G p) q, q ∈ S →
      comp q (rep x p hp y) = if q = p then (y : G) else comp q x)
    {x : α} :
    Group.IsMaximalCyclicSubgroup (Subgroup.zpowers x) ↔
      ∀ p ∈ S, Group.IsMaximalCyclicSubgroup
        (Subgroup.zpowers (⟨comp p x, mem_comp p x⟩ : sylowSubgroup G p)) := by
  have hsub : ∀ {u : α}, Group.IsMaximalCyclicSubgroup (Subgroup.zpowers u) ↔
      ∀ v : α, u ∈ Subgroup.zpowers v → Subgroup.zpowers u = Subgroup.zpowers v := by
    intro u; refine ⟨fun hM v huv ↦
      hM.eq_of_le (Subgroup.isCyclic_zpowers v) (Subgroup.zpowers_le.mpr huv), fun hall ↦
      ⟨Subgroup.isCyclic_zpowers u, fun K hK hle ↦ ?_⟩⟩
    obtain ⟨v, rfl⟩ := K.isCyclic_iff_exists_zpowers_eq.mp hK
    exact hall v (hle (Subgroup.mem_zpowers u))
  rw [hsub]; refine ⟨fun hM p hp ↦ ?_, fun hall y hxy ↦ ?_⟩
  · rw [isMaximalCyclicSubgroup_zpowers_subtype_iff]; intro y hxy
    rw [mem_zpowers_subtype_iff] at hxy; let z : α := rep x p hp y
    have hxz : x ∈ Subgroup.zpowers z := by
      rw [hmem_iff]; intro q hq; rw [hrep x p hp y q hq]
      split_ifs with hqp
      · subst hqp; exact hxy
      · exact Subgroup.mem_zpowers _
    rw [zpowers_subtype_eq_iff]
    simpa [z, hrep x p hp y p hp] using (heq_iff x z).mp (hM z hxz) p hp
  · rw [hmem_iff] at hxy; rw [heq_iff]; intro p hp
    exact zpowers_subtype_eq_iff.mp <| (isMaximalCyclicSubgroup_zpowers_subtype_iff.mp (hall p hp))
      ⟨comp p y, mem_comp p y⟩ (mem_zpowers_subtype_iff.mpr (hxy p hp))

omit [Finite G] [Group.IsNilpotent G] in
private lemma unique_isMaximalCyclicSubgroup_iff_of_replace {α : Type*} [Group α] {S : Finset ℕ}
    (comp : ℕ → α → G) (mem_comp : ∀ p x, comp p x ∈ sylowSubgroup G p)
    (hmem_iff : ∀ u v : α, u ∈ Subgroup.zpowers v ↔ ∀ p ∈ S, comp p u ∈ Subgroup.zpowers (comp p v))
    (heq_iff : ∀ u v : α, Subgroup.zpowers u = Subgroup.zpowers v ↔
      ∀ p ∈ S, Subgroup.zpowers (comp p u) = Subgroup.zpowers (comp p v))
    (hmax_iff : ∀ w : α, Group.IsMaximalCyclicSubgroup (Subgroup.zpowers w) ↔
      ∀ p ∈ S, Group.IsMaximalCyclicSubgroup
        (Subgroup.zpowers (⟨comp p w, mem_comp p w⟩ : sylowSubgroup G p)))
    (rep : α → ∀ p ∈ S, sylowSubgroup G p → α)
    (hrep : ∀ x p (hp : p ∈ S) (y : sylowSubgroup G p) q, q ∈ S →
      comp q (rep x p hp y) = if q = p then (y : G) else comp q x)
    {x y : α} :
    (Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y) ∧ x ∈ Subgroup.zpowers y ∧
      ∀ M : Subgroup α, Group.IsMaximalCyclicSubgroup M → x ∈ M → M = Subgroup.zpowers y) ↔
      ∀ p ∈ S,
        Group.IsMaximalCyclicSubgroup
          (Subgroup.zpowers (⟨comp p y, mem_comp p y⟩ : sylowSubgroup G p)) ∧
        (⟨comp p x, mem_comp p x⟩ : sylowSubgroup G p) ∈
          Subgroup.zpowers (⟨comp p y, mem_comp p y⟩ : sylowSubgroup G p) ∧
        ∀ Mp : Subgroup (sylowSubgroup G p), Group.IsMaximalCyclicSubgroup Mp →
          (⟨comp p x, mem_comp p x⟩ : sylowSubgroup G p) ∈ Mp →
          Mp = Subgroup.zpowers (⟨comp p y, mem_comp p y⟩ : sylowSubgroup G p) := by
  constructor
  · rintro ⟨hMy, hxy, huniq⟩ p hp
    refine ⟨(hmax_iff y).mp hMy p hp,
      mem_zpowers_subtype_iff.mpr ((hmem_iff x y).mp hxy p hp), fun Mp hMp hxMp ↦ ?_⟩
    obtain ⟨zp, rfl⟩ := Mp.isCyclic_iff_exists_zpowers_eq.mp hMp.isCyclic
    let z : α := rep y p hp zp
    have hMz : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers z) := by
      rw [hmax_iff]; intro q hq; by_cases hqp : q = p
      · subst hqp
        rw [show (⟨comp q z, mem_comp q z⟩ : sylowSubgroup G q) = zp from
          Subtype.ext (by simp [z, hrep y q hp zp q hq])]; exact hMp
      · rw [show (⟨comp q z, mem_comp q z⟩ : sylowSubgroup G q) = ⟨comp q y, mem_comp q y⟩ from
          Subtype.ext (by simp [z, hrep y p hp zp q hq, hqp])]; exact (hmax_iff y).mp hMy q hq
    have hxz : x ∈ Subgroup.zpowers z := by
      rw [hmem_iff]; intro q hq; rw [hrep y p hp zp q hq]
      split_ifs with hqp
      · subst hqp; exact mem_zpowers_subtype_iff.mp hxMp
      · exact (hmem_iff x y).mp hxy q hq
    rw [zpowers_subtype_eq_iff]
    simpa [z, hrep y p hp zp p hp] using (heq_iff z y).mp (huniq (Subgroup.zpowers z) hMz hxz) p hp
  · intro hall
    refine ⟨(hmax_iff y).mpr fun p hp ↦ (hall p hp).1,
      (hmem_iff x y).mpr fun p hp ↦ mem_zpowers_subtype_iff.mp (hall p hp).2.1, fun M hM hxM ↦ ?_⟩
    obtain ⟨z, rfl⟩ := M.isCyclic_iff_exists_zpowers_eq.mp hM.isCyclic
    rw [heq_iff]; intro p hp
    exact zpowers_subtype_eq_iff.mp <| (hall p hp).2.2 _ ((hmax_iff z).mp hM p hp)
      (mem_zpowers_subtype_iff.mpr ((hmem_iff x z).mp hxM p hp))

/-- `Subgroup.zpowers x` is maximal cyclic in `G` iff each `⟨sylowComp p x, _⟩` is maximal cyclic.
-/
theorem isMaximalCyclicSubgroup_zpowers_iff {x : G} :
    Group.IsMaximalCyclicSubgroup (Subgroup.zpowers x) ↔
      ∀ p ∈ (Nat.card G).primeFactors,
        Group.IsMaximalCyclicSubgroup
          (Subgroup.zpowers (⟨sylowComp p x, sylowComp_mem p x⟩ : sylowSubgroup G p)) :=
  isMaximalCyclicSubgroup_zpowers_iff_of_replace (α := G) (fun p x ↦ sylowComp p x) sylowComp_mem
    (fun _ _ ↦ mem_zpowers_iff_forall_sylowComp) (fun _ _ ↦ zpowers_eq_iff_forall_sylowComp)
    (fun x _ hp y ↦ replaceSylowComp x hp y)
    (fun x _ hp y _ hq ↦ sylowComp_replaceSylowComp x hp hq y)

/-- `Subgroup.zpowers ⟨x, hx⟩` is maximal cyclic in `sylowProdSubgroup G I` iff each `p ∈ I`
component is maximal cyclic in `sylowSubgroup G p`. -/
theorem isMaximalCyclicSubgroup_sylowProdSubgroup_iff {I : Finset ℕ}
    (hI : I ⊆ (Nat.card G).primeFactors) {x : G} (hx : x ∈ sylowProdSubgroup G I) :
    Group.IsMaximalCyclicSubgroup (Subgroup.zpowers (⟨x, hx⟩ : sylowProdSubgroup G I)) ↔
      ∀ p ∈ I,
        Group.IsMaximalCyclicSubgroup
          (Subgroup.zpowers (⟨sylowComp p x, sylowComp_mem p x⟩ : sylowSubgroup G p)) :=
  isMaximalCyclicSubgroup_zpowers_iff_of_replace (α := sylowProdSubgroup G I)
    (fun p u ↦ sylowComp p u.1) (fun p u ↦ sylowComp_mem p u.1)
    (mem_zpowers_sylowProdSubgroup_iff hI) (zpowers_sylowProdSubgroup_eq_iff hI)
    (fun u _ hp y ↦ replaceSylowProdComp hI u hp y)
    (fun u _ hp y _ hq ↦ sylowComp_replaceSylowProdComp hI u hp hq y)

/-- If `Subgroup.zpowers x` is maximal cyclic in `G`, then
`sylowSupport x = (Nat.card G).primeFactors`. -/
theorem sylowSupport_eq_primeFactors_of_isMaximalCyclicSubgroup {x : G}
    (hx : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers x)) :
    sylowSupport x = (Nat.card G).primeFactors := by
  ext p; rw [mem_sylowSupport_iff]; refine ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, fun h1 ↦ ?_⟩⟩
  have hMp := isMaximalCyclicSubgroup_zpowers_iff.mp hx p hp
  have hbot : Subgroup.zpowers (⟨sylowComp p x, sylowComp_mem p x⟩ : sylowSubgroup G p) = ⊥ := by
    rw [Subgroup.zpowers_eq_bot]; exact Subtype.ext h1
  rw [hbot] at hMp
  have : Nontrivial (sylowSubgroup G p) :=
    (Subgroup.nontrivial_iff_ne_bot _).mpr (sylowSubgroup_ne_bot_of_mem_primeFactors hp)
  exact Group.not_isMaximalCyclicSubgroup_bot hMp

omit [Group.IsNilpotent G] in
/-- `(orderOf x).factorization p ≤ (Nat.card G).factorization p` for any prime `p`. -/
theorem factorization_orderOf_le_card (p : ℕ) (x : G) :
    (orderOf x).factorization p ≤ (Nat.card G).factorization p :=
  (Nat.factorization_le_iff_dvd (orderOf_pos x).ne' Nat.card_pos.ne').mpr (orderOf_dvd_natCard x) p

/-- If `sylowSubgroup G p` is not cyclic, then
`(orderOf x).factorization p < (Nat.card G).factorization p`. -/
theorem factorization_orderOf_lt_card_of_not_isCyclic {p : ℕ}
    (hp : p ∈ (Nat.card G).primeFactors) (hnc : ¬ IsCyclic (sylowSubgroup G p)) (x : G) :
    (orderOf x).factorization p < (Nat.card G).factorization p := by
  refine lt_of_le_of_ne (factorization_orderOf_le_card p x) fun heq ↦ hnc ?_
  refine isCyclic_of_orderOf_eq_card (⟨sylowComp p x, sylowComp_mem p x⟩ : sylowSubgroup G p) ?_
  rw [Subgroup.orderOf_mk, orderOf_sylowComp_eq_prime_pow hp x, heq,
    card_sylowSubgroup (Nat.prime_of_mem_primeFactors hp)]

/-- If `sylowSubgroup G p` is cyclic and `⟨sylowComp p x, _⟩` generates a maximal cyclic subgroup,
then `(orderOf x).factorization p = (Nat.card G).factorization p`. -/
theorem factorization_orderOf_eq_card_of_isCyclic {p : ℕ}
    (hp : p ∈ (Nat.card G).primeFactors) (hcyc : IsCyclic (sylowSubgroup G p)) {x : G}
    (hmax : Group.IsMaximalCyclicSubgroup
      (Subgroup.zpowers (⟨sylowComp p x, sylowComp_mem p x⟩ : sylowSubgroup G p))) :
    (orderOf x).factorization p = (Nat.card G).factorization p := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have htop : Subgroup.zpowers (⟨sylowComp p x, sylowComp_mem p x⟩ : sylowSubgroup G p) = ⊤ :=
    (@Group.isMaximalCyclicSubgroup_iff_eq_top_of_isCyclic _ _ hcyc _).mp hmax
  have hord := orderOf_eq_card_of_zpowers_eq_top htop
  rw [Subgroup.orderOf_mk, orderOf_sylowComp_eq_prime_pow hp x, card_sylowSubgroup hprime] at hord
  exact Nat.pow_right_injective hprime.two_le hord

/-- `Subgroup.zpowers y` is the unique maximal cyclic subgroup of `G` containing `x` iff the
corresponding Sylow components hold for every `p ∈ (Nat.card G).primeFactors`. -/
theorem unique_isMaximalCyclicSubgroup_iff_forall_sylowComp {x y : G} :
    (Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y) ∧ x ∈ Subgroup.zpowers y ∧
      ∀ M : Subgroup G, Group.IsMaximalCyclicSubgroup M → x ∈ M → M = Subgroup.zpowers y) ↔
      ∀ p ∈ (Nat.card G).primeFactors,
        Group.IsMaximalCyclicSubgroup
          (Subgroup.zpowers (⟨sylowComp p y, sylowComp_mem p y⟩ : sylowSubgroup G p)) ∧
        (⟨sylowComp p x, sylowComp_mem p x⟩ : sylowSubgroup G p) ∈
          Subgroup.zpowers (⟨sylowComp p y, sylowComp_mem p y⟩ : sylowSubgroup G p) ∧
        ∀ Mp : Subgroup (sylowSubgroup G p),
          Group.IsMaximalCyclicSubgroup Mp →
          (⟨sylowComp p x, sylowComp_mem p x⟩ : sylowSubgroup G p) ∈ Mp →
          Mp = Subgroup.zpowers (⟨sylowComp p y, sylowComp_mem p y⟩ : sylowSubgroup G p) :=
  unique_isMaximalCyclicSubgroup_iff_of_replace (α := G) (fun p x ↦ sylowComp p x) sylowComp_mem
    (fun _ _ ↦ mem_zpowers_iff_forall_sylowComp) (fun _ _ ↦ zpowers_eq_iff_forall_sylowComp)
    (fun _ ↦ isMaximalCyclicSubgroup_zpowers_iff)
    (fun x _ hp y ↦ replaceSylowComp x hp y)
    (fun x _ hp y _ hq ↦ sylowComp_replaceSylowComp x hp hq y)

/-- Partial-product version of `unique_isMaximalCyclicSubgroup_iff_forall_sylowComp`. -/
theorem unique_isMaximalCyclicSubgroup_sylowProdSubgroup_iff {I : Finset ℕ}
    (hI : I ⊆ (Nat.card G).primeFactors) {x y : G}
    (hx : x ∈ sylowProdSubgroup G I) (hy : y ∈ sylowProdSubgroup G I) :
    (Group.IsMaximalCyclicSubgroup (Subgroup.zpowers (⟨y, hy⟩ : sylowProdSubgroup G I)) ∧
      (⟨x, hx⟩ : sylowProdSubgroup G I) ∈
        Subgroup.zpowers (⟨y, hy⟩ : sylowProdSubgroup G I) ∧
      ∀ M : Subgroup (sylowProdSubgroup G I),
        Group.IsMaximalCyclicSubgroup M →
        (⟨x, hx⟩ : sylowProdSubgroup G I) ∈ M →
        M = Subgroup.zpowers (⟨y, hy⟩ : sylowProdSubgroup G I)) ↔
      ∀ p ∈ I,
        Group.IsMaximalCyclicSubgroup
          (Subgroup.zpowers (⟨sylowComp p y, sylowComp_mem p y⟩ : sylowSubgroup G p)) ∧
        (⟨sylowComp p x, sylowComp_mem p x⟩ : sylowSubgroup G p) ∈
          Subgroup.zpowers (⟨sylowComp p y, sylowComp_mem p y⟩ : sylowSubgroup G p) ∧
        ∀ Mp : Subgroup (sylowSubgroup G p),
          Group.IsMaximalCyclicSubgroup Mp →
          (⟨sylowComp p x, sylowComp_mem p x⟩ : sylowSubgroup G p) ∈ Mp →
          Mp = Subgroup.zpowers (⟨sylowComp p y, sylowComp_mem p y⟩ : sylowSubgroup G p) :=
  unique_isMaximalCyclicSubgroup_iff_of_replace (α := sylowProdSubgroup G I)
    (fun p u ↦ sylowComp p u.1) (fun p u ↦ sylowComp_mem p u.1)
    (mem_zpowers_sylowProdSubgroup_iff hI) (zpowers_sylowProdSubgroup_eq_iff hI)
    (fun w ↦ isMaximalCyclicSubgroup_sylowProdSubgroup_iff hI w.2)
    (fun u _ hp y ↦ replaceSylowProdComp hI u hp y)
    (fun u _ hp y _ hq ↦ sylowComp_replaceSylowProdComp hI u hp hq y)

/-- `Subgroup.zpowers x` is a maximal cyclic subgroup of `G` of minimum order iff for every
`p ∈ (Nat.card G).primeFactors`, `⟨sylowComp p x, _⟩` generates one of minimum order. -/
theorem isMaximalCyclicSubgroup_min_order_iff {x : G} :
    (Group.IsMaximalCyclicSubgroup (Subgroup.zpowers x) ∧
      ∀ M : Subgroup G, Group.IsMaximalCyclicSubgroup M → orderOf x ≤ Nat.card M) ↔
      ∀ p ∈ (Nat.card G).primeFactors,
        Group.IsMaximalCyclicSubgroup
          (Subgroup.zpowers (⟨sylowComp p x, sylowComp_mem p x⟩ : sylowSubgroup G p)) ∧
        ∀ Mp : Subgroup (sylowSubgroup G p),
          Group.IsMaximalCyclicSubgroup Mp →
          orderOf (sylowComp p x) ≤ Nat.card Mp := by
  constructor
  · rintro ⟨hMx, hmin⟩ p hp
    refine ⟨isMaximalCyclicSubgroup_zpowers_iff.mp hMx p hp, fun Mp hMp ↦ ?_⟩
    obtain ⟨zp, rfl⟩ := Mp.isCyclic_iff_exists_zpowers_eq.mp hMp.isCyclic
    let z : G := replaceSylowComp x hp zp
    have hMz : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers z) := by
      rw [isMaximalCyclicSubgroup_zpowers_iff]; intro q hq
      by_cases hqp : q = p
      · subst hqp
        rw [show (⟨sylowComp q z, sylowComp_mem q z⟩ : sylowSubgroup G q) = zp from
          Subtype.ext (by simp [z, sylowComp_replaceSylowComp x hp hp zp])]; exact hMp
      · rw [show (⟨sylowComp q z, sylowComp_mem q z⟩ : sylowSubgroup G q) =
            ⟨sylowComp q x, sylowComp_mem q x⟩ from
          Subtype.ext (by simp [z, sylowComp_replaceSylowComp x hp hq zp, hqp])]
        exact isMaximalCyclicSubgroup_zpowers_iff.mp hMx q hq
    have hle : orderOf x ≤ orderOf z := by
      simpa [Nat.card_zpowers] using hmin (Subgroup.zpowers z) hMz
    rw [orderOf_eq_prod_sylowComp x, orderOf_eq_prod_sylowComp z,
      ← Finset.mul_prod_erase _ _ hp, ← Finset.mul_prod_erase _ _ hp] at hle
    have hrest_eq : ∏ q ∈ (Nat.card G).primeFactors.erase p, orderOf (sylowComp q z) =
        ∏ q ∈ (Nat.card G).primeFactors.erase p, orderOf (sylowComp q x) := by
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      rw [sylowComp_replaceSylowComp x hp (Finset.mem_of_mem_erase hq) zp]
      simp only [Finset.ne_of_mem_erase hq, ↓reduceIte]
    rw [hrest_eq] at hle
    have hord_le : orderOf (sylowComp p x) ≤ orderOf (sylowComp p z) :=
      Nat.le_of_mul_le_mul_right hle (Finset.prod_pos fun q _ ↦ orderOf_pos _)
    rw [Nat.card_zpowers, Subgroup.orderOf_mk]
    simpa [z, sylowComp_replaceSylowComp x hp hp zp] using hord_le
  · intro hall
    refine ⟨isMaximalCyclicSubgroup_zpowers_iff.mpr fun p hp ↦ (hall p hp).1, fun M hM ↦ ?_⟩
    obtain ⟨z, rfl⟩ := M.isCyclic_iff_exists_zpowers_eq.mp hM.isCyclic
    rw [Nat.card_zpowers, orderOf_eq_prod_sylowComp x, orderOf_eq_prod_sylowComp z]
    refine Finset.prod_le_prod fun p hp ↦ ?_
    simpa [Nat.card_zpowers, Subgroup.orderOf_mk] using
      (hall p hp).2 _ (isMaximalCyclicSubgroup_zpowers_iff.mp hM p hp)

end SupportAndCyclic

/-! ### Finite $p$-Group Helpers -/

section PGroupHelpers

private lemma card_pow_prime_eq_one_gt_of_not_isCyclic {A : Type*} [Group A] [Finite A]
    (hcomm : ∀ a b : A, a * b = b * a) {p : ℕ} (hp : p.Prime) (hA : IsPGroup p A)
    (hnc : ¬ IsCyclic A) : p < Nat.card {a : A // a ^ p = 1} := by
  let _ : CommGroup A := { ‹Group A› with mul_comm := hcomm }
  classical
  have : Fact p.Prime := ⟨hp⟩
  have _ : Fintype A := Fintype.ofFinite A
  let f : A →* A := powMonoidHom p
  have hker_card : Nat.card f.ker = Nat.card {a : A // a ^ p = 1} :=
    Nat.card_congr ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← hker_card]; by_contra hle; push Not at hle
  have hpow_le : ∀ k : ℕ, Nat.card (powMonoidHom (α := A) (p ^ k)).ker ≤ p ^ k := by
    intro k; induction k with
    | zero =>
      have hsub : (powMonoidHom (α := A) (p ^ 0)).ker = ⊥ := by ext a; simp
      rw [hsub, Nat.card_unique]; simp
    | succ k ih =>
      let K : Subgroup A := (powMonoidHom (p ^ (k + 1))).ker
      let L : Subgroup A := (powMonoidHom (p ^ k)).ker
      let g : K →* L :=
        { toFun := fun x ↦ ⟨x.1 ^ p, by
            change (x.1 ^ p) ^ (p ^ k) = 1; rw [← pow_mul, ← pow_succ']; exact x.2⟩
          map_one' := by ext; simp
          map_mul' := fun x y ↦ by ext; simp [mul_pow] }
      have hker_g : Nat.card g.ker ≤ Nat.card f.ker := by
        refine Nat.card_le_card_of_injective
          (f := fun x : g.ker ↦ (⟨x.1.1, congrArg Subtype.val x.2⟩ : f.ker)) ?_
        rintro ⟨⟨a, _⟩, _⟩ ⟨⟨b, _⟩, _⟩ hab
        have heq : a = b := congrArg (fun z : f.ker ↦ (z : A)) hab; subst heq; rfl
      have hrange_g : Nat.card g.range ≤ Nat.card L :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      have hcardK : Nat.card K = Nat.card g.range * Nat.card g.ker := by
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup g.ker
        have h2 : Nat.card (K ⧸ g.ker) = Nat.card g.range :=
          Nat.card_congr (QuotientGroup.quotientKerEquivRange g).toEquiv
        rw [← h2, h1]
      rw [show (powMonoidHom (α := A) (p ^ (k + 1))).ker = K from rfl, hcardK, pow_succ]
      exact (Nat.mul_le_mul hrange_g hker_g).trans (Nat.mul_le_mul ih hle)
  apply hnc; refine isCyclic_of_card_pow_eq_one_le (α := A) fun n hn ↦ ?_
  set k : ℕ := n.factorization p
  have hsub : Finset.univ.filter (fun a : A ↦ a ^ n = 1) ⊆
      Finset.univ.filter (fun a : A ↦ a ^ (p ^ k) = 1) := by
    intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    obtain ⟨m, hm⟩ := IsPGroup.iff_orderOf.mp hA a
    have hmk : m ≤ k := (hp.pow_dvd_iff_le_factorization hn.ne').mp
      (hm ▸ orderOf_dvd_iff_pow_eq_one.mpr ha)
    exact orderOf_dvd_iff_pow_eq_one.mp (hm ▸ Nat.pow_dvd_pow p hmk)
  have hcard_ker : (Finset.univ.filter (fun a : A ↦ a ^ (p ^ k) = 1)).card =
      Nat.card (powMonoidHom (α := A) (p ^ k)).ker := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
  exact (Finset.card_le_card hsub).trans
    (hcard_ker ▸ (hpow_le k).trans (Nat.le_of_dvd hn (Nat.ordProj_dvd n p)))

/-- In a finite `p`-group `P` with noncyclic center, for any cyclic subgroup `H ≤ P` there exists
a central element `u ∈ Subgroup.center P` with `u ∉ H` and `orderOf u = p`. -/
theorem exists_mem_center_orderOf_eq_prime_not_mem {P : Type*} [Group P] [Finite P] {p : ℕ}
    (hp : p.Prime) (hP : IsPGroup p P) (hZ : ¬ IsCyclic (Subgroup.center P))
    {H : Subgroup P} (hH : IsCyclic H) :
    ∃ u : P, u ∈ Subgroup.center P ∧ u ∉ H ∧ orderOf u = p := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have _ : Fintype H := Fintype.ofFinite H
  have hZP : IsPGroup p (Subgroup.center P) := hP.to_subgroup (Subgroup.center P)
  have hZcomm : ∀ a b : Subgroup.center P, a * b = b * a := fun a b ↦
    Subtype.ext (Subgroup.mem_center_iff.mp b.2 a.1)
  have hgt : p < Nat.card {a : Subgroup.center P // a ^ p = 1} :=
    card_pow_prime_eq_one_gt_of_not_isCyclic hZcomm hp hZP hZ
  by_contra hnone; push Not at hnone
  have hsub : ∀ a : Subgroup.center P, a ^ p = 1 → (a : P) ∈ H := by
    intro a ha; by_cases ha1 : a = 1
    · rw [ha1]; exact one_mem H
    · by_contra haH
      have hap : (a : P) ^ p = 1 := by simpa using congrArg Subtype.val ha
      have ha_ne1 : (a : P) ≠ 1 := fun h1 ↦ ha1 (Subtype.ext h1)
      have hord_ne1 : orderOf (a : P) ≠ 1 := fun h ↦ ha_ne1 (orderOf_eq_one_iff.mp h)
      have hord : orderOf (a : P) = p :=
        ((Nat.Prime.dvd_iff_eq hp hord_ne1).mp (orderOf_dvd_iff_pow_eq_one.mpr hap)).symm
      exact hnone (a : P) a.2 haH hord
  have hle_card : Nat.card {a : Subgroup.center P // a ^ p = 1} ≤ Nat.card {b : H // b ^ p = 1} :=
    Nat.card_le_card_of_injective
      (f := fun a : {a : Subgroup.center P // a ^ p = 1} ↦
        (⟨⟨a.1.1, hsub a.1 a.2⟩, Subtype.ext (by simpa using congrArg Subtype.val a.2)⟩ :
          {b : H // b ^ p = 1}))
      fun ⟨⟨a, _⟩, _⟩ ⟨⟨b, _⟩, _⟩ hab ↦ by
        have heq : a = b := congrArg (fun z : {b : H // b ^ p = 1} ↦ (z.1 : P)) hab
        subst heq; rfl
  have hHle : Nat.card {b : H // b ^ p = 1} ≤ p := by
    let _ := hH
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact IsCyclic.card_pow_eq_one_le hp.pos
  omega

/-- In a finite `p`-group `P`, if `Subgroup.zpowers v` is not a maximal cyclic subgroup of `P`,
then `v` has a `p`-th root in `P` (`∃ z : P, z ^ p = v`). -/
theorem exists_pow_prime_eq_of_not_isMaximalCyclicSubgroup {P : Type*} [Group P] [Finite P] {p : ℕ}
    (hp : p.Prime) (hP : IsPGroup p P) {v : P}
    (hv : ¬ Group.IsMaximalCyclicSubgroup (Subgroup.zpowers v)) :
    ∃ z : P, z ^ p = v := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Group.isMaximalCyclicSubgroup_iff] at hv; push Not at hv
  obtain ⟨K, hK, hle, hne⟩ := hv (Subgroup.isCyclic_zpowers v)
  obtain ⟨w, rfl⟩ := K.isCyclic_iff_exists_zpowers_eq.mp hK
  obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr (hle (Subgroup.mem_zpowers v))
  have hwk : w ^ k = v := hk
  have hlt : orderOf v < orderOf w := by
    refine lt_of_le_of_ne (by simpa [Nat.card_zpowers] using Subgroup.card_le_of_le hle) ?_
    intro heq
    apply hne (SetLike.coe_injective (Set.Finite.eq_of_subset_of_card_le (Set.toFinite _) hle ?_))
    simpa [Nat.card_eq_fintype_card, Nat.card_zpowers] using heq.ge
  obtain ⟨a, ha⟩ := IsPGroup.iff_orderOf.mp hP w
  have hpk : p ∣ k := by
    by_contra hnpk
    have hcop : Nat.Coprime (orderOf w) k := ha ▸ (hp.coprime_iff_not_dvd.mpr hnpk).pow_left a
    have hord_eq : orderOf v = orderOf w := by rw [← hwk, hcop.orderOf_pow]
    omega
  obtain ⟨m, rfl⟩ := hpk
  exact ⟨w ^ m, by rw [← pow_mul, mul_comm, hwk]⟩

end PGroupHelpers

end Papers.arxiv_2108_06088

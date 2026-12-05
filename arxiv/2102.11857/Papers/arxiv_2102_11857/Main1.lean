module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Shumyatsky, "Bounded conjugacy
   classes, commutators, and approximate subgroups", arXiv:2102.11857,
   https://arxiv.org/abs/2102.11857, DOI: https://doi.org/10.1093/qmath/haab049. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Additive.ApproximateSubgroup
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2102_11857.Preliminaries

import Papers.arxiv_2102_11857.GroupHelpers
import TauCeti.GroupTheory.Commutator

/-!
# Bounded Conjugacy Classes, Commutators, and Approximate Subgroups: Normal Closure Bound

This module formalizes Section 3 (``) of Pavel Shumyatsky's paper
*Bounded conjugacy classes, commutators, and approximate subgroups* (`arXiv:2102.11857`),
establishing that if $A$ is a $K$-approximate subgroup of a group $G$ whose elements have
conjugacy classes of size at most $n$, then the commutator subgroup of $\langle A^G \rangle$ is
finite of explicit $(K, n)$-bounded order, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2102_11857.approxNormalClosureCommutatorBound`,
  `Papers.arxiv_2102_11857.approxNormalClosureCommutatorBound_def`,
  `Papers.arxiv_2102_11857.one_le_approxNormalClosureCommutatorBound`:
  explicit positive $(K, n)$-dependent upper bound for the order of
  $[\langle A^G \rangle, \langle A^G \rangle]$.
- `Papers.arxiv_2102_11857.exists_minimal_covBySMul_sq`:
  minimal-cover extraction $A^2 \subseteq E A$ with $|E| \le K$ and witness equations
  $x_1 x_2 = e x_3$ ($x_i \in A$), implying $E \subseteq \langle A^G \rangle$.
- `Papers.arxiv_2102_11857.finite_and_card_commutator_normalClosure_le_of_covBySMul`,
  `Papers.arxiv_2102_11857.exists_card_commutator_normalClosure_le_of_covBySMul`:
  explicit-bound and uniform existential versions of `` for symmetric subsets $A$
  covering $A^2$ by at most $K$ left translates of $A$.
- `Papers.arxiv_2102_11857.finite_and_card_commutator_normalClosure_le`,
  `Papers.arxiv_2102_11857.exists_card_commutator_normalClosure_le`:
  explicit-bound and uniform existential versions of `` for Mathlib's canonical
  `IsApproximateSubgroup (K : ℝ) A`.
- `Papers.arxiv_2102_11857.main1_nondegenerate_witness`:
  unconditional non-degenerate joint-hypothesis witness in `DihedralGroup 4` (`K = 2`, `n = 2`)
  with nontrivial commutator subgroup of `normalClosure A`.

## Source correspondence

- `main.tex` (`arXiv:2102.11857`), Section 1 & Section 3:
  - `` — `Papers.arxiv_2102_11857.approxNormalClosureCommutatorBound`,
    `Papers.arxiv_2102_11857.approxNormalClosureCommutatorBound_def`,
    `Papers.arxiv_2102_11857.one_le_approxNormalClosureCommutatorBound`,
    `Papers.arxiv_2102_11857.exists_minimal_covBySMul_sq`,
    `Papers.arxiv_2102_11857.finite_and_card_commutator_normalClosure_le_of_covBySMul`,
    `Papers.arxiv_2102_11857.exists_card_commutator_normalClosure_le_of_covBySMul`,
    `Papers.arxiv_2102_11857.finite_and_card_commutator_normalClosure_le`,
    `Papers.arxiv_2102_11857.exists_card_commutator_normalClosure_le`,
    `Papers.arxiv_2102_11857.main1_nondegenerate_witness`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2102_11857

public section

open Subgroup
open scoped Pointwise commutatorElement

universe u

/-- Explicit `(K, n)`-dependent upper bound for the order of `_root_.commutator ↥H` where
`H = normalClosure A` and `A` is a `K`-approximate subgroup whose elements have conjugacy classes
of size at most `n`. -/
def approxNormalClosureCommutatorBound (K n : ℕ) : ℕ :=
  (commutatorNormalClosureBound n) ^ (3 * K + n ^ ((n - 1) * n) + 1)

/-- Unfolding of `approxNormalClosureCommutatorBound`. -/
lemma approxNormalClosureCommutatorBound_def (K n : ℕ) :
    approxNormalClosureCommutatorBound K n =
      (commutatorNormalClosureBound n) ^ (3 * K + n ^ ((n - 1) * n) + 1) := by
  rfl

/-- `approxNormalClosureCommutatorBound K n` is always at least `1`. -/
theorem one_le_approxNormalClosureCommutatorBound (K n : ℕ) :
    1 ≤ approxNormalClosureCommutatorBound K n := by
  rw [approxNormalClosureCommutatorBound_def]
  exact Nat.one_le_pow _ _ (one_le_commutatorNormalClosureBound n)

/-- Minimal-cover extraction from `CovBySMul G (K : ℝ) (A ^ 2) A`: there exists `E : Finset G`
with `E.card ≤ K` and `A * A ⊆ (E : Set G) * A` such that every `e ∈ E` satisfies
`x₁ * x₂ = e * x₃` for some `x₁, x₂, x₃ ∈ A`, and hence `e ∈ normalClosure A`. -/
theorem exists_minimal_covBySMul_sq {G : Type*} [Group G] {K : ℕ} {A : Set G}
    (hCov : CovBySMul G (K : ℝ) (A ^ 2) A) :
    ∃ E : Finset G, E.card ≤ K ∧ A * A ⊆ (E : Set G) * A ∧
      ∀ e ∈ E, (∃ x₁ ∈ A, ∃ x₂ ∈ A, ∃ x₃ ∈ A, x₁ * x₂ = e * x₃) ∧
        e ∈ normalClosure A := by
  classical
  obtain ⟨F, hF_card, hF_cov⟩ := hCov
  have hF_card' : F.card ≤ K := Nat.cast_le.mp hF_card
  have hF_cov' : A * A ⊆ (F : Set G) * A := by
    simpa only [sq, smul_eq_mul] using hF_cov
  let C : Finset (Finset G) := F.powerset.filter fun E ↦ A * A ⊆ (E : Set G) * A
  have hF_mem : F ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl, hF_cov'⟩
  obtain ⟨E, hE_mem, hE_min⟩ := C.exists_min_image Finset.card ⟨F, hF_mem⟩
  obtain ⟨hE_sub, hE_cov⟩ := Finset.mem_filter.mp hE_mem
  have hE_sub' : E ⊆ F := Finset.mem_powerset.mp hE_sub
  refine ⟨E, (Finset.card_le_card hE_sub').trans hF_card', hE_cov, fun e heE ↦ ?_⟩
  have herase_not_mem : E.erase e ∉ C := by
    intro hmem
    have hle := hE_min (E.erase e) hmem
    have hlt := Finset.card_erase_lt_of_mem heE
    omega
  have herase_sub : E.erase e ⊆ F := (Finset.erase_subset e E).trans hE_sub'
  have hnot_cov : ¬ (A * A ⊆ ((E.erase e : Finset G) : Set G) * A) := fun hcov ↦
    herase_not_mem (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr herase_sub, hcov⟩)
  rw [Set.not_subset] at hnot_cov
  obtain ⟨z, hz_AA, hz_not⟩ := hnot_cov
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Set.mem_mul.mp hz_AA
  obtain ⟨e', he', x₃, hx₃, heq⟩ := Set.mem_mul.mp (hE_cov (Set.mul_mem_mul hx₁ hx₂))
  have hee' : e' = e := by
    by_contra hne
    apply hz_not
    exact Set.mem_mul.mpr
      ⟨e', Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, Finset.mem_coe.mp he'⟩),
        x₃, hx₃, heq⟩
  subst hee'
  refine ⟨⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, heq.symm⟩, ?_⟩
  have he_eq : e' = x₁ * x₂ * x₃⁻¹ := by
    rw [← heq, mul_inv_cancel_right]
  rw [he_eq]
  exact mul_mem (mul_mem (subset_normalClosure hx₁) (subset_normalClosure hx₂))
    (inv_mem (subset_normalClosure hx₃))

private lemma conjugatesOfSet_normal {G : Type*} [Group G] (A : Set G) :
    ∀ x ∈ Group.conjugatesOfSet A, ∀ g : G, g * x * g⁻¹ ∈ Group.conjugatesOfSet A := by
  intro x hx g
  rw [Group.mem_conjugatesOfSet_iff] at hx ⊢
  obtain ⟨a, ha, hax⟩ := hx
  exact ⟨a, ha, hax.trans (isConj_iff.mpr ⟨g, rfl⟩)⟩

private lemma conjugatesOfSet_symm {G : Type*} [Group G] {A : Set G} (hSymm : A⁻¹ = A) :
    (Group.conjugatesOfSet A)⁻¹ = Group.conjugatesOfSet A := by
  ext x
  simp only [Set.mem_inv, Group.mem_conjugatesOfSet_iff]
  constructor
  · rintro ⟨a, ha, hax⟩
    refine ⟨a⁻¹, hSymm ▸ Set.inv_mem_inv.mpr ha, ?_⟩
    simpa only [inv_inv] using TauCeti.isConj_inv_iff.mpr hax
  · rintro ⟨a, ha, hax⟩
    exact ⟨a⁻¹, hSymm ▸ Set.inv_mem_inv.mpr ha, TauCeti.isConj_inv_iff.mpr hax⟩

private lemma conjugatesOfSet_conjClass {G : Type*} [Group G] {A : Set G} {n : ℕ}
    (hConj : ∀ a ∈ A, (ConjClasses.mk a).carrier.Finite ∧ (ConjClasses.mk a).carrier.ncard ≤ n) :
    ∀ x ∈ Group.conjugatesOfSet A,
      (ConjClasses.mk x).carrier.Finite ∧ (ConjClasses.mk x).carrier.ncard ≤ n := by
  intro x hx
  rw [Group.mem_conjugatesOfSet_iff] at hx
  obtain ⟨a, ha, hax⟩ := hx
  rw [ConjClasses.mk_eq_mk_iff_isConj.mpr hax.symm]
  exact hConj a ha

private lemma exists_max_subgroup_conjClass {G : Type*} [Group G] {n : ℕ} {A : Set G}
    (hNonempty : A.Nonempty)
    (hConj : ∀ a ∈ A, (ConjClasses.mk a).carrier.Finite ∧ (ConjClasses.mk a).carrier.ncard ≤ n) :
    ∃ (m : ℕ) (a : G) (ha : a ∈ normalClosure A),
      a ∈ A ∧ 1 ≤ m ∧ m ≤ n ∧
        (ConjClasses.mk (⟨a, ha⟩ : ↥(normalClosure A))).carrier.Finite ∧
        (ConjClasses.mk (⟨a, ha⟩ : ↥(normalClosure A))).carrier.ncard = m ∧
        ∀ x ∈ A, ∀ hx : x ∈ normalClosure A,
          (ConjClasses.mk (⟨x, hx⟩ : ↥(normalClosure A))).carrier.Finite ∧
            (ConjClasses.mk (⟨x, hx⟩ : ↥(normalClosure A))).carrier.ncard ≤ m := by
  let H := normalClosure A
  let sizes : Set ℕ :=
    {k : ℕ | ∃ x ∈ A, ∃ hx : x ∈ H, (ConjClasses.mk (⟨x, hx⟩ : ↥H)).carrier.ncard = k}
  obtain ⟨a₀, ha₀⟩ := hNonempty
  have hne : sizes.Nonempty := ⟨_, a₀, ha₀, subset_normalClosure ha₀, rfl⟩
  have hle_n : ∀ k ∈ sizes, k ≤ n := by
    rintro k ⟨x, hxA, hxH, rfl⟩
    exact (conjClass_subgroup_finite_and_ncard_le H hxH (hConj x hxA).1).2.trans
      (hConj x hxA).2
  have hbdd : BddAbove sizes := ⟨n, hle_n⟩
  set m : ℕ := sSup sizes
  obtain ⟨a, haA, haH, ha_card⟩ := Nat.sSup_mem hne hbdd
  have hm_le : m ≤ n := csSup_le hne hle_n
  have ha_fin : (ConjClasses.mk (⟨a, haH⟩ : ↥H)).carrier.Finite :=
    (conjClass_subgroup_finite_and_ncard_le H haH (hConj a haA).1).1
  have hm_pos : 1 ≤ m := by
    dsimp only [m]
    rw [← ha_card]
    exact Nat.succ_le_of_lt
      ((Set.ncard_pos ha_fin).mpr ⟨⟨a, haH⟩, ConjClasses.mem_carrier_mk⟩)
  exact ⟨m, a, haH, haA, hm_pos, hm_le, ha_fin, ha_card, fun x hxA hxH ↦
    ⟨(conjClass_subgroup_finite_and_ncard_le H hxH (hConj x hxA).1).1,
      le_csSup hbdd ⟨x, hxA, hxH, rfl⟩⟩⟩

private lemma exists_conj_cover_and_centralizer {G : Type*} [Group G] {m n : ℕ} {A : Set G}
    (hn : 1 ≤ n) (hm_le : m ≤ n) (hSymm : A⁻¹ = A)
    (hConj : ∀ a ∈ A, (ConjClasses.mk a).carrier.Finite ∧ (ConjClasses.mk a).carrier.ncard ≤ n)
    {a : G} (haH : a ∈ normalClosure A)
    (ha_fin : (ConjClasses.mk (⟨a, haH⟩ : ↥(normalClosure A))).carrier.Finite)
    (ha_card : (ConjClasses.mk (⟨a, haH⟩ : ↥(normalClosure A))).carrier.ncard = m) :
    ∃ b : Fin m → ↥(normalClosure A),
      (ConjClasses.mk (⟨a, haH⟩ : ↥(normalClosure A))).carrier =
        (Set.range fun i : Fin m ↦ b i * ⟨a, haH⟩ * (b i)⁻¹) ∧
      (centralizer (Set.range fun i : Fin m ↦ (b i : G))).FiniteIndex ∧
      (centralizer (Set.range fun i : Fin m ↦ (b i : G))).index ≤ n ^ ((n - 1) * n) := by
  classical
  let H := normalClosure A
  let X := Group.conjugatesOfSet A
  have hX_symm : X⁻¹ = X := conjugatesOfSet_symm hSymm
  have hX_conj :
      ∀ x ∈ X, (ConjClasses.mk x).carrier.Finite ∧ (ConjClasses.mk x).carrier.ncard ≤ n :=
    conjugatesOfSet_conjClass hConj
  let XH : Set ↥H := Subtype.val ⁻¹' X
  have hXH_symm : XH⁻¹ = XH := by
    ext ⟨y, _⟩
    exact show y⁻¹ ∈ X ↔ y ∈ X by rw [← Set.mem_inv, hX_symm]
  have hXH_gen : closure XH = ⊤ := by
    change closure (Subtype.val ⁻¹' X : Set ↥(closure X)) = ⊤
    exact closure_closure_coe_preimage
  let aH : ↥H := ⟨a, haH⟩
  let L : Subgroup ↥H := centralizer {aH}
  have hL_fin : L.FiniteIndex := (conjClass_finite_iff_centralizer_finiteIndex aH).mp ha_fin
  have hL_idx : L.index = m := by rw [← ConjClasses.ncard_carrier_mk aH, ha_card]
  let _ : Fintype (↥H ⧸ L) := L.fintypeQuotientOfFiniteIndex
  have hcard_Q : Fintype.card (↥H ⧸ L) = m := by
    rw [← Nat.card_eq_fintype_card, ← L.index_eq_card, hL_idx]
  let eQ : Fin m ≃ (↥H ⧸ L) := (Fintype.equivFinOfCardEq hcard_Q).symm
  have hcoset : ∀ q : ↥H ⧸ L,
      ∃ g ∈ q.out • (L : Set ↥H), Monoid.setWordLength XH g ≤ L.index - 1 :=
    fun q ↦ exists_mem_leftCoset_setWordLength_le L hXH_symm hXH_gen q.out
  choose rep hrep_coset hrep_len using hcoset
  let b : Fin m → ↥H := fun i ↦ rep (eQ i)
  have hb_cover : (ConjClasses.mk aH).carrier =
      Set.range fun i : Fin m ↦ b i * aH * (b i)⁻¹ := by
    ext z
    simp only [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff,
      Set.mem_range]
    constructor
    · rintro ⟨c, hc⟩
      have hz : z = c⁻¹ * aH * c := by
        rw [← hc]
        group
      obtain ⟨i, hi⟩ := eQ.surjective ((c⁻¹ : ↥H) : ↥H ⧸ L)
      have hbi_eq : (b i : ↥H ⧸ L) = eQ i := by
        have hmem := hrep_coset (eQ i)
        rw [mem_leftCoset_iff, SetLike.mem_coe, ← QuotientGroup.eq] at hmem
        exact hmem.symm.trans (QuotientGroup.out_eq' (eQ i))
      have hdiff : (b i)⁻¹ * c⁻¹ ∈ L := QuotientGroup.eq.mp (hbi_eq.trans hi)
      have hcomm : Commute ((b i)⁻¹ * c⁻¹) aH := (mem_centralizer_iff.mp hdiff aH rfl).symm
      refine ⟨i, ?_⟩
      have hconj : ((b i)⁻¹ * c⁻¹) * aH * ((b i)⁻¹ * c⁻¹)⁻¹ = aH := by
        rw [hcomm.eq]
        group
      calc
        b i * aH * (b i)⁻¹ = b i * (((b i)⁻¹ * c⁻¹) * aH * ((b i)⁻¹ * c⁻¹)⁻¹) * (b i)⁻¹ := by
          rw [hconj]
        _ = c⁻¹ * aH * c := by group
        _ = z := hz.symm
    · rintro ⟨i, rfl⟩
      exact ⟨(b i)⁻¹, by group⟩
  have hlen_bG : ∀ i : Fin m, Monoid.setWordLength X (b i : G) ≤ m - 1 := by
    intro i
    have hbi_mon : b i ∈ Submonoid.closure XH := by
      rw [← SetLike.mem_coe, submonoid_closure_eq_subgroup_closure_of_symm hXH_symm,
        SetLike.mem_coe, hXH_gen]
      trivial
    obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hbi_mon
    rw [Monoid.isWordOver_iff] at hw
    have hwG : Monoid.IsWordOver X (w.map Subtype.val) (b i : G) := by
      rw [Monoid.isWordOver_iff]
      refine ⟨?_, ?_⟩
      · intro y hy
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
        exact hw.1 u hu
      · rw [← H.coe_subtype, ← MonoidHom.map_list_prod H.subtype w, hw.2]
    exact (Monoid.setWordLength_le_length hwG).trans
      (by simpa only [List.length_map, hlen, hL_idx] using hrep_len (eQ i))
  have hbi_mem : ∀ i : Fin m, (b i : G) ∈ closure X := fun i ↦ (b i).2
  obtain ⟨hU_fin, hU_idx_m⟩ := centralizer_finiteIndex_and_index_le_of_setWordLength_le
    hn hX_symm hX_conj hbi_mem hlen_bG
  refine ⟨b, hb_cover, hU_fin, hU_idx_m.trans ?_⟩
  exact Nat.pow_le_pow_right hn (Nat.mul_le_mul (Nat.sub_le_sub_right hm_le 1) hm_le)

private lemma commutator_zpowers_le_of_mem_inter_centralizer {G : Type*} [Group G]
    {m : ℕ} {A E : Set G} {a : G} (haH : a ∈ normalClosure A)
    {b : Fin m → ↥(normalClosure A)}
    (ha_card : (ConjClasses.mk (⟨a, haH⟩ : ↥(normalClosure A))).carrier.ncard = m)
    (hb_cover : (ConjClasses.mk (⟨a, haH⟩ : ↥(normalClosure A))).carrier =
      Set.range fun i : Fin m ↦ b i * ⟨a, haH⟩ * (b i)⁻¹)
    (hm_bound : ∀ x ∈ A, ∀ hx : x ∈ normalClosure A,
      (ConjClasses.mk (⟨x, hx⟩ : ↥(normalClosure A))).carrier.Finite ∧
        (ConjClasses.mk (⟨x, hx⟩ : ↥(normalClosure A))).carrier.ncard ≤ m)
    (hCov : A * A ⊆ E * A)
    (hE_mem : ∀ e ∈ E, e ∈ normalClosure A)
    (hE_cent : ∀ e ∈ E, e ∈ centralizer (normalClosure A : Set G))
    {u : G} (huA : u ∈ A) (haA : a ∈ A)
    (hu_cent : u ∈ centralizer (Set.range fun i : Fin m ↦ (b i : G))) :
    ⁅normalClosure A, zpowers u⁆ ≤ ⁅normalClosure A, zpowers a⁆ := by
  let H := normalClosure A
  let aH : ↥H := ⟨a, haH⟩
  let uH : ↥H := ⟨u, subset_normalClosure huA⟩
  obtain ⟨e, heE, x, hxA, hua_eq⟩ : ∃ e ∈ E, ∃ x ∈ A, e * x = u * a :=
    Set.mem_mul.mp (hCov (Set.mul_mem_mul huA haA))
  let eH : ↥H := ⟨e, hE_mem e heE⟩
  let xH : ↥H := ⟨x, subset_normalClosure hxA⟩
  have heH_cent : eH ∈ center ↥H := by
    rw [mem_center_iff]
    intro h
    exact Subtype.ext (mem_centralizer_iff.mp (hE_cent e heE) h.1 h.2)
  have hua_H : uH * aH = eH * xH := Subtype.ext hua_eq.symm
  have hcar_ua : (ConjClasses.mk (uH * aH)).carrier =
      (eH * ·) '' (ConjClasses.mk xH).carrier := by
    rw [hua_H]
    ext y
    simp only [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff,
      Set.mem_image]
    have hcomm : ∀ h : ↥H, h * eH = eH * h := fun h ↦ mem_center_iff.mp heH_cent h
    constructor
    · rintro ⟨h, hh⟩
      have hy : y = h⁻¹ * (eH * xH) * h := by
        rw [← hh]
        group
      refine ⟨h⁻¹ * xH * h, ⟨h, by group⟩, ?_⟩
      calc
        eH * (h⁻¹ * xH * h) = (eH * h⁻¹) * xH * h := by group
        _ = (h⁻¹ * eH) * xH * h := by rw [hcomm h⁻¹]
        _ = y := by rw [hy]; group
    · rintro ⟨z, ⟨h, hz⟩, rfl⟩
      have hz' : z = h⁻¹ * xH * h := by
        rw [← hz]
        group
      refine ⟨h, ?_⟩
      calc
        h * (eH * z) * h⁻¹ = (h * eH) * z * h⁻¹ := by group
        _ = (eH * h) * (h⁻¹ * xH * h) * h⁻¹ := by rw [hcomm h, hz']
        _ = eH * xH := by group
  have hx_bound := hm_bound x hxA (subset_normalClosure hxA)
  have hua_fin : (ConjClasses.mk (uH * aH)).carrier.Finite :=
    hcar_ua ▸ hx_bound.1.image (eH * ·)
  have hua_card : (ConjClasses.mk (uH * aH)).carrier.ncard ≤ m := by
    rw [hcar_ua, Set.ncard_image_of_injective _ (mul_right_injective eH)]
    exact hx_bound.2
  have huH_cent : uH ∈ centralizer (Set.range b) := by
    rw [mem_centralizer_iff]
    rintro _ ⟨i, rfl⟩
    exact Subtype.ext (mem_centralizer_iff.mp hu_cent (b i : G) ⟨i, rfl⟩)
  have hle_H :=
    commutator_top_zpowers_le_of_conj_cover ha_card hua_fin hua_card hb_cover huH_cent
  have hmap := map_mono (f := H.subtype) hle_H
  simpa only [map_commutator, Subgroup.map_top, H.range_subtype, MonoidHom.map_zpowers,
    H.coe_subtype] using hmap

private lemma finite_and_card_commutator_normalClosure_of_central_cover
    {G : Type*} [Group G] {n : ℕ} {A E : Set G}
    (hNonempty : A.Nonempty) (hSymm : A⁻¹ = A) (hCov : A * A ⊆ E * A)
    (hConj : ∀ a ∈ A, (ConjClasses.mk a).carrier.Finite ∧ (ConjClasses.mk a).carrier.ncard ≤ n)
    (hE_mem : ∀ e ∈ E, e ∈ normalClosure A)
    (hE_cent : ∀ e ∈ E, e ∈ centralizer (normalClosure A : Set G)) :
    Finite ↥⁅normalClosure A, normalClosure A⁆ ∧
      Nat.card ↥⁅normalClosure A, normalClosure A⁆ ≤
        (commutatorNormalClosureBound n) ^ (n ^ ((n - 1) * n) + 1) := by
  classical
  let H := normalClosure A
  have hH_norm : H.Normal := normalClosure_normal
  let X := Group.conjugatesOfSet A
  have hX_norm : ∀ x ∈ X, ∀ g : G, g * x * g⁻¹ ∈ X := conjugatesOfSet_normal A
  have hX_conj :
      ∀ x ∈ X, (ConjClasses.mk x).carrier.Finite ∧ (ConjClasses.mk x).carrier.ncard ≤ n :=
    conjugatesOfSet_conjClass hConj
  obtain ⟨m, a, haH, haA, hm_pos, hm_le, ha_fin, ha_card, hm_bound⟩ :=
    exists_max_subgroup_conjClass hNonempty hConj
  have hn : 1 ≤ n := hm_pos.trans hm_le
  obtain ⟨b, hb_cover, hU_fin, hU_idx⟩ :=
    exists_conj_cover_and_centralizer hn hm_le hSymm hConj haH ha_fin ha_card
  let U : Subgroup G := centralizer (Set.range fun i : Fin m ↦ (b i : G))
  obtain ⟨D, hD_sub, hD_card, hD_cov⟩ := exists_finset_subset_covBySMul_subgroup A U
  let N_sub : G → Subgroup G := fun d ↦ normalClosure ((⁅H, zpowers d⁆ : Subgroup G) : Set G)
  have hN_le_H : ∀ d : G, N_sub d ≤ H := fun d ↦
    normalClosure_le_normal (commutator_le_left H (zpowers d))
  have hN_bound : ∀ d ∈ A,
      Finite ↥(N_sub d) ∧ Nat.card ↥(N_sub d) ≤ commutatorNormalClosureBound n :=
    fun d hdA ↦ finite_and_card_normalClosure_commutator_le hX_norm hX_conj
      (Group.mem_conjugatesOfSet_iff.mpr ⟨d, hdA, IsConj.refl d⟩)
  let S : Subgroup G := ⨆ d ∈ D, N_sub d
  have hS_norm : S.Normal := by
    have : ∀ d : G, (⨆ _ : d ∈ D, N_sub d).Normal := fun d ↦ iSup_normal _
    exact iSup_normal _
  have hS_le_H : S ≤ H := iSup₂_le fun d _ ↦ hN_le_H d
  obtain ⟨hS_fin, hS_card⟩ := finite_iSup_finset_and_card_le D H N_sub
    (fun d _ ↦ hN_le_H d) (fun d _ ↦ le_normalizer_of_normal)
    (fun d hd ↦ (hN_bound d (hD_sub hd)).1)
  have hS_card' : Nat.card ↥S ≤ (commutatorNormalClosureBound n) ^ (n ^ ((n - 1) * n)) := by
    refine hS_card.trans ?_
    calc
      ∏ d ∈ D, Nat.card ↥(N_sub d)
          ≤ ∏ _d ∈ D, commutatorNormalClosureBound n :=
            Finset.prod_le_prod fun d hd ↦ (hN_bound d (hD_sub hd)).2
      _ = (commutatorNormalClosureBound n) ^ D.card := by simp
      _ ≤ (commutatorNormalClosureBound n) ^ (n ^ ((n - 1) * n)) :=
            Nat.pow_le_pow_right (one_le_commutatorNormalClosureBound n) (hD_card.trans hU_idx)
  let T : Subgroup G := N_sub a
  have hT_norm : T.Normal := normalClosure_normal
  obtain ⟨hT_fin, hT_card⟩ := hN_bound a haA
  have hST_norm : (S ⊔ T).Normal := sup_normal S T
  have hU_sub : centralizer (H : Set G) ≤ U := centralizer_le fun _ ⟨i, hi⟩ ↦ hi ▸ (b i).2
  have hzpow_le : ∀ d ∈ A, ⁅H, zpowers d⁆ ≤ S ⊔ T := by
    intro d hdA
    have hd_cov := hD_cov hdA
    rw [Set.mem_iUnion₂] at hd_cov
    obtain ⟨j, hjD, hdj⟩ := hd_cov
    rw [mem_leftCoset_iff, SetLike.mem_coe] at hdj
    have hjA : j ∈ A := hD_sub hjD
    have hj_invA : j⁻¹ ∈ A := hSymm ▸ Set.inv_mem_inv.mpr hjA
    obtain ⟨e, heE, y, hyA, hjd_eq⟩ : ∃ e ∈ E, ∃ y ∈ A, e * y = j⁻¹ * d :=
      Set.mem_mul.mp (hCov (Set.mul_mem_mul hj_invA hdA))
    have heU : e ∈ U := hU_sub (hE_cent e heE)
    have hyU : y ∈ U := by
      have hy_eq : y = e⁻¹ * (j⁻¹ * d) := by rw [← hjd_eq, inv_mul_cancel_left]
      exact hy_eq ▸ U.mul_mem (U.inv_mem heU) hdj
    have hy_le : ⁅H, zpowers y⁆ ≤ T :=
      (commutator_zpowers_le_of_mem_inter_centralizer haH ha_card hb_cover hm_bound hCov
        hE_mem hE_cent hyA haA hyU).trans subset_normalClosure
    have hj_le : ⁅H, zpowers j⁆ ≤ S :=
      (subset_normalClosure (s := ((⁅H, zpowers j⁆ : Subgroup G) : Set G))).trans
        (le_biSup N_sub hjD)
    have hd_eq : d = j * e * y := by
      calc
        d = j * (j⁻¹ * d) := (mul_inv_cancel_left j d).symm
        _ = j * e * y := by rw [← hjd_eq, mul_assoc]
    rw [commutator_zpowers_eq_closure H (le_normalizer_of_normal (mem_top d)), closure_le]
    rintro _ ⟨h, hhH, rfl⟩
    have hjH : j ∈ H := subset_normalClosure hjA
    have hyH : y ∈ H := subset_normalClosure hyA
    have he_comm : ∀ g ∈ H, g * e = e * g :=
      fun g hg ↦ mem_centralizer_iff.mp (hE_cent e heE) g hg
    have hcomm_eq : ⁅h, d⁆ = ⁅h, j⁆ * (j * ⁅h, y⁆ * j⁻¹) := by
      have h1 : h * e = e * h := he_comm h hhH
      have h2 : j * e = e * j := he_comm j hjH
      rw [hd_eq]
      simp only [commutatorElement_def]
      calc
        h * (j * e * y) * h⁻¹ * (j * e * y)⁻¹
            = h * (j * e) * y * h⁻¹ * (y⁻¹ * e⁻¹ * j⁻¹) := by group
        _ = (h * e) * j * y * h⁻¹ * (y⁻¹ * e⁻¹ * j⁻¹) := by rw [h2]; group
        _ = e * (h * j * y * h⁻¹ * y⁻¹) * e⁻¹ * j⁻¹ := by rw [h1]; group
        _ = (h * j * y * h⁻¹ * y⁻¹) * j⁻¹ := by
          have he_conj : e * (h * j * y * h⁻¹ * y⁻¹) * e⁻¹ = h * j * y * h⁻¹ * y⁻¹ := by
            rw [← he_comm _ (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem hhH hjH) hyH)
              (H.inv_mem hhH)) (H.inv_mem hyH))]
            group
          rw [he_conj]
        _ = h * j * h⁻¹ * j⁻¹ * (j * (h * y * h⁻¹ * y⁻¹) * j⁻¹) := by group
    rw [hcomm_eq]
    have hhj : ⁅h, j⁆ ∈ S := hj_le (commutator_mem_commutator hhH (mem_zpowers j))
    have hhy : ⁅h, y⁆ ∈ T := hy_le (commutator_mem_commutator hhH (mem_zpowers y))
    exact mul_mem (mem_sup_left hhj) (mem_sup_right (hT_norm.conj_mem _ hhy j))
  have hcomm_le : ⁅H, H⁆ ≤ S ⊔ T := by
    change ⁅H, closure X⁆ ≤ S ⊔ T
    rw [TauCeti.commutator_closure_le_iff]
    intro h hhH x hxX
    rw [Group.mem_conjugatesOfSet_iff] at hxX
    obtain ⟨d, hdA, hdx⟩ := hxX
    obtain ⟨g, rfl⟩ := isConj_iff.mp hdx
    have hgid : ⁅h, g * d * g⁻¹⁆ = g * ⁅g⁻¹ * h * g, d⁆ * g⁻¹ := by
      simp only [commutatorElement_def]
      group
    rw [hgid]
    have hgh : g⁻¹ * h * g ∈ H := by
      simpa only [inv_inv] using hH_norm.conj_mem h hhH g⁻¹
    have hmem : ⁅g⁻¹ * h * g, d⁆ ∈ S ⊔ T :=
      hzpow_le d hdA (commutator_mem_commutator hgh (mem_zpowers d))
    exact hST_norm.conj_mem _ hmem g
  obtain ⟨hST_fin, hST_card⟩ :=
    finite_sup_and_card_le (hS_le_H.trans (le_normalizer_of_normal (H := T)))
  refine ⟨Finite.of_injective (inclusion hcomm_le) (inclusion_injective hcomm_le), ?_⟩
  have hcard_le : Nat.card ↥⁅H, H⁆ ≤ Nat.card ↥(S ⊔ T) := by
    have : Finite ↥(S ⊔ T) := hST_fin
    exact card_le_of_le hcomm_le
  refine hcard_le.trans (hST_card.trans ?_)
  calc
    Nat.card ↥S * Nat.card ↥T
        ≤ (commutatorNormalClosureBound n) ^ (n ^ ((n - 1) * n)) *
            commutatorNormalClosureBound n := Nat.mul_le_mul hS_card' hT_card
    _ = (commutatorNormalClosureBound n) ^ (n ^ ((n - 1) * n) + 1) := by rw [pow_succ]

/-- **Bounded commutator subgroup of the normal closure (``, symmetric cover form).**
Let `K, n : ℕ`, let `A` be a symmetric subset of a group `G` (`A⁻¹ = A`) satisfying
`CovBySMul G (K : ℝ) (A ^ 2) A` (i.e., `A * A ⊆ E * A` for some finite `E` of size at most `K`),
and suppose every `a ∈ A` has finite conjugacy class of size at most `n`. Then the commutator
subgroup of `normalClosure A` is finite of order at most
`approxNormalClosureCommutatorBound K n`. -/
theorem finite_and_card_commutator_normalClosure_le_of_covBySMul {K n : ℕ} {G : Type*} [Group G]
    {A : Set G} (hSymm : A⁻¹ = A) (hCov : CovBySMul G (K : ℝ) (A ^ 2) A)
    (hConj : ∀ a ∈ A, (ConjClasses.mk a).carrier.Finite ∧ (ConjClasses.mk a).carrier.ncard ≤ n) :
    Finite ↥(_root_.commutator ↥(normalClosure A)) ∧
      Nat.card ↥(_root_.commutator ↥(normalClosure A)) ≤
        approxNormalClosureCommutatorBound K n := by
  classical
  let H := normalClosure A
  rw [(finite_and_card_commutator_eq H).1, (finite_and_card_commutator_eq H).2]
  by_cases hA : A.Nonempty
  · obtain ⟨E, hE_card, hE_cov, hE_spec⟩ := exists_minimal_covBySMul_sq hCov
    choose x₁ hx₁ x₂ hx₂ x₃ hx₃ hx_eq using fun e : E ↦ (hE_spec e.1 e.2).1
    let x : E × Fin 3 → G
      | (e, 0) => x₁ e
      | (e, 1) => x₂ e
      | (e, 2) => x₃ e
    have hx_mem : ∀ p : E × Fin 3, x p ∈ A := by
      rintro ⟨e, i⟩
      fin_cases i
      · exact hx₁ e
      · exact hx₂ e
      · exact hx₃ e
    let X := Group.conjugatesOfSet A
    have hX_norm : ∀ y ∈ X, ∀ g : G, g * y * g⁻¹ ∈ X := conjugatesOfSet_normal A
    have hX_conj :
        ∀ y ∈ X, (ConjClasses.mk y).carrier.Finite ∧ (ConjClasses.mk y).carrier.ncard ≤ n :=
      conjugatesOfSet_conjClass hConj
    let N_sub : E × Fin 3 → Subgroup G :=
      fun p ↦ normalClosure ((⁅H, zpowers (x p)⁆ : Subgroup G) : Set G)
    let N : Subgroup G := ⨆ p ∈ (Finset.univ : Finset (E × Fin 3)), N_sub p
    have hN_card_s : (Finset.univ : Finset (E × Fin 3)).card ≤ 3 * K := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_comm]
      exact Nat.mul_le_mul_left 3 hE_card
    have hNp_bound : ∀ p ∈ (Finset.univ : Finset (E × Fin 3)),
        Finite ↥(N_sub p) ∧ Nat.card ↥(N_sub p) ≤ commutatorNormalClosureBound n := fun p _ ↦
      finite_and_card_normalClosure_commutator_le hX_norm hX_conj
        (Group.mem_conjugatesOfSet_iff.mpr ⟨x p, hx_mem p, IsConj.refl (x p)⟩)
    obtain ⟨hN_norm, _, hN_fin, hN_card'⟩ := finite_iSup_normal_and_card_pow_le Finset.univ H
      N_sub (one_le_commutatorNormalClosureBound n) hN_card_s
      (fun p _ ↦ normalClosure_le_normal (commutator_le_left H (zpowers (x p))))
      (fun _ _ ↦ normalClosure_normal) hNp_bound
    let π := QuotientGroup.mk' N
    have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective N
    let A_Q : Set (G ⧸ N) := π '' A
    let E_Q : Set (G ⧸ N) := π '' (E : Set G)
    have hAQ_ne : A_Q.Nonempty := hA.image π
    have hAQ_symm : A_Q⁻¹ = A_Q := by
      simp only [A_Q, ← Set.image_inv, hSymm]
    have hAQ_cov : A_Q * A_Q ⊆ E_Q * A_Q := by
      simpa only [A_Q, E_Q, ← Set.image_mul] using Set.image_mono hE_cov
    have hAQ_conj : ∀ a ∈ A_Q,
        (ConjClasses.mk a).carrier.Finite ∧ (ConjClasses.mk a).carrier.ncard ≤ n := by
      rintro _ ⟨a, haA, rfl⟩
      exact conjClass_finite_and_ncard_le_of_surjective π hπ_surj (hConj a haA)
    have hHQ_eq : normalClosure A_Q = H.map π :=
      (map_normalClosure A π hπ_surj).symm
    have hx_cent : ∀ p : E × Fin 3, π (x p) ∈ centralizer (H.map π : Set (G ⧸ N)) := by
      intro p
      rw [mem_centralizer_iff]
      rintro _ ⟨h, hhH, rfl⟩
      rw [← map_mul, ← map_mul]
      have hcomm_mem : ⁅h, x p⁆ ∈ N := by
        have hmem_p : ⁅h, x p⁆ ∈ N_sub p :=
          subset_normalClosure (commutator_mem_commutator hhH (mem_zpowers (x p)))
        exact mem_iSup_of_mem p (mem_iSup_of_mem (Finset.mem_univ p) hmem_p)
      have hquot : π ⁅h, x p⁆ = 1 := by
        rw [← QuotientGroup.ker_mk' N] at hcomm_mem
        exact hcomm_mem
      rw [map_commutatorElement, commutatorElement_eq_one_iff_commute] at hquot
      exact hquot.eq
    have hEQ_mem : ∀ e ∈ E_Q, e ∈ normalClosure A_Q := by
      rintro _ ⟨e, heE, rfl⟩
      rw [hHQ_eq]
      exact mem_map_of_mem π (hE_spec e heE).2
    have hEQ_cent : ∀ e ∈ E_Q, e ∈ centralizer (normalClosure A_Q : Set (G ⧸ N)) := by
      rintro _ ⟨e, heE, rfl⟩
      rw [hHQ_eq]
      have he_eq : e = x (⟨e, heE⟩, 0) * x (⟨e, heE⟩, 1) * (x (⟨e, heE⟩, 2))⁻¹ := by
        have hxeq : x₁ ⟨e, heE⟩ * x₂ ⟨e, heE⟩ = e * x₃ ⟨e, heE⟩ := hx_eq ⟨e, heE⟩
        change e = x₁ ⟨e, heE⟩ * x₂ ⟨e, heE⟩ * (x₃ ⟨e, heE⟩)⁻¹
        rw [hxeq, mul_inv_cancel_right]
      rw [he_eq, map_mul, map_mul, map_inv]
      exact mul_mem (mul_mem (hx_cent (⟨e, heE⟩, 0)) (hx_cent (⟨e, heE⟩, 1)))
        (inv_mem (hx_cent (⟨e, heE⟩, 2)))
    obtain ⟨hQ_fin, hQ_card⟩ := finite_and_card_commutator_normalClosure_of_central_cover
      hAQ_ne hAQ_symm hAQ_cov hAQ_conj hEQ_mem hEQ_cent
    have hmap_eq : ⁅H, H⁆.map π = ⁅normalClosure A_Q, normalClosure A_Q⁆ := by
      rw [map_commutator, hHQ_eq]
    have hmap_fin : Finite ↥(⁅H, H⁆.map π) := by
      rw [hmap_eq]
      exact hQ_fin
    obtain ⟨hHH_fin, hHH_card⟩ := finite_and_card_le_of_map_mk' ⁅H, H⁆ N
    refine ⟨hHH_fin, hHH_card.trans ?_⟩
    rw [hmap_eq]
    refine (Nat.mul_le_mul hQ_card hN_card').trans ?_
    rw [← pow_add, approxNormalClosureCommutatorBound_def]
    exact le_of_eq (congrArg _ (by ring))
  · rw [Set.not_nonempty_iff_eq_empty] at hA
    subst hA
    have hH_bot : H = ⊥ := normalClosure_empty
    have hHH_bot : ⁅H, H⁆ = ⊥ := by rw [hH_bot, commutator_bot_left]
    rw [hHH_bot]
    refine ⟨inferInstance, ?_⟩
    simpa only [card_bot] using one_le_approxNormalClosureCommutatorBound K n

/-- Uniform existential form of `` for symmetric subsets `A` covering `A ^ 2` by at
most `K` left translates: for every `K, n : ℕ`, there exists a uniform positive bound `B` on the
order of `_root_.commutator ↥(normalClosure A)` across all groups `G : Type u`. -/
theorem exists_card_commutator_normalClosure_le_of_covBySMul (K n : ℕ) :
    ∃ B : ℕ, 1 ≤ B ∧
      ∀ {G : Type u} [Group G] {A : Set G},
        A⁻¹ = A →
        CovBySMul G (K : ℝ) (A ^ 2) A →
        (∀ a ∈ A, (ConjClasses.mk a).carrier.Finite ∧ (ConjClasses.mk a).carrier.ncard ≤ n) →
        Finite ↥(_root_.commutator ↥(normalClosure A)) ∧
          Nat.card ↥(_root_.commutator ↥(normalClosure A)) ≤ B :=
  ⟨approxNormalClosureCommutatorBound K n,
    one_le_approxNormalClosureCommutatorBound K n,
    fun hSymm hCov hConj ↦
      finite_and_card_commutator_normalClosure_le_of_covBySMul hSymm hCov hConj⟩

/-- **Bounded commutator subgroup of the normal closure (``).** If `A` is a
`K`-approximate subgroup of a group `G` (`IsApproximateSubgroup (K : ℝ) A`) whose elements have
finite conjugacy classes of size at most `n`, then the commutator subgroup of `normalClosure A` is
finite of order at most `approxNormalClosureCommutatorBound K n`. -/
theorem finite_and_card_commutator_normalClosure_le {K n : ℕ} {G : Type*} [Group G]
    {A : Set G} (hA : IsApproximateSubgroup (K : ℝ) A)
    (hConj : ∀ a ∈ A, (ConjClasses.mk a).carrier.Finite ∧ (ConjClasses.mk a).carrier.ncard ≤ n) :
    Finite ↥(_root_.commutator ↥(normalClosure A)) ∧
      Nat.card ↥(_root_.commutator ↥(normalClosure A)) ≤
        approxNormalClosureCommutatorBound K n :=
  finite_and_card_commutator_normalClosure_le_of_covBySMul hA.inv_eq_self hA.sq_covBySMul hConj

/-- Uniform existential form of `` for `IsApproximateSubgroup (K : ℝ) A`: for every
`K, n : ℕ`, there exists a uniform positive bound `B` on the order of
`_root_.commutator ↥(normalClosure A)` across all groups `G : Type u`. -/
theorem exists_card_commutator_normalClosure_le (K n : ℕ) :
    ∃ B : ℕ, 1 ≤ B ∧
      ∀ {G : Type u} [Group G] {A : Set G},
        IsApproximateSubgroup (K : ℝ) A →
        (∀ a ∈ A, (ConjClasses.mk a).carrier.Finite ∧ (ConjClasses.mk a).carrier.ncard ≤ n) →
        Finite ↥(_root_.commutator ↥(normalClosure A)) ∧
          Nat.card ↥(_root_.commutator ↥(normalClosure A)) ≤ B :=
  ⟨approxNormalClosureCommutatorBound K n,
    one_le_approxNormalClosureCommutatorBound K n,
    fun hA hConj ↦ finite_and_card_commutator_normalClosure_le hA hConj⟩

/-- Non-degenerate joint-hypothesis witness for ``: in `DihedralGroup 4`, the
3-element symmetric set `A = {1, sr 0, sr 1}` is a proper `2`-approximate subgroup (`K = 2`,
not `1`-approximate) whose elements have conjugacy classes of size at most `2`, and
`_root_.commutator ↥(normalClosure A)` is nontrivial and finite of order at most
`approxNormalClosureCommutatorBound 2 2`. -/
theorem main1_nondegenerate_witness :
    let A : Set (DihedralGroup 4) := {1, DihedralGroup.sr 0, DihedralGroup.sr 1}
    IsApproximateSubgroup (2 : ℝ) A ∧
    ¬ IsApproximateSubgroup (1 : ℝ) A ∧
    (∀ a ∈ A, (ConjClasses.mk a).carrier.Finite ∧ (ConjClasses.mk a).carrier.ncard ≤ 2) ∧
    Nontrivial ↥(_root_.commutator ↥(normalClosure A)) ∧
    Finite ↥(_root_.commutator ↥(normalClosure A)) ∧
      Nat.card ↥(_root_.commutator ↥(normalClosure A)) ≤
        approxNormalClosureCommutatorBound 2 2 := by
  let A : Set (DihedralGroup 4) := {1, DihedralGroup.sr 0, DihedralGroup.sr 1}
  let Af : Finset (DihedralGroup 4) := {1, DihedralGroup.sr 0, DihedralGroup.sr 1}
  have hA_coe : (Af : Set (DihedralGroup 4)) = A := by
    ext x
    simp [Af, A]
  have hApprox : IsApproximateSubgroup (2 : ℝ) A := by
    refine ⟨by simp [A], ?_, ?_⟩
    · ext x
      simp only [A, Set.mem_inv, Set.mem_insert_iff, Set.mem_singleton_iff]
      fin_cases x <;> decide
    · refine ⟨{DihedralGroup.sr 0, DihedralGroup.sr 1},
        Nat.cast_le.mpr (by decide), ?_⟩
      rw [sq]
      rintro z ⟨a, ha, b, hb, rfl⟩
      rw [← hA_coe, Finset.mem_coe] at ha hb
      have hcov_fin : ∀ x ∈ Af, ∀ y ∈ Af,
          ∃ e ∈ ({DihedralGroup.sr 0, DihedralGroup.sr 1} : Finset (DihedralGroup 4)),
            ∃ c ∈ Af, x * y = e * c := by
        decide
      obtain ⟨e, he, c, hc, heq⟩ := hcov_fin a ha b hb
      exact Set.mem_smul.mpr
        ⟨e, Finset.mem_coe.mpr he, c, hA_coe ▸ Finset.mem_coe.mpr hc, heq.symm⟩
  have hNotOne : ¬ IsApproximateSubgroup (1 : ℝ) A := by
    intro h1
    obtain ⟨E, hE_card, hE_cov⟩ := h1.sq_covBySMul
    have hE_le : E.card ≤ 1 := by exact_mod_cast hE_card
    obtain ⟨e, heE⟩ := Finset.card_le_one_iff_subset_singleton.mp hE_le
    have h01 : DihedralGroup.sr 0 * DihedralGroup.sr 1 ∈ (A ^ 2 : Set (DihedralGroup 4)) := by
      rw [sq]
      exact Set.mul_mem_mul (by simp [A]) (by simp [A])
    have h10 : DihedralGroup.sr 1 * DihedralGroup.sr 0 ∈ (A ^ 2 : Set (DihedralGroup 4)) := by
      rw [sq]
      exact Set.mul_mem_mul (by simp [A]) (by simp [A])
    obtain ⟨e₁, he₁, c₁, hc₁, heq₁⟩ := Set.mem_smul.mp (hE_cov h01)
    obtain ⟨e₂, he₂, c₂, hc₂, heq₂⟩ := Set.mem_smul.mp (hE_cov h10)
    have he₁_eq : e₁ = e := Finset.mem_singleton.mp (heE (Finset.mem_coe.mp he₁))
    have he₂_eq : e₂ = e := Finset.mem_singleton.mp (heE (Finset.mem_coe.mp he₂))
    rw [he₁_eq] at heq₁
    rw [he₂_eq] at heq₂
    rw [← hA_coe, Finset.mem_coe] at hc₁ hc₂
    have himp : ∀ g : DihedralGroup 4,
        (∃ c₁ ∈ Af, g * c₁ = DihedralGroup.sr 0 * DihedralGroup.sr 1) →
        (∃ c₂ ∈ Af, g * c₂ = DihedralGroup.sr 1 * DihedralGroup.sr 0) → False := by
      decide
    exact himp e ⟨c₁, hc₁, heq₁⟩ ⟨c₂, hc₂, heq₂⟩
  have hConj :
      ∀ a ∈ A, (ConjClasses.mk a).carrier.Finite ∧ (ConjClasses.mk a).carrier.ncard ≤ 2 := by
    intro a ha
    refine ⟨Set.toFinite _, ?_⟩
    have hcar : (ConjClasses.mk a).carrier =
        ((Finset.univ.filter fun y : DihedralGroup 4 ↦
          ∃ g : DihedralGroup 4, g * y * g⁻¹ = a : Finset (DihedralGroup 4)) :
            Set (DihedralGroup 4)) := by
      ext y
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    rw [hcar, Set.ncard_coe_finset]
    simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl <;> decide
  have hsr0_H : DihedralGroup.sr 0 ∈ normalClosure A :=
    subset_normalClosure (by simp [A])
  have hsr1_H : DihedralGroup.sr 1 ∈ normalClosure A :=
    subset_normalClosure (by simp [A])
  have hr1_eq : (DihedralGroup.r 1 : DihedralGroup 4) =
    DihedralGroup.sr 0 * DihedralGroup.sr 1 := by
    decide
  have hr1_H : DihedralGroup.r 1 ∈ normalClosure A := by
    rw [hr1_eq]
    exact mul_mem hsr0_H hsr1_H
  let x : ↥(normalClosure A) := ⟨DihedralGroup.r 1, hr1_H⟩
  let y : ↥(normalClosure A) := ⟨DihedralGroup.sr 0, hsr0_H⟩
  have hcomm_mem : ⁅x, y⁆ ∈ _root_.commutator ↥(normalClosure A) :=
    commutator_mem_commutator (mem_top x) (mem_top y)
  have hcomm_ne : (⟨⁅x, y⁆, hcomm_mem⟩ : ↥(_root_.commutator ↥(normalClosure A))) ≠ 1 := by
    intro h1
    have hval :
        ⁅(DihedralGroup.r 1 : DihedralGroup 4), (DihedralGroup.sr 0 : DihedralGroup 4)⁆ = 1 := by
      simpa only [commutatorElement_def, OneMemClass.coe_one, MulMemClass.coe_mul,
        Subgroup.coe_inv, x, y] using
        congrArg (fun z : ↥(_root_.commutator ↥(normalClosure A)) ↦ (z.1 : DihedralGroup 4)) h1
    exact absurd hval (by decide)
  obtain ⟨hFin, hCard⟩ := finite_and_card_commutator_normalClosure_le hApprox hConj
  exact ⟨hApprox, hNotOne, hConj, nontrivial_of_ne _ _ hcomm_ne, hFin, hCard⟩

end

end Papers.arxiv_2102_11857

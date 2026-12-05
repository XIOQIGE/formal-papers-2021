module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Ryba,
   "Kronecker Comultiplication of Stable Characters and Restriction From S_{mn} to S_m x S_n",
   arXiv:2112.01456, https://arxiv.org/abs/2112.01456. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Symmetric.OuterInduction
public import Papers.arxiv_2112_01456.RowPrependRimHook
public import Papers.arxiv_2112_01456.StableCharacters

import PaperLib.Combinatorics.SymmetricFunction.StablePieri
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality

/-!
# Permutation-Equivariant Map Counts and Schur Eigenvalue Evaluation

Formalizes the permutation-equivariant map counting identity and the Schur eigenvalue evaluation
formula used for Proposition 3.1(2) in Christopher Ryba, *Kronecker Comultiplication of Stable
Characters and Restriction From $S_{mn}$ to $S_m \times S_n$* (`arXiv:2112.01456`):

- `permEquivMaps`, `card_permEquivMaps_eq_evalMultiset_stablePsumPart`: equivariant maps
  $f : \mathrm{Fin}\,m \to \mathrm{Fin}\,n$ intertwining $\pi$ and $g$ have count
  $p_{\pi.\mathrm{partition}}(E(g))$.
- `evalMultiset_permEigenvalues_stableSchur`:
  $s_\mu(E(g)) = \sum_{\kappa \vdash n} \langle s_\mu, s_\kappa[H] \rangle \chi^\kappa(g)$.

## Source correspondence

- Section 2 Remark & Section 3 (`kron_comult.tex`, lines 307–323, 349–365): `permEquivMaps`,
  `mem_permEquivMaps`, `card_permEquivMaps_eq_evalMultiset_stablePsumPart`,
  `evalMultiset_permEigenvalues_stableSchur`,
  `evalMultiset_permEigenvalues_stableSchur_eq_adjPlethysmToCompleted`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_01456

open DirectSum Finset MvPolynomial TauCeti TauCeti.SymmetricFunction TensorProduct
open YoungDiagram (ofPartition card_ofPartition)

private noncomputable abbrev sfOf {R : Type*} [CommSemiring R] (k : ℕ)
    (u : stableSymmetricSubmodule R k) : SymmetricFunction R := DirectSum.of _ k u

private noncomputable abbrev sSchur (R : Type*) [CommRing R] {k : ℕ}
    (ν : k.Partition) : SymmetricFunction R := DirectSum.of _ k (stableSchur R ν)

private noncomputable abbrev sPsum {k : ℕ} (hk : k ≠ 0) : SymmetricFunction ℂ :=
  DirectSum.of _ k (stablePsum ℂ hk)

/-! ### 1. Permutation-equivariant map counts and power-sum eigenvalue evaluation -/

section PermEquivMaps

/-- The finite set of maps $f : \mathrm{Fin}\,m \to \mathrm{Fin}\,n$ intertwining $\pi \in S_m$
with $g \in S_n$, i.e., $g(f(i)) = f(\pi(i))$ for all $i$. -/
noncomputable def permEquivMaps {m n : ℕ} (π : Equiv.Perm (Fin m)) (g : Equiv.Perm (Fin n)) :
    Finset (Fin m → Fin n) := by
  classical exact Finset.univ.filter fun f ↦ ∀ i : Fin m, g (f i) = f (π i)

theorem mem_permEquivMaps {m n : ℕ} {π : Equiv.Perm (Fin m)} {g : Equiv.Perm (Fin n)}
    {f : Fin m → Fin n} : f ∈ permEquivMaps π g ↔ ∀ i : Fin m, g (f i) = f (π i) := by
  classical simp [permEquivMaps]

private theorem pow_apply_permEquiv {m n : ℕ} {π : Equiv.Perm (Fin m)} {g : Equiv.Perm (Fin n)}
    {f : Fin m → Fin n} (hf : f ∈ permEquivMaps π g) :
    ∀ (k : ℕ) (i : Fin m), (g ^ k) (f i) = f ((π ^ k) i)
  | 0, _ => rfl
  | k + 1, i => by rw [pow_succ', Equiv.Perm.mul_apply, pow_apply_permEquiv hf k,
      mem_permEquivMaps.mp hf, ← Equiv.Perm.mul_apply, ← pow_succ']

private theorem zpow_apply_permEquiv {m n : ℕ} {π : Equiv.Perm (Fin m)} {g : Equiv.Perm (Fin n)}
    {f : Fin m → Fin n} (hf : f ∈ permEquivMaps π g) (z : ℤ) (i : Fin m) :
    (g ^ z) (f i) = f ((π ^ z) i) := by
  rcases le_or_gt 0 z with hz | hz
  · lift z to ℕ using hz; simpa using pow_apply_permEquiv hf z i
  · lift (-z) to ℕ using (by omega : 0 ≤ -z) with k hk
    have hpos := pow_apply_permEquiv hf k ((π ^ z) i)
    rw [← zpow_natCast, ← zpow_natCast, hk, ← Equiv.Perm.mul_apply, ← zpow_add,
      neg_add_cancel, zpow_zero, Equiv.Perm.coe_one, id_eq] at hpos
    have hinv := congrArg (g ^ z) hpos
    rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.coe_one,
      id_eq] at hinv; exact hinv.symm

private theorem npow_mul_fix {α : Type*} (σ : Equiv.Perm α) {c : ℕ} {x : α}
    (hc : (σ ^ c) x = x) : ∀ k : ℕ, (σ ^ (c * k)) x = x
  | 0 => rfl
  | k + 1 => by rw [mul_add, mul_one, pow_add, Equiv.Perm.mul_apply, hc, npow_mul_fix σ hc k]

private theorem zpow_mul_fix {α : Type*} (σ : Equiv.Perm α) {c : ℕ} {x : α}
    (hc : (σ ^ c) x = x) (q : ℤ) : (σ ^ ((c : ℤ) * q)) x = x := by
  rcases le_or_gt 0 q with hq | hq
  · lift q to ℕ using hq; rw [← Nat.cast_mul, zpow_natCast]; exact npow_mul_fix σ hc q
  · lift (-q) to ℕ using (by omega : 0 ≤ -q) with k hk
    have hpos : (σ ^ ((c : ℤ) * (k : ℤ))) x = x := by
      rw [← Nat.cast_mul, zpow_natCast]; exact npow_mul_fix σ hc k
    refine (σ ^ ((c : ℤ) * (k : ℤ))).injective (hpos.symm ▸ ?_)
    rw [← Equiv.Perm.mul_apply, ← zpow_add, hk,
      show (c : ℤ) * -q + (c : ℤ) * q = 0 by ring, zpow_zero, Equiv.Perm.coe_one, id_eq]

private theorem card_orbit_le_of_pow_fix {α : Type*} [Finite α] (σ : Equiv.Perm α) (x : α)
    {p : ℕ} (hp_pos : 0 < p) (hp_fix : (σ ^ p) x = x) :
    Nat.card (MulAction.orbit (Subgroup.zpowers σ) x) ≤ p := by classical
  have hsub : (MulAction.orbit (Subgroup.zpowers σ) x : Set α) ⊆
      (Finset.range p).image (fun k ↦ (σ ^ k) x) := by
    rintro _ ⟨⟨u, hu⟩, rfl⟩; rcases Subgroup.mem_zpowers_iff.mp hu with ⟨n₀, rfl⟩
    let rem : ℕ := (n₀ % (p : ℤ)).toNat
    have hrem : (rem : ℤ) = n₀ % (p : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg n₀ (Int.natCast_ne_zero.mpr hp_pos.ne'))
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨rem, Finset.mem_range.mpr
      (Int.ofNat_lt.mp (hrem.symm ▸ Int.emod_lt_of_pos n₀ (Int.natCast_pos.mpr hp_pos))), ?_⟩)
    change (σ ^ rem) x = (σ ^ n₀) x
    conv_rhs => rw [show n₀ = (rem : ℤ) + (p : ℤ) * (n₀ / (p : ℤ)) by
      rw [hrem, Int.emod_add_mul_ediv], zpow_add, Equiv.Perm.mul_apply,
      zpow_mul_fix σ hp_fix, zpow_natCast]
  have h1 := Set.ncard_le_ncard hsub; rw [Set.ncard_coe_finset] at h1
  exact h1.trans (Finset.card_image_le.trans (by rw [Finset.card_range]))

private theorem orbit_card_pow_fix {α : Type*} [Finite α] (σ : Equiv.Perm α) (x : α) :
    (σ ^ Nat.card (MulAction.orbit (Subgroup.zpowers σ) x)) x = x := by
  cases nonempty_fintype α; classical
  let c := Nat.card (MulAction.orbit (Subgroup.zpowers σ) x)
  have hinj : ¬ Function.Injective (fun j : Fin (c + 1) ↦
      (⟨(σ ^ (j : ℕ)) x, MulAction.mem_orbit_iff.mpr
        ⟨⟨σ ^ (j : ℕ), Subgroup.npow_mem_zpowers σ j⟩, rfl⟩⟩ :
        MulAction.orbit (Subgroup.zpowers σ) x)) := fun h ↦ by
    have hle := Fintype.card_le_of_injective _ h
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card] at hle; exact hle.not_gt (Nat.lt_succ_self _)
  obtain ⟨i, j, hij_eq, hij_ne⟩ := Function.not_injective_iff.mp hinj
  have hval : (σ ^ (i : ℕ)) x = (σ ^ (j : ℕ)) x := congrArg Subtype.val hij_eq
  have hdiff : ∀ a b : Fin (c + 1), (a : ℕ) < (b : ℕ) →
      (σ ^ (a : ℕ)) x = (σ ^ (b : ℕ)) x → (σ ^ c) x = x := fun a b hlt hab ↦ by
    have hp_fix : (σ ^ ((b : ℕ) - (a : ℕ))) x = x := (σ ^ (a : ℕ)).injective <| by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hlt.le, hab]
    exact (le_antisymm (by omega)
      (card_orbit_le_of_pow_fix σ x (by omega) hp_fix) : (b : ℕ) - (a : ℕ) = c) ▸ hp_fix
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
  · exact hdiff i j hlt hval
  · exact absurd (Fin.ext heq) hij_ne
  · exact hdiff j i hgt hval.symm

private theorem orbit_card_dvd_zpow {α : Type*} [Finite α] (σ : Equiv.Perm α) (x : α)
    (d : ℤ) (hd : (σ ^ d) x = x) :
    (Nat.card (MulAction.orbit (Subgroup.zpowers σ) x) : ℤ) ∣ d := by
  cases nonempty_fintype α; classical
  let c := Nat.card (MulAction.orbit (Subgroup.zpowers σ) x)
  have hc_pos : 0 < c := Nat.card_pos_iff.mpr ⟨⟨x, MulAction.mem_orbit_self _⟩, inferInstance⟩
  let rem : ℕ := (d % (c : ℤ)).toNat
  have hrem : (rem : ℤ) = d % (c : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg d (Int.natCast_ne_zero.mpr hc_pos.ne'))
  have hrem_fix : (σ ^ rem) x = x := by
    have h1 := hd
    rw [show d = (rem : ℤ) + (c : ℤ) * (d / (c : ℤ)) by rw [hrem, Int.emod_add_mul_ediv],
      zpow_add, Equiv.Perm.mul_apply, zpow_mul_fix σ (orbit_card_pow_fix σ x), zpow_natCast] at h1
    exact h1
  have hrem0 : rem = 0 := by
    by_contra hne; have hle := card_orbit_le_of_pow_fix σ x (Nat.pos_of_ne_zero hne) hrem_fix
    have hlt := Int.ofNat_lt.mp (hrem.symm ▸ Int.emod_lt_of_pos d (Int.natCast_pos.mpr hc_pos))
    omega
  exact Int.dvd_iff_emod_eq_zero.mpr (by rw [← hrem, hrem0]; rfl)

private theorem parts_partitionEquivConjClasses_eq_map_orbCard {m : ℕ} (π : Equiv.Perm (Fin m)) :
    ((partitionEquivConjClasses m).symm (ConjClasses.mk π)).parts =
      (@Finset.univ (MulAction.orbitRel.Quotient (Subgroup.zpowers π) (Fin m))
        (Fintype.ofFinite _)).val.map fun ω ↦
          Nat.card (MulAction.orbit (Subgroup.zpowers π) (Quotient.out ω)) := by
  classical
  have hdec : (instDecidableEqFin m) = Classical.decEq (Fin m) := Subsingleton.elim _ _
  rw [parts_partitionEquivConjClasses_symm_mk,
    show π.partition.parts = @Equiv.Perm.fullCycleType _ _ (Classical.decEq (Fin m)) π by
      rw [@Equiv.Perm.fullCycleType_def _ _ (Classical.decEq (Fin m)) π, ← hdec],
    @Equiv.Perm.fullCycleType_eq_map_card_orbit _ _ (Classical.decEq (Fin m)) π]
  convert Multiset.map_congr rfl fun ω _ ↦ ?_
  rcases Quotient.exists_rep ω with ⟨y, rfl⟩
  exact congrArg (fun S : Set (Fin m) ↦ Nat.card S) (MulAction.orbit_eq_iff.mpr
    (MulAction.orbitRel_apply.mp (Quotient.exact (Quotient.out_eq _)))).symm

/-- The number of maps $f : \mathrm{Fin}\,m \to \mathrm{Fin}\,n$ with $g \circ f = f \circ \pi$
equals $p_{\pi.\mathrm{partition}}(E(g))$. -/
theorem card_permEquivMaps_eq_evalMultiset_stablePsumPart {m n : ℕ}
    (π : Equiv.Perm (Fin m)) (g : Equiv.Perm (Fin n)) :
    ((permEquivMaps π g).card : ℂ) = evalMultiset (permEigenvalues g) (DirectSum.of _ m
      (stablePsumPartBases ℂ ((partitionEquivConjClasses m).symm (ConjClasses.mk π)))) := by
  classical
  let Orb := MulAction.orbitRel.Quotient (Subgroup.zpowers π) (Fin m)
  let mkOrb : Fin m → Orb := Quotient.mk (MulAction.orbitRel (Subgroup.zpowers π) (Fin m))
  let orbCard (ω : Orb) : ℕ := Nat.card (MulAction.orbit (Subgroup.zpowers π) (Quotient.out ω))
  let chooseShift (i : Fin m) : ℤ := Classical.choose (Subgroup.mem_zpowers_iff.mp
    (Classical.choose (MulAction.mem_orbit_iff.mp
      (Quotient.exact (Quotient.out_eq (mkOrb i)).symm))).2)
  have hchooseShift : ∀ i : Fin m, (π ^ chooseShift i) (Quotient.out (mkOrb i)) = i := fun i ↦ by
    let hex := MulAction.mem_orbit_iff.mp (Quotient.exact (Quotient.out_eq (mkOrb i)).symm)
    change (π ^ chooseShift i) (Quotient.out (mkOrb i)) = i
    rw [Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (Classical.choose hex).2)]
    exact Classical.choose_spec hex
  let e : {f : Fin m → Fin n // f ∈ permEquivMaps π g} ≃
      ∀ ω : Orb, {x : Fin n // (g ^ orbCard ω) x = x} :=
    { toFun := fun f ω ↦ ⟨f.1 (Quotient.out ω), by rw [pow_apply_permEquiv f.2,
        orbit_card_pow_fix]⟩
      invFun := fun s ↦ ⟨fun i ↦ (g ^ chooseShift i) (s (mkOrb i)).1,
        mem_permEquivMaps.mpr fun i ↦ by
          have hsame : mkOrb (π i) = mkOrb i :=
            Quotient.sound (MulAction.mem_orbit_iff.mpr ⟨⟨π, Subgroup.mem_zpowers π⟩, rfl⟩)
          have h1 : (π ^ (chooseShift i + 1)) (Quotient.out (mkOrb i)) = π i := by
            rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hchooseShift]
          have h2 : (π ^ chooseShift (π i)) (Quotient.out (mkOrb i)) = π i := by
            rw [← hsame, hchooseShift]
          obtain ⟨q, hq⟩ := orbit_card_dvd_zpow π (Quotient.out (mkOrb i))
            (chooseShift (π i) - (chooseShift i + 1)) (by
              rw [sub_eq_add_neg, add_comm, zpow_add, Equiv.Perm.mul_apply, h2, ← h1,
                ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
                Equiv.Perm.coe_one, id_eq])
          have hshift : chooseShift (π i) =
              (chooseShift i + 1) + (orbCard (mkOrb i) : ℤ) * q := by linarith
          rw [show g ((g ^ chooseShift i) (s (mkOrb i)).1) =
              (g ^ (chooseShift i + 1)) (s (mkOrb i)).1 by
              rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply],
            hsame, hshift, zpow_add g (chooseShift i + 1) ((orbCard (mkOrb i) : ℤ) * q),
            Equiv.Perm.mul_apply, zpow_mul_fix g (s (mkOrb i)).2 q]⟩
      left_inv := fun f ↦ Subtype.ext <| funext fun i ↦ by
        dsimp only; rw [zpow_apply_permEquiv f.2, hchooseShift]
      right_inv := fun s ↦ funext fun ω ↦ Subtype.ext <| by
        dsimp only; have hmk : mkOrb (Quotient.out ω) = ω := Quotient.out_eq ω
        obtain ⟨q, hq⟩ := orbit_card_dvd_zpow π (Quotient.out (mkOrb (Quotient.out ω)))
          (chooseShift (Quotient.out ω)) (by rw [hchooseShift, hmk])
        rw [hq, zpow_mul_fix g (s (mkOrb (Quotient.out ω))).2 q, hmk] }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_pi, Nat.cast_prod,
    evalMultiset_of_stablePsumPart, parts_partitionEquivConjClasses_eq_map_orbCard,
    Multiset.map_map, Finset.prod_map_val]
  refine Finset.prod_congr (by ext x; simp) fun ω _ ↦ ?_; dsimp only [Function.comp_apply]
  have hc_pos : 0 < orbCard ω := Nat.card_pos_iff.mpr
    ⟨⟨Quotient.out ω, MulAction.mem_orbit_self _⟩, inferInstance⟩
  rw [← evalMultiset_of_stablePsum (R := ℂ) hc_pos.ne']
  exact (evalMultiset_permEigenvalues_stablePsum g hc_pos.ne').symm

private theorem card_fixedPoints_pow_eq_sum_cycleType {n r : ℕ}
    (g : Equiv.Perm (Fin n)) (_ : r ≠ 0) :
    (Fintype.card {x : Fin n // (g ^ r) x = x} : ℂ) =
      (((partitionEquivConjClasses n).symm (ConjClasses.mk g)).parts.map
        fun c ↦ if c ∣ r then (c : ℂ) else 0).sum := by
  classical
  let Orb := MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Fin n)
  let mkOrb : Fin n → Orb := Quotient.mk (MulAction.orbitRel (Subgroup.zpowers g) (Fin n))
  let orbCard (ω : Orb) : ℕ := Nat.card (MulAction.orbit (Subgroup.zpowers g) (Quotient.out ω))
  rw [parts_partitionEquivConjClasses_eq_map_orbCard, Multiset.map_map, Finset.sum_map_val,
    Fintype.card_congr ((Equiv.subtypeEquivRight fun _ ↦ Iff.rfl).trans
      ((Equiv.sigmaFiberEquiv fun x : {x : Fin n // (g ^ r) x = x} ↦ mkOrb x.1).symm.trans
      (Equiv.sigmaCongrRight fun ω : Orb ↦
        { toFun := fun (x : {y : {x : Fin n // (g ^ r) x = x} // mkOrb y.1 = ω}) ↦
            (⟨x.1.1, x.2, x.1.2⟩ : {x : Fin n // mkOrb x = ω ∧ (g ^ r) x = x})
          invFun := fun (x : {x : Fin n // mkOrb x = ω ∧ (g ^ r) x = x}) ↦ ⟨⟨x.1, x.2.2⟩, x.2.1⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }))),
    Fintype.card_sigma, Nat.cast_sum]
  refine Finset.sum_congr (by ext x; simp) fun ω _ ↦ ?_; dsimp only [Function.comp_apply]
  generalize hx₀_def : Quotient.out ω = x₀
  have hω : ω = mkOrb x₀ := hx₀_def ▸ (Quotient.out_eq ω).symm
  have hsame : ∀ y : Fin n, mkOrb y = ω → ((g ^ r) y = y ↔ (g ^ r) x₀ = x₀) := fun y hy ↦ by
    rcases MulAction.mem_orbit_iff.mp (Quotient.exact (hy.trans hω)) with ⟨⟨u, hu⟩, rfl⟩
    rcases Subgroup.mem_zpowers_iff.mp hu with ⟨k, rfl⟩
    have hcomm : (g ^ k) ((g ^ r) x₀) = (g ^ r) ((g ^ k) x₀) := by
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add,
        ← zpow_add, add_comm]
    exact ⟨fun hfix ↦ (g ^ k).injective (hcomm.trans hfix),
      fun hfix ↦ hcomm ▸ congrArg (g ^ k) hfix⟩
  have hdvd_iff : Nat.card (MulAction.orbit (Subgroup.zpowers g) x₀) ∣ r ↔ (g ^ r) x₀ = x₀ := by
    refine ⟨fun ⟨q, hq⟩ ↦ hq ▸ pow_mul g _ q ▸ npow_mul_fix g (orbit_card_pow_fix g x₀) q,
      fun hfix ↦ ?_⟩
    exact Int.natCast_dvd_natCast.mp (orbit_card_dvd_zpow g x₀ r (by simpa using hfix))
  by_cases hfix₀ : (g ^ r) x₀ = x₀
  · rw [ite_eq_left (hdvd_iff.mpr hfix₀)]
    have hc_eq : Fintype.card {x : Fin n // mkOrb x = ω ∧ (g ^ r) x = x} =
        Nat.card (MulAction.orbit (Subgroup.zpowers g) x₀) := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_congr
        { toFun := fun (y : {x : Fin n // mkOrb x = ω ∧ (g ^ r) x = x}) ↦
            ⟨y.1, MulAction.mem_orbit_iff.mpr (Quotient.exact (y.2.1.trans hω))⟩
          invFun := fun (y : MulAction.orbit (Subgroup.zpowers g) x₀) ↦
            have hy : mkOrb y.1 = ω :=
              (Quotient.sound (MulAction.mem_orbit_iff.mp y.2)).trans hω.symm
            ⟨y.1, hy, (hsame y.1 hy).mpr hfix₀⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [hc_eq]
  · have : IsEmpty {x : Fin n // mkOrb x = ω ∧ (g ^ r) x = x} :=
      ⟨fun y ↦ hfix₀ ((hsame y.1 y.2.1).mp y.2.2)⟩
    rw [ite_eq_right (mt hdvd_iff.mp hfix₀)]
    simp

end PermEquivMaps

/-! ### 2. Schur eigenvalue evaluation on permutations -/

section SchurEigenvalueEvaluation

private theorem stableHsymm_eq_stableSchur_indiscrete (R : Type*) [CommSemiring R] (q : ℕ) :
    stableHsymm R q = stableSchur R (_root_.Nat.Partition.indiscrete q) :=
  stableSymmetricSubmodule_ext fun d ↦ Subtype.ext <| by
    rw [coe_stableSymmetricProj_stableHsymm, coe_stableSymmetricProj_stableSchur,
      schurPoly_indiscrete]

private theorem of_mul_of_stableSymmetric {R : Type*} [CommSemiring R] {a b : ℕ}
    (u : stableSymmetricSubmodule R a) (v : stableSymmetricSubmodule R b) :
    (sfOf a u * sfOf b v : SymmetricFunction R) = sfOf (a + b) (stableSymmetricMul R a b u v) :=
  SymmetricFunction.ext_specialization fun d ↦ by
    rw [map_mul, specialization_of, specialization_of, specialization_of,
      coe_stableSymmetricProj_stableSymmetricMul]

private theorem stableSchur_repr_eq_hallInner (R : Type*) [CommRing R]
    {m : ℕ} (w : stableSymmetricSubmodule R m) (ν : m.Partition) :
    (stableSchurBasis R m).repr w ν =
      hallInner R (DirectSum.of _ m w) (DirectSum.of _ m (stableSchur R ν)) := by
  conv_rhs => rw [← (stableSchurBasis R m).sum_repr w, ← DirectSum.lof_eq_of R, map_sum,
    map_sum, LinearMap.sum_apply]
  rw [Finset.sum_eq_single ν]
  · rw [map_smul, map_smul, LinearMap.smul_apply, stableSchurBasis_apply, DirectSum.lof_eq_of,
      hallInner_of_same, stableHallInner_stableSchur, ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro ν' _ hne; rw [map_smul, map_smul, LinearMap.smul_apply, stableSchurBasis_apply,
      DirectSum.lof_eq_of, hallInner_of_same, stableHallInner_stableSchur, ite_eq_right hne,
      smul_eq_mul, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ ν) hnot

private theorem stableHsymm_eq_sum_inv_zPart_smul_stablePsumPart (q : ℕ) :
    stableHsymm ℂ q = ∑ ν : q.Partition, (zPart ν : ℂ)⁻¹ • stablePsumPartBases ℂ ν := by
  refine sub_eq_zero.mp ((nondegenerate_stableHallInner (R := ℂ) (n := q)).1 _ fun g ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, ← (stablePsumBasis ℂ q).sum_repr g]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    stablePsumBasis_apply]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_; congr 1
  rw [stableHsymm_eq_stableSchur_indiscrete, stableHallInner_comm,
    stableHallInner_stablePsumPart_stableSchur,
    spechtCharValue_eq_spechtChar _ ρ (Quotient.out_eq _),
    spechtChar_indiscrete, Int.cast_one, Finset.sum_eq_single ρ]
  · rw [stableHallInner_stablePsumPart, ite_eq_left rfl,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (zPart_pos ρ).ne')]
  · intro ν _ hne; rw [stableHallInner_stablePsumPart, ite_eq_right hne, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ ρ) hnot

private def scalePartition (c : ℕ) (hc : 0 < c) {q : ℕ} (ν : q.Partition) :
    (c * q).Partition where
  parts := ν.parts.map (c * ·)
  parts_pos hx := by
    rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩; exact Nat.mul_pos hc (ν.parts_pos ha)
  parts_sum := by rw [Multiset.sum_map_mul_left]; simp [ν.parts_sum]

private theorem scalePartition_eq_indiscrete_iff {c q : ℕ} (hc : 0 < c) (hq : q ≠ 0)
    (ν : q.Partition) :
    scalePartition c hc ν = _root_.Nat.Partition.indiscrete (c * q) ↔
      ν = _root_.Nat.Partition.indiscrete q := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    subst h; exact Nat.Partition.ext (by
      change (_root_.Nat.Partition.indiscrete q).parts.map (c * ·) = _
      rw [_root_.Nat.Partition.indiscrete_parts hq,
        _root_.Nat.Partition.indiscrete_parts (mul_ne_zero hc.ne' hq), Multiset.map_singleton])⟩
  have hparts := congrArg Nat.Partition.parts h
  change ν.parts.map (c * ·) = (_root_.Nat.Partition.indiscrete (c * q)).parts at hparts
  rw [_root_.Nat.Partition.indiscrete_parts (mul_ne_zero hc.ne' hq)] at hparts
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp (by simpa using congrArg Multiset.card hparts)
  rw [ha, Multiset.map_singleton, Multiset.singleton_inj] at hparts; exact Nat.Partition.ext (by
    rw [ha, Nat.eq_of_mul_eq_mul_left hc hparts, _root_.Nat.Partition.indiscrete_parts hq])

private theorem adamsOp_of_stablePsumPart (c : ℕ+) {q : ℕ} (ν : q.Partition) :
    adamsOp ℂ c (sfOf q (stablePsumPartBases ℂ ν)) =
      sfOf ((c : ℕ) * q) (stablePsumPartBases ℂ (scalePartition c c.pos ν)) :=
  SymmetricFunction.ext_specialization fun d ↦ by
    rw [specialization_adamsOp, specialization_of, specialization_of,
      coe_stableSymmetricProj_stablePsumPart_bases, coe_stableSymmetricProj_stablePsumPart_bases,
      psumPart, psumPart, map_multiset_prod, Multiset.map_map]
    change (ν.parts.map fun a ↦ MvPolynomial.aeval (fun i : Fin d ↦ (MvPolynomial.X i) ^ (c : ℕ))
      (psum (Fin d) ℂ a)).prod = ((ν.parts.map ((c : ℕ) * ·)).map (psum (Fin d) ℂ)).prod
    rw [Multiset.map_map]; exact congrArg Multiset.prod (Multiset.map_congr rfl fun a _ ↦ by
      simp [psum, ← pow_mul, mul_comm])

private theorem of_apply_eq_cast_submod {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (u : stableSymmetricSubmodule ℂ m₁) : (sfOf m₁ u) m₂ = hm ▸ u := by
  subst hm; rw [DirectSum.of_eq_same]

private theorem hallInnerCompleted_stablePsum_adamsOpCompleted_totalH
    {r : ℕ} (hr : r ≠ 0) (c : ℕ+) :
    hallInnerCompleted (sPsum hr) (adamsOpCompleted ℂ c (totalH ℂ)) =
      if (c : ℕ) ∣ r then ((c : ℕ) : ℂ) else 0 := by
  rw [hallInnerCompleted_of, adamsOpCompleted_coeff, adamsOp_apply_degree]
  split_ifs with hdiv
  · rw [totalH_coeff]
    set q := r / (c : ℕ); have hcq : (c : ℕ) * q = r := Nat.mul_div_cancel' hdiv
    have hq : q ≠ 0 := fun hq0 ↦ hr (by rw [← hcq, hq0, mul_zero])
    rw [stableHsymm_eq_sum_inv_zPart_smul_stablePsumPart q, ← DirectSum.lof_eq_of ℂ]
    simp only [map_sum, DirectSum.sum_apply]
    have hterm : ∀ (m : ℕ) (hm : (c : ℕ) * q = m) (ν : q.Partition),
        stableHallInner ℂ m (stablePsum ℂ (by omega))
          (hm ▸ stablePsumPartBases ℂ (scalePartition c c.pos ν)) =
        if ν = _root_.Nat.Partition.indiscrete q then
          stableHallInner ℂ m (stablePsum ℂ (by omega)) (stablePsum ℂ (by omega))
        else 0 := by
      intro m hm ν; subst hm
      rw [← stablePsumPart_indiscrete_bases (by omega), stableHallInner_stablePsumPart]
      by_cases hν : ν = _root_.Nat.Partition.indiscrete q
      · rw [ite_eq_left hν,
          ite_eq_left ((scalePartition_eq_indiscrete_iff c.pos hq ν).mpr hν).symm,
          stableHallInner_stablePsumPart, ite_eq_left rfl]
      · rw [ite_eq_right hν,
          ite_eq_right fun heq ↦ hν ((scalePartition_eq_indiscrete_iff c.pos hq ν).mp heq.symm)]
    rw [Finset.sum_eq_single (_root_.Nat.Partition.indiscrete q)]
    · rw [DirectSum.lof_eq_of, DirectSum.of_eq_same, DirectSum.of_smul, map_smul,
        DirectSum.smul_apply, map_smul, smul_eq_mul, adamsOp_of_stablePsumPart,
        of_apply_eq_cast_submod hcq, hterm r hcq, ite_eq_left rfl,
        ← stablePsumPart_indiscrete_bases hr, stableHallInner_stablePsumPart, ite_eq_left rfl,
        zPart_indiscrete hq, zPart_indiscrete hr, ← hcq, Nat.cast_mul,
        mul_comm ((c : ℕ) : ℂ), inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hq)]
    · intro ν _ hne; rw [DirectSum.lof_eq_of, DirectSum.of_eq_same, DirectSum.of_smul, map_smul,
        DirectSum.smul_apply, map_smul, smul_eq_mul, adamsOp_of_stablePsumPart,
        of_apply_eq_cast_submod hcq, hterm r hcq, ite_eq_right hne, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [map_zero]

private theorem comul_adamsOp (k : ℕ+) (x : SymmetricFunction ℂ) :
    Coalgebra.comul (R := ℂ) (adamsOp ℂ k x) =
      Algebra.TensorProduct.map (adamsOp ℂ k) (adamsOp ℂ k) (Coalgebra.comul (R := ℂ) x) :=
  DFunLike.congr_fun (algHom_ext_psum
    (f := (Bialgebra.comulAlgHom ℂ (SymmetricFunction ℂ)).comp (adamsOp ℂ k))
    (g := (Algebra.TensorProduct.map (adamsOp ℂ k) (adamsOp ℂ k)).comp
      (Bialgebra.comulAlgHom ℂ (SymmetricFunction ℂ)))
    fun _ ↦ by simp [Bialgebra.comulAlgHom_apply, comul_of_stablePsum, adamsOp_of_stablePsum]) x

private def IsCompletedGroupLike (G : CompletedSymmetricFunction ℂ) : Prop :=
  G.coeff 0 = stableSymmetricOne ℂ ∧
    ∀ (a b : ℕ) (u : stableSymmetricSubmodule ℂ a) (v : stableSymmetricSubmodule ℂ b),
      hallInnerCompleted (sfOf a u * sfOf b v) G =
        hallInnerCompleted (sfOf a u) G * hallInnerCompleted (sfOf b v) G

private theorem hallInnerCompleted_one_of_coeff_zero_eq_one
    {G : CompletedSymmetricFunction ℂ} (h0 : G.coeff 0 = stableSymmetricOne ℂ) :
    hallInnerCompleted (1 : SymmetricFunction ℂ) G = 1 := by
  rw [← of_stableSymmetricOne, hallInnerCompleted_of, h0,
    (stableHsymm_zero (R := ℂ)).symm.trans (stableHsymm_eq_stableSchur_indiscrete ℂ 0),
    stableHallInner_stableSchur, ite_eq_left rfl]

private theorem isCompletedGroupLike_one : IsCompletedGroupLike 1 := by
  refine ⟨CompletedSymmetricFunction.one_coeff_zero, fun a b u v ↦ ?_⟩
  have h0 : ∀ w : stableSymmetricSubmodule ℂ 0,
      hallInnerCompleted (sfOf 0 w) (1 : CompletedSymmetricFunction ℂ) =
        (SymmetricFunction.specialization ℂ 0 (sfOf 0 w)).coeff 0 := fun w ↦ by
    have hw : w = (stableSchurBasis ℂ 0).repr w (_root_.Nat.Partition.indiscrete 0) •
        stableSchur ℂ (_root_.Nat.Partition.indiscrete 0) := by
      conv_lhs => rw [← (stableSchurBasis ℂ 0).sum_repr w]
      rw [Finset.sum_eq_single (_root_.Nat.Partition.indiscrete 0)
        (fun ν _ hne ↦ absurd (Subsingleton.elim ν _) hne)
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot), stableSchurBasis_apply]
    rw [hw]; dsimp only [sfOf]; rw [← DirectSum.lof_eq_of ℂ, map_smul, DirectSum.lof_eq_of,
      hallInnerCompleted_smul_left, map_smul, MvPolynomial.coeff_smul, smul_eq_mul,
      ← stableHsymm_eq_stableSchur_indiscrete, stableHsymm_zero, of_stableSymmetricOne,
      hallInnerCompleted_one_of_coeff_zero_eq_one CompletedSymmetricFunction.one_coeff_zero,
      map_one, MvPolynomial.coeff_one, ite_eq_left rfl]
  rcases eq_or_ne a 0 with rfl | ha0
  · rcases eq_or_ne b 0 with rfl | hb0
    · rw [of_mul_of_stableSymmetric, h0, h0, h0,
        ← of_mul_of_stableSymmetric (a := 0) (b := 0), map_mul]; simp [MvPolynomial.coeff_mul]
    · simp [of_mul_of_stableSymmetric, hallInnerCompleted_of,
        CompletedSymmetricFunction.one_coeff_of_ne_zero hb0,
        CompletedSymmetricFunction.one_coeff_of_ne_zero (by omega : 0 + b ≠ 0)]
  · simp [of_mul_of_stableSymmetric, hallInnerCompleted_of,
      CompletedSymmetricFunction.one_coeff_of_ne_zero ha0,
      CompletedSymmetricFunction.one_coeff_of_ne_zero (by omega : a + b ≠ 0)]

private theorem isCompletedGroupLike_adamsOpCompleted_totalH (k : ℕ+) :
    IsCompletedGroupLike (adamsOpCompleted ℂ k (totalH ℂ)) := by
  have heq : ∀ (m : ℕ) (z : stableSymmetricSubmodule ℂ m),
      hallInnerCompleted (sfOf m z) (adamsOpCompleted ℂ k (totalH ℂ)) =
        if (k : ℕ) ∣ m then
          hallInner ℂ (adamsOp ℂ k (sfOf (m / (k : ℕ)) (stableHsymm ℂ (m / (k : ℕ)))))
            (sfOf m z) else 0 := fun m z ↦ by
    rw [hallInnerCompleted_of, adamsOpCompleted_coeff, adamsOp_apply_degree]; split_ifs with hdiv
    · rw [totalH_coeff, DirectSum.of_eq_same (β := fun i ↦ stableSymmetricSubmodule ℂ i),
        hallInner_of_right, stableHallInner_comm]
    · rw [map_zero]
  refine ⟨?_, fun a b u v ↦ ?_⟩
  · rw [adamsOpCompleted_coeff, Nat.zero_div, totalH_coeff, stableHsymm_zero,
      of_stableSymmetricOne, map_one, ← of_stableSymmetricOne, DirectSum.of_eq_same]
  · rw [of_mul_of_stableSymmetric, heq, heq, heq]; by_cases hdivab : (k : ℕ) ∣ a + b
    · rw [ite_eq_left hdivab, ← of_mul_of_stableSymmetric, ← biHallInner_comul_tmul,
        comul_adamsOp, comul_of_stableHsymm,
        map_sum (Algebra.TensorProduct.map (adamsOp ℂ k) (adamsOp ℂ k)),
        map_sum, LinearMap.sum_apply]
      by_cases hdiva : (k : ℕ) ∣ a
      · have hdivb : (k : ℕ) ∣ b := (Nat.dvd_add_right hdiva).mp hdivab
        rw [ite_eq_left hdiva, ite_eq_left hdivb, Finset.sum_eq_single (a / (k : ℕ), b / (k : ℕ))]
        · rw [Algebra.TensorProduct.map_tmul, biHallInner_tmul]
        · intro p _ hpne; rw [Algebra.TensorProduct.map_tmul, biHallInner_tmul, adamsOp_of,
            adamsOp_of]
          by_cases h1 : (k : ℕ) * p.1 = a
          · rw [hallInner_of_ne fun h2 ↦ hpne (Prod.ext
              (Nat.eq_of_mul_eq_mul_left k.pos (h1.trans (Nat.mul_div_cancel' hdiva).symm))
              (Nat.eq_of_mul_eq_mul_left k.pos (h2.trans (Nat.mul_div_cancel' hdivb).symm))),
              mul_zero]
          · rw [hallInner_of_ne h1, zero_mul]
        · intro hnot; exact absurd
            (Finset.mem_antidiagonal.mpr (Nat.add_div_of_dvd_right (a := a) (b := b) hdiva).symm)
            hnot
      · rw [ite_eq_right hdiva, zero_mul]; exact Finset.sum_eq_zero fun p _ ↦ by
          rw [Algebra.TensorProduct.map_tmul, biHallInner_tmul, adamsOp_of,
            hallInner_of_ne (fun h1 ↦ hdiva ⟨p.1, h1.symm⟩), zero_mul]
    · have hndiv : ¬ (k : ℕ) ∣ a ∨ ¬ (k : ℕ) ∣ b := by
        by_contra hboth; push Not at hboth; exact hdivab (dvd_add hboth.1 hboth.2)
      rw [ite_eq_right hdivab]; rcases hndiv with ha | hb
      · rw [ite_eq_right ha, zero_mul]
      · rw [ite_eq_right hb, mul_zero]

private theorem IsCompletedGroupLike.mul {G₁ G₂ : CompletedSymmetricFunction ℂ}
    (h₁ : IsCompletedGroupLike G₁) (h₂ : IsCompletedGroupLike G₂) :
    IsCompletedGroupLike (G₁ * G₂) := by
  refine ⟨?_, fun a b u v ↦ ?_⟩
  · rw [CompletedSymmetricFunction.mul_coeff_zero, h₁.1, h₂.1]
    exact stableSymmetricSubmodule_ext fun d ↦ Subtype.ext <| by
      rw [coe_stableSymmetricProj_stableSymmetricMul]; simp
  · set N := a + b
    have htrunc : ∀ {G : CompletedSymmetricFunction ℂ} (hG : IsCompletedGroupLike G)
        {m₁ m₂ : ℕ} (hm : m₁ + m₂ ≤ N)
        (u₁ : stableSymmetricSubmodule ℂ m₁) (u₂ : stableSymmetricSubmodule ℂ m₂),
        hallInner ℂ (completedTrunc ℂ N G) (sfOf m₁ u₁ * sfOf m₂ u₂) =
          hallInner ℂ (completedTrunc ℂ N G) (sfOf m₁ u₁) *
            hallInner ℂ (completedTrunc ℂ N G) (sfOf m₂ u₂) := fun {G} hG {m₁ m₂} hm u₁ u₂ ↦ by
      rw [of_mul_of_stableSymmetric (R := ℂ), hallInner_of_right, hallInner_of_right,
        hallInner_of_right, completedTrunc_apply_of_le _ hm,
        completedTrunc_apply_of_le _ (by omega), completedTrunc_apply_of_le _ (by omega),
        stableHallInner_comm (G.coeff (_ + _)), stableHallInner_comm (G.coeff _),
        stableHallInner_comm (G.coeff _), ← hallInnerCompleted_of, ← hallInnerCompleted_of,
        ← hallInnerCompleted_of]
      have hG2 := hG.2 m₁ m₂ u₁ u₂
      rw [of_mul_of_stableSymmetric] at hG2
      exact hG2
    have htrunc_mul : ∀ (m : ℕ) (hm : m ≤ N) (w : stableSymmetricSubmodule ℂ m),
        hallInnerCompleted (sfOf m w) (G₁ * G₂) =
          hallInner ℂ (sfOf m w) (completedTrunc ℂ N G₁ * completedTrunc ℂ N G₂) :=
      fun m hm w ↦ by rw [hallInnerCompleted_of, hallInner_of_left,
        completedTrunc_mul_apply_of_le G₁ G₂ hm]
    have hcomul_schur : ∀ {m : ℕ} (z : stableSymmetricSubmodule ℂ m),
        Coalgebra.comul (R := ℂ) (sfOf m z) = ∑ lam : m.Partition,
          (stableSchurBasis ℂ m).repr z lam • ∑ μ ∈ (ofPartition lam).subdiagrams,
            sSchur ℂ (shapePartition μ) ⊗ₜ[ℂ]
              sfOf ((ofPartition lam).card - μ.card) (stableSkewSchur ℂ μ (ofPartition lam)) :=
      fun {m} z ↦ by
        dsimp only [sfOf]
        conv_lhs => rw [← (stableSchurBasis ℂ m).sum_repr z, ← DirectSum.lof_eq_of ℂ, map_sum,
          map_sum (Coalgebra.comul (R := ℂ))]
        refine Finset.sum_congr rfl fun lam _ ↦ ?_
        rw [map_smul, stableSchurBasis_apply, DirectSum.lof_eq_of, map_smul, comul_of_stableSchur]
    rw [of_mul_of_stableSymmetric, htrunc_mul N le_rfl _, htrunc_mul a (Nat.le_add_right a b) u,
      htrunc_mul b (Nat.le_add_left b a) v, ← of_mul_of_stableSymmetric,
      ← biHallInner_comul_tmul, ← biHallInner_comul_tmul, ← biHallInner_comul_tmul,
      ← Bialgebra.comulAlgHom_apply ℂ, map_mul, Bialgebra.comulAlgHom_apply,
      Bialgebra.comulAlgHom_apply, hcomul_schur u, hcomul_schur v]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun lam₁ _ ↦ Finset.sum_congr rfl fun μ₁ hμ₁ ↦
      Finset.sum_congr rfl fun lam₂ _ ↦ Finset.sum_congr rfl fun μ₂ hμ₂ ↦ ?_
    have hc1 : μ₁.card ≤ b := card_ofPartition lam₁ ▸ Finset.card_le_card
      (YoungDiagram.cells_subset_iff.mpr (YoungDiagram.mem_subdiagrams.mp hμ₁))
    have hc2 : μ₂.card ≤ a := card_ofPartition lam₂ ▸ Finset.card_le_card
      (YoungDiagram.cells_subset_iff.mpr (YoungDiagram.mem_subdiagrams.mp hμ₂))
    have hm12 : μ₂.card + μ₁.card ≤ N := by dsimp only [N]; omega
    have hd12 : ((ofPartition lam₂).card - μ₂.card) + ((ofPartition lam₁).card - μ₁.card) ≤ N := by
      rw [card_ofPartition, card_ofPartition]; dsimp only [N]; omega
    simp only [Algebra.TensorProduct.tmul_mul_tmul, biHallInner_tmul,
      SymmetricFunction.hallInner_comm _ (completedTrunc ℂ N G₁),
      SymmetricFunction.hallInner_comm _ (completedTrunc ℂ N G₂),
      htrunc h₁ hm12 _ _, htrunc h₂ hd12 _ _]; ring

private theorem IsCompletedGroupLike.hallInnerCompleted_multiset_prod
    {G : CompletedSymmetricFunction ℂ} (hG : IsCompletedGroupLike G)
    (S : Multiset (Σ d : ℕ, stableSymmetricSubmodule ℂ d)) :
    hallInnerCompleted (S.map fun p ↦ sfOf p.1 p.2).prod G =
      (S.map fun p ↦ hallInnerCompleted (sfOf p.1 p.2) G).prod := by
  have hprod : ∀ U : Multiset (Σ d : ℕ, stableSymmetricSubmodule ℂ d),
      ∃ (D : ℕ) (w : stableSymmetricSubmodule ℂ D),
        (U.map fun x ↦ sfOf x.1 x.2).prod = sfOf D w := fun U ↦ by
    induction U using Multiset.induction_on with
    | empty => exact ⟨0, stableSymmetricOne ℂ, by simp [of_stableSymmetricOne]⟩
    | cons r V ihV =>
      obtain ⟨D, w, hw⟩ := ihV
      exact ⟨r.1 + D, _, by rw [Multiset.map_cons, Multiset.prod_cons, hw,
        of_mul_of_stableSymmetric]⟩
  induction S using Multiset.induction_on with
  | empty => simpa using hallInnerCompleted_one_of_coeff_zero_eq_one hG.1
  | cons p S ih =>
    obtain ⟨D, w, hw⟩ := hprod S
    rw [Multiset.map_cons, Multiset.prod_cons, hw, hG.2, ← hw, ih,
      Multiset.map_cons, Multiset.prod_cons]

private theorem isCompletedGroupLike_multiset_prod_adamsOp_totalH
    (S : Multiset ℕ) (hS : ∀ c ∈ S, 0 < c) :
    IsCompletedGroupLike
      (Multiset.pmap (fun c hc ↦ adamsOpCompleted ℂ ⟨c, hc⟩ (totalH ℂ)) S hS).prod := by
  induction S using Multiset.induction_on with
  | empty => simpa using isCompletedGroupLike_one
  | cons c S ih =>
    rw [Multiset.pmap_cons, Multiset.prod_cons]
    exact (isCompletedGroupLike_adamsOpCompleted_totalH (⟨c,
      hS c (Multiset.mem_cons_self c S)⟩ : ℕ+)).mul
      (ih fun d hd ↦ hS d (Multiset.mem_cons_of_mem hd))

private theorem hallInnerCompleted_stablePsumPart_plethysmCompleted_stablePsumPart_totalH
    {m n : ℕ} (ρ : m.Partition) (g : Equiv.Perm (Fin n)) :
    hallInnerCompleted (DirectSum.of _ m (stablePsumPartBases ℂ ρ))
        (plethysmCompleted ℂ (DirectSum.of _ n
          (stablePsumPartBases ℂ ((partitionEquivConjClasses n).symm (ConjClasses.mk g))))
          (totalH ℂ)) =
      evalMultiset (permEigenvalues g) (DirectSum.of _ m (stablePsumPartBases ℂ ρ)) := by
  set τ := (partitionEquivConjClasses n).symm (ConjClasses.mk g)
  have hpleth : plethysmCompleted ℂ (DirectSum.of _ n (stablePsumPartBases ℂ τ)) (totalH ℂ) =
      (Multiset.pmap (fun c hc ↦ adamsOpCompleted ℂ ⟨c, hc⟩ (totalH ℂ))
        τ.parts fun _ hc ↦ τ.parts_pos hc).prod := by
    rw [← plethysmCompletedHom_apply, of_stablePsumPart_bases, map_multiset_prod, Multiset.map_pmap]
    simp_rw [plethysmCompletedHom_apply]
    exact congrArg Multiset.prod (Multiset.pmap_congr τ.parts fun c _ hc _ ↦
      plethysmCompleted_of_stablePsum ⟨c, hc⟩ (totalH ℂ))
  have hG : IsCompletedGroupLike
      (plethysmCompleted ℂ (DirectSum.of _ n (stablePsumPartBases ℂ τ)) (totalH ℂ)) :=
    hpleth ▸ isCompletedGroupLike_multiset_prod_adamsOp_totalH _ fun _ hc ↦ τ.parts_pos hc
  have hsingle : ∀ {r : ℕ} (hr : r ≠ 0), hallInnerCompleted (sPsum hr)
      (plethysmCompleted ℂ (DirectSum.of _ n (stablePsumPartBases ℂ τ)) (totalH ℂ)) =
      evalMultiset (permEigenvalues g) (sPsum hr) := fun {r} hr ↦ by
    rw [hpleth]
    have htrunc : ∀ {k : ℕ} (hk : k ≤ r) (w : stableSymmetricSubmodule ℂ k)
        (G : CompletedSymmetricFunction ℂ),
        hallInner ℂ (sfOf k w) (completedTrunc ℂ r G) = hallInnerCompleted (sfOf k w) G :=
      fun hk w G ↦ by
        rw [hallInner_of_left, completedTrunc_apply_of_le G hk, ← hallInnerCompleted_of]
    have hsum_prod : ∀ (S : Multiset ℕ) (hS : ∀ c ∈ S, 0 < c), hallInnerCompleted (sPsum hr)
        (Multiset.pmap (fun c hc ↦ adamsOpCompleted ℂ ⟨c, hc⟩ (totalH ℂ)) S hS).prod =
        (S.map fun c ↦ if c ∣ r then (c : ℂ) else 0).sum := fun S ↦ by
      induction S using Multiset.induction_on with
      | empty =>
        intro _; simp [hallInnerCompleted_of, CompletedSymmetricFunction.one_coeff_of_ne_zero hr]
      | cons c S ih =>
        intro hS; have hc := hS c (Multiset.mem_cons_self c S)
        have hS' : ∀ d ∈ S, 0 < d := fun d hd ↦ hS d (Multiset.mem_cons_of_mem hd)
        set G₁ := adamsOpCompleted ℂ ⟨c, hc⟩ (totalH ℂ)
        set G₂ := (Multiset.pmap (fun d hd ↦ adamsOpCompleted ℂ ⟨d, hd⟩ (totalH ℂ)) S hS').prod
        rw [Multiset.pmap_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
          ← ih hS', hallInnerCompleted_of, completedTrunc_mul_apply_of_le G₁ G₂ le_rfl,
          stableHallInner_comm, ← hallInner_of_right _ r (stablePsum ℂ hr),
          SymmetricFunction.hallInner_comm, ← biHallInner_comul_tmul, comul_of_stablePsum ℂ hr,
          map_add, LinearMap.add_apply, biHallInner_tmul, biHallInner_tmul,
          ← of_stableSymmetricOne]
        change hallInner ℂ (sfOf r (stablePsum ℂ hr)) (completedTrunc ℂ r G₁) *
            hallInner ℂ (sfOf 0 (stableSymmetricOne ℂ)) (completedTrunc ℂ r G₂) +
            hallInner ℂ (sfOf 0 (stableSymmetricOne ℂ)) (completedTrunc ℂ r G₁) *
            hallInner ℂ (sfOf r (stablePsum ℂ hr)) (completedTrunc ℂ r G₂) = _
        rw [htrunc le_rfl _ G₁, htrunc (Nat.zero_le r) _ G₂,
          htrunc (Nat.zero_le r) _ G₁, htrunc le_rfl _ G₂]
        dsimp only [sfOf]
        rw [of_stableSymmetricOne,
          hallInnerCompleted_one_of_coeff_zero_eq_one
            (isCompletedGroupLike_adamsOpCompleted_totalH ⟨c, hc⟩).1,
          hallInnerCompleted_one_of_coeff_zero_eq_one
            (isCompletedGroupLike_multiset_prod_adamsOp_totalH S hS').1,
          mul_one, one_mul, hallInnerCompleted_stablePsum_adamsOpCompleted_totalH hr ⟨c, hc⟩]; rfl
    rw [hsum_prod τ.parts (fun _ hc ↦ τ.parts_pos hc),
      ← card_fixedPoints_pow_eq_sum_cycleType g hr, ← evalMultiset_permEigenvalues_stablePsum g hr]
  have hpmap :
      Multiset.pmap (fun r hr ↦ (DirectSum.of _ r (stablePsum ℂ (Nat.pos_iff_ne_zero.mp hr)) :
        SymmetricFunction ℂ)) ρ.parts (fun _ hr ↦ ρ.parts_pos hr) =
      (Multiset.pmap (fun r hr ↦ (⟨r, stablePsum ℂ (Nat.pos_iff_ne_zero.mp hr)⟩ :
        Σ d : ℕ, stableSymmetricSubmodule ℂ d)) ρ.parts (fun _ hr ↦ ρ.parts_pos hr)).map
        fun p ↦ DirectSum.of _ p.1 p.2 := by rw [Multiset.map_pmap]
  rw [evalMultiset_of_stablePsumPart, of_stablePsumPart_bases, hpmap,
    hG.hallInnerCompleted_multiset_prod, Multiset.map_pmap,
    ← Multiset.pmap_eq_map (p := fun r ↦ r ∈ ρ.parts) (H := fun _ hr ↦ hr)]
  exact congrArg Multiset.prod (Multiset.pmap_congr ρ.parts fun r _ hr _ ↦ by
    rw [hsingle (Nat.pos_iff_ne_zero.mp hr), evalMultiset_of_stablePsum])

/-- **Schur eigenvalue evaluation on permutations** (Section 1 & Proposition 3.1(2)): for any
$\mu \vdash m$ and $g \in S_n$, evaluating $s_\mu$ at the eigenvalues of $g$ expands as
$s_\mu(E(g)) = \sum_{\kappa \vdash n} \langle s_\mu, s_\kappa[H] \rangle \chi^\kappa(g)$. -/
theorem evalMultiset_permEigenvalues_stableSchur {m n : ℕ} (mu : m.Partition)
    (g : Equiv.Perm (Fin n)) :
    evalMultiset (permEigenvalues g) (DirectSum.of _ m (stableSchur ℂ mu)) =
      ∑ kap : n.Partition, hallInnerCompleted (DirectSum.of _ m (stableSchur ℂ mu))
          (plethysmCompleted ℂ (DirectSum.of _ n (stableSchur ℂ kap)) (totalH ℂ)) *
        (spechtChar kap g : ℂ) := by
  set τ := (partitionEquivConjClasses n).symm (ConjClasses.mk g)
  have hschur : stableSchur ℂ mu = ∑ ρ : m.Partition,
      ((spechtCharValue mu ρ : ℂ) / (zPart ρ : ℂ)) • stablePsumPartBases ℂ ρ := by
    have horth : ∀ ν : m.Partition, (∑ ρ : m.Partition,
        (spechtCharValue mu ρ : ℂ) / (zPart ρ : ℂ) * (spechtCharValue ν ρ : ℂ)) =
        if mu = ν then 1 else 0 := fun ν ↦ by
      have hcast := congrArg (algebraMap ℚ ℂ) (sum_symmetricCharacterTable_mul_div_zPart mu ν)
      simp only [map_sum, map_div₀, map_mul, map_intCast, map_natCast,
        symmetricCharacterTable_apply] at hcast
      split_ifs at hcast ⊢ <;> simp only [map_one, map_zero] at hcast <;>
        simpa [div_mul_eq_mul_div] using hcast
    simp_rw [stablePsumPart_eq_sum_spechtCharValue_smul_stableSchur ℂ, Finset.smul_sum,
      ← Int.cast_smul_eq_zsmul ℂ, smul_smul]
    rw [Finset.sum_comm, Finset.sum_eq_single mu]
    · rw [← Finset.sum_smul, horth mu, ite_eq_left rfl, one_smul]
    · intro ν _ hne; rw [← Finset.sum_smul, horth ν, ite_eq_right hne.symm, zero_smul]
    · intro hnot; exact absurd (Finset.mem_univ mu) hnot
  have hp_tau : plethysmCompleted ℂ (DirectSum.of _ n (stablePsumPartBases ℂ τ)) (totalH ℂ) =
      ∑ kap : n.Partition, (spechtChar kap g : ℂ) •
        plethysmCompleted ℂ (sSchur ℂ kap) (totalH ℂ) := by
    rw [stablePsumPart_eq_sum_spechtCharValue_smul_stableSchur ℂ τ]
    simp_rw [← Int.cast_smul_eq_zsmul ℂ]
    rw [← DirectSum.lof_eq_of ℂ, map_sum, ← plethysmCompletedHom_apply, map_sum]
    refine Finset.sum_congr rfl fun kap _ ↦ ?_
    rw [map_smul, DirectSum.lof_eq_of, map_smul, plethysmCompletedHom_apply,
      spechtCharValue_eq_spechtChar kap τ ((partitionEquivConjClasses n).apply_symm_apply _).symm]
  have hinner_eq : hallInnerCompleted (sSchur ℂ mu)
      (plethysmCompleted ℂ (DirectSum.of _ n (stablePsumPartBases ℂ τ)) (totalH ℂ)) =
      ∑ kap : n.Partition, hallInnerCompleted (sSchur ℂ mu)
        (plethysmCompleted ℂ (sSchur ℂ kap) (totalH ℂ)) * (spechtChar kap g : ℂ) := by
    rw [hp_tau, hallInnerCompleted_sum_right]
    exact Finset.sum_congr rfl fun kap _ ↦ by rw [hallInnerCompleted_smul_right, mul_comm]
  dsimp only [sSchur] at hinner_eq
  rw [← hinner_eq, hschur, ← DirectSum.lof_eq_of ℂ, map_sum, map_sum,
    hallInnerCompleted_sum_left]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [map_smul, DirectSum.lof_eq_of, map_smul, smul_eq_mul, hallInnerCompleted_smul_left,
    hallInnerCompleted_stablePsumPart_plethysmCompleted_stablePsumPart_totalH ρ g]

/-- **Section 2 Remark link** (`kron_comult.tex`, lines 321–323): the multiplicity
$\langle s_\mu, s_\kappa[H] \rangle$ in `evalMultiset_permEigenvalues_stableSchur` is the
coefficient of $s_\kappa$ in the degree-$n$ component of
$s_\mu[H^\perp] = H \cdot \iota(s_\mu[H_+^\perp])$ (`adjPlethysmToCompleted_totalH`). -/
theorem evalMultiset_permEigenvalues_stableSchur_eq_adjPlethysmToCompleted {m n : ℕ}
    (mu : m.Partition) (g : Equiv.Perm (Fin n)) :
    evalMultiset (permEigenvalues g) (DirectSum.of _ m (stableSchur ℂ mu)) =
      ∑ kap : n.Partition,
        (stableSchurBasis ℂ n).repr
          ((totalH ℂ * ofSymmetricFunction ℂ
            (adjPlethysmCompleted ℂ (totalHPos ℂ) (totalHPos_coeff_zero ℂ)
              (DirectSum.of _ m (stableSchur ℂ mu)))).coeff n) kap *
          (spechtChar kap g : ℂ) := by
  rw [evalMultiset_permEigenvalues_stableSchur]
  refine Finset.sum_congr rfl fun kap _ ↦ ?_
  congr 1
  rw [← adjPlethysmToCompleted_totalH, stableSchur_repr_eq_hallInner,
    SymmetricFunction.hallInner_comm, hallInner_of_same, ← hallInnerCompleted_of,
    hallInnerCompleted_adjPlethysmToCompleted]

end SchurEigenvalueEvaluation


end Papers.arxiv_2112_01456

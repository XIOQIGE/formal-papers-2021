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
public import Papers.arxiv_2112_01456.CharacterEvaluation

/-!
# Murnaghan Stability of Reduced Kronecker Coefficients

Formalizes Murnaghan's stability theorem for reduced Kronecker coefficients from Section 1 of
Christopher Ryba, *Kronecker Comultiplication of Stable Characters and Restriction From $S_{mn}$
to $S_m \times S_n$* (`arXiv:2112.01456`):

- `reducedKroneckerCoeff`: $\tilde{k}_{\mu,\nu}^\lambda \in \mathbb{Z}$, the structure constants of
  $\tilde{s}_\mu \tilde{s}_\nu = \sum_\lambda \tilde{k}_{\mu,\nu}^\lambda \tilde{s}_\lambda$.
- `stableCharSymm_mul_stableCharSymm_eq_sum`: expansion of $\tilde{s}_\mu \tilde{s}_\nu$ in the
  irreducible character basis over $\mathbb{Z}$ and arbitrary commutative rings $R$.
- `reducedKroneckerCoeff_eq_spechtKroneckerCoeff`:
  $\tilde{k}_{\mu,\nu}^\lambda = k_{\mu[n],\nu[n]}^{\lambda[n]}$ for all $n \ge 2(|\mu| + |\nu|)$.

## Source correspondence

- Section 1 (`kron_comult.tex`, lines 58–66): `reducedKroneckerCoeff`,
  `stableCharSymm_mul_stableCharSymm_eq_sum`, `reducedKroneckerCoeff_eq_spechtKroneckerCoeff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_01456

open DirectSum Finset MvPolynomial TauCeti TauCeti.SymmetricFunction
open YoungDiagram (ofPartition card_ofPartition)

private noncomputable abbrev sfOf {R : Type*} [CommSemiring R] (k : ℕ)
    (u : stableSymmetricSubmodule R k) : SymmetricFunction R := DirectSum.of _ k u

private theorem of_mul_of_stableSymmetric {R : Type*} [CommSemiring R] {a b : ℕ}
    (u : stableSymmetricSubmodule R a) (v : stableSymmetricSubmodule R b) :
    (sfOf a u * sfOf b v : SymmetricFunction R) = sfOf (a + b) (stableSymmetricMul R a b u v) :=
  SymmetricFunction.ext_specialization fun d ↦ by
    rw [map_mul, specialization_of, specialization_of, specialization_of,
      coe_stableSymmetricProj_stableSymmetricMul]

private theorem directSum_eq_sum_range_of_lt {R : Type*} [CommSemiring R]
    (f : SymmetricFunction R) (M : ℕ) (hf : ∀ k, M < k → f k = 0) :
    f = ∑ m ∈ Finset.range (M + 1), sfOf m (f m) := by
  classical refine DirectSum.ext fun k ↦ ?_; rw [DirectSum.sum_apply]; by_cases hk : k ≤ M
  · symm; rw [Finset.sum_eq_single
      (f := fun m ↦ (DirectSum.of (fun j ↦ stableSymmetricSubmodule R j) m (f m)) k) k
      (fun m _ hmk ↦ DirectSum.of_eq_of_ne _ _ _ hmk.symm)
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot), DirectSum.of_eq_same]
  · rw [hf k (not_le.mp hk)]; exact (Finset.sum_eq_zero fun m hm ↦ DirectSum.of_eq_of_ne _ _ _
      (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); omega)).symm

/-! ### 4. Murnaghan stability of reduced Kronecker coefficients -/

section MurnaghanStability

/-- **Reduced Kronecker coefficient** $\tilde{k}_{\mu,\nu}^\lambda \in \mathbb{Z}$
(`kron_comult.tex` line 58), defined as the integer coefficient of $\tilde{s}_\lambda$ in the
product $\tilde{s}_\mu \tilde{s}_\nu$ in $\Lambda_{\mathbb{Z}}$. -/
@[expose] noncomputable def reducedKroneckerCoeff {a b d : ℕ}
    (mu : a.Partition) (nu : b.Partition) (lam : d.Partition) : ℤ :=
  (stableCharSymmBasis ℤ).repr (stableCharSymm ℤ mu * stableCharSymm ℤ nu) ⟨d, lam⟩

/-- Definitional expansion of `reducedKroneckerCoeff`. -/
theorem reducedKroneckerCoeff_def {a b d : ℕ}
    (mu : a.Partition) (nu : b.Partition) (lam : d.Partition) :
    reducedKroneckerCoeff mu nu lam =
      (stableCharSymmBasis ℤ).repr (stableCharSymm ℤ mu * stableCharSymm ℤ nu) ⟨d, lam⟩ := rfl

private theorem stableCharSymm_mul_stableCharSymm_eq_sum_int {a b : ℕ}
    (mu : a.Partition) (nu : b.Partition) :
    stableCharSymm ℤ mu * stableCharSymm ℤ nu =
      ∑ d ∈ Finset.range (a + b + 1), ∑ lam : d.Partition,
        reducedKroneckerCoeff mu nu lam • stableCharSymm ℤ lam := by
  have hdeg : ∀ k, a + b < k → (stableCharSymm ℤ mu * stableCharSymm ℤ nu) k = 0 := fun k hk ↦ by
    rw [directSum_eq_sum_range_of_lt (stableCharSymm ℤ mu) a
        (fun m hm ↦ stableCharSymm_apply_eq_zero_of_lt mu hm),
      directSum_eq_sum_range_of_lt (stableCharSymm ℤ nu) b
        (fun m hm ↦ stableCharSymm_apply_eq_zero_of_lt nu hm), Finset.sum_mul]
    simp_rw [Finset.mul_sum]; rw [DirectSum.sum_apply]
    refine Finset.sum_eq_zero fun i hi ↦ ?_; rw [DirectSum.sum_apply]
    refine Finset.sum_eq_zero fun j hj ↦ ?_; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [of_mul_of_stableSymmetric (R := ℤ), DirectSum.of_eq_of_ne _ _ _ (by omega)]
  obtain ⟨c, hc⟩ := exists_repr_stableCharSymm_of_le (R := ℤ) hdeg
  conv_lhs => rw [hc]
  refine Finset.sum_congr rfl fun d hd ↦ Finset.sum_congr rfl fun lam _ ↦ ?_; congr 1
  rw [reducedKroneckerCoeff_def]
  conv_rhs => rw [hc]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single d]
  · rw [Finset.sum_eq_single lam]
    · rw [show stableCharSymm ℤ lam = stableCharSymmBasis ℤ ⟨d, lam⟩ from
        (stableCharSymmBasis_apply (R := ℤ) ⟨d, lam⟩).symm,
        Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
    · intro kap _ hne; rw [show stableCharSymm ℤ kap = stableCharSymmBasis ℤ ⟨d, kap⟩ from
        (stableCharSymmBasis_apply (R := ℤ) ⟨d, kap⟩).symm,
        Module.Basis.repr_self, Finsupp.single_eq_of_ne (by simp [hne.symm]), mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ lam) hnot
  · intro d' _ hd'; refine Finset.sum_eq_zero fun kap _ ↦ ?_
    rw [show stableCharSymm ℤ kap = stableCharSymmBasis ℤ ⟨d', kap⟩ from
      (stableCharSymmBasis_apply (R := ℤ) ⟨d', kap⟩).symm,
      Module.Basis.repr_self, Finsupp.single_eq_of_ne (by simp [hd'.symm]), mul_zero]
  · intro hnot; exact absurd hd hnot

/-- **Expansion of $\tilde{s}_\mu \tilde{s}_\nu$ in the irreducible character basis**
(`kron_comult.tex` line 58): over $\mathbb{Z}$ and every commutative ring $R$, for $\mu \vdash a$
and $\nu \vdash b$, $\tilde{s}_\mu \tilde{s}_\nu =
\sum_{d \le a + b} \sum_{\lambda \vdash d} \tilde{k}_{\mu,\nu}^\lambda \tilde{s}_\lambda$. -/
theorem stableCharSymm_mul_stableCharSymm_eq_sum {R : Type*} [CommRing R] {a b : ℕ}
    (mu : a.Partition) (nu : b.Partition) :
    stableCharSymm R mu * stableCharSymm R nu =
      ∑ d ∈ Finset.range (a + b + 1), ∑ lam : d.Partition,
        reducedKroneckerCoeff mu nu lam • stableCharSymm R lam := by
  have h := congrArg (symBaseChange (Int.castRingHom R))
    (stableCharSymm_mul_stableCharSymm_eq_sum_int mu nu)
  simpa only [map_mul, symBaseChange_stableCharSymm, map_sum, map_zsmul] using h

/-- **Murnaghan's stability theorem for reduced Kronecker coefficients** (`kron_comult.tex` lines
58–66): for $\mu \vdash a$, $\nu \vdash b$, $\lambda \vdash d$ with $d \le a + b$ and
$n \ge 2(a + b)$, the reduced Kronecker coefficient $\tilde{k}_{\mu,\nu}^\lambda$ equals the
ordinary Kronecker coefficient $k_{\mu[n], \nu[n]}^{\lambda[n]}$ of $S_n$. -/
theorem reducedKroneckerCoeff_eq_spechtKroneckerCoeff {a b d n : ℕ}
    (mu : a.Partition) (nu : b.Partition) (lam : d.Partition)
    (hn : 2 * (a + b) ≤ n) (hd : d ≤ a + b)
    (hmu : CanPrependRow (ofPartition mu) n :=
      canPrependRow_of_two_mul_le (by rw [card_ofPartition]; omega))
    (hnu : CanPrependRow (ofPartition nu) n :=
      canPrependRow_of_two_mul_le (by rw [card_ofPartition]; omega))
    (hlam : CanPrependRow (ofPartition lam) n :=
      canPrependRow_of_two_mul_le (by rw [card_ofPartition]; omega)) :
    reducedKroneckerCoeff mu nu lam =
      (spechtKroneckerCoeff (prependRowPartition (ofPartition mu) n hmu)
        (prependRowPartition (ofPartition nu) n hnu)
        (prependRowPartition (ofPartition lam) n hlam) : ℤ) := by
  let mu_n := prependRowPartition (ofPartition mu) n hmu
  let nu_n := prependRowPartition (ofPartition nu) n hnu
  let lam_n := prependRowPartition (ofPartition lam) n hlam
  let prep {r : ℕ} (kap : r.Partition) (hr : r ≤ a + b) : n.Partition :=
    prependRowPartition (ofPartition kap) n
      (canPrependRow_of_two_mul_le (by rw [card_ofPartition]; omega))
  have hchar_eq : ∀ g : Equiv.Perm (Fin n),
      (∑ τ : n.Partition, (spechtKroneckerCoeff mu_n nu_n τ : ℂ) * (spechtChar τ g : ℂ)) =
      ∑ r ∈ (Finset.range (a + b + 1)).attach, ∑ kap : r.1.Partition,
        (reducedKroneckerCoeff mu nu kap : ℂ) *
          (spechtChar (prep kap (Nat.lt_succ_iff.mp (Finset.mem_range.mp r.2))) g : ℂ) := by
    intro g
    have hmul_eval := congrArg (evalMultiset (permEigenvalues g))
      (stableCharSymm_mul_stableCharSymm_eq_sum (R := ℂ) mu nu)
    rw [map_mul, evalMultiset_permEigenvalues_stableCharSymm mu (by omega) g hmu,
      evalMultiset_permEigenvalues_stableCharSymm nu (by omega) g hnu, ← Int.cast_mul,
      spechtChar_mul_spechtChar_eq_sum_spechtKroneckerCoeff mu_n nu_n g] at hmul_eval
    push_cast at hmul_eval
    rw [hmul_eval, map_sum, ← Finset.sum_attach (Finset.range (a + b + 1))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr' : r.1 ≤ a + b := Nat.lt_succ_iff.mp (Finset.mem_range.mp r.2)
    rw [map_sum]; refine Finset.sum_congr rfl fun kap _ ↦ ?_
    rw [map_zsmul, zsmul_eq_mul, evalMultiset_permEigenvalues_stableCharSymm kap (by omega) g]
  refine Int.cast_injective (α := ℂ) ?_
  refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne') ?_
  let rep (ρ : n.Partition) : Equiv.Perm (Fin n) :=
    Classical.choose (ConjClasses.exists_rep (partitionEquivConjClasses n ρ))
  have hrep : ∀ ρ : n.Partition, ConjClasses.mk (rep ρ) = partitionEquivConjClasses n ρ :=
    fun ρ ↦ Classical.choose_spec (ConjClasses.exists_rep (partitionEquivConjClasses n ρ))
  let wt (ρ : n.Partition) : ℂ :=
    ((n.factorial / zPart ρ : ℕ) : ℂ) * (spechtChar lam_n (rep ρ) : ℂ)
  have horth : ∀ τ : n.Partition, (∑ ρ : n.Partition, wt ρ * (spechtChar τ (rep ρ) : ℂ)) =
      if τ = lam_n then ((n.factorial : ℕ) : ℂ) else 0 := fun τ ↦ by
    have hrow := congrArg (Int.cast : ℤ → ℂ) (symmetricCharacterTable_row_orthogonality lam_n τ)
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_zero] at hrow
    have hsum : (∑ ρ : n.Partition, wt ρ * (spechtChar τ (rep ρ) : ℂ)) =
        ∑ ν : n.Partition, ((n.factorial / zPart ν : ℕ) : ℂ) *
          (symmetricCharacterTable n lam_n ν : ℂ) * (symmetricCharacterTable n τ ν : ℂ) :=
      Finset.sum_congr rfl fun ρ _ ↦ by
        rw [symmetricCharacterTable_apply, symmetricCharacterTable_apply,
          spechtCharValue_eq_spechtChar lam_n ρ (hrep ρ),
          spechtCharValue_eq_spechtChar τ ρ (hrep ρ)]
    rw [hsum, hrow]; by_cases h : τ = lam_n
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  have hpull : ∀ (τ : n.Partition) (c : ℂ),
      (∑ ρ : n.Partition, wt ρ * (c * (spechtChar τ (rep ρ) : ℂ))) =
        c * if τ = lam_n then ((n.factorial : ℕ) : ℂ) else 0 := fun τ c ↦ by
    rw [← horth τ, Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ ↦ by ring
  have hlhs : (∑ ρ : n.Partition, wt ρ *
      ∑ τ : n.Partition, (spechtKroneckerCoeff mu_n nu_n τ : ℂ) * (spechtChar τ (rep ρ) : ℂ)) =
      ((n.factorial : ℕ) : ℂ) * (spechtKroneckerCoeff mu_n nu_n lam_n : ℂ) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, Finset.sum_congr rfl (fun τ _ ↦ hpull τ _),
      Finset.sum_eq_single lam_n]
    · rw [ite_eq_left rfl, mul_comm]
    · intro τ _ hne; rw [ite_eq_right hne, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ lam_n) hnot
  have hrhs : (∑ ρ : n.Partition, wt ρ *
      ∑ r ∈ (Finset.range (a + b + 1)).attach, ∑ kap : r.1.Partition,
        (reducedKroneckerCoeff mu nu kap : ℂ) *
          (spechtChar (prep kap (Nat.lt_succ_iff.mp (Finset.mem_range.mp r.2))) (rep ρ) : ℂ)) =
      ((n.factorial : ℕ) : ℂ) * (reducedKroneckerCoeff mu nu lam : ℂ) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    let d0 : {x // x ∈ Finset.range (a + b + 1)} :=
      ⟨d, Finset.mem_range.mpr (Nat.lt_succ_of_le hd)⟩
    rw [Finset.sum_eq_single d0]
    · rw [Finset.sum_comm, Finset.sum_eq_single lam]
      · rw [hpull (prep lam hd) _, ite_eq_left (YoungDiagram.ofPartition_injective (by
            simp only [prep, lam_n, ofPartition_prependRowPartition])), mul_comm]
      · intro kap _ hne; have hkap_ne : prep kap hd ≠ lam_n := fun heq ↦ by
          apply hne; apply YoungDiagram.ofPartition_injective
          have hdiag := congrArg ofPartition heq
          rw [ofPartition_prependRowPartition, ofPartition_prependRowPartition] at hdiag
          exact prependRow_injective hdiag
        rw [hpull (prep kap hd) _, ite_eq_right hkap_ne, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ lam) hnot
    · intro r _ hdr; have hr' : r.1 ≤ a + b := Nat.lt_succ_iff.mp (Finset.mem_range.mp r.2)
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun kap _ ↦ ?_
      have hkap_ne : prep kap hr' ≠ lam_n := fun heq ↦ by
        apply hdr; exact Subtype.ext <| by
          have hdiag := congrArg ofPartition heq
          rw [ofPartition_prependRowPartition, ofPartition_prependRowPartition] at hdiag
          have hcard := congrArg YoungDiagram.card (prependRow_injective hdiag)
          rw [card_ofPartition, card_ofPartition] at hcard; exact hcard
      rw [hpull (prep kap hr') _, ite_eq_right hkap_ne, mul_zero]
    · intro hnot; exact absurd (Finset.mem_attach _ d0) hnot
  have hsum_eq : (∑ ρ : n.Partition, wt ρ *
      ∑ τ : n.Partition, (spechtKroneckerCoeff mu_n nu_n τ : ℂ) * (spechtChar τ (rep ρ) : ℂ)) =
      ∑ ρ : n.Partition, wt ρ * ∑ r ∈ (Finset.range (a + b + 1)).attach, ∑ kap : r.1.Partition,
        (reducedKroneckerCoeff mu nu kap : ℂ) * (spechtChar (prep kap
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp r.2))) (rep ρ) : ℂ) :=
    Finset.sum_congr rfl fun ρ _ ↦ by rw [hchar_eq]
  dsimp only [mu_n, nu_n, lam_n] at hlhs
  rw [← hrhs, ← hsum_eq, hlhs]; simp

/-- Vanishing of $\tilde{k}_{\mu,\nu}^\lambda$ when $|\lambda| > |\mu| + |\nu|$. -/
theorem reducedKroneckerCoeff_eq_zero_of_lt {a b d : ℕ}
    (mu : a.Partition) (nu : b.Partition) (lam : d.Partition) (hd : a + b < d) :
    reducedKroneckerCoeff mu nu lam = 0 := by
  classical
  have h1 := congrArg (fun f : SymmetricFunction ℤ ↦
    (stableCharSymmBasis ℤ).repr f ⟨d, lam⟩)
    (stableCharSymm_mul_stableCharSymm_eq_sum (R := ℤ) mu nu)
  simp only [map_sum, Finsupp.finsetSum_apply] at h1
  rw [reducedKroneckerCoeff_def, h1]
  refine Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun kap _ ↦ ?_
  have hr_le : r ≤ a + b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [show stableCharSymm ℤ kap = stableCharSymmBasis ℤ ⟨r, kap⟩ from
    (stableCharSymmBasis_apply (R := ℤ) ⟨r, kap⟩).symm,
    map_zsmul, Finsupp.smul_apply, Module.Basis.repr_self,
    Finsupp.single_eq_of_ne (by simp; omega), smul_zero]

/-- **Unconditional Murnaghan stability for all $\lambda \vdash d$**: for $n \ge 2(a + b)$ and
$n \ge 2d$, $\tilde{k}_{\mu,\nu}^\lambda = k_{\mu[n], \nu[n]}^{\lambda[n]}$, including when
$d > a + b$ (where both sides vanish). -/
theorem reducedKroneckerCoeff_eq_spechtKroneckerCoeff_of_two_mul_le {a b d n : ℕ}
    (mu : a.Partition) (nu : b.Partition) (lam : d.Partition)
    (hn1 : 2 * (a + b) ≤ n) (hn2 : 2 * d ≤ n)
    (hmu : CanPrependRow (ofPartition mu) n :=
      canPrependRow_of_two_mul_le (by rw [card_ofPartition]; omega))
    (hnu : CanPrependRow (ofPartition nu) n :=
      canPrependRow_of_two_mul_le (by rw [card_ofPartition]; omega))
    (hlam : CanPrependRow (ofPartition lam) n :=
      canPrependRow_of_two_mul_le (by rw [card_ofPartition]; omega)) :
    reducedKroneckerCoeff mu nu lam =
      (spechtKroneckerCoeff (prependRowPartition (ofPartition mu) n hmu)
        (prependRowPartition (ofPartition nu) n hnu)
        (prependRowPartition (ofPartition lam) n hlam) : ℤ) := by
  by_cases hd : d ≤ a + b
  · exact reducedKroneckerCoeff_eq_spechtKroneckerCoeff mu nu lam hn1 hd hmu hnu hlam
  · have hd_gt : a + b < d := not_le.mp hd
    rw [reducedKroneckerCoeff_eq_zero_of_lt mu nu lam hd_gt]
    let mu_n := prependRowPartition (ofPartition mu) n hmu
    let nu_n := prependRowPartition (ofPartition nu) n hnu
    let lam_n := prependRowPartition (ofPartition lam) n hlam
    let prep {r : ℕ} (kap : r.Partition) (hr : r ≤ a + b) : n.Partition :=
      prependRowPartition (ofPartition kap) n
        (canPrependRow_of_two_mul_le (by rw [card_ofPartition]; omega))
    have hchar_eq : ∀ g : Equiv.Perm (Fin n),
        (∑ τ : n.Partition, (spechtKroneckerCoeff mu_n nu_n τ : ℂ) * (spechtChar τ g : ℂ)) =
        ∑ r ∈ (Finset.range (a + b + 1)).attach, ∑ kap : r.1.Partition,
          (reducedKroneckerCoeff mu nu kap : ℂ) *
            (spechtChar (prep kap (Nat.lt_succ_iff.mp (Finset.mem_range.mp r.2))) g : ℂ) := by
      intro g
      have hmul_eval := congrArg (evalMultiset (permEigenvalues g))
        (stableCharSymm_mul_stableCharSymm_eq_sum (R := ℂ) mu nu)
      rw [map_mul, evalMultiset_permEigenvalues_stableCharSymm mu (by omega) g hmu,
        evalMultiset_permEigenvalues_stableCharSymm nu (by omega) g hnu, ← Int.cast_mul,
        spechtChar_mul_spechtChar_eq_sum_spechtKroneckerCoeff mu_n nu_n g] at hmul_eval
      push_cast at hmul_eval
      rw [hmul_eval, map_sum, ← Finset.sum_attach (Finset.range (a + b + 1))]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hr' : r.1 ≤ a + b := Nat.lt_succ_iff.mp (Finset.mem_range.mp r.2)
      rw [map_sum]; refine Finset.sum_congr rfl fun kap _ ↦ ?_
      rw [map_zsmul, zsmul_eq_mul, evalMultiset_permEigenvalues_stableCharSymm kap (by omega) g]
    symm; norm_cast
    refine Nat.cast_injective (R := ℂ) ?_
    refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne') ?_
    let rep (ρ : n.Partition) : Equiv.Perm (Fin n) :=
      Classical.choose (ConjClasses.exists_rep (partitionEquivConjClasses n ρ))
    have hrep : ∀ ρ : n.Partition, ConjClasses.mk (rep ρ) = partitionEquivConjClasses n ρ :=
      fun ρ ↦ Classical.choose_spec (ConjClasses.exists_rep (partitionEquivConjClasses n ρ))
    let wt (ρ : n.Partition) : ℂ :=
      ((n.factorial / zPart ρ : ℕ) : ℂ) * (spechtChar lam_n (rep ρ) : ℂ)
    have horth : ∀ τ : n.Partition, (∑ ρ : n.Partition, wt ρ * (spechtChar τ (rep ρ) : ℂ)) =
        if τ = lam_n then ((n.factorial : ℕ) : ℂ) else 0 := fun τ ↦ by
      have hrow := congrArg (Int.cast : ℤ → ℂ) (symmetricCharacterTable_row_orthogonality lam_n τ)
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_zero] at hrow
      have hsum : (∑ ρ : n.Partition, wt ρ * (spechtChar τ (rep ρ) : ℂ)) =
          ∑ ν : n.Partition, ((n.factorial / zPart ν : ℕ) : ℂ) *
            (symmetricCharacterTable n lam_n ν : ℂ) * (symmetricCharacterTable n τ ν : ℂ) :=
        Finset.sum_congr rfl fun ρ _ ↦ by
          rw [symmetricCharacterTable_apply, symmetricCharacterTable_apply,
            spechtCharValue_eq_spechtChar lam_n ρ (hrep ρ),
            spechtCharValue_eq_spechtChar τ ρ (hrep ρ)]
      rw [hsum, hrow]; by_cases h : τ = lam_n
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    have hpull : ∀ (τ : n.Partition) (c : ℂ),
        (∑ ρ : n.Partition, wt ρ * (c * (spechtChar τ (rep ρ) : ℂ))) =
          c * if τ = lam_n then ((n.factorial : ℕ) : ℂ) else 0 := fun τ c ↦ by
      rw [← horth τ, Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ ↦ by ring
    have hlhs : (∑ ρ : n.Partition, wt ρ *
        ∑ τ : n.Partition, (spechtKroneckerCoeff mu_n nu_n τ : ℂ) * (spechtChar τ (rep ρ) : ℂ)) =
        ((n.factorial : ℕ) : ℂ) * (spechtKroneckerCoeff mu_n nu_n lam_n : ℂ) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, Finset.sum_congr rfl (fun τ _ ↦ hpull τ _),
        Finset.sum_eq_single lam_n]
      · rw [ite_eq_left rfl, mul_comm]
      · intro τ _ hne; rw [ite_eq_right hne, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ lam_n) hnot
    have hrhs : (∑ ρ : n.Partition, wt ρ *
        ∑ r ∈ (Finset.range (a + b + 1)).attach, ∑ kap : r.1.Partition,
          (reducedKroneckerCoeff mu nu kap : ℂ) *
            (spechtChar (prep kap (Nat.lt_succ_iff.mp (Finset.mem_range.mp r.2)))
              (rep ρ) : ℂ)) = 0 := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hr' : r.1 ≤ a + b := Nat.lt_succ_iff.mp (Finset.mem_range.mp r.2)
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun kap _ ↦ ?_
      have hkap_ne : prep kap hr' ≠ lam_n := fun heq ↦ by
        have hdiag := congrArg ofPartition heq
        rw [ofPartition_prependRowPartition, ofPartition_prependRowPartition] at hdiag
        have hcard := congrArg YoungDiagram.card (prependRow_injective hdiag)
        rw [card_ofPartition, card_ofPartition] at hcard; omega
      rw [hpull (prep kap hr') _, ite_eq_right hkap_ne, mul_zero]
    have hsum_eq : (∑ ρ : n.Partition, wt ρ *
        ∑ τ : n.Partition, (spechtKroneckerCoeff mu_n nu_n τ : ℂ) * (spechtChar τ (rep ρ) : ℂ)) =
        ∑ ρ : n.Partition, wt ρ * ∑ r ∈ (Finset.range (a + b + 1)).attach, ∑ kap : r.1.Partition,
          (reducedKroneckerCoeff mu nu kap : ℂ) * (spechtChar (prep kap
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp r.2))) (rep ρ) : ℂ) :=
      Finset.sum_congr rfl fun ρ _ ↦ by rw [hchar_eq]
    dsimp only [mu_n, nu_n, lam_n] at hlhs
    rw [Nat.cast_zero, ← hlhs, hsum_eq, hrhs, mul_zero]

end MurnaghanStability

end Papers.arxiv_2112_01456

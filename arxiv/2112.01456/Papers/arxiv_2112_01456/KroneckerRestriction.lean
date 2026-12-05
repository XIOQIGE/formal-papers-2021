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

public import PaperLib.GroupTheory.Sofic.Defs
public import PaperLib.RepresentationTheory.Symmetric.OuterInduction
public import PaperLib.RepresentationTheory.Tensor.External
public import Papers.arxiv_2112_01456.CharacterEvaluation

import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality

/-!
# Kronecker Comultiplication of Stable Characters and Restriction from $S_{mn}$ to $S_m \times S_n$

Formalization of Section 4 of Christopher Ryba, *Kronecker Comultiplication of Stable Characters
and Restriction From $S_{mn}$ to $S_m \times S_n$* (`arXiv:2112.01456`):

1. **Product permutation embedding $\varphi : S_m \times S_n \to S_{mn}$**:
   using `Equiv.Perm.finTensorHom m n`, `finTensorHom_injective` proves injectivity for $m, n > 0$,
   and `finTensor_basis_tmul` verifies the tensor-product action
   $(g_1, g_2) \cdot (e_i \otimes e_j) = e_{g_1(i)} \otimes e_{g_2(j)}$.
2. **Observation 4.1**:
   `permEigenvalues_finTensor` identifies the multiset of eigenvalues of $\varphi(g_1, g_2)$ with
   the multiset of pairwise products $\{\alpha_i \beta_j\}$.
3. **Theorem 4.2**:
   `kronComulCoeff` defines the integer structure constants $R_{\mu, \nu}^\lambda$ of
   $\Delta^*(\tilde{s}_\lambda) = \sum_{\mu, \nu} R_{\mu, \nu}^\lambda \tilde{s}_\mu \otimes
   \tilde{s}_\nu$ (`kroneckerComul_stableCharSymm_eq_sum`), and
   `kronComulCoeff_eq_finrank_hom_externalTensor_res` proves that for $m, n \ge 2|\lambda|$,
   $R_{\mu, \nu}^\lambda = \dim_{\mathbb{C}} \mathrm{Hom}_{S_m \times S_n}(S^{\mu[m]} \boxtimes
   S^{\nu[n]}, \mathrm{Res}_{S_m \times S_n}^{S_{mn}}(S^{\lambda[mn]}))$.

## Main declarations

- `Papers.arxiv_2112_01456.finTensorHom_injective`,
  `Papers.arxiv_2112_01456.finTensor_basis_tmul`: properties of $\varphi : S_m \times S_n \to
  S_{mn}$.
- `Papers.arxiv_2112_01456.evalMultiset_permEigenvalues_finTensor`,
  `Papers.arxiv_2112_01456.permEigenvalues_finTensor` (Observation 4.1): eigenvalues of
  $\varphi(g_1, g_2)$ are products $\alpha_i \beta_j$.
- `Papers.arxiv_2112_01456.kronComulCoeff`,
  `Papers.arxiv_2112_01456.kroneckerComul_stableCharSymm_eq_sum`,
  `Papers.arxiv_2112_01456.kronComulCoeff_eq_finrank_hom_externalTensor_res` (Theorem 4.2),
  `Papers.arxiv_2112_01456.kronComulCoeff_nonneg`: structure constants $R_{\mu, \nu}^\lambda$ of
  $\Delta^*(\tilde{s}_\lambda)$ as restriction multiplicities from $S_{mn}$ to $S_m \times S_n$.

## Source correspondence

- Section 4 (`kron_comult.tex`, lines 413–417): `finTensorHom_injective`, `finTensor_basis_tmul`.
- Observation 4.1 (`kron_comult.tex`, lines 418–420):
  `evalMultiset_permEigenvalues_finTensor`, `permEigenvalues_finTensor`.
- Theorem 4.2 (`kron_comult.tex`, lines 423–442): `kronComulCoeff`,
  `kronComulCoeff_eq_zero_of_lt_left`, `kronComulCoeff_eq_zero_of_lt_right`,
  `kroneckerComul_stableCharSymm_eq_sum`, `kronComulCoeff_eq_finrank_hom_externalTensor_res`,
  `kronComulCoeff_nonneg`.

## Formalization Notes

- In `kron_comult.tex` line 426 (Theorem 4.2), the right-hand side is printed as
  $\sum_{\mu, \nu} R_{\mu, \nu}^\lambda \tilde{s}_\mu \otimes \tilde{s}_\mu$; from the paper's
  defining equation on line 70 and proof on line 438, the second tensor factor is $\tilde{s}_\nu$,
  formalized in `kroneckerComul_stableCharSymm_eq_sum`.
-/

public section

namespace Papers.arxiv_2112_01456

open CategoryTheory DirectSum Finset MvPolynomial TauCeti TauCeti.SymmetricFunction TensorProduct
open YoungDiagram (ofPartition card_ofPartition)

private noncomputable abbrev sSchur (R : Type*) [CommRing R] {k : ℕ}
    (ν : k.Partition) : SymmetricFunction R := DirectSum.of _ k (stableSchur R ν)

private theorem ringHom_map_sum {A B ι : Type*} [NonAssocSemiring A] [NonAssocSemiring B]
    (φ : A →+* B) (s : Finset ι) (f : ι → A) :
    φ (∑ i ∈ s, f i) = ∑ i ∈ s, φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, RingHom.map_add, ih]

private theorem linearEquiv_map_sum {R M N ι : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] (e : M ≃ₗ[R] N) (s : Finset ι) (f : ι → M) :
    e (∑ i ∈ s, f i) = ∑ i ∈ s, e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, LinearEquiv.map_add, ih]

private noncomputable def mapTen {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    SymmetricFunction R ⊗[R] SymmetricFunction R →+* SymmetricFunction S ⊗[S] SymmetricFunction S :=
  Algebra.TensorProduct.mapRingHom φ (symBaseChange φ) (symBaseChange φ)
    (RingHom.ext fun r ↦ symBaseChange_algebraMap φ r)
    (RingHom.ext fun r ↦ symBaseChange_algebraMap φ r)

private theorem symBaseChange_kroneckerComul_C {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (a : R) :
    mapTen φ (kroneckerComul R ((hsymmAlgEquiv R) (MvPolynomial.C a))) =
      kroneckerComul S (symBaseChange φ ((hsymmAlgEquiv R) (MvPolynomial.C a))) := by
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, AlgHom.commutes, symBaseChange_algebraMap,
    AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    Algebra.TensorProduct.one_def, Algebra.TensorProduct.one_def]
  have ha1 : a • ((1 : SymmetricFunction R) ⊗ₜ[R] (1 : SymmetricFunction R)) =
      (algebraMap R (SymmetricFunction R) a) ⊗ₜ[R] (1 : SymmetricFunction R) := by
    rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
  rw [ha1, mapTen, Algebra.TensorProduct.mapRingHom_tmul, symBaseChange_algebraMap, map_one,
    ← mul_one (algebraMap S (SymmetricFunction S) (φ a)),
    ← Algebra.smul_def, ← TensorProduct.smul_tmul']

private theorem symBaseChange_kroneckerComul_h {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (r : ℕ) :
    mapTen φ (kroneckerComul R (DirectSum.of _ (r + 1) (stableHsymm R (r + 1)))) =
      kroneckerComul S (DirectSum.of _ (r + 1) (stableHsymm S (r + 1))) := by
  rw [kroneckerComul_of_stableHsymm (R := R), kroneckerComul_of_stableHsymm (R := S),
    ringHom_map_sum (mapTen φ)]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [mapTen, Algebra.TensorProduct.mapRingHom_tmul, symBaseChange_of_stableSchur]

private theorem symBaseChange_kroneckerComul {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : SymmetricFunction R) :
    mapTen φ (kroneckerComul R f) =
      (kroneckerComul S (symBaseChange φ f) : SymmetricFunction S ⊗[S] SymmetricFunction S) := by
  obtain ⟨p, rfl⟩ := (hsymmAlgEquiv R).surjective f
  induction p using MvPolynomial.induction_on with
  | C a => exact symBaseChange_kroneckerComul_C φ a
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add (hsymmAlgEquiv R), map_add (kroneckerComul R), RingHom.map_add (mapTen φ),
      RingHom.map_add (symBaseChange φ), map_add (kroneckerComul S), hp₁, hp₂]
  | mul_X p r ih =>
    rw [map_mul, hsymmAlgEquiv_apply (R := R) (MvPolynomial.X r), hsymmAlgHom_X,
      map_mul (kroneckerComul R), RingHom.map_mul (mapTen φ),
      RingHom.map_mul (symBaseChange φ), symBaseChange_of_stableHsymm,
      map_mul (kroneckerComul S), ih, symBaseChange_kroneckerComul_h φ r]

/-! ### 1. Product permutation embedding $\varphi : S_m \times S_n \to S_{mn}$ -/

section ProductPermAction

/-- For $m, n > 0$, the product-action homomorphism
`Equiv.Perm.finTensorHom m n : S_m × S_n →* S_{mn}` is injective (`kron_comult.tex`, line 413). -/
theorem finTensorHom_injective {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Function.Injective (Equiv.Perm.finTensorHom m n) := by
  rintro ⟨g₁, g₂⟩ ⟨h₁, h₂⟩ heq
  have hi₀ : Fin m := ⟨0, hm⟩
  have hj₀ : Fin n := ⟨0, hn⟩
  refine Prod.ext (Equiv.ext fun i ↦ ?_) (Equiv.ext fun j ↦ ?_)
  · have h1 := congrArg (fun σ : Equiv.Perm (Fin (m * n)) ↦ σ (finProdFinEquiv (i, hj₀))) heq
    simp only [Equiv.Perm.finTensorHom_apply, Equiv.Perm.finTensor_apply_finProdFinEquiv] at h1
    exact (Prod.mk.inj (finProdFinEquiv.injective h1)).1
  · have h2 := congrArg (fun σ : Equiv.Perm (Fin (m * n)) ↦ σ (finProdFinEquiv (hi₀, j))) heq
    simp only [Equiv.Perm.finTensorHom_apply, Equiv.Perm.finTensor_apply_finProdFinEquiv] at h2
    exact (Prod.mk.inj (finProdFinEquiv.injective h2)).2

/-- On standard basis vectors $e_i \otimes e_j$ of $(\mathrm{Fin}\,m \to \mathbb{C}) \otimes
(\mathrm{Fin}\,n \to \mathbb{C})$, the linearized action of $(g_1, g_2) \in S_m \times S_n$
sends $e_i \otimes e_j$ to $e_{g_1(i)} \otimes e_{g_2(j)}$ (`kron_comult.tex`, line 415). -/
theorem finTensor_basis_tmul {m n : ℕ} (g₁ : Equiv.Perm (Fin m)) (g₂ : Equiv.Perm (Fin n))
    (i : Fin m) (j : Fin n) :
    TensorProduct.map (LinearMap.funLeft ℂ ℂ g₁.symm) (LinearMap.funLeft ℂ ℂ g₂.symm)
        ((Pi.single i (1 : ℂ)) ⊗ₜ[ℂ] (Pi.single j (1 : ℂ))) =
      (Pi.single (g₁ i) (1 : ℂ)) ⊗ₜ[ℂ] (Pi.single (g₂ j) (1 : ℂ)) := by
  rw [TensorProduct.map_tmul]
  congr 1 <;> ext x <;>
    simp only [LinearMap.funLeft_apply, Pi.single_apply, Equiv.symm_apply_eq]

end ProductPermAction

/-! ### 2. Observation 4.1: Eigenvalues of $\varphi(g_1, g_2)$ -/

section TensorProductEigenvalues

/-- Evaluating any symmetric function $f \in \Lambda_{\mathbb{C}}$ at the eigenvalues of
`Equiv.Perm.finTensor g₁ g₂` agrees with evaluating $f$ at the multiset of pairwise products
$\{\alpha_i \beta_j\}$ of eigenvalues of $g_1$ and $g_2$. -/
theorem evalMultiset_permEigenvalues_finTensor {m n : ℕ}
    (g₁ : Equiv.Perm (Fin m)) (g₂ : Equiv.Perm (Fin n)) (f : SymmetricFunction ℂ) :
    evalMultiset (permEigenvalues (Equiv.Perm.finTensor g₁ g₂)) f =
      evalMultiset (((permEigenvalues g₁).product (permEigenvalues g₂)).map fun p ↦ p.1 * p.2)
        f := by
  refine DFunLike.congr_fun (algHom_ext_psum
    (f := evalMultiset (permEigenvalues (Equiv.Perm.finTensor g₁ g₂)))
    (g := evalMultiset (((permEigenvalues g₁).product (permEigenvalues g₂)).map
      fun p ↦ p.1 * p.2)) fun k ↦ ?_) f
  rw [evalMultiset_permEigenvalues_stablePsum, evalMultiset_product_eq_kroneckerComul,
    kroneckerComul_of_stablePsum, Algebra.TensorProduct.productMap_apply_tmul,
    evalMultiset_permEigenvalues_stablePsum, evalMultiset_permEigenvalues_stablePsum,
    ← Nat.cast_mul]
  congr 1
  have hpow : (Equiv.Perm.finTensor g₁ g₂) ^ (k : ℕ) =
      Equiv.Perm.finTensor (g₁ ^ (k : ℕ)) (g₂ ^ (k : ℕ)) :=
    ((Equiv.Perm.finTensorHom m n).map_pow (g₁, g₂) (k : ℕ)).symm
  rw [← Fintype.card_prod]
  refine Fintype.card_congr
    { toFun := fun x ↦
        ⟨⟨(finProdFinEquiv.symm x.1).1, by
            have hx : Equiv.Perm.finTensor (g₁ ^ (k : ℕ)) (g₂ ^ (k : ℕ)) x.1 = x.1 :=
              hpow ▸ x.2
            rw [← finProdFinEquiv.apply_symm_apply x.1,
              Equiv.Perm.finTensor_apply_finProdFinEquiv] at hx
            exact (Prod.mk.inj (finProdFinEquiv.injective hx)).1⟩,
          ⟨(finProdFinEquiv.symm x.1).2, by
            have hx : Equiv.Perm.finTensor (g₁ ^ (k : ℕ)) (g₂ ^ (k : ℕ)) x.1 = x.1 :=
              hpow ▸ x.2
            rw [← finProdFinEquiv.apply_symm_apply x.1,
              Equiv.Perm.finTensor_apply_finProdFinEquiv] at hx
            exact (Prod.mk.inj (finProdFinEquiv.injective hx)).2⟩⟩
      invFun := fun p ↦ ⟨finProdFinEquiv (p.1.1, p.2.1), by
        rw [hpow, Equiv.Perm.finTensor_apply_finProdFinEquiv, p.1.2, p.2.2]⟩
      left_inv := fun x ↦ Subtype.ext (finProdFinEquiv.apply_symm_apply x.1)
      right_inv := fun p ↦ Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp)) }

/-- **Observation 4.1** (`kron_comult.tex` line
418): for $g_1 \in S_m$ with eigenvalues $\alpha_i$ and $g_2 \in S_n$ with eigenvalues $\beta_j$,
the multiset of eigenvalues of $\varphi(g_1, g_2) \in S_{mn}$ equals the multiset of pairwise
products $\{\alpha_i \beta_j\}$. -/
theorem permEigenvalues_finTensor {m n : ℕ}
    (g₁ : Equiv.Perm (Fin m)) (g₂ : Equiv.Perm (Fin n)) :
    permEigenvalues (Equiv.Perm.finTensor g₁ g₂) =
      ((permEigenvalues g₁).product (permEigenvalues g₂)).map fun p ↦ p.1 * p.2 := by
  let M₁ := permEigenvalues (Equiv.Perm.finTensor g₁ g₂)
  let M₂ := ((permEigenvalues g₁).product (permEigenvalues g₂)).map fun p ↦ p.1 * p.2
  have hcard : M₁.card = M₂.card := by
    dsimp only [M₁, M₂]
    rw [card_permEigenvalues, Multiset.card_map]
    change m * n = ((permEigenvalues g₁) ×ˢ (permEigenvalues g₂)).card
    rw [Multiset.card_product, card_permEigenvalues, card_permEigenvalues]
  have hesymm : ∀ r : ℕ, M₁.esymm r = M₂.esymm r := fun r ↦ by
    cases r with
    | zero => simp
    | succ k =>
      rw [← evalMultiset_of_stableEsymm (R := ℂ), ← evalMultiset_of_stableEsymm (R := ℂ)]
      exact evalMultiset_permEigenvalues_finTensor g₁ g₂ _
  have hpoly : (M₁.map fun a : ℂ ↦ Polynomial.X - Polynomial.C a).prod =
      (M₂.map fun a : ℂ ↦ Polynomial.X - Polynomial.C a).prod := by
    have h1 := Multiset.prod_X_sub_X_eq_sum_esymm M₁
    have h2 := Multiset.prod_X_sub_X_eq_sum_esymm M₂
    simp only [hcard] at h1
    rw [h1, h2]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hesymm i]
  have hroots := congrArg Polynomial.roots hpoly
  rw [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at hroots
  exact hroots

end TensorProductEigenvalues

/-! ### 3. Theorem 4.2: Kronecker comultiplication structure constants $R_{\mu, \nu}^\lambda$ -/

section RestrictionCoefficientTheorem

/-- Structure constant $R_{\mu, \nu}^\lambda \in \mathbb{Z}$ of the Kronecker comultiplication
in the irreducible character basis over $\mathbb{Z}$:
$\Delta^*(\tilde{s}_\lambda) = \sum_{\mu, \nu} R_{\mu, \nu}^\lambda \tilde{s}_\mu \otimes
\tilde{s}_\nu$ (`kron_comult.tex`, lines 70, 424 & 426). -/
@[expose] noncomputable def kronComulCoeff {d a b : ℕ}
    (lam : d.Partition) (mu : a.Partition) (nu : b.Partition) : ℤ :=
  (((stableCharSymmBasis ℤ).tensorProduct (stableCharSymmBasis ℤ)).repr
    (kroneckerComul ℤ (stableCharSymm ℤ lam))) (⟨a, mu⟩, ⟨b, nu⟩)

/-- Definitional expansion of `kronComulCoeff`. -/
theorem kronComulCoeff_def {d a b : ℕ}
    (lam : d.Partition) (mu : a.Partition) (nu : b.Partition) :
    kronComulCoeff lam mu nu =
      (((stableCharSymmBasis ℤ).tensorProduct (stableCharSymmBasis ℤ)).repr
        (kroneckerComul ℤ (stableCharSymm ℤ lam))) (⟨a, mu⟩, ⟨b, nu⟩) := (rfl)

private theorem tensor_stableCharSymm_repr_self {a b : ℕ}
    (mu : a.Partition) (nu : b.Partition) :
    (((stableCharSymmBasis ℤ).tensorProduct (stableCharSymmBasis ℤ)).repr
      (stableCharSymm ℤ mu ⊗ₜ[ℤ] stableCharSymm ℤ nu)) (⟨a, mu⟩, ⟨b, nu⟩) = 1 := by
  have hbasis : stableCharSymm ℤ mu ⊗ₜ[ℤ] stableCharSymm ℤ nu =
      ((stableCharSymmBasis ℤ).tensorProduct (stableCharSymmBasis ℤ)) (⟨a, mu⟩, ⟨b, nu⟩) := by
    rw [Module.Basis.tensorProduct_apply, stableCharSymmBasis_apply, stableCharSymmBasis_apply]
  rw [hbasis, Module.Basis.repr_self, Finsupp.single_eq_same]

private theorem tensor_stableCharSymm_repr_of_ne {a b a' b' : ℕ}
    (mu' : a'.Partition) (nu' : b'.Partition) (mu : a.Partition) (nu : b.Partition)
    (hne : ((⟨a', mu'⟩, ⟨b', nu'⟩) : (Σ k : ℕ, k.Partition) × (Σ k : ℕ, k.Partition)) ≠
      (⟨a, mu⟩, ⟨b, nu⟩)) :
    (((stableCharSymmBasis ℤ).tensorProduct (stableCharSymmBasis ℤ)).repr
      (stableCharSymm ℤ mu' ⊗ₜ[ℤ] stableCharSymm ℤ nu')) (⟨a, mu⟩, ⟨b, nu⟩) = 0 := by
  have hbasis : stableCharSymm ℤ mu' ⊗ₜ[ℤ] stableCharSymm ℤ nu' =
      ((stableCharSymmBasis ℤ).tensorProduct (stableCharSymmBasis ℤ))
        (⟨a', mu'⟩, ⟨b', nu'⟩) := by
    rw [Module.Basis.tensorProduct_apply, stableCharSymmBasis_apply, stableCharSymmBasis_apply]
  rw [hbasis, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm]

private theorem stableSchur_eq_sum_stableCharSymm_int {m : ℕ} (α : m.Partition) :
    sSchur ℤ α = ∑ r ∈ Finset.range (m + 1), ∑ kap : r.Partition,
      ((stableCharSymmBasis ℤ).repr (sSchur ℤ α) ⟨r, kap⟩) • stableCharSymm ℤ kap := by
  classical
  obtain ⟨c, hc⟩ := exists_repr_stableCharSymm_of_le (R := ℤ) (f := sSchur ℤ α) (D := m)
    fun k hk ↦ DirectSum.of_eq_of_ne _ _ _ hk.ne'
  conv_lhs => rw [hc]
  refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun kap _ ↦ ?_; congr 1
  conv_rhs => rw [hc]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single kap]
    · rw [show stableCharSymm ℤ kap = stableCharSymmBasis ℤ ⟨r, kap⟩ from
        (stableCharSymmBasis_apply (R := ℤ) ⟨r, kap⟩).symm,
        Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
    · intro kap' _ hne; rw [show stableCharSymm ℤ kap' = stableCharSymmBasis ℤ ⟨r, kap'⟩ from
        (stableCharSymmBasis_apply (R := ℤ) ⟨r, kap'⟩).symm,
        Module.Basis.repr_self, Finsupp.single_eq_of_ne (by simp [hne.symm]), mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ kap) hnot
  · intro r' _ hr'; refine Finset.sum_eq_zero fun kap' _ ↦ ?_
    rw [show stableCharSymm ℤ kap' = stableCharSymmBasis ℤ ⟨r', kap'⟩ from
      (stableCharSymmBasis_apply (R := ℤ) ⟨r', kap'⟩).symm,
      Module.Basis.repr_self, Finsupp.single_eq_of_ne (by simp [hr'.symm]), mul_zero]
  · intro hnot; exact absurd hr hnot

private theorem bi_basis_eq_sum_of_mem_span {d : ℕ}
    {w : SymmetricFunction ℤ ⊗[ℤ] SymmetricFunction ℤ}
    (hmem : w ∈ Submodule.span ℤ {v | ∃ (a b : ℕ) (mu : a.Partition) (nu : b.Partition),
      a ≤ d ∧ b ≤ d ∧ v = stableCharSymm ℤ mu ⊗ₜ[ℤ] stableCharSymm ℤ nu}) :
    w = ∑ a ∈ Finset.range (d + 1), ∑ b ∈ Finset.range (d + 1),
      ∑ mu : a.Partition, ∑ nu : b.Partition,
        (((stableCharSymmBasis ℤ).tensorProduct (stableCharSymmBasis ℤ)).repr w
          (⟨a, mu⟩, ⟨b, nu⟩)) • (stableCharSymm ℤ mu ⊗ₜ[ℤ] stableCharSymm ℤ nu) := by
  classical
  let B2 := (stableCharSymmBasis ℤ).tensorProduct (stableCharSymmBasis ℤ)
  let I : Finset (Σ k : ℕ, k.Partition) :=
    (Finset.range (d + 1)).sigma fun k ↦ (Finset.univ : Finset k.Partition)
  let S : Finset ((Σ k : ℕ, k.Partition) × (Σ k : ℕ, k.Partition)) := I ×ˢ I
  have hzero : ∀ x, x ∉ S → B2.repr w x = 0 := by
    refine Submodule.span_induction (p := fun w _ ↦ ∀ x, x ∉ S → B2.repr w x = 0)
      ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨a', b', mu', nu', ha', hb', rfl⟩ x hx
      have hbasis : stableCharSymm ℤ mu' ⊗ₜ[ℤ] stableCharSymm ℤ nu' =
          B2 (⟨a', mu'⟩, ⟨b', nu'⟩) := by
        rw [Module.Basis.tensorProduct_apply, stableCharSymmBasis_apply, stableCharSymmBasis_apply]
      have hmemS : (⟨a', mu'⟩, ⟨b', nu'⟩) ∈ S :=
        Finset.mem_product.mpr
          ⟨Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ha'), Finset.mem_univ _⟩,
           Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hb'), Finset.mem_univ _⟩⟩
      have hne : x ≠ (⟨a', mu'⟩, ⟨b', nu'⟩) := fun heq ↦ hx (heq ▸ hmemS)
      rw [hbasis, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne]
    · intro x _; rw [LinearEquiv.map_zero, Finsupp.zero_apply]
    · intro u v _ _ ihu ihv x hx
      rw [LinearEquiv.map_add, Finsupp.add_apply, ihu x hx, ihv x hx, add_zero]
    · intro k u _ ihu x hx
      rw [LinearEquiv.map_smul, Finsupp.smul_apply, ihu x hx, smul_zero]
  have hsupp : (B2.repr w).support ⊆ S := fun x hx ↦ by
    by_contra hxS
    exact Finsupp.mem_support_iff.mp hx (hzero x hxS)
  have hsum : w = ∑ x ∈ S, (B2.repr w x) • B2 x := by
    have hlin := (B2.linearCombination_repr w).symm
    rw [Finsupp.linearCombination_apply] at hlin
    refine hlin.trans (Finsupp.sum_of_support_subset (B2.repr w) hsupp
      (fun x r ↦ r • B2 x) fun x _ ↦ ?_)
    rw [Module.Basis.tensorProduct_apply, TensorProduct.smul_tmul', zero_smul,
      TensorProduct.zero_tmul]
  conv_lhs => rw [hsum]
  dsimp only [S, I]
  rw [Finset.sum_product, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun mu _ ↦ Finset.sum_congr rfl fun nu _ ↦ ?_
  rw [Module.Basis.tensorProduct_apply, stableCharSymmBasis_apply, stableCharSymmBasis_apply]

private theorem kroneckerComul_stableCharSymm_eq_sum_int {d : ℕ} (lam : d.Partition) :
    kroneckerComul ℤ (stableCharSymm ℤ lam) =
      ∑ a ∈ Finset.range (d + 1), ∑ b ∈ Finset.range (d + 1),
        ∑ mu : a.Partition, ∑ nu : b.Partition,
          kronComulCoeff lam mu nu • (stableCharSymm ℤ mu ⊗ₜ[ℤ] stableCharSymm ℤ nu) := by
  have hmem : kroneckerComul ℤ (stableCharSymm ℤ lam) ∈
      Submodule.span ℤ {v | ∃ (a b : ℕ) (mu : a.Partition) (nu : b.Partition),
        a ≤ d ∧ b ≤ d ∧ v = stableCharSymm ℤ mu ⊗ₜ[ℤ] stableCharSymm ℤ nu} := by
    rw [stableCharSymm_def lam, map_sum]
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    have hmd : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [map_sum]; refine Submodule.sum_mem _ fun kap _ ↦ ?_
    rw [map_smul]; refine Submodule.smul_mem _ _ ?_
    rw [kroneckerComul_of_stableSchur]; refine Submodule.sum_mem _ fun α _ ↦ ?_
    refine Submodule.sum_mem _ fun β _ ↦ ?_
    refine Submodule.smul_mem _ _ ?_
    change sSchur ℤ α ⊗ₜ[ℤ] sSchur ℤ β ∈ _
    rw [stableSchur_eq_sum_stableCharSymm_int α, stableSchur_eq_sum_stableCharSymm_int β,
      TensorProduct.sum_tmul]
    refine Submodule.sum_mem _ fun a ha ↦ ?_
    have had : a ≤ d := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)) hmd
    rw [TensorProduct.sum_tmul]; refine Submodule.sum_mem _ fun mu _ ↦ ?_
    rw [TensorProduct.tmul_sum]; refine Submodule.sum_mem _ fun b hb ↦ ?_
    have hbd : b ≤ d := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)) hmd
    rw [TensorProduct.tmul_sum]; refine Submodule.sum_mem _ fun nu _ ↦ ?_
    rw [TensorProduct.smul_tmul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, b, mu, nu, had, hbd, rfl⟩)
  exact bi_basis_eq_sum_of_mem_span hmem

/-- **Expansion of $\Delta^*(\tilde{s}_\lambda)$ in the irreducible character basis**
(`kron_comult.tex`, lines 70 & 426): over $\mathbb{Z}$ and every commutative ring $R$,
$\Delta^*(\tilde{s}_\lambda) = \sum_{\mu, \nu} R_{\mu, \nu}^\lambda \tilde{s}_\mu \otimes
\tilde{s}_\nu$. -/
theorem kroneckerComul_stableCharSymm_eq_sum {R : Type*} [CommRing R] {d : ℕ}
    (lam : d.Partition) :
    kroneckerComul R (stableCharSymm R lam) =
      ∑ a ∈ Finset.range (d + 1), ∑ b ∈ Finset.range (d + 1),
        ∑ mu : a.Partition, ∑ nu : b.Partition,
          (kronComulCoeff lam mu nu : R) • (stableCharSymm R mu ⊗ₜ[R] stableCharSymm R nu) := by
  let φ := Int.castRingHom R
  have h := congrArg (mapTen φ) (kroneckerComul_stableCharSymm_eq_sum_int lam)
  rw [symBaseChange_kroneckerComul φ (stableCharSymm ℤ lam), symBaseChange_stableCharSymm] at h
  rw [h, ringHom_map_sum (mapTen φ)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ringHom_map_sum (mapTen φ)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [ringHom_map_sum (mapTen φ)]
  refine Finset.sum_congr rfl fun mu _ ↦ ?_
  rw [ringHom_map_sum (mapTen φ)]
  refine Finset.sum_congr rfl fun nu _ ↦ ?_
  rw [TensorProduct.smul_tmul', Algebra.smul_def, mapTen, Algebra.TensorProduct.mapRingHom_tmul,
    map_mul, symBaseChange_algebraMap, Int.coe_castRingHom, ← Algebra.smul_def,
    symBaseChange_stableCharSymm, symBaseChange_stableCharSymm, ← TensorProduct.smul_tmul']

/-- Vanishing of $R_{\mu, \nu}^\lambda$ when $|\mu| > |\lambda|$. -/
theorem kronComulCoeff_eq_zero_of_lt_left {d a b : ℕ}
    (lam : d.Partition) (mu : a.Partition) (nu : b.Partition) (ha : d < a) :
    kronComulCoeff lam mu nu = 0 := by
  classical
  let B2 := (stableCharSymmBasis ℤ).tensorProduct (stableCharSymmBasis ℤ)
  have h1 := congrArg (fun w : SymmetricFunction ℤ ⊗[ℤ] SymmetricFunction ℤ ↦
    B2.repr w (⟨a, mu⟩, ⟨b, nu⟩)) (kroneckerComul_stableCharSymm_eq_sum_int lam)
  rw [kronComulCoeff_def]
  change B2.repr (kroneckerComul ℤ (stableCharSymm ℤ lam)) (⟨a, mu⟩, ⟨b, nu⟩) = 0
  rw [h1]
  simp_rw [linearEquiv_map_sum B2.repr, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun a' ha' ↦ Finset.sum_eq_zero fun b' _ ↦
    Finset.sum_eq_zero fun mu' _ ↦ Finset.sum_eq_zero fun nu' _ ↦ ?_
  have ha'_le : a' ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha')
  rw [LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul,
    tensor_stableCharSymm_repr_of_ne mu' nu' mu nu
      (by intro hpair; simp only [Prod.mk.injEq, Sigma.mk.injEq] at hpair; omega),
    mul_zero]

/-- Vanishing of $R_{\mu, \nu}^\lambda$ when $|\nu| > |\lambda|$. -/
theorem kronComulCoeff_eq_zero_of_lt_right {d a b : ℕ}
    (lam : d.Partition) (mu : a.Partition) (nu : b.Partition) (hb : d < b) :
    kronComulCoeff lam mu nu = 0 := by
  classical
  let B2 := (stableCharSymmBasis ℤ).tensorProduct (stableCharSymmBasis ℤ)
  have h1 := congrArg (fun w : SymmetricFunction ℤ ⊗[ℤ] SymmetricFunction ℤ ↦
    B2.repr w (⟨a, mu⟩, ⟨b, nu⟩)) (kroneckerComul_stableCharSymm_eq_sum_int lam)
  rw [kronComulCoeff_def]
  change B2.repr (kroneckerComul ℤ (stableCharSymm ℤ lam)) (⟨a, mu⟩, ⟨b, nu⟩) = 0
  rw [h1]
  simp_rw [linearEquiv_map_sum B2.repr, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun a' _ ↦ Finset.sum_eq_zero fun b' hb' ↦
    Finset.sum_eq_zero fun mu' _ ↦ Finset.sum_eq_zero fun nu' _ ↦ ?_
  have hb'_le : b' ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb')
  rw [LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul,
    tensor_stableCharSymm_repr_of_ne mu' nu' mu nu
      (by intro hpair; simp only [Prod.mk.injEq, Sigma.mk.injEq] at hpair; omega),
    mul_zero]

private theorem kronComulCoeff_eq_finrank_hom {d a b m n : ℕ}
    (lam : d.Partition) (mu : a.Partition) (nu : b.Partition)
    (hm : 2 * d ≤ m) (hn : 2 * d ≤ n) (hma : 2 * a ≤ m) (hnb : 2 * b ≤ n)
    (hlam : CanPrependRow (ofPartition lam) (m * n) :=
      canPrependRow_of_two_mul_le (by
        rw [card_ofPartition]; cases d with | zero => simp | succ d => nlinarith))
    (hmu : CanPrependRow (ofPartition mu) m :=
      canPrependRow_of_two_mul_le (by rw [card_ofPartition]; exact hma))
    (hnu : CanPrependRow (ofPartition nu) n :=
      canPrependRow_of_two_mul_le (by rw [card_ofPartition]; exact hnb)) :
    kronComulCoeff lam mu nu =
      (Module.finrank ℂ
        ((spechtModuleℂ (prependRowPartition (ofPartition mu) m hmu)).externalTensor
          (spechtModuleℂ (prependRowPartition (ofPartition nu) n hnu)) ⟶
          (Action.res (FGModuleCat ℂ) (Equiv.Perm.finTensorHom m n)).obj
            (spechtModuleℂ (prependRowPartition (ofPartition lam) (m * n) hlam))) : ℤ) := by
  classical
  let mu_m := prependRowPartition (ofPartition mu) m hmu
  let nu_n := prependRowPartition (ofPartition nu) n hnu
  let lam_mn := prependRowPartition (ofPartition lam) (m * n) hlam
  let prepM {r : ℕ} (kap : r.Partition) (hr : r ≤ d) : m.Partition :=
    prependRowPartition (ofPartition kap) m
      (canPrependRow_of_two_mul_le (by rw [card_ofPartition]; omega))
  let prepN {r : ℕ} (kap : r.Partition) (hr : r ≤ d) : n.Partition :=
    prependRowPartition (ofPartition kap) n
      (canPrependRow_of_two_mul_le (by rw [card_ofPartition]; omega))
  have hchar_eq : ∀ (g₁ : Equiv.Perm (Fin m)) (g₂ : Equiv.Perm (Fin n)),
      (spechtChar lam_mn (Equiv.Perm.finTensor g₁ g₂) : ℂ) =
      ∑ a' ∈ (Finset.range (d + 1)).attach, ∑ b' ∈ (Finset.range (d + 1)).attach,
        ∑ kap₁ : a'.1.Partition, ∑ kap₂ : b'.1.Partition,
          (kronComulCoeff lam kap₁ kap₂ : ℂ) *
            (spechtChar (prepM kap₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp a'.2))) g₁ : ℂ) *
            (spechtChar (prepN kap₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp b'.2))) g₂ : ℂ) := by
    intro g₁ g₂
    have heval := congrArg
      (Algebra.TensorProduct.productMap
        (evalMultiset (permEigenvalues g₁)) (evalMultiset (permEigenvalues g₂)))
      (kroneckerComul_stableCharSymm_eq_sum (R := ℂ) lam)
    have h2d : 2 * d ≤ m * n := by cases d with | zero => simp | succ d => nlinarith
    rw [← evalMultiset_product_eq_kroneckerComul, ← evalMultiset_permEigenvalues_finTensor,
      evalMultiset_permEigenvalues_stableCharSymm lam h2d _ hlam] at heval
    rw [heval, map_sum, ← Finset.sum_attach (Finset.range (d + 1))]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    have ha' : a'.1 ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp a'.2)
    rw [map_sum, ← Finset.sum_attach (Finset.range (d + 1))]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    have hb' : b'.1 ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp b'.2)
    rw [map_sum]; refine Finset.sum_congr rfl fun kap₁ _ ↦ ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun kap₂ _ ↦ ?_
    rw [map_smul, Algebra.TensorProduct.productMap_apply_tmul, smul_eq_mul,
      evalMultiset_permEigenvalues_stableCharSymm kap₁ (by omega) g₁,
      evalMultiset_permEigenvalues_stableCharSymm kap₂ (by omega) g₂]
    ring
  let repM (ρ : m.Partition) : Equiv.Perm (Fin m) :=
    Classical.choose (ConjClasses.exists_rep (partitionEquivConjClasses m ρ))
  have hrepM : ∀ ρ : m.Partition, ConjClasses.mk (repM ρ) = partitionEquivConjClasses m ρ :=
    fun ρ ↦ Classical.choose_spec (ConjClasses.exists_rep (partitionEquivConjClasses m ρ))
  let repN (ρ : n.Partition) : Equiv.Perm (Fin n) :=
    Classical.choose (ConjClasses.exists_rep (partitionEquivConjClasses n ρ))
  have hrepN : ∀ ρ : n.Partition, ConjClasses.mk (repN ρ) = partitionEquivConjClasses n ρ :=
    fun ρ ↦ Classical.choose_spec (ConjClasses.exists_rep (partitionEquivConjClasses n ρ))
  let wtM (ρ : m.Partition) : ℂ :=
    ((m.factorial / zPart ρ : ℕ) : ℂ) * (spechtChar mu_m (repM ρ) : ℂ)
  let wtN (ρ : n.Partition) : ℂ :=
    ((n.factorial / zPart ρ : ℕ) : ℂ) * (spechtChar nu_n (repN ρ) : ℂ)
  have horthM : ∀ (τ : m.Partition),
      (∑ ρ : m.Partition, wtM ρ * (spechtChar τ (repM ρ) : ℂ)) =
        if τ = mu_m then (m.factorial : ℂ) else 0 := fun τ ↦ by
    have hrow := congrArg (Int.cast : ℤ → ℂ) (symmetricCharacterTable_row_orthogonality mu_m τ)
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_zero] at hrow
    have hsum : (∑ ρ : m.Partition, wtM ρ * (spechtChar τ (repM ρ) : ℂ)) =
        ∑ ν : m.Partition, ((m.factorial / zPart ν : ℕ) : ℂ) *
          (symmetricCharacterTable m mu_m ν : ℂ) * (symmetricCharacterTable m τ ν : ℂ) :=
      Finset.sum_congr rfl fun ρ _ ↦ by
        rw [symmetricCharacterTable_apply, symmetricCharacterTable_apply,
          spechtCharValue_eq_spechtChar mu_m ρ (hrepM ρ),
          spechtCharValue_eq_spechtChar τ ρ (hrepM ρ)]
    rw [hsum, hrow]; by_cases h : τ = mu_m
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  have horthN : ∀ (τ : n.Partition),
      (∑ ρ : n.Partition, wtN ρ * (spechtChar τ (repN ρ) : ℂ)) =
        if τ = nu_n then (n.factorial : ℂ) else 0 := fun τ ↦ by
    have hrow := congrArg (Int.cast : ℤ → ℂ) (symmetricCharacterTable_row_orthogonality nu_n τ)
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_zero] at hrow
    have hsum : (∑ ρ : n.Partition, wtN ρ * (spechtChar τ (repN ρ) : ℂ)) =
        ∑ ν : n.Partition, ((n.factorial / zPart ν : ℕ) : ℂ) *
          (symmetricCharacterTable n nu_n ν : ℂ) * (symmetricCharacterTable n τ ν : ℂ) :=
      Finset.sum_congr rfl fun ρ _ ↦ by
        rw [symmetricCharacterTable_apply, symmetricCharacterTable_apply,
          spechtCharValue_eq_spechtChar nu_n ρ (hrepN ρ),
          spechtCharValue_eq_spechtChar τ ρ (hrepN ρ)]
    rw [hsum, hrow]; by_cases h : τ = nu_n
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  let V : FDRep ℂ (Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) :=
    (spechtModuleℂ mu_m).externalTensor (spechtModuleℂ nu_n)
  let W : FDRep ℂ (Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) :=
    (Action.res (FGModuleCat ℂ) (Equiv.Perm.finTensorHom m n)).obj (spechtModuleℂ lam_mn)
  have hfinrank :
      (∑ ρ₁ : m.Partition, ∑ ρ₂ : n.Partition,
        wtM ρ₁ * wtN ρ₂ * (spechtChar lam_mn (Equiv.Perm.finTensor (repM ρ₁) (repN ρ₂)) : ℂ)) =
      (m.factorial : ℂ) * (n.factorial : ℂ) * (Module.finrank ℂ (V ⟶ W) : ℂ) := by
    let : Invertible (Nat.card (Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    have hrep := FDRep.scalar_product_char_eq_finrank_equivariant V W
    have hcard_prod : (Nat.card (Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) : ℂ) =
        (m.factorial : ℂ) * (n.factorial : ℂ) := by
      rw [Nat.card_prod, Nat.card_perm, Nat.card_perm, Nat.card_fin, Nat.card_fin, Nat.cast_mul]
    rw [hcard_prod, inv_mul_eq_iff_eq_mul₀
      (mul_ne_zero (Nat.cast_ne_zero.mpr m.factorial_ne_zero)
        (Nat.cast_ne_zero.mpr n.factorial_ne_zero)), Fintype.sum_prod_type] at hrep
    have hsum_perm : (∑ g₁ : Equiv.Perm (Fin m), ∑ g₂ : Equiv.Perm (Fin n),
        (spechtChar mu_m g₁ : ℂ) * (spechtChar nu_n g₂ : ℂ) *
          (spechtChar lam_mn (Equiv.Perm.finTensor g₁ g₂) : ℂ)) =
        (m.factorial : ℂ) * (n.factorial : ℂ) * (Module.finrank ℂ (V ⟶ W) : ℂ) := by
      rw [← hrep]
      refine Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_congr rfl fun g₂ _ ↦ ?_
      have hVchar : V.character (g₁, g₂)⁻¹ =
          (spechtChar mu_m g₁ : ℂ) * (spechtChar nu_n g₂ : ℂ) := by
        dsimp only [V]
        rw [FDRep.char_externalTensor, Prod.fst_inv, Prod.snd_inv,
          character_spechtModuleℂ_intCast, character_spechtModuleℂ_intCast,
          spechtChar_eq_of_isConj mu_m
            (Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv g₁)),
          spechtChar_eq_of_isConj nu_n
            (Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv g₂))]
      have hWchar : W.character (g₁, g₂) =
          (spechtChar lam_mn (Equiv.Perm.finTensor g₁ g₂) : ℂ) := by
        dsimp only [W]
        change LinearMap.trace ℂ (spechtModuleℂ lam_mn).V
          (((spechtModuleℂ lam_mn).ρ.comp (Equiv.Perm.finTensorHom m n)) (g₁, g₂)) = _
        rw [MonoidHom.comp_apply, Equiv.Perm.finTensorHom_apply]
        change (spechtModuleℂ lam_mn).character (Equiv.Perm.finTensor g₁ g₂) = _
        exact character_spechtModuleℂ_intCast lam_mn (Equiv.Perm.finTensor g₁ g₂)
      rw [hVchar, hWchar]; ring
    rw [← hsum_perm]
    have hfib_prod :
        (∑ g₁ : Equiv.Perm (Fin m), ∑ g₂ : Equiv.Perm (Fin n),
          (spechtChar mu_m g₁ : ℂ) * (spechtChar nu_n g₂ : ℂ) *
            (spechtChar lam_mn (Equiv.Perm.finTensor g₁ g₂) : ℂ)) =
        ∑ ρ₁ : m.Partition, ∑ ρ₂ : n.Partition,
          wtM ρ₁ * wtN ρ₂ *
            (spechtChar lam_mn (Equiv.Perm.finTensor (repM ρ₁) (repN ρ₂)) : ℂ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun g₁ : Equiv.Perm (Fin m) ↦
        (partitionEquivConjClasses m).symm (ConjClasses.mk g₁))
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun ρ₁ _ ↦ ?_
      rw [Finset.sum_comm]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun g₂ : Equiv.Perm (Fin n) ↦
        (partitionEquivConjClasses n).symm (ConjClasses.mk g₂))
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun ρ₂ _ ↦ ?_
      have hterm : ∀ g₂ ∈ Finset.univ.filter (fun g₂ : Equiv.Perm (Fin n) ↦
          (partitionEquivConjClasses n).symm (ConjClasses.mk g₂) = ρ₂),
          ∀ g₁ ∈ Finset.univ.filter (fun g₁ : Equiv.Perm (Fin m) ↦
            (partitionEquivConjClasses m).symm (ConjClasses.mk g₁) = ρ₁),
          (spechtChar mu_m g₁ : ℂ) * (spechtChar nu_n g₂ : ℂ) *
            (spechtChar lam_mn (Equiv.Perm.finTensor g₁ g₂) : ℂ) =
          (spechtChar mu_m (repM ρ₁) : ℂ) * (spechtChar nu_n (repN ρ₂) : ℂ) *
            (spechtChar lam_mn (Equiv.Perm.finTensor (repM ρ₁) (repN ρ₂)) : ℂ) := by
        intro g₂ hg₂ g₁ hg₁
        have hmk₁ : ConjClasses.mk g₁ = ConjClasses.mk (repM ρ₁) := by
          rw [hrepM, ← (Equiv.symm_apply_eq (partitionEquivConjClasses m)).mp
            (Finset.mem_filter.mp hg₁).2]
        have hmk₂ : ConjClasses.mk g₂ = ConjClasses.mk (repN ρ₂) := by
          rw [hrepN, ← (Equiv.symm_apply_eq (partitionEquivConjClasses n)).mp
            (Finset.mem_filter.mp hg₂).2]
        obtain ⟨u₁, hu₁⟩ := ConjClasses.mk_eq_mk_iff_isConj.mp hmk₁
        obtain ⟨u₂, hu₂⟩ := ConjClasses.mk_eq_mk_iff_isConj.mp hmk₂
        have hg₁' : (u₁ : Equiv.Perm (Fin m)) * g₁ * (u₁ : Equiv.Perm (Fin m))⁻¹ = repM ρ₁ := by
          rw [hu₁.eq, mul_inv_cancel_right]
        have hg₂' : (u₂ : Equiv.Perm (Fin n)) * g₂ * (u₂ : Equiv.Perm (Fin n))⁻¹ = repN ρ₂ := by
          rw [hu₂.eq, mul_inv_cancel_right]
        have hten : Equiv.Perm.finTensor (u₁ : Equiv.Perm (Fin m)) (u₂ : Equiv.Perm (Fin n)) *
            Equiv.Perm.finTensor g₁ g₂ *
            (Equiv.Perm.finTensor (u₁ : Equiv.Perm (Fin m)) (u₂ : Equiv.Perm (Fin n)))⁻¹ =
            Equiv.Perm.finTensor (repM ρ₁) (repN ρ₂) := by
          have h1 : (Equiv.Perm.finTensorHom m n)
              ((u₁ : Equiv.Perm (Fin m)), (u₂ : Equiv.Perm (Fin n))) *
              (Equiv.Perm.finTensorHom m n) (g₁, g₂) *
              ((Equiv.Perm.finTensorHom m n)
                ((u₁ : Equiv.Perm (Fin m)), (u₂ : Equiv.Perm (Fin n))))⁻¹ =
              (Equiv.Perm.finTensorHom m n)
                (((u₁ : Equiv.Perm (Fin m)), (u₂ : Equiv.Perm (Fin n))) * (g₁, g₂) *
                  ((u₁ : Equiv.Perm (Fin m)), (u₂ : Equiv.Perm (Fin n)))⁻¹) := by
            simp only [map_mul, map_inv]
          change (Equiv.Perm.finTensorHom m n)
              ((u₁ : Equiv.Perm (Fin m)), (u₂ : Equiv.Perm (Fin n))) *
              (Equiv.Perm.finTensorHom m n) (g₁, g₂) *
              ((Equiv.Perm.finTensorHom m n)
                ((u₁ : Equiv.Perm (Fin m)), (u₂ : Equiv.Perm (Fin n))))⁻¹ =
            (Equiv.Perm.finTensorHom m n) (repM ρ₁, repN ρ₂)
          rw [h1]; congr 1
          ext <;> simp [hg₁', hg₂']
        rw [← hten, ← hg₁', ← hg₂', spechtChar_conj, spechtChar_conj, spechtChar_conj]
      calc
        ∑ g₂ ∈ Finset.univ.filter
            (fun g₂ ↦ (partitionEquivConjClasses n).symm (ConjClasses.mk g₂) = ρ₂),
            ∑ g₁ ∈ Finset.univ.filter
              (fun g₁ ↦ (partitionEquivConjClasses m).symm (ConjClasses.mk g₁) = ρ₁),
              (spechtChar mu_m g₁ : ℂ) * (spechtChar nu_n g₂ : ℂ) *
                (spechtChar lam_mn (Equiv.Perm.finTensor g₁ g₂) : ℂ)
          = ∑ g₂ ∈ Finset.univ.filter
              (fun g₂ ↦ (partitionEquivConjClasses n).symm (ConjClasses.mk g₂) = ρ₂),
              ∑ g₁ ∈ Finset.univ.filter
                (fun g₁ ↦ (partitionEquivConjClasses m).symm (ConjClasses.mk g₁) = ρ₁),
                (spechtChar mu_m (repM ρ₁) : ℂ) * (spechtChar nu_n (repN ρ₂) : ℂ) *
                  (spechtChar lam_mn (Equiv.Perm.finTensor (repM ρ₁) (repN ρ₂)) : ℂ) := by
            refine Finset.sum_congr rfl fun g₂ hg₂ ↦ Finset.sum_congr rfl fun g₁ hg₁ ↦
              hterm g₂ hg₂ g₁ hg₁
        _ = ((Finset.univ.filter (fun g₂ ↦
              (partitionEquivConjClasses n).symm (ConjClasses.mk g₂) = ρ₂)).card : ℂ) *
              (((Finset.univ.filter (fun g₁ ↦
                (partitionEquivConjClasses m).symm (ConjClasses.mk g₁) = ρ₁)).card : ℂ) *
                ((spechtChar mu_m (repM ρ₁) : ℂ) * (spechtChar nu_n (repN ρ₂) : ℂ) *
                  (spechtChar lam_mn (Equiv.Perm.finTensor (repM ρ₁) (repN ρ₂)) : ℂ))) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
        _ = wtM ρ₁ * wtN ρ₂ *
              (spechtChar lam_mn (Equiv.Perm.finTensor (repM ρ₁) (repN ρ₂)) : ℂ) := by
            have hc1 : (Finset.univ.filter (fun g₁ : Equiv.Perm (Fin m) ↦
                (partitionEquivConjClasses m).symm (ConjClasses.mk g₁) = ρ₁)).card =
                m.factorial / zPart ρ₁ := by
              have h1 := card_carrier_partitionEquivConjClasses (n := m) ρ₁
              rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card'] at h1
              rw [← h1]
              congr 1; ext g₁
              simp only [Set.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and,
                ConjClasses.mem_carrier_iff_mk_eq]
              exact Equiv.symm_apply_eq (partitionEquivConjClasses m)
            have hc2 : (Finset.univ.filter (fun g₂ : Equiv.Perm (Fin n) ↦
                (partitionEquivConjClasses n).symm (ConjClasses.mk g₂) = ρ₂)).card =
                n.factorial / zPart ρ₂ := by
              have h1 := card_carrier_partitionEquivConjClasses (n := n) ρ₂
              rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card'] at h1
              rw [← h1]
              congr 1; ext g₂
              simp only [Set.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and,
                ConjClasses.mem_carrier_iff_mk_eq]
              exact Equiv.symm_apply_eq (partitionEquivConjClasses n)
            rw [hc1, hc2]; dsimp only [wtM, wtN]; ring
    exact hfib_prod.symm
  have hrhs_sum :
      (∑ ρ₁ : m.Partition, ∑ ρ₂ : n.Partition,
        wtM ρ₁ * wtN ρ₂ * (spechtChar lam_mn (Equiv.Perm.finTensor (repM ρ₁) (repN ρ₂)) : ℂ)) =
      (m.factorial : ℂ) * (n.factorial : ℂ) * (kronComulCoeff lam mu nu : ℂ) := by
    have hfactor : ∀ (τ₁ : m.Partition) (τ₂ : n.Partition) (c : ℂ),
        (∑ ρ₁ : m.Partition, ∑ ρ₂ : n.Partition,
          wtM ρ₁ * wtN ρ₂ * (c * (spechtChar τ₁ (repM ρ₁) : ℂ) * (spechtChar τ₂ (repN ρ₂) : ℂ))) =
        c * ((if τ₁ = mu_m then (m.factorial : ℂ) else 0) *
          (if τ₂ = nu_n then (n.factorial : ℂ) else 0)) := fun τ₁ τ₂ c ↦ by
      rw [← horthM τ₁, ← horthN τ₂, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ₁ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ₂ _ ↦ by ring
    have hswap :
        (∑ ρ₁ : m.Partition, ∑ ρ₂ : n.Partition,
          wtM ρ₁ * wtN ρ₂ *
            (spechtChar lam_mn (Equiv.Perm.finTensor (repM ρ₁) (repN ρ₂)) : ℂ)) =
        ∑ a' ∈ (Finset.range (d + 1)).attach, ∑ b' ∈ (Finset.range (d + 1)).attach,
          ∑ kap₁ : a'.1.Partition, ∑ kap₂ : b'.1.Partition,
            ∑ ρ₁ : m.Partition, ∑ ρ₂ : n.Partition,
              wtM ρ₁ * wtN ρ₂ *
                ((kronComulCoeff lam kap₁ kap₂ : ℂ) *
                  (spechtChar (prepM kap₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp a'.2)))
                    (repM ρ₁) : ℂ) *
                  (spechtChar (prepN kap₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp b'.2)))
                    (repN ρ₂) : ℂ)) := by
      simp_rw [hchar_eq, Finset.mul_sum]
      calc
        ∑ ρ₁ : m.Partition, ∑ ρ₂ : n.Partition,
            ∑ a' ∈ (Finset.range (d + 1)).attach, ∑ b' ∈ (Finset.range (d + 1)).attach,
              ∑ kap₁ : a'.1.Partition, ∑ kap₂ : b'.1.Partition,
                wtM ρ₁ * wtN ρ₂ *
                  ((kronComulCoeff lam kap₁ kap₂ : ℂ) *
                    (spechtChar (prepM kap₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp a'.2)))
                      (repM ρ₁) : ℂ) *
                    (spechtChar (prepN kap₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp b'.2)))
                      (repN ρ₂) : ℂ))
          = ∑ ρ₁ : m.Partition, ∑ a' ∈ (Finset.range (d + 1)).attach,
              ∑ b' ∈ (Finset.range (d + 1)).attach, ∑ kap₁ : a'.1.Partition,
                ∑ kap₂ : b'.1.Partition, ∑ ρ₂ : n.Partition,
                  wtM ρ₁ * wtN ρ₂ *
                    ((kronComulCoeff lam kap₁ kap₂ : ℂ) *
                      (spechtChar (prepM kap₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp a'.2)))
                        (repM ρ₁) : ℂ) *
                      (spechtChar (prepN kap₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp b'.2)))
                        (repN ρ₂) : ℂ)) := by
            refine Finset.sum_congr rfl fun ρ₁ _ ↦ ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a' _ ↦ ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b' _ ↦ ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun kap₁ _ ↦ Finset.sum_comm
        _ = ∑ a' ∈ (Finset.range (d + 1)).attach, ∑ b' ∈ (Finset.range (d + 1)).attach,
              ∑ kap₁ : a'.1.Partition, ∑ kap₂ : b'.1.Partition,
                ∑ ρ₁ : m.Partition, ∑ ρ₂ : n.Partition,
                  wtM ρ₁ * wtN ρ₂ *
                    ((kronComulCoeff lam kap₁ kap₂ : ℂ) *
                      (spechtChar (prepM kap₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp a'.2)))
                        (repM ρ₁) : ℂ) *
                      (spechtChar (prepN kap₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp b'.2)))
                        (repN ρ₂) : ℂ)) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a' _ ↦ ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b' _ ↦ ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun kap₁ _ ↦ Finset.sum_comm
    rw [hswap]
    simp_rw [hfactor]
    by_cases ha : a ≤ d
    · by_cases hb : b ≤ d
      · let a0 : {x // x ∈ Finset.range (d + 1)} :=
          ⟨a, Finset.mem_range.mpr (Nat.lt_succ_of_le ha)⟩
        let b0 : {x // x ∈ Finset.range (d + 1)} :=
          ⟨b, Finset.mem_range.mpr (Nat.lt_succ_of_le hb)⟩
        rw [Finset.sum_eq_single a0]
        · rw [Finset.sum_eq_single b0]
          · rw [Finset.sum_eq_single mu]
            · rw [Finset.sum_eq_single nu]
              · rw [ite_eq_left (YoungDiagram.ofPartition_injective (by
                    simp only [prepM, mu_m, ofPartition_prependRowPartition])),
                  ite_eq_left (YoungDiagram.ofPartition_injective (by
                    simp only [prepN, nu_n, ofPartition_prependRowPartition]))]
                ring
              · intro kap₂ _ hne
                have hneN : prepN kap₂ hb ≠ nu_n := fun heq ↦
                  hne (YoungDiagram.ofPartition_injective (by
                    have hd := congrArg ofPartition heq
                    rw [ofPartition_prependRowPartition, ofPartition_prependRowPartition] at hd
                    exact prependRow_injective hd))
                rw [ite_eq_right hneN, mul_zero, mul_zero]
              · intro hnot; exact absurd (Finset.mem_univ nu) hnot
            · intro kap₁ _ hne
              have hneM : prepM kap₁ ha ≠ mu_m := fun heq ↦
                hne (YoungDiagram.ofPartition_injective (by
                  have hd := congrArg ofPartition heq
                  rw [ofPartition_prependRowPartition, ofPartition_prependRowPartition] at hd
                  exact prependRow_injective hd))
              refine Finset.sum_eq_zero fun kap₂ _ ↦ ?_
              rw [ite_eq_right hneM, zero_mul, mul_zero]
            · intro hnot; exact absurd (Finset.mem_univ mu) hnot
          · intro b' _ hb'ne
            have hb'le : b'.1 ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp b'.2)
            refine Finset.sum_eq_zero fun kap₁ _ ↦ Finset.sum_eq_zero fun kap₂ _ ↦ ?_
            have hneN : prepN kap₂ hb'le ≠ nu_n := fun heq ↦ hb'ne (Subtype.ext <| by
              have hd := congrArg ofPartition heq
              rw [ofPartition_prependRowPartition, ofPartition_prependRowPartition] at hd
              have hc := congrArg YoungDiagram.card (prependRow_injective hd)
              rw [card_ofPartition, card_ofPartition] at hc; exact hc)
            rw [ite_eq_right hneN, mul_zero, mul_zero]
          · intro hnot; exact absurd (Finset.mem_attach _ b0) hnot
        · intro a' _ ha'ne
          have ha'le : a'.1 ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp a'.2)
          refine Finset.sum_eq_zero fun b' _ ↦ Finset.sum_eq_zero fun kap₁ _ ↦
            Finset.sum_eq_zero fun kap₂ _ ↦ ?_
          have hneM : prepM kap₁ ha'le ≠ mu_m := fun heq ↦ ha'ne (Subtype.ext <| by
            have hd := congrArg ofPartition heq
            rw [ofPartition_prependRowPartition, ofPartition_prependRowPartition] at hd
            have hc := congrArg YoungDiagram.card (prependRow_injective hd)
            rw [card_ofPartition, card_ofPartition] at hc; exact hc)
          rw [ite_eq_right hneM, zero_mul, mul_zero]
        · intro hnot; exact absurd (Finset.mem_attach _ a0) hnot
      · have hzero : kronComulCoeff lam mu nu = 0 :=
          kronComulCoeff_eq_zero_of_lt_right lam mu nu (not_le.mp hb)
        rw [hzero, Int.cast_zero, mul_zero]
        refine Finset.sum_eq_zero fun a' _ ↦ Finset.sum_eq_zero fun b' _ ↦
          Finset.sum_eq_zero fun kap₁ _ ↦ Finset.sum_eq_zero fun kap₂ _ ↦ ?_
        have hb'le : b'.1 ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp b'.2)
        have hneN : prepN kap₂ hb'le ≠ nu_n := fun heq ↦ by
          have hd := congrArg ofPartition heq
          rw [ofPartition_prependRowPartition, ofPartition_prependRowPartition] at hd
          have hc := congrArg YoungDiagram.card (prependRow_injective hd)
          rw [card_ofPartition, card_ofPartition] at hc; omega
        rw [ite_eq_right hneN, mul_zero, mul_zero]
    · have hzero : kronComulCoeff lam mu nu = 0 :=
        kronComulCoeff_eq_zero_of_lt_left lam mu nu (not_le.mp ha)
      rw [hzero, Int.cast_zero, mul_zero]
      refine Finset.sum_eq_zero fun a' _ ↦ Finset.sum_eq_zero fun b' _ ↦
        Finset.sum_eq_zero fun kap₁ _ ↦ Finset.sum_eq_zero fun kap₂ _ ↦ ?_
      have ha'le : a'.1 ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp a'.2)
      have hneM : prepM kap₁ ha'le ≠ mu_m := fun heq ↦ by
        have hd := congrArg ofPartition heq
        rw [ofPartition_prependRowPartition, ofPartition_prependRowPartition] at hd
        have hc := congrArg YoungDiagram.card (prependRow_injective hd)
        rw [card_ofPartition, card_ofPartition] at hc; omega
      rw [ite_eq_right hneM, zero_mul, mul_zero]
  refine Int.cast_injective (α := ℂ) ?_
  refine mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr m.factorial_ne_zero)
    (Nat.cast_ne_zero.mpr n.factorial_ne_zero)) ?_
  rw [← hrhs_sum, hfinrank]; norm_cast

/-- **Theorem 4.2** (`kron_comult.tex` line 423):
for partitions $\lambda \vdash d$, $\mu \vdash a$, $\nu \vdash b$ with $a, b \le d$ and all
$m, n \ge 2d$, the structure constant $R_{\mu, \nu}^\lambda$ equals the multiplicity
$\dim_{\mathbb{C}} \mathrm{Hom}_{S_m \times S_n}(S^{\mu[m]} \boxtimes S^{\nu[n]},
\mathrm{Res}_{S_m \times S_n}^{S_{mn}}(S^{\lambda[mn]}))$. -/
theorem kronComulCoeff_eq_finrank_hom_externalTensor_res {d a b m n : ℕ}
    (lam : d.Partition) (mu : a.Partition) (nu : b.Partition)
    (ha : a ≤ d) (hb : b ≤ d) (hm : 2 * d ≤ m) (hn : 2 * d ≤ n)
    (hlam : CanPrependRow (ofPartition lam) (m * n) :=
      canPrependRow_of_two_mul_le (by
        rw [card_ofPartition]; cases d with | zero => simp | succ d => nlinarith))
    (hmu : CanPrependRow (ofPartition mu) m :=
      canPrependRow_of_two_mul_le (by rw [card_ofPartition]; omega))
    (hnu : CanPrependRow (ofPartition nu) n :=
      canPrependRow_of_two_mul_le (by rw [card_ofPartition]; omega)) :
    kronComulCoeff lam mu nu =
      (Module.finrank ℂ
        ((spechtModuleℂ (prependRowPartition (ofPartition mu) m hmu)).externalTensor
          (spechtModuleℂ (prependRowPartition (ofPartition nu) n hnu)) ⟶
          (Action.res (FGModuleCat ℂ) (Equiv.Perm.finTensorHom m n)).obj
            (spechtModuleℂ (prependRowPartition (ofPartition lam) (m * n) hlam))) : ℤ) :=
  kronComulCoeff_eq_finrank_hom lam mu nu hm hn (by omega) (by omega) hlam hmu hnu

/-- Generalized form of **Theorem 4.2**: for all partitions $\lambda \vdash d$, $\mu \vdash a$,
$\nu \vdash b$ and all $m \ge 2 \max(d, a)$, $n \ge 2 \max(d, b)$ (even when $a > d$ or $b > d$,
where both sides equal $0$), $R_{\mu, \nu}^\lambda$ equals the restriction multiplicity
$\dim_{\mathbb{C}} \mathrm{Hom}_{S_m \times S_n}(S^{\mu[m]} \boxtimes S^{\nu[n]},
\mathrm{Res}_{S_m \times S_n}^{S_{mn}}(S^{\lambda[mn]}))$. -/
theorem kronComulCoeff_eq_finrank_hom_externalTensor_res_of_max {d a b m n : ℕ}
    (lam : d.Partition) (mu : a.Partition) (nu : b.Partition)
    (hm : 2 * max d a ≤ m) (hn : 2 * max d b ≤ n)
    (hlam : CanPrependRow (ofPartition lam) (m * n) :=
      canPrependRow_of_two_mul_le (by
        rw [card_ofPartition]
        have hmd : 2 * d ≤ m := le_trans (Nat.mul_le_mul_left 2 (le_max_left _ _)) hm
        have hnd : 2 * d ≤ n := le_trans (Nat.mul_le_mul_left 2 (le_max_left _ _)) hn
        cases d with | zero => simp | succ d => nlinarith))
    (hmu : CanPrependRow (ofPartition mu) m :=
      canPrependRow_of_two_mul_le (by
        rw [card_ofPartition]; exact le_trans (Nat.mul_le_mul_left 2 (le_max_right _ _)) hm))
    (hnu : CanPrependRow (ofPartition nu) n :=
      canPrependRow_of_two_mul_le (by
        rw [card_ofPartition]; exact le_trans (Nat.mul_le_mul_left 2 (le_max_right _ _)) hn)) :
    kronComulCoeff lam mu nu =
      (Module.finrank ℂ
        ((spechtModuleℂ (prependRowPartition (ofPartition mu) m hmu)).externalTensor
          (spechtModuleℂ (prependRowPartition (ofPartition nu) n hnu)) ⟶
          (Action.res (FGModuleCat ℂ) (Equiv.Perm.finTensorHom m n)).obj
            (spechtModuleℂ (prependRowPartition (ofPartition lam) (m * n) hlam))) : ℤ) :=
  kronComulCoeff_eq_finrank_hom lam mu nu
    (le_trans (Nat.mul_le_mul_left 2 (le_max_left _ _)) hm)
    (le_trans (Nat.mul_le_mul_left 2 (le_max_left _ _)) hn)
    (le_trans (Nat.mul_le_mul_left 2 (le_max_right _ _)) hm)
    (le_trans (Nat.mul_le_mul_left 2 (le_max_right _ _)) hn)
    hlam hmu hnu

/-- Non-negativity of the Kronecker comultiplication structure constants
$R_{\mu, \nu}^\lambda \ge 0$. -/
theorem kronComulCoeff_nonneg {d a b : ℕ}
    (lam : d.Partition) (mu : a.Partition) (nu : b.Partition) :
    0 ≤ kronComulCoeff lam mu nu := by
  by_cases ha : a ≤ d
  · by_cases hb : b ≤ d
    · rw [kronComulCoeff_eq_finrank_hom_externalTensor_res lam mu nu ha hb
        (m := 2 * d) (n := 2 * d) le_rfl le_rfl]
      exact Int.natCast_nonneg _
    · rw [kronComulCoeff_eq_zero_of_lt_right lam mu nu (not_le.mp hb)]
  · rw [kronComulCoeff_eq_zero_of_lt_left lam mu nu (not_le.mp ha)]

end RestrictionCoefficientTheorem

end Papers.arxiv_2112_01456

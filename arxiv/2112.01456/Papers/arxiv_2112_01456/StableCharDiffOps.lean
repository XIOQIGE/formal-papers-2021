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

public import Papers.arxiv_2112_01456.HopfDifferentialOps
public import Papers.arxiv_2112_01456.StableCharacters

/-!
# Differential Operator Expansion of Stable Characters (Proposition 3.3)

This module formalizes Proposition 3.3 of Christopher Ryba,
*Kronecker Comultiplication of Stable Characters and Restriction From $S_{mn}$ to $S_m \times S_n$*
(`arXiv:2112.01456`):

- `Papers.arxiv_2112_01456.lyndonSkewImage`: the auxiliary symmetric function
  $j_\nu = (H^\perp(p_\nu / z_\nu))[L_{\ge 2}^\perp]$ of degree at most $|\nu| / 2$.
- `Papers.arxiv_2112_01456.stableCharDiffOp`: the homogeneous differential operators $D_i$ of
  degree $-i$ lying in the $\mathbb{Q}$-span of $p_\alpha \frac{\partial}{\partial p_\beta}$ with
  $|\beta| \le 2i$ and $|\alpha| - |\beta| = -i$.
- `Papers.arxiv_2112_01456.stableCharSymm_eq_sum_stableCharDiffOp`: the identity
  $\tilde{s}_\lambda = \sum_{i = 0}^{|\lambda|} D_i(s_\lambda)$.

## Main declarations

- `Papers.arxiv_2112_01456.lyndonSkewImage`,
  `Papers.arxiv_2112_01456.lyndonSkewImage_apply_eq_zero_of_two_mul_lt`: auxiliary Lyndon
  skew-plethysm $j_\nu$ and its degree bound $\deg(j_\nu) \le |\nu| / 2$.
- `Papers.arxiv_2112_01456.stableCharDiffOp`,
  `Papers.arxiv_2112_01456.stableCharDiffOp_mem_span_diffOpTerm`,
  `Papers.arxiv_2112_01456.stableCharDiffOp_apply_of_apply_ne`,
  `Papers.arxiv_2112_01456.stableCharDiffOp_apply_of_eq_zero_of_lt`,
  `Papers.arxiv_2112_01456.stableCharSymm_eq_sum_stableCharDiffOp`: Proposition 3.3.

## Source correspondence

- Proposition 3.3 (`kron_comult.tex`, lines 372–407):
  `lyndonSkewImage`, `lyndonSkewImage_apply_eq_zero_of_two_mul_lt`, `stableCharDiffOp`,
  `stableCharDiffOp_mem_span_diffOpTerm`, `stableCharDiffOp_apply_of_apply_ne`,
  `stableCharDiffOp_apply_of_eq_zero_of_lt`, `stableCharSymm_eq_sum_stableCharDiffOp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_01456

open DirectSum Finset MvPolynomial TauCeti TauCeti.SymmetricFunction TensorProduct
open YoungDiagram (ofPartition card_ofPartition)

private theorem directSum_finset_sum_apply {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (g : ι → SymmetricFunction R) (m : ℕ) :
    (∑ x ∈ s, g x) m = ∑ x ∈ s, g x m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem stableSchurBasis_repr_eq_hallInner {m : ℕ} (F : SymmetricFunction ℚ)
    (nu : m.Partition) :
    (stableSchurBasis ℚ m).repr (F m) nu =
      hallInner ℚ (DirectSum.of _ m (stableSchur ℚ nu)) F := by
  classical
  have h1 : hallInner ℚ (DirectSum.of _ m (stableSchur ℚ nu)) F =
      stableHallInner ℚ m (stableSchur ℚ nu) (F m) := by
    conv_lhs => rw [← DirectSum.sum_support_of F, map_sum]
    by_cases hm : m ∈ F.support
    · rw [Finset.sum_eq_single m]
      · exact hallInner_of_same (n := m) _ _
      · intro k _ hkm; exact hallInner_of_ne hkm.symm _ _
      · intro hnot; exact absurd hm hnot
    · rw [Finset.sum_eq_zero (fun k hk ↦
          hallInner_of_ne (n := m) (m := k) (fun hmk ↦ hm (hmk ▸ hk)) _ _),
        DFinsupp.notMem_support_iff.mp hm, map_zero]
  rw [h1]
  conv_rhs => rw [← (stableSchurBasis ℚ m).sum_repr (F m), map_sum]
  rw [Finset.sum_eq_single nu]
  · rw [map_smul, stableSchurBasis_apply, stableHallInner_stableSchur, ite_eq_left rfl,
      smul_eq_mul, mul_one]
  · intro mu _ hne
    rw [map_smul, stableSchurBasis_apply, stableHallInner_stableSchur, ite_eq_right hne.symm,
      smul_eq_mul, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ nu) hnot

private theorem symmetricFunction_eq_sum_psumPart_of_le {D : ℕ} (g : SymmetricFunction ℚ)
    (hg : ∀ a, D < a → g a = 0) :
    g = ∑ a ∈ Finset.range (D + 1), ∑ α : a.Partition,
      ((stablePsumBasis ℚ a).repr (g a) α) • DirectSum.of _ a (stablePsumPartBases ℚ α) := by
  classical
  have hsub : g.support ⊆ Finset.range (D + 1) := by
    intro a ha
    rw [Finset.mem_range]
    by_contra hle
    exact DFinsupp.mem_support_iff.mp ha (hg a (by omega))
  conv_lhs => rw [← DirectSum.sum_support_of g]
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    conv_lhs => rw [← (stablePsumBasis ℚ a).sum_repr (g a), ← DirectSum.lof_eq_of ℚ, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_smul, stablePsumBasis_apply, DirectSum.lof_eq_of]
  · intro a _ ha_not
    rw [DFinsupp.notMem_support_iff.mp ha_not, map_zero]

private theorem hallInnerCompleted_adjMulTotalH_of {d : ℕ} (u : stableSymmetricSubmodule ℚ d)
    (G : CompletedSymmetricFunction ℚ) :
    hallInnerCompleted (adjMulTotalH ℚ (DirectSum.of _ d u)) G =
      hallInnerCompleted (DirectSum.of _ d u) (G * totalH ℚ) := by
  classical
  have hdeg : ∀ k, d < k → (adjMulTotalH ℚ (DirectSum.of _ d u)) k = 0 := fun k hk ↦
    adjMulTotalH_eq_zero_of_lt (R := ℚ) (fun m hm ↦ DirectSum.of_eq_of_ne _ _ _ (by omega)) hk
  have h1 : hallInnerCompleted (adjMulTotalH ℚ (DirectSum.of _ d u)) G =
      hallInner ℚ (adjMulTotalH ℚ (DirectSum.of _ d u)) (completedTrunc ℚ d G) := by
    rw [hallInnerCompleted_eq_sum_of_subset _ _ (Finset.range (d + 1)) (fun k hk ↦ by
      rw [Finset.mem_range]; by_contra hle; exact hk (hdeg k (by omega)))]
    conv_rhs =>
      rw [← DirectSum.sum_support_of (adjMulTotalH ℚ (DirectSum.of _ d u)), map_sum,
        LinearMap.sum_apply]
    rw [Finset.sum_subset (s₁ := (adjMulTotalH ℚ (DirectSum.of _ d u)).support)
      (s₂ := Finset.range (d + 1)) (fun k hk ↦ by
        rw [Finset.mem_range]; by_contra hle
        exact DFinsupp.mem_support_iff.mp hk (hdeg k (by omega)))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [hallInner_of_left, completedTrunc_apply_of_le G hkd]
    · intro k _ hk_not
      have hk0 := DFinsupp.notMem_support_iff.mp hk_not
      rw [hallInner_of_left, hk0, map_zero, LinearMap.zero_apply]
  rw [h1, hallInner_adjMulTotalH, hallInnerCompleted_of, hallInnerCompleted_of]
  congr 1
  refine stableSymmetricSubmodule_ext fun m ↦ Subtype.ext ?_
  rw [CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff,
    CompletedSymmetricFunction.coe_stableSymmetricProj_mul_coeff]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
  have hab' : a + b = d := mem_antidiagonal.mp hab
  rw [ofSymmetricFunction_coeff, completedTrunc_apply_of_le G (by omega)]

section DifferentialOperators

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The auxiliary symmetric function $j_\nu = (H^\perp(p_\nu / z_\nu))[L_{\ge 2}^\perp]$ in the
proof of Proposition 3.3 (`kron_comult.tex`, line 401). -/
@[expose] noncomputable def lyndonSkewImage (ν : YoungDiagram) : SymmetricFunction R :=
  adjPlethysmCompleted R (totalLyndonTail R) totalLyndonTail_coeff_zero
    (adjMulTotalH R ((algebraMap ℚ R (zPart (shapePartition ν) : ℚ)⁻¹) •
      DirectSum.of _ ν.card (stablePsumPartBases R (shapePartition ν))))

variable {R}

/-- Degree-halving bound $\deg(j_\nu) \le |\nu| / 2$ (`kron_comult.tex`, line 401). -/
theorem lyndonSkewImage_apply_eq_zero_of_two_mul_lt (ν : YoungDiagram) {a : ℕ}
    (ha : ν.card < 2 * a) :
    lyndonSkewImage R ν a = 0 := by
  refine adjPlethysmCompleted_totalLyndonTail_apply_eq_zero_of_two_mul_lt _ (fun k hk ↦ ?_) ha
  refine adjMulTotalH_eq_zero_of_lt (R := R) (fun m hm ↦ ?_) hk
  rw [DirectSum.smul_apply, DirectSum.of_eq_of_ne _ _ _ (by omega), smul_zero]

private theorem antipodeAlgEquiv_lyndonSkewImage_apply_eq_zero_of_two_mul_lt
    (ν : YoungDiagram) {a : ℕ} (ha : ν.card < 2 * a) :
    antipodeAlgEquiv ℚ (lyndonSkewImage ℚ ν) a = 0 := by
  classical
  have h0 := lyndonSkewImage_apply_eq_zero_of_two_mul_lt (R := ℚ) ν ha
  have hexp : antipodeAlgEquiv ℚ (lyndonSkewImage ℚ ν) =
      ∑ k ∈ (lyndonSkewImage ℚ ν).support,
        antipodeAlgEquiv ℚ (DirectSum.of _ k (lyndonSkewImage ℚ ν k)) := by
    conv_lhs => rw [← DirectSum.sum_support_of (lyndonSkewImage ℚ ν), map_sum]
  rw [hexp, directSum_finset_sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [← antipode_eq_antipodeAlgEquiv, antipode_of, DirectSum.of_smul, DirectSum.smul_apply]
  by_cases hka : k = a
  · subst hka
    rw [h0, map_zero, DirectSum.of_eq_same, smul_zero]
  · rw [DirectSum.of_eq_of_ne (β := fun i ↦ stableSymmetricSubmodule ℚ i) k a _ (Ne.symm hka),
      smul_zero]

/-- **Homogeneous differential operator $D_i$ of degree $-i$** (Proposition 3.3,
), defined explicitly as a linear combination of
$p_\alpha \frac{\partial}{\partial p_\beta}$ with $|\beta| \le 2i$ and $|\alpha| - |\beta| = -i$. -/
@[expose] noncomputable def stableCharDiffOp (i : ℕ) :
    SymmetricFunction ℚ →ₗ[ℚ] SymmetricFunction ℚ :=
  ∑ ν ∈ diagramsOfCardLE (2 * i),
    if i ≤ ν.card then
      ∑ α : (ν.card - i).Partition,
        ((-1 : ℚ) ^ ν.colLen 0 * (ν.rowLens.prod : ℚ) *
          (stablePsumBasis ℚ (ν.card - i)).repr
            (antipodeAlgEquiv ℚ (lyndonSkewImage ℚ ν) (ν.card - i)) α) •
          diffOpTerm (ofPartition α) ν
    else 0

/-- Each $D_i$ lies in the $\mathbb{Q}$-span of $p_\alpha \frac{\partial}{\partial p_\beta}$ with
$|\beta| \le 2i$ and $|\alpha| + i = |\beta|$ (i.e. $|\alpha| - |\beta| = -i$). -/
theorem stableCharDiffOp_mem_span_diffOpTerm (i : ℕ) :
    stableCharDiffOp i ∈ Submodule.span ℚ
      {T : SymmetricFunction ℚ →ₗ[ℚ] SymmetricFunction ℚ |
        ∃ (α β : YoungDiagram), β.card ≤ 2 * i ∧ α.card + i = β.card ∧
          T = diffOpTerm α β} := by
  rw [stableCharDiffOp]
  refine Submodule.sum_mem _ fun ν hν ↦ ?_
  split_ifs with hle
  · refine Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hν2i : ν.card ≤ 2 * i := mem_diagramsOfCardLE.mp hν
    refine ⟨ofPartition α, ν, hν2i, ?_, rfl⟩
    rw [card_ofPartition]
    omega
  · exact Submodule.zero_mem _

/-- $D_i$ is homogeneous of degree $-i$: on a homogeneous element $u \in \Lambda_{\mathbb{Q}}^k$,
$D_i(u)$ vanishes in every degree $m$ with $m + i \ne k$. -/
theorem stableCharDiffOp_apply_of_apply_ne (i k : ℕ) (u : stableSymmetricSubmodule ℚ k) {m : ℕ}
    (hm : m + i ≠ k) :
    stableCharDiffOp i (DirectSum.of _ k u) m = 0 := by
  rw [stableCharDiffOp, LinearMap.sum_apply, directSum_finset_sum_apply]
  refine Finset.sum_eq_zero fun ν _ ↦ ?_
  split_ifs with hle
  · rw [LinearMap.sum_apply, directSum_finset_sum_apply]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [LinearMap.smul_apply, DirectSum.smul_apply]
    by_cases hνk : ν.card ≤ k
    · have hne : m ≠ (ofPartition α).card + (k - ν.card) := by
        rw [card_ofPartition]; omega
      rw [diffOpTerm_of_apply_ne_zero hνk u hne, smul_zero]
    · rw [diffOpTerm_of_eq_zero_of_lt (by omega) u, DirectSum.zero_apply, smul_zero]
  · simp

/-- $D_i$ annihilates homogeneous symmetric functions of degree $k < i$. -/
theorem stableCharDiffOp_apply_of_eq_zero_of_lt {i k : ℕ} (hik : k < i)
    (u : stableSymmetricSubmodule ℚ k) :
    stableCharDiffOp i (DirectSum.of _ k u) = 0 := by
  refine DirectSum.ext fun m ↦ ?_
  rw [DirectSum.zero_apply]
  exact stableCharDiffOp_apply_of_apply_ne i k u (by omega)

private theorem antipode_stableCharSymm_eq_skewPlethysm {d : ℕ} (lam : d.Partition) :
    antipodeAlgEquiv ℚ (stableCharSymm ℚ lam) =
      (-1 : ℚ) ^ d •
        adjPlethysmCompleted ℚ (totalLyndon ℚ) totalLyndon_coeff_zero
          (adjMulTotalH ℚ (DirectSum.of _ d (stableSchur ℚ lam.conjugate))) := by
  classical
  set F : SymmetricFunction ℚ :=
    adjPlethysmCompleted ℚ (totalLyndon ℚ) totalLyndon_coeff_zero
      (adjMulTotalH ℚ (DirectSum.of _ d (stableSchur ℚ lam.conjugate)))
  have hF_deg : ∀ k, d < k → F k = 0 := by
    intro k hk
    refine adjPlethysmCompleted_apply_eq_zero_of_lt (totalLyndon ℚ)
      totalLyndon_coeff_zero _ (fun m hm ↦ ?_) hk
    refine adjMulTotalH_eq_zero_of_lt (R := ℚ) (fun s hs ↦ ?_) hm
    rw [DirectSum.of_eq_of_ne _ _ _ (by omega)]
  have hF_sub : F.support ⊆ Finset.range (d + 1) := by
    intro m hm
    rw [Finset.mem_range]
    by_contra hle
    exact DFinsupp.mem_support_iff.mp hm (hF_deg m (by omega))
  let conjEquiv : ∀ m : ℕ, m.Partition ≃ m.Partition := fun _ ↦
    { toFun := Nat.Partition.conjugate
      invFun := Nat.Partition.conjugate
      left_inv := Nat.Partition.conjugate_conjugate
      right_inv := Nat.Partition.conjugate_conjugate }
  have hF_exp : F = ∑ m ∈ Finset.range (d + 1), ∑ mu : m.Partition,
      hallInnerCompleted (DirectSum.of _ d (stableSchur ℚ lam.conjugate))
        (plethysmCompleted ℚ (DirectSum.of _ m (stableSchur ℚ mu.conjugate)) (totalLyndon ℚ) *
          totalH ℚ) •
        DirectSum.of _ m (stableSchur ℚ mu.conjugate) := by
    rw [← DirectSum.sum_support_of F, Finset.sum_subset hF_sub]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hmu_eq : DirectSum.of (fun k ↦ stableSymmetricSubmodule ℚ k) m (F m) =
          ∑ mu : m.Partition,
            (stableSchurBasis ℚ m).repr (F m) mu.conjugate •
              DirectSum.of _ m (stableSchur ℚ mu.conjugate) := by
        conv_lhs => rw [← (stableSchurBasis ℚ m).sum_repr (F m), ← DirectSum.lof_eq_of ℚ,
          map_sum]
        rw [← Equiv.sum_comp (conjEquiv m)]
        refine Finset.sum_congr rfl fun mu _ ↦ ?_
        rw [map_smul, stableSchurBasis_apply, DirectSum.lof_eq_of]
        rfl
      rw [hmu_eq]
      refine Finset.sum_congr rfl fun mu _ ↦ ?_
      congr 1
      rw [stableSchurBasis_repr_eq_hallInner, SymmetricFunction.hallInner_comm,
        hallInner_adjPlethysmCompleted, hallInnerCompleted_adjMulTotalH_of]
    · intro m _ hm_not
      rw [DFinsupp.notMem_support_iff.mp hm_not, map_zero]
  rw [stableCharSymm_eq_sum_range lam le_rfl, map_sum, hF_exp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmd : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun mu _ ↦ ?_
  rw [map_smul, ← antipode_eq_antipodeAlgEquiv, antipode_of_stableSchur, smul_smul, smul_smul]
  congr 1
  have hpow : (-1 : ℚ) ^ (d - m) * (-1 : ℚ) ^ m = (-1 : ℚ) ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hmd]
  calc (-1 : ℚ) ^ (d - m) *
        hallInnerCompleted (DirectSum.of _ d (stableSchur ℚ lam.conjugate))
          (plethysmCompleted ℚ (DirectSum.of _ m (stableSchur ℚ mu.conjugate)) (totalLyndon ℚ) *
            totalH ℚ) * (-1 : ℚ) ^ m
      = ((-1 : ℚ) ^ (d - m) * (-1 : ℚ) ^ m) *
        hallInnerCompleted (DirectSum.of _ d (stableSchur ℚ lam.conjugate))
          (plethysmCompleted ℚ (DirectSum.of _ m (stableSchur ℚ mu.conjugate)) (totalLyndon ℚ) *
            totalH ℚ) := by ring
    _ = (-1 : ℚ) ^ d *
        hallInnerCompleted (DirectSum.of _ d (stableSchur ℚ lam.conjugate))
          (plethysmCompleted ℚ (DirectSum.of _ m (stableSchur ℚ mu.conjugate)) (totalLyndon ℚ) *
            totalH ℚ) := by rw [hpow]

private theorem skewPlethysm_stableSchur_conjugate_eq_sum {d : ℕ} (lam : d.Partition) :
    adjPlethysmCompleted ℚ (totalLyndon ℚ) totalLyndon_coeff_zero
        (adjMulTotalH ℚ (DirectSum.of _ d (stableSchur ℚ lam.conjugate))) =
      ∑ ν ∈ diagramsOfCardLE d,
        psumPartAdjOp ℚ ν (DirectSum.of _ d (stableSchur ℚ lam.conjugate)) *
          lyndonSkewImage ℚ ν := by
  dsimp only [lyndonSkewImage]
  rw [adjPlethysmCompleted_totalLyndon, comul_adjMulTotalH_lTensor,
    comul_eq_sum_diagramsOfCardLE_psumPartAdjOp (D := d)
      (DirectSum.of _ d (stableSchur ℚ lam.conjugate)) (fun k hk ↦ by
        rw [DirectSum.of_eq_of_ne _ _ _ (by omega)]),
    map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [LinearMap.lTensor_tmul, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply]
  rfl

private theorem antipode_term_nu_eq_sum_range {d : ℕ} (lam : d.Partition)
    {ν : YoungDiagram} (hν : ν ∈ diagramsOfCardLE d) :
    (-1 : ℚ) ^ d • antipodeAlgEquiv ℚ
      (psumPartAdjOp ℚ ν (DirectSum.of _ d (stableSchur ℚ lam.conjugate)) *
        lyndonSkewImage ℚ ν) =
    ∑ i ∈ Finset.range (d + 1),
      if i ≤ ν.card then
        ∑ α : (ν.card - i).Partition,
          ((-1 : ℚ) ^ ν.colLen 0 * (ν.rowLens.prod : ℚ) *
            (stablePsumBasis ℚ (ν.card - i)).repr
              (antipodeAlgEquiv ℚ (lyndonSkewImage ℚ ν) (ν.card - i)) α) •
            diffOpTerm (ofPartition α) ν (DirectSum.of _ d (stableSchur ℚ lam))
      else 0 := by
  classical
  have hνd : ν.card ≤ d := mem_diagramsOfCardLE.mp hν
  rw [map_mul, mul_comm, ← mul_smul_comm,
    antipodeAlgEquiv_psumPartAdjOp_stableSchur_conjugate]
  have hSj_exp : antipodeAlgEquiv ℚ (lyndonSkewImage ℚ ν) =
      ∑ a ∈ Finset.range (ν.card + 1), ∑ α : a.Partition,
        ((stablePsumBasis ℚ a).repr (antipodeAlgEquiv ℚ (lyndonSkewImage ℚ ν) a) α) •
          DirectSum.of _ a (stablePsumPartBases ℚ α) :=
    symmetricFunction_eq_sum_psumPart_of_le (antipodeAlgEquiv ℚ (lyndonSkewImage ℚ ν))
      (fun a ha ↦ antipodeAlgEquiv_lyndonSkewImage_apply_eq_zero_of_two_mul_lt ν (by omega))
  conv_lhs => rw [hSj_exp, Finset.sum_mul]
  symm
  rw [← Finset.sum_subset (s₁ := Finset.range (ν.card + 1)) (s₂ := Finset.range (d + 1))
    (Finset.range_mono (Nat.succ_le_succ hνd))]
  · rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha_le : a ≤ ν.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have h_i : ν.card + 1 - 1 - a ≤ ν.card := by omega
    simp only [h_i, ↓reduceIte]
    have hsub_a : ν.card - (ν.card + 1 - 1 - a) = a := by omega
    rw [hsub_a, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [diffOpTerm_def, mul_apply_eq_comp, psumPartMulOp_apply,
      psumPartAdjOp_eq_prod_smul_psumPartDerivOp, LinearMap.smul_apply,
      of_stablePsumPart_shapePartition_ofPartition]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  · intro i hi hi_not
    rw [Finset.mem_range] at hi hi_not
    simp only [show ¬ i ≤ ν.card by omega, ↓reduceIte]

/-- **Proposition 3.3**: for every partition $\lambda \vdash d$,
$\tilde{s}_\lambda = \sum_{i = 0}^d D_i(s_\lambda)$. -/
theorem stableCharSymm_eq_sum_stableCharDiffOp {d : ℕ} (lam : d.Partition) :
    stableCharSymm ℚ lam =
      ∑ i ∈ Finset.range (d + 1),
        stableCharDiffOp i (DirectSum.of _ d (stableSchur ℚ lam)) := by
  classical
  have hrecover : stableCharSymm ℚ lam =
      (-1 : ℚ) ^ d • antipodeAlgEquiv ℚ
        (adjPlethysmCompleted ℚ (totalLyndon ℚ) totalLyndon_coeff_zero
          (adjMulTotalH ℚ (DirectSum.of _ d (stableSchur ℚ lam.conjugate)))) := by
    have h1 := congrArg (antipodeAlgEquiv ℚ) (antipode_stableCharSymm_eq_skewPlethysm lam)
    rw [antipodeAlgEquiv_antipodeAlgEquiv, map_smul] at h1
    exact h1
  rw [hrecover, skewPlethysm_stableSchur_conjugate_eq_sum, map_sum, Finset.smul_sum,
    Finset.sum_congr rfl (fun ν hν ↦ antipode_term_nu_eq_sum_range lam hν), Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [stableCharDiffOp, LinearMap.sum_apply]
  symm
  rw [← Finset.sum_subset (s₁ := diagramsOfCardLE (min d (2 * i)))
      (s₂ := diagramsOfCardLE d)
      (fun ν hν ↦ mem_diagramsOfCardLE.mpr
        (le_trans (mem_diagramsOfCardLE.mp hν) (Nat.min_le_left _ _))),
    ← Finset.sum_subset (s₁ := diagramsOfCardLE (min d (2 * i)))
      (s₂ := diagramsOfCardLE (2 * i))
      (fun ν hν ↦ mem_diagramsOfCardLE.mpr
        (le_trans (mem_diagramsOfCardLE.mp hν) (Nat.min_le_right _ _)))]
  · refine Finset.sum_congr rfl fun ν _ ↦ ?_
    by_cases hle : i ≤ ν.card <;> simp [hle]
  · intro ν hν hnot
    have hν2i : ν.card ≤ 2 * i := mem_diagramsOfCardLE.mp hν
    have hgt : d < ν.card := by
      by_contra hled
      exact hnot (mem_diagramsOfCardLE.mpr (le_min (by omega) hν2i))
    split_ifs with hle
    · rw [LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      rw [LinearMap.smul_apply, diffOpTerm_of_eq_zero_of_lt (by omega), smul_zero]
    · rfl
  · intro ν hν hnot
    have hνd : ν.card ≤ d := mem_diagramsOfCardLE.mp hν
    have hgt : 2 * i < ν.card := by
      by_contra hle2
      exact hnot (mem_diagramsOfCardLE.mpr (le_min hνd (by omega)))
    split_ifs with hle
    · refine Finset.sum_eq_zero fun α _ ↦ ?_
      have hzero :=
        antipodeAlgEquiv_lyndonSkewImage_apply_eq_zero_of_two_mul_lt ν (a := ν.card - i) (by omega)
      rw [hzero, map_zero, Finsupp.zero_apply, mul_zero, zero_smul]
    · rfl

end DifferentialOperators

end Papers.arxiv_2112_01456

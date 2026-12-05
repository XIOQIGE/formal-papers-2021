module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bin Liu,
"Invariants and dualities of a certain parabolic group",
arXiv:2111.08281 (v1), https://arxiv.org/abs/2111.08281.
Original paper copyright (c) 2021 Bin Liu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2111_08281.Algebra
public import Papers.arxiv_2111_08281.TensorDecomposition

import TauCeti.RepresentationTheory.AsAlgebraHom

/-!
# DDHA Tensor Representations $\Xi$ and $\Xi^{(l)}$ (`arXiv:2111.08281v1`, §1.3)

This module formalizes the subset-permutation operators $x_\sigma^I$ (`subsetPermOp`) and the
tensor-space representations $\Xi$ (`ddhaRep`) and $\Xi^{(l)}$ (`levelDDHARep`,
`levelDDHANonUnitalRep`) of the degenerate double Hecke algebras $\mathcal{H}_r$ and
$\mathcal{H}_r^l$ on $\underline{V}^{\otimes r}$, from Section 1.3 of Bin Liu, *Invariants and
dualities of a certain parabolic group* (`arXiv:2111.08281v1`,
`main.tex`, lines 253–294).

## Main declarations

- `Papers.arxiv_2111_08281.sumFinEquivOfFinset`,
  `Papers.arxiv_2111_08281.shiftPerm`: canonical order-preserving splitting of `Fin r` along a
  subset $I$ and induced permutation $\varepsilon_{J, I} \in \mathfrak{S}_r$.
- `Papers.arxiv_2111_08281.subsetPermEmb`,
  `Papers.arxiv_2111_08281.subsetPermOp`: embedding
  $\mathfrak{S}_l \hookrightarrow \mathfrak{S}_r$ and operator $x_\sigma^I$ acting on
  $\underline{V}_I^{\otimes r}$ and annihilating all other summands.
- `Papers.arxiv_2111_08281.ddhaRep`: representation $\Xi : \mathcal{H}_r \to_a
  \mathrm{End}_k(\underline{V}^{\otimes r})$ (Lemma 1.1).
- `Papers.arxiv_2111_08281.levelProjLinear`,
  `Papers.arxiv_2111_08281.levelSubspaceEndToEnd`,
  `Papers.arxiv_2111_08281.levelDDHARep`,
  `Papers.arxiv_2111_08281.levelDDHANonUnitalRep`: level projections and representations
  $\Xi^{(l)}$ of $\mathcal{H}_r^l$ on $\underline{V}_l^{\otimes r}$ and $\underline{V}^{\otimes r}$.

## Source correspondence

- `main.tex` (`arXiv:2111.08281v1`, §1.3 lines 253–294):
  - Lines 253–257 ($x_\sigma^I$): `subsetPermEmb`, `subsetPermOp`.
  - Lemma 1.1 (`\label{rep}`, lines 261–272): `ddhaRep`, `ddhaRep_comp_symGroupHom`, `ddhaRep_x`,
    `ddhaRep_x_comp_subtype`, `ddhaRep_x_apply_of_mem_levelSubspace_ne`.
  - Remark 1.2 & lines 274–293 ($\Xi^{(l)}$): `ddhaRep_fromLevel_mem_levelSubspace`,
    `levelDDHARep`, `levelDDHANonUnitalRep`.
-/

@[expose] public section

open scoped _root_.TensorProduct Nat

namespace Papers.arxiv_2111_08281

/-! ### 1. Subset Permutations and `subsetPermOp` -/

section SubsetPermutations

/-- Splitting equivalence `Fin l ⊕ Fin (r - l) ≃ Fin r` induced by an $l$-element subset `I` and
its complement `Iᶜ`, ordered increasingly on each piece. -/
def sumFinEquivOfFinset {r l : ℕ} (I : Finset (Fin r)) (hI : I.card = l) :
    Fin l ⊕ Fin (r - l) ≃ Fin r where
  toFun := Sum.elim (I.orderEmbOfFin hI)
    (Iᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hI]))
  invFun i :=
    if hi : i ∈ I then Sum.inl ((I.orderIsoOfFin hI).symm ⟨i, hi⟩)
    else Sum.inr ((Iᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, hI])).symm
      ⟨i, Finset.mem_compl.mpr hi⟩)
  left_inv x := by
    rcases x with k | k
    · dsimp
      rw [dite_eq_left (I.orderEmbOfFin_mem hI k)]
      congr 1
      exact (I.orderIsoOfFin hI).symm_apply_apply k
    · dsimp
      have hnot : Iᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hI]) k ∉ I := by
        simpa [Finset.mem_compl] using Iᶜ.orderEmbOfFin_mem
          (by rw [Finset.card_compl, Fintype.card_fin, hI]) k
      rw [dite_eq_right hnot]
      congr 1
      exact (Iᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, hI])).symm_apply_apply k
  right_inv i := by
    by_cases hi : i ∈ I
    · dsimp
      rw [dite_eq_left hi, Sum.elim_inl, ← Finset.coe_orderIsoOfFin_apply]
      exact congrArg Subtype.val ((I.orderIsoOfFin hI).apply_symm_apply ⟨i, hi⟩)
    · dsimp
      rw [dite_eq_right hi, Sum.elim_inr, ← Finset.coe_orderIsoOfFin_apply]
      exact congrArg Subtype.val ((Iᶜ.orderIsoOfFin
        (by rw [Finset.card_compl, Fintype.card_fin, hI])).apply_symm_apply
          ⟨i, Finset.mem_compl.mpr hi⟩)

@[simp]
theorem sumFinEquivOfFinset_inl {r l : ℕ} (I : Finset (Fin r)) (hI : I.card = l) (k : Fin l) :
    sumFinEquivOfFinset I hI (Sum.inl k) = I.orderEmbOfFin hI k := rfl

@[simp]
theorem sumFinEquivOfFinset_inr {r l : ℕ} (I : Finset (Fin r)) (hI : I.card = l)
    (k : Fin (r - l)) :
    sumFinEquivOfFinset I hI (Sum.inr k) =
      Iᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hI]) k := rfl

/-- Canonical permutation `shiftPerm I J hI hJ : Equiv.Perm (Fin r)` carrying `I` to `J` in
increasing order when `I.card = J.card = l`. -/
def shiftPerm {r l : ℕ} (I J : Finset (Fin r)) (hI : I.card = l) (hJ : J.card = l) :
    Equiv.Perm (Fin r) :=
  (sumFinEquivOfFinset I hI).symm.trans (sumFinEquivOfFinset J hJ)

@[simp]
theorem shiftPerm_self {r l : ℕ} (I : Finset (Fin r)) (hI : I.card = l) :
    shiftPerm I I hI hI = 1 :=
  Equiv.symm_trans_self _

@[simp]
theorem shiftPerm_symm {r l : ℕ} (I J : Finset (Fin r)) (hI : I.card = l) (hJ : J.card = l) :
    (shiftPerm I J hI hJ).symm = shiftPerm J I hJ hI := rfl

@[simp]
theorem shiftPerm_inv {r l : ℕ} (I J : Finset (Fin r)) (hI : I.card = l) (hJ : J.card = l) :
    (shiftPerm I J hI hJ)⁻¹ = shiftPerm J I hJ hI := rfl

@[simp]
theorem shiftPerm_trans {r l : ℕ} (I J K : Finset (Fin r))
    (hI : I.card = l) (hJ : J.card = l) (hK : K.card = l) :
    shiftPerm J K hJ hK * shiftPerm I J hI hJ = shiftPerm I K hI hK := by
  ext i
  simp [shiftPerm, Equiv.Perm.mul_apply]

@[simp]
theorem shiftPerm_apply_orderEmbOfFin {r l : ℕ} (I J : Finset (Fin r))
    (hI : I.card = l) (hJ : J.card = l) (k : Fin l) :
    shiftPerm I J hI hJ (I.orderEmbOfFin hI k) = J.orderEmbOfFin hJ k := by
  change (sumFinEquivOfFinset J hJ)
    ((sumFinEquivOfFinset I hI).symm (sumFinEquivOfFinset I hI (Sum.inl k))) = _
  rw [(sumFinEquivOfFinset I hI).symm_apply_apply]; rfl

@[simp]
theorem map_shiftPerm {r l : ℕ} (I J : Finset (Fin r)) (hI : I.card = l) (hJ : J.card = l) :
    I.map (shiftPerm I J hI hJ).toEmbedding = J := by
  ext j
  simp only [Finset.mem_map, Equiv.toEmbedding_apply]
  refine ⟨?_, fun hj ↦ ?_⟩
  · rintro ⟨i, hi, rfl⟩
    let k : Fin l := (I.orderIsoOfFin hI).symm ⟨i, hi⟩
    have hik : i = I.orderEmbOfFin hI k := by
      rw [← Finset.coe_orderIsoOfFin_apply]
      exact (congrArg Subtype.val ((I.orderIsoOfFin hI).apply_symm_apply ⟨i, hi⟩)).symm
    rw [hik, shiftPerm_apply_orderEmbOfFin]
    exact J.orderEmbOfFin_mem hJ k
  · let k : Fin l := (J.orderIsoOfFin hJ).symm ⟨j, hj⟩
    refine ⟨I.orderEmbOfFin hI k, I.orderEmbOfFin_mem hI k, ?_⟩
    rw [shiftPerm_apply_orderEmbOfFin, ← Finset.coe_orderIsoOfFin_apply]
    exact congrArg Subtype.val ((J.orderIsoOfFin hJ).apply_symm_apply ⟨j, hj⟩)

/-- Monoid homomorphism `Equiv.Perm (Fin l) →* Equiv.Perm (Fin r)` acting via the order-preserving
embedding `I.orderEmbOfFin hI` on `I` and fixing `Iᶜ`. -/
noncomputable def subsetPermEmb {r l : ℕ} (I : Finset (Fin r)) (hI : I.card = l) :
    Equiv.Perm (Fin l) →* Equiv.Perm (Fin r) :=
  Equiv.Perm.viaEmbeddingHom (I.orderEmbOfFin hI).toEmbedding

lemma subsetPermEmb_def {r l : ℕ} (I : Finset (Fin r)) (hI : I.card = l) (σ : Equiv.Perm (Fin l)) :
    subsetPermEmb I hI σ = σ.viaEmbedding (I.orderEmbOfFin hI).toEmbedding := rfl

@[simp]
theorem subsetPermEmb_apply_orderEmbOfFin {r l : ℕ} (I : Finset (Fin r)) (hI : I.card = l)
    (σ : Equiv.Perm (Fin l)) (k : Fin l) :
    subsetPermEmb I hI σ (I.orderEmbOfFin hI k) = I.orderEmbOfFin hI (σ k) :=
  Equiv.Perm.viaEmbedding_apply σ (I.orderEmbOfFin hI).toEmbedding k

/-- Outside `I`, `subsetPermEmb I hI σ` acts as the identity. -/
theorem subsetPermEmb_apply_of_notMem {r l : ℕ} (I : Finset (Fin r)) (hI : I.card = l)
    (σ : Equiv.Perm (Fin l)) {j : Fin r} (hj : j ∉ I) :
    subsetPermEmb I hI σ j = j := by
  refine Equiv.Perm.viaEmbedding_apply_of_notMem σ (I.orderEmbOfFin hI).toEmbedding j ?_
  rintro ⟨k, hk⟩
  exact hj (hk ▸ I.orderEmbOfFin_mem hI k)

@[simp]
theorem map_subsetPermEmb {r l : ℕ} (I : Finset (Fin r)) (hI : I.card = l)
    (σ : Equiv.Perm (Fin l)) :
    I.map (subsetPermEmb I hI σ).toEmbedding = I := by
  ext j
  simp only [Finset.mem_map, Equiv.toEmbedding_apply]
  refine ⟨?_, fun hj ↦ ?_⟩
  · rintro ⟨i, hi, rfl⟩
    let k : Fin l := (I.orderIsoOfFin hI).symm ⟨i, hi⟩
    have hik : i = I.orderEmbOfFin hI k := by
      rw [← Finset.coe_orderIsoOfFin_apply]
      exact (congrArg Subtype.val ((I.orderIsoOfFin hI).apply_symm_apply ⟨i, hi⟩)).symm
    rw [hik, subsetPermEmb_apply_orderEmbOfFin]
    exact I.orderEmbOfFin_mem hI (σ k)
  · let k : Fin l := (I.orderIsoOfFin hI).symm ⟨j, hj⟩
    refine ⟨I.orderEmbOfFin hI (σ⁻¹ k), I.orderEmbOfFin_mem hI _, ?_⟩
    have hss : σ (σ⁻¹ k) = k := Equiv.apply_symm_apply σ k
    rw [subsetPermEmb_apply_orderEmbOfFin, hss, ← Finset.coe_orderIsoOfFin_apply]
    exact congrArg Subtype.val ((I.orderIsoOfFin hI).apply_symm_apply ⟨j, hj⟩)

/-- The order embedding of `firstFinset r l` coincides with `Fin.castLEOrderEmb`. -/
theorem orderEmbOfFin_firstFinset {r l : ℕ} (hl : l ≤ r) :
    (firstFinset r l).orderEmbOfFin (card_firstFinset_of_le hl) = Fin.castLEOrderEmb hl :=
  (Finset.orderEmbOfFin_unique' (card_firstFinset_of_le hl) fun x ↦
    (mem_firstFinset_iff).mpr x.isLt).symm

/-- On `firstFinset r l`, `subsetPermEmb` agrees with `Equiv.Perm.viaEmbedding` along
`Fin.castLEEmb`. -/
theorem subsetPermEmb_firstFinset {r l : ℕ} (hl : l ≤ r) (σ : Equiv.Perm (Fin l)) :
    subsetPermEmb (firstFinset r l) (card_firstFinset_of_le hl) σ =
      σ.viaEmbedding (Fin.castLEEmb hl) := by
  rw [subsetPermEmb_def, orderEmbOfFin_firstFinset hl]; rfl

/-- When `i.1 + 1 < l`, `TauCeti.BraidGroup.transposition i` is the embedded transposition
`castTransposition i hi` on `firstFinset r l`. -/
theorem transposition_eq_subsetPermEmb_firstFinset_of_lt {r l : ℕ} (hl : l ≤ r)
    {i : Fin (r - 1)} (hi : i.1 + 1 < l) :
    TauCeti.BraidGroup.transposition i =
      subsetPermEmb (firstFinset r l) (card_firstFinset_of_le hl) (castTransposition i hi) := by
  rw [subsetPermEmb_firstFinset hl]
  ext x
  by_cases hx : x.1 < l
  · let x' : Fin l := ⟨x.1, hx⟩
    have hx' : x = Fin.castLEEmb hl x' := Fin.ext rfl
    conv_rhs => rw [hx', Equiv.Perm.viaEmbedding_apply]
    simp only [Fin.castLEEmb_apply, Fin.val_castLE]
    rw [TauCeti.BraidGroup.val_transposition_apply, val_castTransposition_apply]
  · have hnot : x ∉ Set.range (Fin.castLEEmb hl) := by
      rintro ⟨a, rfl⟩; exact hx a.isLt
    rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ x hnot,
      TauCeti.BraidGroup.val_transposition_apply]
    split_ifs <;> omega

/-- When `l < i.1 + 1`, `TauCeti.BraidGroup.transposition i` commutes with every permutation in
`subsetPermEmb (firstFinset r l)`. -/
theorem commute_transposition_subsetPermEmb_firstFinset_of_gt {r l : ℕ} (hl : l ≤ r)
    {i : Fin (r - 1)} (hi : l < i.1 + 1) (σ : Equiv.Perm (Fin l)) :
    Commute (TauCeti.BraidGroup.transposition i)
      (subsetPermEmb (firstFinset r l) (card_firstFinset_of_le hl) σ) := by
  rw [Commute, SemiconjBy, subsetPermEmb_firstFinset hl]
  ext x
  simp only [Equiv.Perm.mul_apply]
  by_cases hx : x.1 < l
  · let x' : Fin l := ⟨x.1, hx⟩
    have hx' : x = Fin.castLEEmb hl x' := Fin.ext rfl
    have h1 : TauCeti.BraidGroup.transposition i x = x := by
      rw [hx']; exact transposition_apply_castLE_of_gt hl hi x'
    have h2 : TauCeti.BraidGroup.transposition i (σ.viaEmbedding (Fin.castLEEmb hl) x) =
        σ.viaEmbedding (Fin.castLEEmb hl) x := by
      rw [hx', Equiv.Perm.viaEmbedding_apply]
      exact transposition_apply_castLE_of_gt hl hi (σ x')
    rw [h1, h2]
  · have hnot : x ∉ Set.range (Fin.castLEEmb hl) := by
      rintro ⟨a, rfl⟩; exact hx a.isLt
    have hnotτ : TauCeti.BraidGroup.transposition i x ∉ Set.range (Fin.castLEEmb hl) := by
      rintro ⟨a, ha⟩
      have hval := congrArg Fin.val ha
      rw [Fin.castLEEmb_apply, Fin.val_castLE,
        TauCeti.BraidGroup.val_transposition_apply] at hval
      split_ifs at hval <;> omega
    rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ x hnot,
      Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hnotτ]

end SubsetPermutations

section SubsetPermOperators

variable (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] {r : ℕ}

/-- The subset-permutation operator $x_\sigma^I \in \mathrm{End}_k(\underline{V}^{\otimes r})$,
acting as $\Psi(\sigma_I)$ on $\underline{V}_I^{\otimes r}$ and $0$ on $\underline{V}_J^{\otimes r}$
for $J \neq I$. -/
noncomputable def subsetPermOp {l : ℕ} (I : Finset (Fin r)) (hI : I.card = l)
    (σ : Equiv.Perm (Fin l)) : Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V) :=
  psiRep k V r (subsetPermEmb I hI σ) * setProj k V r I

lemma subsetPermOp_def {l : ℕ} (I : Finset (Fin r)) (hI : I.card = l) (σ : Equiv.Perm (Fin l)) :
    subsetPermOp k V I hI σ = psiRep k V r (subsetPermEmb I hI σ) * setProj k V r I := rfl

variable {k V}

/-- `psiRep k V r (subsetPermEmb I hI σ)` commutes with `setProj k V r I`. -/
theorem commute_psiRep_subsetPermEmb_setProj {l : ℕ} (I : Finset (Fin r)) (hI : I.card = l)
    (σ : Equiv.Perm (Fin l)) :
    Commute (psiRep k V r (subsetPermEmb I hI σ)) (setProj k V r I) := by
  change psiRep k V r (subsetPermEmb I hI σ) * setProj k V r I =
    setProj k V r I * psiRep k V r (subsetPermEmb I hI σ)
  rw [psiRep_mul_setProj, map_subsetPermEmb]

@[simp]
theorem subsetPermOp_one {l : ℕ} (I : Finset (Fin r)) (hI : I.card = l) :
    subsetPermOp k V I hI 1 = setProj k V r I := by
  rw [subsetPermOp_def, map_one, map_one, one_mul]

@[simp]
theorem subsetPermOp_mul {l : ℕ} (I : Finset (Fin r)) (hI : I.card = l)
    (σ μ : Equiv.Perm (Fin l)) :
    subsetPermOp k V I hI σ * subsetPermOp k V I hI μ = subsetPermOp k V I hI (σ * μ) := by
  rw [subsetPermOp_def, subsetPermOp_def, subsetPermOp_def, mul_assoc,
    ← mul_assoc (setProj k V r I), ← (commute_psiRep_subsetPermEmb_setProj I hI μ).eq,
    mul_assoc, setProj_mul_self, ← mul_assoc, ← map_mul, ← map_mul]

@[simp]
theorem subsetPermOp_mul_setProj {l : ℕ} (I : Finset (Fin r)) (hI : I.card = l)
    (σ : Equiv.Perm (Fin l)) :
    subsetPermOp k V I hI σ * setProj k V r I = subsetPermOp k V I hI σ := by
  rw [subsetPermOp_def, mul_assoc, setProj_mul_self]

@[simp]
theorem setProj_mul_subsetPermOp {l : ℕ} (I : Finset (Fin r)) (hI : I.card = l)
    (σ : Equiv.Perm (Fin l)) :
    setProj k V r I * subsetPermOp k V I hI σ = subsetPermOp k V I hI σ := by
  rw [subsetPermOp_def, ← mul_assoc, ← (commute_psiRep_subsetPermEmb_setProj I hI σ).eq,
    mul_assoc, setProj_mul_self]

/-- Multiplying `subsetPermOp k V I hI σ` on the right by `setProj k V r J` for `I ≠ J` yields `0`.
-/
theorem subsetPermOp_mul_setProj_of_ne {l : ℕ} {I J : Finset (Fin r)} (hI : I.card = l)
    (hIJ : I ≠ J) (σ : Equiv.Perm (Fin l)) :
    subsetPermOp k V I hI σ * setProj k V r J = 0 := by
  rw [subsetPermOp_def, mul_assoc, setProj_mul_of_ne k V r hIJ, mul_zero]

/-- Multiplying `setProj k V r J` on the left by `subsetPermOp k V I hI σ` for `J ≠ I` yields `0`.
-/
theorem setProj_mul_subsetPermOp_of_ne {l : ℕ} {I J : Finset (Fin r)} (hI : I.card = l)
    (hJI : J ≠ I) (σ : Equiv.Perm (Fin l)) :
    setProj k V r J * subsetPermOp k V I hI σ = 0 := by
  rw [subsetPermOp_def, (commute_psiRep_subsetPermEmb_setProj I hI σ).eq, ← mul_assoc,
    setProj_mul_of_ne k V r hJI, zero_mul]

/-- Operators `subsetPermOp` on distinct slot subsets multiply to `0`. -/
theorem subsetPermOp_mul_of_ne {l₁ l₂ : ℕ} {I₁ I₂ : Finset (Fin r)}
    (hI₁ : I₁.card = l₁) (hI₂ : I₂.card = l₂) (hne : I₁ ≠ I₂)
    (σ₁ : Equiv.Perm (Fin l₁)) (σ₂ : Equiv.Perm (Fin l₂)) :
    subsetPermOp k V I₁ hI₁ σ₁ * subsetPermOp k V I₂ hI₂ σ₂ = 0 := by
  rw [← subsetPermOp_mul_setProj I₁ hI₁ σ₁, ← setProj_mul_subsetPermOp I₂ hI₂ σ₂, mul_assoc,
    ← mul_assoc (setProj k V r I₁), setProj_mul_of_ne k V r hne, zero_mul, mul_zero]

@[simp]
theorem subsetPermOp_mul_levelProj {l : ℕ} (I : Finset (Fin r)) (hI : I.card = l)
    (σ : Equiv.Perm (Fin l)) :
    subsetPermOp k V I hI σ * levelProj k V r l = subsetPermOp k V I hI σ := by
  classical
  rw [levelProj_def, Finset.mul_sum]
  have hterm : ∀ J ∈ Finset.powersetCard l (Finset.univ : Finset (Fin r)),
      subsetPermOp k V I hI σ * setProj k V r J =
        if J = I then subsetPermOp k V I hI σ else 0 := fun J _ ↦ by
    by_cases hJI : J = I
    · subst hJI; simp
    · simp [hJI, subsetPermOp_mul_setProj_of_ne hI (Ne.symm hJI)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI⟩)]

@[simp]
theorem levelProj_mul_subsetPermOp {l : ℕ} (I : Finset (Fin r)) (hI : I.card = l)
    (σ : Equiv.Perm (Fin l)) :
    levelProj k V r l * subsetPermOp k V I hI σ = subsetPermOp k V I hI σ := by
  classical
  rw [levelProj_def, Finset.sum_mul]
  have hterm : ∀ J ∈ Finset.powersetCard l (Finset.univ : Finset (Fin r)),
      setProj k V r J * subsetPermOp k V I hI σ =
        if J = I then subsetPermOp k V I hI σ else 0 := fun J _ ↦ by
    by_cases hJI : J = I
    · subst hJI; simp
    · simp [hJI, setProj_mul_subsetPermOp_of_ne hI hJI]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI⟩)]

/-- Right multiplication of `subsetPermOp k V I hI σ` by a distinct-level projection gives `0`. -/
theorem subsetPermOp_mul_levelProj_of_ne {l m : ℕ} (I : Finset (Fin r)) (hI : I.card = l)
    (hm : m ≠ l) (σ : Equiv.Perm (Fin l)) :
    subsetPermOp k V I hI σ * levelProj k V r m = 0 := by
  rw [← subsetPermOp_mul_levelProj I hI σ, mul_assoc, levelProj_mul_of_ne k V r hm.symm, mul_zero]

/-- Left multiplication of `subsetPermOp k V I hI σ` by a distinct-level projection gives `0`. -/
theorem levelProj_mul_subsetPermOp_of_ne {l m : ℕ} (I : Finset (Fin r)) (hI : I.card = l)
    (hm : m ≠ l) (σ : Equiv.Perm (Fin l)) :
    levelProj k V r m * subsetPermOp k V I hI σ = 0 := by
  rw [← levelProj_mul_subsetPermOp I hI σ, ← mul_assoc, levelProj_mul_of_ne k V r hm, zero_mul]

/-- The image of `subsetPermOp k V I hI σ` lies inside `levelSubspace k V r l`. -/
theorem subsetPermOp_apply_mem_levelSubspace {l : ℕ} (I : Finset (Fin r)) (hI : I.card = l)
    (σ : Equiv.Perm (Fin l)) (v : ⨂[k] _ : Fin r, EnhancedSpace k V) :
    subsetPermOp k V I hI σ v ∈ levelSubspace k V r l := by
  rw [mem_levelSubspace_iff_levelProj_eq_self, ← mul_apply_eq_comp, levelProj_mul_subsetPermOp]

/-- When `l < i.1 + 1`, `psiRep` of transposition `i` fixes `setProj k V r (firstFinset r l)`
on the left. -/
theorem psiRep_transposition_mul_setProj_firstFinset_of_gt {l : ℕ} (hl : l ≤ r)
    {i : Fin (r - 1)} (hi : l < i.1 + 1) :
    psiRep k V r (TauCeti.BraidGroup.transposition i) * setProj k V r (firstFinset r l) =
      setProj k V r (firstFinset r l) := by
  classical
  let τ := TauCeti.BraidGroup.transposition i
  have hτinv : τ.symm = τ :=
    inv_eq_of_mul_eq_one_right (TauCeti.BraidGroup.transposition_mul_self i)
  ext x
  change psiRep k V r τ (setProj k V r (firstFinset r l) (PiTensorProduct.tprod k x)) =
    setProj k V r (firstFinset r l) (PiTensorProduct.tprod k x)
  rw [setProj_tprod]
  let c : Fin r → k := fun j ↦ if j ∈ firstFinset r l then 1 else (x j).etaCoeff
  let u : Fin r → EnhancedSpace k V := fun j ↦
    if j ∈ firstFinset r l then ofVec k V (x j).vec else eta k V
  have hsplit : (fun j : Fin r ↦ if j ∈ firstFinset r l then projVec k V (x j)
      else projEta k V (x j)) = fun j : Fin r ↦ c j • u j := by
    funext j; by_cases hj : j ∈ firstFinset r l
    · simp only [c, u, hj, ite_true, one_smul]; rfl
    · simp only [c, u, hj, ite_false]; ext <;> simp
  rw [hsplit, (PiTensorProduct.tprod k).map_smul_univ, map_smul, permTensorRep_apply,
    LinearEquiv.coe_toLinearMap, PiTensorProduct.reindex_tprod]
  congr 1; congr 1; funext j
  rw [hτinv]
  by_cases hj : j ∈ firstFinset r l
  · have hfix : τ j = j := by
      have hj' : j = Fin.castLE hl ⟨j.1, (mem_firstFinset_iff).mp hj⟩ := Fin.ext rfl
      rw [hj']; exact transposition_apply_castLE_of_gt hl hi _
    rw [hfix]
  · have hnot : τ j ∉ firstFinset r l := by
      intro hmem
      have hj' : τ j = Fin.castLE hl ⟨(τ j).1, (mem_firstFinset_iff).mp hmem⟩ := Fin.ext rfl
      have hfix := transposition_apply_castLE_of_gt hl hi ⟨(τ j).1, (mem_firstFinset_iff).mp hmem⟩
      rw [← hj'] at hfix
      have hsq : τ (τ j) = j := by
        change (τ * τ) j = j
        rw [TauCeti.BraidGroup.transposition_mul_self, Equiv.Perm.one_apply]
      rw [hfix] at hsq
      exact hj (hsq ▸ hmem)
    simp only [u, ite_eq_right hj, ite_eq_right hnot]

/-- When `l < i.1 + 1`, `psiRep` of transposition `i` fixes `setProj k V r (firstFinset r l)`
on the right. -/
theorem setProj_firstFinset_mul_psiRep_transposition_of_gt {l : ℕ} (hl : l ≤ r)
    {i : Fin (r - 1)} (hi : l < i.1 + 1) :
    setProj k V r (firstFinset r l) * psiRep k V r (TauCeti.BraidGroup.transposition i) =
      setProj k V r (firstFinset r l) := by
  let τ := TauCeti.BraidGroup.transposition i
  have hmap : (firstFinset r l).map τ.toEmbedding = firstFinset r l := by
    ext j
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    refine ⟨?_, fun hj ↦ ?_⟩
    · rintro ⟨a, ha, rfl⟩
      have ha' : a = Fin.castLE hl ⟨a.1, (mem_firstFinset_iff).mp ha⟩ := Fin.ext rfl
      rw [ha', transposition_apply_castLE_of_gt hl hi]; exact ha
    · refine ⟨j, hj, ?_⟩
      have hj' : j = Fin.castLE hl ⟨j.1, (mem_firstFinset_iff).mp hj⟩ := Fin.ext rfl
      rw [hj', transposition_apply_castLE_of_gt hl hi]
  calc setProj k V r (firstFinset r l) * psiRep k V r τ
      = setProj k V r ((firstFinset r l).map τ.toEmbedding) * psiRep k V r τ := by rw [hmap]
    _ = psiRep k V r τ * setProj k V r (firstFinset r l) :=
        (psiRep_mul_setProj k V r τ (firstFinset r l)).symm
    _ = setProj k V r (firstFinset r l) :=
        psiRep_transposition_mul_setProj_firstFinset_of_gt hl hi

/-- Left absorption relation for `subsetPermOp` on `firstFinset r l` when `i.1 + 1 < l`. -/
theorem psiRep_transposition_mul_subsetPermOp_firstFinset_of_lt {l : ℕ} (hl : l ≤ r)
    {i : Fin (r - 1)} (hi : i.1 + 1 < l) (σ : Equiv.Perm (Fin l)) :
    psiRep k V r (TauCeti.BraidGroup.transposition i) *
        subsetPermOp k V (firstFinset r l) (card_firstFinset_of_le hl) σ =
      subsetPermOp k V (firstFinset r l) (card_firstFinset_of_le hl)
        (castTransposition i hi * σ) := by
  rw [subsetPermOp_def, subsetPermOp_def, ← mul_assoc, ← map_mul,
    transposition_eq_subsetPermEmb_firstFinset_of_lt hl hi, ← map_mul]

/-- Right absorption relation for `subsetPermOp` on `firstFinset r l` when `i.1 + 1 < l`. -/
theorem subsetPermOp_firstFinset_mul_psiRep_transposition_of_lt {l : ℕ} (hl : l ≤ r)
    {i : Fin (r - 1)} (hi : i.1 + 1 < l) (σ : Equiv.Perm (Fin l)) :
    subsetPermOp k V (firstFinset r l) (card_firstFinset_of_le hl) σ *
        psiRep k V r (TauCeti.BraidGroup.transposition i) =
      subsetPermOp k V (firstFinset r l) (card_firstFinset_of_le hl)
        (σ * castTransposition i hi) := by
  rw [subsetPermOp_def, subsetPermOp_def,
    (commute_psiRep_subsetPermEmb_setProj (firstFinset r l) (card_firstFinset_of_le hl) σ).eq,
    mul_assoc, ← map_mul, transposition_eq_subsetPermEmb_firstFinset_of_lt hl hi, ← map_mul,
    ← (commute_psiRep_subsetPermEmb_setProj (firstFinset r l)
      (card_firstFinset_of_le hl) (σ * castTransposition i hi)).eq]

/-- Left fixation relation for `subsetPermOp` on `firstFinset r l` when `l < i.1 + 1`. -/
theorem psiRep_transposition_mul_subsetPermOp_firstFinset_of_gt {l : ℕ} (hl : l ≤ r)
    {i : Fin (r - 1)} (hi : l < i.1 + 1) (σ : Equiv.Perm (Fin l)) :
    psiRep k V r (TauCeti.BraidGroup.transposition i) *
        subsetPermOp k V (firstFinset r l) (card_firstFinset_of_le hl) σ =
      subsetPermOp k V (firstFinset r l) (card_firstFinset_of_le hl) σ := by
  rw [subsetPermOp_def, ← mul_assoc, ← map_mul,
    (commute_transposition_subsetPermEmb_firstFinset_of_gt hl hi σ).eq, map_mul, mul_assoc,
    psiRep_transposition_mul_setProj_firstFinset_of_gt hl hi]

/-- Right fixation relation for `subsetPermOp` on `firstFinset r l` when `l < i.1 + 1`. -/
theorem subsetPermOp_firstFinset_mul_psiRep_transposition_of_gt {l : ℕ} (hl : l ≤ r)
    {i : Fin (r - 1)} (hi : l < i.1 + 1) (σ : Equiv.Perm (Fin l)) :
    subsetPermOp k V (firstFinset r l) (card_firstFinset_of_le hl) σ *
        psiRep k V r (TauCeti.BraidGroup.transposition i) =
      subsetPermOp k V (firstFinset r l) (card_firstFinset_of_le hl) σ := by
  rw [subsetPermOp_def, mul_assoc, setProj_firstFinset_mul_psiRep_transposition_of_gt hl hi]

/-- `phiRep k V r (glEmbed k V g)` commutes with every `subsetPermOp`. -/
theorem commute_phiRep_glEmbed_subsetPermOp {l : ℕ} (g : LinearMap.GeneralLinearGroup k V)
    (I : Finset (Fin r)) (hI : I.card = l) (σ : Equiv.Perm (Fin l)) :
    Commute (phiRep k V r (glEmbed k V g)) (subsetPermOp k V I hI σ) := by
  rw [subsetPermOp_def]
  exact Commute.mul_right
    (commute_permTensorRep_glTensorPowerRep k (EnhancedSpace k V) r _ (glEmbed k V g)).symm
    (commute_phiRep_glEmbed_setProj k V r g I)

/-- `phiRep k V r (gmEmbed k V c)` commutes with every `subsetPermOp`. -/
theorem commute_phiRep_gmEmbed_subsetPermOp {l : ℕ} (c : kˣ)
    (I : Finset (Fin r)) (hI : I.card = l) (σ : Equiv.Perm (Fin l)) :
    Commute (phiRep k V r (gmEmbed k V c)) (subsetPermOp k V I hI σ) := by
  rw [subsetPermOp_def]
  refine Commute.mul_right
    (commute_permTensorRep_glTensorPowerRep k (EnhancedSpace k V) r _ (gmEmbed k V c)).symm ?_
  change phiRep k V r (gmEmbed k V c) * setProj k V r I =
    setProj k V r I * phiRep k V r (gmEmbed k V c)
  rw [phiRep_gmEmbed_mul_setProj, setProj_mul_phiRep_gmEmbed]

/-- `setSubspaceFirstEquiv` intertwines `permTensorRep k V l` with `subsetPermOp` on
`firstFinset r l`. -/
theorem coe_setSubspaceFirstEquiv_subsetPermOp {l : ℕ} (hl : l ≤ r)
    (σ : Equiv.Perm (Fin l)) (t : ⨂[k] _ : Fin l, V) :
    (setSubspaceFirstEquiv k V r l hl (permTensorRep k V l σ t) :
        ⨂[k] _ : Fin r, EnhancedSpace k V) =
      subsetPermOp k V (firstFinset r l) (card_firstFinset_of_le hl) σ
        (setSubspaceFirstEquiv k V r l hl t : ⨂[k] _ : Fin r, EnhancedSpace k V) := by
  rw [coe_setSubspaceFirstEquiv_permTensorRep, ← subsetPermEmb_firstFinset hl σ, subsetPermOp_def,
    mul_apply_eq_comp]
  have hproj : setProj k V r (firstFinset r l)
      (setSubspaceFirstEquiv k V r l hl t : ⨂[k] _ : Fin r, EnhancedSpace k V) =
      (setSubspaceFirstEquiv k V r l hl t : ⨂[k] _ : Fin r, EnhancedSpace k V) :=
    (mem_setSubspace_iff_setProj_eq_self k V r).mp (setSubspaceFirstEquiv k V r l hl t).2
  rw [hproj]

end SubsetPermOperators

/-! ### 2. Representations $\Xi$ and $\Xi^{(l)}$ of $\mathcal{H}_r$ and $\mathcal{H}_r^l$ -/

section DDHARepresentation

variable (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] (r : ℕ)

/-- Tensor-space representation
$\Xi : \mathcal{H}_r \to_a \mathrm{End}_k(\underline{V}^{\otimes r})$ over any commutative ring
$k$. -/
noncomputable def ddhaRep :
    DDHA k r →ₐ[k] Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V) :=
  DDHA.liftOfPermHom (psiRep k V r)
    (fun l σ ↦ subsetPermOp k V (firstFinset r l.1)
      (card_firstFinset_of_le (Nat.lt_succ_iff.mp l.2)) σ)
    (fun l σ μ ↦ subsetPermOp_mul _ _ σ μ)
    (fun {l _} hi σ ↦ psiRep_transposition_mul_subsetPermOp_firstFinset_of_lt
      (Nat.lt_succ_iff.mp l.2) hi σ)
    (fun {l _} hi σ ↦ subsetPermOp_firstFinset_mul_psiRep_transposition_of_lt
      (Nat.lt_succ_iff.mp l.2) hi σ)
    (fun {l _} hi σ ↦ psiRep_transposition_mul_subsetPermOp_firstFinset_of_gt
      (Nat.lt_succ_iff.mp l.2) hi σ)
    (fun {l _} hi σ ↦ subsetPermOp_firstFinset_mul_psiRep_transposition_of_gt
      (Nat.lt_succ_iff.mp l.2) hi σ)
    (fun {l m} hne δ γ ↦ subsetPermOp_mul_of_ne
      (card_firstFinset_of_le (Nat.lt_succ_iff.mp l.2))
      (card_firstFinset_of_le (Nat.lt_succ_iff.mp m.2))
      (fun heq ↦ hne <| Fin.ext <| by
        have hcard := congrArg Finset.card heq
        rwa [card_firstFinset_of_le (Nat.lt_succ_iff.mp l.2),
          card_firstFinset_of_le (Nat.lt_succ_iff.mp m.2)] at hcard)
      δ γ)

variable {k V r}

@[simp]
theorem ddhaRep_s (i : Fin (r - 1)) :
    ddhaRep k V r (DDHA.s i) = psiRep k V r (TauCeti.BraidGroup.transposition i) :=
  DDHA.liftOfPermHom_s _ _ _ _ _ _ _ _ i

@[simp]
theorem ddhaRep_permHom (τ : Equiv.Perm (Fin r)) :
    ddhaRep k V r (DDHA.permHom τ) = psiRep k V r τ :=
  DDHA.liftOfPermHom_permHom _ _ _ _ _ _ _ _ τ

@[simp]
theorem ddhaRep_comp_symGroupHom :
    (ddhaRep k V r).comp DDHA.symGroupHom = (psiRep k V r).asAlgebraHom :=
  DDHA.liftOfPermHom_comp_symGroupHom _ _ _ _ _ _ _ _

@[simp]
theorem ddhaRep_x (l : Fin (r + 1)) (σ : Equiv.Perm (Fin l.1)) :
    ddhaRep k V r (DDHA.x l σ) =
      subsetPermOp k V (firstFinset r l.1) (card_firstFinset_of_le (Nat.lt_succ_iff.mp l.2)) σ :=
  DDHA.liftOfPermHom_x _ _ _ _ _ _ _ _ l σ

/-- Restricted to $\underline{V}_m^{\otimes r}$ for $m \neq l$, $\Xi(\mathbf{x}_\sigma^{(l)})$
vanishes. -/
theorem ddhaRep_x_apply_of_mem_levelSubspace_ne {l : Fin (r + 1)} {m : ℕ} (hm : m ≠ l.1)
    (σ : Equiv.Perm (Fin l.1)) {v : ⨂[k] _ : Fin r, EnhancedSpace k V}
    (hv : v ∈ levelSubspace k V r m) :
    ddhaRep k V r (DDHA.x l σ) v = 0 := by
  rw [ddhaRep_x, ← (mem_levelSubspace_iff_levelProj_eq_self k V r).mp hv, ← mul_apply_eq_comp,
    subsetPermOp_mul_levelProj_of_ne _ _ hm, LinearMap.zero_apply]

/-- Restricted to $\underline{V}_l^{\otimes r}$, $\Xi(\mathbf{x}_\sigma^{(l)})$ agrees with
$x_\sigma^{\underline{l}}$. -/
theorem ddhaRep_x_comp_subtype (l : Fin (r + 1)) (σ : Equiv.Perm (Fin l.1)) :
    (ddhaRep k V r (DDHA.x l σ)).comp (levelSubspace k V r l.1).subtype =
      (subsetPermOp k V (firstFinset r l.1)
        (card_firstFinset_of_le (Nat.lt_succ_iff.mp l.2)) σ).comp
        (levelSubspace k V r l.1).subtype := by
  rw [ddhaRep_x]

/-- Every operator in the image of `ddhaRep` commutes with every level projection
`levelProj k V r m`. -/
theorem commute_ddhaRep_levelProj (a : DDHA k r) (m : ℕ) :
    Commute (ddhaRep k V r a) (levelProj k V r m) := by
  have ha : a ∈ Algebra.adjoin k (Set.range (DDHA.s : Fin (r - 1) → DDHA k r) ∪
      {w : DDHA k r | ∃ (l : Fin (r + 1)) (σ : Equiv.Perm (Fin l.1)), DDHA.x l σ = w}) := by
    rw [DDHA.adjoin_s_union_x]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨i, rfl⟩ | ⟨l, σ, rfl⟩
    · rw [ddhaRep_s]; exact commute_psiRep_levelProj k V r _ m
    · rw [ddhaRep_x]
      by_cases hml : m = l.1
      · subst hml
        change subsetPermOp k V (firstFinset r l.1) _ σ * levelProj k V r l.1 =
          levelProj k V r l.1 * subsetPermOp k V (firstFinset r l.1) _ σ
        rw [subsetPermOp_mul_levelProj, levelProj_mul_subsetPermOp]
      · change subsetPermOp k V (firstFinset r l.1) _ σ * levelProj k V r m =
          levelProj k V r m * subsetPermOp k V (firstFinset r l.1) _ σ
        rw [subsetPermOp_mul_levelProj_of_ne _ _ hml, levelProj_mul_subsetPermOp_of_ne _ _ hml]
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
    exact Algebra.commutes c (levelProj k V r m)
  | add _ _ _ _ ha hb => rw [map_add]; exact ha.add_left hb
  | mul _ _ _ _ ha hb => rw [map_mul]; exact ha.mul_left hb

/-- Every element in the image of `DDHA.fromLevel l` preserves `levelSubspace k V r l.1`. -/
theorem ddhaRep_fromLevel_mem_levelSubspace (l : Fin (r + 1)) (z : LevelDDHA k r l.1)
    {v : ⨂[k] _ : Fin r, EnhancedSpace k V} (hv : v ∈ levelSubspace k V r l.1) :
    ddhaRep k V r (DDHA.fromLevel l z) v ∈ levelSubspace k V r l.1 := by
  rw [mem_levelSubspace_iff_levelProj_eq_self] at hv ⊢
  rw [← mul_apply_eq_comp, ← (commute_ddhaRep_levelProj (DDHA.fromLevel l z) l.1).eq,
    mul_apply_eq_comp, hv]

end DDHARepresentation

section LevelRepresentation

variable (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] (r l : ℕ)

/-- Orthogonal projection `⨂ EnhancedSpace →ₗ[k] levelSubspace k V r l`. -/
noncomputable def levelProjLinear :
    (⨂[k] _ : Fin r, EnhancedSpace k V) →ₗ[k] levelSubspace k V r l :=
  (levelProj k V r l).codRestrict (levelSubspace k V r l) fun x ↦
    (mem_levelSubspace_iff_levelProj_eq_self k V r).mpr
      (by rw [← mul_apply_eq_comp, levelProj_mul_self])

@[simp]
theorem coe_levelProjLinear_apply (x : ⨂[k] _ : Fin r, EnhancedSpace k V) :
    (levelProjLinear k V r l x : ⨂[k] _ : Fin r, EnhancedSpace k V) = levelProj k V r l x := rfl

@[simp]
theorem levelProjLinear_subtype_comp :
    (levelProjLinear k V r l).comp (levelSubspace k V r l).subtype = LinearMap.id := by
  ext x : 1
  apply Subtype.ext
  exact (mem_levelSubspace_iff_levelProj_eq_self k V r).mp x.2

@[simp]
theorem subtype_comp_levelProjLinear :
    (levelSubspace k V r l).subtype.comp (levelProjLinear k V r l) = levelProj k V r l := rfl

/-- Non-unital extension `End_k(levelSubspace l) →ₙₐ[k] End_k(⨂ EnhancedSpace)` by `0` on all
other levels. -/
noncomputable def levelSubspaceEndToEnd :
    Module.End k (levelSubspace k V r l) →ₙₐ[k] Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)
    where
  toFun T := (levelSubspace k V r l).subtype ∘ₗ T ∘ₗ levelProjLinear k V r l
  map_zero' := by ext x; simp
  map_add' T₁ T₂ := by
    ext x
    simp [LinearMap.add_comp, LinearMap.comp_add]
  map_smul' c T := by
    ext x
    simp [LinearMap.smul_comp, LinearMap.comp_smul]
  map_mul' T₁ T₂ := by
    refine LinearMap.ext fun x ↦ ?_
    change (levelSubspace k V r l).subtype (T₁ (T₂ (levelProjLinear k V r l x))) =
      (levelSubspace k V r l).subtype
        (T₁ (levelProjLinear k V r l
          ((levelSubspace k V r l).subtype (T₂ (levelProjLinear k V r l x)))))
    congr 2
    exact (LinearMap.congr_fun (levelProjLinear_subtype_comp k V r l)
      (T₂ (levelProjLinear k V r l x))).symm

@[simp]
theorem levelSubspaceEndToEnd_one :
    levelSubspaceEndToEnd k V r l 1 = levelProj k V r l := rfl

/-- Extending the restriction of a `levelProj`-commuting endomorphism recovers `f * levelProj`. -/
theorem levelSubspaceEndToEnd_restrict {f : Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)}
    (hf : Commute f (levelProj k V r l)) :
    levelSubspaceEndToEnd k V r l (f.restrict fun x hx ↦ by
      rw [mem_levelSubspace_iff_levelProj_eq_self] at hx ⊢
      rw [← mul_apply_eq_comp, hf.symm.eq, mul_apply_eq_comp, hx]) =
      f * levelProj k V r l := by
  dsimp [levelSubspaceEndToEnd]
  exact LinearMap.ext fun _ ↦ rfl

/-- Restriction of the symmetric-group action `psiRep k V r` to `levelSubspace k V r l`. -/
noncomputable def restrictPsiRep (r l : ℕ) :
    Equiv.Perm (Fin r) →* Module.End k (levelSubspace k V r l) where
  toFun τ := (psiRep k V r τ).restrict fun x hx ↦ by
    rw [mem_levelSubspace_iff_levelProj_eq_self] at hx ⊢
    rw [← mul_apply_eq_comp, (commute_psiRep_levelProj k V r τ l).symm.eq,
      mul_apply_eq_comp, hx]
  map_one' := by
    ext x : 1; apply Subtype.ext
    change psiRep k V r 1 x.1 = x.1
    rw [map_one]; rfl
  map_mul' τ₁ τ₂ := by
    ext x : 1; apply Subtype.ext
    change psiRep k V r (τ₁ * τ₂) x.1 = psiRep k V r τ₁ (psiRep k V r τ₂ x.1)
    rw [map_mul]; rfl

variable {r l}

/-- Level-$l$ representation `LevelDDHA k r l →ₐ[k] End_k(levelSubspace k V r l)` for
`l ≤ r`. -/
noncomputable def levelDDHARep (hl : l ≤ r) :
    LevelDDHA k r l →ₐ[k] Module.End k (levelSubspace k V r l) :=
  LevelDDHA.liftOfPermHom
    (restrictPsiRep k V r l)
    (fun σ ↦ (subsetPermOp k V (firstFinset r l) (card_firstFinset_of_le hl) σ).restrict
      fun x _ ↦ subsetPermOp_apply_mem_levelSubspace _ _ σ x)
    (fun σ μ ↦ by
      ext x : 1; apply Subtype.ext
      change (subsetPermOp k V (firstFinset r l) (card_firstFinset_of_le hl) σ *
        subsetPermOp k V (firstFinset r l) (card_firstFinset_of_le hl) μ) x.1 =
        subsetPermOp k V (firstFinset r l) (card_firstFinset_of_le hl) (σ * μ) x.1
      rw [subsetPermOp_mul])
    (fun {i} hi σ ↦ by
      ext x : 1; apply Subtype.ext
      change (psiRep k V r (TauCeti.BraidGroup.transposition i) *
        subsetPermOp k V (firstFinset r l) (card_firstFinset_of_le hl) σ) x.1 =
        subsetPermOp k V (firstFinset r l) (card_firstFinset_of_le hl)
          (castTransposition i hi * σ) x.1
      rw [psiRep_transposition_mul_subsetPermOp_firstFinset_of_lt hl hi σ])
    (fun {i} hi σ ↦ by
      ext x : 1; apply Subtype.ext
      change (subsetPermOp k V (firstFinset r l) (card_firstFinset_of_le hl) σ *
        psiRep k V r (TauCeti.BraidGroup.transposition i)) x.1 =
        subsetPermOp k V (firstFinset r l) (card_firstFinset_of_le hl)
          (σ * castTransposition i hi) x.1
      rw [subsetPermOp_firstFinset_mul_psiRep_transposition_of_lt hl hi σ])
    (fun {i} hi σ ↦ by
      ext x : 1; apply Subtype.ext
      change (psiRep k V r (TauCeti.BraidGroup.transposition i) *
        subsetPermOp k V (firstFinset r l) (card_firstFinset_of_le hl) σ) x.1 =
        subsetPermOp k V (firstFinset r l) (card_firstFinset_of_le hl) σ x.1
      rw [psiRep_transposition_mul_subsetPermOp_firstFinset_of_gt hl hi σ])
    (fun {i} hi σ ↦ by
      ext x : 1; apply Subtype.ext
      change (subsetPermOp k V (firstFinset r l) (card_firstFinset_of_le hl) σ *
        psiRep k V r (TauCeti.BraidGroup.transposition i)) x.1 =
        subsetPermOp k V (firstFinset r l) (card_firstFinset_of_le hl) σ x.1
      rw [subsetPermOp_firstFinset_mul_psiRep_transposition_of_gt hl hi σ])

/-- Representation $\Xi^{(l)} : \mathcal{H}_r^l \to_{n\mathrm{a}}
\mathrm{End}_k(\underline{V}^{\otimes r})$ acting as $\Xi^{(l)}$ on $\underline{V}_l^{\otimes r}$
and annihilating $\underline{V}_m^{\otimes r}$ for $m \neq l$. -/
noncomputable def levelDDHANonUnitalRep (hl : l ≤ r) :
    LevelDDHA k r l →ₙₐ[k] Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V) :=
  (levelSubspaceEndToEnd k V r l).comp (levelDDHARep k V hl).toNonUnitalAlgHom

variable {k V}

@[simp]
theorem levelDDHANonUnitalRep_one (hl : l ≤ r) :
    levelDDHANonUnitalRep k V hl 1 = levelProj k V r l := by
  change levelSubspaceEndToEnd k V r l (levelDDHARep k V hl 1) = levelProj k V r l
  rw [map_one, levelSubspaceEndToEnd_one]

@[simp]
theorem levelDDHANonUnitalRep_s (hl : l ≤ r) (i : Fin (r - 1)) :
    levelDDHANonUnitalRep k V hl (LevelDDHA.s i) =
      psiRep k V r (TauCeti.BraidGroup.transposition i) * levelProj k V r l := by
  change levelSubspaceEndToEnd k V r l (levelDDHARep k V hl (LevelDDHA.s i)) = _
  dsimp only [levelDDHARep]
  rw [LevelDDHA.liftOfPermHom_s]
  exact levelSubspaceEndToEnd_restrict k V r l (commute_psiRep_levelProj k V r _ l)

@[simp]
theorem levelDDHANonUnitalRep_permHom (hl : l ≤ r) (τ : Equiv.Perm (Fin r)) :
    levelDDHANonUnitalRep k V hl (LevelDDHA.permHom τ) =
      psiRep k V r τ * levelProj k V r l := by
  change levelSubspaceEndToEnd k V r l (levelDDHARep k V hl (LevelDDHA.permHom τ)) = _
  have h : levelDDHARep k V hl (LevelDDHA.permHom τ) = restrictPsiRep k V r l τ :=
    LevelDDHA.map_permHom_eq (levelDDHARep k V hl) (restrictPsiRep k V r l)
      (fun i ↦ by dsimp only [levelDDHARep]; rw [LevelDDHA.liftOfPermHom_s]) τ
  rw [h]
  exact levelSubspaceEndToEnd_restrict k V r l (commute_psiRep_levelProj k V r τ l)

@[simp]
theorem levelDDHANonUnitalRep_x (hl : l ≤ r) (σ : Equiv.Perm (Fin l)) :
    levelDDHANonUnitalRep k V hl (LevelDDHA.x σ) =
      subsetPermOp k V (firstFinset r l) (card_firstFinset_of_le hl) σ := by
  change levelSubspaceEndToEnd k V r l (levelDDHARep k V hl (LevelDDHA.x σ)) = _
  dsimp only [levelDDHARep]
  rw [LevelDDHA.liftOfPermHom_x]
  have hcomm : Commute (subsetPermOp k V (firstFinset r l) (card_firstFinset_of_le hl) σ)
      (levelProj k V r l) := by
    change subsetPermOp k V _ _ σ * levelProj k V r l =
      levelProj k V r l * subsetPermOp k V _ _ σ
    rw [subsetPermOp_mul_levelProj, levelProj_mul_subsetPermOp]
  rw [levelSubspaceEndToEnd_restrict k V r l hcomm, subsetPermOp_mul_levelProj]

@[simp]
theorem levelProj_mul_levelDDHANonUnitalRep {hl : l ≤ r} (z : LevelDDHA k r l) :
    levelProj k V r l * levelDDHANonUnitalRep k V hl z = levelDDHANonUnitalRep k V hl z := by
  have hz : z ∈ Algebra.adjoin k (Set.range (LevelDDHA.s : Fin (r - 1) → LevelDDHA k r l) ∪
      Set.range (LevelDDHA.x : Equiv.Perm (Fin l) → LevelDDHA k r l)) :=
    (LevelDDHA.adjoin_range_s_union_range_x (k := k) (r := r) (l := l)).symm ▸ Algebra.mem_top
  induction hz using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨i, rfl⟩ | ⟨σ, rfl⟩
    · rw [levelDDHANonUnitalRep_s, ← mul_assoc,
        (commute_psiRep_levelProj k V r _ l).symm.eq, mul_assoc, levelProj_mul_self]
    · rw [levelDDHANonUnitalRep_x, levelProj_mul_subsetPermOp]
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, levelDDHANonUnitalRep_one, mul_smul_comm,
      levelProj_mul_self]
  | add _ _ _ _ ha hb => rw [map_add, mul_add, ha, hb]
  | mul a b _ _ ha _ =>
    rw [map_mul (levelDDHANonUnitalRep k V hl), ← mul_assoc, ha]

@[simp]
theorem levelDDHANonUnitalRep_mul_levelProj {hl : l ≤ r} (z : LevelDDHA k r l) :
    levelDDHANonUnitalRep k V hl z * levelProj k V r l = levelDDHANonUnitalRep k V hl z := by
  have hz : z ∈ Algebra.adjoin k (Set.range (LevelDDHA.s : Fin (r - 1) → LevelDDHA k r l) ∪
      Set.range (LevelDDHA.x : Equiv.Perm (Fin l) → LevelDDHA k r l)) :=
    (LevelDDHA.adjoin_range_s_union_range_x (k := k) (r := r) (l := l)).symm ▸ Algebra.mem_top
  induction hz using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨i, rfl⟩ | ⟨σ, rfl⟩
    · rw [levelDDHANonUnitalRep_s, mul_assoc, levelProj_mul_self]
    · rw [levelDDHANonUnitalRep_x, subsetPermOp_mul_levelProj]
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, levelDDHANonUnitalRep_one, smul_mul_assoc,
      levelProj_mul_self]
  | add _ _ _ _ ha hb => rw [map_add, add_mul, ha, hb]
  | mul a b _ _ _ hb =>
    rw [map_mul (levelDDHANonUnitalRep k V hl), mul_assoc, hb]

/-- Multiplying $\Xi^{(l)}(z)$ on the right by `levelProj k V r m` (`m ≠ l`) gives `0`. -/
theorem levelDDHANonUnitalRep_mul_levelProj_of_ne {hl : l ≤ r} {m : ℕ} (hm : m ≠ l)
    (z : LevelDDHA k r l) :
    levelDDHANonUnitalRep k V hl z * levelProj k V r m = 0 := by
  rw [← levelDDHANonUnitalRep_mul_levelProj z, mul_assoc, levelProj_mul_of_ne k V r hm.symm,
    mul_zero]

/-- Multiplying `levelProj k V r m` (`m ≠ l`) on the left by $\Xi^{(l)}(z)$ gives `0`. -/
theorem levelProj_mul_levelDDHANonUnitalRep_of_ne {hl : l ≤ r} {m : ℕ} (hm : m ≠ l)
    (z : LevelDDHA k r l) :
    levelProj k V r m * levelDDHANonUnitalRep k V hl z = 0 := by
  rw [← levelProj_mul_levelDDHANonUnitalRep z, ← mul_assoc, levelProj_mul_of_ne k V r hm, zero_mul]

end LevelRepresentation

end Papers.arxiv_2111_08281

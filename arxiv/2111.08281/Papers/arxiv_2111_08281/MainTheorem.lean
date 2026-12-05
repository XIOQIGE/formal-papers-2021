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

public import Papers.arxiv_2111_08281.KeyLemma
public import Papers.arxiv_2111_08281.LeviDuality

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Slot Decomposition of $D(n,r)$ and Proof of the Parabolic Schur–Weyl Conjecture
(`arXiv:2111.08281v1`, §2)

This module formalizes Section 2 of Bin Liu, *Invariants and dualities of a certain parabolic
group* (`arXiv:2111.08281v1`, `main.tex`, lines 322–483), namely:

1. **Subset-restricted operators $\sigma^{[I]}$ (`restrictToSet`) and matrix units $E_{J, I}$
   (`shiftEnd`)**:
   for $\sigma \in \mathrm{End}_k(\underline{V}^{\otimes r})$ and $I \subseteq \mathrm{Fin}\, r$,
   $\sigma^{[I]} := \sigma \circ \mathrm{setProj}_I$ agrees with $\sigma$ on
   $\underline{V}_I^{\otimes r}$ and annihilates $\underline{V}_J^{\otimes r}$ for $J \neq I$.
   For $|I| = |J| = l$, $E_{J, I} := \Psi(\varepsilon_{J, I})^{[I]}$ is independent of the choice
   of permutation $\varepsilon_{J, I} \in \mathfrak{S}_r$ carrying $I$ onto $J$ in increasing order.
2. **Slot decomposition of $D(n,r)_l$ and $D(n,r)$ (Lemma 2.1, Remark 2.2)**:
   defining $D_{[I]} := \{\sigma^{[I]} \mid \sigma \in k[\Psi(\mathfrak{S}_r)]\}$ (`slotSubmodule`),
   we prove in fact unconditionally over any commutative ring $k$ (and in particular whenever
   $n \ge r$) the internal direct-sum decompositions
   $$D(n,r)_l = \bigoplus_{|I| = l} D_{[I]} \qquad\text{and}\qquad
   D(n,r) = \bigoplus_{I \subseteq \mathrm{Fin}\, r} D_{[I]}.$$
   We also prove the linear independence and basis theorem `[BYY, Remark 3.6]` for
   $\{E_{J, I} \circ x_\sigma^I \mid |I| = |J| = l,\, \sigma \in \mathfrak{S}_l\}$ when $n \ge r$.
3. **Proof of Conjecture 5.4 of `[BYY]` (Theorem 2.4)**:
   when $n = \dim_k V \ge r$,
   $$D(n,r)^V = k[\Psi(\mathfrak{S}_r)],$$
   and hence (by Parabolic Schur–Weyl duality over an infinite field with $(r!) \neq 0$, or in
   characteristic zero)
   $$\mathrm{End}_{\underline{\mathrm{GL}(V)} \rtimes \mathbf{G}_m}(\underline{V}^{\otimes r}) =
   k[\Psi(\mathfrak{S}_r)].$$

## Main declarations

- `Papers.arxiv_2111_08281.restrictToSet`: $\sigma^{[I]} = \sigma \circ \mathrm{setProj}_I$.
- `Papers.arxiv_2111_08281.shiftEnd`: matrix-unit-like shift operator
  $E_{J, I} = \Psi(\varepsilon_{J, I})^{[I]}$ and choice-independence `shiftEnd_eq_of_eqOn`.
- `Papers.arxiv_2111_08281.slotSubmodule`: $D_{[I]} = \{\sigma^{[I]} \mid \sigma \in
  k[\Psi(\mathfrak{S}_r)]\}$.
- `Papers.arxiv_2111_08281.iSup_slotSubmodule_eq_finiteDDHALevel`,
  `Papers.arxiv_2111_08281.directSum_isInternal_slotSubmodule_level`: Lemma 2.1
  ($D(n,r)_l = \bigoplus_{|I| = l} D_{[I]}$).
- `Papers.arxiv_2111_08281.iSup_slotSubmodule_eq_finiteDDHA`,
  `Papers.arxiv_2111_08281.directSum_isInternal_slotSubmodule`: Remark 2.2
  ($D(n,r) = \bigoplus_{I \subseteq \mathrm{Fin}\, r} D_{[I]}$).
- `Papers.arxiv_2111_08281.linearIndependent_shiftEnd_mul_subsetPermOp`: linear independence
  of $\{E_{J, I} \circ x_\sigma^I\}$ when $r \le n$ (`[BYY, Remark 3.6]`).
- `Papers.arxiv_2111_08281.parabolicInvariantsDDHA_eq_psiRep_range`,
  `Papers.arxiv_2111_08281.parabolicInvariantsDDHA_eq_psiRep_range_of_le_finrank`,
  `Papers.arxiv_2111_08281.centralizer_parabolicSubgroup_eq_psiRep_range`,
  `Papers.arxiv_2111_08281.centralizer_parabolicSubgroup_eq_psiRep_range_of_charZero`:
  Theorem 2.4 (`[BYY, Conjecture 5.4]`).

## Source correspondence

- `main.tex` (`arXiv:2111.08281v1`, Section 2):
  - Eq. `(2.1)` (`\label{def}`, lines 326–336): `restrictToSet`, `shiftEnd`,
    `shiftEnd_eq_of_eqOn`, `slotSubmodule`, `iSupIndep_slotSubmodule`.
  - Lemma 2.1 (`\label{structure}`, lines 338–356):
    `iSup_slotSubmodule_eq_finiteDDHALevel`, `directSum_isInternal_slotSubmodule_level`,
    `linearIndependent_shiftEnd_mul_subsetPermOp`.
  - Remark 2.2 (`\label{decom}`, lines 357–359):
    `iSup_slotSubmodule_eq_finiteDDHA`, `directSum_isInternal_slotSubmodule`.
  - Theorem 2.4 (`\label{conjecture}`, `[BYY, Conjecture 5.4]`, lines 436–483):
    `parabolicInvariantsDDHA_eq_psiRep_range`,
    `parabolicInvariantsDDHA_eq_psiRep_range_of_le_finrank`,
    `centralizer_parabolicSubgroup_eq_psiRep_range`,
    `centralizer_parabolicSubgroup_eq_psiRep_range_of_charZero`.
-/

public section

open scoped _root_.TensorProduct Nat

namespace Papers.arxiv_2111_08281

/-! ### 1. Slot-Restricted Operators $\sigma^{[I]}$, Shifts $E_{J, I}$, and Subspaces $D_{[I]}$ -/

section SlotOperators

variable (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] {r : ℕ}

/-- The operator $\sigma^{[I]} \in \mathrm{End}_k(\underline{V}^{\otimes r})$ agreeing with
$\sigma$ on $\underline{V}_I^{\otimes r}$ and annihilating $\underline{V}_J^{\otimes r}$ for
$J \neq I$, defined by $\sigma^{[I]} := \sigma \circ \mathrm{setProj}_I$. -/
noncomputable def restrictToSet (I : Finset (Fin r))
    (σ : Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)) :
    Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V) :=
  σ * setProj k V r I

theorem restrictToSet_def (I : Finset (Fin r))
    (σ : Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)) :
    restrictToSet k V I σ = σ * setProj k V r I := by
  rfl

variable {k V}

@[simp]
lemma restrictToSet_zero (I : Finset (Fin r)) :
    restrictToSet k V I (0 : Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)) = 0 := by
  rw [restrictToSet_def, zero_mul]

@[simp]
lemma restrictToSet_one (I : Finset (Fin r)) :
    restrictToSet k V I (1 : Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)) =
      setProj k V r I := by
  rw [restrictToSet_def, one_mul]

@[simp]
lemma restrictToSet_add (I : Finset (Fin r))
    (σ₁ σ₂ : Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)) :
    restrictToSet k V I (σ₁ + σ₂) = restrictToSet k V I σ₁ + restrictToSet k V I σ₂ := by
  rw [restrictToSet_def, restrictToSet_def, restrictToSet_def, add_mul]

@[simp]
lemma restrictToSet_smul (I : Finset (Fin r)) (c : k)
    (σ : Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)) :
    restrictToSet k V I (c • σ) = c • restrictToSet k V I σ := by
  rw [restrictToSet_def, restrictToSet_def, smul_mul_assoc]

@[simp]
lemma restrictToSet_sub (I : Finset (Fin r))
    (σ₁ σ₂ : Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)) :
    restrictToSet k V I (σ₁ - σ₂) = restrictToSet k V I σ₁ - restrictToSet k V I σ₂ := by
  rw [restrictToSet_def, restrictToSet_def, restrictToSet_def, sub_mul]

@[simp]
lemma restrictToSet_mul_setProj (I : Finset (Fin r))
    (σ : Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)) :
    restrictToSet k V I σ * setProj k V r I = restrictToSet k V I σ := by
  rw [restrictToSet_def, mul_assoc, setProj_mul_self]

lemma restrictToSet_mul_setProj_of_ne {I J : Finset (Fin r)} (hIJ : I ≠ J)
    (σ : Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)) :
    restrictToSet k V I σ * setProj k V r J = 0 := by
  rw [restrictToSet_def, mul_assoc, setProj_mul_of_ne k V r hIJ, mul_zero]

/-- On $\underline{V}_I^{\otimes r}$, $\sigma^{[I]}$ coincides with $\sigma$. -/
theorem restrictToSet_apply_of_mem {I : Finset (Fin r)}
    {σ : Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)}
    {x : ⨂[k] _ : Fin r, EnhancedSpace k V} (hx : x ∈ setSubspace k V r I) :
    restrictToSet k V I σ x = σ x := by
  rw [restrictToSet_def, mul_apply_eq_comp,
    (mem_setSubspace_iff_setProj_eq_self k V r).mp hx]

/-- On $\underline{V}_J^{\otimes r}$ with $J \neq I$, $\sigma^{[I]}$ vanishes. -/
theorem restrictToSet_apply_of_mem_ne {I J : Finset (Fin r)} (hIJ : I ≠ J)
    {σ : Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)}
    {x : ⨂[k] _ : Fin r, EnhancedSpace k V} (hx : x ∈ setSubspace k V r J) :
    restrictToSet k V I σ x = 0 := by
  rw [← (mem_setSubspace_iff_setProj_eq_self k V r).mp hx, ← mul_apply_eq_comp,
    restrictToSet_mul_setProj_of_ne hIJ, LinearMap.zero_apply]

/-- Equality of $\sigma_1^{[I]}$ and $\sigma_2^{[I]}$ is equivalent to agreement on
$\underline{V}_I^{\otimes r}$. -/
theorem restrictToSet_eq_iff (I : Finset (Fin r))
    (σ₁ σ₂ : Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)) :
    restrictToSet k V I σ₁ = restrictToSet k V I σ₂ ↔
      ∀ x ∈ setSubspace k V r I, σ₁ x = σ₂ x := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ LinearMap.ext fun y ↦ ?_⟩
  · calc σ₁ x = restrictToSet k V I σ₁ x := (restrictToSet_apply_of_mem hx).symm
      _ = restrictToSet k V I σ₂ x := congrArg (fun f ↦ f x) h
      _ = σ₂ x := restrictToSet_apply_of_mem hx
  · rw [restrictToSet_def, restrictToSet_def, mul_apply_eq_comp, mul_apply_eq_comp]
    exact h _ (LinearMap.mem_range_self (setProj k V r I) y)

/-- Summing $\sigma^{[I]}$ over all subsets $I \subseteq \mathrm{Fin}\, r$ recovers $\sigma$. -/
@[simp]
theorem sum_restrictToSet (σ : Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)) :
    ∑ I : Finset (Fin r), restrictToSet k V I σ = σ := by
  simp only [restrictToSet_def, ← Finset.mul_sum, sum_setProj, mul_one]

/-- If $\sigma \in k[\Psi(\mathfrak{S}_r)]$, then $\sigma^{[I]}$ preserves each level
$\underline{V}_l^{\otimes r}$. -/
theorem restrictToSet_mem_levelSubspace_of_mem_psiRep_range (I : Finset (Fin r)) (l : ℕ)
    {σ : Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)}
    (hσ : σ ∈ (psiRep k V r).asAlgebraHom.range)
    {x : ⨂[k] _ : Fin r, EnhancedSpace k V} (hx : x ∈ levelSubspace k V r l) :
    restrictToSet k V I σ x ∈ levelSubspace k V r l := by
  obtain ⟨a, ha⟩ := hσ
  change (psiRep k V r).asAlgebraHom a = σ at ha
  subst ha
  rw [mem_levelSubspace_iff_levelProj_eq_self] at hx ⊢
  rw [restrictToSet_def, mul_apply_eq_comp]
  by_cases hI : I.card = l
  · have hlp : levelProj k V r l * setProj k V r I = setProj k V r I := by
      rw [levelProj_def, Finset.sum_mul]
      have hterm : ∀ J ∈ Finset.powersetCard l Finset.univ,
          setProj k V r J * setProj k V r I = if J = I then setProj k V r I else 0 := fun J _ ↦ by
        by_cases hJI : J = I
        · subst hJI; simp
        · rw [ite_eq_right hJI, setProj_mul_of_ne k V r hJI]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI⟩)]
    rw [← mul_apply_eq_comp, ← (commute_psiRep_asAlgebraHom_levelProj k V r a l).eq,
      mul_apply_eq_comp, ← mul_apply_eq_comp (levelProj k V r l), hlp]
  · have hzero : setProj k V r I x = 0 := by
      rw [← hx, ← mul_apply_eq_comp, levelProj_def, Finset.mul_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun J hJ ↦ ?_
      have hIJ : I ≠ J := fun h ↦ hI (h ▸ (Finset.mem_powersetCard.mp hJ).2)
      rw [setProj_mul_of_ne k V r hIJ, LinearMap.zero_apply]
    rw [hzero, map_zero, map_zero]

/-- Two permutations agreeing pointwise on $I$ induce the same restricted operator
$\Psi(\tau_1)^{[I]} = \Psi(\tau_2)^{[I]}$. -/
theorem restrictToSet_psiRep_eq_of_eqOn {I : Finset (Fin r)}
    {τ₁ τ₂ : Equiv.Perm (Fin r)} (h : ∀ i ∈ I, τ₁ i = τ₂ i) :
    restrictToSet k V I (psiRep k V r τ₁) = restrictToSet k V I (psiRep k V r τ₂) := by
  classical
  ext x
  change psiRep k V r τ₁ (setProj k V r I (PiTensorProduct.tprod k x)) =
    psiRep k V r τ₂ (setProj k V r I (PiTensorProduct.tprod k x))
  rw [setProj_tprod]
  let c : Fin r → k := fun i ↦ if i ∈ I then 1 else (x i).etaCoeff
  let u : Fin r → EnhancedSpace k V := fun i ↦
    if i ∈ I then ofVec k V (x i).vec else eta k V
  have hsplit : (fun i : Fin r ↦ if i ∈ I then projVec k V (x i) else projEta k V (x i)) =
      fun i : Fin r ↦ c i • u i := by
    funext i
    by_cases hi : i ∈ I
    · simp only [c, u, hi, ite_true, one_smul]; ext <;> simp
    · simp only [c, u, hi, ite_false]; ext <;> simp
  rw [hsplit, (PiTensorProduct.tprod k).map_smul_univ, map_smul, map_smul,
    permTensorRep_apply, permTensorRep_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, PiTensorProduct.reindex_tprod, PiTensorProduct.reindex_tprod]
  congr 1; congr 1; funext j
  by_cases hj : τ₁.symm j ∈ I
  · have h1 : τ₂ (τ₁.symm j) = j := by rw [← h _ hj, Equiv.apply_symm_apply]
    have h2 : τ₂.symm j = τ₁.symm j := (Equiv.symm_apply_eq τ₂).mpr h1.symm
    rw [h2]
  · have hj2 : τ₂.symm j ∉ I := by
      intro hmem
      have h1 : τ₁ (τ₂.symm j) = j := by rw [h _ hmem, Equiv.apply_symm_apply]
      have h2 : τ₁.symm j = τ₂.symm j := (Equiv.symm_apply_eq τ₁).mpr h1.symm
      exact hj (h2 ▸ hmem)
    simp only [u, ite_eq_right hj, ite_eq_right hj2]

variable (k V) in
/-- The shift operator $E_{J, I} := \Psi(\varepsilon_{J, I})^{[I]}$ carrying
$\underline{V}_I^{\otimes r}$ onto $\underline{V}_J^{\otimes r}$ in increasing slot order
when $|I| = |J| = l$. -/
noncomputable def shiftEnd {l : ℕ} (J I : Finset (Fin r)) (hJ : J.card = l) (hI : I.card = l) :
    Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V) :=
  restrictToSet k V I (psiRep k V r (shiftPerm I J hI hJ))

theorem shiftEnd_def {l : ℕ} (J I : Finset (Fin r)) (hJ : J.card = l) (hI : I.card = l) :
    shiftEnd k V J I hJ hI = restrictToSet k V I (psiRep k V r (shiftPerm I J hI hJ)) := by
  rfl

/-- Independence of $E_{J, I}$ from the choice of permutation $\varepsilon \in \mathfrak{S}_r$
sending the $t$-th element of $I$ to the $t$-th element of $J$ for all $t \in \mathrm{Fin}\, l$. -/
theorem shiftEnd_eq_of_eqOn {l : ℕ} {J I : Finset (Fin r)} (hJ : J.card = l) (hI : I.card = l)
    {ε : Equiv.Perm (Fin r)}
    (hε : ∀ t : Fin l, ε (I.orderEmbOfFin hI t) = J.orderEmbOfFin hJ t) :
    shiftEnd k V J I hJ hI = restrictToSet k V I (psiRep k V r ε) := by
  rw [shiftEnd_def]
  refine restrictToSet_psiRep_eq_of_eqOn fun i hi ↦ ?_
  let t : Fin l := (I.orderIsoOfFin hI).symm ⟨i, hi⟩
  have hit : i = I.orderEmbOfFin hI t := by
    rw [← Finset.coe_orderIsoOfFin_apply]
    exact (congrArg Subtype.val ((I.orderIsoOfFin hI).apply_symm_apply ⟨i, hi⟩)).symm
  rw [hit, shiftPerm_apply_orderEmbOfFin, hε t]

/-- When $I = J$ (in particular when $l = 0$, $I = J = \emptyset$),
$E_{I, I} = \mathrm{id}^{[I]}$. -/
@[simp]
theorem shiftEnd_self {l : ℕ} (I : Finset (Fin r)) (hI : I.card = l) :
    shiftEnd k V I I hI hI = restrictToSet k V I 1 := by
  rw [shiftEnd_def, shiftPerm_self, map_one]

/-- Left projection identity: $\mathrm{setProj}_J \circ E_{J, I} = E_{J, I}$. -/
@[simp]
theorem setProj_mul_shiftEnd {l : ℕ} (J I : Finset (Fin r)) (hJ : J.card = l) (hI : I.card = l) :
    setProj k V r J * shiftEnd k V J I hJ hI = shiftEnd k V J I hJ hI := by
  have hcomm : psiRep k V r (shiftPerm I J hI hJ) * setProj k V r I =
      setProj k V r J * psiRep k V r (shiftPerm I J hI hJ) := by
    rw [psiRep_mul_setProj, map_shiftPerm]
  rw [shiftEnd_def, restrictToSet_def, hcomm, ← mul_assoc, setProj_mul_self]

/-- $E_{J, I}$ maps $\underline{V}_I^{\otimes r}$ into $\underline{V}_J^{\otimes r}$. -/
theorem shiftEnd_apply_mem_setSubspace {l : ℕ} (J I : Finset (Fin r))
    (hJ : J.card = l) (hI : I.card = l) (x : ⨂[k] _ : Fin r, EnhancedSpace k V) :
    shiftEnd k V J I hJ hI x ∈ setSubspace k V r J := by
  rw [mem_setSubspace_iff_setProj_eq_self, ← mul_apply_eq_comp, setProj_mul_shiftEnd]

/-- Matrix-unit composition law: $E_{K, J} \circ E_{J, I} = E_{K, I}$. -/
@[simp]
theorem shiftEnd_mul_shiftEnd {l : ℕ} (K J I : Finset (Fin r))
    (hK : K.card = l) (hJ : J.card = l) (hI : I.card = l) :
    shiftEnd k V K J hK hJ * shiftEnd k V J I hJ hI = shiftEnd k V K I hK hI := by
  rw [shiftEnd_def, restrictToSet_def, mul_assoc, setProj_mul_shiftEnd,
    shiftEnd_def, shiftEnd_def, restrictToSet_def, restrictToSet_def,
    ← mul_assoc, ← map_mul, shiftPerm_trans]

/-- Product of `shiftEnd` and `subsetPermOp`:
$E_{J, I} \circ x_\sigma^I = \Psi(\varepsilon_{J, I} \cdot \sigma_I)^{[I]}$. -/
theorem shiftEnd_mul_subsetPermOp {l : ℕ} (J I : Finset (Fin r))
    (hJ : J.card = l) (hI : I.card = l) (σ : Equiv.Perm (Fin l)) :
    shiftEnd k V J I hJ hI * subsetPermOp k V I hI σ =
      restrictToSet k V I (psiRep k V r (shiftPerm I J hI hJ * subsetPermEmb I hI σ)) := by
  rw [shiftEnd_def, restrictToSet_def, restrictToSet_def, subsetPermOp_def,
    mul_assoc (psiRep k V r (shiftPerm I J hI hJ)),
    ← mul_assoc (setProj k V r I),
    ← (commute_psiRep_subsetPermEmb_setProj I hI σ).eq,
    mul_assoc (psiRep k V r (subsetPermEmb I hI σ)), setProj_mul_self,
    ← mul_assoc, ← map_mul]

/-- The subset-permutation operator $x_\sigma^I$ equals $\Psi(\sigma_I)^{[I]}$. -/
theorem subsetPermOp_eq_restrictToSet {l : ℕ} (I : Finset (Fin r)) (hI : I.card = l)
    (σ : Equiv.Perm (Fin l)) :
    subsetPermOp k V I hI σ = restrictToSet k V I (psiRep k V r (subsetPermEmb I hI σ)) := by
  rw [subsetPermOp_def, restrictToSet_def]

/-- Factorization of any $\Psi(\tau)^{[I]}$ into $E_{\tau(I), I} \circ x_\sigma^I$. -/
theorem exists_shiftEnd_mul_subsetPermOp_eq_restrictToSet_psiRep
    (I : Finset (Fin r)) (τ : Equiv.Perm (Fin r)) :
    ∃ (σ : Equiv.Perm (Fin I.card)),
      restrictToSet k V I (psiRep k V r τ) =
        shiftEnd k V (I.map τ.toEmbedding) I (Finset.card_map _) rfl *
          subsetPermOp k V I rfl σ := by
  let l := I.card
  let J := I.map τ.toEmbedding
  have hJ : J.card = l := Finset.card_map _
  let f : Fin l → Fin l := fun t ↦
    (J.orderIsoOfFin hJ).symm
      ⟨τ (I.orderEmbOfFin rfl t), Finset.mem_map_of_mem τ.toEmbedding (I.orderEmbOfFin_mem rfl t)⟩
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ h
    have h1 := congrArg (fun a ↦ (J.orderIsoOfFin hJ a : Fin r)) h
    simp only [f, OrderIso.apply_symm_apply] at h1
    exact (I.orderEmbOfFin rfl).injective (τ.injective h1)
  let σ : Equiv.Perm (Fin l) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σ, ?_⟩
  rw [shiftEnd_mul_subsetPermOp]
  refine restrictToSet_psiRep_eq_of_eqOn fun i hi ↦ ?_
  let t : Fin l := (I.orderIsoOfFin rfl).symm ⟨i, hi⟩
  have hit : i = I.orderEmbOfFin rfl t := by
    rw [← Finset.coe_orderIsoOfFin_apply]
    exact (congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)).symm
  rw [hit, Equiv.Perm.mul_apply, subsetPermEmb_apply_orderEmbOfFin,
    shiftPerm_apply_orderEmbOfFin, ← Finset.coe_orderIsoOfFin_apply]
  change τ (I.orderEmbOfFin rfl t) = (J.orderIsoOfFin hJ (f t) : Fin r)
  simp [f]

/-- Every $E_{J, I} \circ x_\sigma^I$ with $|I| = |J| = l$ belongs to $D(n,r)_l$. -/
theorem shiftEnd_mul_subsetPermOp_mem_finiteDDHALevel {l : ℕ} (hl : l ≤ r)
    (J I : Finset (Fin r)) (hJ : J.card = l) (hI : I.card = l) (σ : Equiv.Perm (Fin l)) :
    shiftEnd k V J I hJ hI * subsetPermOp k V I hI σ ∈ finiteDDHALevel k V hl := by
  let I₀ : Finset (Fin r) := firstFinset r l
  have hI₀ : I₀.card = l := card_firstFinset_of_le hl
  let τJ : Equiv.Perm (Fin r) := shiftPerm I₀ J hI₀ hJ
  let τI : Equiv.Perm (Fin r) := shiftPerm I₀ I hI₀ hI
  refine ⟨LevelDDHA.permHom τJ * LevelDDHA.x σ * LevelDDHA.permHom τI⁻¹, ?_⟩
  change levelDDHANonUnitalRep k V hl
    (LevelDDHA.permHom τJ * LevelDDHA.x σ * LevelDDHA.permHom τI⁻¹) = _
  rw [map_mul (levelDDHANonUnitalRep k V hl), map_mul (levelDDHANonUnitalRep k V hl),
    levelDDHANonUnitalRep_permHom, levelDDHANonUnitalRep_x, levelDDHANonUnitalRep_permHom]
  have h1 : psiRep k V r τJ * levelProj k V r l * subsetPermOp k V I₀ hI₀ σ =
      psiRep k V r τJ * subsetPermOp k V I₀ hI₀ σ := by
    rw [mul_assoc, levelProj_mul_subsetPermOp]
  have h2 : subsetPermOp k V I₀ hI₀ σ * (psiRep k V r τI⁻¹ * levelProj k V r l) =
      subsetPermOp k V I₀ hI₀ σ * psiRep k V r τI⁻¹ := by
    rw [(commute_psiRep_levelProj k V r τI⁻¹ l).eq, ← mul_assoc, subsetPermOp_mul_levelProj]
  rw [h1, mul_assoc, h2, ← mul_assoc, subsetPermOp_def, shiftEnd_mul_subsetPermOp,
    restrictToSet_def]
  have hproj : setProj k V r I₀ * psiRep k V r τI⁻¹ = psiRep k V r τI⁻¹ * setProj k V r I := by
    rw [psiRep_mul_setProj]
    congr 1
    simp [τI]
  have hmul : psiRep k V r τJ * (psiRep k V r (subsetPermEmb I₀ hI₀ σ) * setProj k V r I₀) *
      psiRep k V r τI⁻¹ =
      psiRep k V r (τJ * subsetPermEmb I₀ hI₀ σ * τI⁻¹) * setProj k V r I := by
    calc psiRep k V r τJ * (psiRep k V r (subsetPermEmb I₀ hI₀ σ) * setProj k V r I₀) *
          psiRep k V r τI⁻¹
        = psiRep k V r τJ * psiRep k V r (subsetPermEmb I₀ hI₀ σ) *
            (setProj k V r I₀ * psiRep k V r τI⁻¹) := by simp only [mul_assoc]
      _ = psiRep k V r τJ * psiRep k V r (subsetPermEmb I₀ hI₀ σ) *
            (psiRep k V r τI⁻¹ * setProj k V r I) := by rw [hproj]
      _ = psiRep k V r (τJ * subsetPermEmb I₀ hI₀ σ * τI⁻¹) * setProj k V r I := by
            simp only [map_mul, mul_assoc]
  rw [hmul]
  refine restrictToSet_psiRep_eq_of_eqOn fun i hi ↦ ?_
  let t : Fin l := (I.orderIsoOfFin hI).symm ⟨i, hi⟩
  have hit : i = I.orderEmbOfFin hI t := by
    rw [← Finset.coe_orderIsoOfFin_apply]
    exact (congrArg Subtype.val ((I.orderIsoOfFin hI).apply_symm_apply ⟨i, hi⟩)).symm
  rw [hit, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    show τI⁻¹ = shiftPerm I I₀ hI hI₀ from shiftPerm_inv I₀ I hI₀ hI,
    shiftPerm_apply_orderEmbOfFin, subsetPermEmb_apply_orderEmbOfFin,
    shiftPerm_apply_orderEmbOfFin, subsetPermEmb_apply_orderEmbOfFin,
    shiftPerm_apply_orderEmbOfFin]

end SlotOperators

/-! ### 2. Slot Submodules $D_{[I]}$, Lemma 2.1, Remark 2.2, and `[BYY, Remark 3.6]` -/

section SlotDecomposition

variable (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] (r : ℕ)

/-- The slot-restricted submodule
$D_{[I]} := \{\sigma^{[I]} \mid \sigma \in k[\Psi(\mathfrak{S}_r)]\} \le
\mathrm{End}_k(\underline{V}^{\otimes r})$. -/
noncomputable def slotSubmodule (I : Finset (Fin r)) :
    Submodule k (Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)) :=
  (LinearMap.mulRight k (setProj k V r I)).range.comap LinearMap.id ⊓
    Submodule.map (LinearMap.mulRight k (setProj k V r I))
      (psiRep k V r).asAlgebraHom.range.toSubmodule

variable {k V r}

/-- Exact membership characterization for $D_{[I]}$:
$\phi \in D_{[I]} \iff \exists \sigma \in k[\Psi(\mathfrak{S}_r)],\, \sigma^{[I]} = \phi$. -/
theorem mem_slotSubmodule_iff {I : Finset (Fin r)}
    {ϕ : Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)} :
    ϕ ∈ slotSubmodule k V r I ↔
      ∃ σ ∈ (psiRep k V r).asAlgebraHom.range, restrictToSet k V I σ = ϕ := by
  simp only [slotSubmodule, Submodule.mem_inf, Submodule.mem_comap, LinearMap.id_apply,
    LinearMap.mem_range, Submodule.mem_map, LinearMap.mulRight_apply, restrictToSet_def]
  exact ⟨fun ⟨_, σ, hσ, hEq⟩ ↦ ⟨σ, hσ, hEq⟩, fun ⟨σ, hσ, hEq⟩ ↦ ⟨⟨σ, hEq⟩, σ, hσ, hEq⟩⟩

/-- Every $\sigma^{[I]}$ with $\sigma \in k[\Psi(\mathfrak{S}_r)]$ lies in $D_{[I]}$. -/
theorem restrictToSet_mem_slotSubmodule (I : Finset (Fin r))
    {σ : Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)}
    (hσ : σ ∈ (psiRep k V r).asAlgebraHom.range) :
    restrictToSet k V I σ ∈ slotSubmodule k V r I :=
  mem_slotSubmodule_iff.mpr ⟨σ, hσ, rfl⟩

/-- Every $\phi \in D_{[I]}$ satisfies $\phi \circ \mathrm{setProj}_I = \phi$. -/
theorem mul_setProj_of_mem_slotSubmodule {I : Finset (Fin r)}
    {ϕ : Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)} (hϕ : ϕ ∈ slotSubmodule k V r I) :
    ϕ * setProj k V r I = ϕ := by
  obtain ⟨σ, _, rfl⟩ := mem_slotSubmodule_iff.mp hϕ
  exact restrictToSet_mul_setProj I σ

/-- Every $\phi \in D_{[I]}$ satisfies $\phi \circ \mathrm{setProj}_J = 0$ for $J \neq I$. -/
theorem mul_setProj_of_mem_slotSubmodule_of_ne {I J : Finset (Fin r)} (hIJ : I ≠ J)
    {ϕ : Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)} (hϕ : ϕ ∈ slotSubmodule k V r I) :
    ϕ * setProj k V r J = 0 := by
  obtain ⟨σ, _, rfl⟩ := mem_slotSubmodule_iff.mp hϕ
  exact restrictToSet_mul_setProj_of_ne hIJ σ

/-- The submodules $\{D_{[I]}\}_{I \subseteq \mathrm{Fin}\, r}$ are independent in
$\mathrm{End}_k(\underline{V}^{\otimes r})$. -/
theorem iSupIndep_slotSubmodule :
    iSupIndep (slotSubmodule k V r) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv h0 I hI
  have hI0 := congrArg (fun f ↦ f * setProj k V r I) h0
  rw [zero_mul, Finset.sum_mul] at hI0
  have hterm : ∀ J ∈ s, v J * setProj k V r I = if J = I then v I else 0 := fun J hJ ↦ by
    by_cases hJI : J = I
    · subst hJI
      rw [ite_eq_left rfl]
      exact mul_setProj_of_mem_slotSubmodule (hv J hJ)
    · rw [ite_eq_right hJI]
      exact mul_setProj_of_mem_slotSubmodule_of_ne hJI (hv J hJ)
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hI] at hI0
  exact hI0

/-- Independence of $\{D_{[I]}\}_{|I| = l}$ at a fixed level $l$. -/
theorem iSupIndep_slotSubmodule_level (l : ℕ) :
    iSupIndep fun I : {I : Finset (Fin r) // I.card = l} ↦ slotSubmodule k V r I.1 :=
  (iSupIndep_slotSubmodule (k := k) (V := V) (r := r)).comp Subtype.val_injective

/-- For $|I| = l \le r$, $D_{[I]} \le D(n,r)_l$. -/
theorem slotSubmodule_le_finiteDDHALevel {l : ℕ} (hl : l ≤ r) {I : Finset (Fin r)}
    (hI : I.card = l) :
    slotSubmodule k V r I ≤ (finiteDDHALevel k V hl).toSubmodule := by
  intro ϕ hϕ
  obtain ⟨σ, ⟨a, ha⟩, hσ⟩ := mem_slotSubmodule_iff.mp hϕ
  change (psiRep k V r).asAlgebraHom a = σ at ha
  subst hσ; subst ha
  clear hϕ
  induction a using MonoidAlgebra.induction_on with
  | of τ =>
    rw [Representation.asAlgebraHom_of]
    obtain ⟨μ, hμ⟩ := exists_shiftEnd_mul_subsetPermOp_eq_restrictToSet_psiRep (k := k) (V := V) I τ
    rw [hμ]
    subst hI
    exact shiftEnd_mul_subsetPermOp_mem_finiteDDHALevel hl _ I (Finset.card_map _) rfl μ
  | add a₁ a₂ ha₁ ha₂ =>
    rw [map_add, restrictToSet_add]
    exact Submodule.add_mem _ ha₁ ha₂
  | smul c a ha =>
    rw [map_smul, restrictToSet_smul]
    exact Submodule.smul_mem _ c ha

/-- Every element of `finiteDDHALevel k V hl` is contained in $\bigsqcup_{|I| = l} D_{[I]}$. -/
theorem finiteDDHALevel_le_iSup_slotSubmodule {l : ℕ} (hl : l ≤ r) :
    (finiteDDHALevel k V hl).toSubmodule ≤
      ⨆ I : {I : Finset (Fin r) // I.card = l}, slotSubmodule k V r I.1 := by
  rintro _ ⟨z, rfl⟩
  change levelDDHANonUnitalRep k V hl z ∈
    ⨆ I : {I : Finset (Fin r) // I.card = l}, slotSubmodule k V r I.1
  have hz : z ∈ Algebra.adjoin k (Set.range (LevelDDHA.s : Fin (r - 1) → LevelDDHA k r l) ∪
      Set.range (LevelDDHA.x : Equiv.Perm (Fin l) → LevelDDHA k r l)) := by
    rw [LevelDDHA.adjoin_range_s_union_range_x]; trivial
  induction hz using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨i, rfl⟩ | ⟨σ, rfl⟩
    · rw [levelDDHANonUnitalRep_s, levelProj_def, Finset.mul_sum]
      refine Submodule.sum_mem _ fun I hI ↦ ?_
      have hIc : I.card = l := (Finset.mem_powersetCard.mp hI).2
      refine Submodule.mem_iSup_of_mem ⟨I, hIc⟩ ?_
      exact restrictToSet_mem_slotSubmodule I
        ⟨MonoidAlgebra.of k _ (TauCeti.BraidGroup.transposition i),
          Representation.asAlgebraHom_of _ _⟩
    · rw [levelDDHANonUnitalRep_x, subsetPermOp_eq_restrictToSet]
      refine Submodule.mem_iSup_of_mem ⟨firstFinset r l, card_firstFinset_of_le hl⟩ ?_
      exact restrictToSet_mem_slotSubmodule (firstFinset r l)
        ⟨MonoidAlgebra.of k _ _, Representation.asAlgebraHom_of _ _⟩
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, levelDDHANonUnitalRep_one, levelProj_def,
      Finset.smul_sum]
    refine Submodule.sum_mem _ fun I hI ↦ ?_
    have hIc : I.card = l := (Finset.mem_powersetCard.mp hI).2
    refine Submodule.mem_iSup_of_mem ⟨I, hIc⟩ ?_
    rw [← restrictToSet_one I, ← restrictToSet_smul]
    exact restrictToSet_mem_slotSubmodule I (Subalgebra.smul_mem _ (Subalgebra.one_mem _) c)
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul (levelDDHANonUnitalRep k V hl)]
    have hmul_mem : ∀ u ∈ (⨆ I : {I : Finset (Fin r) // I.card = l}, slotSubmodule k V r I.1),
        ∀ v ∈ (⨆ I : {I : Finset (Fin r) // I.card = l}, slotSubmodule k V r I.1),
          u * v ∈ ⨆ I : {I : Finset (Fin r) // I.card = l}, slotSubmodule k V r I.1 := by
      intro u hu v hv
      induction hu using Submodule.iSup_induction' with
      | mem I u huI =>
        induction hv using Submodule.iSup_induction' with
        | mem J v hvJ =>
          obtain ⟨σ₁, hσ₁, rfl⟩ := mem_slotSubmodule_iff.mp huI
          obtain ⟨σ₂, ⟨a₂, ha₂⟩, rfl⟩ := mem_slotSubmodule_iff.mp hvJ
          change (psiRep k V r).asAlgebraHom a₂ = σ₂ at ha₂
          subst ha₂
          clear huI hvJ
          induction a₂ using MonoidAlgebra.induction_on with
          | of τ =>
            rw [Representation.asAlgebraHom_of, restrictToSet_def, restrictToSet_def]
            have hstep : σ₁ * setProj k V r I.1 * (psiRep k V r τ * setProj k V r J.1) =
                σ₁ * (setProj k V r I.1 * setProj k V r (J.1.map τ.toEmbedding)) *
                  psiRep k V r τ := by
              rw [psiRep_mul_setProj]
              simp only [mul_assoc]
            rw [hstep]
            by_cases hIJ : I.1 = J.1.map τ.toEmbedding
            · rw [hIJ, setProj_mul_self, mul_assoc, ← psiRep_mul_setProj, ← mul_assoc]
              refine Submodule.mem_iSup_of_mem J ?_
              have hprod : σ₁ * psiRep k V r τ ∈ (psiRep k V r).asAlgebraHom.range :=
                Subalgebra.mul_mem _ hσ₁
                  ⟨MonoidAlgebra.of k _ τ, Representation.asAlgebraHom_of _ _⟩
              exact restrictToSet_mem_slotSubmodule J.1 hprod
            · rw [setProj_mul_of_ne k V r hIJ, mul_zero, zero_mul]
              exact Submodule.zero_mem _
          | add b₁ b₂ hb₁ hb₂ =>
            rw [map_add, restrictToSet_add, mul_add]
            exact Submodule.add_mem _ hb₁ hb₂
          | smul c b hb =>
            rw [map_smul, restrictToSet_smul, mul_smul_comm]
            exact Submodule.smul_mem _ c hb
        | zero => rw [mul_zero]; exact Submodule.zero_mem _
        | add v₁ v₂ _ _ hv₁ hv₂ => rw [mul_add]; exact Submodule.add_mem _ hv₁ hv₂
      | zero => rw [zero_mul]; exact Submodule.zero_mem _
      | add u₁ u₂ _ _ hu₁ hu₂ => rw [add_mul]; exact Submodule.add_mem _ hu₁ hu₂
    exact hmul_mem _ hx _ hy

/-- Supremum form of the slot decomposition at level $l \le r$:
$D(n,r)_l = \bigsqcup_{|I| = l} D_{[I]}$ over any commutative ring $k$. -/
theorem iSup_slotSubmodule_eq_finiteDDHALevel {l : ℕ} (hl : l ≤ r) :
    (⨆ I : {I : Finset (Fin r) // I.card = l}, slotSubmodule k V r I.1) =
      (finiteDDHALevel k V hl).toSubmodule :=
  le_antisymm (iSup_le fun I ↦ slotSubmodule_le_finiteDDHALevel hl I.2)
    (finiteDDHALevel_le_iSup_slotSubmodule hl)

/-- Internal direct-sum form of the slot decomposition at level $l \le r$:
$D(n,r)_l = \bigoplus_{I \subseteq \mathrm{Fin}\, r,\, |I| = l} D_{[I]}$ over any commutative
ring $k$. -/
theorem directSum_isInternal_slotSubmodule_level {l : ℕ} (hl : l ≤ r) :
    DirectSum.IsInternal fun I : {I : Finset (Fin r) // I.card = l} ↦
      (slotSubmodule k V r I.1).comap (finiteDDHALevel k V hl).toSubmodule.subtype := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv h0 I hI
    apply Subtype.ext
    have h0' := congrArg Subtype.val h0
    rw [Submodule.coe_sum, ZeroMemClass.coe_zero] at h0'
    have hind := iSupIndep_slotSubmodule_level (k := k) (V := V) (r := r) l
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at hind
    exact hind s (fun J ↦ (v J : _)) (fun J hJ ↦ hv J hJ) h0' I hI
  · rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    have hmul : ∀ I : Finset (Fin r), I.card = l →
        x * setProj k V r I ∈ slotSubmodule k V r I := by
      intro I hI
      have hx' : x ∈ ⨆ J : {J : Finset (Fin r) // J.card = l}, slotSubmodule k V r J.1 := by
        rw [iSup_slotSubmodule_eq_finiteDDHALevel hl]; exact hx
      clear hx
      induction hx' using Submodule.iSup_induction' with
      | mem J y hyJ =>
        by_cases hJI : J.1 = I
        · subst hJI
          rw [mul_setProj_of_mem_slotSubmodule hyJ]
          exact hyJ
        · rw [mul_setProj_of_mem_slotSubmodule_of_ne hJI hyJ]
          exact Submodule.zero_mem _
      | zero => rw [zero_mul]; exact Submodule.zero_mem _
      | add y₁ y₂ _ _ h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
    let comp : {I : Finset (Fin r) // I.card = l} → (finiteDDHALevel k V hl).toSubmodule :=
      fun I ↦ ⟨x * setProj k V r I.1, slotSubmodule_le_finiteDDHALevel hl I.2 (hmul I.1 I.2)⟩
    have hsum : (⟨x, hx⟩ : (finiteDDHALevel k V hl).toSubmodule) =
        ∑ I : {I : Finset (Fin r) // I.card = l}, comp I := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      obtain ⟨z, hz⟩ := hx
      change levelDDHANonUnitalRep k V hl z = x at hz
      subst hz
      have hxl : levelDDHANonUnitalRep k V hl z * levelProj k V r l =
          levelDDHANonUnitalRep k V hl z := levelDDHANonUnitalRep_mul_levelProj z
      calc levelDDHANonUnitalRep k V hl z
          = levelDDHANonUnitalRep k V hl z * levelProj k V r l := hxl.symm
        _ = ∑ I ∈ Finset.powersetCard l Finset.univ,
              levelDDHANonUnitalRep k V hl z * setProj k V r I := by
            rw [levelProj_def, Finset.mul_sum]
        _ = ∑ I : {I : Finset (Fin r) // I.card = l},
              levelDDHANonUnitalRep k V hl z * setProj k V r I.1 := by
            refine Finset.sum_bij (fun I hI ↦ ⟨I, (Finset.mem_powersetCard.mp hI).2⟩)
              (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun I _ ↦ ⟨I.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, I.2⟩, rfl⟩)
              (fun _ _ ↦ rfl)
    rw [hsum]
    exact Submodule.sum_mem _ fun I _ ↦ Submodule.mem_iSup_of_mem I (hmul I.1 I.2)

/-- Supremum form of the full slot decomposition:
$D(n,r) = \bigsqcup_{I \subseteq \mathrm{Fin}\, r} D_{[I]}$ over any commutative ring $k$. -/
theorem iSup_slotSubmodule_eq_finiteDDHA :
    (⨆ I : Finset (Fin r), slotSubmodule k V r I) = (finiteDDHA k V r).toSubmodule := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun I ↦ ?_
    have hle : I.card ≤ r := by simpa using Finset.card_le_univ I
    exact (slotSubmodule_le_finiteDDHALevel hle rfl).trans
      (finiteDDHALevel_toSubmodule_le_finiteDDHA hle)
  · rw [← iSup_finiteDDHALevel_eq_finiteDDHA]
    refine iSup_le fun l ↦ ?_
    rw [← iSup_slotSubmodule_eq_finiteDDHALevel (Nat.lt_succ_iff.mp l.2)]
    exact iSup_le fun I ↦ le_iSup (slotSubmodule k V r) I.1

/-- Internal direct-sum form of the full slot decomposition:
$D(n,r) = \bigoplus_{I \subseteq \mathrm{Fin}\, r} D_{[I]}$ over any commutative ring $k$. -/
theorem directSum_isInternal_slotSubmodule :
    DirectSum.IsInternal fun I : Finset (Fin r) ↦
      (slotSubmodule k V r I).comap (finiteDDHA k V r).toSubmodule.subtype := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv h0 I hI
    apply Subtype.ext
    have h0' := congrArg Subtype.val h0
    rw [Submodule.coe_sum, ZeroMemClass.coe_zero] at h0'
    have hind := iSupIndep_slotSubmodule (k := k) (V := V) (r := r)
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at hind
    exact hind s (fun J ↦ (v J : _)) (fun J hJ ↦ hv J hJ) h0' I hI
  · rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    have hmul : ∀ I : Finset (Fin r), x * setProj k V r I ∈ slotSubmodule k V r I := by
      intro I
      have hx' : x ∈ ⨆ J : Finset (Fin r), slotSubmodule k V r J := by
        rw [iSup_slotSubmodule_eq_finiteDDHA]; exact hx
      clear hx
      induction hx' using Submodule.iSup_induction' with
      | mem J y hyJ =>
        by_cases hJI : J = I
        · subst hJI
          rw [mul_setProj_of_mem_slotSubmodule hyJ]
          exact hyJ
        · rw [mul_setProj_of_mem_slotSubmodule_of_ne hJI hyJ]
          exact Submodule.zero_mem _
      | zero => rw [zero_mul]; exact Submodule.zero_mem _
      | add y₁ y₂ _ _ h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
    let comp : Finset (Fin r) → (finiteDDHA k V r).toSubmodule := fun I ↦
      ⟨x * setProj k V r I, Subalgebra.mul_mem _ hx (setProj_mem_finiteDDHA I)⟩
    have hsum : (⟨x, hx⟩ : (finiteDDHA k V r).toSubmodule) = ∑ I : Finset (Fin r), comp I := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      calc x = x * ∑ I : Finset (Fin r), setProj k V r I := by rw [sum_setProj, mul_one]
        _ = ∑ I : Finset (Fin r), x * setProj k V r I := Finset.mul_sum _ _ _
    rw [hsum]
    exact Submodule.sum_mem _ fun I _ ↦ Submodule.mem_iSup_of_mem I (hmul I)

/-- Explicit slot decomposition of any $\phi \in D(n,r)$: there exists a family
$\tau : \mathrm{Finset}\,(\mathrm{Fin}\, r) \to k[\Psi(\mathfrak{S}_r)]$ such that
$\phi = \sum_I \tau_I^{[I]}$. -/
theorem exists_sum_restrictToSet_eq_of_mem_finiteDDHA
    {ϕ : Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)} (hϕ : ϕ ∈ finiteDDHA k V r) :
    ∃ τ : Finset (Fin r) → Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V),
      (∀ I, τ I ∈ (psiRep k V r).asAlgebraHom.range) ∧
        ϕ = ∑ I : Finset (Fin r), restrictToSet k V I (τ I) := by
  have hcomp : ∀ I : Finset (Fin r), ϕ * setProj k V r I ∈ slotSubmodule k V r I := by
    intro I
    have hx' : ϕ ∈ ⨆ J : Finset (Fin r), slotSubmodule k V r J := by
      rw [iSup_slotSubmodule_eq_finiteDDHA]; exact hϕ
    clear hϕ
    induction hx' using Submodule.iSup_induction' with
    | mem J y hyJ =>
      by_cases hJI : J = I
      · subst hJI
        rw [mul_setProj_of_mem_slotSubmodule hyJ]
        exact hyJ
      · rw [mul_setProj_of_mem_slotSubmodule_of_ne hJI hyJ]
        exact Submodule.zero_mem _
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add y₁ y₂ _ _ h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
  have hex : ∀ I : Finset (Fin r),
      ∃ σ ∈ (psiRep k V r).asAlgebraHom.range,
        restrictToSet k V I σ = ϕ * setProj k V r I :=
    fun I ↦ mem_slotSubmodule_iff.mp (hcomp I)
  choose τ hτ hEq using hex
  refine ⟨τ, hτ, ?_⟩
  calc ϕ = ϕ * ∑ I : Finset (Fin r), setProj k V r I := by rw [sum_setProj, mul_one]
    _ = ∑ I : Finset (Fin r), ϕ * setProj k V r I := Finset.mul_sum _ _ _
    _ = ∑ I : Finset (Fin r), restrictToSet k V I (τ I) :=
        Finset.sum_congr rfl fun I _ ↦ (hEq I).symm

/-- Linear independence of the family $\{E_{J, I} \circ x_\sigma^I \mid |I| = |J| = l,\,
\sigma \in \mathfrak{S}_l\}$ over any commutative ring $k$ when $V$ has a finite basis of size
$n \ge r$. -/
theorem linearIndependent_shiftEnd_mul_subsetPermOp
    {n l : ℕ} (b : Module.Basis (Fin n) k V) (hr : r ≤ n) :
    LinearIndependent k
      (fun p : {J : Finset (Fin r) // J.card = l} ×
          {I : Finset (Fin r) // I.card = l} × Equiv.Perm (Fin l) ↦
        shiftEnd k V p.1.1 p.2.1.1 p.1.2 p.2.1.2 *
          subsetPermOp k V p.2.1.1 p.2.1.2 p.2.2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc ⟨J, I, σ⟩
  let v : Fin r → EnhancedSpace k V := fun i ↦
    if i ∈ I.1 then ofVec k V (b (Fin.castLE hr i)) else eta k V
  have hmemI : PiTensorProduct.tprod k v ∈ setSubspace k V r I.1 :=
    tprod_ofVec_eta_mem_setSubspace k V r I.1 (fun i ↦ b (Fin.castLE hr i))
  have hact := congrArg (fun f ↦ setProj k V r J.1 (f (PiTensorProduct.tprod k v))) hc
  rw [LinearMap.zero_apply, map_zero, LinearMap.sum_apply, map_sum] at hact
  have hterm : ∀ p : {J : Finset (Fin r) // J.card = l} ×
      {I : Finset (Fin r) // I.card = l} × Equiv.Perm (Fin l),
      setProj k V r J.1 ((c p • (shiftEnd k V p.1.1 p.2.1.1 p.1.2 p.2.1.2 *
          subsetPermOp k V p.2.1.1 p.2.1.2 p.2.2)) (PiTensorProduct.tprod k v)) =
        if p.1 = J ∧ p.2.1 = I then
          c p • (shiftEnd k V J.1 I.1 J.2 I.2 * subsetPermOp k V I.1 I.2 p.2.2)
            (PiTensorProduct.tprod k v)
        else 0 := fun ⟨J', I', μ⟩ ↦ by
    rw [LinearMap.smul_apply, map_smul]
    by_cases hI' : I' = I
    · subst hI'
      by_cases hJ' : J' = J
      · subst hJ'
        simp only [and_self, ite_true]
        congr 1
        rw [← mul_apply_eq_comp, ← mul_assoc, setProj_mul_shiftEnd]
      · simp only [hJ', false_and, ite_false]
        have hne : J.1 ≠ J'.1 := fun h ↦ hJ' (Subtype.ext h.symm)
        have hz : setProj k V r J.1 * shiftEnd k V J'.1 I'.1 J'.2 I'.2 = 0 := by
          rw [← setProj_mul_shiftEnd J'.1 I'.1 J'.2 I'.2, ← mul_assoc,
            setProj_mul_of_ne k V r hne, zero_mul]
        rw [← mul_apply_eq_comp, ← mul_assoc, hz, zero_mul, LinearMap.zero_apply, smul_zero]
    · simp only [hI', and_false, ite_false]
      have hne : I'.1 ≠ I.1 := fun h ↦ hI' (Subtype.ext h)
      have hz : subsetPermOp k V I'.1 I'.2 μ (PiTensorProduct.tprod k v) = 0 := by
        rw [← (mem_setSubspace_iff_setProj_eq_self k V r).mp hmemI, ← mul_apply_eq_comp,
          subsetPermOp_mul_setProj_of_ne I'.2 hne, LinearMap.zero_apply]
      rw [mul_apply_eq_comp, hz, map_zero, map_zero, smul_zero]
  rw [Finset.sum_congr rfl (fun p _ ↦ hterm p)] at hact
  have hsumJ :
      (∑ p : {J : Finset (Fin r) // J.card = l} ×
          {I : Finset (Fin r) // I.card = l} × Equiv.Perm (Fin l),
        if p.1 = J ∧ p.2.1 = I then
          c p • (shiftEnd k V J.1 I.1 J.2 I.2 * subsetPermOp k V I.1 I.2 p.2.2)
            (PiTensorProduct.tprod k v)
        else 0) =
      ∑ μ : Equiv.Perm (Fin l),
        c (J, I, μ) • (shiftEnd k V J.1 I.1 J.2 I.2 * subsetPermOp k V I.1 I.2 μ)
          (PiTensorProduct.tprod k v) := by
    rw [Fintype.sum_prod_type]
    have houter : ∀ J' : {J : Finset (Fin r) // J.card = l},
        (∑ q : {I : Finset (Fin r) // I.card = l} × Equiv.Perm (Fin l),
          if J' = J ∧ q.1 = I then
            c (J', q) • (shiftEnd k V J.1 I.1 J.2 I.2 * subsetPermOp k V I.1 I.2 q.2)
              (PiTensorProduct.tprod k v)
          else 0) =
        if J' = J then
          ∑ μ : Equiv.Perm (Fin l),
            c (J, I, μ) • (shiftEnd k V J.1 I.1 J.2 I.2 * subsetPermOp k V I.1 I.2 μ)
              (PiTensorProduct.tprod k v)
        else 0 := fun J' ↦ by
      by_cases hJ' : J' = J
      · subst hJ'
        rw [ite_eq_left rfl, Fintype.sum_prod_type]
        have hinner : ∀ I' : {I : Finset (Fin r) // I.card = l},
            (∑ μ : Equiv.Perm (Fin l),
              if J' = J' ∧ I' = I then
                c (J', I', μ) • (shiftEnd k V J'.1 I.1 J'.2 I.2 * subsetPermOp k V I.1 I.2 μ)
                  (PiTensorProduct.tprod k v)
              else 0) =
            if I' = I then
              ∑ μ : Equiv.Perm (Fin l),
                c (J', I, μ) • (shiftEnd k V J'.1 I.1 J'.2 I.2 * subsetPermOp k V I.1 I.2 μ)
                  (PiTensorProduct.tprod k v)
            else 0 := fun I' ↦ by
          by_cases hI' : I' = I
          · subst hI'; simp
          · simp [hI']
        rw [Finset.sum_congr rfl (fun I' _ ↦ hinner I'), Finset.sum_ite_eq',
          ite_eq_left (Finset.mem_univ I)]
      · simp [hJ']
    rw [Finset.sum_congr rfl (fun J' _ ↦ houter J'), Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ J)]
  rw [hsumJ] at hact
  let fBase : Fin r → Fin (n + 1) := fun i ↦
    if i ∈ I.1 then Fin.castSucc (Fin.castLE hr i) else Fin.last n
  let B := Basis.piTensorProduct (fun _ : Fin r ↦ EnhancedSpace.finBasis b)
  have hv_basis : PiTensorProduct.tprod k v = B fBase := by
    rw [Basis.piTensorProduct_apply]
    congr 1; funext i
    by_cases hi : i ∈ I.1
    · simp only [v, fBase, hi, ite_true, EnhancedSpace.finBasis_castSucc]
    · simp only [v, fBase, hi, ite_false, EnhancedSpace.finBasis_last]
  have heval : ∀ μ : Equiv.Perm (Fin l),
      (shiftEnd k V J.1 I.1 J.2 I.2 * subsetPermOp k V I.1 I.2 μ) (PiTensorProduct.tprod k v) =
        B (fBase ∘ (shiftPerm I.1 J.1 I.2 J.2 * subsetPermEmb I.1 I.2 μ).symm) := fun μ ↦ by
    rw [shiftEnd_mul_subsetPermOp, restrictToSet_apply_of_mem hmemI, hv_basis,
      Basis.piTensorProduct_apply, permTensorRep_apply, LinearEquiv.coe_toLinearMap,
      PiTensorProduct.reindex_tprod, Basis.piTensorProduct_apply]
    rfl
  rw [Finset.sum_congr rfl (fun μ _ ↦ by rw [heval μ])] at hact
  let target := fBase ∘ (shiftPerm I.1 J.1 I.2 J.2 * subsetPermEmb I.1 I.2 σ).symm
  have hcoord := congrArg (B.coord target) hact
  rw [map_zero, map_sum] at hcoord
  have hsingle : ∀ μ : Equiv.Perm (Fin l),
      B.coord target (c (J, I, μ) • B (fBase ∘
          (shiftPerm I.1 J.1 I.2 J.2 * subsetPermEmb I.1 I.2 μ).symm)) =
      if μ = σ then c (J, I, σ) else 0 := fun μ ↦ by
    rw [map_smul, B.coord_apply, B.repr_self, Finsupp.single_apply, smul_eq_mul]
    by_cases hμσ : μ = σ
    · subst hμσ; simp [target]
    · rw [ite_eq_right hμσ, ite_eq_right, mul_zero]
      intro hfun
      apply hμσ
      apply Equiv.ext
      intro t
      have hidx := congrFun hfun (J.1.orderEmbOfFin J.2 (σ t))
      let πσ := shiftPerm I.1 J.1 I.2 J.2 * subsetPermEmb I.1 I.2 σ
      let πμ := shiftPerm I.1 J.1 I.2 J.2 * subsetPermEmb I.1 I.2 μ
      have hπσ : πσ.symm (J.1.orderEmbOfFin J.2 (σ t)) = I.1.orderEmbOfFin I.2 t := by
        rw [Equiv.symm_apply_eq]
        change _ = shiftPerm I.1 J.1 I.2 J.2 (subsetPermEmb I.1 I.2 σ (I.1.orderEmbOfFin I.2 t))
        rw [subsetPermEmb_apply_orderEmbOfFin, shiftPerm_apply_orderEmbOfFin]
      have hπμ : πμ.symm (J.1.orderEmbOfFin J.2 (σ t)) =
          I.1.orderEmbOfFin I.2 (μ⁻¹ (σ t)) := by
        rw [Equiv.symm_apply_eq]
        change _ = shiftPerm I.1 J.1 I.2 J.2
          (subsetPermEmb I.1 I.2 μ (I.1.orderEmbOfFin I.2 (μ⁻¹ (σ t))))
        rw [subsetPermEmb_apply_orderEmbOfFin,
          show μ (μ⁻¹ (σ t)) = σ t from Equiv.apply_symm_apply μ (σ t),
          shiftPerm_apply_orderEmbOfFin]
      change fBase (πμ.symm (J.1.orderEmbOfFin J.2 (σ t))) =
        fBase (πσ.symm (J.1.orderEmbOfFin J.2 (σ t))) at hidx
      rw [hπμ, hπσ] at hidx
      have hm1 : I.1.orderEmbOfFin I.2 (μ⁻¹ (σ t)) ∈ I.1 := I.1.orderEmbOfFin_mem I.2 _
      have hm2 : I.1.orderEmbOfFin I.2 t ∈ I.1 := I.1.orderEmbOfFin_mem I.2 _
      simp only [fBase, hm1, hm2, ite_true] at hidx
      have hval := Fin.castLE_injective hr (Fin.castSucc_injective _ hidx)
      have ht := (I.1.orderEmbOfFin I.2).injective hval
      exact (Equiv.Perm.inv_eq_iff_eq.mp ht).symm
  rw [Finset.sum_congr rfl (fun μ _ ↦ hsingle μ), Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ σ)] at hcoord
  exact hcoord

/-- Over any commutative ring $k$, the span of
$\{E_{J, I} \circ x_\sigma^I \mid |I| = |J| = l,\, \sigma \in \mathfrak{S}_l\}$ equals $D(n,r)_l$
for $l \le r$. -/
theorem span_shiftEnd_mul_subsetPermOp_eq_finiteDDHALevel {l : ℕ} (hl : l ≤ r) :
    Submodule.span k
        (Set.range fun p : {J : Finset (Fin r) // J.card = l} ×
            {I : Finset (Fin r) // I.card = l} × Equiv.Perm (Fin l) ↦
          shiftEnd k V p.1.1 p.2.1.1 p.1.2 p.2.1.2 *
            subsetPermOp k V p.2.1.1 p.2.1.2 p.2.2) =
      (finiteDDHALevel k V hl).toSubmodule := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨⟨J, I, σ⟩, rfl⟩
    exact shiftEnd_mul_subsetPermOp_mem_finiteDDHALevel hl J.1 I.1 J.2 I.2 σ
  · rw [← iSup_slotSubmodule_eq_finiteDDHALevel hl]
    refine iSup_le fun I ↦ ?_
    intro ϕ hϕ
    obtain ⟨σ, ⟨a, ha⟩, hσ⟩ := mem_slotSubmodule_iff.mp hϕ
    change (psiRep k V r).asAlgebraHom a = σ at ha
    subst hσ; subst ha
    clear hϕ
    induction a using MonoidAlgebra.induction_on with
    | of τ =>
      rw [Representation.asAlgebraHom_of]
      obtain ⟨μ, hμ⟩ := exists_shiftEnd_mul_subsetPermOp_eq_restrictToSet_psiRep
        (k := k) (V := V) I.1 τ
      rw [hμ]
      let J : {J : Finset (Fin r) // J.card = l} :=
        ⟨I.1.map τ.toEmbedding, by rw [Finset.card_map, I.2]⟩
      let μ' : Equiv.Perm (Fin l) := Equiv.permCongr (Equiv.cast (congrArg Fin I.2)) μ
      have hEq : shiftEnd k V (I.1.map τ.toEmbedding) I.1 (Finset.card_map _) rfl *
            subsetPermOp k V I.1 rfl μ =
          shiftEnd k V J.1 I.1 J.2 I.2 * subsetPermOp k V I.1 I.2 μ' := by
        cases I with
        | mk I hI =>
          subst hI
          rfl
      rw [hEq]
      exact Submodule.subset_span ⟨(J, I, μ'), rfl⟩
    | add a₁ a₂ ha₁ ha₂ =>
      rw [map_add, restrictToSet_add]
      exact Submodule.add_mem _ ha₁ ha₂
    | smul c a ha =>
      rw [map_smul, restrictToSet_smul]
      exact Submodule.smul_mem _ c ha

end SlotDecomposition

/-! ### 3. Proof of Conjecture 5.4 of `[BYY]` (Theorem 2.4) -/

section MainTheorem

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n r : ℕ}

/-- Every element of $k[\Psi(\mathfrak{S}_r)]$ belongs to $D(n,r)^V$. -/
theorem psiRep_asAlgebraHom_range_le_parabolicInvariantsDDHA :
    (psiRep k V r).asAlgebraHom.range ≤ parabolicInvariantsDDHA k V r := by
  intro σ hσ
  rw [mem_parabolicInvariantsDDHA_iff]
  refine ⟨psiRep_asAlgebraHom_range_le_finiteDDHA hσ, fun v ↦ ?_⟩
  obtain ⟨a, ha⟩ := hσ
  change (psiRep k V r).asAlgebraHom a = σ at ha
  subst ha
  exact (commute_permTensorRep_asAlgebraHom_glTensorPowerRep k (EnhancedSpace k V) r a
    (expGL k V v)).symm.eq

/-- Over any commutative ring $k$, if $V$ has a finite basis $b$ of size $n \ge r$, then the
unipotent-invariant subalgebra equals the symmetric-group algebra image:
$$D(n,r)^V = k[\Psi(\mathfrak{S}_r)].$$ -/
theorem parabolicInvariantsDDHA_eq_psiRep_range
    (b : Module.Basis (Fin n) k V) (hr : r ≤ n) :
    parabolicInvariantsDDHA k V r = (psiRep k V r).asAlgebraHom.range := by
  refine le_antisymm ?_ psiRep_asAlgebraHom_range_le_parabolicInvariantsDDHA
  intro σ hσ
  rw [mem_parabolicInvariantsDDHA_iff] at hσ
  obtain ⟨hσD, hσV⟩ := hσ
  obtain ⟨τI, hτI_mem, hσ_eq⟩ := exists_sum_restrictToSet_eq_of_mem_finiteDDHA hσD
  -- Let τ := τ_univ ∈ k[Ψ(S_r)]; by downward induction on m = r - k, τ_I^{[I]} = τ^{[I]} for all
  -- |I| ≥ r - m.
  set τ : Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V) := τI Finset.univ
  have hτ_mem : τ ∈ (psiRep k V r).asAlgebraHom.range := hτI_mem Finset.univ
  have hind : ∀ m : ℕ, ∀ I : Finset (Fin r), r - m ≤ I.card →
      restrictToSet k V I (τI I) = restrictToSet k V I τ := by
    intro m
    induction m with
    | zero =>
      intro I hI
      have hcard : I.card = (Finset.univ : Finset (Fin r)).card := by
        have hle : I.card ≤ r := by simpa using Finset.card_le_univ I
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      have hIuniv : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hcard)
      subst hIuniv
      rfl
    | succ m ih =>
      intro I hI
      by_cases hgt : r - m ≤ I.card
      · exact ih I hgt
      · have hIcard : I.card = r - (m + 1) := by omega
        have hIlt : I.card < r := by omega
        have hIne : I ≠ Finset.univ := by
          intro h
          rw [h, Finset.card_univ, Fintype.card_fin] at hIlt
          exact lt_irrefl r hIlt
        -- Compare (σ ∘ Φ(e^w))(b_I) and (Φ(e^w) ∘ σ)(b_I) for all w : V.
        have heq_diff : ∀ w : V,
            τ (tensorADiff b hr w Iᶜ) = τI I (tensorADiff b hr w Iᶜ) := by
          intro w
          let bI := tensorB b hr Iᶜ
          let aI := tensorA b hr w Iᶜ
          let dI := tensorADiff b hr w Iᶜ
          have haI_eq : aI = bI + dI := (tensorB_add_tensorADiff b hr w Iᶜ).symm
          have hshear : phiRep k V r (expGL k V w) bI = aI := phiRep_expGL_tensorB b hr w Iᶜ
          -- Compute σ(aI) = τ_I(bI) + τ(dI).
          have hlhs : σ (phiRep k V r (expGL k V w) bI) = τI I bI + τ dI := by
            rw [hshear, hσ_eq, LinearMap.sum_apply]
            have hterm : ∀ K : Finset (Fin r),
                restrictToSet k V K (τI K) aI =
                  if K = I then τI I bI
                  else if I.card < K.card then restrictToSet k V K τ dI
                  else 0 := fun K ↦ by
              by_cases hKI : K = I
              · subst hKI
                rw [ite_eq_left rfl, restrictToSet_def, mul_apply_eq_comp]
                have hproj : setProj k V r K aI = bI := by
                  simpa only [compl_compl] using setProj_compl_tensorA b hr w Kᶜ
                rw [hproj]
              · rw [ite_eq_right hKI]
                by_cases hKgt : I.card < K.card
                · rw [ite_eq_left hKgt]
                  have hKm : r - m ≤ K.card := by omega
                  rw [ih K hKm, haI_eq, map_add]
                  have hb0 : restrictToSet k V K τ bI = 0 := by
                    have hne : K ≠ Iᶜᶜ := by simpa only [compl_compl] using hKI
                    rw [restrictToSet_def, mul_apply_eq_comp,
                      setProj_tensorB_of_ne b hr hne, map_zero]
                  rw [hb0, zero_add]
                · rw [ite_eq_right hKgt, restrictToSet_def, mul_apply_eq_comp]
                  have hnot : ¬ I ⊆ K := by
                    intro hsub
                    have hlt : I.card < K.card :=
                      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hKI⟩)
                    exact hKgt hlt
                  have hnot' : ¬ Iᶜᶜ ⊆ K := by simpa only [compl_compl] using hnot
                  rw [setProj_tensorA_eq_zero_of_not_subset_compl b hr w hnot', map_zero]
            rw [Finset.sum_congr rfl (fun K _ ↦ hterm K)]
            have hsplit : (∑ K : Finset (Fin r),
                if K = I then τI I bI
                else if I.card < K.card then restrictToSet k V K τ dI
                else 0) =
                τI I bI + ∑ K ∈ Finset.univ.filter (fun K : Finset (Fin r) ↦ I.card < K.card),
                  restrictToSet k V K τ dI := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ I)]
              congr 1
              · simp
              · rw [Finset.sum_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ I),
                  show (if I.card < I.card then restrictToSet k V I τ dI else 0) = 0 from by simp,
                  zero_add]
                refine Finset.sum_congr rfl fun K hK ↦ ?_
                have hKI : K ≠ I := (Finset.mem_erase.mp hK).1
                rw [ite_eq_right hKI]
            rw [hsplit]
            congr 1
            have hsum_d :
                ∑ K ∈ Finset.univ.filter (fun K : Finset (Fin r) ↦ I.card < K.card),
                  restrictToSet k V K τ dI = τ dI := by
              have hsum_proj :
                  (∑ K ∈ Finset.univ.filter (fun K : Finset (Fin r) ↦ I.card < K.card),
                    setProj k V r K) dI = dI := by
                rw [LinearMap.sum_apply]
                simpa only [compl_compl] using sum_setProj_card_gt_tensorADiff b hr w Iᶜ
              calc ∑ K ∈ Finset.univ.filter (fun K : Finset (Fin r) ↦ I.card < K.card),
                      restrictToSet k V K τ dI
                  = τ ((∑ K ∈ Finset.univ.filter (fun K : Finset (Fin r) ↦ I.card < K.card),
                      setProj k V r K) dI) := by
                    rw [LinearMap.sum_apply, map_sum]
                    rfl
                _ = τ dI := by rw [hsum_proj]
            exact hsum_d
          -- Compute Φ(e^w)(σ(bI)) = τ_I(bI) + τ_I(dI).
          have hrhs : phiRep k V r (expGL k V w) (σ bI) = τI I bI + τI I dI := by
            have hσb : σ bI = τI I bI := by
              rw [hσ_eq, LinearMap.sum_apply]
              have hterm : ∀ K : Finset (Fin r),
                  restrictToSet k V K (τI K) bI = if K = I then τI I bI else 0 := fun K ↦ by
                by_cases hKI : K = I
                · subst hKI
                  rw [ite_eq_left rfl, restrictToSet_def, mul_apply_eq_comp]
                  simpa only [compl_compl] using congrArg (τI K) (setProj_compl_tensorB b hr Kᶜ)
                · rw [ite_eq_right hKI, restrictToSet_def, mul_apply_eq_comp]
                  have hne : K ≠ Iᶜᶜ := by simpa only [compl_compl] using hKI
                  rw [setProj_tensorB_of_ne b hr hne, map_zero]
              rw [Finset.sum_congr rfl (fun K _ ↦ hterm K), Finset.sum_ite_eq',
                ite_eq_left (Finset.mem_univ I)]
            rw [hσb]
            obtain ⟨a, ha⟩ := hτI_mem I
            have hcomm : phiRep k V r (expGL k V w) * τI I =
                τI I * phiRep k V r (expGL k V w) := by
              rw [← ha]
              exact (commute_permTensorRep_asAlgebraHom_glTensorPowerRep k (EnhancedSpace k V) r a
                (expGL k V w)).symm.eq
            calc phiRep k V r (expGL k V w) (τI I bI)
                = (phiRep k V r (expGL k V w) * τI I) bI := rfl
              _ = (τI I * phiRep k V r (expGL k V w)) bI := by rw [hcomm]
              _ = τI I (phiRep k V r (expGL k V w) bI) := rfl
              _ = τI I (bI + dI) := by rw [hshear, haI_eq]
              _ = τI I bI + τI I dI := map_add _ _ _
          have hcomm_eq : phiRep k V r (expGL k V w) (σ bI) =
              σ (phiRep k V r (expGL k V w) bI) :=
            LinearMap.congr_fun (hσV w) bI
          rw [hlhs, hrhs] at hcomm_eq
          exact (add_left_cancel hcomm_eq).symm
        have hmul := mul_setProj_eq_of_tensorADiff_compl b hr hτ_mem (hτI_mem I) hIne heq_diff
        exact hmul.symm
  have hall : ∀ I : Finset (Fin r), restrictToSet k V I (τI I) = restrictToSet k V I τ :=
    fun I ↦ hind r I (by simp)
  have hστ : σ = τ := by
    rw [hσ_eq, Finset.sum_congr rfl (fun I _ ↦ hall I), sum_restrictToSet]
  rw [hστ]
  exact hτ_mem

end MainTheorem

section MainTheoremField

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] {r : ℕ}

/-- Coordinate-free field form of unipotent-invariant equality: over any field $k$, if
$r \le \dim_k V$ with $V$ finite-dimensional, then $D(n,r)^V = k[\Psi(\mathfrak{S}_r)]$. -/
theorem parabolicInvariantsDDHA_eq_psiRep_range_of_le_finrank
    (hr : r ≤ Module.finrank k V) :
    parabolicInvariantsDDHA k V r = (psiRep k V r).asAlgebraHom.range :=
  parabolicInvariantsDDHA_eq_psiRep_range (Module.finBasis k V) hr

/-- Parabolic double-centralizer invariant theorem: over an infinite field $k$ with $(r!) \neq 0$,
if $V$ is finite-dimensional and $r \le \dim_k V$, then
$$\mathrm{End}_{\underline{\mathrm{GL}(V)} \rtimes \mathbf{G}_m}(\underline{V}^{\otimes r}) =
k[\Psi(\mathfrak{S}_r)].$$ -/
theorem centralizer_parabolicSubgroup_eq_psiRep_range
    [Infinite k] [NeZero (r ! : k)] (hr : r ≤ Module.finrank k V) :
    Subalgebra.centralizer k (phiRep k V r '' (parabolicSubgroup k V : Set _)) =
      (psiRep k V r).asAlgebraHom.range := by
  rw [centralizer_parabolicSubgroup_eq_parabolicInvariantsDDHA,
    parabolicInvariantsDDHA_eq_psiRep_range_of_le_finrank hr]

/-- Characteristic-zero specialization of `centralizer_parabolicSubgroup_eq_psiRep_range`, over
any characteristic-zero field $k$ with $V$ finite-dimensional and $r \le \dim_k V$. -/
theorem centralizer_parabolicSubgroup_eq_psiRep_range_of_charZero
    [CharZero k] (hr : r ≤ Module.finrank k V) :
    Subalgebra.centralizer k (phiRep k V r '' (parabolicSubgroup k V : Set _)) =
      (psiRep k V r).asAlgebraHom.range := by
  rw [centralizer_parabolicSubgroup_eq_parabolicInvariantsDDHA_of_charZero,
    parabolicInvariantsDDHA_eq_psiRep_range_of_le_finrank hr]

end MainTheoremField

end Papers.arxiv_2111_08281

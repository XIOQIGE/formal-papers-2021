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

public import Papers.arxiv_2111_08281.TensorDecomposition

import TauCeti.RepresentationTheory.AsAlgebraHom

/-!
# Unipotent Difference Tensors and the Key Vanishing Lemma (`arXiv:2111.08281v1`, §2)

Over any commutative ring $k$ (hence directly over any field and over $\mathbb{C}$), this module
formalizes the unipotent difference tensors $A_w^J \in \underline{V}^{\otimes r}$, their behavior
under the diagonal unipotent shear $\Phi(e^w)$ and the slot/level projections onto
$\underline{V}_I^{\otimes r}$ and $\underline{V}_l^{\otimes r}$, and the key symmetric-group
vanishing lemma of Section 2 of Bin Liu, *Invariants and dualities of a certain parabolic group*
(`arXiv:2111.08281v1`, `main.tex`, lines 361–432 and 448–464), under
standard Lean axioms.

Given a basis $b = \{v_0, \dots, v_{n-1}\}$ of $V$ with $r \le n$, a vector $w \in V$, and a subset
$J \subseteq \mathrm{Fin}\, r$, one defines:
- $a_i = w + \eta$ for $i \in J$ and $a_i = b_i$ for $i \notin J$ (`slotVecA`),
- $b_i = \eta$ for $i \in J$ and $b_i = b_i$ for $i \notin J$ (`slotVecB`),
- $A_w^J = a_1 \otimes \cdots \otimes a_r - b_1 \otimes \cdots \otimes b_r$ (`tensorADiff`).

## Main declarations

- `Papers.arxiv_2111_08281.slotVecA`, `slotVecB`, `tensorA`, `tensorB`, `tensorADiff`:
  slot vectors $a_i, b_i \in \underline{V}$, pure tensors $a_1 \otimes \cdots \otimes a_r$ and
  $b_1 \otimes \cdots \otimes b_r$, and difference tensor $A_w^J \in \underline{V}^{\otimes r}$.
- `Papers.arxiv_2111_08281.tensorB_mem_setSubspace`, `setProj_compl_tensorB`,
  `setProj_tensorB_of_ne`, `phiRep_expGL_tensorB`, `phiRep_expGL_tensorB_eq_add`:
  membership $b_1 \otimes \cdots \otimes b_r \in \underline{V}_{J^c}^{\otimes r}$ and the shear
  expansion $\Phi(e^w)(b_1 \otimes \cdots \otimes b_r) = b_1 \otimes \cdots \otimes b_r + A_w^J$.
- `Papers.arxiv_2111_08281.setProj_tensorADiff_eq_zero_of_not_ssubset`,
  `setProj_tensorADiff_eq_zero_of_card_le`, `levelProj_tensorADiff_eq_zero_of_le`,
  `sum_setProj_ssubset_tensorADiff`, `sum_setProj_card_gt_tensorADiff`: support of $A_w^J$ strictly
  above the slot subset $J^c$ and strictly above level $|J^c|$.
- `Papers.arxiv_2111_08281.setSubspace_compl_le_ker_of_tensorADiff`,
  `apply_eq_zero_of_mem_setSubspace_compl_of_tensorADiff`,
  `mul_setProj_compl_eq_zero_of_tensorADiff`, `setSubspace_le_ker_of_tensorADiff_compl`,
  `mul_setProj_eq_of_tensorADiff_compl`: key vanishing theorem showing that any
  $\delta \in k[\Psi(\mathfrak{S}_r)]$ annihilating $A_w^J$ for all $w \in V$ (with
  $J \neq \emptyset$ and $r \le n$) vanishes on $\underline{V}_{J^c}^{\otimes r}$.

## Source correspondence

- `main.tex` (`arXiv:2111.08281v1`, Section 2):
  - Lines 361–369 (definitions of $a_i$, $b_i$, and $A_w^J$): `slotVecA`, `slotVecB`, `tensorA`,
    `tensorB`, `tensorADiff`.
  - `\label{key lemma}` (lines 370–432): `setSubspace_compl_le_ker_of_tensorADiff`,
    `apply_eq_zero_of_mem_setSubspace_compl_of_tensorADiff`,
    `mul_setProj_compl_eq_zero_of_tensorADiff`, `setSubspace_le_ker_of_tensorADiff_compl`,
    `mul_setProj_eq_of_tensorADiff_compl`.
  - Lines 448–464 (shear identity and degree support of $A_w^J$): `tensorB_mem_setSubspace`,
    `phiRep_expGL_tensorB`, `phiRep_expGL_tensorB_eq_add`,
    `setProj_tensorADiff_eq_zero_of_not_ssubset`, `setProj_tensorADiff_eq_zero_of_card_le`,
    `sum_setProj_card_gt_tensorADiff`.
-/

@[expose] public section

open scoped _root_.TensorProduct

namespace Papers.arxiv_2111_08281

/-! ### 1. Slot Vectors $a_i, b_i$ and Difference Tensors $A_w^J$ -/

section Definitions
variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n r : ℕ}

/-- The $i$-th tensor slot vector $a_i \in \underline{V}$ associated to a basis $b$ of $V$
($r \le n$), a vector $w \in V$, and a subset $J \subseteq \mathrm{Fin}\, r$: equal to $w + \eta$
when $i \in J$ and $b_i$ when $i \notin J$. -/
noncomputable def slotVecA (b : Module.Basis (Fin n) k V) (hr : r ≤ n) (w : V)
    (J : Finset (Fin r)) (i : Fin r) : EnhancedSpace k V :=
  if i ∈ J then ofVec k V w + eta k V else ofVec k V (b (Fin.castLE hr i))

lemma slotVecA_def (b : Module.Basis (Fin n) k V) (hr : r ≤ n) (w : V) (J : Finset (Fin r))
    (i : Fin r) :
    slotVecA b hr w J i =
      if i ∈ J then ofVec k V w + eta k V else ofVec k V (b (Fin.castLE hr i)) := rfl

@[simp, grind =]
lemma slotVecA_of_mem (b : Module.Basis (Fin n) k V) (hr : r ≤ n) (w : V)
    {J : Finset (Fin r)} {i : Fin r} (hi : i ∈ J) :
    slotVecA b hr w J i = ofVec k V w + eta k V :=
  ite_eq_left hi

@[simp, grind =]
lemma slotVecA_of_notMem (b : Module.Basis (Fin n) k V) (hr : r ≤ n) (w : V)
    {J : Finset (Fin r)} {i : Fin r} (hi : i ∉ J) :
    slotVecA b hr w J i = ofVec k V (b (Fin.castLE hr i)) :=
  ite_eq_right hi

@[grind =]
lemma slotVecA_empty (b : Module.Basis (Fin n) k V) (hr : r ≤ n) (w : V) (i : Fin r) :
    slotVecA b hr w ∅ i = ofVec k V (b (Fin.castLE hr i)) := by
  simp

/-- The $i$-th tensor slot vector $b_i \in \underline{V}$ associated to a basis $b$ of $V$
($r \le n$) and a subset $J \subseteq \mathrm{Fin}\, r$: equal to $\eta$ when $i \in J$ and $b_i$
when $i \notin J$. -/
noncomputable def slotVecB (b : Module.Basis (Fin n) k V) (hr : r ≤ n)
    (J : Finset (Fin r)) (i : Fin r) : EnhancedSpace k V :=
  if i ∈ J then eta k V else ofVec k V (b (Fin.castLE hr i))

lemma slotVecB_def (b : Module.Basis (Fin n) k V) (hr : r ≤ n) (J : Finset (Fin r)) (i : Fin r) :
    slotVecB b hr J i = if i ∈ J then eta k V else ofVec k V (b (Fin.castLE hr i)) := rfl

@[simp, grind =]
lemma slotVecB_of_mem (b : Module.Basis (Fin n) k V) (hr : r ≤ n)
    {J : Finset (Fin r)} {i : Fin r} (hi : i ∈ J) :
    slotVecB b hr J i = eta k V :=
  ite_eq_left hi

@[simp, grind =]
lemma slotVecB_of_notMem (b : Module.Basis (Fin n) k V) (hr : r ≤ n)
    {J : Finset (Fin r)} {i : Fin r} (hi : i ∉ J) :
    slotVecB b hr J i = ofVec k V (b (Fin.castLE hr i)) :=
  ite_eq_right hi

@[grind =]
lemma slotVecB_empty (b : Module.Basis (Fin n) k V) (hr : r ≤ n) (i : Fin r) :
    slotVecB b hr ∅ i = ofVec k V (b (Fin.castLE hr i)) := by
  simp

@[simp, grind =]
lemma slotVecA_zero (b : Module.Basis (Fin n) k V) (hr : r ≤ n) (J : Finset (Fin r)) (i : Fin r) :
    slotVecA b hr 0 J i = slotVecB b hr J i := by
  by_cases hi : i ∈ J <;> simp [hi]

@[simp, grind =]
lemma expGL_slotVecB (b : Module.Basis (Fin n) k V) (hr : r ≤ n) (w : V) (J : Finset (Fin r))
    (i : Fin r) :
    (expGL k V w : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) (slotVecB b hr J i) =
      slotVecA b hr w J i := by
  by_cases hi : i ∈ J <;> simp [hi]

/-- The pure tensor $a_1 \otimes \cdots \otimes a_r \in \underline{V}^{\otimes r}$ with factors
`slotVecA b hr w J`. -/
noncomputable def tensorA (b : Module.Basis (Fin n) k V) (hr : r ≤ n) (w : V)
    (J : Finset (Fin r)) : ⨂[k] _ : Fin r, EnhancedSpace k V :=
  PiTensorProduct.tprod k (slotVecA b hr w J)

lemma tensorA_def (b : Module.Basis (Fin n) k V) (hr : r ≤ n) (w : V) (J : Finset (Fin r)) :
    tensorA b hr w J = PiTensorProduct.tprod k (slotVecA b hr w J) := rfl

/-- The pure tensor $b_1 \otimes \cdots \otimes b_r \in \underline{V}^{\otimes r}$ with factors
`slotVecB b hr J`. -/
noncomputable def tensorB (b : Module.Basis (Fin n) k V) (hr : r ≤ n)
    (J : Finset (Fin r)) : ⨂[k] _ : Fin r, EnhancedSpace k V :=
  PiTensorProduct.tprod k (slotVecB b hr J)

lemma tensorB_def (b : Module.Basis (Fin n) k V) (hr : r ≤ n) (J : Finset (Fin r)) :
    tensorB b hr J = PiTensorProduct.tprod k (slotVecB b hr J) := rfl

/-- The unipotent difference tensor
$A_w^J = a_1 \otimes \cdots \otimes a_r - b_1 \otimes \cdots \otimes b_r \in
\underline{V}^{\otimes r}$. -/
noncomputable def tensorADiff (b : Module.Basis (Fin n) k V) (hr : r ≤ n) (w : V)
    (J : Finset (Fin r)) : ⨂[k] _ : Fin r, EnhancedSpace k V :=
  tensorA b hr w J - tensorB b hr J

lemma tensorADiff_def (b : Module.Basis (Fin n) k V) (hr : r ≤ n) (w : V) (J : Finset (Fin r)) :
    tensorADiff b hr w J = tensorA b hr w J - tensorB b hr J := rfl

@[simp, grind =]
lemma tensorA_zero (b : Module.Basis (Fin n) k V) (hr : r ≤ n) (J : Finset (Fin r)) :
    tensorA b hr 0 J = tensorB b hr J := by
  rw [tensorA_def, tensorB_def]
  congr 1; funext i; exact slotVecA_zero b hr J i

@[simp, grind =]
lemma tensorADiff_zero (b : Module.Basis (Fin n) k V) (hr : r ≤ n) (J : Finset (Fin r)) :
    tensorADiff b hr 0 J = 0 := by
  rw [tensorADiff_def, tensorA_zero, sub_self]

@[simp, grind =]
lemma tensorA_empty (b : Module.Basis (Fin n) k V) (hr : r ≤ n) (w : V) :
    tensorA b hr w ∅ = tensorB b hr ∅ := rfl

@[simp, grind =]
lemma tensorADiff_empty (b : Module.Basis (Fin n) k V) (hr : r ≤ n) (w : V) :
    tensorADiff b hr w ∅ = 0 := by
  rw [tensorADiff_def, tensorA_empty, sub_self]

lemma tensorB_add_tensorADiff (b : Module.Basis (Fin n) k V) (hr : r ≤ n) (w : V)
    (J : Finset (Fin r)) :
    tensorB b hr J + tensorADiff b hr w J = tensorA b hr w J := by
  rw [tensorADiff_def, add_sub_cancel]

end Definitions

/-! ### 2. Action of $\Phi(e^w)$ and Slot/Level Support of $A_w^J$ -/

section SupportAndShear
variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n r : ℕ}

@[simp, grind =]
theorem setProj_compl_tensorB (b : Module.Basis (Fin n) k V) (hr : r ≤ n) (J : Finset (Fin r)) :
    setProj k V r Jᶜ (tensorB b hr J) = tensorB b hr J := by
  rw [tensorB_def, setProj_tprod]
  congr 1; funext i
  by_cases hi : i ∈ J <;> simp [hi]

/-- The pure tensor $b_1 \otimes \cdots \otimes b_r$ belongs to the complement slot subspace
$\underline{V}_{J^c}^{\otimes r}$. -/
theorem tensorB_mem_setSubspace (b : Module.Basis (Fin n) k V) (hr : r ≤ n) (J : Finset (Fin r)) :
    tensorB b hr J ∈ setSubspace k V r Jᶜ := by
  rw [mem_setSubspace_iff_setProj_eq_self]
  exact setProj_compl_tensorB b hr J

/-- For $I \neq J^c$, the slot projection `setProj k V r I` annihilates `tensorB b hr J`. -/
theorem setProj_tensorB_of_ne (b : Module.Basis (Fin n) k V) (hr : r ≤ n)
    {I J : Finset (Fin r)} (hIJ : I ≠ Jᶜ) :
    setProj k V r I (tensorB b hr J) = 0 := by
  rw [← setProj_compl_tensorB b hr J, ← mul_apply_eq_comp,
    setProj_mul_of_ne k V r hIJ, LinearMap.zero_apply]

/-- The diagonal unipotent shear $\Phi(e^w)$ maps $b_1 \otimes \cdots \otimes b_r$ to
$a_1 \otimes \cdots \otimes a_r$. -/
theorem phiRep_expGL_tensorB (b : Module.Basis (Fin n) k V) (hr : r ≤ n) (w : V)
    (J : Finset (Fin r)) :
    phiRep k V r (expGL k V w) (tensorB b hr J) = tensorA b hr w J := by
  rw [tensorB_def, tensorA_def, glTensorPowerRep_apply, PiTensorProduct.map_tprod]
  congr 1; funext i
  exact expGL_slotVecB b hr w J i

/-- Decomposition $\Phi(e^w)(b_1 \otimes \cdots \otimes b_r) =
b_1 \otimes \cdots \otimes b_r + A_w^J$. -/
theorem phiRep_expGL_tensorB_eq_add (b : Module.Basis (Fin n) k V) (hr : r ≤ n) (w : V)
    (J : Finset (Fin r)) :
    phiRep k V r (expGL k V w) (tensorB b hr J) =
      tensorB b hr J + tensorADiff b hr w J := by
  rw [phiRep_expGL_tensorB, tensorB_add_tensorADiff]

/-- If $J^c \not\subseteq I$, the slot projection `setProj k V r I` annihilates
`tensorA b hr w J`. -/
theorem setProj_tensorA_eq_zero_of_not_subset_compl (b : Module.Basis (Fin n) k V) (hr : r ≤ n)
    (w : V) {I J : Finset (Fin r)} (hsub : ¬ Jᶜ ⊆ I) :
    setProj k V r I (tensorA b hr w J) = 0 := by
  obtain ⟨i₀, hi₀J, hi₀I⟩ := Finset.not_subset.mp hsub
  have hi₀ : i₀ ∉ J := Finset.mem_compl.mp hi₀J
  rw [tensorA_def, setProj_tprod]
  refine (PiTensorProduct.tprod k).map_coord_zero i₀ ?_
  rw [ite_eq_right hi₀I, slotVecA_of_notMem b hr w hi₀, projEta_ofVec]

@[simp, grind =]
theorem setProj_compl_tensorA (b : Module.Basis (Fin n) k V) (hr : r ≤ n) (w : V)
    (J : Finset (Fin r)) :
    setProj k V r Jᶜ (tensorA b hr w J) = tensorB b hr J := by
  rw [tensorA_def, tensorB_def, setProj_tprod]
  congr 1; funext i
  by_cases hi : i ∈ J <;> simp [hi]

@[simp, grind =]
theorem setProj_compl_tensorADiff (b : Module.Basis (Fin n) k V) (hr : r ≤ n) (w : V)
    (J : Finset (Fin r)) :
    setProj k V r Jᶜ (tensorADiff b hr w J) = 0 := by
  rw [tensorADiff_def, map_sub, setProj_compl_tensorA, setProj_compl_tensorB, sub_self]

/-- Unless $J^c$ is a strict subset of $I$, the slot projection `setProj k V r I` annihilates the
difference tensor $A_w^J$. -/
theorem setProj_tensorADiff_eq_zero_of_not_ssubset (b : Module.Basis (Fin n) k V) (hr : r ≤ n)
    (w : V) {I J : Finset (Fin r)} (hI : ¬ Jᶜ ⊂ I) :
    setProj k V r I (tensorADiff b hr w J) = 0 := by
  by_cases hsub : Jᶜ ⊆ I
  · have hIJ : I = Jᶜ := by
      by_contra hne
      exact hI (ssubset_of_subset_of_ne hsub (Ne.symm hne))
    subst hIJ
    exact setProj_compl_tensorADiff b hr w J
  · have hne : I ≠ Jᶜ := fun heq ↦ hsub (heq ▸ Finset.Subset.refl _)
    rw [tensorADiff_def, map_sub, setProj_tensorA_eq_zero_of_not_subset_compl b hr w hsub,
      setProj_tensorB_of_ne b hr hne, sub_zero]

/-- Any slot projection onto $I$ with $|I| \le |J^c|$ annihilates $A_w^J$. -/
theorem setProj_tensorADiff_eq_zero_of_card_le (b : Module.Basis (Fin n) k V) (hr : r ≤ n) (w : V)
    {I J : Finset (Fin r)} (hcard : I.card ≤ Jᶜ.card) :
    setProj k V r I (tensorADiff b hr w J) = 0 :=
  setProj_tensorADiff_eq_zero_of_not_ssubset b hr w fun hss ↦
    not_lt_of_ge hcard (Finset.card_lt_card hss)

/-- Any level projection onto level $l \le |J^c|$ annihilates $A_w^J$. -/
theorem levelProj_tensorADiff_eq_zero_of_le (b : Module.Basis (Fin n) k V) (hr : r ≤ n) (w : V)
    {J : Finset (Fin r)} {l : ℕ} (hl : l ≤ Jᶜ.card) :
    levelProj k V r l (tensorADiff b hr w J) = 0 := by
  rw [levelProj_def, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun I hI ↦
    setProj_tensorADiff_eq_zero_of_card_le b hr w
      ((Finset.mem_powersetCard.mp hI).2.le.trans hl)

/-- $A_w^J$ equals the sum of its slot projections over subsets $I$ strictly containing $J^c$. -/
theorem sum_setProj_ssubset_tensorADiff (b : Module.Basis (Fin n) k V) (hr : r ≤ n) (w : V)
    (J : Finset (Fin r)) :
    ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin r) ↦ Jᶜ ⊂ I),
        setProj k V r I (tensorADiff b hr w J) =
      tensorADiff b hr w J := by
  have h1 : (1 : Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)) (tensorADiff b hr w J) =
      tensorADiff b hr w J := rfl
  conv_rhs => rw [← h1, ← sum_setProj k V r, LinearMap.sum_apply]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun I _ hnot ↦ ?_
  rw [Finset.mem_filter] at hnot
  exact setProj_tensorADiff_eq_zero_of_not_ssubset b hr w fun hss ↦
    hnot ⟨Finset.mem_univ I, hss⟩

/-- $A_w^J$ equals the sum of its slot projections over subsets $I$ with $|J^c| < |I|$. -/
theorem sum_setProj_card_gt_tensorADiff (b : Module.Basis (Fin n) k V) (hr : r ≤ n) (w : V)
    (J : Finset (Fin r)) :
    ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin r) ↦ Jᶜ.card < I.card),
        setProj k V r I (tensorADiff b hr w J) =
      tensorADiff b hr w J := by
  have h1 : (1 : Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)) (tensorADiff b hr w J) =
      tensorADiff b hr w J := rfl
  conv_rhs => rw [← h1, ← sum_setProj k V r, LinearMap.sum_apply]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun I _ hnot ↦ ?_
  rw [Finset.mem_filter] at hnot
  exact setProj_tensorADiff_eq_zero_of_card_le b hr w
    (not_lt.mp fun hlt ↦ hnot ⟨Finset.mem_univ I, hlt⟩)

end SupportAndShear

/-! ### 3. Key Vanishing Theorem on $\underline{V}_{J^c}^{\otimes r}$ -/

section KeyLemma

private def complProfile {r : ℕ} (J : Finset (Fin r)) (σ : Equiv.Perm (Fin r))
    (i : Fin r) : Option (Fin r) :=
  if i ∈ J then none else some (σ i)

private lemma complProfile_eq_iff {r : ℕ} {J : Finset (Fin r)} {σ τ : Equiv.Perm (Fin r)} :
    complProfile J σ = complProfile J τ ↔ ∀ i ∉ J, σ i = τ i := by
  refine ⟨fun h i hi ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
  · have hi' := congrFun h i
    rw [complProfile, complProfile, ite_eq_right hi, ite_eq_right hi, Option.some.injEq] at hi'
    exact hi'
  · by_cases hi : i ∈ J <;> simp [complProfile, hi, h i]

private lemma symm_mem_of_complProfile_eq {r : ℕ} {J : Finset (Fin r)}
    {σ τ : Equiv.Perm (Fin r)} (h : complProfile J σ = complProfile J τ)
    {j : Fin r} (hj : τ.symm j ∈ J) : σ.symm j ∈ J := by
  by_contra hnot
  have heq : σ (σ.symm j) = τ (σ.symm j) := complProfile_eq_iff.mp h _ hnot
  rw [σ.apply_symm_apply] at heq
  have hsymm : τ.symm j = σ.symm j := (congrArg τ.symm heq).trans (τ.symm_apply_apply _)
  exact hnot (hsymm ▸ hj)

private lemma symm_apply_mul_mem_of_complProfile_eq {r : ℕ} {J : Finset (Fin r)}
    {σ τ : Equiv.Perm (Fin r)} (h : complProfile J σ = complProfile J τ)
    {i : Fin r} (hi : i ∈ J) : τ.symm (σ i) ∈ J := by
  by_contra hnot
  have heq : σ (τ.symm (σ i)) = τ (τ.symm (σ i)) := complProfile_eq_iff.mp h _ hnot
  rw [τ.apply_symm_apply] at heq
  have h1 : τ.symm (σ i) = i := σ.injective heq
  exact hnot (h1.symm ▸ hi)

section Helpers
variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n r : ℕ}

private lemma repr_psiRep_tensorB_castSucc (b : Module.Basis (Fin n) k V) (hr : r ≤ n)
    {J : Finset (Fin r)} (hJ : J.Nonempty) (σ : Equiv.Perm (Fin r)) (g : Fin r → Fin n) :
    (_root_.Basis.piTensorProduct (fun _ : Fin r ↦ EnhancedSpace.finBasis b)).repr
        (psiRep k V r σ (tensorB b hr J)) (fun j ↦ Fin.castSucc (g j)) = 0 := by
  obtain ⟨j₀, hj₀⟩ := hJ
  rw [tensorB_def, permTensorRep_apply, LinearEquiv.coe_toLinearMap,
    PiTensorProduct.reindex_tprod, _root_.Basis.piTensorProduct_repr_tprod_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ (σ j₀)) ?_
  rw [σ.symm_apply_apply, slotVecB_of_mem b hr hj₀, EnhancedSpace.finBasis_repr_castSucc,
    eta_vec, map_zero, Finsupp.zero_apply]

private lemma repr_psiRep_tensorA_sum_castSucc (b : Module.Basis (Fin n) k V) (hr : r ≤ n)
    (J : Finset (Fin r)) (σ τ : Equiv.Perm (Fin r)) :
    (_root_.Basis.piTensorProduct (fun _ : Fin r ↦ EnhancedSpace.finBasis b)).repr
        (psiRep k V r σ (tensorA b hr (∑ j ∈ J, b (Fin.castLE hr j)) J))
        (fun j ↦ Fin.castSucc (Fin.castLE hr (τ.symm j))) =
      if complProfile J σ = complProfile J τ then 1 else 0 := by
  classical
  set w₀ : V := ∑ j ∈ J, b (Fin.castLE hr j)
  rw [tensorA_def, permTensorRep_apply, LinearEquiv.coe_toLinearMap,
    PiTensorProduct.reindex_tprod, _root_.Basis.piTensorProduct_repr_tprod_apply,
    ← Equiv.prod_comp σ]
  have hfac : ∀ i : Fin r,
      (EnhancedSpace.finBasis b).repr (slotVecA b hr w₀ J (σ.symm (σ i)))
          (Fin.castSucc (Fin.castLE hr (τ.symm (σ i)))) =
        b.repr (slotVecA b hr w₀ J i).vec (Fin.castLE hr (τ.symm (σ i))) := fun i ↦ by
    rw [σ.symm_apply_apply, EnhancedSpace.finBasis_repr_castSucc]
  simp_rw [hfac]
  by_cases hprof : complProfile J σ = complProfile J τ
  · rw [ite_eq_left hprof]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases hi : i ∈ J
    · have hm : τ.symm (σ i) ∈ J := symm_apply_mul_mem_of_complProfile_eq hprof hi
      rw [slotVecA_of_mem b hr w₀ hi, EnhancedSpace.add_vec, ofVec_vec, eta_vec, add_zero]
      simp only [w₀, map_sum, Finset.sum_apply', Module.Basis.repr_self,
        Finsupp.single_apply, (Fin.castLE_injective hr).eq_iff]
      rw [Finset.sum_ite_eq' J (τ.symm (σ i)), ite_eq_left hm]
    · have hστ : σ i = τ i := complProfile_eq_iff.mp hprof i hi
      rw [slotVecA_of_notMem b hr w₀ hi, ofVec_vec, hστ, τ.symm_apply_apply,
        Module.Basis.repr_self, Finsupp.single_eq_same]
  · rw [ite_eq_right hprof]
    have hnot : ¬ ∀ i ∉ J, σ i = τ i := fun hall ↦ hprof (complProfile_eq_iff.mpr hall)
    push Not at hnot
    obtain ⟨i₀, hi₀, hne⟩ := hnot
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [slotVecA_of_notMem b hr w₀ hi₀, ofVec_vec, Module.Basis.repr_self]
    refine Finsupp.single_eq_of_ne fun hc ↦ hne ?_
    have hi : i₀ = τ.symm (σ i₀) := Fin.castLE_injective hr hc.symm
    simpa using (congrArg τ hi).symm

private lemma sum_coeff_complProfile_eq_zero (b : Module.Basis (Fin n) k V) (hr : r ≤ n)
    {a : MonoidAlgebra k (Equiv.Perm (Fin r))} {J : Finset (Fin r)} (hJ : J.Nonempty)
    (hzero : ∀ w : V, (psiRep k V r).asAlgebraHom a (tensorADiff b hr w J) = 0)
    (τ : Equiv.Perm (Fin r)) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin r) ↦
        complProfile J σ = complProfile J τ), a.coeff σ = 0 := by
  classical
  let B := _root_.Basis.piTensorProduct (fun _ : Fin r ↦ EnhancedSpace.finBasis b)
  let w₀ : V := ∑ j ∈ J, b (Fin.castLE hr j)
  let fτ : Fin r → Fin (n + 1) := fun j ↦ Fin.castSucc (Fin.castLE hr (τ.symm j))
  have h0 : B.repr ((psiRep k V r).asAlgebraHom a (tensorADiff b hr w₀ J)) fτ = 0 := by
    rw [hzero w₀, map_zero, Finsupp.zero_apply]
  rw [Representation.asAlgebraHom_eq_sum, LinearMap.sum_apply, map_sum,
    Finset.sum_apply'] at h0
  have hterm : ∀ σ : Equiv.Perm (Fin r),
      B.repr ((a.coeff σ • psiRep k V r σ) (tensorADiff b hr w₀ J)) fτ =
        if complProfile J σ = complProfile J τ then a.coeff σ else 0 := fun σ ↦ by
    rw [LinearMap.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, tensorADiff_def,
      map_sub, map_sub, Finsupp.sub_apply,
      repr_psiRep_tensorA_sum_castSucc b hr J σ τ,
      repr_psiRep_tensorB_castSucc b hr hJ σ (fun j ↦ Fin.castLE hr (τ.symm j)), sub_zero,
      mul_ite, mul_one, mul_zero]
  simp_rw [hterm] at h0
  rwa [← Finset.sum_filter] at h0

private lemma psiRep_tprod_eq_of_complProfile_eq {J : Finset (Fin r)}
    {u : Fin r → EnhancedSpace k V} (hu : ∀ i ∈ J, u i = eta k V)
    {σ τ : Equiv.Perm (Fin r)} (hστ : complProfile J σ = complProfile J τ) :
    psiRep k V r σ (PiTensorProduct.tprod k u) =
      psiRep k V r τ (PiTensorProduct.tprod k u) := by
  simp only [permTensorRep_apply, LinearEquiv.coe_toLinearMap, PiTensorProduct.reindex_tprod]
  congr 1; funext j
  by_cases hj : τ.symm j ∈ J
  · rw [hu (σ.symm j) (symm_mem_of_complProfile_eq hστ hj), hu (τ.symm j) hj]
  · have heq : σ (τ.symm j) = τ (τ.symm j) := complProfile_eq_iff.mp hστ _ hj
    rw [τ.apply_symm_apply] at heq
    have hsymm : σ.symm j = τ.symm j := (congrArg σ.symm heq).symm.trans (σ.symm_apply_apply _)
    rw [hsymm]

private lemma asAlgebraHom_psiRep_tprod_eq_zero_of_forall_mem
    {a : MonoidAlgebra k (Equiv.Perm (Fin r))} {J : Finset (Fin r)}
    (hfiber : ∀ τ : Equiv.Perm (Fin r),
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin r) ↦
          complProfile J σ = complProfile J τ), a.coeff σ = 0)
    {u : Fin r → EnhancedSpace k V} (hu : ∀ i ∈ J, u i = eta k V) :
    (psiRep k V r).asAlgebraHom a (PiTensorProduct.tprod k u) = 0 := by
  classical
  rw [Representation.asAlgebraHom_eq_sum, LinearMap.sum_apply]
  have hpart := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Equiv.Perm (Fin r))))
    (t := (Finset.univ : Finset (Equiv.Perm (Fin r))).image (complProfile J))
    (g := complProfile J)
    (fun σ hσ ↦ Finset.mem_image_of_mem (complProfile J) hσ)
    (fun σ ↦ (a.coeff σ • psiRep k V r σ) (PiTensorProduct.tprod k u))
  rw [← hpart]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hp
  have hcongr :
      ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin r) ↦
          complProfile J σ = complProfile J τ),
        (a.coeff σ • psiRep k V r σ) (PiTensorProduct.tprod k u) =
          a.coeff σ • psiRep k V r τ (PiTensorProduct.tprod k u) := fun σ hσ ↦ by
    rw [LinearMap.smul_apply, psiRep_tprod_eq_of_complProfile_eq hu (Finset.mem_filter.mp hσ).2]
  rw [Finset.sum_congr rfl hcongr, ← Finset.sum_smul, hfiber τ, zero_smul]

end Helpers

/-- **Key vanishing theorem**: if $r \le n$, $\delta$ belongs to the symmetric-group algebra image
$k[\Psi(\mathfrak{S}_r)]$, $J \subseteq \mathrm{Fin}\, r$ is nonempty, and $\delta(A_w^J) = 0$ for
every $w \in V$, then $\delta$ vanishes on $\underline{V}_{J^c}^{\otimes r}$. -/
theorem setSubspace_compl_le_ker_of_tensorADiff
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {n r : ℕ} (b : Module.Basis (Fin n) k V) (hr : r ≤ n)
    {δ : Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)}
    (hδ : δ ∈ (psiRep k V r).asAlgebraHom.range)
    {J : Finset (Fin r)} (hJ : J.Nonempty)
    (hzero : ∀ w : V, δ (tensorADiff b hr w J) = 0) :
    setSubspace k V r Jᶜ ≤ LinearMap.ker δ := by
  obtain ⟨a, rfl⟩ := hδ
  have hfiber := sum_coeff_complProfile_eq_zero b hr hJ hzero
  have hproj : ∀ y : ⨂[k] _ : Fin r, EnhancedSpace k V,
      (psiRep k V r).asAlgebraHom a (setProj k V r Jᶜ y) = 0 := fun y ↦ by
    induction y using PiTensorProduct.induction_on with
    | smul_tprod c x =>
      rw [map_smul, map_smul, setProj_tprod]
      have hslot :
          (fun i : Fin r ↦ if i ∈ Jᶜ then projVec k V (x i) else projEta k V (x i)) =
            fun i : Fin r ↦ (if i ∈ J then (x i).etaCoeff else 1) •
              (if i ∈ J then eta k V else ofVec k V (x i).vec) := by
        ext i <;> by_cases hi : i ∈ J <;> simp [hi]
      rw [hslot, (PiTensorProduct.tprod k).map_smul_univ, map_smul,
        asAlgebraHom_psiRep_tprod_eq_zero_of_forall_mem hfiber (fun i hi ↦ ite_eq_left hi),
        smul_zero, smul_zero]
    | add y₁ y₂ hy₁ hy₂ => rw [map_add, map_add, hy₁, hy₂, add_zero]
  intro z hz
  rw [LinearMap.mem_ker, ← (mem_setSubspace_iff_setProj_eq_self k V r).mp hz]
  exact hproj z

/-- Pointwise form of `setSubspace_compl_le_ker_of_tensorADiff`: if $r \le n$,
$\delta \in k[\Psi(\mathfrak{S}_r)]$, $J \subseteq \mathrm{Fin}\, r$ is nonempty, and
$\delta(A_w^J) = 0$ for every $w \in V$, then $\delta(x) = 0$ for every
$x \in \underline{V}_{J^c}^{\otimes r}$. -/
theorem apply_eq_zero_of_mem_setSubspace_compl_of_tensorADiff
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {n r : ℕ} (b : Module.Basis (Fin n) k V) (hr : r ≤ n)
    {δ : Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)}
    (hδ : δ ∈ (psiRep k V r).asAlgebraHom.range)
    {J : Finset (Fin r)} (hJ : J.Nonempty)
    (hzero : ∀ w : V, δ (tensorADiff b hr w J) = 0)
    {x : ⨂[k] _ : Fin r, EnhancedSpace k V} (hx : x ∈ setSubspace k V r Jᶜ) :
    δ x = 0 :=
  setSubspace_compl_le_ker_of_tensorADiff b hr hδ hJ hzero hx

/-- Operator-product form of `setSubspace_compl_le_ker_of_tensorADiff`: if $r \le n$,
$\delta \in k[\Psi(\mathfrak{S}_r)]$, $J \subseteq \mathrm{Fin}\, r$ is nonempty, and
$\delta(A_w^J) = 0$ for every $w \in V$, then $\delta \circ \mathrm{setProj}_{J^c} = 0$. -/
theorem mul_setProj_compl_eq_zero_of_tensorADiff
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {n r : ℕ} (b : Module.Basis (Fin n) k V) (hr : r ≤ n)
    {δ : Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)}
    (hδ : δ ∈ (psiRep k V r).asAlgebraHom.range)
    {J : Finset (Fin r)} (hJ : J.Nonempty)
    (hzero : ∀ w : V, δ (tensorADiff b hr w J) = 0) :
    δ * setProj k V r Jᶜ = 0 := by
  apply LinearMap.ext; intro y
  exact apply_eq_zero_of_mem_setSubspace_compl_of_tensorADiff b hr hδ hJ hzero
    ((mem_setSubspace_iff_setProj_eq_self k V r).mpr
      (by rw [← mul_apply_eq_comp, setProj_mul_self]))

/-- Complement-indexed form of `setSubspace_compl_le_ker_of_tensorADiff`: for a proper subset
$I \neq \mathrm{Fin}\, r$ with $r \le n$, if $\delta \in k[\Psi(\mathfrak{S}_r)]$ satisfies
$\delta(A_w^{I^c}) = 0$ for every $w \in V$, then $\delta$ vanishes on
$\underline{V}_I^{\otimes r}$. -/
theorem setSubspace_le_ker_of_tensorADiff_compl
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {n r : ℕ} (b : Module.Basis (Fin n) k V) (hr : r ≤ n)
    {δ : Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)}
    (hδ : δ ∈ (psiRep k V r).asAlgebraHom.range)
    {I : Finset (Fin r)} (hI : I ≠ Finset.univ)
    (hzero : ∀ w : V, δ (tensorADiff b hr w Iᶜ) = 0) :
    setSubspace k V r I ≤ LinearMap.ker δ := by
  have hne : Iᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hc
    exact hI (by rw [← compl_compl I, hc, Finset.compl_empty])
  simpa only [compl_compl] using setSubspace_compl_le_ker_of_tensorADiff b hr hδ hne hzero

/-- Equality criterion on a proper slot projection: if $r \le n$,
$\delta_1, \delta_2 \in k[\Psi(\mathfrak{S}_r)]$, $I \neq \mathrm{Fin}\, r$, and
$\delta_1(A_w^{I^c}) = \delta_2(A_w^{I^c})$ for every $w \in V$, then
$\delta_1 \circ \mathrm{setProj}_I = \delta_2 \circ \mathrm{setProj}_I$. -/
theorem mul_setProj_eq_of_tensorADiff_compl
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {n r : ℕ} (b : Module.Basis (Fin n) k V) (hr : r ≤ n)
    {δ₁ δ₂ : Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)}
    (hδ₁ : δ₁ ∈ (psiRep k V r).asAlgebraHom.range)
    (hδ₂ : δ₂ ∈ (psiRep k V r).asAlgebraHom.range)
    {I : Finset (Fin r)} (hI : I ≠ Finset.univ)
    (heq : ∀ w : V, δ₁ (tensorADiff b hr w Iᶜ) = δ₂ (tensorADiff b hr w Iᶜ)) :
    δ₁ * setProj k V r I = δ₂ * setProj k V r I := by
  have hne : Iᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hc
    exact hI (by rw [← compl_compl I, hc, Finset.compl_empty])
  have hsub : δ₁ - δ₂ ∈ (psiRep k V r).asAlgebraHom.range :=
    (psiRep k V r).asAlgebraHom.range.sub_mem hδ₁ hδ₂
  have hzero : ∀ w : V, (δ₁ - δ₂) (tensorADiff b hr w Iᶜ) = 0 := fun w ↦ by
    rw [LinearMap.sub_apply, heq w, sub_self]
  have hmul := mul_setProj_compl_eq_zero_of_tensorADiff b hr hsub hne hzero
  rw [compl_compl, sub_mul, sub_eq_zero] at hmul
  exact hmul

end KeyLemma

end Papers.arxiv_2111_08281

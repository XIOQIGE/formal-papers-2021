module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Defant, Nathan Williams, "Semidistrim
   Lattices", arXiv:2111.08122, https://arxiv.org/abs/2111.08122. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08122.Rowmotion
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Shards, Generating Polynomials, Complete Pairings, and Core Label Orders (Sections 10–11)

This module formalizes Section 10 (*Shards*) and the definitions and proved results of Section 11
(*Further Directions*) of Colin Defant and Nathan Williams, *"Semidistrim Lattices"*
(`arXiv:2111.08122v1`):

- **Section 10 (*Shards*)**:
  - **Definition 10.1 (`def:face`)**: `FaceInterval` ($\mathsf{Face}(b) =
    [\mathsf{Pop}_L^\downarrow(b), b]$) and `IsSemidistrimLattice.faceInterval`.
  - **Proposition 10.2 (`prop:faces`)**: `mem_downLabels_and_upLabels_of_faceInterval_label`,
    together with the consequence `supPrime_faceInterval_mem_downLabels_and_upLabels` for
    join-prime elements of $\mathsf{Face}(b)$.
- **Subsection 11.2 (*Enumeration*)**:
  - Generating polynomial `popPolynomial` ($\mathsf{Pop}(L; X) \in \mathbb{N}[X]$), its alternative
    expansions over $\mathsf{Pop}_L^\uparrow(L)$ (`popPolynomial_eq_sum_range_popUp`) and over
    $\mathrm{Ind}^{\mathrm{dom}}(\widetilde{G}_L)$ (`popPolynomial_eq_sum_indepDominating`), and
    its specialization at $1$ (`popPolynomial_eval_one`).
- **Subsection 11.3 (*Uniquely completely paired lattices*)**:
  - Characterizations `pairedMeetSet_eq_max_popDown` and `pairedJoinSet_eq_min_popUp`.
  - **Definition 11.3**: `IsCompleteLatticePairing` and `IsCompletelyUniquelyPaired`.
  - Coincidence with rowmotion: `isCompleteLatticePairing_rowmotion` and
    `completeUniquePairing_eq_rowmotion`.
- **Subsection 11.4 (*Core label orders*)**:
  - Face and rowmotion shard sets `popShard` ($\Sigma^{\mathsf{Pop}}(b)$) and `rowShard`
    ($\Sigma^{\mathsf{row}}(b)$), `popShard_equiv_joinIrred_faceInterval`, `popShard_supIrred`,
    `downLabels_subset_rowShard`, `rowShard_subset_popShard`, `joinOfIrredSet_rowShard`,
    `joinOfIrredSet_popShard`, `rowShard_injective`, `popShard_injective`.
  - Pop-core and row-core label orders `popCoreLE`, `rowCoreLE`, `PopCoreOrder`, `RowCoreOrder`,
    `PopCoreOrder.partialOrder`, `RowCoreOrder.partialOrder`.
  - Distributive lattice coincidence (`popShard_eq_downLabels_of_distribLattice`,
    `rowShard_eq_downLabels_of_distribLattice`, `range_popShard_eq_indepSet_of_distribLattice`,
    `popCoreLE_eq_rowCoreLE_of_distribLattice`) and meet-semilattice instances on
    `PopCoreOrder L` and `RowCoreOrder L`.

Open Questions 11.1, 11.5, 11.6 and Conjectures 11.2, 11.4 are documented in
`Papers/arxiv_2111_08122/README.md`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2111_08122

/-! ### 1. Face Intervals and Shards (Section 10) -/

section Shards

/-- Fact instance recording $\mathsf{Pop}_L^\downarrow(b) \le b$ for interval constructions. -/
instance instFactPopDownLe {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] (b : L) :
    Fact (popDown b ≤ b) :=
  ⟨popDown_le b⟩

/-- Definition 10.1 (`def:face`): the **face** determined by an element $b \in L$ is the closed
interval $\mathsf{Face}(b) = [\mathsf{Pop}_L^\downarrow(b), b]$. -/
abbrev FaceInterval {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] (b : L) : Type _ :=
  Set.Icc (popDown b) b

/-- In a semidistrim lattice `L`, every face interval $\mathsf{Face}(b)$ is semidistrim
(consequence of Theorem 7.8 noted after Proposition 10.2). -/
theorem IsSemidistrimLattice.faceInterval {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (b : L) :
    IsSemidistrimLattice (FaceInterval b) :=
  hSD.icc (popDown b) b

/-- Core prime-element membership step (used in Proposition 10.2 and Section 11.4): if $j \in
\mathcal{J}_L$ is join-prime in a semidistrim lattice `L` and satisfies $j \le b$ and
$\mathsf{Pop}_L^\downarrow(b) \le \kappa_L(j)$, then $j \in \mathcal{D}_L(b)$ and
$j \in \mathcal{U}_L(\mathsf{Pop}_L^\downarrow(b))$. -/
theorem mem_downLabels_and_upLabels_of_supPrime_mem_face {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] (hSD : IsSemidistrimLattice L) {j : JoinIrred L} (hjp : SupPrime (j : L)) {b : L}
    (hjb : (j : L) ≤ b) (hpop : popDown b ≤ (uniquePairing hSD.isUniquelyPairedLattice j : L)) :
    j ∈ downLabels hSD.isOverlappingLattice b ∧
      j ∈ upLabels hSD.isOverlappingLattice (popDown b) := by
  obtain ⟨m₀, hp⟩ := (Order.supPrime_iff_exists_isPrimePair (j : L)).mp hjp
  have hm₀ : (uniquePairing hSD.isUniquelyPairedLattice j : L) = m₀ :=
    (uniquePairing_isLatticePairing hSD.isUniquelyPairedLattice).apply_eq_of_isPrimePair hp
  have hnot_pop : ¬ (j : L) ≤ popDown b := fun hle ↦ hp.not_le (hle.trans (hm₀ ▸ hpop))
  have hnot_all : ¬ ∀ w : L, w ⋖ b → (j : L) ≤ w := fun hall ↦
    hnot_pop (le_popDown_iff.mpr ⟨hjb, hall⟩)
  push Not at hnot_all
  obtain ⟨w, hwb, hnot_jw⟩ := hnot_all
  have hwm : w ≤ m₀ := by
    rcases hp w with ⟨hwm, _⟩ | ⟨_, hjw⟩
    · exact hwm
    · exact False.elim (hnot_jw hjw)
  have hj_D : j ∈ downLabels hSD.isOverlappingLattice b :=
    mem_downLabels_iff.mpr ⟨w, hwb, hm₀.symm ▸ hwm, hjb⟩
  exact ⟨hj_D, downLabels_subset_upLabels_popDown hSD b hj_D⟩

/-- Proposition 10.2 (`prop:faces`): in a semidistrim lattice `L`, if $j \in \mathcal{J}_L$ is
join-prime and appears as the label in `L` of a cover relation $y \lessdot z$ inside
$\mathsf{Face}(b) = [\mathsf{Pop}_L^\downarrow(b), b]$, then $j \in \mathcal{D}_L(b)$ and
$j \in \mathcal{U}_L(\mathsf{Pop}_L^\downarrow(b))$. -/
theorem mem_downLabels_and_upLabels_of_faceInterval_label {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] (hSD : IsSemidistrimLattice L) {j : JoinIrred L} (hjp : SupPrime (j : L)) {b : L}
    {y z : FaceInterval b} (hyz : y ⋖ z)
    (hlbl : coverLabel hSD.isOverlappingLattice (icc_covBy_iff.mp hyz) = j) :
    j ∈ downLabels hSD.isOverlappingLattice b ∧
      j ∈ upLabels hSD.isOverlappingLattice (popDown b) := by
  obtain ⟨hym, hjz⟩ := hlbl ▸ coverLabel_spec hSD.isOverlappingLattice (icc_covBy_iff.mp hyz)
  exact mem_downLabels_and_upLabels_of_supPrime_mem_face hSD hjp
    (hjz.trans z.2.2) (y.2.1.trans hym)

/-- Remark following Proposition 10.2 (`main.tex` line 1353): if $j_F \in
\mathcal{J}_{\mathsf{Face}(b)}$ is join-prime in the lattice $\mathsf{Face}(b)$, then the
corresponding join-irreducible $j = \alpha_{\mathsf{Pop}_L^\downarrow(b), b}^{-1}(j_F)$ of `L` lies
in $\mathcal{D}_L(b)$ and $\mathcal{U}_L(\mathsf{Pop}_L^\downarrow(b))$. -/
theorem supPrime_faceInterval_mem_downLabels_and_upLabels {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] (hSD : IsSemidistrimLattice L) (b : L) (jF : JoinIrred (FaceInterval b))
    (hjp : SupPrime (jF : FaceInterval b)) :
    let j := ((alphaIccEquiv hSD (popDown b) b).symm jF).1
    j ∈ downLabels hSD.isOverlappingLattice b ∧
      j ∈ upLabels hSD.isOverlappingLattice (popDown b) := by
  intro j
  let hSD_F := hSD.faceInterval b
  have hpop_top : popDown (⊤ : FaceInterval b) = (⊥ : FaceInterval b) := by
    apply Subtype.ext
    refine le_antisymm ?_ (popDown (⊤ : FaceInterval b)).2.1
    change ((popDown (⊤ : FaceInterval b) : FaceInterval b) : L) ≤ popDown b
    rw [le_popDown_iff]
    refine ⟨Subtype.coe_le_coe.mpr (popDown_le (⊤ : FaceInterval b)), fun y hyb ↦ ?_⟩
    let yF : FaceInterval b := ⟨y, ⟨popDown_le_of_covBy hyb, hyb.le⟩⟩
    exact Subtype.coe_le_coe.mpr (popDown_le_of_covBy (icc_covBy_iff.mpr hyb : yF ⋖ ⊤))
  have hjF_D : jF ∈ downLabels hSD_F.isOverlappingLattice (⊤ : FaceInterval b) := by
    refine (mem_downLabels_and_upLabels_of_supPrime_mem_face hSD_F hjp le_top ?_).1
    rw [hpop_top]
    exact bot_le
  obtain ⟨wF, hwF_cov, hwmF, hjFwF⟩ := mem_downLabels_iff.mp hjF_D
  have hlbl_F : coverLabel hSD_F.isOverlappingLattice hwF_cov = jF :=
    (coverLabel_eq_iff hSD_F.isOverlappingLattice hwF_cov jF).mpr ⟨hwmF, hjFwF⟩
  obtain ⟨hj_mem, hlbl_icc⟩ := coverLabel_icc_eq hSD (popDown b) b hwF_cov
  have hα_eq : alphaIccEquiv hSD (popDown b) b
      ⟨coverLabel hSD.isOverlappingLattice (icc_covBy_iff.mp hwF_cov), hj_mem⟩ = jF :=
    hlbl_icc.symm.trans hlbl_F
  have hj_eq : j = coverLabel hSD.isOverlappingLattice (icc_covBy_iff.mp hwF_cov) := by
    have hsymm := (alphaIccEquiv hSD (popDown b) b).symm_apply_eq.mpr hα_eq.symm
    exact congrArg Subtype.val hsymm
  have hj_D : j ∈ downLabels hSD.isOverlappingLattice b :=
    hj_eq ▸ coverLabel_mem_downLabels hSD.isOverlappingLattice (icc_covBy_iff.mp hwF_cov)
  exact ⟨hj_D, downLabels_subset_upLabels_popDown hSD b hj_D⟩

end Shards

/-! ### 2. Pop-Stack Generating Polynomial (Subsection 11.2) -/

section EnumerationPolynomial

/-- Generating polynomial $\mathsf{Pop}(L; X) = \sum_{b \in \mathsf{Pop}_L^\downarrow(L)}
X^{|\mathcal{U}_L(b)|} \in \mathbb{N}[X]$ (Subsection 11.2). -/
noncomputable def popPolynomial {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) : Polynomial ℕ :=
  (Set.toFinite (Set.range (popDown (L := L)))).toFinset.sum fun b ↦
    Polynomial.X ^ Nat.card ↥(upLabels hSD.isOverlappingLattice b)

theorem popPolynomial_def {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) :
    popPolynomial hSD =
      (Set.toFinite (Set.range (popDown (L := L)))).toFinset.sum fun b ↦
        Polynomial.X ^ Nat.card ↥(upLabels hSD.isOverlappingLattice b) := by rfl

/-- Second identity for $\mathsf{Pop}(L; X)$ (`main.tex` line 1407):
$\mathsf{Pop}(L; X) = \sum_{b \in \mathsf{Pop}_L^\uparrow(L)} X^{|\mathcal{D}_L(b)|}$. -/
theorem popPolynomial_eq_sum_range_popUp {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) :
    popPolynomial hSD =
      (Set.toFinite (Set.range (popUp (L := L)))).toFinset.sum fun b ↦
        Polynomial.X ^ Nat.card ↥(downLabels hSD.isOverlappingLattice b) := by
  rw [popPolynomial_def]
  let e : Set.range (popDown (L := L)) ≃ Set.range (popUp (L := L)) :=
    (poppingPairsEquivRangePopDown hSD).symm.trans (poppingPairsEquivRangePopUp hSD)
  refine Finset.sum_bij (fun b hb ↦ (e ⟨b, (Set.Finite.mem_toFinset _).mp hb⟩).1)
    (fun b hb ↦ (Set.Finite.mem_toFinset _).mpr (e ⟨b, (Set.Finite.mem_toFinset _).mp hb⟩).2)
    (fun b₁ hb₁ b₂ hb₂ heq ↦ ?_) (fun c hc ↦ ?_) (fun b hb ↦ ?_)
  · have h := e.injective (Subtype.ext heq)
    exact congrArg Subtype.val h
  · let b := e.symm ⟨c, (Set.Finite.mem_toFinset _).mp hc⟩
    refine ⟨b.1, (Set.Finite.mem_toFinset _).mpr b.2, ?_⟩
    have hb_eq : (⟨b.1, b.2⟩ : Set.range (popDown (L := L))) = b := rfl
    rw [hb_eq, e.apply_symm_apply]
  · have hb_mem : b ∈ Set.range (popDown (L := L)) := (Set.Finite.mem_toFinset _).mp hb
    obtain ⟨w, rfl⟩ := hb_mem
    have hpp : IsPoppingPair (popDown w) (popUp (popDown w)) :=
      (isPoppingPair_def (popDown w) (popUp (popDown w))).mpr ⟨rfl, popDown_popUp_popDown hSD w⟩
    obtain ⟨_, hUD⟩ := (isPoppingPair_iff_upLabels_eq_downLabels hSD).mp hpp
    have he_val : (e ⟨popDown w, ⟨w, rfl⟩⟩).1 = popUp (popDown w) := by simp [e]
    rw [he_val, hUD]

/-- Independent-dominating-set expansion of $\mathsf{Pop}(L; X)$ (`main.tex` line 1407):
$\mathsf{Pop}(L; X) = \sum_{I \in \mathrm{Ind}^{\mathrm{dom}}(\widetilde{G}_L)} X^{|I|}$. -/
theorem popPolynomial_eq_sum_indepDominating {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) :
    popPolynomial hSD =
      (Set.toFinite {I : Set (JoinIrred L) |
        IsIndepDominatingSet (galoisSimpleGraph hSD.isUniquelyPairedLattice) I}).toFinset.sum
        fun I ↦ Polynomial.X ^ Nat.card ↥I := by
  rw [popPolynomial_eq_sum_range_popUp]
  let e : Set.range (popUp (L := L)) ≃
      {I : Set (JoinIrred L) //
        IsIndepDominatingSet (galoisSimpleGraph hSD.isUniquelyPairedLattice) I} :=
    (poppingPairsEquivRangePopUp hSD).symm.trans
      ((poppingPairsEquivRowmotionLe hSD).trans (rowmotionLeEquivIndepDominating hSD))
  refine Finset.sum_bij (fun b hb ↦ (e ⟨b, (Set.Finite.mem_toFinset _).mp hb⟩).1)
    (fun b hb ↦ (Set.Finite.mem_toFinset _).mpr (e ⟨b, (Set.Finite.mem_toFinset _).mp hb⟩).2)
    (fun b₁ hb₁ b₂ hb₂ heq ↦ congrArg Subtype.val (e.injective (Subtype.ext heq)))
    (fun I hI ↦ ?_) (fun b hb ↦ ?_)
  · let b := e.symm ⟨I, (Set.Finite.mem_toFinset _).mp hI⟩
    refine ⟨b.1, (Set.Finite.mem_toFinset _).mpr b.2, ?_⟩
    have hb_eq : (⟨b.1, b.2⟩ : Set.range (popUp (L := L))) = b := rfl
    rw [hb_eq, e.apply_symm_apply]
  · simp [e]

/-- Evaluating $\mathsf{Pop}(L; X)$ at $X = 1$ recovers $|\mathsf{Pop}_L^\downarrow(L)|$. -/
theorem popPolynomial_eval_one {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) :
    (popPolynomial hSD).eval 1 = Nat.card (Set.range (popDown (L := L))) := by
  rw [popPolynomial_def, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, Finset.sum_const, smul_eq_mul,
    mul_one]
  let s := (Set.toFinite (Set.range (popDown (L := L)))).toFinset
  have hcard : Nat.card (Set.range (popDown (L := L))) = s.card := by
    let e : Set.range (popDown (L := L)) ≃ {x : L // x ∈ s} :=
      { toFun := fun x ↦ ⟨x.1, (Set.Finite.mem_toFinset _).mpr x.2⟩
        invFun := fun x ↦ ⟨x.1, (Set.Finite.mem_toFinset _).mp x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact hcard.symm

end EnumerationPolynomial

/-! ### 3. Uniquely Completely Paired Lattices (Subsection 11.3) -/

section CompletelyUniquelyPaired

/-- Observation opening Subsection 11.3 (`main.tex` line 1553): for $j \in \mathcal{J}_L$,
$\mathcal{M}_L(j) = \max\{z \in L : \mathsf{Pop}_L^\downarrow(j) = j \wedge z\}$. -/
theorem pairedMeetSet_eq_max_popDown {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (j : JoinIrred L) :
    pairedMeetSet j = {z : L | Maximal (fun w : L ↦ popDown (j : L) = (j : L) ⊓ w) z} := by
  ext z
  simp only [mem_pairedMeetSet_iff, Set.mem_ofPred, popDown_supIrred j.2, Maximal, eq_comm]

/-- Observation opening Subsection 11.3 (`main.tex` line 1553): for $m \in \mathcal{M}_L$,
$\mathcal{J}_L(m) = \min\{z \in L : \mathsf{Pop}_L^\uparrow(m) = m \vee z\}$. -/
theorem pairedJoinSet_eq_min_popUp {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (m : MeetIrred L) :
    pairedJoinSet m = {z : L | Minimal (fun w : L ↦ popUp (m : L) = (m : L) ⊔ w) z} := by
  ext z
  simp only [mem_pairedJoinSet_iff, Set.mem_ofPred, popUp_infIrred m.2, Minimal, eq_comm]

/-- A bijection $\lambda : L \simeq L$ is a **complete pairing** on a finite bounded lattice `L` if
$\lambda(x) \in \max\{z \in L : \mathsf{Pop}_L^\downarrow(x) = x \wedge z\}$ and
$\lambda^{-1}(x) \in \min\{z \in L : \mathsf{Pop}_L^\uparrow(x) = x \vee z\}$ for every $x \in L$
(Definition 11.3). -/
def IsCompleteLatticePairing {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (lam : L ≃ L) : Prop :=
  ∀ x : L,
    Maximal (fun z : L ↦ popDown x = x ⊓ z) (lam x) ∧
      Minimal (fun z : L ↦ popUp x = x ⊔ z) (lam.symm x)

theorem isCompleteLatticePairing_def {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (lam : L ≃ L) :
    IsCompleteLatticePairing lam ↔
      ∀ x : L,
        Maximal (fun z : L ↦ popDown x = x ⊓ z) (lam x) ∧
          Minimal (fun z : L ↦ popUp x = x ⊔ z) (lam.symm x) := Iff.rfl

/-- Definition 11.3: a finite bounded lattice `L` is **completely uniquely paired** if there exists
a unique bijection $\lambda : L \simeq L$ satisfying `IsCompleteLatticePairing lam`. -/
def IsCompletelyUniquelyPaired (L : Type*) [Lattice L] [BoundedOrder L] [Finite L] : Prop :=
  ∃! lam : L ≃ L, IsCompleteLatticePairing lam

theorem isCompletelyUniquelyPaired_def (L : Type*) [Lattice L] [BoundedOrder L] [Finite L] :
    IsCompletelyUniquelyPaired L ↔ ∃! lam : L ≃ L, IsCompleteLatticePairing lam := Iff.rfl

/-- The unique complete pairing bijection on a completely uniquely paired lattice. -/
noncomputable def completeUniquePairing {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (h : IsCompletelyUniquelyPaired L) : L ≃ L :=
  h.choose

theorem completeUniquePairing_spec {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (h : IsCompletelyUniquelyPaired L) :
    IsCompleteLatticePairing (completeUniquePairing h) :=
  h.choose_spec.1

theorem eq_completeUniquePairing {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (h : IsCompletelyUniquelyPaired L) {lam : L ≃ L} (hlam : IsCompleteLatticePairing lam) :
    lam = completeUniquePairing h :=
  h.choose_spec.2 lam hlam

/-- By Theorem 9.3, `rowmotion` is a complete pairing on every semidistrim lattice
(`main.tex` line 1558). -/
theorem isCompleteLatticePairing_rowmotion {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) :
    IsCompleteLatticePairing (rowmotion hSD) :=
  fun x ↦ ⟨rowmotion_maximal hSD x, rowmotion_symm_minimal hSD x⟩

/-- Consequence of Theorem 9.3 (`main.tex` line 1558): if `L` is both semidistrim and completely
uniquely paired, then its unique complete pairing coincides with `rowmotion`. -/
theorem completeUniquePairing_eq_rowmotion {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (hCUP : IsCompletelyUniquelyPaired L) :
    completeUniquePairing hCUP = rowmotion hSD :=
  (eq_completeUniquePairing hCUP (isCompleteLatticePairing_rowmotion hSD)).symm

end CompletelyUniquelyPaired

/-! ### 4. Core Label Orders (Subsection 11.4) -/

section CoreLabelOrders

/-- The **pop-shard set** $\Sigma^{\mathsf{Pop}}(b) = J_L(b) \cap
M_L(\mathsf{Pop}_L^\downarrow(b))$ on a semidistrim lattice (Subsection 11.4). -/
noncomputable def popShard {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (b : L) : Set (JoinIrred L) :=
  lowerJoinIrreds L b ∩ upperPairedJoinIrreds hSD.isUniquelyPairedLattice (popDown b)

/-- The **row-shard set** $\Sigma^{\mathsf{row}}(b) = J_L(b) \cap M_L(\mathsf{row}_L(b))$ on a
semidistrim lattice (Subsection 11.4). -/
noncomputable def rowShard {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (b : L) : Set (JoinIrred L) :=
  lowerJoinIrreds L b ∩ upperPairedJoinIrreds hSD.isUniquelyPairedLattice (rowmotion hSD b)

theorem popShard_def {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (b : L) :
    popShard hSD b =
      lowerJoinIrreds L b ∩ upperPairedJoinIrreds hSD.isUniquelyPairedLattice (popDown b) := by
  rfl

theorem rowShard_def {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (b : L) :
    rowShard hSD b =
      lowerJoinIrreds L b ∩
        upperPairedJoinIrreds hSD.isUniquelyPairedLattice (rowmotion hSD b) := by
  rfl

@[simp]
theorem mem_popShard_iff {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) {b : L} {j : JoinIrred L} :
    j ∈ popShard hSD b ↔
      (j : L) ≤ b ∧ popDown b ≤ (uniquePairing hSD.isUniquelyPairedLattice j : L) := by
  rw [popShard_def, Set.mem_inter_iff, mem_lowerJoinIrreds_iff, mem_upperPairedJoinIrreds_iff]

@[simp]
theorem mem_rowShard_iff {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) {b : L} {j : JoinIrred L} :
    j ∈ rowShard hSD b ↔
      (j : L) ≤ b ∧ rowmotion hSD b ≤ (uniquePairing hSD.isUniquelyPairedLattice j : L) := by
  rw [rowShard_def, Set.mem_inter_iff, mem_lowerJoinIrreds_iff, mem_upperPairedJoinIrreds_iff]

/-- By Corollary 7.9, $\Sigma^{\mathsf{Pop}}(b)$ is canonically in bijection with the
join-irreducibles of $\mathsf{Face}(b)$ (`main.tex` line 1602). -/
noncomputable def popShardEquivJoinIrredFaceInterval {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] (hSD : IsSemidistrimLattice L) (b : L) :
    {j : JoinIrred L // j ∈ popShard hSD b} ≃ JoinIrred (FaceInterval b) :=
  (Equiv.subtypeEquivRight fun _ ↦ by rw [popShard_def]).trans
    (alphaIccEquiv hSD (popDown b) b)

/-- For any join-irreducible $j \in \mathcal{J}_L$, $\Sigma^{\mathsf{Pop}}(j) = \{j\}$
(`main.tex` line 1602). -/
theorem popShard_supIrred {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (j : JoinIrred L) :
    popShard hSD (j : L) = {j} := by
  have hκ := uniquePairing_isLatticePairing hSD.isUniquelyPairedLattice
  ext j'
  rw [mem_popShard_iff, Set.mem_singleton_iff, popDown_supIrred j.2]
  constructor
  · rintro ⟨hj'_le, hpred_le⟩
    by_contra hne
    have hlt : (j' : L) < (j : L) := lt_of_le_of_ne hj'_le (fun h ↦ hne (Subtype.ext h))
    exact hκ.not_le j' ((Order.le_supIrredPred_of_lt hlt).trans hpred_le)
  · intro hj_eq
    subst hj_eq
    exact ⟨le_rfl, hκ.supIrredPred_le j'⟩

/-- Inclusion $\mathcal{D}_L(b) \subseteq \Sigma^{\mathsf{row}}(b)$ for every $b \in L$. -/
theorem downLabels_subset_rowShard {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (b : L) :
    downLabels hSD.isOverlappingLattice b ⊆ rowShard hSD b := by
  intro j hj
  rw [rowShard_def]
  refine ⟨downLabels_subset_lowerJoinIrreds hSD.isOverlappingLattice b hj, ?_⟩
  have hj_U : j ∈ upLabels hSD.isOverlappingLattice (rowmotion hSD b) := by
    rwa [upLabels_rowmotion]
  exact upLabels_subset_upperPairedJoinIrreds hSD.isOverlappingLattice (rowmotion hSD b) hj_U

/-- Inclusion $\Sigma^{\mathsf{row}}(b) \subseteq \Sigma^{\mathsf{Pop}}(b)$ (`main.tex` line
1602). -/
theorem rowShard_subset_popShard {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (b : L) :
    rowShard hSD b ⊆ popShard hSD b := by
  intro j hj
  obtain ⟨hjb, hrm⟩ := (mem_rowShard_iff hSD).mp hj
  refine (mem_popShard_iff hSD).mpr ⟨hjb, ?_⟩
  rw [popDown_eq_inf_rowmotion hSD b]
  exact inf_le_right.trans hrm

/-- Join reconstruction $\bigvee \Sigma^{\mathsf{row}}(b) = b$. -/
theorem joinOfIrredSet_rowShard {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (b : L) :
    joinOfIrredSet (rowShard hSD b) = b := by
  refine le_antisymm (joinOfIrredSet_le_iff.mpr fun j hj ↦ ((mem_rowShard_iff hSD).mp hj).1) ?_
  conv_lhs => rw [← sup_downLabels_eq hSD.isOverlappingLattice b]
  exact joinOfIrredSet_le_iff.mpr fun j hj ↦
    le_joinOfIrredSet (downLabels_subset_rowShard hSD b hj)

/-- Join reconstruction $\bigvee \Sigma^{\mathsf{Pop}}(b) = b$. -/
theorem joinOfIrredSet_popShard {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (b : L) :
    joinOfIrredSet (popShard hSD b) = b := by
  refine le_antisymm (joinOfIrredSet_le_iff.mpr fun j hj ↦ ((mem_popShard_iff hSD).mp hj).1) ?_
  conv_lhs => rw [← joinOfIrredSet_rowShard hSD b]
  exact joinOfIrredSet_le_iff.mpr fun j hj ↦
    le_joinOfIrredSet (rowShard_subset_popShard hSD b hj)

theorem rowShard_injective {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) :
    Function.Injective (rowShard hSD) := fun x y h ↦ by
  rw [← joinOfIrredSet_rowShard hSD x, ← joinOfIrredSet_rowShard hSD y, h]

theorem popShard_injective {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) :
    Function.Injective (popShard hSD) := fun x y h ↦ by
  rw [← joinOfIrredSet_popShard hSD x, ← joinOfIrredSet_popShard hSD y, h]

/-- The **pop-core label order** predicate $x \preceq_{\mathsf{Pop}} y \iff
\Sigma^{\mathsf{Pop}}(x) \subseteq \Sigma^{\mathsf{Pop}}(y)$ (`main.tex` line 1609). -/
def popCoreLE {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (x y : L) : Prop :=
  popShard hSD x ⊆ popShard hSD y

/-- The **row-core label order** predicate $x \preceq_{\mathsf{row}} y \iff
\Sigma^{\mathsf{row}}(x) \subseteq \Sigma^{\mathsf{row}}(y)$ (`main.tex` line 1609). -/
def rowCoreLE {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (x y : L) : Prop :=
  rowShard hSD x ⊆ rowShard hSD y

/-- Type synonym carrying the pop-core label order on `L`. -/
structure PopCoreOrder (L : Type u) where
  /-- Wrap an element of `L` in `PopCoreOrder L`. -/
  ofLattice ::
  /-- Underlying element of `L`. -/
  toLattice : L

/-- Type synonym carrying the row-core label order on `L`. -/
structure RowCoreOrder (L : Type u) where
  /-- Wrap an element of `L` in `RowCoreOrder L`. -/
  ofLattice ::
  /-- Underlying element of `L`. -/
  toLattice : L

/-- `popCoreLE` defines a `PartialOrder` on `PopCoreOrder L` for every semidistrim lattice `L`
(`main.tex` line 1609). -/
@[instance_reducible]
def PopCoreOrder.partialOrder {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) : PartialOrder (PopCoreOrder L) where
  le x y := popCoreLE hSD x.toLattice y.toLattice
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm x y h1 h2 := by
    cases x; cases y
    exact congrArg PopCoreOrder.ofLattice (popShard_injective hSD (Set.Subset.antisymm h1 h2))

/-- `rowCoreLE` defines a `PartialOrder` on `RowCoreOrder L` for every semidistrim lattice `L`
(`main.tex` line 1609). -/
@[instance_reducible]
def RowCoreOrder.partialOrder {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) : PartialOrder (RowCoreOrder L) where
  le x y := rowCoreLE hSD x.toLattice y.toLattice
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm x y h1 h2 := by
    cases x; cases y
    exact congrArg RowCoreOrder.ofLattice (rowShard_injective hSD (Set.Subset.antisymm h1 h2))

private lemma supPrime_of_supIrred_distrib {L : Type u} [DistribLattice L] {j : L}
    (hj : SupIrred j) : SupPrime j := by
  refine ⟨hj.1, fun a b hjab ↦ ?_⟩
  have heq : (j ⊓ a) ⊔ (j ⊓ b) = j := by
    rw [← inf_sup_left, inf_eq_left.mpr hjab]
  rcases hj.2 heq with h1 | h2
  · exact Or.inl (inf_eq_left.mp h1)
  · exact Or.inr (inf_eq_left.mp h2)

/-- On a finite distributive lattice `L`, $\Sigma^{\mathsf{Pop}}(b) = \mathcal{D}_L(b)$ for every
$b \in L$ (`main.tex` lines 1617–1618). -/
theorem popShard_eq_downLabels_of_distribLattice {L : Type u} [DistribLattice L] [BoundedOrder L]
    [Finite L] (b : L) :
    let hSD : IsSemidistrimLattice L :=
      @isSemidistrimLattice_of_isSemidistributive L _ _ _ Order.DistribLattice.toIsSemidistributive
    popShard hSD b = downLabels hSD.isOverlappingLattice b := by
  intro hSD
  refine Set.Subset.antisymm (fun j hj ↦ ?_)
    ((downLabels_subset_rowShard hSD b).trans (rowShard_subset_popShard hSD b))
  obtain ⟨hjb, hpop⟩ := (mem_popShard_iff hSD).mp hj
  exact (mem_downLabels_and_upLabels_of_supPrime_mem_face hSD
    (supPrime_of_supIrred_distrib j.2) hjb hpop).1

/-- On a finite distributive lattice `L`, $\Sigma^{\mathsf{row}}(b) = \mathcal{D}_L(b)$ for every
$b \in L$ (`main.tex` lines 1617–1618). -/
theorem rowShard_eq_downLabels_of_distribLattice {L : Type u} [DistribLattice L] [BoundedOrder L]
    [Finite L] (b : L) :
    let hSD : IsSemidistrimLattice L :=
      @isSemidistrimLattice_of_isSemidistributive L _ _ _ Order.DistribLattice.toIsSemidistributive
    rowShard hSD b = downLabels hSD.isOverlappingLattice b := by
  intro hSD
  exact Set.Subset.antisymm
    ((rowShard_subset_popShard hSD b).trans (popShard_eq_downLabels_of_distribLattice b).le)
    (downLabels_subset_rowShard hSD b)

/-- Final displayed equation of `main.tex` (lines 1617–1618): when `L` is a finite distributive
lattice, $\{\Sigma^{\mathsf{Pop}}(b) : b \in L\} = \{\Sigma^{\mathsf{row}}(b) : b \in L\} =
\mathrm{Ind}(G_L)$. -/
theorem range_popShard_eq_indepSet_of_distribLattice {L : Type u} [DistribLattice L]
    [BoundedOrder L] [Finite L] :
    let hSD : IsSemidistrimLattice L :=
      @isSemidistrimLattice_of_isSemidistributive L _ _ _ Order.DistribLattice.toIsSemidistributive
    Set.range (popShard hSD) = Set.range (rowShard hSD) ∧
      Set.range (rowShard hSD) =
        {I : Set (JoinIrred L) |
          (galoisSimpleGraph hSD.isUniquelyPairedLattice).IsIndepSet I} := by
  intro hSD
  have hp : popShard hSD = downLabels hSD.isOverlappingLattice :=
    funext popShard_eq_downLabels_of_distribLattice
  have hr : rowShard hSD = downLabels hSD.isOverlappingLattice :=
    funext rowShard_eq_downLabels_of_distribLattice
  rw [hp, hr]
  refine ⟨rfl, ?_⟩
  ext I
  simp only [Set.mem_range, Set.mem_ofPred]
  exact ⟨fun ⟨b, hb⟩ ↦ hb ▸ hSD.downLabels_isIndepSet b,
    fun hI ↦ let ⟨b, hb⟩ := hSD.downLabels_bijective.2 ⟨I, hI⟩; ⟨b, congrArg Subtype.val hb⟩⟩

/-- On a finite distributive lattice, the pop-core label order and the row-core label order
coincide (`main.tex` line 1617). -/
theorem popCoreLE_eq_rowCoreLE_of_distribLattice {L : Type u} [DistribLattice L] [BoundedOrder L]
    [Finite L] :
    let hSD : IsSemidistrimLattice L :=
      @isSemidistrimLattice_of_isSemidistributive L _ _ _ Order.DistribLattice.toIsSemidistributive
    popCoreLE hSD = rowCoreLE hSD := by
  intro hSD
  ext x y
  simp only [popCoreLE, rowCoreLE, popShard_eq_downLabels_of_distribLattice,
    rowShard_eq_downLabels_of_distribLattice]

/-- On a finite distributive lattice `L`, `PopCoreOrder L` is a meet-semilattice
(`main.tex` line 1617). -/
noncomputable instance instSemilatticeInfPopCoreOrderDistrib {L : Type u} [DistribLattice L]
    [BoundedOrder L] [Finite L] : SemilatticeInf (PopCoreOrder L) :=
  let hSD : IsSemidistrimLattice L :=
    @isSemidistrimLattice_of_isSemidistributive L _ _ _ Order.DistribLattice.toIsSemidistributive
  { PopCoreOrder.partialOrder hSD with
    inf := fun x y ↦
      let Ix := popShard hSD x.toLattice
      let Iy := popShard hSD y.toLattice
      have hI : (galoisSimpleGraph hSD.isUniquelyPairedLattice).IsIndepSet (Ix ∩ Iy) := by
        have hIx : Ix = downLabels hSD.isOverlappingLattice x.toLattice :=
          popShard_eq_downLabels_of_distribLattice x.toLattice
        exact (hIx ▸ hSD.downLabels_isIndepSet x.toLattice).mono Set.inter_subset_left
      PopCoreOrder.ofLattice ((downLabelsIndepEquiv hSD).symm ⟨Ix ∩ Iy, hI⟩)
    inf_le_left := fun x y ↦ by
      change popShard hSD ((downLabelsIndepEquiv hSD).symm _) ⊆ popShard hSD x.toLattice
      rw [popShard_eq_downLabels_of_distribLattice, ← coe_downLabelsIndepEquiv hSD,
        (downLabelsIndepEquiv hSD).apply_symm_apply]
      exact Set.inter_subset_left
    inf_le_right := fun x y ↦ by
      change popShard hSD ((downLabelsIndepEquiv hSD).symm _) ⊆ popShard hSD y.toLattice
      rw [popShard_eq_downLabels_of_distribLattice, ← coe_downLabelsIndepEquiv hSD,
        (downLabelsIndepEquiv hSD).apply_symm_apply]
      exact Set.inter_subset_right
    le_inf := fun z x y hzx hzy ↦ by
      change popShard hSD z.toLattice ⊆ popShard hSD ((downLabelsIndepEquiv hSD).symm _)
      rw [popShard_eq_downLabels_of_distribLattice (b := (downLabelsIndepEquiv hSD).symm _),
        ← coe_downLabelsIndepEquiv hSD, (downLabelsIndepEquiv hSD).apply_symm_apply]
      exact Set.subset_inter hzx hzy }

/-- On a finite distributive lattice `L`, `RowCoreOrder L` is a meet-semilattice
(`main.tex` line 1617). -/
noncomputable instance instSemilatticeInfRowCoreOrderDistrib {L : Type u} [DistribLattice L]
    [BoundedOrder L] [Finite L] : SemilatticeInf (RowCoreOrder L) :=
  let hSD : IsSemidistrimLattice L :=
    @isSemidistrimLattice_of_isSemidistributive L _ _ _ Order.DistribLattice.toIsSemidistributive
  { RowCoreOrder.partialOrder hSD with
    inf := fun x y ↦
      let Ix := rowShard hSD x.toLattice
      let Iy := rowShard hSD y.toLattice
      have hI : (galoisSimpleGraph hSD.isUniquelyPairedLattice).IsIndepSet (Ix ∩ Iy) := by
        have hIx : Ix = downLabels hSD.isOverlappingLattice x.toLattice :=
          rowShard_eq_downLabels_of_distribLattice x.toLattice
        exact (hIx ▸ hSD.downLabels_isIndepSet x.toLattice).mono Set.inter_subset_left
      RowCoreOrder.ofLattice ((downLabelsIndepEquiv hSD).symm ⟨Ix ∩ Iy, hI⟩)
    inf_le_left := fun x y ↦ by
      change rowShard hSD ((downLabelsIndepEquiv hSD).symm _) ⊆ rowShard hSD x.toLattice
      rw [rowShard_eq_downLabels_of_distribLattice, ← coe_downLabelsIndepEquiv hSD,
        (downLabelsIndepEquiv hSD).apply_symm_apply]
      exact Set.inter_subset_left
    inf_le_right := fun x y ↦ by
      change rowShard hSD ((downLabelsIndepEquiv hSD).symm _) ⊆ rowShard hSD y.toLattice
      rw [rowShard_eq_downLabels_of_distribLattice, ← coe_downLabelsIndepEquiv hSD,
        (downLabelsIndepEquiv hSD).apply_symm_apply]
      exact Set.inter_subset_right
    le_inf := fun z x y hzx hzy ↦ by
      change rowShard hSD z.toLattice ⊆ rowShard hSD ((downLabelsIndepEquiv hSD).symm _)
      rw [rowShard_eq_downLabels_of_distribLattice (b := (downLabelsIndepEquiv hSD).symm _),
        ← coe_downLabelsIndepEquiv hSD, (downLabelsIndepEquiv hSD).apply_symm_apply]
      exact Set.subset_inter hzx hzy }

end CoreLabelOrders

end Papers.arxiv_2111_08122

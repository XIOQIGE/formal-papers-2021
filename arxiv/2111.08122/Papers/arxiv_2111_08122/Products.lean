module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Defant, Nathan Williams, "Semidistrim
   Lattices", arXiv:2111.08122, https://arxiv.org/abs/2111.08122. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08122.Semidistrim

import Mathlib.Data.Fintype.Card

/-!
# Cartesian Products of Semidistrim Lattices

This module formalizes Section 7.1 (Products) of Colin Defant and Nathan Williams, *Semidistrim
Lattices* (`arXiv:2111.08122v1`), proving that the classes of uniquely paired lattices, compatibly
dismantlable lattices, and semidistrim lattices are each closed under finite Cartesian products,
and that the Galois graph of $L \times L'$ is isomorphic to the disjoint union $G_L \sqcup G_{L'}$.

## Main declarations

- `prod_supIrred_iff`, `prod_infIrred_iff`, `joinIrredProdEquiv`, `meetIrredProdEquiv` (Eq. (1)).
- `IsUniquelyPairedLattice.prod`, `uniquePairing_prod_inl`, `uniquePairing_prod_inr`
  (Proposition 7.1).
- `galoisGraph_prod_adj_iff`: disjoint-union structure of $G_{L \times L'}$.
- `IsCompatiblyDismantlable.prod` (Proposition 7.2).
- `IsSemidistrimLattice.prod` (Theorem 7.3).

## Formalization Notes

None.
-/

public section

universe u v

namespace Papers.arxiv_2111_08122

/-! ### 3. Cartesian Products of Semidistrim Lattices (Section 7.1) -/

section Products

/-- Characterization of join-irreducible elements in a Cartesian product $L \times L'$
(Eq. (1)). -/
theorem prod_supIrred_iff {L : Type u} {L' : Type v} [Lattice L] [BoundedOrder L] [Lattice L']
    [BoundedOrder L'] (x : L × L') :
    SupIrred x ↔ (SupIrred x.1 ∧ x.2 = ⊥) ∨ (x.1 = ⊥ ∧ SupIrred x.2) := by
  rcases x with ⟨a, b⟩
  constructor
  · intro h
    have hdec : (a, (⊥ : L')) ⊔ ((⊥ : L), b) = (a, b) := by simp
    rcases h.2 hdec with hab | hab
    · have hb : b = ⊥ := (Prod.mk.inj hab).2.symm
      subst hb
      refine Or.inl ⟨⟨fun ha_min ↦ h.1 ?_, fun u₁ u₂ hu ↦ ?_⟩, rfl⟩
      · rw [isMin_iff_eq_bot] at ha_min ⊢
        exact Prod.ext ha_min rfl
      · have h' : (u₁, (⊥ : L')) ⊔ (u₂, (⊥ : L')) = (a, ⊥) := Prod.ext hu (sup_bot_eq _)
        rcases h.2 h' with h1 | h2
        · exact Or.inl (Prod.mk.inj h1).1
        · exact Or.inr (Prod.mk.inj h2).1
    · have ha : a = ⊥ := (Prod.mk.inj hab).1.symm
      subst ha
      refine Or.inr ⟨rfl, ⟨fun hb_min ↦ h.1 ?_, fun v₁ v₂ hv ↦ ?_⟩⟩
      · rw [isMin_iff_eq_bot] at hb_min ⊢
        exact Prod.ext rfl hb_min
      · have h' : ((⊥ : L), v₁) ⊔ ((⊥ : L), v₂) = (⊥, b) := Prod.ext (sup_bot_eq _) hv
        rcases h.2 h' with h1 | h2
        · exact Or.inl (Prod.mk.inj h1).2
        · exact Or.inr (Prod.mk.inj h2).2
  · rintro (⟨ha, rfl⟩ | ⟨rfl, hb⟩)
    · refine ⟨fun hmin ↦ ha.ne_bot (Prod.mk.inj (isMin_iff_eq_bot.mp hmin)).1,
        fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hsup ↦ ?_⟩
      obtain ⟨hu, hv⟩ := Prod.mk.inj hsup
      have hv1 : v₁ = ⊥ := le_bot_iff.mp (le_sup_left.trans hv.le)
      have hv2 : v₂ = ⊥ := le_bot_iff.mp (le_sup_right.trans hv.le)
      subst hv1 hv2
      rcases ha.2 hu with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · refine ⟨fun hmin ↦ hb.ne_bot (Prod.mk.inj (isMin_iff_eq_bot.mp hmin)).2,
        fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hsup ↦ ?_⟩
      obtain ⟨hu, hv⟩ := Prod.mk.inj hsup
      have hu1 : u₁ = ⊥ := le_bot_iff.mp (le_sup_left.trans hu.le)
      have hu2 : u₂ = ⊥ := le_bot_iff.mp (le_sup_right.trans hu.le)
      subst hu1 hu2
      rcases hb.2 hv with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- Characterization of meet-irreducible elements in a Cartesian product $L \times L'$
(Eq. (1)). -/
theorem prod_infIrred_iff {L : Type u} {L' : Type v} [Lattice L] [BoundedOrder L] [Lattice L']
    [BoundedOrder L'] (x : L × L') :
    InfIrred x ↔ (InfIrred x.1 ∧ x.2 = ⊤) ∨ (x.1 = ⊤ ∧ InfIrred x.2) :=
  prod_supIrred_iff (L := Lᵒᵈ) (L' := L'ᵒᵈ) (OrderDual.toDual x.1, OrderDual.toDual x.2)

/-- Equation (1) (`Eq1`, join-irreducible decomposition):
$\mathcal{J}_{L \times L'} \simeq \mathcal{J}_L \sqcup \mathcal{J}_{L'}$. -/
def joinIrredProdEquiv (L : Type u) (L' : Type v) [Lattice L] [BoundedOrder L] [Lattice L']
    [BoundedOrder L'] [DecidableEq L] :
    JoinIrred L ⊕ JoinIrred L' ≃ JoinIrred (L × L') where
  toFun
    | .inl j => ⟨(j.1, ⊥), (prod_supIrred_iff _).mpr (Or.inl ⟨j.2, rfl⟩)⟩
    | .inr j' => ⟨(⊥, j'.1), (prod_supIrred_iff _).mpr (Or.inr ⟨rfl, j'.2⟩)⟩
  invFun x :=
    if hx : x.1.1 = ⊥ then
      .inr ⟨x.1.2, ((prod_supIrred_iff x.1).mp x.2).resolve_left
        (fun h ↦ h.1.ne_bot hx) |>.2⟩
    else
      .inl ⟨x.1.1, ((prod_supIrred_iff x.1).mp x.2).resolve_right
        (fun h ↦ hx h.1) |>.1⟩
  left_inv
    | .inl j => by simp [j.2.ne_bot]
    | .inr j' => by simp
  right_inv x := by
    rcases (prod_supIrred_iff x.1).mp x.2 with ⟨h1, h2⟩ | ⟨h1, _⟩
    · simp only [h1.ne_bot, ↓reduceDIte]
      exact Subtype.ext (Prod.ext rfl h2.symm)
    · simp only [h1, ↓reduceDIte]
      exact Subtype.ext (Prod.ext h1.symm rfl)

/-- Equation (1) (`Eq1`, meet-irreducible decomposition):
$\mathcal{M}_{L \times L'} \simeq \mathcal{M}_L \sqcup \mathcal{M}_{L'}$. -/
def meetIrredProdEquiv (L : Type u) (L' : Type v) [Lattice L] [BoundedOrder L] [Lattice L']
    [BoundedOrder L'] [DecidableEq L] :
    MeetIrred L ⊕ MeetIrred L' ≃ MeetIrred (L × L') where
  toFun
    | .inl m => ⟨(m.1, ⊤), (prod_infIrred_iff _).mpr (Or.inl ⟨m.2, rfl⟩)⟩
    | .inr m' => ⟨(⊤, m'.1), (prod_infIrred_iff _).mpr (Or.inr ⟨rfl, m'.2⟩)⟩
  invFun x :=
    if hx : x.1.1 = ⊤ then
      .inr ⟨x.1.2, ((prod_infIrred_iff x.1).mp x.2).resolve_left
        (fun h ↦ h.1.ne_top hx) |>.2⟩
    else
      .inl ⟨x.1.1, ((prod_infIrred_iff x.1).mp x.2).resolve_right
        (fun h ↦ hx h.1) |>.1⟩
  left_inv
    | .inl m => by simp [m.2.ne_top]
    | .inr m' => by simp
  right_inv x := by
    rcases (prod_infIrred_iff x.1).mp x.2 with ⟨h1, h2⟩ | ⟨h1, _⟩
    · simp only [h1.ne_top, ↓reduceDIte]
      exact Subtype.ext (Prod.ext rfl h2.symm)
    · simp only [h1, ↓reduceDIte]
      exact Subtype.ext (Prod.ext h1.symm rfl)

private lemma prod_supIrredPred_bot_right {L : Type u} {L' : Type v} [Lattice L] [BoundedOrder L]
    [Finite L] [Lattice L'] [BoundedOrder L'] [Finite L'] (j : JoinIrred L) :
    Order.supIrredPred ((j : L), (⊥ : L')) = (Order.supIrredPred (j : L), ⊥) := by
  have hcov : (Order.supIrredPred (j : L), (⊥ : L')) ⋖ ((j : L), (⊥ : L')) := by
    have hj_cov := Order.supIrredPred_covBy j.2
    refine ⟨Prod.lt_iff.mpr (Or.inl ⟨hj_cov.lt, le_rfl⟩), fun ⟨u, v⟩ h1 h2 ↦ ?_⟩
    have hv : v = ⊥ := le_bot_iff.mp h2.le.2
    subst hv
    have hu1 : Order.supIrredPred (j : L) < u :=
      lt_of_le_of_ne h1.le.1 fun heq ↦ h1.ne (Prod.ext heq rfl)
    have hu2 : u < (j : L) :=
      lt_of_le_of_ne h2.le.1 fun heq ↦ h2.ne (Prod.ext heq rfl)
    exact hj_cov.2 hu1 hu2
  exact (Order.eq_supIrredPred_of_covBy ((prod_supIrred_iff _).mpr (Or.inl ⟨j.2, rfl⟩)) hcov).symm

private lemma prod_supIrredPred_bot_left {L : Type u} {L' : Type v} [Lattice L] [BoundedOrder L]
    [Finite L] [Lattice L'] [BoundedOrder L'] [Finite L'] (j' : JoinIrred L') :
    Order.supIrredPred ((⊥ : L), (j' : L')) = (⊥, Order.supIrredPred (j' : L')) := by
  have hcov : ((⊥ : L), Order.supIrredPred (j' : L')) ⋖ ((⊥ : L), (j' : L')) := by
    have hj_cov := Order.supIrredPred_covBy j'.2
    refine ⟨Prod.lt_iff.mpr (Or.inr ⟨le_rfl, hj_cov.lt⟩), fun ⟨u, v⟩ h1 h2 ↦ ?_⟩
    have hu : u = ⊥ := le_bot_iff.mp h2.le.1
    subst hu
    have hv1 : Order.supIrredPred (j' : L') < v :=
      lt_of_le_of_ne h1.le.2 fun heq ↦ h1.ne (Prod.ext rfl heq)
    have hv2 : v < (j' : L') :=
      lt_of_le_of_ne h2.le.2 fun heq ↦ h2.ne (Prod.ext rfl heq)
    exact hj_cov.2 hv1 hv2
  exact (Order.eq_supIrredPred_of_covBy ((prod_supIrred_iff _).mpr (Or.inr ⟨rfl, j'.2⟩)) hcov).symm

private lemma prod_infIrredSucc_top_right {L : Type u} {L' : Type v} [Lattice L] [BoundedOrder L]
    [Finite L] [Lattice L'] [BoundedOrder L'] [Finite L'] (m : MeetIrred L) :
    Order.infIrredSucc ((m : L), (⊤ : L')) = (Order.infIrredSucc (m : L), ⊤) := by
  have hcov : ((m : L), (⊤ : L')) ⋖ (Order.infIrredSucc (m : L), (⊤ : L')) := by
    have hm_cov := Order.covBy_infIrredSucc m.2
    refine ⟨Prod.lt_iff.mpr (Or.inl ⟨hm_cov.lt, le_rfl⟩), fun ⟨u, v⟩ h1 h2 ↦ ?_⟩
    have hv : v = ⊤ := top_le_iff.mp h1.le.2
    subst hv
    have hu1 : (m : L) < u := lt_of_le_of_ne h1.le.1 fun heq ↦ h1.ne (Prod.ext heq rfl)
    have hu2 : u < Order.infIrredSucc (m : L) :=
      lt_of_le_of_ne h2.le.1 fun heq ↦ h2.ne (Prod.ext heq rfl)
    exact hm_cov.2 hu1 hu2
  exact (Order.eq_infIrredSucc_of_covBy ((prod_infIrred_iff _).mpr (Or.inl ⟨m.2, rfl⟩)) hcov).symm

private lemma prod_infIrredSucc_top_left {L : Type u} {L' : Type v} [Lattice L] [BoundedOrder L]
    [Finite L] [Lattice L'] [BoundedOrder L'] [Finite L'] (m' : MeetIrred L') :
    Order.infIrredSucc ((⊤ : L), (m' : L')) = (⊤, Order.infIrredSucc (m' : L')) := by
  have hcov : ((⊤ : L), (m' : L')) ⋖ ((⊤ : L), Order.infIrredSucc (m' : L')) := by
    have hm_cov := Order.covBy_infIrredSucc m'.2
    refine ⟨Prod.lt_iff.mpr (Or.inr ⟨le_rfl, hm_cov.lt⟩), fun ⟨u, v⟩ h1 h2 ↦ ?_⟩
    have hu : u = ⊤ := top_le_iff.mp h1.le.1
    subst hu
    have hv1 : (m' : L') < v := lt_of_le_of_ne h1.le.2 fun heq ↦ h1.ne (Prod.ext rfl heq)
    have hv2 : v < Order.infIrredSucc (m' : L') :=
      lt_of_le_of_ne h2.le.2 fun heq ↦ h2.ne (Prod.ext rfl heq)
    exact hm_cov.2 hv1 hv2
  exact (Order.eq_infIrredSucc_of_covBy ((prod_infIrred_iff _).mpr (Or.inr ⟨rfl, m'.2⟩)) hcov).symm

private noncomputable def prodPairing {L : Type u} {L' : Type v} [Lattice L] [BoundedOrder L]
    [Finite L] [Lattice L'] [BoundedOrder L'] [Finite L'] [DecidableEq L]
    (hL : IsUniquelyPairedLattice L) (hL' : IsUniquelyPairedLattice L') :
    JoinIrred (L × L') ≃ MeetIrred (L × L') :=
  (joinIrredProdEquiv L L').symm.trans
    ((Equiv.sumCongr (uniquePairing hL) (uniquePairing hL')).trans (meetIrredProdEquiv L L'))

private lemma prodPairing_isLatticePairing {L : Type u} {L' : Type v} [Lattice L] [BoundedOrder L]
    [Finite L] [Lattice L'] [BoundedOrder L'] [Finite L'] [DecidableEq L]
    (hL : IsUniquelyPairedLattice L) (hL' : IsUniquelyPairedLattice L') :
    IsLatticePairing (prodPairing hL hL') := by
  let eJ := joinIrredProdEquiv L L'
  let eM := meetIrredProdEquiv L L'
  have hκ_L := uniquePairing_isLatticePairing hL
  have hκ_L' := uniquePairing_isLatticePairing hL'
  rw [isLatticePairing_iff]
  intro x
  obtain ⟨s, rfl⟩ := eJ.surjective x
  rcases s with j | j'
  · have happ : prodPairing hL hL' (eJ (.inl j)) = eM (.inl (uniquePairing hL j)) := by
      simp [prodPairing, eJ, eM]
    rw [happ]
    change (Order.supIrredPred ((j : L), (⊥ : L')) ≤ ((uniquePairing hL j : L), (⊤ : L'))) ∧
      (((j : L), (⊥ : L')) ≤ Order.infIrredSucc ((uniquePairing hL j : L), (⊤ : L'))) ∧
      ¬ (((j : L), (⊥ : L')) ≤ ((uniquePairing hL j : L), (⊤ : L')))
    rw [prod_supIrredPred_bot_right, prod_infIrredSucc_top_right]
    exact ⟨⟨hκ_L.supIrredPred_le j, bot_le⟩, ⟨hκ_L.le_infIrredSucc j, bot_le⟩,
      fun h ↦ hκ_L.not_le j h.1⟩
  · have happ : prodPairing hL hL' (eJ (.inr j')) = eM (.inr (uniquePairing hL' j')) := by
      simp [prodPairing, eJ, eM]
    rw [happ]
    change (Order.supIrredPred ((⊥ : L), (j' : L')) ≤ ((⊤ : L), (uniquePairing hL' j' : L'))) ∧
      (((⊥ : L), (j' : L')) ≤ Order.infIrredSucc ((⊤ : L), (uniquePairing hL' j' : L'))) ∧
      ¬ (((⊥ : L), (j' : L')) ≤ ((⊤ : L), (uniquePairing hL' j' : L')))
    rw [prod_supIrredPred_bot_left, prod_infIrredSucc_top_left]
    exact ⟨⟨bot_le, hκ_L'.supIrredPred_le j'⟩, ⟨bot_le, hκ_L'.le_infIrredSucc j'⟩,
      fun h ↦ hκ_L'.not_le j' h.2⟩

/-- Proposition 7.1 (`prop:product_uniquely`): the Cartesian product $L \times L'$ of two uniquely
paired lattices is uniquely paired. -/
theorem IsUniquelyPairedLattice.prod {L : Type u} {L' : Type v} [Lattice L] [BoundedOrder L]
    [Finite L] [Lattice L'] [BoundedOrder L'] [Finite L']
    (hL : IsUniquelyPairedLattice L) (hL' : IsUniquelyPairedLattice L') :
    IsUniquelyPairedLattice (L × L') := by
  classical
  let eJ := joinIrredProdEquiv L L'
  let eM := meetIrredProdEquiv L L'
  let κ_prod := prodPairing hL hL'
  have hκ_prod : IsLatticePairing κ_prod := prodPairing_isLatticePairing hL hL'
  rw [isUniquelyPairedLattice_def]
  refine ⟨κ_prod, hκ_prod, fun lam hlam ↦ ?_⟩
  dsimp only at hlam
  rw [isLatticePairing_iff] at hlam
  have hinl : ∀ j : JoinIrred L, ∃ m : MeetIrred L, lam (eJ (.inl j)) = eM (.inl m) := by
    intro j
    obtain ⟨t, ht⟩ := eM.surjective (lam (eJ (.inl j)))
    rcases t with m | m'
    · exact ⟨m, ht.symm⟩
    · exfalso
      have hnot := (hlam (eJ (.inl j))).2.2
      rw [← ht] at hnot
      exact hnot ⟨le_top, bot_le⟩
  have hinr : ∀ j' : JoinIrred L', ∃ m' : MeetIrred L', lam (eJ (.inr j')) = eM (.inr m') := by
    intro j'
    obtain ⟨t, ht⟩ := eM.surjective (lam (eJ (.inr j')))
    rcases t with m | m'
    · exfalso
      have hnot := (hlam (eJ (.inr j'))).2.2
      rw [← ht] at hnot
      exact hnot ⟨bot_le, le_top⟩
    · exact ⟨m', ht.symm⟩
  let μ : JoinIrred L → MeetIrred L := fun j ↦ (hinl j).choose
  let μ' : JoinIrred L' → MeetIrred L' := fun j' ↦ (hinr j').choose
  have hμ_inj : Function.Injective μ := by
    intro j₁ j₂ h_eq
    have h1 := (hinl j₁).choose_spec
    have h2 := (hinl j₂).choose_spec
    have h3 : lam (eJ (.inl j₁)) = lam (eJ (.inl j₂)) := by
      rw [h1, h2]; exact congrArg (fun m ↦ eM (.inl m)) h_eq
    exact Sum.inl.inj (eJ.injective (lam.injective h3))
  have hμ'_inj : Function.Injective μ' := by
    intro j₁ j₂ h_eq
    have h1 := (hinr j₁).choose_spec
    have h2 := (hinr j₂).choose_spec
    have h3 : lam (eJ (.inr j₁)) = lam (eJ (.inr j₂)) := by
      rw [h1, h2]; exact congrArg (fun m' ↦ eM (.inr m')) h_eq
    exact Sum.inr.inj (eJ.injective (lam.injective h3))
  let _ : Fintype (JoinIrred L) := Fintype.ofFinite _
  let _ : Fintype (MeetIrred L) := Fintype.ofFinite _
  let _ : Fintype (JoinIrred L') := Fintype.ofFinite _
  let _ : Fintype (MeetIrred L') := Fintype.ofFinite _
  let μ_eqv : JoinIrred L ≃ MeetIrred L :=
    Equiv.ofBijective μ ((Fintype.bijective_iff_injective_and_card μ).mpr
      ⟨hμ_inj, Fintype.card_congr (uniquePairing hL)⟩)
  let μ'_eqv : JoinIrred L' ≃ MeetIrred L' :=
    Equiv.ofBijective μ' ((Fintype.bijective_iff_injective_and_card μ').mpr
      ⟨hμ'_inj, Fintype.card_congr (uniquePairing hL')⟩)
  have hμ_pair : IsLatticePairing μ_eqv := by
    rw [isLatticePairing_iff]
    intro j
    obtain ⟨h1, h2, h3⟩ := hlam (eJ (.inl j))
    rw [(hinl j).choose_spec] at h1 h2 h3
    change Order.supIrredPred ((j : L), (⊥ : L')) ≤ ((μ j : L), (⊤ : L')) at h1
    change ((j : L), (⊥ : L')) ≤ Order.infIrredSucc ((μ j : L), (⊤ : L')) at h2
    change ¬ (((j : L), (⊥ : L')) ≤ ((μ j : L), (⊤ : L'))) at h3
    rw [prod_supIrredPred_bot_right] at h1
    rw [prod_infIrredSucc_top_right] at h2
    exact ⟨h1.1, h2.1, fun hle ↦ h3 ⟨hle, bot_le⟩⟩
  have hμ'_pair : IsLatticePairing μ'_eqv := by
    rw [isLatticePairing_iff]
    intro j'
    obtain ⟨h1, h2, h3⟩ := hlam (eJ (.inr j'))
    rw [(hinr j').choose_spec] at h1 h2 h3
    change Order.supIrredPred ((⊥ : L), (j' : L')) ≤ ((⊤ : L), (μ' j' : L')) at h1
    change ((⊥ : L), (j' : L')) ≤ Order.infIrredSucc ((⊤ : L), (μ' j' : L')) at h2
    change ¬ (((⊥ : L), (j' : L')) ≤ ((⊤ : L), (μ' j' : L'))) at h3
    rw [prod_supIrredPred_bot_left] at h1
    rw [prod_infIrredSucc_top_left] at h2
    exact ⟨h1.2, h2.2, fun hle ↦ h3 ⟨bot_le, hle⟩⟩
  have hμ_eq := eq_uniquePairing_of_isLatticePairing hL hμ_pair
  have hμ'_eq := eq_uniquePairing_of_isLatticePairing hL' hμ'_pair
  apply Equiv.ext
  intro x
  obtain ⟨s, rfl⟩ := eJ.surjective x
  rcases s with j | j'
  · rw [(hinl j).choose_spec]
    have h : μ j = uniquePairing hL j := by
      rw [← hμ_eq]; rfl
    change eM (.inl (μ j)) = κ_prod (eJ (.inl j))
    rw [h]
    simp [κ_prod, prodPairing, eJ, eM]
  · rw [(hinr j').choose_spec]
    have h : μ' j' = uniquePairing hL' j' := by
      rw [← hμ'_eq]; rfl
    change eM (.inr (μ' j')) = κ_prod (eJ (.inr j'))
    rw [h]
    simp [κ_prod, prodPairing, eJ, eM]

/-- Explicit left-component formula for the unique pairing on $L \times L'$. -/
theorem uniquePairing_prod_inl {L : Type u} {L' : Type v} [Lattice L] [BoundedOrder L] [Finite L]
    [Lattice L'] [BoundedOrder L'] [Finite L']
    (hL : IsUniquelyPairedLattice L) (hL' : IsUniquelyPairedLattice L') (j : JoinIrred L) :
    (uniquePairing (hL.prod hL')
      ⟨(j.1, ⊥), (prod_supIrred_iff _).mpr (Or.inl ⟨j.2, rfl⟩)⟩ : L × L') =
      ((uniquePairing hL j : L), ⊤) := by
  classical
  have heq := eq_uniquePairing_of_isLatticePairing (hL.prod hL')
    (prodPairing_isLatticePairing hL hL')
  rw [← heq]
  change (prodPairing hL hL' (joinIrredProdEquiv L L' (.inl j)) : L × L') = _
  simp [prodPairing, meetIrredProdEquiv]

/-- Explicit right-component formula for the unique pairing on $L \times L'$. -/
theorem uniquePairing_prod_inr {L : Type u} {L' : Type v} [Lattice L] [BoundedOrder L] [Finite L]
    [Lattice L'] [BoundedOrder L'] [Finite L']
    (hL : IsUniquelyPairedLattice L) (hL' : IsUniquelyPairedLattice L') (j' : JoinIrred L') :
    (uniquePairing (hL.prod hL')
      ⟨(⊥, j'.1), (prod_supIrred_iff _).mpr (Or.inr ⟨rfl, j'.2⟩)⟩ : L × L') =
      (⊤, (uniquePairing hL' j' : L')) := by
  classical
  have heq := eq_uniquePairing_of_isLatticePairing (hL.prod hL')
    (prodPairing_isLatticePairing hL hL')
  rw [← heq]
  change (prodPairing hL hL' (joinIrredProdEquiv L L' (.inr j')) : L × L') = _
  simp [prodPairing, meetIrredProdEquiv]

/-- Disjoint-union structure of the Galois graph of a product $L \times L'$ (used in Theorem 7.3):
$G_{L \times L'} \cong G_L \sqcup G_{L'}$. -/
theorem galoisGraph_prod_adj_iff {L : Type u} {L' : Type v} [Lattice L] [BoundedOrder L] [Finite L]
    [Lattice L'] [BoundedOrder L'] [Finite L'] [DecidableEq L]
    (hL : IsUniquelyPairedLattice L) (hL' : IsUniquelyPairedLattice L')
    (s₁ s₂ : JoinIrred L ⊕ JoinIrred L') :
    (galoisGraph (hL.prod hL')).Adj
      (joinIrredProdEquiv L L' s₁) (joinIrredProdEquiv L L' s₂) ↔
      match s₁, s₂ with
      | .inl j₁, .inl j₂ => (galoisGraph hL).Adj j₁ j₂
      | .inr j₁', .inr j₂' => (galoisGraph hL').Adj j₁' j₂'
      | .inl _, .inr _ => False
      | .inr _, .inl _ => False := by
  rcases s₁ with j₁ | j₁' <;> rcases s₂ with j₂ | j₂'
  · dsimp only
    rw [galoisGraph_adj, galoisGraph_adj, (joinIrredProdEquiv L L').injective.ne_iff]
    change ¬ ((j₁ : L), (⊥ : L')) ≤
        (uniquePairing (hL.prod hL')
          ⟨(j₂.1, ⊥), (prod_supIrred_iff _).mpr (Or.inl ⟨j₂.2, rfl⟩)⟩ : L × L') ∧
        Sum.inl j₁ ≠ Sum.inl j₂ ↔ _
    rw [uniquePairing_prod_inl hL hL' j₂]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun hle ↦ h1 ⟨hle, bot_le⟩, fun heq ↦ h2 (congrArg Sum.inl heq)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun hle ↦ h1 hle.1, fun heq ↦ h2 (Sum.inl.inj heq)⟩⟩
  · dsimp only
    rw [galoisGraph_adj]
    change ¬ ((j₁ : L), (⊥ : L')) ≤
        (uniquePairing (hL.prod hL')
          ⟨(⊥, j₂'.1), (prod_supIrred_iff _).mpr (Or.inr ⟨rfl, j₂'.2⟩)⟩ : L × L') ∧ _ ↔ False
    rw [uniquePairing_prod_inr hL hL' j₂']
    exact ⟨fun ⟨h1, _⟩ ↦ h1 ⟨le_top, bot_le⟩, False.elim⟩
  · dsimp only
    rw [galoisGraph_adj]
    change ¬ ((⊥ : L), (j₁' : L')) ≤
        (uniquePairing (hL.prod hL')
          ⟨(j₂.1, ⊥), (prod_supIrred_iff _).mpr (Or.inl ⟨j₂.2, rfl⟩)⟩ : L × L') ∧ _ ↔ False
    rw [uniquePairing_prod_inl hL hL' j₂]
    exact ⟨fun ⟨h1, _⟩ ↦ h1 ⟨bot_le, le_top⟩, False.elim⟩
  · dsimp only
    rw [galoisGraph_adj, galoisGraph_adj, (joinIrredProdEquiv L L').injective.ne_iff]
    change ¬ ((⊥ : L), (j₁' : L')) ≤
        (uniquePairing (hL.prod hL')
          ⟨(⊥, j₂'.1), (prod_supIrred_iff _).mpr (Or.inr ⟨rfl, j₂'.2⟩)⟩ : L × L') ∧
        Sum.inr j₁' ≠ Sum.inr j₂' ↔ _
    rw [uniquePairing_prod_inr hL hL' j₂']
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun hle ↦ h1 ⟨bot_le, hle⟩, fun heq ↦ h2 (congrArg Sum.inr heq)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun hle ↦ h1 hle.2, fun heq ↦ h2 (Sum.inr.inj heq)⟩⟩

private def prodIciLeftOrderIso {L : Type u} {L' : Type v} [Preorder L] [Preorder L'] [OrderBot L']
    (j₀ : L) : Set.Ici (j₀, (⊥ : L')) ≃o Set.Ici j₀ × L' where
  toFun x := (⟨x.1.1, x.2.1⟩, x.1.2)
  invFun y := ⟨(y.1.1, y.2), ⟨y.1.2, bot_le⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private def prodIicLeftOrderIso {L : Type u} {L' : Type v} [Preorder L] [Preorder L'] [OrderTop L']
    (m₀ : L) : Set.Iic (m₀, (⊤ : L')) ≃o Set.Iic m₀ × L' where
  toFun x := (⟨x.1.1, x.2.1⟩, x.1.2)
  invFun y := ⟨(y.1.1, y.2), ⟨y.1.2, le_top⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private def prodSubsingletonLeftOrderIso (L : Type u) (L' : Type v) [Preorder L] [OrderBot L]
    [Subsingleton L] [Preorder L'] : L' ≃o L × L' where
  toFun y := (⊥, y)
  invFun x := x.2
  left_inv _ := rfl
  right_inv x := Prod.ext (Subsingleton.elim _ x.1) rfl
  map_rel_iff' := ⟨fun h ↦ h.2, fun h ↦ ⟨bot_le, h⟩⟩

/-- Proposition 7.2 (`prop:product_compatibly`): the Cartesian product $L \times L'$ of two
compatibly dismantlable lattices is compatibly dismantlable. -/
theorem IsCompatiblyDismantlable.prod {L : Type u} {L' : Type v} [Lattice L] [BoundedOrder L]
    [Finite L] [Lattice L'] [BoundedOrder L'] [Finite L']
    (hL : IsCompatiblyDismantlable L) (hL' : IsCompatiblyDismantlable L') :
    IsCompatiblyDismantlable (L × L') := by
  induction hL with
  | subsingleton L =>
    exact isCompatiblyDismantlable_of_orderIso (prodSubsingletonLeftOrderIso L L') hL'
  | @dismantle L _ _ _ hL_UP j₀ m₀ hp hU_UP hD_UP hU hD hαi hαb hαp hβi hβb hβp ihU ihD =>
    classical
    let hd : IsDismantlingPair hL_UP j₀ m₀ := ⟨hp, hU, hD, hαi, hαb, hαp, hβi, hβb, hβp⟩
    let hL'_UP := hL'.isUniquelyPairedLattice
    let hProd_UP := hL_UP.prod hL'_UP
    have hp_prod : Order.IsPrimePair (j₀, (⊥ : L')) (m₀, (⊤ : L')) := fun ⟨x, y⟩ ↦ by
      rcases hp x with ⟨hx_m0, hj0_not⟩ | ⟨hx_not, hj0_x⟩
      · exact Or.inl ⟨⟨hx_m0, le_top⟩, fun h ↦ hj0_not h.1⟩
      · exact Or.inr ⟨fun h ↦ hx_not h.1, ⟨hj0_x, bot_le⟩⟩
    let eU := prodIciLeftOrderIso (L' := L') j₀
    let eD := prodIicLeftOrderIso (L' := L') m₀
    have hUpper_CD : IsCompatiblyDismantlable (Set.Ici (j₀, (⊥ : L'))) :=
      isCompatiblyDismantlable_of_orderIso eU.symm ihU
    have hLower_CD : IsCompatiblyDismantlable (Set.Iic (m₀, (⊤ : L'))) :=
      isCompatiblyDismantlable_of_orderIso eD.symm ihD
    -- Inverse pairing formulas on `L × L'`
    have hsymm_inl : ∀ m : MeetIrred L,
        ((uniquePairing hProd_UP).symm
          ⟨(m.1, ⊤), (prod_infIrred_iff _).mpr (Or.inl ⟨m.2, rfl⟩)⟩ : L × L') =
          (((uniquePairing hL_UP).symm m : L), ⊥) := by
      intro m
      set j := (uniquePairing hL_UP).symm m
      have hkj : uniquePairing hL_UP j = m := (uniquePairing hL_UP).apply_symm_apply m
      have h1 := uniquePairing_prod_inl hL_UP hL'_UP j
      have h2 : uniquePairing hProd_UP
          ⟨(j.1, ⊥), (prod_supIrred_iff _).mpr (Or.inl ⟨j.2, rfl⟩)⟩ =
          ⟨(m.1, ⊤), (prod_infIrred_iff _).mpr (Or.inl ⟨m.2, rfl⟩)⟩ := by
        apply Subtype.ext
        rw [h1, hkj]
      rw [← h2, Equiv.symm_apply_apply]
    have hsymm_inr : ∀ m' : MeetIrred L',
        ((uniquePairing hProd_UP).symm
          ⟨(⊤, m'.1), (prod_infIrred_iff _).mpr (Or.inr ⟨rfl, m'.2⟩)⟩ : L × L') =
          (⊥, ((uniquePairing hL'_UP).symm m' : L')) := by
      intro m'
      set j' := (uniquePairing hL'_UP).symm m'
      have hkj' : uniquePairing hL'_UP j' = m' := (uniquePairing hL'_UP).apply_symm_apply m'
      have h1 := uniquePairing_prod_inr hL_UP hL'_UP j'
      have h2 : uniquePairing hProd_UP
          ⟨(⊥, j'.1), (prod_supIrred_iff _).mpr (Or.inr ⟨rfl, j'.2⟩)⟩ =
          ⟨(⊤, m'.1), (prod_infIrred_iff _).mpr (Or.inr ⟨rfl, m'.2⟩)⟩ := by
        apply Subtype.ext
        rw [h1, hkj']
      rw [← h2, Equiv.symm_apply_apply]
    -- Verify `α` conditions on `L × L'`
    have hα_prod_irred : ∀ jP : JoinIrred (L × L'),
        (j₀, (⊥ : L')) ≤ (uniquePairing hProd_UP jP : L × L') →
        SupIrred (⟨(j₀, (⊥ : L')) ⊔ (jP : L × L'),
          Set.mem_Ici.mpr le_sup_left⟩ : Set.Ici (j₀, (⊥ : L'))) := by
      intro jP hjP
      obtain ⟨s, rfl⟩ := (joinIrredProdEquiv L L').surjective jP
      rcases s with j | j'
      · have hj : j₀ ≤ (uniquePairing hL_UP j : L) := by
          change (j₀, (⊥ : L')) ≤ (uniquePairing hProd_UP
            ⟨(j.1, ⊥), (prod_supIrred_iff _).mpr (Or.inl ⟨j.2, rfl⟩)⟩ : L × L') at hjP
          rw [uniquePairing_prod_inl hL_UP hL'_UP j] at hjP
          exact hjP.1
        let u_prod : JoinIrred (Set.Ici j₀ × L') :=
          ⟨(⟨j₀ ⊔ (j : L), Set.mem_Ici.mpr le_sup_left⟩, ⊥),
            (prod_supIrred_iff _).mpr (Or.inl ⟨hαi j hj, rfl⟩)⟩
        have hir := (joinIrredOrderIsoEquiv eU.symm u_prod).2
        have heq : (joinIrredOrderIsoEquiv eU.symm u_prod).1 =
            ⟨(j₀, (⊥ : L')) ⊔ (joinIrredProdEquiv L L' (.inl j) : L × L'),
              Set.mem_Ici.mpr le_sup_left⟩ := by
          apply Subtype.ext
          rw [coe_joinIrredOrderIsoEquiv]
          exact Prod.ext rfl (bot_sup_eq _).symm
        exact heq ▸ hir
      · let u_prod : JoinIrred (Set.Ici j₀ × L') :=
          ⟨(⊥, j'.1), (prod_supIrred_iff _).mpr (Or.inr ⟨rfl, j'.2⟩)⟩
        have hir := (joinIrredOrderIsoEquiv eU.symm u_prod).2
        have heq : (joinIrredOrderIsoEquiv eU.symm u_prod).1 =
            ⟨(j₀, (⊥ : L')) ⊔ (joinIrredProdEquiv L L' (.inr j') : L × L'),
              Set.mem_Ici.mpr le_sup_left⟩ := by
          apply Subtype.ext
          rw [coe_joinIrredOrderIsoEquiv]
          exact Prod.ext (sup_bot_eq _).symm (bot_sup_eq _).symm
        exact heq ▸ hir
    -- Domain equivalence for `α`
    let domα_prod : {j : JoinIrred L // j₀ ≤ (uniquePairing hL_UP j : L)} ⊕ JoinIrred L' ≃
        {jP : JoinIrred (L × L') // (j₀, (⊥ : L')) ≤ (uniquePairing hProd_UP jP : L × L')} :=
      { toFun := fun
          | .inl j => ⟨joinIrredProdEquiv L L' (.inl j.1), by
              change (j₀, (⊥ : L')) ≤ (uniquePairing hProd_UP
                ⟨(j.1.1, ⊥), (prod_supIrred_iff _).mpr (Or.inl ⟨j.1.2, rfl⟩)⟩ : L × L')
              rw [uniquePairing_prod_inl hL_UP hL'_UP j.1]
              exact ⟨j.2, bot_le⟩⟩
          | .inr j' => ⟨joinIrredProdEquiv L L' (.inr j'), by
              change (j₀, (⊥ : L')) ≤ (uniquePairing hProd_UP
                ⟨(⊥, j'.1), (prod_supIrred_iff _).mpr (Or.inr ⟨rfl, j'.2⟩)⟩ : L × L')
              rw [uniquePairing_prod_inr hL_UP hL'_UP j']
              exact ⟨le_top, bot_le⟩⟩
        invFun := fun jP ↦
          if hx : jP.1.1.1 = ⊥ then
            .inr ⟨jP.1.1.2, ((prod_supIrred_iff jP.1.1).mp jP.1.2).resolve_left
              (fun h ↦ h.1.ne_bot hx) |>.2⟩
          else
            let j : JoinIrred L := ⟨jP.1.1.1,
              ((prod_supIrred_iff jP.1.1).mp jP.1.2).resolve_right (fun h ↦ hx h.1) |>.1⟩
            .inl ⟨j, by
              have hb : jP.1.1.2 = ⊥ :=
                ((prod_supIrred_iff jP.1.1).mp jP.1.2).resolve_right (fun h ↦ hx h.1) |>.2
              have hjP_eq : jP.1 = ⟨(j.1, ⊥), (prod_supIrred_iff _).mpr (Or.inl ⟨j.2, rfl⟩)⟩ :=
                Subtype.ext (Prod.ext rfl hb)
              have h1 := jP.2
              rw [hjP_eq, uniquePairing_prod_inl hL_UP hL'_UP j] at h1
              exact h1.1⟩
        left_inv := fun
          | .inl j => by simp [joinIrredProdEquiv, j.1.2.ne_bot]
          | .inr j' => by simp [joinIrredProdEquiv]
        right_inv := fun jP ↦ by
          apply Subtype.ext
          rcases (prod_supIrred_iff jP.1.1).mp jP.1.2 with ⟨h1, h2⟩ | ⟨h1, _⟩
          · simp only [h1.ne_bot, ↓reduceDIte, joinIrredProdEquiv]
            exact Subtype.ext (Prod.ext rfl h2.symm)
          · simp only [h1, ↓reduceDIte, joinIrredProdEquiv]
            exact Subtype.ext (Prod.ext h1.symm rfl) }
    have hα_prod_bij : Function.Bijective
        (fun jP : {jP : JoinIrred (L × L') //
            (j₀, (⊥ : L')) ≤ (uniquePairing hProd_UP jP : L × L')} ↦
          (⟨⟨(j₀, (⊥ : L')) ⊔ (jP.1 : L × L'), Set.mem_Ici.mpr le_sup_left⟩,
            hα_prod_irred jP.1 jP.2⟩ : JoinIrred (Set.Ici (j₀, (⊥ : L'))))) := by
      let f_mid : {j : JoinIrred L // j₀ ≤ (uniquePairing hL_UP j : L)} ⊕ JoinIrred L' ≃
          JoinIrred (Set.Ici (j₀, (⊥ : L'))) :=
        (Equiv.sumCongr (dismantlingUpperAlphaEquiv hd) (Equiv.refl (JoinIrred L'))).trans
          ((joinIrredProdEquiv (Set.Ici j₀) L').trans (joinIrredOrderIsoEquiv eU.symm))
      suffices hcomp :
          (fun jP : {jP : JoinIrred (L × L') //
              (j₀, (⊥ : L')) ≤ (uniquePairing hProd_UP jP : L × L')} ↦
            (⟨⟨(j₀, (⊥ : L')) ⊔ (jP.1 : L × L'), Set.mem_Ici.mpr le_sup_left⟩,
              hα_prod_irred jP.1 jP.2⟩ : JoinIrred (Set.Ici (j₀, (⊥ : L'))))) ∘ domα_prod =
            f_mid by
        have hbij := f_mid.bijective
        rw [← hcomp] at hbij
        exact (Function.Bijective.of_comp_iff _ domα_prod.bijective).mp hbij
      funext s
      apply Subtype.ext; apply Subtype.ext
      rcases s with j | j'
      · simp [domα_prod, f_mid, joinIrredProdEquiv, eU, prodIciLeftOrderIso]
      · simp [domα_prod, f_mid, joinIrredProdEquiv, eU, prodIciLeftOrderIso]
    have hα_prod_pair : ∀ (jP : JoinIrred (L × L'))
        (hjP : (j₀, (⊥ : L')) ≤ (uniquePairing hProd_UP jP : L × L')),
        (((uniquePairing hUpper_CD.isUniquelyPairedLattice
          ⟨⟨(j₀, (⊥ : L')) ⊔ (jP : L × L'), Set.mem_Ici.mpr le_sup_left⟩,
            hα_prod_irred jP hjP⟩ :
            MeetIrred (Set.Ici (j₀, (⊥ : L')))) : Set.Ici (j₀, (⊥ : L'))) : L × L') =
          (uniquePairing hProd_UP jP : L × L') := by
      intro jP hjP
      have hU_sub : hUpper_CD.isUniquelyPairedLattice =
          isUniquelyPairedLattice_of_orderIso eU.symm (hU.isUniquelyPairedLattice.prod hL'_UP) :=
        Subsingleton.elim _ _
      rw [hU_sub]
      obtain ⟨s, rfl⟩ := (joinIrredProdEquiv L L').surjective jP
      rcases s with j | j'
      · have hj : j₀ ≤ (uniquePairing hL_UP j : L) := by
          change (j₀, (⊥ : L')) ≤ (uniquePairing hProd_UP
            ⟨(j.1, ⊥), (prod_supIrred_iff _).mpr (Or.inl ⟨j.2, rfl⟩)⟩ : L × L') at hjP
          rw [uniquePairing_prod_inl hL_UP hL'_UP j] at hjP
          exact hjP.1
        let jU_prod : JoinIrred (Set.Ici j₀ × L') :=
          ⟨(dismantlingUpperAlphaEquiv hd ⟨j, hj⟩, ⊥),
            (prod_supIrred_iff _).mpr (Or.inl ⟨(dismantlingUpperAlphaEquiv hd ⟨j, hj⟩).2, rfl⟩)⟩
        have heqJ : joinIrredOrderIsoEquiv eU.symm jU_prod =
            ⟨⟨(j₀, (⊥ : L')) ⊔ (joinIrredProdEquiv L L' (.inl j) : L × L'),
              Set.mem_Ici.mpr le_sup_left⟩, hα_prod_irred _ hjP⟩ := by
          apply Subtype.ext; apply Subtype.ext
          simp [jU_prod, joinIrredProdEquiv, eU, prodIciLeftOrderIso]
        rw [← heqJ]
        have h1 := congrArg Subtype.val
          (uniquePairing_orderIso_apply eU.symm (hU.isUniquelyPairedLattice.prod hL'_UP) jU_prod)
        rw [h1]
        have h2 := uniquePairing_prod_inl hU.isUniquelyPairedLattice hL'_UP
          (dismantlingUpperAlphaEquiv hd ⟨j, hj⟩)
        change (eU.symm (uniquePairing (hU.isUniquelyPairedLattice.prod hL'_UP) jU_prod :
            Set.Ici j₀ × L') : L × L') = _
        rw [h2]
        change ((((uniquePairing hU.isUniquelyPairedLattice
            (dismantlingUpperAlphaEquiv hd ⟨j, hj⟩) : MeetIrred (Set.Ici j₀)) : Set.Ici j₀) : L),
            (⊤ : L')) = _
        rw [hd.uniquePairing_upper_apply ⟨j, hj⟩]
        exact (uniquePairing_prod_inl hL_UP hL'_UP j).symm
      · let jU_prod : JoinIrred (Set.Ici j₀ × L') :=
          ⟨(⊥, j'.1), (prod_supIrred_iff _).mpr (Or.inr ⟨rfl, j'.2⟩)⟩
        have heqJ : joinIrredOrderIsoEquiv eU.symm jU_prod =
            ⟨⟨(j₀, (⊥ : L')) ⊔ (joinIrredProdEquiv L L' (.inr j') : L × L'),
              Set.mem_Ici.mpr le_sup_left⟩, hα_prod_irred _ hjP⟩ := by
          apply Subtype.ext; apply Subtype.ext
          simp [jU_prod, joinIrredProdEquiv, eU, prodIciLeftOrderIso]
        rw [← heqJ]
        have h1 := congrArg Subtype.val
          (uniquePairing_orderIso_apply eU.symm (hU.isUniquelyPairedLattice.prod hL'_UP) jU_prod)
        rw [h1]
        have h2 := uniquePairing_prod_inr hU.isUniquelyPairedLattice hL'_UP j'
        change (eU.symm (uniquePairing (hU.isUniquelyPairedLattice.prod hL'_UP) jU_prod :
            Set.Ici j₀ × L') : L × L') = _
        rw [h2]
        exact (uniquePairing_prod_inr hL_UP hL'_UP j').symm
    -- Verify `β` conditions on `L × L'`
    have hβ_prod_irred : ∀ mP : MeetIrred (L × L'),
        ((uniquePairing hProd_UP).symm mP : L × L') ≤ (m₀, (⊤ : L')) →
        InfIrred (⟨(m₀, (⊤ : L')) ⊓ (mP : L × L'),
          Set.mem_Iic.mpr inf_le_left⟩ : Set.Iic (m₀, (⊤ : L'))) := by
      intro mP hmP
      obtain ⟨s, rfl⟩ := (meetIrredProdEquiv L L').surjective mP
      rcases s with m | m'
      · have hm : ((uniquePairing hL_UP).symm m : L) ≤ m₀ := by
          change ((uniquePairing hProd_UP).symm
            ⟨(m.1, ⊤), (prod_infIrred_iff _).mpr (Or.inl ⟨m.2, rfl⟩)⟩ : L × L') ≤ _ at hmP
          rw [hsymm_inl] at hmP
          exact hmP.1
        let v_prod : MeetIrred (Set.Iic m₀ × L') :=
          ⟨(⟨m₀ ⊓ (m : L), Set.mem_Iic.mpr inf_le_left⟩, ⊤),
            (prod_infIrred_iff _).mpr (Or.inl ⟨hβi m hm, rfl⟩)⟩
        have hir := (meetIrredOrderIsoEquiv eD.symm v_prod).2
        have heq : (meetIrredOrderIsoEquiv eD.symm v_prod).1 =
            ⟨(m₀, (⊤ : L')) ⊓ (meetIrredProdEquiv L L' (.inl m) : L × L'),
              Set.mem_Iic.mpr inf_le_left⟩ := by
          apply Subtype.ext
          rw [coe_meetIrredOrderIsoEquiv]
          exact Prod.ext rfl (top_inf_eq _).symm
        exact heq ▸ hir
      · let v_prod : MeetIrred (Set.Iic m₀ × L') :=
          ⟨(⊤, m'.1), (prod_infIrred_iff _).mpr (Or.inr ⟨rfl, m'.2⟩)⟩
        have hir := (meetIrredOrderIsoEquiv eD.symm v_prod).2
        have heq : (meetIrredOrderIsoEquiv eD.symm v_prod).1 =
            ⟨(m₀, (⊤ : L')) ⊓ (meetIrredProdEquiv L L' (.inr m') : L × L'),
              Set.mem_Iic.mpr inf_le_left⟩ := by
          apply Subtype.ext
          rw [coe_meetIrredOrderIsoEquiv]
          exact Prod.ext (inf_top_eq _).symm (top_inf_eq _).symm
        exact heq ▸ hir
    let domβ_prod : {m : MeetIrred L // ((uniquePairing hL_UP).symm m : L) ≤ m₀} ⊕ MeetIrred L' ≃
        {mP : MeetIrred (L × L') //
          ((uniquePairing hProd_UP).symm mP : L × L') ≤ (m₀, (⊤ : L'))} :=
      { toFun := fun
          | .inl m => ⟨meetIrredProdEquiv L L' (.inl m.1), by
              change ((uniquePairing hProd_UP).symm
                ⟨(m.1.1, ⊤), (prod_infIrred_iff _).mpr (Or.inl ⟨m.1.2, rfl⟩)⟩ : L × L') ≤ _
              rw [hsymm_inl]
              exact ⟨m.2, le_top⟩⟩
          | .inr m' => ⟨meetIrredProdEquiv L L' (.inr m'), by
              change ((uniquePairing hProd_UP).symm
                ⟨(⊤, m'.1), (prod_infIrred_iff _).mpr (Or.inr ⟨rfl, m'.2⟩)⟩ : L × L') ≤ _
              rw [hsymm_inr]
              exact ⟨bot_le, le_top⟩⟩
        invFun := fun mP ↦
          if hx : mP.1.1.1 = ⊤ then
            .inr ⟨mP.1.1.2, ((prod_infIrred_iff mP.1.1).mp mP.1.2).resolve_left
              (fun h ↦ h.1.ne_top hx) |>.2⟩
          else
            let m : MeetIrred L := ⟨mP.1.1.1,
              ((prod_infIrred_iff mP.1.1).mp mP.1.2).resolve_right (fun h ↦ hx h.1) |>.1⟩
            .inl ⟨m, by
              have hb : mP.1.1.2 = ⊤ :=
                ((prod_infIrred_iff mP.1.1).mp mP.1.2).resolve_right (fun h ↦ hx h.1) |>.2
              have hmP_eq : mP.1 = ⟨(m.1, ⊤), (prod_infIrred_iff _).mpr (Or.inl ⟨m.2, rfl⟩)⟩ :=
                Subtype.ext (Prod.ext rfl hb)
              have h1 := mP.2
              rw [hmP_eq, hsymm_inl] at h1
              exact h1.1⟩
        left_inv := fun
          | .inl m => by simp [meetIrredProdEquiv, m.1.2.ne_top]
          | .inr m' => by simp [meetIrredProdEquiv]
        right_inv := fun mP ↦ by
          apply Subtype.ext
          rcases (prod_infIrred_iff mP.1.1).mp mP.1.2 with ⟨h1, h2⟩ | ⟨h1, _⟩
          · simp only [h1.ne_top, ↓reduceDIte, meetIrredProdEquiv]
            exact Subtype.ext (Prod.ext rfl h2.symm)
          · simp only [h1, ↓reduceDIte, meetIrredProdEquiv]
            exact Subtype.ext (Prod.ext h1.symm rfl) }
    have hβ_prod_bij : Function.Bijective
        (fun mP : {mP : MeetIrred (L × L') //
            ((uniquePairing hProd_UP).symm mP : L × L') ≤ (m₀, (⊤ : L'))} ↦
          (⟨⟨(m₀, (⊤ : L')) ⊓ (mP.1 : L × L'), Set.mem_Iic.mpr inf_le_left⟩,
            hβ_prod_irred mP.1 mP.2⟩ : MeetIrred (Set.Iic (m₀, (⊤ : L'))))) := by
      let f_mid : {m : MeetIrred L // ((uniquePairing hL_UP).symm m : L) ≤ m₀} ⊕ MeetIrred L' ≃
          MeetIrred (Set.Iic (m₀, (⊤ : L'))) :=
        (Equiv.sumCongr (dismantlingLowerBetaEquiv hd) (Equiv.refl (MeetIrred L'))).trans
          ((meetIrredProdEquiv (Set.Iic m₀) L').trans (meetIrredOrderIsoEquiv eD.symm))
      suffices hcomp :
          (fun mP : {mP : MeetIrred (L × L') //
              ((uniquePairing hProd_UP).symm mP : L × L') ≤ (m₀, (⊤ : L'))} ↦
            (⟨⟨(m₀, (⊤ : L')) ⊓ (mP.1 : L × L'), Set.mem_Iic.mpr inf_le_left⟩,
              hβ_prod_irred mP.1 mP.2⟩ : MeetIrred (Set.Iic (m₀, (⊤ : L'))))) ∘ domβ_prod =
            f_mid by
        have hbij := f_mid.bijective
        rw [← hcomp] at hbij
        exact (Function.Bijective.of_comp_iff _ domβ_prod.bijective).mp hbij
      funext s
      apply Subtype.ext; apply Subtype.ext
      rcases s with m | m'
      · simp [domβ_prod, f_mid, meetIrredProdEquiv, eD, prodIicLeftOrderIso]
      · simp [domβ_prod, f_mid, meetIrredProdEquiv, eD, prodIicLeftOrderIso]
    have hβ_prod_pair : ∀ (mP : MeetIrred (L × L'))
        (hmP : ((uniquePairing hProd_UP).symm mP : L × L') ≤ (m₀, (⊤ : L'))),
        ((((uniquePairing hLower_CD.isUniquelyPairedLattice).symm
          ⟨⟨(m₀, (⊤ : L')) ⊓ (mP : L × L'), Set.mem_Iic.mpr inf_le_left⟩,
            hβ_prod_irred mP hmP⟩ :
            JoinIrred (Set.Iic (m₀, (⊤ : L')))) : Set.Iic (m₀, (⊤ : L'))) : L × L') =
          ((uniquePairing hProd_UP).symm mP : L × L') := by
      intro mP hmP
      have hD_sub : hLower_CD.isUniquelyPairedLattice =
          isUniquelyPairedLattice_of_orderIso eD.symm (hD.isUniquelyPairedLattice.prod hL'_UP) :=
        Subsingleton.elim _ _
      obtain ⟨s, rfl⟩ := (meetIrredProdEquiv L L').surjective mP
      rcases s with m | m'
      · have hm : ((uniquePairing hL_UP).symm m : L) ≤ m₀ := by
          change ((uniquePairing hProd_UP).symm
            ⟨(m.1, ⊤), (prod_infIrred_iff _).mpr (Or.inl ⟨m.2, rfl⟩)⟩ : L × L') ≤ _ at hmP
          rw [hsymm_inl] at hmP
          exact hmP.1
        set jD := (uniquePairing hD.isUniquelyPairedLattice).symm
          ⟨⟨m₀ ⊓ (m : L), Set.mem_Iic.mpr inf_le_left⟩, hβi m hm⟩
        let jD_prod : JoinIrred (Set.Iic m₀ × L') :=
          ⟨(jD.1, ⊥), (prod_supIrred_iff _).mpr (Or.inl ⟨jD.2, rfl⟩)⟩
        have h_app : uniquePairing hLower_CD.isUniquelyPairedLattice
            (joinIrredOrderIsoEquiv eD.symm jD_prod) =
            ⟨⟨(m₀, (⊤ : L')) ⊓ (meetIrredProdEquiv L L' (.inl m) : L × L'),
              Set.mem_Iic.mpr inf_le_left⟩, hβ_prod_irred _ hmP⟩ := by
          apply Subtype.ext; apply Subtype.ext
          rw [hD_sub]
          have h1 := congrArg Subtype.val
            (uniquePairing_orderIso_apply eD.symm (hD.isUniquelyPairedLattice.prod hL'_UP) jD_prod)
          rw [h1]
          have h2 := uniquePairing_prod_inl hD.isUniquelyPairedLattice hL'_UP jD
          change (eD.symm (uniquePairing (hD.isUniquelyPairedLattice.prod hL'_UP) jD_prod :
              Set.Iic m₀ × L') : L × L') = _
          rw [h2]
          have hjD : uniquePairing hD.isUniquelyPairedLattice jD =
              ⟨⟨m₀ ⊓ (m : L), Set.mem_Iic.mpr inf_le_left⟩, hβi m hm⟩ :=
            (uniquePairing hD.isUniquelyPairedLattice).apply_symm_apply _
          rw [hjD]
          simp [meetIrredProdEquiv, eD, prodIicLeftOrderIso]
        rw [← h_app, Equiv.symm_apply_apply, coe_joinIrredOrderIsoEquiv]
        change ((((jD : Set.Iic m₀) : L)), (⊥ : L')) = _
        have hjD_val : (((jD : Set.Iic m₀) : L)) = ((uniquePairing hL_UP).symm m : L) := by
          simpa [jD] using hβp m hm
        rw [hjD_val]
        exact (hsymm_inl m).symm
      · set j' := (uniquePairing hL'_UP).symm m'
        let jD_prod : JoinIrred (Set.Iic m₀ × L') :=
          ⟨(⊥, j'.1), (prod_supIrred_iff _).mpr (Or.inr ⟨rfl, j'.2⟩)⟩
        have h_app : uniquePairing hLower_CD.isUniquelyPairedLattice
            (joinIrredOrderIsoEquiv eD.symm jD_prod) =
            ⟨⟨(m₀, (⊤ : L')) ⊓ (meetIrredProdEquiv L L' (.inr m') : L × L'),
              Set.mem_Iic.mpr inf_le_left⟩, hβ_prod_irred _ hmP⟩ := by
          apply Subtype.ext; apply Subtype.ext
          rw [hD_sub]
          have h1 := congrArg Subtype.val
            (uniquePairing_orderIso_apply eD.symm (hD.isUniquelyPairedLattice.prod hL'_UP) jD_prod)
          rw [h1]
          have h2 := uniquePairing_prod_inr hD.isUniquelyPairedLattice hL'_UP j'
          change (eD.symm (uniquePairing (hD.isUniquelyPairedLattice.prod hL'_UP) jD_prod :
              Set.Iic m₀ × L') : L × L') = _
          rw [h2]
          have hj' : uniquePairing hL'_UP j' = m' := (uniquePairing hL'_UP).apply_symm_apply m'
          rw [hj']
          simp [meetIrredProdEquiv, eD, prodIicLeftOrderIso]
        rw [← h_app, Equiv.symm_apply_apply, coe_joinIrredOrderIsoEquiv]
        change ((⊥ : L), (j' : L')) = _
        exact (hsymm_inr m').symm
    exact .dismantle hProd_UP hp_prod hUpper_CD.isUniquelyPairedLattice
      hLower_CD.isUniquelyPairedLattice hUpper_CD hLower_CD
      hα_prod_irred hα_prod_bij hα_prod_pair hβ_prod_irred hβ_prod_bij hβ_prod_pair

private lemma prod_covBy_iff {L : Type u} {L' : Type v} [Lattice L] [Lattice L']
    {x y : L × L'} :
    x ⋖ y ↔ (x.1 ⋖ y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ x.2 ⋖ y.2) := by
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  constructor
  · intro hxy
    have hle1 : x₁ ≤ y₁ := hxy.le.1
    have hle2 : x₂ ≤ y₂ := hxy.le.2
    rcases eq_or_lt_of_le hle1 with rfl | hlt1
    · rcases eq_or_lt_of_le hle2 with rfl | hlt2
      · exact False.elim (hxy.lt.ne rfl)
      · refine Or.inr ⟨rfl, ⟨hlt2, fun c hc1 hc2 ↦ ?_⟩⟩
        exact hxy.2 (c := (x₁, c))
          (Prod.lt_iff.mpr (Or.inr ⟨le_rfl, hc1⟩))
          (Prod.lt_iff.mpr (Or.inr ⟨le_rfl, hc2⟩))
    · rcases eq_or_lt_of_le hle2 with rfl | hlt2
      · refine Or.inl ⟨⟨hlt1, fun c hc1 hc2 ↦ ?_⟩, rfl⟩
        exact hxy.2 (c := (c, x₂))
          (Prod.lt_iff.mpr (Or.inl ⟨hc1, le_rfl⟩))
          (Prod.lt_iff.mpr (Or.inl ⟨hc2, le_rfl⟩))
      · exfalso
        exact hxy.2 (c := (y₁, x₂))
          (Prod.lt_iff.mpr (Or.inl ⟨hlt1, le_rfl⟩))
          (Prod.lt_iff.mpr (Or.inr ⟨le_rfl, hlt2⟩))
  · rintro (⟨h1, rfl⟩ | ⟨rfl, h2⟩)
    · refine ⟨Prod.lt_iff.mpr (Or.inl ⟨h1.lt, le_rfl⟩), fun ⟨c₁, c₂⟩ hc1 hc2 ↦ ?_⟩
      have hc₂_eq : c₂ = x₂ := le_antisymm hc2.le.2 hc1.le.2
      subst hc₂_eq
      have hlt1 : x₁ < c₁ := lt_of_le_of_ne hc1.le.1 fun heq ↦ hc1.ne (Prod.ext heq rfl)
      have hlt2 : c₁ < y₁ := lt_of_le_of_ne hc2.le.1 fun heq ↦ hc2.ne (Prod.ext heq rfl)
      exact h1.2 hlt1 hlt2
    · refine ⟨Prod.lt_iff.mpr (Or.inr ⟨le_rfl, h2.lt⟩), fun ⟨c₁, c₂⟩ hc1 hc2 ↦ ?_⟩
      have hc₁_eq : c₁ = x₁ := le_antisymm hc2.le.1 hc1.le.1
      subst hc₁_eq
      have hlt1 : x₂ < c₂ := lt_of_le_of_ne hc1.le.2 fun heq ↦ hc1.ne (Prod.ext rfl heq)
      have hlt2 : c₂ < y₂ := lt_of_le_of_ne hc2.le.2 fun heq ↦ hc2.ne (Prod.ext rfl heq)
      exact h2.2 hlt1 hlt2

/-- Theorem 7.3 (`thm:product_semidistrim`): the Cartesian product $L \times L'$ of two semidistrim
lattices is semidistrim. -/
theorem IsSemidistrimLattice.prod {L : Type u} {L' : Type v} [Lattice L] [BoundedOrder L]
    [Finite L] [Lattice L'] [BoundedOrder L'] [Finite L']
    (hL : IsSemidistrimLattice L) (hL' : IsSemidistrimLattice L') :
    IsSemidistrimLattice (L × L') := by
  classical
  let hCD_prod := hL.isCompatiblyDismantlable.prod hL'.isCompatiblyDismantlable
  have hUP_eq : hCD_prod.isUniquelyPairedLattice =
      hL.isUniquelyPairedLattice.prod hL'.isUniquelyPairedLattice :=
    Subsingleton.elim _ _
  let eJ := joinIrredProdEquiv L L'
  have hD_prod : ∀ y : L × L', ∀ s : JoinIrred L ⊕ JoinIrred L',
      eJ s ∈ downLabels hCD_prod.isOverlappingLattice y ↔
        match s with
        | .inl j => j ∈ downLabels hL.isOverlappingLattice y.1
        | .inr j' => j' ∈ downLabels hL'.isOverlappingLattice y.2 := by
    intro ⟨y₁, y₂⟩ s
    rcases s with j | j'
    · have hpair : (uniquePairing hCD_prod.isUniquelyPairedLattice (eJ (.inl j)) : L × L') =
          ((uniquePairing hL.isUniquelyPairedLattice j : L), ⊤) := by
        rw [hUP_eq]
        exact uniquePairing_prod_inl hL.isUniquelyPairedLattice hL'.isUniquelyPairedLattice j
      simp only [mem_downLabels_iff, hpair]
      constructor
      · rintro ⟨⟨x₁, x₂⟩, hcov, hxm, hjy⟩
        rcases prod_covBy_iff.mp hcov with ⟨hc1, rfl⟩ | ⟨rfl, _⟩
        · exact ⟨x₁, hc1, hxm.1, hjy.1⟩
        · exfalso
          exact (uniquePairing_isLatticePairing hL.isUniquelyPairedLattice).not_le j
            (hjy.1.trans hxm.1)
      · rintro ⟨x₁, hc1, hxm, hjy⟩
        exact ⟨(x₁, y₂), prod_covBy_iff.mpr (Or.inl ⟨hc1, rfl⟩), ⟨hxm, le_top⟩, ⟨hjy, bot_le⟩⟩
    · have hpair : (uniquePairing hCD_prod.isUniquelyPairedLattice (eJ (.inr j')) : L × L') =
          (⊤, (uniquePairing hL'.isUniquelyPairedLattice j' : L')) := by
        rw [hUP_eq]
        exact uniquePairing_prod_inr hL.isUniquelyPairedLattice hL'.isUniquelyPairedLattice j'
      simp only [mem_downLabels_iff, hpair]
      constructor
      · rintro ⟨⟨x₁, x₂⟩, hcov, hxm, hjy⟩
        rcases prod_covBy_iff.mp hcov with ⟨_, rfl⟩ | ⟨rfl, hc2⟩
        · exfalso
          exact (uniquePairing_isLatticePairing hL'.isUniquelyPairedLattice).not_le j'
            (hjy.2.trans hxm.2)
        · exact ⟨x₂, hc2, hxm.2, hjy.2⟩
      · rintro ⟨x₂, hc2, hxm, hjy⟩
        exact ⟨(y₁, x₂), prod_covBy_iff.mpr (Or.inr ⟨rfl, hc2⟩), ⟨le_top, hxm⟩, ⟨bot_le, hjy⟩⟩
  have hU_prod : ∀ x : L × L', ∀ s : JoinIrred L ⊕ JoinIrred L',
      eJ s ∈ upLabels hCD_prod.isOverlappingLattice x ↔
        match s with
        | .inl j => j ∈ upLabels hL.isOverlappingLattice x.1
        | .inr j' => j' ∈ upLabels hL'.isOverlappingLattice x.2 := by
    intro ⟨x₁, x₂⟩ s
    rcases s with j | j'
    · have hpair : (uniquePairing hCD_prod.isUniquelyPairedLattice (eJ (.inl j)) : L × L') =
          ((uniquePairing hL.isUniquelyPairedLattice j : L), ⊤) := by
        rw [hUP_eq]
        exact uniquePairing_prod_inl hL.isUniquelyPairedLattice hL'.isUniquelyPairedLattice j
      simp only [mem_upLabels_iff, hpair]
      constructor
      · rintro ⟨⟨y₁, y₂⟩, hcov, hxm, hjy⟩
        rcases prod_covBy_iff.mp hcov with ⟨hc1, rfl⟩ | ⟨rfl, _⟩
        · exact ⟨y₁, hc1, hxm.1, hjy.1⟩
        · exfalso
          exact (uniquePairing_isLatticePairing hL.isUniquelyPairedLattice).not_le j
            (hjy.1.trans hxm.1)
      · rintro ⟨y₁, hc1, hxm, hjy⟩
        exact ⟨(y₁, x₂), prod_covBy_iff.mpr (Or.inl ⟨hc1, rfl⟩), ⟨hxm, le_top⟩, ⟨hjy, bot_le⟩⟩
    · have hpair : (uniquePairing hCD_prod.isUniquelyPairedLattice (eJ (.inr j')) : L × L') =
          (⊤, (uniquePairing hL'.isUniquelyPairedLattice j' : L')) := by
        rw [hUP_eq]
        exact uniquePairing_prod_inr hL.isUniquelyPairedLattice hL'.isUniquelyPairedLattice j'
      simp only [mem_upLabels_iff, hpair]
      constructor
      · rintro ⟨⟨y₁, y₂⟩, hcov, hxm, hjy⟩
        rcases prod_covBy_iff.mp hcov with ⟨_, rfl⟩ | ⟨rfl, hc2⟩
        · exfalso
          exact (uniquePairing_isLatticePairing hL'.isUniquelyPairedLattice).not_le j'
            (hjy.2.trans hxm.2)
        · exact ⟨y₂, hc2, hxm.2, hjy.2⟩
      · rintro ⟨y₂, hc2, hxm, hjy⟩
        exact ⟨(x₁, y₂), prod_covBy_iff.mpr (Or.inr ⟨rfl, hc2⟩), ⟨le_top, hxm⟩, ⟨bot_le, hjy⟩⟩
  rw [isSemidistrimLattice_def]
  refine ⟨hCD_prod, fun y ↦ ⟨?_, ?_⟩⟩
  · intro u₁ hu₁ u₂ hu₂ hne hadj
    obtain ⟨s₁, rfl⟩ := eJ.surjective u₁
    obtain ⟨s₂, rfl⟩ := eJ.surjective u₂
    dsimp only [eJ] at hadj
    rw [hUP_eq, galoisSimpleGraph_adj,
      galoisGraph_prod_adj_iff hL.isUniquelyPairedLattice hL'.isUniquelyPairedLattice,
      galoisGraph_prod_adj_iff hL.isUniquelyPairedLattice hL'.isUniquelyPairedLattice] at hadj
    rcases s₁ with j₁ | j₁' <;> rcases s₂ with j₂ | j₂'
    · dsimp only at hadj
      have hm₁ := (hD_prod y (.inl j₁)).mp hu₁
      have hm₂ := (hD_prod y (.inl j₂)).mp hu₂
      have hne' : j₁ ≠ j₂ := fun h ↦ hne (congrArg (fun a ↦ eJ (.inl a)) h)
      exact hL.downLabels_isIndepSet y.1 hm₁ hm₂ hne'
        ((galoisSimpleGraph_adj hL.isUniquelyPairedLattice j₁ j₂).mpr hadj)
    · exact hadj.elim id id
    · exact hadj.elim id id
    · dsimp only at hadj
      have hm₁ := (hD_prod y (.inr j₁')).mp hu₁
      have hm₂ := (hD_prod y (.inr j₂')).mp hu₂
      have hne' : j₁' ≠ j₂' := fun h ↦ hne (congrArg (fun a ↦ eJ (.inr a)) h)
      exact hL'.downLabels_isIndepSet y.2 hm₁ hm₂ hne'
        ((galoisSimpleGraph_adj hL'.isUniquelyPairedLattice j₁' j₂').mpr hadj)
  · intro u₁ hu₁ u₂ hu₂ hne hadj
    obtain ⟨s₁, rfl⟩ := eJ.surjective u₁
    obtain ⟨s₂, rfl⟩ := eJ.surjective u₂
    dsimp only [eJ] at hadj
    rw [hUP_eq, galoisSimpleGraph_adj,
      galoisGraph_prod_adj_iff hL.isUniquelyPairedLattice hL'.isUniquelyPairedLattice,
      galoisGraph_prod_adj_iff hL.isUniquelyPairedLattice hL'.isUniquelyPairedLattice] at hadj
    rcases s₁ with j₁ | j₁' <;> rcases s₂ with j₂ | j₂'
    · dsimp only at hadj
      have hm₁ := (hU_prod y (.inl j₁)).mp hu₁
      have hm₂ := (hU_prod y (.inl j₂)).mp hu₂
      have hne' : j₁ ≠ j₂ := fun h ↦ hne (congrArg (fun a ↦ eJ (.inl a)) h)
      exact hL.upLabels_isIndepSet y.1 hm₁ hm₂ hne'
        ((galoisSimpleGraph_adj hL.isUniquelyPairedLattice j₁ j₂).mpr hadj)
    · exact hadj.elim id id
    · exact hadj.elim id id
    · dsimp only at hadj
      have hm₁ := (hU_prod y (.inr j₁')).mp hu₁
      have hm₂ := (hU_prod y (.inr j₂')).mp hu₂
      have hne' : j₁' ≠ j₂' := fun h ↦ hne (congrArg (fun a ↦ eJ (.inr a)) h)
      exact hL'.upLabels_isIndepSet y.2 hm₁ hm₂ hne'
        ((galoisSimpleGraph_adj hL'.isUniquelyPairedLattice j₁' j₂').mpr hadj)

end Products

end Papers.arxiv_2111_08122

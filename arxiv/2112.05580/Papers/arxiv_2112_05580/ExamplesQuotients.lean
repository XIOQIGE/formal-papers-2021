module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "Tolerances on
   posets", arXiv:2112.05580, https://arxiv.org/abs/2112.05580. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Fin.Basic
public import Mathlib.SetTheory.Cardinal.Basic
public import Papers.arxiv_2112_05580.Defs
public import Papers.arxiv_2112_05580.ExamplesBasic
public import Papers.arxiv_2112_05580.QuotientIsomorphism
public import Papers.arxiv_2112_05580.QuotientPoset

/-!
# Concrete Quotient Posets, Non-Congruence Quotient Lattices, and Iterated Quotients

This module formalizes concrete quotient poset computations, a non-congruence lattice quotient
witness, an iterated quotient order isomorphism example, and the congruence counterexample to the
Isomorphism Theorem for tolerances on posets from Ivan Chajda and Helmut Länger, *Tolerances on
posets* (`arXiv:2112.05580`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_05580.blocks_fig1Tol1_eq`, `fig1QuotientTol1OrderIsoFin2`,
  `fig1Ex9Tol2`, `fig1Ex9Tol2_mem_con`, `fig1Ex9Tol2_mem_tol`, `blocks_fig1Ex9Tol2_eq`,
  `fig1QuotientEx9Tol2OrderIsoFin3`: two-element and three-element chain quotient posets of
  `Fig1Poset`.
- `Papers.arxiv_2112_05580.fin3ChainTol`, `fin3ChainTol_mem_tol`, `fin3ChainTol_notMem_con`,
  `isNontrivialTolerance_fin3ChainTol`, `fin3QuotientLatticeOrderIsoFin2`: a genuine non-congruence
  lattice tolerance on the three-element chain `Fin 3` whose Czédli quotient lattice is order
  isomorphic to `Fin 2`.
- `Papers.arxiv_2112_05580.fig2Ex16S`, `fig2Ex16S_mem_con`, `blocks_fig2Ex16S_eq`,
  `blocks_fig2Tol3_eq`, `tolLe_fig2Ex16S_fig2Tol3`, `fig2Ex16B1`–`fig2Ex16B3`,
  `fig2Ex16C1`–`fig2Ex16C2`, `quotientRel_fig2Ex16_eq`, `posetToleranceConds_fig2Ex16_quotientRel`,
  `fig2Ex16_quotientRel_mem_tol`, `fig2Ex16D1`–`fig2Ex16D2`, `fig2Ex16IteratedOrderIso`,
  `card_fig2Ex16_iteratedQuotient_eq`: concrete witness on `Fig2Poset` where
  $(\mathbf{P}/S)/(T/S) \cong \mathbf{P}/T$ and $|(P/S)/(T/S)| = |P/T|$.
- `Papers.arxiv_2112_05580.fig1Ex18S`, `fig1Ex18S_mem_con`, `blocks_fig1Ex18S_eq`,
  `tolLe_fig1Ex18S_fig1Ex9Tol2`, `fig1Ex18B1`–`fig1Ex18B4`, `fig1Ex18QuotientSOrderIsoFig5`,
  `quotientRel_fig1Ex18_eq`, `fig1Ex18_quotientRel_mem_tol`, `fig1Ex18D1`–`fig1Ex18D3`,
  `fig1Ex18C1`–`fig1Ex18C3`, `not_monotone_iteratedQuotientEquivQuotient_symm_fig1Ex18`,
  `not_exists_bijective_orderHom_fig1Ex18`, `isEmpty_orderIso_fig1Ex18`: congruences $S \leq T$ on
  `Fig1Poset` with $T/S \in \mathrm{Tol}(\mathbf{P}/S)$ for which no bijective order-preserving
  mapping from $\mathbf{P}/T$ onto $(\mathbf{P}/S)/(T/S)$ exists.

## Source correspondence

- Example 9 (lines 283–319, Figure 3): `blocks_fig1Tol1_eq`, `fig1Ex9B1`, `fig1Ex9B2`,
  `fig1Ex9B1_lt_fig1Ex9B2`, `fig1QuotientTol1OrderIsoFin2`, `fig1Ex9Tol2`, `fig1Ex9Tol2_mem_con`,
  `fig1Ex9Tol2_mem_tol`, `blocks_fig1Ex9Tol2_eq`, `fig1QuotientEx9Tol2OrderIsoFin3`.
- Theorem 6 & Theorem 7 non-congruence lattice witness (lines 239–268): `fin3ChainTol`,
  `fin3ChainTol_mem_tol`, `fin3ChainTol_notMem_con`, `isNontrivialTolerance_fin3ChainTol`,
  `blocks_fin3ChainTol_eq`, `fin3LatticeB1`, `fin3LatticeB2`, `fin3QuotientLatticeOrderIsoFin2`.
- Example 16 (lines 518–577, 590, Figures 7–8): `fig2Ex16S`, `fig2Ex16S_mem_con`,
  `fig2Ex16S_mem_tol`, `blocks_fig2Ex16S_eq`, `blocks_fig2Tol3_eq`, `tolLe_fig2Ex16S_fig2Tol3`,
  `fig2Ex16B1`–`fig2Ex16B3`, `fig2Ex16C1`–`fig2Ex16C2`, `quotientRel_fig2Ex16_eq`,
  `posetToleranceConds_fig2Ex16_quotientRel`, `fig2Ex16_quotientRel_mem_tol`,
  `fig2Ex16D1`–`fig2Ex16D2`, `iteratedQuotientOrderHom_fig2Ex16_D1`,
  `iteratedQuotientOrderHom_fig2Ex16_D2`, `fig2Ex16IteratedOrderIso`,
  `card_fig2Ex16_iteratedQuotient_eq`.
- Example 18 (lines 594–663, Figures 9–10): `fig1Ex18S`, `fig1Ex18S_mem_con`,
  `fig1Ex18S_mem_tol`, `blocks_fig1Ex18S_eq`, `tolLe_fig1Ex18S_fig1Ex9Tol2`,
  `fig1Ex18B1`–`fig1Ex18B4`, `fig1Ex18QuotientSOrderIsoFig5`, `quotientRel_fig1Ex18_eq`,
  `posetToleranceConds_fig1Ex18_quotientRel`, `fig1Ex18_quotientRel_mem_tol`,
  `fig1Ex18D1`–`fig1Ex18D3`, `fig1Ex18C1`–`fig1Ex18C3`, `iteratedQuotientOrderHom_fig1Ex18_D1`,
  `iteratedQuotientOrderHom_fig1Ex18_D2`, `iteratedQuotientOrderHom_fig1Ex18_D3`,
  `fig1Ex18C1_le_fig1Ex18C2`, `not_monotone_iteratedQuotientEquivQuotient_symm_fig1Ex18`,
  `not_exists_bijective_orderHom_fig1Ex18`, `isEmpty_orderIso_fig1Ex18`.

## Formalization Notes

None in the scope of this module.
-/

public section

namespace Papers.arxiv_2112_05580

/-! ### Private Partition, Block, Quotient, and Order-Isomorphism Helpers -/

section PrivateHelpers
private instance instNonemptyFig1Poset : Nonempty Fig1Poset := ⟨.zero⟩
private instance instNonemptyFig2Poset : Nonempty Fig2Poset := ⟨.zero⟩
private lemma forall_fin2 (P : Fin 2 → Prop) (h0 : P 0) (h1 : P 1) : ∀ i, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1
private lemma forall_fin3 (P : Fin 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2
private lemma prod_subset_blockSq_union_iff {α : Type*} {B₁ B₂ C : Set α} :
    C ×ˢ C ⊆ blockSq B₁ ∪ blockSq B₂ ↔ C ⊆ B₁ ∨ C ⊆ B₂ := by
  refine ⟨fun hC ↦ or_iff_not_imp_left.mpr fun hnot₁ u huC ↦ ?_, ?_⟩
  · obtain ⟨v, hvC, hvB₁⟩ := Set.not_subset.mp hnot₁
    have huv : (u, v) ∈ blockSq B₁ ∪ blockSq B₂ := hC (Set.mk_mem_prod huC hvC)
    rw [Set.mem_union, mem_blockSq_iff, mem_blockSq_iff] at huv
    exact (huv.resolve_left fun h₁ ↦ hvB₁ h₁.2).1
  · rintro (h₁ | h₂) ⟨x, y⟩ ⟨hx, hy⟩
    exacts [Or.inl (mem_blockSq_iff.mpr ⟨h₁ hx, h₁ hy⟩),
      Or.inr (mem_blockSq_iff.mpr ⟨h₂ hx, h₂ hy⟩)]
private lemma isBlock_left_of_blockSq_union {α : Type*} {T : Set (α × α)} {B₁ B₂ : Set α}
    (hT : T = blockSq B₁ ∪ blockSq B₂) (hnot₁₂ : ¬ B₁ ⊆ B₂) : isBlock T B₁ := by
  rw [hT, isBlock_iff]
  refine ⟨prod_subset_blockSq_union_iff.mpr (Or.inl Set.Subset.rfl), fun C hC hsub ↦ ?_⟩
  rcases prod_subset_blockSq_union_iff.mp hC with hCB₁ | hCB₂
  exacts [Set.Subset.antisymm hCB₁ hsub, absurd (hsub.trans hCB₂) hnot₁₂]
private lemma isBlock_right_of_blockSq_union {α : Type*} {T : Set (α × α)} {B₁ B₂ : Set α}
    (hT : T = blockSq B₁ ∪ blockSq B₂) (hnot₂₁ : ¬ B₂ ⊆ B₁) : isBlock T B₂ :=
  isBlock_left_of_blockSq_union (hT.trans (Set.union_comm _ _)) hnot₂₁
private lemma blocks_blockSq_union_eq_pair {α : Type*} {T : Set (α × α)} {B₁ B₂ : Set α}
    (hT : T = blockSq B₁ ∪ blockSq B₂) (hnot₁₂ : ¬ B₁ ⊆ B₂) (hnot₂₁ : ¬ B₂ ⊆ B₁) :
    blocks α T = {B₁, B₂} := by
  have hB₁ : isBlock T B₁ := isBlock_left_of_blockSq_union hT hnot₁₂
  have hB₂ : isBlock T B₂ := isBlock_right_of_blockSq_union hT hnot₂₁
  ext C; simp only [mem_blocks_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hC ↦ ?_, fun h ↦ h.elim (· ▸ hB₁) (· ▸ hB₂)⟩
  rcases prod_subset_blockSq_union_iff.mp (hT ▸ isBlock_prod_subset hC) with hCB₁ | hCB₂
  exacts [Or.inl (eq_of_isBlock_of_subset hC (isBlock_prod_subset hB₁) hCB₁).symm,
    Or.inr (eq_of_isBlock_of_subset hC (isBlock_prod_subset hB₂) hCB₂).symm]
private lemma isRelEquiv_of_kernel {P ι : Type*} {T : Set (P × P)} {f : P → ι}
    (hT : ∀ x y : P, (x, y) ∈ T ↔ f x = f y) :
    isRelRefl T ∧ isRelSymm T ∧ isRelTrans T :=
  ⟨isRelRefl_def.mpr fun x ↦ (hT x x).mpr rfl,
    isRelSymm_def.mpr fun x y h ↦ (hT y x).mpr ((hT x y).mp h).symm,
    isRelTrans_def.mpr fun x y z h₁ h₂ ↦
      (hT x z).mpr (((hT x y).mp h₁).trans ((hT y z).mp h₂))⟩
private lemma isBlock_fiber_of_kernel {P ι : Type*} {T : Set (P × P)} {f : P → ι}
    (hT : ∀ x y : P, (x, y) ∈ T ↔ f x = f y) (x : P) {B : Set P}
    (hB : B = {y : P | f y = f x}) : isBlock T B := by
  obtain ⟨hRefl, hSymm, hTrans⟩ := isRelEquiv_of_kernel hT
  have heq : B = {y : P | (x, y) ∈ T} := by
    rw [hB]; ext y; simp only [Set.mem_ofPred_eq, hT, eq_comm]
  exact heq ▸ mem_blocks_iff.mp (equivClass_mem_blocks hRefl hSymm hTrans x)
private lemma blocks_eq_range_of_kernel {P ι : Type*} [Nonempty P] {T : Set (P × P)} {f : P → ι}
    (hT : ∀ x y : P, (x, y) ∈ T ↔ f x = f y) (hf : Function.Surjective f) (blk : ι → Set P)
    (hblk : ∀ i : ι, blk i = {y : P | f y = i}) : blocks P T = Set.range blk := by
  obtain ⟨hRefl, hSymm, hTrans⟩ := isRelEquiv_of_kernel hT
  rw [blocks_eq_range_equivClass hRefl hSymm hTrans]
  ext B; simp only [Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩; refine ⟨f x, ?_⟩
    rw [hblk (f x)]; ext y; simp only [Set.mem_ofPred_eq, hT, eq_comm]
  · rintro ⟨i, rfl⟩; obtain ⟨x, rfl⟩ := hf i; refine ⟨x, ?_⟩
    rw [hblk (f x)]; ext y; simp only [Set.mem_ofPred_eq, hT, eq_comm]
private lemma range_fin3 {α : Type*} (g : Fin 3 → α) : Set.range g = {g 0, g 1, g 2} := by
  ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨i, rfl⟩
    exact forall_fin3 (fun j ↦ g j = g 0 ∨ g j = g 1 ∨ g j = g 2)
      (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) i
  · rcases h with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
private lemma range_fig5Poset {α : Type*} (g : Fig5Poset → α) :
    Set.range g = {g .a, g .b, g .c, g .d} := by
  ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨i, rfl⟩; cases i
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
      Or.inr (Or.inr (Or.inr rfl))]
  · rcases h with rfl | rfl | rfl | rfl; exacts [⟨.a, rfl⟩, ⟨.b, rfl⟩, ⟨.c, rfl⟩, ⟨.d, rfl⟩]
private lemma mem_con_of_interval_kernel {P ι : Type*} [PartialOrder P] {T : Set (P × P)}
    (f : P → ι) (lo hi : ι → P) (supCls infCls : ι → ι → ι)
    (hT : ∀ x y : P, (x, y) ∈ T ↔ f x = f y)
    (hlo : ∀ x : P, lo (f x) ≤ x ∧ f (lo (f x)) = f x)
    (hhi : ∀ x : P, x ≤ hi (f x) ∧ f (hi (f x)) = f x)
    (hlub : ∀ x z w : P, IsLUB {x, z} w → f w = supCls (f x) (f z))
    (hglb : ∀ x z m : P, IsGLB {x, z} m → f m = infCls (f x) (f z)) : T ∈ con P := by
  obtain ⟨hRefl, hSymm, hTrans⟩ := isRelEquiv_of_kernel hT
  refine mem_con_iff.mpr (isCongruence_def.mpr ⟨isTolerance_mk hRefl hSymm
    (posetToleranceConds_mk ?_ ?_ ?_ ?_), hTrans⟩)
  · intro x y z u w₁ w₂ hxy hzu hw₁ hw₂
    exact (hT w₁ w₂).mpr (by
      rw [hlub x z w₁ hw₁, hlub y u w₂ hw₂, (hT x y).mp hxy, (hT z u).mp hzu])
  · intro x y z u m₁ m₂ hxy hzu hm₁ hm₂
    exact (hT m₁ m₂).mpr (by
      rw [hglb x z m₁ hm₁, hglb y u m₂ hm₂, (hT x y).mp hxy, (hT z u).mp hzu])
  · intro _ x y z hxy hyz
    have hxy' : f x = f y := (hT x y).mp hxy
    have hzy' : f z = f y := ((hT y z).mp hyz).symm
    exact ⟨lo (f y), hi (f y), hxy' ▸ (hlo x).1, (hlo y).1, hzy' ▸ (hlo z).1,
      hxy' ▸ (hhi x).1, (hhi y).1, hzy' ▸ (hhi z).1,
      (hT _ _).mpr (hlo y).2, (hT _ _).mpr (hhi y).2.symm⟩
  · intro _ x y hxy
    have hyx : f y = f x := ((hT x y).mp hxy).symm
    refine ⟨lo (f x), hi (f x), (hT _ _).mpr ((hlo x).2.trans (hhi x).2.symm),
      (hlo x).1, hyx ▸ (hlo y).1, (hhi x).1, hyx ▸ (hhi y).1, fun v hvx _ ↦ ?_⟩
    have hvx' : f v = f x := (hT v x).mp hvx
    exact ⟨(hT _ _).mpr (hvx'.trans (hlo x).2.symm), (hT _ _).mpr (hvx'.trans (hhi x).2.symm)⟩
private lemma fig1_lub_cls {ι : Type*} (f : Fig1Poset → ι) (supCls : ι → ι → ι)
    (h1 : ∀ x z : Fig1Poset, x ≤ z → f z = supCls (f x) (f z))
    (h2 : ∀ x z : Fig1Poset, z ≤ x → f x = supCls (f x) (f z))
    (h3 : f .one = supCls (f .c) (f .d) ∧ f .one = supCls (f .d) (f .c)) :
    ∀ x z w : Fig1Poset, IsLUB {x, z} w → f w = supCls (f x) (f z) := by
  intro x z w hw
  rcases fig1Poset_isLUB_pair_iff.mp hw with ⟨h, hw_eq⟩ | ⟨h, hw_eq⟩ | ⟨⟨hx, hz⟩ | ⟨hx, hz⟩, hw_eq⟩
  exacts [hw_eq ▸ h1 x z h, hw_eq ▸ h2 x z h,
    by rw [hw_eq, hx, hz]; exact h3.1, by rw [hw_eq, hx, hz]; exact h3.2]
private lemma fig1_glb_cls {ι : Type*} (f : Fig1Poset → ι) (infCls : ι → ι → ι)
    (h1 : ∀ x z : Fig1Poset, x ≤ z → f x = infCls (f x) (f z))
    (h2 : ∀ x z : Fig1Poset, z ≤ x → f z = infCls (f x) (f z))
    (h3 : f .zero = infCls (f .a) (f .b) ∧ f .zero = infCls (f .b) (f .a)) :
    ∀ x z m : Fig1Poset, IsGLB {x, z} m → f m = infCls (f x) (f z) := by
  intro x z m hm
  rcases fig1Poset_isGLB_pair_iff.mp hm with ⟨h, hm_eq⟩ | ⟨h, hm_eq⟩ | ⟨⟨hx, hz⟩ | ⟨hx, hz⟩, hm_eq⟩
  exacts [hm_eq ▸ h1 x z h, hm_eq ▸ h2 x z h,
    by rw [hm_eq, hx, hz]; exact h3.1, by rw [hm_eq, hx, hz]; exact h3.2]
private lemma tolLe_of_kernel_factor {P ι₁ ι₂ : Type*} [Nonempty P] {S T : Set (P × P)}
    (fS : P → ι₁) (fT : P → ι₂) (q : ι₁ → ι₂)
    (hS : ∀ x y : P, (x, y) ∈ S ↔ fS x = fS y)
    (hT : ∀ x y : P, (x, y) ∈ T ↔ fT x = fT y)
    (hq : ∀ x : P, fT x = q (fS x)) : tolLe S T := by
  obtain ⟨hReflS, hSymmS, hTransS⟩ := isRelEquiv_of_kernel hS
  obtain ⟨hReflT, hSymmT, hTransT⟩ := isRelEquiv_of_kernel hT
  rw [tolLe_iff_sUnion_subblocks]
  refine ⟨fun B₁ hB₁ ↦ ?_, fun B₂ hB₂ ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ := block_nonempty_of_nonempty hReflS hB₁
    have hB₁_eq : B₁ = {y : P | (x₀, y) ∈ S} :=
      eq_equivClass_of_mem_blocks hSymmS hTransS hB₁ hx₀
    refine ⟨{y : P | (x₀, y) ∈ T}, ⟨equivClass_mem_blocks hReflT hSymmT hTransT x₀, ?_⟩, ?_⟩
    · intro y hy; rw [hB₁_eq, Set.mem_ofPred_eq, hS] at hy
      rw [Set.mem_ofPred_eq, hT, hq, hq, hy]
    · rintro B₂' ⟨hB₂', hsub'⟩; exact eq_equivClass_of_mem_blocks hSymmT hTransT hB₂' (hsub' hx₀)
  · refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.sUnion_subset fun _ h ↦ h.2)
    have hB₂_eq : B₂ = {y : P | (x, y) ∈ T} :=
      eq_equivClass_of_mem_blocks hSymmT hTransT hB₂ hx
    refine Set.mem_sUnion.mpr ⟨{y : P | (x, y) ∈ S},
      ⟨equivClass_mem_blocks hReflS hSymmS hTransS x, fun y hy ↦ ?_⟩, isRelRefl_def.mp hReflS x⟩
    rw [Set.mem_ofPred_eq, hS] at hy; rw [hB₂_eq, Set.mem_ofPred_eq, hT, hq, hq, hy]
private lemma quotientPoset_le_iff_of_icc {P : Type*} [PartialOrder P] {T : Set (P × P)}
    {hT : T ∈ tol P} {B₁ B₂ : QuotientPoset P T hT} {a b c d : P}
    (hab : a ≤ b) (hcd : c ≤ d) (hB₁ : B₁.carrier = Set.Icc a b)
    (hB₂ : B₂.carrier = Set.Icc c d) : B₁ ≤ B₂ ↔ a ≤ c ∧ b ≤ d := by
  rw [QuotientPoset.le_iff, hB₁, hB₂, blockLe_icc_iff hab hcd]
private lemma quotientPoset_lt_of_icc {P : Type*} [PartialOrder P] {T : Set (P × P)}
    {hT : T ∈ tol P} {B₁ B₂ : QuotientPoset P T hT} {a b c d : P}
    (hab : a ≤ b) (hcd : c ≤ d) (hB₁ : B₁.carrier = Set.Icc a b)
    (hB₂ : B₂.carrier = Set.Icc c d) (hle : a ≤ c ∧ b ≤ d) (hnge : ¬ (c ≤ a ∧ d ≤ b)) :
    B₁ < B₂ := by
  rw [lt_iff_le_not_ge, quotientPoset_le_iff_of_icc hab hcd hB₁ hB₂,
    quotientPoset_le_iff_of_icc hcd hab hB₂ hB₁]
  exact ⟨hle, hnge⟩
private noncomputable def quotientOrderIsoOfMap {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    {T : Set (P × P)} {hT : T ∈ tol P} (blk : Q → QuotientPoset P T hT)
    (hsurj : ∀ B ∈ blocks P T, ∃ q : Q, (blk q).carrier = B)
    (hle : ∀ q₁ q₂ : Q, blk q₁ ≤ blk q₂ ↔ q₁ ≤ q₂) : QuotientPoset P T hT ≃o Q :=
  (RelIso.ofSurjective
    { toFun := blk
      inj' := fun q₁ q₂ h ↦ le_antisymm ((hle q₁ q₂).mp h.le) ((hle q₂ q₁).mp h.ge)
      map_rel_iff' := fun {q₁ q₂} ↦ hle q₁ q₂ }
    fun B ↦ by
      obtain ⟨q, hq⟩ := hsurj B.carrier B.carrier_mem_blocks
      exact ⟨q, QuotientPoset.ext hq⟩).symm
private lemma quotientOrderIso_fin2_hle {P : Type*} [PartialOrder P] {T : Set (P × P)}
    {hT : T ∈ tol P} (blk : Fin 2 → QuotientPoset P T hT) (hlt : blk 0 < blk 1) :
    ∀ i j : Fin 2, blk i ≤ blk j ↔ i ≤ j :=
  forall_fin2 (fun i ↦ ∀ j : Fin 2, blk i ≤ blk j ↔ i ≤ j)
    (forall_fin2 (fun j ↦ blk 0 ≤ blk j ↔ 0 ≤ j) (by simp) ⟨fun _ ↦ Fin.zero_le 1, fun _ ↦ hlt.le⟩)
    (forall_fin2 (fun j ↦ blk 1 ≤ blk j ↔ 1 ≤ j)
      ⟨fun h ↦ absurd h (not_le_of_gt hlt), fun h ↦ absurd h (by decide)⟩ (by simp))
private lemma isLUB_pair_map_orderIso {X Y : Type*} [PartialOrder X] [PartialOrder Y]
    (e : X ≃o Y) {x z w : X} (hw : IsLUB {x, z} w) : IsLUB {e x, e z} (e w) := by
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rintro t (rfl | rfl) <;>
      [exact e.monotone (hw.1 (Or.inl rfl)); exact e.monotone (hw.1 (Or.inr rfl))]
  · rw [← e.le_symm_apply]; refine hw.2 ?_
    rintro t (rfl | rfl) <;>
      [exact e.le_symm_apply.mpr (hy (Or.inl rfl)); exact e.le_symm_apply.mpr (hy (Or.inr rfl))]
private lemma isGLB_pair_map_orderIso {X Y : Type*} [PartialOrder X] [PartialOrder Y]
    (e : X ≃o Y) {x z m : X} (hm : IsGLB {x, z} m) : IsGLB {e x, e z} (e m) :=
  @isLUB_pair_map_orderIso Xᵒᵈ Yᵒᵈ _ _ e.dual x z m hm
private lemma posetToleranceConds_of_orderIso {X Y : Type*} [PartialOrder X] [PartialOrder Y]
    (e : X ≃o Y) {R : Set (X × X)} {R' : Set (Y × Y)}
    (heq : ∀ x₁ x₂ : X, (x₁, x₂) ∈ R ↔ (e x₁, e x₂) ∈ R')
    (hR' : posetToleranceConds R') : posetToleranceConds R := by
  have huniv : R ≠ Set.univ → R' ≠ Set.univ := fun hne hR'u ↦ hne <| by
    ext ⟨x₁, x₂⟩; simp only [Set.mem_univ, heq, hR'u]
  refine posetToleranceConds_mk ?_ ?_ ?_ ?_
  · intro x y z u w₁ w₂ hxy hzu hw₁ hw₂
    exact (heq w₁ w₂).mpr (posetToleranceConds_lub hR' ((heq x y).mp hxy) ((heq z u).mp hzu)
      (isLUB_pair_map_orderIso e hw₁) (isLUB_pair_map_orderIso e hw₂))
  · intro x y z u m₁ m₂ hxy hzu hm₁ hm₂
    exact (heq m₁ m₂).mpr (posetToleranceConds_glb hR' ((heq x y).mp hxy) ((heq z u).mp hzu)
      (isGLB_pair_map_orderIso e hm₁) (isGLB_pair_map_orderIso e hm₂))
  · intro hne x y z hxy hyz
    obtain ⟨u', v', hu'x, hu'y, hu'z, hxv', hyv', hzv', hu'yR, hyv'R⟩ :=
      posetToleranceConds_three hR' (huniv hne) ((heq x y).mp hxy) ((heq y z).mp hyz)
    exact ⟨e.symm u', e.symm v',
      e.symm_apply_le.mpr hu'x, e.symm_apply_le.mpr hu'y, e.symm_apply_le.mpr hu'z,
      e.le_symm_apply.mpr hxv', e.le_symm_apply.mpr hyv', e.le_symm_apply.mpr hzv',
      (heq _ _).mpr (by simpa only [e.apply_symm_apply] using hu'yR),
      (heq _ _).mpr (by simpa only [e.apply_symm_apply] using hyv'R)⟩
  · intro hne x y hxy
    obtain ⟨z', u', hzu'R, hz'x, hz'y, hxu', hyu', hall⟩ :=
      posetToleranceConds_four hR' (huniv hne) ((heq x y).mp hxy)
    refine ⟨e.symm z', e.symm u',
      (heq _ _).mpr (by simpa only [e.apply_symm_apply] using hzu'R),
      e.symm_apply_le.mpr hz'x, e.symm_apply_le.mpr hz'y,
      e.le_symm_apply.mpr hxu', e.le_symm_apply.mpr hyu', fun v hvx hvy ↦ ?_⟩
    obtain ⟨hvz', hvu'⟩ := hall (e v) ((heq v x).mp hvx) ((heq v y).mp hvy)
    exact ⟨(heq _ _).mpr (by simpa only [e.apply_symm_apply] using hvz'),
      (heq _ _).mpr (by simpa only [e.apply_symm_apply] using hvu')⟩
private lemma mem_quotientRel_of_kernel_factor {P ι₁ ι₂ : Type*} [PartialOrder P]
    {S T : Set (P × P)} {hS : S ∈ tol P} (fS : P → ι₁) (fT : P → ι₂) (q : ι₁ → ι₂)
    (hfS : Function.Surjective fS) (hfT : Function.Surjective fT)
    (hT : ∀ x y : P, (x, y) ∈ T ↔ fT x = fT y) (hq : ∀ x : P, fT x = q (fS x))
    (blk : ι₁ → QuotientPoset P S hS)
    (hblk : ∀ i : ι₁, (blk i).carrier = {y : P | fS y = i}) {i₁ i₂ : ι₁} :
    (blk i₁, blk i₂) ∈ quotientRel hS T ↔ q i₁ = q i₂ := by
  rw [mem_quotientRel_iff]
  refine ⟨?_, fun hq_eq ↦ ?_⟩
  · rintro ⟨B₃, hB₃, h₁, h₂⟩
    obtain ⟨x₁, hx₁⟩ := hfS i₁; obtain ⟨x₂, hx₂⟩ := hfS i₂
    have hrel : (x₁, x₂) ∈ T := pair_mem_of_isBlock (mem_blocks_iff.mp hB₃)
      (h₁ (by rw [hblk i₁]; exact hx₁)) (h₂ (by rw [hblk i₂]; exact hx₂))
    rw [hT, hq, hq, hx₁, hx₂] at hrel; exact hrel
  · obtain ⟨x₀, hx₀⟩ := hfT (q i₁)
    refine ⟨{y : P | fT y = q i₁},
      mem_blocks_iff.mpr (isBlock_fiber_of_kernel hT x₀ (by rw [hx₀])), ?_, ?_⟩
    · intro y hy; rw [hblk i₁, Set.mem_ofPred_eq] at hy; rw [Set.mem_ofPred_eq, hq, hy]
    · intro y hy; rw [hblk i₂, Set.mem_ofPred_eq] at hy; rw [Set.mem_ofPred_eq, hq, hy, hq_eq]
private lemma mem_subblocksSet_of_kernel_factor {P ι₁ ι₂ : Type*} [PartialOrder P]
    {S : Set (P × P)} {hS : S ∈ tol P} (fS : P → ι₁) (fT : P → ι₂) (q : ι₁ → ι₂)
    (hfS : Function.Surjective fS) (hq : ∀ x : P, fT x = q (fS x))
    (blk : ι₁ → QuotientPoset P S hS)
    (hblk : ∀ i : ι₁, (blk i).carrier = {y : P | fS y = i}) {i : ι₁} {j : ι₂}
    {C : Set P} (hC : C = {y : P | fT y = j}) : blk i ∈ subblocksSet hS C ↔ q i = j := by
  rw [mem_subblocksSet_iff, hblk i, hC]
  refine ⟨fun hsub ↦ ?_, fun hq_eq y hy ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hfS i; have hxC : fT x = j := hsub hx; rw [hq, hx] at hxC; exact hxC
  · rw [Set.mem_ofPred_eq] at hy ⊢; rw [hq, hy, hq_eq]
private lemma set_eq_of_orderIso_symm {X Q : Type*} [PartialOrder X] [PartialOrder Q]
    (e : X ≃o Q) {A B : Set X} (h : ∀ q : Q, e.symm q ∈ A ↔ e.symm q ∈ B) : A = B := by
  ext x; simpa only [e.symm_apply_apply] using h (e x)
private lemma rel_iff_of_orderIso_symm {X Q : Type*} [PartialOrder X] [PartialOrder Q]
    (e : X ≃o Q) {P₁ P₂ : X → X → Prop}
    (h : ∀ q₁ q₂ : Q, P₁ (e.symm q₁) (e.symm q₂) ↔ P₂ (e.symm q₁) (e.symm q₂)) (x y : X) :
    P₁ x y ↔ P₂ x y := by
  simpa only [e.symm_apply_apply] using h (e x) (e y)
private lemma rel_eq_of_orderIso_symm {X Q : Type*} [PartialOrder X] [PartialOrder Q]
    (e : X ≃o Q) {R₁ R₂ : Set (X × X)}
    (h : ∀ q₁ q₂ : Q, (e.symm q₁, e.symm q₂) ∈ R₁ ↔ (e.symm q₁, e.symm q₂) ∈ R₂) :
    R₁ = R₂ := by
  ext ⟨x, y⟩; simpa only [e.symm_apply_apply] using h (e x) (e y)
private lemma iteratedQuotientOrderHom_apply_of_subblocksSet {P : Type*} [PartialOrder P]
    {S T : Set (P × P)} (hS : S ∈ con P) (hT : T ∈ con P) (hST : tolLe S T)
    (hTS : quotientRel (mem_tol_of_mem_con hS) T ∈
      tol (QuotientPoset P S (mem_tol_of_mem_con hS)))
    {𝒟 : QuotientPoset (QuotientPoset P S (mem_tol_of_mem_con hS))
      (quotientRel (mem_tol_of_mem_con hS) T) hTS}
    {C : QuotientPoset P T (mem_tol_of_mem_con hT)}
    (hcar : 𝒟.carrier = subblocksSet (mem_tol_of_mem_con hS) C.carrier) :
    iteratedQuotientOrderHom hS hT hST hTS 𝒟 = C := by
  have h𝒟_eq : 𝒟 = quotientToIteratedQuotient (hTS := hTS)
      (mem_tol_of_mem_con hS) (mem_tol_of_mem_con hT) hST C :=
    QuotientPoset.ext (hcar.trans (carrier_quotientToIteratedQuotient C).symm)
  rw [iteratedQuotientOrderHom_apply, h𝒟_eq,
    iteratedQuotientToQuotient_quotientToIteratedQuotient]
private lemma iteratedQuotientEquivQuotient_symm_of_subblocksSet {P : Type*} [PartialOrder P]
    {S T : Set (P × P)} (hS : S ∈ tol P) (hT : T ∈ tol P) (hST : tolLe S T)
    (hTS : quotientRel hS T ∈ tol (QuotientPoset P S hS))
    (𝒟 : QuotientPoset (QuotientPoset P S hS) (quotientRel hS T) hTS)
    (C : QuotientPoset P T hT) (hcar : 𝒟.carrier = subblocksSet hS C.carrier) :
    (iteratedQuotientEquivQuotient hS hT hST hTS).symm C = 𝒟 := by
  rw [iteratedQuotientEquivQuotient_symm_apply]
  exact QuotientPoset.ext ((carrier_quotientToIteratedQuotient C).trans hcar.symm)
private def fin3Fun {α : Type*} (x₀ x₁ x₂ : α) : Fin 3 → α
  | ⟨0, _⟩ => x₀ | ⟨1, _⟩ => x₁ | ⟨2, _⟩ => x₂
private lemma eq_fin3_fibers {P : Type*} (f : P → Fin 3) (s₀ s₁ s₂ : Set P)
    (h₀ : s₀ = {y | f y = 0}) (h₁ : s₁ = {y | f y = 1}) (h₂ : s₂ = {y | f y = 2}) :
    ∀ i : Fin 3, fin3Fun s₀ s₁ s₂ i = {y : P | f y = i} :=
  forall_fin3 (fun i ↦ fin3Fun s₀ s₁ s₂ i = {y : P | f y = i}) h₀ h₁ h₂
private lemma blocks_fin3_eq {P : Type*} [Nonempty P] {T : Set (P × P)} (f : P → Fin 3)
    (hT : ∀ x y : P, (x, y) ∈ T ↔ f x = f y) (hf : Function.Surjective f) (s₀ s₁ s₂ : Set P)
    (h₀ : s₀ = {y | f y = 0}) (h₁ : s₁ = {y | f y = 1}) (h₂ : s₂ = {y | f y = 2}) :
    blocks P T = {s₀, s₁, s₂} := by
  rw [blocks_eq_range_of_kernel hT hf (fin3Fun s₀ s₁ s₂) (eq_fin3_fibers f s₀ s₁ s₂ h₀ h₁ h₂),
    range_fin3]
  rfl
private noncomputable def fin3QuotientOrderIso {P : Type*} [PartialOrder P] {T : Set (P × P)}
    {hT : T ∈ tol P} (blk : Fin 3 → QuotientPoset P T hT) (s₀ s₁ s₂ : Set P)
    (hblks : blocks P T = {s₀, s₁, s₂}) (hc₀ : (blk 0).carrier = s₀) (hc₁ : (blk 1).carrier = s₁)
    (hc₂ : (blk 2).carrier = s₂) (lo hi : Fin 3 → P) (hlh : ∀ i, lo i ≤ hi i)
    (hicc : ∀ i, (blk i).carrier = Set.Icc (lo i) (hi i))
    (hord : ∀ i j : Fin 3, lo i ≤ lo j ∧ hi i ≤ hi j ↔ i ≤ j) :
    QuotientPoset P T hT ≃o Fin 3 :=
  quotientOrderIsoOfMap blk
    (fun B hB ↦ by
      rw [hblks, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hB
      rcases hB with rfl | rfl | rfl; exacts [⟨0, hc₀⟩, ⟨1, hc₁⟩, ⟨2, hc₂⟩])
    (fun i j ↦ by
      rw [quotientPoset_le_iff_of_icc (hlh i) (hlh j) (hicc i) (hicc j)]; exact hord i j)

end PrivateHelpers

/-! ### Chain Quotient Posets of `Fig1Poset` -/

section Fig1ChainQuotients

/-- The blocks of `fig1Tol1` on `Fig1Poset` are `{zero, a, b, c}` and `{b, c, d, one}`. -/
theorem blocks_fig1Tol1_eq :
    blocks Fig1Poset fig1Tol1 = {{.zero, .a, .b, .c}, {.b, .c, .d, .one}} :=
  blocks_blockSq_union_eq_pair fig1Tol1_def
    (fun h ↦ by have h0 := h (by simp : Fig1Poset.zero ∈ _); simp at h0)
    (fun h ↦ by have h1 := h (by simp : Fig1Poset.one ∈ _); simp at h1)

/-- Lower four-element block `{zero, a, b, c}` of `QuotientPoset Fig1Poset fig1Tol1`. -/
def fig1Ex9B1 : QuotientPoset Fig1Poset fig1Tol1 fig1Tol1_mem_tol :=
  ⟨{.zero, .a, .b, .c}, by
    exact isBlock_left_of_blockSq_union fig1Tol1_def
      (fun h ↦ by have h0 := h (by simp : Fig1Poset.zero ∈ _); simp at h0)⟩

/-- Underlying carrier set of `fig1Ex9B1`. -/
@[simp] theorem fig1Ex9B1_carrier : fig1Ex9B1.carrier = {.zero, .a, .b, .c} := by rfl

/-- Upper four-element block `{b, c, d, one}` of `QuotientPoset Fig1Poset fig1Tol1`. -/
def fig1Ex9B2 : QuotientPoset Fig1Poset fig1Tol1 fig1Tol1_mem_tol :=
  ⟨{.b, .c, .d, .one}, by
    exact isBlock_right_of_blockSq_union fig1Tol1_def
      (fun h ↦ by have h1 := h (by simp : Fig1Poset.one ∈ _); simp at h1)⟩

/-- Underlying carrier set of `fig1Ex9B2`. -/
@[simp] theorem fig1Ex9B2_carrier : fig1Ex9B2.carrier = {.b, .c, .d, .one} := by rfl
private lemma fig1Ex9B1_carrier_eq_icc :
    fig1Ex9B1.carrier = Set.Icc Fig1Poset.zero Fig1Poset.c := by
  ext x; simp only [fig1Ex9B1_carrier, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x; decide
private lemma fig1Ex9B2_carrier_eq_icc :
    fig1Ex9B2.carrier = Set.Icc Fig1Poset.b Fig1Poset.one := by
  ext x; simp only [fig1Ex9B2_carrier, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x; decide

/-- In `QuotientPoset Fig1Poset fig1Tol1`, `fig1Ex9B1` lies strictly below `fig1Ex9B2`. -/
theorem fig1Ex9B1_lt_fig1Ex9B2 : fig1Ex9B1 < fig1Ex9B2 :=
  quotientPoset_lt_of_icc (by decide) (by decide)
    fig1Ex9B1_carrier_eq_icc fig1Ex9B2_carrier_eq_icc (by decide) (by decide)
private def fig1Ex9Tol1Map : Fin 2 → QuotientPoset Fig1Poset fig1Tol1 fig1Tol1_mem_tol
  | ⟨0, _⟩ => fig1Ex9B1 | ⟨1, _⟩ => fig1Ex9B2

/-- Explicit order isomorphism between `QuotientPoset Fig1Poset fig1Tol1` and the two-element
chain `Fin 2`, sending `{zero, a, b, c}` to `0` and `{b, c, d, one}` to `1`. -/
noncomputable def fig1QuotientTol1OrderIsoFin2 :
    QuotientPoset Fig1Poset fig1Tol1 fig1Tol1_mem_tol ≃o Fin 2 :=
  quotientOrderIsoOfMap fig1Ex9Tol1Map
    (fun B hB ↦ by
      rw [blocks_fig1Tol1_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hB
      rcases hB with rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩])
    (quotientOrderIso_fin2_hle fig1Ex9Tol1Map fig1Ex9B1_lt_fig1Ex9B2)

/-- `fig1QuotientTol1OrderIsoFin2` sends `fig1Ex9B1` to `0`. -/
@[simp] theorem fig1QuotientTol1OrderIsoFin2_apply_B1 :
    fig1QuotientTol1OrderIsoFin2 fig1Ex9B1 = 0 :=
  fig1QuotientTol1OrderIsoFin2.apply_symm_apply 0

/-- `fig1QuotientTol1OrderIsoFin2` sends `fig1Ex9B2` to `1`. -/
@[simp] theorem fig1QuotientTol1OrderIsoFin2_apply_B2 :
    fig1QuotientTol1OrderIsoFin2 fig1Ex9B2 = 1 :=
  fig1QuotientTol1OrderIsoFin2.apply_symm_apply 1

/-- Three-block congruence `{zero, a}² ∪ {b, c}² ∪ {d, one}²` on `Fig1Poset`. -/
def fig1Ex9Tol2 : Set (Fig1Poset × Fig1Poset) :=
  blockSq {.zero, .a} ∪ blockSq {.b, .c} ∪ blockSq {.d, .one}

/-- Unfolding equation for `fig1Ex9Tol2`. -/
theorem fig1Ex9Tol2_def :
    fig1Ex9Tol2 = blockSq {.zero, .a} ∪ blockSq {.b, .c} ∪ blockSq {.d, .one} := by rfl

/-- Pair-membership characterization for `fig1Ex9Tol2`. -/
@[simp] theorem mem_fig1Ex9Tol2_iff {x y : Fig1Poset} :
    (x, y) ∈ fig1Ex9Tol2 ↔
      (x ∈ ({.zero, .a} : Set Fig1Poset) ∧ y ∈ ({.zero, .a} : Set Fig1Poset)) ∨
        (x ∈ ({.b, .c} : Set Fig1Poset) ∧ y ∈ ({.b, .c} : Set Fig1Poset)) ∨
        (x ∈ ({.d, .one} : Set Fig1Poset) ∧ y ∈ ({.d, .one} : Set Fig1Poset)) := by
  simp only [fig1Ex9Tol2_def, Set.mem_union, mem_blockSq_iff, or_assoc]
private def fig1Ex9Tol2Cls : Fig1Poset → Fin 3
  | .zero | .a => 0 | .b | .c => 1 | .d | .one => 2
private def fig1Ex9Tol2Lo : Fin 3 → Fig1Poset
  | ⟨0, _⟩ => .zero | ⟨1, _⟩ => .b | ⟨2, _⟩ => .d
private def fig1Ex9Tol2Hi : Fin 3 → Fig1Poset
  | ⟨0, _⟩ => .a | ⟨1, _⟩ => .c | ⟨2, _⟩ => .one
private lemma mem_fig1Ex9Tol2_iff_cls (x y : Fig1Poset) :
    (x, y) ∈ fig1Ex9Tol2 ↔ fig1Ex9Tol2Cls x = fig1Ex9Tol2Cls y := by
  simp only [mem_fig1Ex9Tol2_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; revert x y; decide
private lemma fig1Ex9Tol2Cls_surjective : Function.Surjective fig1Ex9Tol2Cls :=
  forall_fin3 (fun i ↦ ∃ x, fig1Ex9Tol2Cls x = i) ⟨.zero, rfl⟩ ⟨.b, rfl⟩ ⟨.d, rfl⟩

/-- `fig1Ex9Tol2` is a congruence on `Fig1Poset`. -/
theorem fig1Ex9Tol2_mem_con : fig1Ex9Tol2 ∈ con Fig1Poset :=
  mem_con_of_interval_kernel fig1Ex9Tol2Cls fig1Ex9Tol2Lo fig1Ex9Tol2Hi max min
    mem_fig1Ex9Tol2_iff_cls (fun x ↦ by revert x; decide) (fun x ↦ by revert x; decide)
    (fig1_lub_cls fig1Ex9Tol2Cls max (by decide) (by decide) (by decide))
    (fig1_glb_cls fig1Ex9Tol2Cls min (by decide) (by decide) (by decide))

/-- `fig1Ex9Tol2` is a tolerance on `Fig1Poset`. -/
theorem fig1Ex9Tol2_mem_tol : fig1Ex9Tol2 ∈ tol Fig1Poset :=
  mem_tol_of_mem_con fig1Ex9Tol2_mem_con
private lemma fig1Ex9Tol2Fiber_eq :
    ∀ i : Fin 3, fin3Fun {.zero, .a} {.b, .c} {.d, .one} i = {y | fig1Ex9Tol2Cls y = i} :=
  eq_fin3_fibers fig1Ex9Tol2Cls _ _ _
    (by ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]; revert y; decide)
    (by ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]; revert y; decide)
    (by ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]; revert y; decide)

/-- The blocks of `fig1Ex9Tol2` on `Fig1Poset` are `{zero, a}`, `{b, c}`, and `{d, one}`. -/
theorem blocks_fig1Ex9Tol2_eq :
    blocks Fig1Poset fig1Ex9Tol2 = {{.zero, .a}, {.b, .c}, {.d, .one}} :=
  blocks_fin3_eq fig1Ex9Tol2Cls mem_fig1Ex9Tol2_iff_cls fig1Ex9Tol2Cls_surjective _ _ _
    (fig1Ex9Tol2Fiber_eq 0) (fig1Ex9Tol2Fiber_eq 1) (fig1Ex9Tol2Fiber_eq 2)

/-- Bottom block `{zero, a}` of `QuotientPoset Fig1Poset fig1Ex9Tol2`. -/
def fig1Ex18C1 : QuotientPoset Fig1Poset fig1Ex9Tol2 fig1Ex9Tol2_mem_tol :=
  ⟨{.zero, .a}, by
    exact isBlock_fiber_of_kernel mem_fig1Ex9Tol2_iff_cls .zero (fig1Ex9Tol2Fiber_eq 0)⟩

/-- Underlying carrier set of `fig1Ex18C1`. -/
@[simp] theorem fig1Ex18C1_carrier : fig1Ex18C1.carrier = {.zero, .a} := by rfl

/-- Middle block `{b, c}` of `QuotientPoset Fig1Poset fig1Ex9Tol2`. -/
def fig1Ex18C2 : QuotientPoset Fig1Poset fig1Ex9Tol2 fig1Ex9Tol2_mem_tol :=
  ⟨{.b, .c}, by exact isBlock_fiber_of_kernel mem_fig1Ex9Tol2_iff_cls .b (fig1Ex9Tol2Fiber_eq 1)⟩

/-- Underlying carrier set of `fig1Ex18C2`. -/
@[simp] theorem fig1Ex18C2_carrier : fig1Ex18C2.carrier = {.b, .c} := by rfl

/-- Top block `{d, one}` of `QuotientPoset Fig1Poset fig1Ex9Tol2`. -/
def fig1Ex18C3 : QuotientPoset Fig1Poset fig1Ex9Tol2 fig1Ex9Tol2_mem_tol :=
  ⟨{.d, .one}, by exact isBlock_fiber_of_kernel mem_fig1Ex9Tol2_iff_cls .d (fig1Ex9Tol2Fiber_eq 2)⟩

/-- Underlying carrier set of `fig1Ex18C3`. -/
@[simp] theorem fig1Ex18C3_carrier : fig1Ex18C3.carrier = {.d, .one} := by rfl
private def fig1Ex9Tol2Map : Fin 3 → QuotientPoset Fig1Poset fig1Ex9Tol2 fig1Ex9Tol2_mem_tol
  | ⟨0, _⟩ => fig1Ex18C1 | ⟨1, _⟩ => fig1Ex18C2 | ⟨2, _⟩ => fig1Ex18C3
private lemma fig1Ex9Tol2Map_carrier_icc :
    ∀ i : Fin 3, (fig1Ex9Tol2Map i).carrier = Set.Icc (fig1Ex9Tol2Lo i) (fig1Ex9Tol2Hi i) :=
  forall_fin3 (fun i ↦ (fig1Ex9Tol2Map i).carrier = Set.Icc (fig1Ex9Tol2Lo i) (fig1Ex9Tol2Hi i))
    (by ext x; simp only [fig1Ex9Tol2Map, fig1Ex18C1_carrier, fig1Ex9Tol2Lo, fig1Ex9Tol2Hi,
      Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; revert x; decide)
    (by ext x; simp only [fig1Ex9Tol2Map, fig1Ex18C2_carrier, fig1Ex9Tol2Lo, fig1Ex9Tol2Hi,
      Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; revert x; decide)
    (by ext x; simp only [fig1Ex9Tol2Map, fig1Ex18C3_carrier, fig1Ex9Tol2Lo, fig1Ex9Tol2Hi,
      Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; revert x; decide)

/-- Explicit order isomorphism between `QuotientPoset Fig1Poset fig1Ex9Tol2` and the three-element
chain `Fin 3`, sending `{zero, a}` to `0`, `{b, c}` to `1`, and `{d, one}` to `2`. -/
noncomputable def fig1QuotientEx9Tol2OrderIsoFin3 :
    QuotientPoset Fig1Poset fig1Ex9Tol2 fig1Ex9Tol2_mem_tol ≃o Fin 3 :=
  fin3QuotientOrderIso fig1Ex9Tol2Map _ _ _ blocks_fig1Ex9Tol2_eq rfl rfl rfl
    fig1Ex9Tol2Lo fig1Ex9Tol2Hi (fun i ↦ by revert i; decide) fig1Ex9Tol2Map_carrier_icc
    (fun i j ↦ by revert i j; decide)

/-- `fig1QuotientEx9Tol2OrderIsoFin3` sends `fig1Ex18C1` to `0`. -/
@[simp] theorem fig1QuotientEx9Tol2OrderIsoFin3_apply_C1 :
    fig1QuotientEx9Tol2OrderIsoFin3 fig1Ex18C1 = 0 :=
  fig1QuotientEx9Tol2OrderIsoFin3.apply_symm_apply 0

/-- `fig1QuotientEx9Tol2OrderIsoFin3` sends `fig1Ex18C2` to `1`. -/
@[simp] theorem fig1QuotientEx9Tol2OrderIsoFin3_apply_C2 :
    fig1QuotientEx9Tol2OrderIsoFin3 fig1Ex18C2 = 1 :=
  fig1QuotientEx9Tol2OrderIsoFin3.apply_symm_apply 1

/-- `fig1QuotientEx9Tol2OrderIsoFin3` sends `fig1Ex18C3` to `2`. -/
@[simp] theorem fig1QuotientEx9Tol2OrderIsoFin3_apply_C3 :
    fig1QuotientEx9Tol2OrderIsoFin3 fig1Ex18C3 = 2 :=
  fig1QuotientEx9Tol2OrderIsoFin3.apply_symm_apply 2

/-- Strict chain inequalities `fig1Ex18C1 < fig1Ex18C2` and `fig1Ex18C2 < fig1Ex18C3` in
`QuotientPoset Fig1Poset fig1Ex9Tol2`. -/
theorem fig1Ex18C1_lt_fig1Ex18C2_lt_fig1Ex18C3 :
    fig1Ex18C1 < fig1Ex18C2 ∧ fig1Ex18C2 < fig1Ex18C3 := by
  rw [← fig1QuotientEx9Tol2OrderIsoFin3.lt_iff_lt, ← fig1QuotientEx9Tol2OrderIsoFin3.lt_iff_lt,
    fig1QuotientEx9Tol2OrderIsoFin3_apply_C1, fig1QuotientEx9Tol2OrderIsoFin3_apply_C2,
    fig1QuotientEx9Tol2OrderIsoFin3_apply_C3]; decide

end Fig1ChainQuotients

/-! ### Non-Congruence Lattice Quotient Witness (`Fin 3`) -/

section Fin3NonCongruenceLatticeQuotient

/-- Overlapping two-interval tolerance `{0, 1}² ∪ {1, 2}²` on the three-element chain `Fin 3`. -/
def fin3ChainTol : Set (Fin 3 × Fin 3) := blockSq {0, 1} ∪ blockSq {1, 2}

/-- Unfolding equation for `fin3ChainTol`. -/
theorem fin3ChainTol_def : fin3ChainTol = blockSq {0, 1} ∪ blockSq {1, 2} := by rfl

/-- Pair-membership characterization for `fin3ChainTol`. -/
@[simp] theorem mem_fin3ChainTol_iff {x y : Fin 3} :
    (x, y) ∈ fin3ChainTol ↔
      (x ∈ ({0, 1} : Set (Fin 3)) ∧ y ∈ ({0, 1} : Set (Fin 3))) ∨
        (x ∈ ({1, 2} : Set (Fin 3)) ∧ y ∈ ({1, 2} : Set (Fin 3))) := by rfl

/-- `fin3ChainTol` is a tolerance on the lattice `Fin 3`. -/
theorem fin3ChainTol_mem_tol : fin3ChainTol ∈ tol (Fin 3) := by
  rw [mem_tol_iff, isTolerance_iff_isLatticeTolerance]
  refine isLatticeTolerance_mk
    (isRelRefl_def.mpr fun x ↦ by
      simp only [mem_fin3ChainTol_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; revert x; decide)
    (isRelSymm_def.mpr fun x y h ↦ by
      simp only [mem_fin3ChainTol_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
      revert x y h; decide)
    (fun x y z u hxy hzu ↦ by
      simp only [mem_fin3ChainTol_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hxy hzu ⊢
      revert x y z u hxy hzu; decide)
    (fun x y z u hxy hzu ↦ by
      simp only [mem_fin3ChainTol_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hxy hzu ⊢
      revert x y z u hxy hzu; decide)

/-- `fin3ChainTol` is not a congruence on `Fin 3`. -/
theorem fin3ChainTol_notMem_con : fin3ChainTol ∉ con (Fin 3) := by
  intro hcon; rw [mem_con_iff, isCongruence_def, isRelTrans_def] at hcon
  have h02 : ((0 : Fin 3), (2 : Fin 3)) ∈ fin3ChainTol :=
    hcon.2 (by simp : ((0 : Fin 3), (1 : Fin 3)) ∈ fin3ChainTol)
      (by simp : ((1 : Fin 3), (2 : Fin 3)) ∈ fin3ChainTol)
  simp at h02

/-- `fin3ChainTol` is a non-trivial tolerance on `Fin 3`. -/
theorem isNontrivialTolerance_fin3ChainTol : isNontrivialTolerance fin3ChainTol := by
  rw [isNontrivialTolerance_def]
  refine ⟨fin3ChainTol_mem_tol, fun hdiag ↦ ?_, fun huniv ↦ ?_⟩
  · have h01 : ((0 : Fin 3), (1 : Fin 3)) ∈ diagRel (Fin 3) :=
      hdiag ▸ (by simp : ((0 : Fin 3), (1 : Fin 3)) ∈ fin3ChainTol)
    simp at h01
  · have h02 : ((0 : Fin 3), (2 : Fin 3)) ∈ fin3ChainTol := huniv ▸ Set.mem_univ _; simp at h02

/-- The blocks of `fin3ChainTol` on `Fin 3` are `{0, 1}` and `{1, 2}`. -/
theorem blocks_fin3ChainTol_eq : blocks (Fin 3) fin3ChainTol = {{0, 1}, {1, 2}} :=
  blocks_blockSq_union_eq_pair fin3ChainTol_def
    (fun h ↦ by have h0 := h (by simp : (0 : Fin 3) ∈ _); simp at h0)
    (fun h ↦ by have h2 := h (by simp : (2 : Fin 3) ∈ _); simp at h2)

/-- Lower block `{0, 1}` of Czédli's quotient lattice `QuotientLattice (Fin 3) fin3ChainTol`. -/
def fin3LatticeB1 : QuotientLattice (Fin 3) fin3ChainTol fin3ChainTol_mem_tol :=
  ⟨{0, 1}, by
    exact isBlock_left_of_blockSq_union fin3ChainTol_def
      (fun h ↦ by have h0 := h (by simp : (0 : Fin 3) ∈ _); simp at h0)⟩

/-- Underlying carrier set of `fin3LatticeB1`. -/
@[simp] theorem fin3LatticeB1_carrier : fin3LatticeB1.carrier = {0, 1} := by rfl

/-- Upper block `{1, 2}` of Czédli's quotient lattice `QuotientLattice (Fin 3) fin3ChainTol`. -/
def fin3LatticeB2 : QuotientLattice (Fin 3) fin3ChainTol fin3ChainTol_mem_tol :=
  ⟨{1, 2}, by
    exact isBlock_right_of_blockSq_union fin3ChainTol_def
      (fun h ↦ by have h2 := h (by simp : (2 : Fin 3) ∈ _); simp at h2)⟩

/-- Underlying carrier set of `fin3LatticeB2`. -/
@[simp] theorem fin3LatticeB2_carrier : fin3LatticeB2.carrier = {1, 2} := by rfl
private def fin3PosetB1 : QuotientPoset (Fin 3) fin3ChainTol fin3ChainTol_mem_tol :=
  ⟨{0, 1}, fin3LatticeB1.isBlock_carrier⟩
private def fin3PosetB2 : QuotientPoset (Fin 3) fin3ChainTol fin3ChainTol_mem_tol :=
  ⟨{1, 2}, fin3LatticeB2.isBlock_carrier⟩
private def fin3PosetMap : Fin 2 → QuotientPoset (Fin 3) fin3ChainTol fin3ChainTol_mem_tol
  | ⟨0, _⟩ => fin3PosetB1 | ⟨1, _⟩ => fin3PosetB2
private lemma fin3PosetMap_zero_icc :
    (fin3PosetMap 0).carrier = Set.Icc (0 : Fin 3) (1 : Fin 3) := by
  ext x; simp only [fin3PosetMap, fin3PosetB1, Set.mem_Icc, Set.mem_insert_iff,
    Set.mem_singleton_iff]; revert x; decide
private lemma fin3PosetMap_one_icc :
    (fin3PosetMap 1).carrier = Set.Icc (1 : Fin 3) (2 : Fin 3) := by
  ext x; simp only [fin3PosetMap, fin3PosetB2, Set.mem_Icc, Set.mem_insert_iff,
    Set.mem_singleton_iff]; revert x; decide
private noncomputable def fin3QuotientPosetIsoFin2 :
    QuotientPoset (Fin 3) fin3ChainTol fin3ChainTol_mem_tol ≃o Fin 2 :=
  quotientOrderIsoOfMap fin3PosetMap
    (fun B hB ↦ by
      rw [blocks_fin3ChainTol_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hB
      rcases hB with rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩])
    (quotientOrderIso_fin2_hle fin3PosetMap
      (quotientPoset_lt_of_icc (by decide) (by decide)
        fin3PosetMap_zero_icc fin3PosetMap_one_icc (by decide) (by decide)))

/-- Explicit order isomorphism between Czédli's quotient lattice
`QuotientLattice (Fin 3) fin3ChainTol` and `Fin 2`, sending `{0, 1}` to `0` and `{1, 2}` to `1`. -/
noncomputable def fin3QuotientLatticeOrderIsoFin2 :
    QuotientLattice (Fin 3) fin3ChainTol fin3ChainTol_mem_tol ≃o Fin 2 :=
  (quotientLatticeOrderIsoQuotientPoset fin3ChainTol_mem_tol).trans fin3QuotientPosetIsoFin2

/-- `fin3QuotientLatticeOrderIsoFin2` sends `fin3LatticeB1` to `0`. -/
@[simp] theorem fin3QuotientLatticeOrderIsoFin2_apply_B1 :
    fin3QuotientLatticeOrderIsoFin2 fin3LatticeB1 = 0 := by
  have heq :
      quotientLatticeOrderIsoQuotientPoset fin3ChainTol_mem_tol fin3LatticeB1 = fin3PosetB1 :=
    QuotientPoset.ext (carrier_quotientLatticeOrderIsoQuotientPoset_apply fin3LatticeB1)
  change fin3QuotientPosetIsoFin2
    (quotientLatticeOrderIsoQuotientPoset fin3ChainTol_mem_tol fin3LatticeB1) = 0
  rw [heq]; exact fin3QuotientPosetIsoFin2.apply_symm_apply 0

/-- `fin3QuotientLatticeOrderIsoFin2` sends `fin3LatticeB2` to `1`. -/
@[simp] theorem fin3QuotientLatticeOrderIsoFin2_apply_B2 :
    fin3QuotientLatticeOrderIsoFin2 fin3LatticeB2 = 1 := by
  have heq :
      quotientLatticeOrderIsoQuotientPoset fin3ChainTol_mem_tol fin3LatticeB2 = fin3PosetB2 :=
    QuotientPoset.ext (carrier_quotientLatticeOrderIsoQuotientPoset_apply fin3LatticeB2)
  change fin3QuotientPosetIsoFin2
    (quotientLatticeOrderIsoQuotientPoset fin3ChainTol_mem_tol fin3LatticeB2) = 1
  rw [heq]; exact fin3QuotientPosetIsoFin2.apply_symm_apply 1

/-- In `QuotientLattice (Fin 3) fin3ChainTol`, `fin3LatticeB1` lies strictly below `fin3LatticeB2`,
with `fin3LatticeB1 ⊔ fin3LatticeB2 = fin3LatticeB2` and
`fin3LatticeB1 ⊓ fin3LatticeB2 = fin3LatticeB1`. -/
theorem fin3LatticeB1_lt_and_sup_inf :
    fin3LatticeB1 < fin3LatticeB2 ∧
      fin3LatticeB1 ⊔ fin3LatticeB2 = fin3LatticeB2 ∧
      fin3LatticeB1 ⊓ fin3LatticeB2 = fin3LatticeB1 := by
  have hlt : fin3LatticeB1 < fin3LatticeB2 := by
    rw [← fin3QuotientLatticeOrderIsoFin2.lt_iff_lt,
      fin3QuotientLatticeOrderIsoFin2_apply_B1, fin3QuotientLatticeOrderIsoFin2_apply_B2]; decide
  exact ⟨hlt, sup_eq_right.mpr hlt.le, inf_eq_left.mpr hlt.le⟩

end Fin3NonCongruenceLatticeQuotient

/-! ### Iterated Quotient Order Isomorphism on `Fig2Poset` -/

section Fig2IteratedIsomorphism

/-- Congruence `{zero, a}² ∪ {b, c}² ∪ {d}²` on `Fig2Poset`. -/
def fig2Ex16S : Set (Fig2Poset × Fig2Poset) :=
  blockSq {.zero, .a} ∪ blockSq {.b, .c} ∪ blockSq {.d}

/-- Unfolding equation for `fig2Ex16S`. -/
theorem fig2Ex16S_def :
    fig2Ex16S = blockSq {.zero, .a} ∪ blockSq {.b, .c} ∪ blockSq {.d} := by rfl

/-- Pair-membership characterization for `fig2Ex16S`. -/
@[simp] theorem mem_fig2Ex16S_iff {x y : Fig2Poset} :
    (x, y) ∈ fig2Ex16S ↔
      (x ∈ ({.zero, .a} : Set Fig2Poset) ∧ y ∈ ({.zero, .a} : Set Fig2Poset)) ∨
        (x ∈ ({.b, .c} : Set Fig2Poset) ∧ y ∈ ({.b, .c} : Set Fig2Poset)) ∨
        (x = .d ∧ y = .d) := by
  simp only [fig2Ex16S_def, Set.mem_union, mem_blockSq_iff, Set.mem_singleton_iff, or_assoc]
private def fig2Ex16SCls : Fig2Poset → Fin 3
  | .zero | .a => 0 | .b | .c => 1 | .d => 2
private def fig2Ex16SLo : Fin 3 → Fig2Poset
  | ⟨0, _⟩ => .zero | ⟨1, _⟩ => .b | ⟨2, _⟩ => .d
private def fig2Ex16SHi : Fin 3 → Fig2Poset
  | ⟨0, _⟩ => .a | ⟨1, _⟩ => .c | ⟨2, _⟩ => .d
private def fig2Tol3Cls : Fig2Poset → Fin 2
  | .zero | .a | .b | .c => 0 | .d => 1
private def fig2Ex16Factor : Fin 3 → Fin 2
  | ⟨0, _⟩ | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1
private lemma mem_fig2Ex16S_iff_cls (x y : Fig2Poset) :
    (x, y) ∈ fig2Ex16S ↔ fig2Ex16SCls x = fig2Ex16SCls y := by
  simp only [mem_fig2Ex16S_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; revert x y; decide
private lemma mem_fig2Tol3_iff_cls (x y : Fig2Poset) :
    (x, y) ∈ fig2Tol3 ↔ fig2Tol3Cls x = fig2Tol3Cls y := by
  simp only [mem_fig2Tol3_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; revert x y; decide
private lemma fig2Ex16SCls_surjective : Function.Surjective fig2Ex16SCls :=
  forall_fin3 (fun i ↦ ∃ x, fig2Ex16SCls x = i) ⟨.zero, rfl⟩ ⟨.b, rfl⟩ ⟨.d, rfl⟩
private lemma fig2Tol3Cls_surjective : Function.Surjective fig2Tol3Cls :=
  forall_fin2 (fun i ↦ ∃ x, fig2Tol3Cls x = i) ⟨.zero, rfl⟩ ⟨.d, rfl⟩

/-- `fig2Ex16S` is a congruence on `Fig2Poset`. -/
theorem fig2Ex16S_mem_con : fig2Ex16S ∈ con Fig2Poset := by
  refine mem_con_of_interval_kernel fig2Ex16SCls fig2Ex16SLo fig2Ex16SHi max min
    mem_fig2Ex16S_iff_cls (fun x ↦ by revert x; decide) (fun x ↦ by revert x; decide)
    (fun x z w hw ↦ ?_) (fun x z m hm ↦ ?_)
  · rcases fig2Poset_isLUB_pair_iff.mp hw with ⟨h, hw_eq⟩ | ⟨h, hw_eq⟩ <;>
      (rw [hw_eq]; clear hw hw_eq; revert x z h; decide)
  · rcases fig2Poset_isGLB_pair_iff.mp hm with
      ⟨h, hm_eq⟩ | ⟨h, hm_eq⟩ | ⟨⟨hx, hz⟩ | ⟨hx, hz⟩, hm_eq⟩
    · rw [hm_eq]; clear hm hm_eq; revert x z h; decide
    · rw [hm_eq]; clear hm hm_eq; revert x z h; decide
    · rw [hm_eq, hx, hz]; decide
    · rw [hm_eq, hx, hz]; decide

/-- `fig2Ex16S` is a tolerance on `Fig2Poset`. -/
theorem fig2Ex16S_mem_tol : fig2Ex16S ∈ tol Fig2Poset :=
  mem_tol_of_mem_con fig2Ex16S_mem_con
private lemma fig2Ex16SFiber_eq :
    ∀ i : Fin 3, fin3Fun {.zero, .a} {.b, .c} {.d} i = {y | fig2Ex16SCls y = i} :=
  eq_fin3_fibers fig2Ex16SCls _ _ _
    (by ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]; revert y; decide)
    (by ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]; revert y; decide)
    (by ext y; simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]; revert y; decide)

/-- The blocks of `fig2Ex16S` on `Fig2Poset` are `{zero, a}`, `{b, c}`, and `{d}`. -/
theorem blocks_fig2Ex16S_eq :
    blocks Fig2Poset fig2Ex16S = {{.zero, .a}, {.b, .c}, {.d}} :=
  blocks_fin3_eq fig2Ex16SCls mem_fig2Ex16S_iff_cls fig2Ex16SCls_surjective _ _ _
    (fig2Ex16SFiber_eq 0) (fig2Ex16SFiber_eq 1) (fig2Ex16SFiber_eq 2)

/-- The blocks of `fig2Tol3` on `Fig2Poset` are `{zero, a, b, c}` and `{d}`. -/
theorem blocks_fig2Tol3_eq :
    blocks Fig2Poset fig2Tol3 = {{.zero, .a, .b, .c}, {.d}} :=
  blocks_blockSq_union_eq_pair fig2Tol3_def
    (fun h ↦ by have h0 := h (by simp : Fig2Poset.zero ∈ _); simp at h0)
    (fun h ↦ by have hd := h (by simp : Fig2Poset.d ∈ _); simp at hd)

/-- `fig2Ex16S` refines `fig2Tol3` under the tolerance ordering `tolLe`. -/
theorem tolLe_fig2Ex16S_fig2Tol3 : tolLe fig2Ex16S fig2Tol3 :=
  tolLe_of_kernel_factor fig2Ex16SCls fig2Tol3Cls fig2Ex16Factor
    mem_fig2Ex16S_iff_cls mem_fig2Tol3_iff_cls (fun x ↦ by revert x; decide)

/-- Bottom block `{zero, a}` of `QuotientPoset Fig2Poset fig2Ex16S`. -/
def fig2Ex16B1 : QuotientPoset Fig2Poset fig2Ex16S fig2Ex16S_mem_tol :=
  ⟨{.zero, .a}, by
    exact isBlock_fiber_of_kernel mem_fig2Ex16S_iff_cls .zero (fig2Ex16SFiber_eq 0)⟩

/-- Underlying carrier set of `fig2Ex16B1`. -/
@[simp] theorem fig2Ex16B1_carrier : fig2Ex16B1.carrier = {.zero, .a} := by rfl

/-- Left upper block `{b, c}` of `QuotientPoset Fig2Poset fig2Ex16S`. -/
def fig2Ex16B2 : QuotientPoset Fig2Poset fig2Ex16S fig2Ex16S_mem_tol :=
  ⟨{.b, .c}, by exact isBlock_fiber_of_kernel mem_fig2Ex16S_iff_cls .b (fig2Ex16SFiber_eq 1)⟩

/-- Underlying carrier set of `fig2Ex16B2`. -/
@[simp] theorem fig2Ex16B2_carrier : fig2Ex16B2.carrier = {.b, .c} := by rfl

/-- Right upper singleton block `{d}` of `QuotientPoset Fig2Poset fig2Ex16S`. -/
def fig2Ex16B3 : QuotientPoset Fig2Poset fig2Ex16S fig2Ex16S_mem_tol :=
  ⟨{.d}, by exact isBlock_fiber_of_kernel mem_fig2Ex16S_iff_cls .d (fig2Ex16SFiber_eq 2)⟩

/-- Underlying carrier set of `fig2Ex16B3`. -/
@[simp] theorem fig2Ex16B3_carrier : fig2Ex16B3.carrier = {.d} := by rfl
private def fig2Ex16SMap : Fin 3 → QuotientPoset Fig2Poset fig2Ex16S fig2Ex16S_mem_tol
  | ⟨0, _⟩ => fig2Ex16B1 | ⟨1, _⟩ => fig2Ex16B2 | ⟨2, _⟩ => fig2Ex16B3
private lemma fig2Ex16SMap_carrier_eq :
    ∀ i : Fin 3, (fig2Ex16SMap i).carrier = {y : Fig2Poset | fig2Ex16SCls y = i} :=
  forall_fin3 (fun i ↦ (fig2Ex16SMap i).carrier = {y : Fig2Poset | fig2Ex16SCls y = i})
    (fig2Ex16SFiber_eq 0) (fig2Ex16SFiber_eq 1) (fig2Ex16SFiber_eq 2)
private lemma fig2Ex16SMap_carrier_icc :
    ∀ i : Fin 3, (fig2Ex16SMap i).carrier = Set.Icc (fig2Ex16SLo i) (fig2Ex16SHi i) :=
  forall_fin3 (fun i ↦ (fig2Ex16SMap i).carrier = Set.Icc (fig2Ex16SLo i) (fig2Ex16SHi i))
    (by ext x; simp only [fig2Ex16SMap, fig2Ex16B1_carrier, fig2Ex16SLo, fig2Ex16SHi,
      Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; revert x; decide)
    (by ext x; simp only [fig2Ex16SMap, fig2Ex16B2_carrier, fig2Ex16SLo, fig2Ex16SHi,
      Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; revert x; decide)
    (by ext x; simp only [fig2Ex16SMap, fig2Ex16B3_carrier, fig2Ex16SLo, fig2Ex16SHi,
      Set.mem_Icc, Set.mem_singleton_iff]; revert x; decide)
private lemma fig2Ex16SLo_le_hi (i : Fin 3) : fig2Ex16SLo i ≤ fig2Ex16SHi i := by revert i; decide

/-- In `QuotientPoset Fig2Poset fig2Ex16S`, `fig2Ex16B1` lies strictly below `fig2Ex16B2`. -/
theorem fig2Ex16B1_lt_fig2Ex16B2 : fig2Ex16B1 < fig2Ex16B2 :=
  quotientPoset_lt_of_icc (fig2Ex16SLo_le_hi 0) (fig2Ex16SLo_le_hi 1)
    (fig2Ex16SMap_carrier_icc 0) (fig2Ex16SMap_carrier_icc 1) (by decide) (by decide)

/-- In `QuotientPoset Fig2Poset fig2Ex16S`, `fig2Ex16B1` lies strictly below `fig2Ex16B3`. -/
theorem fig2Ex16B1_lt_fig2Ex16B3 : fig2Ex16B1 < fig2Ex16B3 :=
  quotientPoset_lt_of_icc (fig2Ex16SLo_le_hi 0) (fig2Ex16SLo_le_hi 2)
    (fig2Ex16SMap_carrier_icc 0) (fig2Ex16SMap_carrier_icc 2) (by decide) (by decide)

/-- In `QuotientPoset Fig2Poset fig2Ex16S`, `fig2Ex16B2` is not below `fig2Ex16B3`. -/
theorem not_fig2Ex16B2_le_fig2Ex16B3 : ¬ fig2Ex16B2 ≤ fig2Ex16B3 := by
  change ¬ fig2Ex16SMap 1 ≤ fig2Ex16SMap 2
  rw [quotientPoset_le_iff_of_icc (fig2Ex16SLo_le_hi 1) (fig2Ex16SLo_le_hi 2)
    (fig2Ex16SMap_carrier_icc 1) (fig2Ex16SMap_carrier_icc 2)]; decide

/-- In `QuotientPoset Fig2Poset fig2Ex16S`, `fig2Ex16B3` is not below `fig2Ex16B2`. -/
theorem not_fig2Ex16B3_le_fig2Ex16B2 : ¬ fig2Ex16B3 ≤ fig2Ex16B2 := by
  change ¬ fig2Ex16SMap 2 ≤ fig2Ex16SMap 1
  rw [quotientPoset_le_iff_of_icc (fig2Ex16SLo_le_hi 2) (fig2Ex16SLo_le_hi 1)
    (fig2Ex16SMap_carrier_icc 2) (fig2Ex16SMap_carrier_icc 1)]; decide

/-- Four-element block `{zero, a, b, c}` of `QuotientPoset Fig2Poset fig2Tol3`. -/
def fig2Ex16C1 : QuotientPoset Fig2Poset fig2Tol3 fig2Tol3_mem_tol :=
  ⟨{.zero, .a, .b, .c}, by
    exact isBlock_left_of_blockSq_union fig2Tol3_def
      (fun h ↦ by have h0 := h (by simp : Fig2Poset.zero ∈ _); simp at h0)⟩

/-- Underlying carrier set of `fig2Ex16C1`. -/
@[simp] theorem fig2Ex16C1_carrier : fig2Ex16C1.carrier = {.zero, .a, .b, .c} := by rfl

/-- Singleton block `{d}` of `QuotientPoset Fig2Poset fig2Tol3`. -/
def fig2Ex16C2 : QuotientPoset Fig2Poset fig2Tol3 fig2Tol3_mem_tol :=
  ⟨{.d}, by
    exact isBlock_right_of_blockSq_union fig2Tol3_def
      (fun h ↦ by have hd := h (by simp : Fig2Poset.d ∈ _); simp at hd)⟩

/-- Underlying carrier set of `fig2Ex16C2`. -/
@[simp] theorem fig2Ex16C2_carrier : fig2Ex16C2.carrier = {.d} := by rfl
private lemma fig2Ex16C1_carrier_eq_icc :
    fig2Ex16C1.carrier = Set.Icc Fig2Poset.zero Fig2Poset.c := by
  ext x; simp only [fig2Ex16C1_carrier, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x; decide
private lemma fig2Ex16C2_carrier_eq_icc :
    fig2Ex16C2.carrier = Set.Icc Fig2Poset.d Fig2Poset.d := by
  ext x; simp only [fig2Ex16C2_carrier, Set.mem_Icc, Set.mem_singleton_iff]; revert x; decide

/-- The two blocks `fig2Ex16C1` and `fig2Ex16C2` of `QuotientPoset Fig2Poset fig2Tol3` are
distinct. -/
theorem fig2Ex16C1_ne_fig2Ex16C2 : fig2Ex16C1 ≠ fig2Ex16C2 := fun h ↦ by
  have hd : Fig2Poset.d ∈ fig2Ex16C1.carrier := by rw [h]; simp
  simp at hd

/-- In `QuotientPoset Fig2Poset fig2Tol3`, `fig2Ex16C1` is not below `fig2Ex16C2`. -/
theorem not_fig2Ex16C1_le_fig2Ex16C2 : ¬ fig2Ex16C1 ≤ fig2Ex16C2 := by
  rw [quotientPoset_le_iff_of_icc (by decide) (by decide)
    fig2Ex16C1_carrier_eq_icc fig2Ex16C2_carrier_eq_icc]; decide

/-- In `QuotientPoset Fig2Poset fig2Tol3`, `fig2Ex16C2` is not below `fig2Ex16C1`. -/
theorem not_fig2Ex16C2_le_fig2Ex16C1 : ¬ fig2Ex16C2 ≤ fig2Ex16C1 := by
  rw [quotientPoset_le_iff_of_icc (by decide) (by decide)
    fig2Ex16C2_carrier_eq_icc fig2Ex16C1_carrier_eq_icc]; decide
private inductive VThreePoset | b1 | b2 | b3 deriving DecidableEq
private instance instFintypeVThreePoset : Fintype VThreePoset :=
  ⟨{.b1, .b2, .b3}, fun x ↦ by cases x <;> simp⟩
private def vThreeCode : VThreePoset → Bool × Bool
  | .b1 => (false, false) | .b2 => (true, false) | .b3 => (false, true)
private instance instPartialOrderVThreePoset : PartialOrder VThreePoset where
  le x y := vThreeCode x ≤ vThreeCode y
  le_refl _ := le_rfl; le_trans _ _ _ := le_trans
  le_antisymm x y h₁ h₂ := by revert x y h₁ h₂; decide
private instance instDecidableRelLeVThreePoset :
    DecidableRel (· ≤ · : VThreePoset → VThreePoset → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (vThreeCode x ≤ vThreeCode y))
private def vThreeToFin3 : VThreePoset → Fin 3 | .b1 => 0 | .b2 => 1 | .b3 => 2
private noncomputable def fig2Ex16QuotientSOrderIsoVThree :
    QuotientPoset Fig2Poset fig2Ex16S fig2Ex16S_mem_tol ≃o VThreePoset :=
  quotientOrderIsoOfMap (fun v ↦ fig2Ex16SMap (vThreeToFin3 v))
    (fun B hB ↦ by
      rw [blocks_fig2Ex16S_eq, Set.mem_insert_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hB
      rcases hB with rfl | rfl | rfl; exacts [⟨.b1, rfl⟩, ⟨.b2, rfl⟩, ⟨.b3, rfl⟩])
    (fun v₁ v₂ ↦ by
      rw [quotientPoset_le_iff_of_icc (fig2Ex16SLo_le_hi (vThreeToFin3 v₁))
        (fig2Ex16SLo_le_hi (vThreeToFin3 v₂)) (fig2Ex16SMap_carrier_icc (vThreeToFin3 v₁))
        (fig2Ex16SMap_carrier_icc (vThreeToFin3 v₂))]; revert v₁ v₂; decide)
private def vThreeRel : Set (VThreePoset × VThreePoset) := blockSq {.b1, .b2} ∪ blockSq {.b3}
private def vThreeRelCls : VThreePoset → Fin 2 | .b1 | .b2 => 0 | .b3 => 1
private def vThreeRelLo : Fin 2 → VThreePoset | ⟨0, _⟩ => .b1 | ⟨1, _⟩ => .b3
private def vThreeRelHi : Fin 2 → VThreePoset | ⟨0, _⟩ => .b2 | ⟨1, _⟩ => .b3
private lemma vThreeRel_mem_con : vThreeRel ∈ con VThreePoset := by
  refine mem_con_of_interval_kernel vThreeRelCls vThreeRelLo vThreeRelHi max min
    (fun x y ↦ by
      simp only [vThreeRel, Set.mem_union, mem_blockSq_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]; revert x y; decide)
    (fun x ↦ by revert x; decide) (fun x ↦ by revert x; decide)
    (fun x z w hw ↦ by
      have h₁ : x ≤ w := hw.1 (Or.inl rfl); have h₂ : z ≤ w := hw.1 (Or.inr rfl)
      have h₃ : ∀ u : VThreePoset, x ≤ u → z ≤ u → w ≤ u :=
        fun u hxu hzu ↦ hw.2 (by rintro t (rfl | rfl) <;> assumption)
      clear hw; revert x z w h₁ h₂ h₃; decide)
    (fun x z m hm ↦ by
      have h₁ : m ≤ x := hm.1 (Or.inl rfl); have h₂ : m ≤ z := hm.1 (Or.inr rfl)
      have h₃ : ∀ l : VThreePoset, l ≤ x → l ≤ z → l ≤ m :=
        fun l hlx hlz ↦ hm.2 (by rintro t (rfl | rfl) <;> assumption)
      clear hm; revert x z m h₁ h₂ h₃; decide)
private lemma mem_quotientRel_fig2Ex16_iff_vThreeRel
    (X Y : QuotientPoset Fig2Poset fig2Ex16S fig2Ex16S_mem_tol) :
    (X, Y) ∈ quotientRel fig2Ex16S_mem_tol fig2Tol3 ↔
      (fig2Ex16QuotientSOrderIsoVThree X, fig2Ex16QuotientSOrderIsoVThree Y) ∈ vThreeRel := by
  let e := fig2Ex16QuotientSOrderIsoVThree
  have hsymm : ∀ v : VThreePoset, e.symm v = fig2Ex16SMap (vThreeToFin3 v) := fun _ ↦ rfl
  refine rel_iff_of_orderIso_symm e
    (P₁ := fun x y ↦ (x, y) ∈ quotientRel fig2Ex16S_mem_tol fig2Tol3)
    (P₂ := fun x y ↦ (e x, e y) ∈ vThreeRel) (fun v₁ v₂ ↦ ?_) X Y
  rw [e.apply_symm_apply, e.apply_symm_apply, hsymm v₁, hsymm v₂,
    mem_quotientRel_of_kernel_factor fig2Ex16SCls fig2Tol3Cls fig2Ex16Factor
      fig2Ex16SCls_surjective fig2Tol3Cls_surjective mem_fig2Tol3_iff_cls
      (fun x ↦ by revert x; decide) fig2Ex16SMap fig2Ex16SMap_carrier_eq]
  simp only [vThreeRel, Set.mem_union, mem_blockSq_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert v₁ v₂; decide

/-- Explicit block decomposition `{B₁, B₂}² ∪ {B₃}²` of the quotient relation
`quotientRel fig2Ex16S_mem_tol fig2Tol3`. -/
theorem quotientRel_fig2Ex16_eq :
    quotientRel fig2Ex16S_mem_tol fig2Tol3 =
      blockSq {fig2Ex16B1, fig2Ex16B2} ∪ blockSq {fig2Ex16B3} := by
  let e := fig2Ex16QuotientSOrderIsoVThree
  refine rel_eq_of_orderIso_symm e fun v₁ v₂ ↦ ?_
  rw [mem_quotientRel_fig2Ex16_iff_vThreeRel, e.apply_symm_apply, e.apply_symm_apply]
  change (v₁, v₂) ∈ vThreeRel ↔
    (e.symm v₁, e.symm v₂) ∈ blockSq {e.symm .b1, e.symm .b2} ∪ blockSq {e.symm .b3}
  simp only [vThreeRel, Set.mem_union, mem_blockSq_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    e.symm.injective.eq_iff]

/-- `quotientRel fig2Ex16S_mem_tol fig2Tol3` satisfies the poset tolerance conditions
`posetToleranceConds` on `QuotientPoset Fig2Poset fig2Ex16S`. -/
theorem posetToleranceConds_fig2Ex16_quotientRel :
    posetToleranceConds (quotientRel fig2Ex16S_mem_tol fig2Tol3) :=
  posetToleranceConds_of_orderIso fig2Ex16QuotientSOrderIsoVThree
    mem_quotientRel_fig2Ex16_iff_vThreeRel
    (isTolerance_conds (mem_tol_iff.mp (mem_tol_of_mem_con vThreeRel_mem_con)))

/-- `quotientRel fig2Ex16S_mem_tol fig2Tol3` is a tolerance on
`QuotientPoset Fig2Poset fig2Ex16S`. -/
theorem fig2Ex16_quotientRel_mem_tol :
    quotientRel fig2Ex16S_mem_tol fig2Tol3 ∈
      tol (QuotientPoset Fig2Poset fig2Ex16S fig2Ex16S_mem_tol) :=
  quotientRel_mem_tol fig2Ex16S_mem_tol tolLe_fig2Ex16S_fig2Tol3
    posetToleranceConds_fig2Ex16_quotientRel
private lemma subblocksSet_fig2Ex16_eq {j : Fin 2} {C : Set Fig2Poset}
    {A : Set (QuotientPoset Fig2Poset fig2Ex16S fig2Ex16S_mem_tol)}
    (hC : C = {y : Fig2Poset | fig2Tol3Cls y = j})
    (hA : ∀ v : VThreePoset,
      fig2Ex16Factor (vThreeToFin3 v) = j ↔ fig2Ex16QuotientSOrderIsoVThree.symm v ∈ A) :
    subblocksSet fig2Ex16S_mem_tol C = A :=
  set_eq_of_orderIso_symm fig2Ex16QuotientSOrderIsoVThree fun v ↦
    (mem_subblocksSet_of_kernel_factor fig2Ex16SCls fig2Tol3Cls fig2Ex16Factor
      fig2Ex16SCls_surjective (fun x ↦ by revert x; decide) fig2Ex16SMap fig2Ex16SMap_carrier_eq
      hC).trans (hA v)
private lemma subblocksSet_fig2Ex16_C1 :
    subblocksSet fig2Ex16S_mem_tol fig2Ex16C1.carrier = {fig2Ex16B1, fig2Ex16B2} := by
  let e := fig2Ex16QuotientSOrderIsoVThree
  refine subblocksSet_fig2Ex16_eq (j := 0) (by
    ext y; simp only [fig2Ex16C1_carrier, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]; revert y; decide) fun v ↦ ?_
  change fig2Ex16Factor (vThreeToFin3 v) = 0 ↔ e.symm v ∈ ({e.symm .b1, e.symm .b2} : Set _)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, e.symm.injective.eq_iff]; revert v; decide
private lemma subblocksSet_fig2Ex16_C2 :
    subblocksSet fig2Ex16S_mem_tol fig2Ex16C2.carrier = {fig2Ex16B3} := by
  let e := fig2Ex16QuotientSOrderIsoVThree
  refine subblocksSet_fig2Ex16_eq (j := 1) (by
    ext y; simp only [fig2Ex16C2_carrier, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    revert y; decide) fun v ↦ ?_
  change fig2Ex16Factor (vThreeToFin3 v) = 1 ↔ e.symm v ∈ ({e.symm .b3} : Set _)
  simp only [Set.mem_singleton_iff, e.symm.injective.eq_iff]; revert v; decide

/-- First block `{B₁, B₂}` of the iterated quotient poset `(P / S) / (T / S)` on `Fig2Poset`. -/
def fig2Ex16D1 :
    QuotientPoset (QuotientPoset Fig2Poset fig2Ex16S fig2Ex16S_mem_tol)
      (quotientRel fig2Ex16S_mem_tol fig2Tol3) fig2Ex16_quotientRel_mem_tol :=
  ⟨{fig2Ex16B1, fig2Ex16B2}, subblocksSet_fig2Ex16_C1 ▸
    isBlock_subblocksSet fig2Ex16S_mem_tol tolLe_fig2Ex16S_fig2Tol3 fig2Ex16C1.carrier_mem_blocks⟩

/-- Underlying carrier set of `fig2Ex16D1`. -/
@[simp] theorem fig2Ex16D1_carrier : fig2Ex16D1.carrier = {fig2Ex16B1, fig2Ex16B2} := by rfl

/-- Second block `{B₃}` of the iterated quotient poset `(P / S) / (T / S)` on `Fig2Poset`. -/
def fig2Ex16D2 :
    QuotientPoset (QuotientPoset Fig2Poset fig2Ex16S fig2Ex16S_mem_tol)
      (quotientRel fig2Ex16S_mem_tol fig2Tol3) fig2Ex16_quotientRel_mem_tol :=
  ⟨{fig2Ex16B3}, subblocksSet_fig2Ex16_C2 ▸
    isBlock_subblocksSet fig2Ex16S_mem_tol tolLe_fig2Ex16S_fig2Tol3 fig2Ex16C2.carrier_mem_blocks⟩

/-- Underlying carrier set of `fig2Ex16D2`. -/
@[simp] theorem fig2Ex16D2_carrier : fig2Ex16D2.carrier = {fig2Ex16B3} := by rfl

/-- `iteratedQuotientOrderHom` maps `fig2Ex16D1` to `fig2Ex16C1`. -/
theorem iteratedQuotientOrderHom_fig2Ex16_D1 :
    iteratedQuotientOrderHom fig2Ex16S_mem_con fig2Tol3_mem_con tolLe_fig2Ex16S_fig2Tol3
      fig2Ex16_quotientRel_mem_tol fig2Ex16D1 = fig2Ex16C1 :=
  iteratedQuotientOrderHom_apply_of_subblocksSet fig2Ex16S_mem_con fig2Tol3_mem_con
    tolLe_fig2Ex16S_fig2Tol3 fig2Ex16_quotientRel_mem_tol subblocksSet_fig2Ex16_C1.symm

/-- `iteratedQuotientOrderHom` maps `fig2Ex16D2` to `fig2Ex16C2`. -/
theorem iteratedQuotientOrderHom_fig2Ex16_D2 :
    iteratedQuotientOrderHom fig2Ex16S_mem_con fig2Tol3_mem_con tolLe_fig2Ex16S_fig2Tol3
      fig2Ex16_quotientRel_mem_tol fig2Ex16D2 = fig2Ex16C2 :=
  iteratedQuotientOrderHom_apply_of_subblocksSet fig2Ex16S_mem_con fig2Tol3_mem_con
    tolLe_fig2Ex16S_fig2Tol3 fig2Ex16_quotientRel_mem_tol subblocksSet_fig2Ex16_C2.symm
private lemma eq_fig2Ex16C1_or_C2 (X : QuotientPoset Fig2Poset fig2Tol3 fig2Tol3_mem_tol) :
    X = fig2Ex16C1 ∨ X = fig2Ex16C2 := by
  have hmem := X.carrier_mem_blocks
  rw [blocks_fig2Tol3_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h; exacts [Or.inl (QuotientPoset.ext h), Or.inr (QuotientPoset.ext h)]
private lemma monotone_quotientToIteratedQuotient_fig2Ex16 :
    Monotone (quotientToIteratedQuotient (hTS := fig2Ex16_quotientRel_mem_tol)
      fig2Ex16S_mem_tol fig2Tol3_mem_tol tolLe_fig2Ex16S_fig2Tol3) := by
  intro X Y hXY
  rcases eq_fig2Ex16C1_or_C2 X with rfl | rfl <;> rcases eq_fig2Ex16C1_or_C2 Y with rfl | rfl
  exacts [le_rfl, absurd hXY not_fig2Ex16C1_le_fig2Ex16C2,
    absurd hXY not_fig2Ex16C2_le_fig2Ex16C1, le_rfl]

/-- Explicit order isomorphism between the iterated quotient poset
`(QuotientPoset Fig2Poset fig2Ex16S) / (fig2Tol3 / fig2Ex16S)` and
`QuotientPoset Fig2Poset fig2Tol3`. -/
def fig2Ex16IteratedOrderIso :
    QuotientPoset (QuotientPoset Fig2Poset fig2Ex16S fig2Ex16S_mem_tol)
      (quotientRel fig2Ex16S_mem_tol fig2Tol3) fig2Ex16_quotientRel_mem_tol ≃o
    QuotientPoset Fig2Poset fig2Tol3 fig2Tol3_mem_tol :=
  iteratedQuotientOrderIsoOfMonotoneInv fig2Ex16S_mem_tol fig2Tol3_mem_tol
    tolLe_fig2Ex16S_fig2Tol3 fig2Ex16_quotientRel_mem_tol
    monotone_quotientToIteratedQuotient_fig2Ex16

/-- Evaluation of `fig2Ex16IteratedOrderIso` on `fig2Ex16D1` and `fig2Ex16D2`. -/
theorem fig2Ex16IteratedOrderIso_apply_blocks :
    fig2Ex16IteratedOrderIso fig2Ex16D1 = fig2Ex16C1 ∧
      fig2Ex16IteratedOrderIso fig2Ex16D2 = fig2Ex16C2 := by
  dsimp [fig2Ex16IteratedOrderIso]
  rw [iteratedQuotientOrderIsoOfMonotoneInv_apply, iteratedQuotientOrderIsoOfMonotoneInv_apply,
    ← iteratedQuotientOrderHom_apply (hS := fig2Ex16S_mem_con) (hT := fig2Tol3_mem_con),
    ← iteratedQuotientOrderHom_apply (hS := fig2Ex16S_mem_con) (hT := fig2Tol3_mem_con)]
  exact ⟨iteratedQuotientOrderHom_fig2Ex16_D1, iteratedQuotientOrderHom_fig2Ex16_D2⟩

/-- In `Fig2Poset` with `S = fig2Ex16S` and `T = fig2Tol3`, the iterated quotient
`(P / S) / (T / S)` and `P / T` have equal cardinality. -/
theorem card_fig2Ex16_iteratedQuotient_eq :
    Cardinal.mk
      (QuotientPoset (QuotientPoset Fig2Poset fig2Ex16S fig2Ex16S_mem_tol)
        (quotientRel fig2Ex16S_mem_tol fig2Tol3) fig2Ex16_quotientRel_mem_tol) =
      Cardinal.mk (QuotientPoset Fig2Poset fig2Tol3 fig2Tol3_mem_tol) :=
  Cardinal.mk_congr fig2Ex16IteratedOrderIso.toEquiv

end Fig2IteratedIsomorphism

/-! ### Congruence Counterexample to the Poset Isomorphism Theorem (`Fig1Poset`) -/

section Fig1IsomorphismCounterexample

/-- Four-block congruence `{zero, a}² ∪ {b}² ∪ {c}² ∪ {d, one}²` on `Fig1Poset`. -/
def fig1Ex18S : Set (Fig1Poset × Fig1Poset) :=
  blockSq {.zero, .a} ∪ blockSq {.b} ∪ blockSq {.c} ∪ blockSq {.d, .one}

/-- Unfolding equation for `fig1Ex18S`. -/
theorem fig1Ex18S_def :
    fig1Ex18S = blockSq {.zero, .a} ∪ blockSq {.b} ∪ blockSq {.c} ∪ blockSq {.d, .one} := by rfl

/-- Pair-membership characterization for `fig1Ex18S`. -/
@[simp] theorem mem_fig1Ex18S_iff {x y : Fig1Poset} :
    (x, y) ∈ fig1Ex18S ↔
      (x ∈ ({.zero, .a} : Set Fig1Poset) ∧ y ∈ ({.zero, .a} : Set Fig1Poset)) ∨
        (x = .b ∧ y = .b) ∨ (x = .c ∧ y = .c) ∨
        (x ∈ ({.d, .one} : Set Fig1Poset) ∧ y ∈ ({.d, .one} : Set Fig1Poset)) := by
  simp only [fig1Ex18S_def, Set.mem_union, mem_blockSq_iff, Set.mem_singleton_iff, or_assoc]
private def fig1Ex18SCls : Fig1Poset → Fig5Poset
  | .zero | .a => .a | .b => .b | .c => .c | .d | .one => .d
private def fig1Ex18SLo : Fig5Poset → Fig1Poset
  | .a => .zero | .b => .b | .c => .c | .d => .d
private def fig1Ex18SHi : Fig5Poset → Fig1Poset
  | .a => .a | .b => .b | .c => .c | .d => .one
private def fig5ToFin3 : Fig5Poset → Fin 3 | .a => 0 | .b | .c => 1 | .d => 2
private def fig1Ex18Sup : Fig5Poset → Fig5Poset → Fig5Poset
  | .a, y => y | x, .a => x
  | .b, .b => .b | .b, .c => .c | .c, .b => .c | .c, .c => .c | _, _ => .d
private def fig1Ex18Inf : Fig5Poset → Fig5Poset → Fig5Poset
  | .d, y => y | x, .d => x
  | .c, .c => .c | .b, .c => .b | .c, .b => .b | .b, .b => .b | _, _ => .a
private lemma mem_fig1Ex18S_iff_cls (x y : Fig1Poset) :
    (x, y) ∈ fig1Ex18S ↔ fig1Ex18SCls x = fig1Ex18SCls y := by
  simp only [mem_fig1Ex18S_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; revert x y; decide
private lemma fig1Ex18SCls_surjective : Function.Surjective fig1Ex18SCls := by
  intro q; cases q; exacts [⟨.zero, rfl⟩, ⟨.b, rfl⟩, ⟨.c, rfl⟩, ⟨.d, rfl⟩]

/-- `fig1Ex18S` is a congruence on `Fig1Poset`. -/
theorem fig1Ex18S_mem_con : fig1Ex18S ∈ con Fig1Poset :=
  mem_con_of_interval_kernel fig1Ex18SCls fig1Ex18SLo fig1Ex18SHi fig1Ex18Sup fig1Ex18Inf
    mem_fig1Ex18S_iff_cls (fun x ↦ by revert x; decide) (fun x ↦ by revert x; decide)
    (fig1_lub_cls fig1Ex18SCls fig1Ex18Sup (by decide) (by decide) (by decide))
    (fig1_glb_cls fig1Ex18SCls fig1Ex18Inf (by decide) (by decide) (by decide))

/-- `fig1Ex18S` is a tolerance on `Fig1Poset`. -/
theorem fig1Ex18S_mem_tol : fig1Ex18S ∈ tol Fig1Poset :=
  mem_tol_of_mem_con fig1Ex18S_mem_con
private def fig1Ex18SFiber : Fig5Poset → Set Fig1Poset
  | .a => {.zero, .a} | .b => {.b} | .c => {.c} | .d => {.d, .one}
private lemma fig1Ex18SFiber_eq (q : Fig5Poset) :
    fig1Ex18SFiber q = {y : Fig1Poset | fig1Ex18SCls y = q} := by
  ext y; cases q <;>
    (simp only [fig1Ex18SFiber, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
     revert y; decide)

/-- The blocks of `fig1Ex18S` on `Fig1Poset` are `{zero, a}`, `{b}`, `{c}`, and `{d, one}`. -/
theorem blocks_fig1Ex18S_eq :
    blocks Fig1Poset fig1Ex18S = {{.zero, .a}, {.b}, {.c}, {.d, .one}} := by
  rw [blocks_eq_range_of_kernel mem_fig1Ex18S_iff_cls fig1Ex18SCls_surjective
    fig1Ex18SFiber fig1Ex18SFiber_eq, range_fig5Poset]; rfl

/-- `fig1Ex18S` refines `fig1Ex9Tol2` under the tolerance ordering `tolLe`. -/
theorem tolLe_fig1Ex18S_fig1Ex9Tol2 : tolLe fig1Ex18S fig1Ex9Tol2 :=
  tolLe_of_kernel_factor fig1Ex18SCls fig1Ex9Tol2Cls fig5ToFin3
    mem_fig1Ex18S_iff_cls mem_fig1Ex9Tol2_iff_cls (fun x ↦ by revert x; decide)

/-- First minimal block `{zero, a}` of `QuotientPoset Fig1Poset fig1Ex18S`. -/
def fig1Ex18B1 : QuotientPoset Fig1Poset fig1Ex18S fig1Ex18S_mem_tol :=
  ⟨{.zero, .a}, by exact isBlock_fiber_of_kernel mem_fig1Ex18S_iff_cls .zero (fig1Ex18SFiber_eq .a)⟩

/-- Underlying carrier set of `fig1Ex18B1`. -/
@[simp] theorem fig1Ex18B1_carrier : fig1Ex18B1.carrier = {.zero, .a} := by rfl

/-- Second minimal block `{b}` of `QuotientPoset Fig1Poset fig1Ex18S`. -/
def fig1Ex18B2 : QuotientPoset Fig1Poset fig1Ex18S fig1Ex18S_mem_tol :=
  ⟨{.b}, by exact isBlock_fiber_of_kernel mem_fig1Ex18S_iff_cls .b (fig1Ex18SFiber_eq .b)⟩

/-- Underlying carrier set of `fig1Ex18B2`. -/
@[simp] theorem fig1Ex18B2_carrier : fig1Ex18B2.carrier = {.b} := by rfl

/-- First maximal block `{c}` of `QuotientPoset Fig1Poset fig1Ex18S`. -/
def fig1Ex18B3 : QuotientPoset Fig1Poset fig1Ex18S fig1Ex18S_mem_tol :=
  ⟨{.c}, by exact isBlock_fiber_of_kernel mem_fig1Ex18S_iff_cls .c (fig1Ex18SFiber_eq .c)⟩

/-- Underlying carrier set of `fig1Ex18B3`. -/
@[simp] theorem fig1Ex18B3_carrier : fig1Ex18B3.carrier = {.c} := by rfl

/-- Second maximal block `{d, one}` of `QuotientPoset Fig1Poset fig1Ex18S`. -/
def fig1Ex18B4 : QuotientPoset Fig1Poset fig1Ex18S fig1Ex18S_mem_tol :=
  ⟨{.d, .one}, by exact isBlock_fiber_of_kernel mem_fig1Ex18S_iff_cls .d (fig1Ex18SFiber_eq .d)⟩

/-- Underlying carrier set of `fig1Ex18B4`. -/
@[simp] theorem fig1Ex18B4_carrier : fig1Ex18B4.carrier = {.d, .one} := by rfl
private def fig1Ex18SMap : Fig5Poset → QuotientPoset Fig1Poset fig1Ex18S fig1Ex18S_mem_tol
  | .a => fig1Ex18B1 | .b => fig1Ex18B2 | .c => fig1Ex18B3 | .d => fig1Ex18B4
private lemma fig1Ex18SMap_carrier_eq (q : Fig5Poset) :
    (fig1Ex18SMap q).carrier = {y : Fig1Poset | fig1Ex18SCls y = q} := by
  rw [← fig1Ex18SFiber_eq q]; cases q <;> rfl
private lemma fig1Ex18SMap_carrier_icc (q : Fig5Poset) :
    (fig1Ex18SMap q).carrier = Set.Icc (fig1Ex18SLo q) (fig1Ex18SHi q) := by
  ext x; cases q <;>
    (simp only [fig1Ex18SMap, fig1Ex18B1_carrier, fig1Ex18B2_carrier, fig1Ex18B3_carrier,
       fig1Ex18B4_carrier, fig1Ex18SLo, fig1Ex18SHi, Set.mem_Icc, Set.mem_insert_iff,
       Set.mem_singleton_iff]; revert x; decide)

/-- Explicit order isomorphism between `QuotientPoset Fig1Poset fig1Ex18S` and the four-element
crown poset `Fig5Poset`, mapping `fig1Ex18B1 ↦ .a`, `fig1Ex18B2 ↦ .b`, `fig1Ex18B3 ↦ .c`, and
`fig1Ex18B4 ↦ .d`. -/
noncomputable def fig1Ex18QuotientSOrderIsoFig5 :
    QuotientPoset Fig1Poset fig1Ex18S fig1Ex18S_mem_tol ≃o Fig5Poset :=
  quotientOrderIsoOfMap fig1Ex18SMap
    (fun B hB ↦ by
      rw [blocks_fig1Ex18S_eq, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hB
      rcases hB with rfl | rfl | rfl | rfl; exacts [⟨.a, rfl⟩, ⟨.b, rfl⟩, ⟨.c, rfl⟩, ⟨.d, rfl⟩])
    (fun q₁ q₂ ↦ by
      rw [quotientPoset_le_iff_of_icc (by revert q₁; decide) (by revert q₂; decide)
        (fig1Ex18SMap_carrier_icc q₁) (fig1Ex18SMap_carrier_icc q₂)]; revert q₁ q₂; decide)

/-- `fig1Ex18QuotientSOrderIsoFig5` maps `fig1Ex18B1` to `.a`. -/
@[simp] theorem fig1Ex18QuotientSOrderIsoFig5_apply_B1 :
    fig1Ex18QuotientSOrderIsoFig5 fig1Ex18B1 = .a :=
  fig1Ex18QuotientSOrderIsoFig5.apply_symm_apply .a

/-- `fig1Ex18QuotientSOrderIsoFig5` maps `fig1Ex18B2` to `.b`. -/
@[simp] theorem fig1Ex18QuotientSOrderIsoFig5_apply_B2 :
    fig1Ex18QuotientSOrderIsoFig5 fig1Ex18B2 = .b :=
  fig1Ex18QuotientSOrderIsoFig5.apply_symm_apply .b

/-- `fig1Ex18QuotientSOrderIsoFig5` maps `fig1Ex18B3` to `.c`. -/
@[simp] theorem fig1Ex18QuotientSOrderIsoFig5_apply_B3 :
    fig1Ex18QuotientSOrderIsoFig5 fig1Ex18B3 = .c :=
  fig1Ex18QuotientSOrderIsoFig5.apply_symm_apply .c

/-- `fig1Ex18QuotientSOrderIsoFig5` maps `fig1Ex18B4` to `.d`. -/
@[simp] theorem fig1Ex18QuotientSOrderIsoFig5_apply_B4 :
    fig1Ex18QuotientSOrderIsoFig5 fig1Ex18B4 = .d :=
  fig1Ex18QuotientSOrderIsoFig5.apply_symm_apply .d
private lemma mem_quotientRel_fig1Ex18_iff_fig5C3
    (X Y : QuotientPoset Fig1Poset fig1Ex18S fig1Ex18S_mem_tol) :
    (X, Y) ∈ quotientRel fig1Ex18S_mem_tol fig1Ex9Tol2 ↔
      (fig1Ex18QuotientSOrderIsoFig5 X, fig1Ex18QuotientSOrderIsoFig5 Y) ∈ fig5C3 := by
  let e := fig1Ex18QuotientSOrderIsoFig5
  have hsymm : ∀ q : Fig5Poset, e.symm q = fig1Ex18SMap q := fun _ ↦ rfl
  refine rel_iff_of_orderIso_symm e
    (P₁ := fun x y ↦ (x, y) ∈ quotientRel fig1Ex18S_mem_tol fig1Ex9Tol2)
    (P₂ := fun x y ↦ (e x, e y) ∈ fig5C3) (fun q₁ q₂ ↦ ?_) X Y
  rw [e.apply_symm_apply, e.apply_symm_apply, hsymm q₁, hsymm q₂,
    mem_quotientRel_of_kernel_factor fig1Ex18SCls fig1Ex9Tol2Cls fig5ToFin3
      fig1Ex18SCls_surjective fig1Ex9Tol2Cls_surjective mem_fig1Ex9Tol2_iff_cls
      (fun x ↦ by revert x; decide) fig1Ex18SMap fig1Ex18SMap_carrier_eq]
  simp only [mem_fig5C3_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; revert q₁ q₂; decide

/-- Explicit block decomposition `{B₁}² ∪ {B₂, B₃}² ∪ {B₄}²` of the quotient relation
`quotientRel fig1Ex18S_mem_tol fig1Ex9Tol2`. -/
theorem quotientRel_fig1Ex18_eq :
    quotientRel fig1Ex18S_mem_tol fig1Ex9Tol2 =
      blockSq {fig1Ex18B1} ∪ blockSq {fig1Ex18B2, fig1Ex18B3} ∪ blockSq {fig1Ex18B4} := by
  let e := fig1Ex18QuotientSOrderIsoFig5
  refine rel_eq_of_orderIso_symm e fun q₁ q₂ ↦ ?_
  rw [mem_quotientRel_fig1Ex18_iff_fig5C3, e.apply_symm_apply, e.apply_symm_apply]
  change (q₁, q₂) ∈ fig5C3 ↔
    (e.symm q₁, e.symm q₂) ∈
      blockSq {e.symm .a} ∪ blockSq {e.symm .b, e.symm .c} ∪ blockSq {e.symm .d}
  simp only [mem_fig5C3_iff, Set.mem_union, mem_blockSq_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, e.symm.injective.eq_iff]; revert q₁ q₂; decide

/-- `quotientRel fig1Ex18S_mem_tol fig1Ex9Tol2` satisfies the poset tolerance conditions
`posetToleranceConds` on `QuotientPoset Fig1Poset fig1Ex18S`, transferred from
`fig5C3 ∈ con Fig5Poset` along `fig1Ex18QuotientSOrderIsoFig5`. -/
theorem posetToleranceConds_fig1Ex18_quotientRel :
    posetToleranceConds (quotientRel fig1Ex18S_mem_tol fig1Ex9Tol2) :=
  posetToleranceConds_of_orderIso fig1Ex18QuotientSOrderIsoFig5
    mem_quotientRel_fig1Ex18_iff_fig5C3
    (isTolerance_conds (mem_tol_iff.mp (mem_tol_of_mem_con fig5C3_mem_con)))

/-- `quotientRel fig1Ex18S_mem_tol fig1Ex9Tol2` is a tolerance on
`QuotientPoset Fig1Poset fig1Ex18S`. -/
theorem fig1Ex18_quotientRel_mem_tol :
    quotientRel fig1Ex18S_mem_tol fig1Ex9Tol2 ∈
      tol (QuotientPoset Fig1Poset fig1Ex18S fig1Ex18S_mem_tol) :=
  quotientRel_mem_tol fig1Ex18S_mem_tol tolLe_fig1Ex18S_fig1Ex9Tol2
    posetToleranceConds_fig1Ex18_quotientRel
private lemma subblocksSet_fig1Ex18_eq {j : Fin 3}
    {A : Set (QuotientPoset Fig1Poset fig1Ex18S fig1Ex18S_mem_tol)}
    (hA : ∀ q : Fig5Poset, fig5ToFin3 q = j ↔ fig1Ex18QuotientSOrderIsoFig5.symm q ∈ A) :
    subblocksSet fig1Ex18S_mem_tol (fig1Ex9Tol2Map j).carrier = A := by
  have hCj : (fig1Ex9Tol2Map j).carrier = {y : Fig1Poset | fig1Ex9Tol2Cls y = j} :=
    forall_fin3 (fun k ↦ (fig1Ex9Tol2Map k).carrier = {y : Fig1Poset | fig1Ex9Tol2Cls y = k})
      (fig1Ex9Tol2Fiber_eq 0) (fig1Ex9Tol2Fiber_eq 1) (fig1Ex9Tol2Fiber_eq 2) j
  exact set_eq_of_orderIso_symm fig1Ex18QuotientSOrderIsoFig5 fun q ↦
    (mem_subblocksSet_of_kernel_factor fig1Ex18SCls fig1Ex9Tol2Cls fig5ToFin3
      fig1Ex18SCls_surjective (fun x ↦ by revert x; decide) fig1Ex18SMap fig1Ex18SMap_carrier_eq
      hCj).trans (hA q)
private lemma subblocksSet_fig1Ex18_C1 :
    subblocksSet fig1Ex18S_mem_tol fig1Ex18C1.carrier = {fig1Ex18B1} := by
  let e := fig1Ex18QuotientSOrderIsoFig5
  refine subblocksSet_fig1Ex18_eq (j := 0) fun q ↦ ?_
  change fig5ToFin3 q = 0 ↔ e.symm q ∈ ({e.symm .a} : Set _)
  simp only [Set.mem_singleton_iff, e.symm.injective.eq_iff]; revert q; decide
private lemma subblocksSet_fig1Ex18_C2 :
    subblocksSet fig1Ex18S_mem_tol fig1Ex18C2.carrier = {fig1Ex18B2, fig1Ex18B3} := by
  let e := fig1Ex18QuotientSOrderIsoFig5
  refine subblocksSet_fig1Ex18_eq (j := 1) fun q ↦ ?_
  change fig5ToFin3 q = 1 ↔ e.symm q ∈ ({e.symm .b, e.symm .c} : Set _)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, e.symm.injective.eq_iff]; revert q; decide
private lemma subblocksSet_fig1Ex18_C3 :
    subblocksSet fig1Ex18S_mem_tol fig1Ex18C3.carrier = {fig1Ex18B4} := by
  let e := fig1Ex18QuotientSOrderIsoFig5
  refine subblocksSet_fig1Ex18_eq (j := 2) fun q ↦ ?_
  change fig5ToFin3 q = 2 ↔ e.symm q ∈ ({e.symm .d} : Set _)
  simp only [Set.mem_singleton_iff, e.symm.injective.eq_iff]; revert q; decide

/-- Singleton block `{B₁}` of the iterated quotient `(P / S) / (T / S)` on `Fig1Poset`. -/
def fig1Ex18D1 :
    QuotientPoset (QuotientPoset Fig1Poset fig1Ex18S fig1Ex18S_mem_tol)
      (quotientRel fig1Ex18S_mem_tol fig1Ex9Tol2) fig1Ex18_quotientRel_mem_tol :=
  ⟨{fig1Ex18B1}, subblocksSet_fig1Ex18_C1 ▸
    isBlock_subblocksSet fig1Ex18S_mem_tol tolLe_fig1Ex18S_fig1Ex9Tol2
      fig1Ex18C1.carrier_mem_blocks⟩

/-- Underlying carrier set of `fig1Ex18D1`. -/
@[simp] theorem fig1Ex18D1_carrier : fig1Ex18D1.carrier = {fig1Ex18B1} := by rfl

/-- Two-element isolated block `{B₂, B₃}` of the iterated quotient `(P / S) / (T / S)` on
`Fig1Poset`. -/
def fig1Ex18D2 :
    QuotientPoset (QuotientPoset Fig1Poset fig1Ex18S fig1Ex18S_mem_tol)
      (quotientRel fig1Ex18S_mem_tol fig1Ex9Tol2) fig1Ex18_quotientRel_mem_tol :=
  ⟨{fig1Ex18B2, fig1Ex18B3}, subblocksSet_fig1Ex18_C2 ▸
    isBlock_subblocksSet fig1Ex18S_mem_tol tolLe_fig1Ex18S_fig1Ex9Tol2
      fig1Ex18C2.carrier_mem_blocks⟩

/-- Underlying carrier set of `fig1Ex18D2`. -/
@[simp] theorem fig1Ex18D2_carrier : fig1Ex18D2.carrier = {fig1Ex18B2, fig1Ex18B3} := by rfl

/-- Singleton block `{B₄}` of the iterated quotient `(P / S) / (T / S)` on `Fig1Poset`. -/
def fig1Ex18D3 :
    QuotientPoset (QuotientPoset Fig1Poset fig1Ex18S fig1Ex18S_mem_tol)
      (quotientRel fig1Ex18S_mem_tol fig1Ex9Tol2) fig1Ex18_quotientRel_mem_tol :=
  ⟨{fig1Ex18B4}, subblocksSet_fig1Ex18_C3 ▸
    isBlock_subblocksSet fig1Ex18S_mem_tol tolLe_fig1Ex18S_fig1Ex9Tol2
      fig1Ex18C3.carrier_mem_blocks⟩

/-- Underlying carrier set of `fig1Ex18D3`. -/
@[simp] theorem fig1Ex18D3_carrier : fig1Ex18D3.carrier = {fig1Ex18B4} := by rfl
private lemma fig1Ex18B2_le_B3 : fig1Ex18B2 ≤ fig1Ex18B3 := by
  rw [← fig1Ex18QuotientSOrderIsoFig5.le_iff_le,
    fig1Ex18QuotientSOrderIsoFig5_apply_B2, fig1Ex18QuotientSOrderIsoFig5_apply_B3]; decide
private lemma fig1Ex18D2_carrier_icc : fig1Ex18D2.carrier = Set.Icc fig1Ex18B2 fig1Ex18B3 := by
  let e := fig1Ex18QuotientSOrderIsoFig5
  refine set_eq_of_orderIso_symm e fun q ↦ ?_
  change e.symm q ∈ ({e.symm .b, e.symm .c} : Set _) ↔
    e.symm q ∈ Set.Icc (e.symm .b) (e.symm .c)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc,
    e.symm.injective.eq_iff, e.symm.le_iff_le]; revert q; decide
private lemma fig1Ex18_not_le_of_icc
    {X Y : QuotientPoset (QuotientPoset Fig1Poset fig1Ex18S fig1Ex18S_mem_tol)
      (quotientRel fig1Ex18S_mem_tol fig1Ex9Tol2) fig1Ex18_quotientRel_mem_tol}
    {q₁ q₂ r₁ r₂ : Fig5Poset}
    (hq : fig1Ex18SMap q₁ ≤ fig1Ex18SMap q₂) (hr : fig1Ex18SMap r₁ ≤ fig1Ex18SMap r₂)
    (hX : X.carrier = Set.Icc (fig1Ex18SMap q₁) (fig1Ex18SMap q₂))
    (hY : Y.carrier = Set.Icc (fig1Ex18SMap r₁) (fig1Ex18SMap r₂))
    (hnot : ¬ (q₁ ≤ r₁ ∧ q₂ ≤ r₂)) : ¬ X ≤ Y := by
  rw [quotientPoset_le_iff_of_icc hq hr hX hY]
  change ¬ (fig1Ex18QuotientSOrderIsoFig5.symm q₁ ≤ fig1Ex18QuotientSOrderIsoFig5.symm r₁ ∧
    fig1Ex18QuotientSOrderIsoFig5.symm q₂ ≤ fig1Ex18QuotientSOrderIsoFig5.symm r₂)
  rw [fig1Ex18QuotientSOrderIsoFig5.symm.le_iff_le, fig1Ex18QuotientSOrderIsoFig5.symm.le_iff_le]
  exact hnot

/-- In the iterated quotient `(P / S) / (T / S)` on `Fig1Poset`, `fig1Ex18D1` lies strictly below
`fig1Ex18D3`. -/
theorem fig1Ex18D1_lt_fig1Ex18D3 : fig1Ex18D1 < fig1Ex18D3 := by
  refine quotientPoset_lt_of_icc le_rfl le_rfl (Set.Icc_self fig1Ex18B1).symm
    (Set.Icc_self fig1Ex18B4).symm ?_ ?_ <;>
  · rw [← fig1Ex18QuotientSOrderIsoFig5.le_iff_le,
      fig1Ex18QuotientSOrderIsoFig5_apply_B1, fig1Ex18QuotientSOrderIsoFig5_apply_B4]; decide

/-- In `(P / S) / (T / S)` on `Fig1Poset`, `fig1Ex18D1` is not below `fig1Ex18D2`. -/
theorem not_fig1Ex18D1_le_fig1Ex18D2 : ¬ fig1Ex18D1 ≤ fig1Ex18D2 :=
  fig1Ex18_not_le_of_icc (q₁ := .a) (q₂ := .a) (r₁ := .b) (r₂ := .c) le_rfl fig1Ex18B2_le_B3
    (Set.Icc_self fig1Ex18B1).symm fig1Ex18D2_carrier_icc (by decide)

/-- In `(P / S) / (T / S)` on `Fig1Poset`, `fig1Ex18D2` is not below `fig1Ex18D1`. -/
theorem not_fig1Ex18D2_le_fig1Ex18D1 : ¬ fig1Ex18D2 ≤ fig1Ex18D1 :=
  fig1Ex18_not_le_of_icc (q₁ := .b) (q₂ := .c) (r₁ := .a) (r₂ := .a) fig1Ex18B2_le_B3 le_rfl
    fig1Ex18D2_carrier_icc (Set.Icc_self fig1Ex18B1).symm (by decide)

/-- In `(P / S) / (T / S)` on `Fig1Poset`, `fig1Ex18D2` is not below `fig1Ex18D3`. -/
theorem not_fig1Ex18D2_le_fig1Ex18D3 : ¬ fig1Ex18D2 ≤ fig1Ex18D3 :=
  fig1Ex18_not_le_of_icc (q₁ := .b) (q₂ := .c) (r₁ := .d) (r₂ := .d) fig1Ex18B2_le_B3 le_rfl
    fig1Ex18D2_carrier_icc (Set.Icc_self fig1Ex18B4).symm (by decide)

/-- In `(P / S) / (T / S)` on `Fig1Poset`, `fig1Ex18D3` is not below `fig1Ex18D2`. -/
theorem not_fig1Ex18D3_le_fig1Ex18D2 : ¬ fig1Ex18D3 ≤ fig1Ex18D2 :=
  fig1Ex18_not_le_of_icc (q₁ := .d) (q₂ := .d) (r₁ := .b) (r₂ := .c) le_rfl fig1Ex18B2_le_B3
    (Set.Icc_self fig1Ex18B4).symm fig1Ex18D2_carrier_icc (by decide)

/-- `iteratedQuotientOrderHom` maps `fig1Ex18D1` to `fig1Ex18C1`. -/
theorem iteratedQuotientOrderHom_fig1Ex18_D1 :
    iteratedQuotientOrderHom fig1Ex18S_mem_con fig1Ex9Tol2_mem_con tolLe_fig1Ex18S_fig1Ex9Tol2
      fig1Ex18_quotientRel_mem_tol fig1Ex18D1 = fig1Ex18C1 :=
  iteratedQuotientOrderHom_apply_of_subblocksSet fig1Ex18S_mem_con fig1Ex9Tol2_mem_con
    tolLe_fig1Ex18S_fig1Ex9Tol2 fig1Ex18_quotientRel_mem_tol subblocksSet_fig1Ex18_C1.symm

/-- `iteratedQuotientOrderHom` maps `fig1Ex18D2` to `fig1Ex18C2`. -/
theorem iteratedQuotientOrderHom_fig1Ex18_D2 :
    iteratedQuotientOrderHom fig1Ex18S_mem_con fig1Ex9Tol2_mem_con tolLe_fig1Ex18S_fig1Ex9Tol2
      fig1Ex18_quotientRel_mem_tol fig1Ex18D2 = fig1Ex18C2 :=
  iteratedQuotientOrderHom_apply_of_subblocksSet fig1Ex18S_mem_con fig1Ex9Tol2_mem_con
    tolLe_fig1Ex18S_fig1Ex9Tol2 fig1Ex18_quotientRel_mem_tol subblocksSet_fig1Ex18_C2.symm

/-- `iteratedQuotientOrderHom` maps `fig1Ex18D3` to `fig1Ex18C3`. -/
theorem iteratedQuotientOrderHom_fig1Ex18_D3 :
    iteratedQuotientOrderHom fig1Ex18S_mem_con fig1Ex9Tol2_mem_con tolLe_fig1Ex18S_fig1Ex9Tol2
      fig1Ex18_quotientRel_mem_tol fig1Ex18D3 = fig1Ex18C3 :=
  iteratedQuotientOrderHom_apply_of_subblocksSet fig1Ex18S_mem_con fig1Ex9Tol2_mem_con
    tolLe_fig1Ex18S_fig1Ex9Tol2 fig1Ex18_quotientRel_mem_tol subblocksSet_fig1Ex18_C3.symm

/-- In `QuotientPoset Fig1Poset fig1Ex9Tol2`, `fig1Ex18C1 ≤ fig1Ex18C2`. -/
theorem fig1Ex18C1_le_fig1Ex18C2 : fig1Ex18C1 ≤ fig1Ex18C2 :=
  fig1Ex18C1_lt_fig1Ex18C2_lt_fig1Ex18C3.1.le

/-- The inverse bijection `(iteratedQuotientEquivQuotient ...).symm` from `P / T` to
`(P / S) / (T / S)` is not monotone, as `fig1Ex18C1 ≤ fig1Ex18C2` while
`fig1Ex18D1 ≰ fig1Ex18D2`. -/
theorem not_monotone_iteratedQuotientEquivQuotient_symm_fig1Ex18 :
    ¬ Monotone
      (iteratedQuotientEquivQuotient fig1Ex18S_mem_tol fig1Ex9Tol2_mem_tol
        tolLe_fig1Ex18S_fig1Ex9Tol2 fig1Ex18_quotientRel_mem_tol).symm := by
  intro hmono
  have hle := hmono fig1Ex18C1_le_fig1Ex18C2
  rw [iteratedQuotientEquivQuotient_symm_of_subblocksSet fig1Ex18S_mem_tol fig1Ex9Tol2_mem_tol
      tolLe_fig1Ex18S_fig1Ex9Tol2 fig1Ex18_quotientRel_mem_tol fig1Ex18D1 fig1Ex18C1
      subblocksSet_fig1Ex18_C1.symm,
    iteratedQuotientEquivQuotient_symm_of_subblocksSet fig1Ex18S_mem_tol fig1Ex9Tol2_mem_tol
      tolLe_fig1Ex18S_fig1Ex9Tol2 fig1Ex18_quotientRel_mem_tol fig1Ex18D2 fig1Ex18C2
      subblocksSet_fig1Ex18_C2.symm] at hle
  exact not_fig1Ex18D1_le_fig1Ex18D2 hle

/-- No bijective order-preserving mapping exists from `QuotientPoset Fig1Poset fig1Ex9Tol2` onto
the iterated quotient `(QuotientPoset Fig1Poset fig1Ex18S) / (fig1Ex9Tol2 / fig1Ex18S)`. -/
theorem not_exists_bijective_orderHom_fig1Ex18 :
    ¬ ∃ g :
      QuotientPoset Fig1Poset fig1Ex9Tol2 fig1Ex9Tol2_mem_tol →o
        QuotientPoset (QuotientPoset Fig1Poset fig1Ex18S fig1Ex18S_mem_tol)
          (quotientRel fig1Ex18S_mem_tol fig1Ex9Tol2) fig1Ex18_quotientRel_mem_tol,
      Function.Bijective g := by
  rintro ⟨g, hg⟩
  obtain ⟨x₁, hx₁⟩ := hg.2 fig1Ex18D1; obtain ⟨x₂, hx₂⟩ := hg.2 fig1Ex18D2
  rcases le_total (fig1QuotientEx9Tol2OrderIsoFin3 x₁) (fig1QuotientEx9Tol2OrderIsoFin3 x₂) with
    h₁₂ | h₂₁
  · exact not_fig1Ex18D1_le_fig1Ex18D2
      (hx₁ ▸ hx₂ ▸ g.monotone (fig1QuotientEx9Tol2OrderIsoFin3.le_iff_le.mp h₁₂))
  · exact not_fig1Ex18D2_le_fig1Ex18D1
      (hx₂ ▸ hx₁ ▸ g.monotone (fig1QuotientEx9Tol2OrderIsoFin3.le_iff_le.mp h₂₁))

/-- The quotient poset `QuotientPoset Fig1Poset fig1Ex9Tol2` and the iterated quotient poset
`(QuotientPoset Fig1Poset fig1Ex18S) / (fig1Ex9Tol2 / fig1Ex18S)` are not order isomorphic, even
though both `fig1Ex18S` and `fig1Ex9Tol2` are congruences on `Fig1Poset`. -/
theorem isEmpty_orderIso_fig1Ex18 :
    IsEmpty
      (QuotientPoset Fig1Poset fig1Ex9Tol2 fig1Ex9Tol2_mem_tol ≃o
        QuotientPoset (QuotientPoset Fig1Poset fig1Ex18S fig1Ex18S_mem_tol)
          (quotientRel fig1Ex18S_mem_tol fig1Ex9Tol2) fig1Ex18_quotientRel_mem_tol) :=
  ⟨fun e ↦ not_exists_bijective_orderHom_fig1Ex18 ⟨⟨e, e.monotone⟩, e.bijective⟩⟩

end Fig1IsomorphismCounterexample

end Papers.arxiv_2112_05580

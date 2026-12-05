module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laia Amorós, Oleksandra Gasanova, Laura
   Jakobsson, "A machine learning approach to commutative algebra: Distinguishing table vs
   non-table ideals", arXiv:2109.11417, https://arxiv.org/abs/2109.11417. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11417.TailInduction

/-!
# Uniqueness of Normal-Form Generalised Tables

Uniqueness of the normal-form generalised table generating a proper table ideal in
`MvPolynomial σ K` (`arXiv:2109.11417v1`, §2.4) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2109.11417».LabeledTable.IsNormalForm.unconstrainedPermEquiv_of_ideal_eq`:
  uniqueness up to unconstrained column permutations for single normal-form labeled tables.
- `Papers.«arxiv-2109.11417».GenTable.IsNormalForm.equiv_of_ideal_eq`: uniqueness up to component
  and unconstrained column permutations for normal-form generalised tables.
- `Papers.«arxiv-2109.11417».IsProperTableIdeal.exists_unique_isNormalForm`,
  `Papers.«arxiv-2109.11417».IsTableIdeal.eq_top_or_exists_unique_isNormalForm`:
  existence and uniqueness of normal-form generalised tables (`\label{thm:uniqueness}`).

## Source correspondence

Formalizes `arXiv:2109.11417v1` (`main_arxiv2021-09-22.tex`)
under standard Lean axioms: §2.4 Theorem 2.28 (`\label{thm:uniqueness}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2109_11417

open MvPolynomial

/-! ### 1. Inductive component uniqueness and Theorem 2.28 (`\label{thm:uniqueness}`) -/

section TheoremUniqueness
variable {σ K : Type*} [CommSemiring K] [Nontrivial K]

private lemma sum_fin_succ_filter_lt_succ {s' : ℕ} (k : ℕ) (f : Fin (s' + 1) → ℕ) :
    (∑ u : Fin (s' + 1) with u.1 < k + 1, f u) = f 0 + ∑ i : Fin s' with i.1 < k, f i.succ := by
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ, Fin.val_zero,
    ite_eq_left (Nat.zero_lt_succ k)]
  exact congrArg (f 0 + ·) (Finset.sum_congr rfl fun i _ ↦ by
    simp only [Fin.val_succ, Nat.add_lt_add_iff_right])

private lemma sum_filter_lt_one_eq_zero {s : ℕ} (hs : 0 < s) (f : Fin s → ℕ) :
    (∑ u : Fin s with u.1 < 1, f u) = f ⟨0, hs⟩ := by
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [sum_fin_succ_filter_lt_succ 0 f]; simp

private lemma tail_ideal_eq_of_singleton_sup_eq {x : σ} {a : ℕ} (ha : 0 < a)
    {J₁ J₂ : Ideal (MvPolynomial σ K)} (hJ₁ : IsMonomialIdeal J₁) (hJ₂ : IsMonomialIdeal J₂)
    (hnot₁ : ∀ α ∈ minimalMonomialExponents J₁, x ∉ α.support)
    (hnot₂ : ∀ α ∈ minimalMonomialExponents J₂, x ∉ α.support)
    (heq : (LabeledTable.singleton x a).ideal K ⊔ J₁ =
      (LabeledTable.singleton x a).ideal K ⊔ J₂) : J₁ = J₂ := by
  have hle (I₁ I₂ : Ideal (MvPolynomial σ K)) (hI₁ : IsMonomialIdeal I₁)
      (hI₂ : IsMonomialIdeal I₂) (hnot : ∀ α ∈ minimalMonomialExponents I₁, x ∉ α.support)
      (hsub : (LabeledTable.singleton x a).ideal K ⊔ I₁ ≤
        (LabeledTable.singleton x a).ideal K ⊔ I₂) : I₁ ≤ I₂ := by
    rw [hI₁.eq_span_minimalMonomialExponents, Ideal.span_le]
    rintro _ ⟨α, hα, rfl⟩
    rcases (((LabeledTable.singleton x a).isMonomialIdeal_ideal K).monomial_mem_sup_iff hI₂).mp
        (hsub (le_sup_right (a := (LabeledTable.singleton x a).ideal K) hα.prop)) with hsin | hI₂mem
    · exact absurd (Finsupp.mem_support_iff.mpr (ha.trans_le
        (mem_monomialUpperSet_singleton_iff.mp hsin)).ne') (hnot α hα)
    · exact hI₂mem
  exact le_antisymm (hle J₁ J₂ hJ₁ hJ₂ hnot₁ heq.le) (hle J₂ J₁ hJ₂ hJ₁ hnot₂ heq.symm.le)

private lemma diagAlpha_zero_eq_of_ideal_eq {L₁ L₂ : LabeledTable σ} (h₁ : L₁.IsNormalForm)
    (h₂ : L₂.IsNormalForm) (hs₁ : 0 < L₁.s) (hs₂ : 0 < L₂.s) (hid : L₁.ideal K = L₂.ideal K)
    (hx : L₁.vars ⟨0, L₁.table.cols_pos⟩ = L₂.vars ⟨0, L₂.table.cols_pos⟩) :
    L₁.table.entry 0 ⟨0, L₁.table.cols_pos⟩ = L₂.table.entry 0 ⟨0, L₂.table.cols_pos⟩ ∧
    L₁.table.diagAlpha ⟨0, hs₁⟩ = L₂.table.diagAlpha ⟨0, hs₂⟩ := by
  have hT₁ := LabeledTable.isNormalForm_iff.mp h₁; have hT₂ := LabeledTable.isNormalForm_iff.mp h₂
  have htop : L₁.table.entry 0 ⟨0, L₁.table.cols_pos⟩ =
      L₂.table.entry 0 ⟨0, L₂.table.cols_pos⟩ := by
    rw [← hT₁.purePowerDeg_labeledIdeal (K := K) L₁.vars, ← LabeledTable.ideal_def, hid, hx,
      LabeledTable.ideal_def, hT₂.purePowerDeg_labeledIdeal]
  obtain ⟨j₀, hj₀, hne⟩ := hT₁.exists_last_row_ne_zero hs₁
  let p₁ : TableGenIdx L₁.s L₁.m := ⟨(⟨L₁.s, Nat.lt_succ_self _⟩, j₀), hj₀⟩
  have hmem₁ : (L₁.table.genExp p₁.1.1 p₁.1.2).embDomain L₁.vars ∈
      minimalMonomialExponents (L₂.ideal K) := by
    rw [← hid, LabeledTable.ideal_def]
    exact (hT₁.genAlpha_ne_zero_iff_mem_minimalMonomialExponents_labeledIdeal
      L₁.vars p₁).mp (by rw [Table.genAlpha_apply]; exact hne)
  rw [LabeledTable.ideal_def, L₂.table.minimalMonomialExponents_labeledIdeal_eq L₂.vars] at hmem₁
  obtain ⟨α₂, hα₂, hexp_eq⟩ := hmem₁
  obtain ⟨p₂, _, rfl⟩ := hT₂.mem_minimalMonomialExponents_ideal_iff.mp hα₂
  have hcard : (L₁.table.genExp p₁.1.1 p₁.1.2).support.card =
      (L₂.table.genExp p₂.1.1 p₂.1.2).support.card := by
    have hc := congrArg (fun δ : σ →₀ ℕ ↦ δ.support.card) hexp_eq
    simpa [Finsupp.support_embDomain, Finset.card_map] using hc.symm
  rw [hT₁.card_support_genExp _ _ p₁.2, hT₂.card_support_genExp _ _ p₂.2] at hcard
  have hr₂_pos : 0 < p₂.1.1.1 := by dsimp [p₁] at hcard; omega
  have hval := DFunLike.congr_fun hexp_eq (L₂.vars ⟨0, L₂.table.cols_pos⟩)
  rw [Finsupp.embDomain_apply_self, ← hx, Finsupp.embDomain_apply_self,
    L₁.table.genExp_apply_of_lt _ _ _ hs₁, L₂.table.genExp_apply_of_lt _ _ _ hr₂_pos,
    ← L₁.table.sum_entry_lt_eq_sum_le_of_lt ⟨1, Nat.succ_lt_succ hs₁⟩ _ Nat.zero_lt_one,
    ← L₂.table.sum_entry_lt_eq_sum_le_of_lt ⟨1, Nat.succ_lt_succ hs₂⟩ _ Nat.zero_lt_one,
    sum_filter_lt_one_eq_zero hs₁, sum_filter_lt_one_eq_zero hs₂,
    ← L₁.table.diagAlpha_apply ⟨0, hs₁⟩, ← L₂.table.diagAlpha_apply ⟨0, hs₂⟩] at hval
  have hl1 := hT₁.sum_lt_topEntry ⟨1, Nat.succ_lt_succ hs₁⟩ ⟨0, hs₁.trans L₁.table.lt_cols⟩
  have hl2 := hT₂.sum_lt_topEntry ⟨1, Nat.succ_lt_succ hs₂⟩ ⟨0, hs₂.trans L₂.table.lt_cols⟩
  change (∑ u : Fin L₁.s with u.1 < 1, L₁.table.entry u.succ ⟨0, _⟩) < _ at hl1
  change (∑ u : Fin L₂.s with u.1 < 1, L₂.table.entry u.succ ⟨0, _⟩) < _ at hl2
  rw [sum_filter_lt_one_eq_zero hs₁, ← L₁.table.diagAlpha_apply ⟨0, hs₁⟩] at hl1
  rw [sum_filter_lt_one_eq_zero hs₂, ← L₂.table.diagAlpha_apply ⟨0, hs₂⟩] at hl2
  exact ⟨htop, by omega⟩

private lemma LabeledTable.IsNormalForm.constrained_vars_eq_of_ideal_eq :
    ∀ s : ℕ, ∀ L₁ L₂ : LabeledTable σ, L₁.s = s → L₂.s = s →
      L₁.IsNormalForm → L₂.IsNormalForm → L₁.ideal K = L₂.ideal K → ∀ k : Fin s,
      (hk₁ : k.1 < L₁.m) → (hk₂ : k.1 < L₂.m) →
      L₁.vars ⟨k.1, hk₁⟩ = L₂.vars ⟨k.1, hk₂⟩ := by
  intro s; induction s with
  | zero => intro _ _ _ _ _ _ _ k _ _; exact Fin.elim0 k
  | succ s ih =>
    intro L₁ L₂ hs₁ hs₂ h₁ h₂ hid k hk₁ hk₂
    have hs₁' : 0 < L₁.s := hs₁ ▸ Nat.succ_pos s; have hs₂' : 0 < L₂.s := hs₂ ▸ Nat.succ_pos s
    have hx := h₁.firstVar_eq_of_ideal_eq (K := K) h₂ hs₁' hs₂' hid
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
    · exact hx
    · rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · exact Fin.elim0 k'
      · obtain ⟨hd_eq, ha_eq⟩ := diagAlpha_zero_eq_of_ideal_eq h₁ h₂ hs₁' hs₂' hid hx
        have hT₁ := LabeledTable.isNormalForm_iff.mp h₁
        have hT₂ := LabeledTable.isNormalForm_iff.mp h₂
        have hcol1 := L₁.table.colon_labeledIdeal_eq_singleton_sup_tailSubtable hs₁' K L₁.vars
        have hcol2 := L₂.table.colon_labeledIdeal_eq_singleton_sup_tailSubtable hs₂' K L₂.vars
        rw [← LabeledTable.ideal_def, hid, LabeledTable.ideal_def] at hcol1
        have hcol1' : (L₂.table.labeledIdeal K L₂.vars).colon
            ({(X (L₂.vars ⟨0, L₂.table.cols_pos⟩) : MvPolynomial σ K) ^
              (L₂.table.entry 0 ⟨0, L₂.table.cols_pos⟩ - L₂.table.diagAlpha ⟨0, hs₂'⟩)} :
              Set (MvPolynomial σ K)) =
            (LabeledTable.singleton (L₂.vars ⟨0, L₂.table.cols_pos⟩)
              (L₂.table.diagAlpha ⟨0, hs₂'⟩)).ideal K ⊔
            (L₁.table.tailSubtable hs₁').labeledIdeal K ((Table.tailEmb L₁.m).trans L₁.vars) := by
          change _ = _ ⊔ _ at hcol1
          rwa [hx, hd_eq, show L₁.table.diagAlpha ⟨0, hs₁'⟩ = L₂.table.diagAlpha ⟨0, hs₂'⟩ from
            ha_eq] at hcol1
        have ha_pos : 0 < L₂.table.diagAlpha ⟨0, hs₂'⟩ :=
          Nat.pos_of_ne_zero (((Table.isNormalForm_iff_of_pos hs₂').mp hT₂).1 ⟨0, hs₂'⟩)
        have hnot (L : LabeledTable σ) (hsL : 0 < L.s) :
            ∀ α ∈ minimalMonomialExponents
              ((L.table.tailSubtable hsL).labeledIdeal K ((Table.tailEmb L.m).trans L.vars)),
              L.vars ⟨0, L.table.cols_pos⟩ ∉ α.support := fun α hα hxmem ↦ by
          obtain ⟨j', hj'⟩ := support_subset_range_of_mem_minimal_labeledIdeal _ _ hα hxmem
          have hval := congrArg Fin.val (L.vars.injective hj')
          change (Table.tailEmb L.m j').1 = 0 at hval
          rw [Table.tailEmb_apply] at hval; dsimp at hval; omega
        have hJ'_eq := tail_ideal_eq_of_singleton_sup_eq (K := K) ha_pos
          ((L₁.table.tailSubtable hs₁').isMonomialIdeal_labeledIdeal K _)
          ((L₂.table.tailSubtable hs₂').isMonomialIdeal_labeledIdeal K _)
          (fun α hα hmem ↦ hnot L₁ hs₁' α hα (hx.symm ▸ hmem)) (hnot L₂ hs₂')
          (hcol1'.symm.trans hcol2)
        obtain ⟨L''₁, isol₁, hL''₁nf, hL''₁s, _, hcon₁, hisol₁, hdisj₁, _, hid₁⟩ :=
          hT₁.tailSubtable_split (hs₁ ▸ Nat.succ_lt_succ hs_pos) L₁.vars
        obtain ⟨L''₂, isol₂, hL''₂nf, hL''₂s, _, hcon₂, hisol₂, hdisj₂, _, hid₂⟩ :=
          hT₂.tailSubtable_split (hs₂ ▸ Nat.succ_lt_succ hs_pos) L₂.vars
        obtain ⟨_, hrange₁, hmin₁⟩ := Table.minimalMonomialExponents_tailSubtable_split (K := K)
          hL''₁nf (by omega) (fun S hS ↦ let ⟨v, d, hd, h, _⟩ := hisol₁ S hS; ⟨v, d, hd, h⟩) hdisj₁
        obtain ⟨_, hrange₂, hmin₂⟩ := Table.minimalMonomialExponents_tailSubtable_split (K := K)
          hL''₂nf (by omega) (fun S hS ↦ let ⟨v, d, hd, h, _⟩ := hisol₂ S hS; ⟨v, d, hd, h⟩) hdisj₂
        have hrng_eq : Set.range L''₁.vars = Set.range L''₂.vars := by
          ext v; rw [hrange₁, hrange₂, hid₁ K, hid₂ K, hJ'_eq]
        have hL''_id : L''₁.ideal K = L''₂.ideal K := by
          rw [(L''₁.isMonomialIdeal_ideal K).eq_span_minimalMonomialExponents,
            (L''₂.isMonomialIdeal_ideal K).eq_span_minimalMonomialExponents, hmin₁, hmin₂,
            hid₁ K, hid₂ K, hJ'_eq, hrng_eq]
        have hk''₁ : k'.1 < L''₁.m := by have := L''₁.table.lt_cols; omega
        have hk''₂ : k'.1 < L''₂.m := by have := L''₂.table.lt_cols; omega
        have heq := ih L''₁ L''₂ (by omega) (by omega) hL''₁nf hL''₂nf hL''_id k' hk''₁ hk''₂
        have hc1 := hcon₁ ⟨k'.1, by omega⟩ hk''₁; have hc2 := hcon₂ ⟨k'.1, by omega⟩ hk''₂
        change L₁.vars ⟨k'.1 + 1, hk₁⟩ = L₂.vars ⟨k'.1 + 1, hk₂⟩
        dsimp only at heq hc1 hc2; rw [← hc1, ← hc2]; exact heq

/-- Two normal-form labeled tables generating the same monomial ideal over
`[CommSemiring K] [Nontrivial K]` agree up to a permutation of unconstrained columns. -/
theorem LabeledTable.IsNormalForm.unconstrainedPermEquiv_of_ideal_eq
    {L₁ L₂ : LabeledTable σ} (h₁ : L₁.IsNormalForm) (h₂ : L₂.IsNormalForm)
    (hid : L₁.ideal K = L₂.ideal K) : L₁.UnconstrainedPermEquiv L₂ := by
  have hs : L₁.s = L₂.s := by
    have hd := congrArg (fun I : Ideal (MvPolynomial σ K) ↦
      (idealSimplicialComplex I).dimension) hid
    rw [h₁.dimension_idealSimplicialComplex (K := K),
      h₂.dimension_idealSimplicialComplex (K := K)] at hd; exact_mod_cast hd
  have hm : L₁.m = L₂.m := by
    have hn := congrArg (fun I : Ideal (MvPolynomial σ K) ↦ Set.ncard (idealVertexSet I)) hid
    rwa [h₁.ncard_idealVertexSet (K := K), h₂.ncard_idealVertexSet (K := K)] at hn
  have hcon := LabeledTable.IsNormalForm.constrained_vars_eq_of_ideal_eq (K := K) L₁.s L₁ L₂
    rfl hs.symm h₁ h₂ hid
  have hrng : Set.range L₁.vars = Set.range L₂.vars := by
    rw [← h₁.idealVertexSet_eq_range (K := K), hid, h₂.idealVertexSet_eq_range (K := K)]
  rcases L₁ with ⟨s, m, T₁, v₁⟩; rcases L₂ with ⟨s₂, m₂, T₂, v₂⟩
  dsimp only at hs hm hcon hrng hid h₁ h₂; subst hs; subst hm
  let π : Equiv.Perm (Fin m) := (Equiv.ofInjective v₁ v₁.injective).trans
    ((Equiv.subtypeEquivRight fun x ↦ by rw [hrng]).trans (Equiv.ofInjective v₂ v₂.injective).symm)
  have hvars : ∀ j : Fin m, v₁ j = v₂ (π j) := fun j ↦
    (congrArg Subtype.val ((Equiv.ofInjective v₂ v₂.injective).apply_symm_apply
      ⟨v₁ j, hrng ▸ ⟨j, rfl⟩⟩)).symm
  have hfix : ∀ i : Fin m, i.1 < s → π i = i := fun i hi ↦ v₂.injective (by
    rw [← hvars i]; exact hcon ⟨i.1, hi⟩ i.2 i.2)
  let T₂' := T₂.permuteCols π hfix
  have hid_lab : T₁.labeledIdeal K v₁ = T₂'.labeledIdeal K v₁ := by
    have hv₁_eq : v₁ = π.toEmbedding.trans v₂ := Function.Embedding.ext hvars
    rw [← LabeledTable.mk_ideal, hid, LabeledTable.mk_ideal,
      ← T₂.permuteCols_labeledIdeal K π hfix v₂, hv₁_eq]
  have hid_tab : T₁.ideal K = T₂'.ideal K := by
    have hmin_emb : (Finsupp.embDomain v₁) '' minimalMonomialExponents (T₁.ideal K) =
        (Finsupp.embDomain v₁) '' minimalMonomialExponents (T₂'.ideal K) := by
      rw [← T₁.minimalMonomialExponents_labeledIdeal_eq v₁,
        ← T₂'.minimalMonomialExponents_labeledIdeal_eq v₁, hid_lab]
    have hmin : minimalMonomialExponents (T₁.ideal K) =
        minimalMonomialExponents (T₂'.ideal K) := by
      ext α; refine ⟨fun hα ↦ ?_, fun hα ↦ ?_⟩ <;>
        [have h := hmin_emb.le; have h := hmin_emb.symm.le] <;>
        exact let ⟨β, hβ, heq⟩ := h ⟨α, hα, rfl⟩
          (Finsupp.ext fun t ↦ by simpa using DFunLike.congr_fun heq (v₁ t)) ▸ hβ
    rw [(T₁.isMonomialIdeal_ideal K).eq_span_minimalMonomialExponents,
      (T₂'.isMonomialIdeal_ideal K).eq_span_minimalMonomialExponents, hmin]
  have hTeq : T₁ = T₂' := ((LabeledTable.mk_isNormalForm_iff s m T₁ v₁).mp h₁).eq_of_ideal_eq
    ((T₂.permuteCols_isNormalForm_iff π hfix).mpr
      ((LabeledTable.mk_isNormalForm_iff s m T₂ v₂).mp h₂)) hid_tab
  rw [LabeledTable.unconstrainedPermEquiv_iff]
  refine ⟨rfl, rfl, π, hfix, fun r j ↦ ?_, hvars⟩
  change ({ s := s, m := m, table := T₁, vars := v₁ } : LabeledTable σ).table.entry r j =
    ({ s := s, m := m, table := T₂, vars := v₂ } : LabeledTable σ).table.entry r (π j)
  dsimp only; rw [hTeq, Table.permuteCols_entry]

private lemma multiset_rel_of_nodup_matching {α : Type*}
    (P R : α → α → Prop) (hPR : ∀ {a b}, P a b → R a b)
    (hfun₁ : ∀ {a b₁ b₂}, P a b₁ → P a b₂ → b₁ = b₂)
    (hfun₂ : ∀ {a₁ a₂ b}, P a₁ b → P a₂ b → a₁ = a₂) :
    ∀ (xs ys : List α), xs.Nodup → ys.Nodup →
      (∀ a ∈ xs, ∃ b ∈ ys, P a b) → (∀ b ∈ ys, ∃ a ∈ xs, P a b) →
      Multiset.Rel R (Multiset.ofList xs) (Multiset.ofList ys) := by
  classical
  intro xs; induction xs with
  | nil =>
    intro ys _ _ _ hright; rcases ys with _ | ⟨b, _⟩
    · exact Multiset.Rel.zero
    · obtain ⟨a, ha, _⟩ := hright b List.mem_cons_self; exact absurd ha List.not_mem_nil
  | cons a xs' ih =>
    intro ys hxs hys hleft hright; rw [List.nodup_cons] at hxs
    obtain ⟨b, hb, hab⟩ := hleft a List.mem_cons_self
    have hrel : Multiset.Rel R (Multiset.ofList xs') (Multiset.ofList (ys.erase b)) := by
      refine ih (ys.erase b) hxs.2 (hys.erase b) (fun a' ha' ↦ ?_) (fun b' hb' ↦ ?_)
      · obtain ⟨b', hb'y, ha'b'⟩ := hleft a' (List.mem_cons_of_mem a ha')
        exact ⟨b', (List.mem_erase_of_ne (by rintro rfl; exact hxs.1 ((hfun₂ ha'b' hab) ▸ ha'))).mpr
          hb'y, ha'b'⟩
      · obtain ⟨a', ha'x, ha'b'⟩ := hright b' (List.mem_of_mem_erase hb')
        rcases List.mem_cons.mp ha'x with rfl | ha'x
        · exact absurd (hfun₁ ha'b' hab) (hys.mem_erase_iff.mp hb').1
        · exact ⟨a', ha'x, ha'b'⟩
    rw [Multiset.coe_eq_coe.mpr (List.perm_cons_erase hb), ← Multiset.cons_coe]
    exact Multiset.Rel.cons (hPR hab) hrel

/-- Any two normal-form generalised tables over `σ` generating the same monomial ideal
`G₁.ideal K = G₂.ideal K` (`[CommSemiring K] [Nontrivial K]`) are equivalent up to permutations
of components and unconstrained columns (`G₁.Equiv G₂`). -/
theorem GenTable.IsNormalForm.equiv_of_ideal_eq {G₁ G₂ : GenTable σ}
    (h₁ : G₁.IsNormalForm) (h₂ : G₂.IsNormalForm) (hid : G₁.ideal K = G₂.ideal K) :
    G₁.Equiv G₂ := by
  classical
  let P : LabeledTable σ → LabeledTable σ → Prop := fun A₁ A₂ ↦
    A₁ ∈ G₁.atomize ∧ A₂ ∈ G₂.atomize ∧ Set.range A₁.vars = Set.range A₂.vars
  have hcomp_id : ∀ {A₁ A₂ : LabeledTable σ}, P A₁ A₂ → A₁.ideal K = A₂.ideal K := by
    rintro A₁ A₂ ⟨hA₁, hA₂, hrng⟩
    have hpart (G : GenTable σ) (hG : G.IsNormalForm) {A : LabeledTable σ} (hA : A ∈ G.atomize) :
        minimalMonomialExponents (A.ideal K) =
          {α ∈ minimalMonomialExponents (G.ideal K) | (α.support : Set σ) ⊆ Set.range A.vars} := by
      have hG'p := G.ofAtomize_isProper_iff.mpr hG.isProper
      have hAmin := hG'p.minimalMonomialExponents_ideal_eq (K := K)
      rw [G.ofAtomize_ideal K, G.ofAtomize_components] at hAmin
      ext α; simp only [hAmin, Set.mem_iUnion, exists_prop]
      refine ⟨fun hα ↦ ⟨⟨A, hA, hα⟩, support_subset_range_of_mem_minimal_labeledIdeal
        A.table A.vars (LabeledTable.ideal_def K A ▸ hα)⟩, ?_⟩
      rintro ⟨⟨A', hA', hα⟩, hsub⟩
      have hne : α ≠ 0 := ne_zero_of_mem_minimalMonomialExponents
        ((A'.isProper_iff_ideal_ne_top K).mp (GenTable.isProper_iff.mp hG'p A'
          (G.ofAtomize_components ▸ hA'))) hα
      obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hne
      have hvA' := support_subset_range_of_mem_minimal_labeledIdeal A'.table A'.vars
        (LabeledTable.ideal_def K A' ▸ hα) hv
      have hAeq : A' = A := by
        by_contra hneA
        exact (@List.Pairwise.forall _ _ _ ⟨fun _ _ h ↦ h.symm⟩ G.ofAtomize.pairwise_disjoint
          _ (G.ofAtomize_components ▸ hA') _ (G.ofAtomize_components ▸ hA) hneA).le_bot
          ⟨hvA', hsub hv⟩
      exact hAeq ▸ hα
    rw [(A₁.isMonomialIdeal_ideal K).eq_span_minimalMonomialExponents,
      (A₂.isMonomialIdeal_ideal K).eq_span_minimalMonomialExponents,
      hpart G₁ h₁ hA₁, hpart G₂ h₂ hA₂, hid, hrng]
  have hPR : ∀ {A₁ A₂}, P A₁ A₂ → A₁.UnconstrainedPermEquiv A₂ := fun hP ↦
    LabeledTable.IsNormalForm.unconstrainedPermEquiv_of_ideal_eq
      ((GenTable.isNormalForm_iff.mp (G₁.ofAtomize_isNormalForm_iff.mpr h₁)) _
        (G₁.ofAtomize_components ▸ hP.1))
      ((GenTable.isNormalForm_iff.mp (G₂.ofAtomize_isNormalForm_iff.mpr h₂)) _
        (G₂.ofAtomize_components ▸ hP.2.1)) (hcomp_id hP)
  have hmatch (Ga Gb : GenTable σ) (ha : Ga.IsNormalForm) (hb : Gb.IsNormalForm)
      (hab : Ga.ideal K = Gb.ideal K) {A : LabeledTable σ} (hA : A ∈ Ga.atomize) :
      ∃ B ∈ Gb.atomize, Set.range A.vars = Set.range B.vars := by
    obtain ⟨B, hBmem, hv₀⟩ := Set.mem_iUnion₂.mp
      ((Gb.ofAtomize_components ▸ Gb.ofAtomize.iUnion_vars_eq_univ).symm ▸
        Set.mem_univ (A.vars ⟨0, A.table.cols_pos⟩))
    have hsub (Gx Gy : GenTable σ) (hx : Gx.IsNormalForm) (hy : Gy.IsNormalForm)
        (hxy : Gx.ideal K = Gy.ideal K) {X Y : LabeledTable σ} (hX : X ∈ Gx.atomize)
        (hY : Y ∈ Gy.atomize) {w : σ} (hwX : w ∈ Set.range X.vars) (hwY : w ∈ Set.range Y.vars) :
        Set.range X.vars ⊆ Set.range Y.vars := fun u hu ↦ by
      have hXnf := (GenTable.isNormalForm_iff.mp (Gx.ofAtomize_isNormalForm_iff.mpr hx))
        X (Gx.ofAtomize_components ▸ hX)
      have hconn := hXnf.connected_induce_oneSkeleton (K := K) (Gx.eq_one_of_mem_atomize hX)
      have hreachX : (idealSimplicialComplex (Gx.ideal K)).oneSkeleton.Reachable w u := by
        rw [← Gx.ofAtomize_ideal K]
        have hreach := (Gx.ofAtomize_isProper_iff.mpr hx.isProper)
        exact (hreach.reachable_oneSkeleton_iff_of_mem_components
          (Gx.ofAtomize_components ▸ hX) hwX).mpr ⟨hu, hconn ⟨w, hwX⟩ ⟨u, hu⟩⟩
      rw [hxy, ← Gy.ofAtomize_ideal K] at hreachX
      have hreach := (Gy.ofAtomize_isProper_iff.mpr hy.isProper)
      exact ((hreach.reachable_oneSkeleton_iff_of_mem_components
        (Gy.ofAtomize_components ▸ hY) hwY).mp hreachX).1
    exact ⟨B, hBmem, Set.Subset.antisymm (hsub Ga Gb ha hb hab hA hBmem ⟨_, rfl⟩ hv₀)
      (hsub Gb Ga hb ha hab.symm hBmem hA hv₀ ⟨_, rfl⟩)⟩
  have hfun (G : GenTable σ) {A₁ A₂ B : LabeledTable σ} (hA₁ : A₁ ∈ G.atomize)
      (hA₂ : A₂ ∈ G.atomize) (hB : (Set.range B.vars).Nonempty)
      (heq₁ : Set.range A₁.vars = Set.range B.vars)
      (heq₂ : Set.range A₂.vars = Set.range B.vars) : A₁ = A₂ := by
    by_contra hne; obtain ⟨v, hv⟩ := hB
    exact (@List.Pairwise.forall _ _ _ ⟨fun _ _ h ↦ h.symm⟩ G.ofAtomize.pairwise_disjoint
      _ (G.ofAtomize_components ▸ hA₁) _ (G.ofAtomize_components ▸ hA₂) hne).le_bot
      ⟨heq₁.symm ▸ hv, heq₂.symm ▸ hv⟩
  rw [GenTable.equiv_iff]
  exact multiset_rel_of_nodup_matching P LabeledTable.UnconstrainedPermEquiv hPR
    (fun {a b₁ b₂} ⟨_, hB₁, heq₁⟩ ⟨_, hB₂, heq₂⟩ ↦
      hfun G₂ hB₁ hB₂ ⟨_, ⟨0, a.table.cols_pos⟩, rfl⟩ heq₁.symm heq₂.symm)
    (fun {a₁ a₂ b} ⟨hA₁, _, heq₁⟩ ⟨hA₂, _, heq₂⟩ ↦
      hfun G₁ hA₁ hA₂ ⟨_, ⟨0, b.table.cols_pos⟩, rfl⟩ heq₁ heq₂)
    G₁.atomize G₂.atomize (G₁.ofAtomize_components ▸ G₁.ofAtomize.components_nodup)
    (G₂.ofAtomize_components ▸ G₂.ofAtomize.components_nodup)
    (fun A₁ hA₁ ↦ let ⟨A₂, hA₂, hr⟩ := hmatch G₁ G₂ h₁ h₂ hid hA₁; ⟨A₂, hA₂, hA₁, hA₂, hr⟩)
    (fun A₂ hA₂ ↦ let ⟨A₁, hA₁, hr⟩ := hmatch G₂ G₁ h₂ h₁ hid.symm hA₂
      ⟨A₁, hA₁, hA₁, hA₂, hr.symm⟩)

/-- Every proper table ideal `I` is generated by a normal-form generalised table `G`, unique up
to `GenTable.Equiv`. -/
theorem IsProperTableIdeal.exists_unique_isNormalForm {I : Ideal (MvPolynomial σ K)}
    (hI : IsProperTableIdeal I) :
    ∃ G : GenTable σ, G.IsNormalForm ∧ G.ideal K = I ∧
      ∀ G' : GenTable σ, G'.IsNormalForm → G'.ideal K = I → G'.Equiv G := by
  obtain ⟨G, hG, rfl⟩ := hI.exists_isNormalForm
  exact ⟨G, hG, rfl, fun G' hG' hid ↦ hG'.equiv_of_ideal_eq hG hid⟩

/-- Over `[CommSemiring K] [Nontrivial K]`, every table ideal `I` is either `⊤` or generated by
a unique normal-form generalised table up to `GenTable.Equiv`. -/
theorem IsTableIdeal.eq_top_or_exists_unique_isNormalForm {I : Ideal (MvPolynomial σ K)}
    (hI : IsTableIdeal I) :
    I = ⊤ ∨ ∃ G : GenTable σ, G.IsNormalForm ∧ G.ideal K = I ∧
      ∀ G' : GenTable σ, G'.IsNormalForm → G'.ideal K = I → G'.Equiv G := by
  by_cases htop : I = ⊤
  · exact Or.inl htop
  · exact Or.inr
      ((isProperTableIdeal_iff_isTableIdeal_and_ne_top.mpr ⟨hI, htop⟩).exists_unique_isNormalForm)

/-! ### 2. Non-vacuity sanity checks on concrete normal-form witnesses -/

theorem threeComponentExampleTable₁_zero_mem_possibleFirstVars :
    (0 : Fin 4) ∈ possibleFirstVars (threeComponentExampleTable₁.ideal K) :=
  threeComponentExampleTable₁_isNormalForm.zero_mem_possibleFirstVars (by decide)

theorem threeComponentExampleGenTable_unique_normalForm (G' : GenTable (Fin 8))
    (hG' : G'.IsNormalForm) (hid : G'.ideal K = threeComponentExampleGenTable.ideal K) :
    G'.Equiv threeComponentExampleGenTable :=
  hG'.equiv_of_ideal_eq threeComponentExampleGenTable_isNormalForm hid

end TheoremUniqueness

end Papers.arxiv_2109_11417

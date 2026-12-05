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

public import Papers.arxiv_2109_11417.AlgorithmSound

/-!
# Completeness and Equivalence of the §7 Classification Algorithm

Completeness proofs for every stage of the §7 classification algorithm (`arXiv:2109.11417v1`)—BFS
connected components, Step 1 inductive constrained-variable recovery, Step 2–3 matrix construction
and validation—together with full iff characterizations (§7, `\label{sec:alg}`) and §5.1 Claim 5.1.

## Main declarations

- `Papers.«arxiv-2109.11417».chooseFirstVar_complete`,
  `Papers.«arxiv-2109.11417».findConstrainedOrder_complete`: completeness of Step 1 ordering.
- `Papers.«arxiv-2109.11417».buildAndValidateTable_complete`,
  `Papers.«arxiv-2109.11417».classifyCompOn_complete`: completeness of Steps 2–3 and per-component
  classification.
- `Papers.«arxiv-2109.11417».classifyProperTableOn_isSome_iff_isProperTableIdeal`,
  `Papers.«arxiv-2109.11417».classifyTableOn_isSome_iff_isTableIdeal`,
  `Papers.«arxiv-2109.11417».isTableIdealOn_eq_true_iff`,
  `Papers.«arxiv-2109.11417».isTableIdealFin_eq_true_iff`: exact soundness-and-completeness
  equivalences.
- `Papers.«arxiv-2109.11417».exists_algorithm_deciding_isTableIdeal`,
  `Papers.«arxiv-2109.11417».isTableIdeal_expIdeal_iff_of_nontrivial`: §5.1 Claim 5.1 and base-ring
  invariance of table-ideal membership over `[CommSemiring K] [Nontrivial K]`.

## Source correspondence

Formalizes `arXiv:2109.11417v1` (`main_arxiv2021-09-22.tex`)
under standard Lean axioms: §5.1 Claim 5.1 (L1209–1211) and §7 Algorithm (L1263–1272).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2109_11417

open MvPolynomial

/-! ### 1. Support cardinality, minimal-generator correspondence, and pure-power degrees -/

section MinGenHelpers
variable {σ : Type*} [DecidableEq σ]

private lemma suppCardOn_eq_card_support {C : List σ} (hC : C.Nodup) (α : σ → ℕ) :
    suppCardOn C α = (expFunToFinsupp C α).support.card := by
  rw [suppCardOn_def]
  have hnd : (C.filter (fun v ↦ decide (0 < α v))).Nodup := hC.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext v
  rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_support_expFunToFinsupp_iff]

private lemma expIdeal_eq_labeledIdeal {C : List σ} {B : List (σ → ℕ)}
    (K : Type*) [CommSemiring K] {L : LabeledTable σ}
    (hmin : expFunToFinsupp C '' {α : σ → ℕ | α ∈ B} = minimalMonomialExponents (L.ideal K)) :
    expIdeal C K B = L.ideal K := by
  rw [expIdeal_def, hmin, ← (L.isMonomialIdeal_ideal K).eq_span_minimalMonomialExponents]

omit [DecidableEq σ] in
private lemma single_mem_minimal_of_nf {K : Type*} [CommSemiring K] [Nontrivial K]
    {L : LabeledTable σ} (hL : L.IsNormalForm) (j : Fin L.m) :
    Finsupp.single (L.vars j) (L.table.entry 0 j) ∈ minimalMonomialExponents (L.ideal K) := by
  have hT := LabeledTable.isNormalForm_iff.mp hL
  have hne : L.table.genAlpha ⟨(0, j), Nat.zero_le _⟩ ≠ 0 := by
    rw [Table.genAlpha_apply]; exact (hT.isProper.topEntry_pos j).ne'
  have hmem := (hT.genAlpha_ne_zero_iff_mem_minimalMonomialExponents_labeledIdeal (K := K)
    L.vars ⟨(0, j), Nat.zero_le _⟩).mp hne
  dsimp only at hmem
  rw [Table.genExp_zero, Finsupp.embDomain_single] at hmem
  rwa [LabeledTable.ideal_def]

private lemma hasAllPurePowers_of_spec {C : List σ} {B : List (σ → ℕ)}
    {K : Type*} [CommSemiring K] [Nontrivial K] {L : LabeledTable σ} (hL : L.IsNormalForm)
    (hrng : Set.range L.vars = {v : σ | v ∈ C})
    (hmin : expFunToFinsupp C '' {α : σ → ℕ | α ∈ B} = minimalMonomialExponents (L.ideal K)) :
    hasAllPurePowers C B = true := by
  rw [hasAllPurePowers_eq_true_iff]
  intro v hvC
  obtain ⟨j, rfl⟩ : v ∈ Set.range L.vars := hrng ▸ hvC
  have hmem : Finsupp.single (L.vars j) (L.table.entry 0 j) ∈
      expFunToFinsupp C '' {α : σ → ℕ | α ∈ B} :=
    hmin ▸ single_mem_minimal_of_nf hL j
  obtain ⟨α, hαB, hαeq⟩ := hmem
  refine ⟨α, hαB, isPurePowerOfOn_eq_true_iff.mpr ⟨?_, fun w hwC ↦ ?_⟩⟩
  · have h := DFunLike.congr_fun hαeq (L.vars j)
    rw [expFunToFinsupp_apply_of_mem _ hvC, Finsupp.single_eq_same] at h
    rw [h]; exact (LabeledTable.isProper_iff.mp hL.isProper).topEntry_pos j
  · by_cases hwv : w = L.vars j
    · exact Or.inl hwv
    · right
      have h := DFunLike.congr_fun hαeq w
      rwa [expFunToFinsupp_apply_of_mem _ hwC, Finsupp.single_eq_of_ne hwv] at h

private lemma purePowerDegOn_eq_topEntry {C : List σ} {B : List (σ → ℕ)}
    {K : Type*} [CommSemiring K] [Nontrivial K] {L : LabeledTable σ} (hL : L.IsNormalForm)
    (hrng : Set.range L.vars = {v : σ | v ∈ C})
    (hmin : expFunToFinsupp C '' {α : σ → ℕ | α ∈ B} = minimalMonomialExponents (L.ideal K))
    (j : Fin L.m) :
    purePowerDegOn C B (L.vars j) = L.table.entry 0 j := by
  have hjC : L.vars j ∈ C := show L.vars j ∈ {v : σ | v ∈ C} from hrng ▸ ⟨j, rfl⟩
  have hpow := hasAllPurePowers_eq_true_iff.mp (hasAllPurePowers_of_spec hL hrng hmin) _ hjC
  obtain ⟨α₀, hα₀B, hα₀p⟩ := hpow
  have hne : B.filter (isPurePowerOfOn C (L.vars j)) ≠ [] :=
    List.ne_nil_of_mem (List.mem_filter.mpr ⟨hα₀B, hα₀p⟩)
  obtain ⟨α, hαB, hαp, hαeq, _⟩ := purePowerDegOn_eq_zero_or_mem hne
  have hsupp_eq : expFunToFinsupp C α = Finsupp.single (L.vars j) (α (L.vars j)) := by
    obtain ⟨_, hall⟩ := isPurePowerOfOn_eq_true_iff.mp hαp
    ext w
    by_cases hwC : w ∈ C
    · rw [expFunToFinsupp_apply_of_mem _ hwC]
      by_cases hwj : w = L.vars j
      · subst hwj; simp
      · rw [Finsupp.single_eq_of_ne hwj]
        exact (hall w hwC).resolve_left hwj
    · rw [expFunToFinsupp_apply_of_notMem _ hwC,
        Finsupp.single_eq_of_ne (by rintro rfl; exact hwC hjC)]
  have hmin1 : Finsupp.single (L.vars j) (α (L.vars j)) ∈
      minimalMonomialExponents (L.ideal K) := by
    rw [← hsupp_eq, ← hmin]; exact ⟨α, hαB, rfl⟩
  have hmin2 : Finsupp.single (L.vars j) (L.table.entry 0 j) ∈
      minimalMonomialExponents (L.ideal K) := single_mem_minimal_of_nf hL j
  have hle1 : α (L.vars j) ≤ L.table.entry 0 j := by
    by_contra! hgt
    have heq := (isAntichain_minimalMonomialExponents (L.ideal K)).eq hmin2 hmin1
      (Finsupp.single_le_iff.mpr (by rw [Finsupp.single_eq_same]; exact hgt.le))
    have hd := DFunLike.congr_fun heq (L.vars j)
    simp only [Finsupp.single_eq_same] at hd
    omega
  have hsing := (isAntichain_minimalMonomialExponents (L.ideal K)).eq hmin1 hmin2
    (Finsupp.single_le_iff.mpr (by rw [Finsupp.single_eq_same]; exact hle1))
  have hd := DFunLike.congr_fun hsing (L.vars j)
  simp only [Finsupp.single_eq_same] at hd
  exact hαeq.symm.trans hd

private lemma purePowerDegOn_eq_purePowerDeg {C : List σ} {B : List (σ → ℕ)}
    {K : Type*} [CommSemiring K] [Nontrivial K] {L : LabeledTable σ} (hL : L.IsNormalForm)
    (hrng : Set.range L.vars = {v : σ | v ∈ C})
    (hmin : expFunToFinsupp C '' {α : σ → ℕ | α ∈ B} = minimalMonomialExponents (L.ideal K))
    {v : σ} (hv : v ∈ C) :
    purePowerDegOn C B v = purePowerDeg (L.ideal K) v := by
  obtain ⟨j, rfl⟩ : v ∈ Set.range L.vars := hrng ▸ hv
  rw [purePowerDegOn_eq_topEntry hL hrng hmin j, LabeledTable.ideal_def,
    (LabeledTable.isNormalForm_iff.mp hL).purePowerDeg_labeledIdeal]

end MinGenHelpers

/-! ### 2. Completeness of `chooseFirstVar` and `findConstrainedOrder` (Step 1) -/

section Step1Completeness
variable {σ : Type*} [DecidableEq σ]

private lemma possibleFirstVarsOn_spec {C : List σ} (hC : C.Nodup) {B : List (σ → ℕ)}
    {K : Type*} [CommSemiring K] [Nontrivial K] {L : LabeledTable σ} (hL : L.IsNormalForm)
    (hs : 0 < L.s)
    (hmin : expFunToFinsupp C '' {α : σ → ℕ | α ∈ B} = minimalMonomialExponents (L.ideal K)) :
    let nonPure := B.filter (fun α ↦ decide (1 < suppCardOn C α))
    nonPure ≠ [] ∧ (possibleFirstVarsOn C B).Nodup ∧
      ∀ v : σ, v ∈ possibleFirstVarsOn C B ↔ v ∈ C ∧ v ∈ possibleFirstVars (L.ideal K) := by
  have hT := LabeledTable.isNormalForm_iff.mp hL
  obtain ⟨j₀, hj₀, hne₀⟩ := hT.exists_last_row_ne_zero hs
  let p₀ : TableGenIdx L.s L.m := ⟨(⟨L.s, Nat.lt_succ_self L.s⟩, j₀), hj₀⟩
  have hp₀ : L.table.genAlpha p₀ ≠ 0 := by rw [Table.genAlpha_apply]; exact hne₀
  have hmem₀ : (L.table.genExp p₀.1.1 p₀.1.2).embDomain L.vars ∈
      minimalMonomialExponents (L.ideal K) := by
    rw [LabeledTable.ideal_def]
    exact (hT.genAlpha_ne_zero_iff_mem_minimalMonomialExponents_labeledIdeal L.vars p₀).mp hp₀
  obtain ⟨α₀, hα₀B, hα₀eq⟩ := hmin ▸ hmem₀
  have hcard₀ : 1 < suppCardOn C α₀ := by
    rw [suppCardOn_eq_card_support hC, hα₀eq, Finsupp.support_embDomain, Finset.card_map,
      hT.card_support_genExp _ _ hj₀]
    dsimp [p₀]; omega
  rw [possibleFirstVarsOn_def]
  rcases hfilt : B.filter (fun α ↦ decide (1 < suppCardOn C α)) with _ | ⟨a, rest⟩
  · exfalso
    have hm : α₀ ∈ B.filter (fun α ↦ decide (1 < suppCardOn C α)) :=
      List.mem_filter.mpr ⟨hα₀B, decide_eq_true hcard₀⟩
    rw [hfilt] at hm; cases hm
  · refine ⟨by simp, hC.filter _, fun v ↦ ?_⟩
    simp only [List.mem_filter, List.all_eq_true, decide_eq_true_eq]
    have ha_mem : a ∈ B.filter (fun α ↦ decide (1 < suppCardOn C α)) := by
      rw [hfilt]; exact List.mem_cons_self
    constructor
    · rintro ⟨hvC, hrest⟩
      refine ⟨hvC, mem_possibleFirstVars_iff.mpr ⟨a v, fun γ hγ hcard ↦ ?_⟩⟩
      obtain ⟨α, hαB, rfl⟩ := hmin ▸ hγ
      have hsupp : 1 < suppCardOn C α := by rwa [suppCardOn_eq_card_support hC]
      have hα_filt : α ∈ a :: rest := hfilt ▸ List.mem_filter.mpr ⟨hαB, decide_eq_true hsupp⟩
      rw [expFunToFinsupp_apply_of_mem _ hvC]
      rcases List.mem_cons.mp hα_filt with rfl | hαrest
      · rfl
      · exact hrest α hαrest
    · rintro ⟨hvC, hvF⟩
      obtain ⟨c, hc⟩ := mem_possibleFirstVars_iff.mp hvF
      have ha_eq : a v = c := by
        obtain ⟨haB, hac⟩ := List.mem_filter.mp ha_mem
        rw [decide_eq_true_eq, suppCardOn_eq_card_support hC] at hac
        rw [← expFunToFinsupp_apply_of_mem a hvC]
        exact hc _ (hmin ▸ ⟨a, haB, rfl⟩) hac
      refine ⟨hvC, fun α hαrest ↦ ?_⟩
      have hα_filt : α ∈ B.filter (fun α ↦ decide (1 < suppCardOn C α)) :=
        hfilt ▸ List.mem_cons_of_mem a hαrest
      obtain ⟨hαB, hαc⟩ := List.mem_filter.mp hα_filt
      rw [decide_eq_true_eq, suppCardOn_eq_card_support hC] at hαc
      rw [← expFunToFinsupp_apply_of_mem α hvC, ha_eq]
      exact hc _ (hmin ▸ ⟨α, hαB, rfl⟩) hαc

private lemma foldl_min_nat_spec {α : Type*} (f : α → ℕ) (xs : List α) (init : ℕ) :
    xs.foldl (fun m x ↦ min m (f x)) init ≤ init ∧
      (∀ x ∈ xs, xs.foldl (fun m y ↦ min m (f y)) init ≤ f x) ∧
      (xs.foldl (fun m x ↦ min m (f x)) init = init ∨
        ∃ x ∈ xs, xs.foldl (fun m y ↦ min m (f y)) init = f x) := by
  induction xs generalizing init with
  | nil => exact ⟨le_rfl, by simp, Or.inl rfl⟩
  | cons a xs' ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2, h3⟩ := ih (min init (f a))
    refine ⟨h1.trans (min_le_left _ _), fun x hx ↦ hx.elim
      (fun heq ↦ heq ▸ h1.trans (min_le_right _ _)) (h2 x), ?_⟩
    rcases h3 with heq | ⟨y, hy, heq⟩
    · rcases min_cases init (f a) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · exact Or.inl (heq.trans hmin)
      · exact Or.inr ⟨a, Or.inl rfl, heq.trans hmin⟩
    · exact Or.inr ⟨y, Or.inr hy, heq⟩

private lemma uniqueMinPurePowerOn_eq_some {C : List σ} {B : List (σ → ℕ)}
    {F : List σ} (hFnd : F.Nodup) {x₀ : σ} (hx₀ : x₀ ∈ F)
    (hstrict : ∀ v ∈ F, v = x₀ ∨ purePowerDegOn C B x₀ < purePowerDegOn C B v) :
    uniqueMinPurePowerOn C B F = some x₀ := by
  rw [uniqueMinPurePowerOn_def]
  rcases F with _ | ⟨v₀, vs⟩
  · cases hx₀
  · let dmin := vs.foldl (fun m v ↦ min m (purePowerDegOn C B v)) (purePowerDegOn C B v₀)
    obtain ⟨hle0, hlevs, heq⟩ := foldl_min_nat_spec (purePowerDegOn C B) vs (purePowerDegOn C B v₀)
    have hle_all : ∀ v ∈ v₀ :: vs, dmin ≤ purePowerDegOn C B v := fun v hv ↦
      (List.mem_cons.mp hv).elim (fun h ↦ h ▸ hle0) (hlevs v)
    have hdmin_eq : dmin = purePowerDegOn C B x₀ := by
      refine le_antisymm (hle_all x₀ hx₀) ?_
      rcases heq with h0 | ⟨y, hy, hyeq⟩
      · rw [show dmin = purePowerDegOn C B v₀ from h0]
        rcases hstrict v₀ List.mem_cons_self with rfl | hlt
        · exact le_rfl
        · exact hlt.le
      · rw [show dmin = purePowerDegOn C B y from hyeq]
        rcases hstrict y (List.mem_cons_of_mem v₀ hy) with rfl | hlt
        · exact le_rfl
        · exact hlt.le
    have hfilt : (v₀ :: vs).filter (fun v ↦ decide (purePowerDegOn C B v = dmin)) = [x₀] := by
      have hnd_filt : ((v₀ :: vs).filter (fun v ↦ decide (purePowerDegOn C B v = dmin))).Nodup :=
        hFnd.filter _
      have hall : ∀ v, v ∈ (v₀ :: vs).filter (fun v ↦ decide (purePowerDegOn C B v = dmin)) ↔
          v = x₀ := fun v ↦ by
        simp only [List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨hv, hdv⟩
          rcases hstrict v hv with rfl | hlt
          · rfl
          · exfalso; rw [hdv, hdmin_eq] at hlt; exact (Nat.lt_irrefl _) hlt
        · rintro rfl; exact ⟨hx₀, hdmin_eq.symm⟩
      rcases hL : (v₀ :: vs).filter (fun v ↦ decide (purePowerDegOn C B v = dmin)) with
        _ | ⟨y, ys⟩
      · exfalso; exact absurd ((hall x₀).mpr rfl) (by simp [hL])
      · have hy : y = x₀ := (hall y).mp (by rw [hL]; exact List.mem_cons_self)
        rcases ys with _ | ⟨z, zs⟩
        · exact congrArg (· :: []) hy
        · exfalso
          have hz : z = y := ((hall z).mp (by rw [hL]; simp)).trans hy.symm
          have := (List.nodup_cons.mp (hL ▸ hnd_filt)).1
          simp [hz] at this
    change (match (v₀ :: vs).filter (fun v ↦ decide (purePowerDegOn C B v = dmin)) with
      | [xstar] => some xstar | _ => none) = some x₀
    rw [hfilt]

/-- Completeness of single-step variable selection `chooseFirstVar`: on any normal-form
component `(C, B)` with `0 < L.s`, `chooseFirstVar C B` returns the unique first constrained
variable `L.vars 0` and its colon exponent `d₀ - α_{0,0}`. -/
theorem chooseFirstVar_complete {C : List σ} (hC : C.Nodup) {B : List (σ → ℕ)}
    {K : Type*} [CommSemiring K] [Nontrivial K] {L : LabeledTable σ} (hL : L.IsNormalForm)
    (hs : 0 < L.s) (hrng : Set.range L.vars = {v : σ | v ∈ C})
    (hmin : expFunToFinsupp C '' {α : σ → ℕ | α ∈ B} = minimalMonomialExponents (L.ideal K)) :
    chooseFirstVar C B = some (L.vars ⟨0, L.table.cols_pos⟩,
      L.table.entry 0 ⟨0, L.table.cols_pos⟩ - L.table.diagAlpha ⟨0, hs⟩) := by
  rw [chooseFirstVar_def]
  have hpow := hasAllPurePowers_of_spec hL hrng hmin
  rw [ite_eq_right (by simp [hpow])]
  obtain ⟨hne, hFnd, hFspec⟩ := possibleFirstVarsOn_spec hC hL hs hmin
  rcases hfilt : B.filter (fun α ↦ decide (1 < suppCardOn C α)) with _ | ⟨a, rest⟩
  · exact absurd hfilt hne
  · let x₀ := L.vars ⟨0, L.table.cols_pos⟩
    have hx₀C : x₀ ∈ C := show x₀ ∈ {v : σ | v ∈ C} from hrng ▸ ⟨_, rfl⟩
    have hx₀F : x₀ ∈ possibleFirstVarsOn C B :=
      (hFspec x₀).mpr ⟨hx₀C, hL.firstVar_mem_possibleFirstVars hs⟩
    have hstrict : ∀ v ∈ possibleFirstVarsOn C B,
        v = x₀ ∨ purePowerDegOn C B x₀ < purePowerDegOn C B v := fun v hv ↦ by
      obtain ⟨hvC, hvF⟩ := (hFspec v).mp hv
      rcases hL.firstVar_min_purePowerDeg (K := K) hs (hrng ▸ hvC) hvF with rfl | hlt
      · exact Or.inl rfl
      · right
        rwa [purePowerDegOn_eq_purePowerDeg hL hrng hmin hx₀C,
          purePowerDegOn_eq_purePowerDeg hL hrng hmin hvC]
    rw [uniqueMinPurePowerOn_eq_some hFnd hx₀F hstrict]
    dsimp only
    have ha_filt : a ∈ B.filter (fun α ↦ decide (1 < suppCardOn C α)) := by
      rw [hfilt]; exact List.mem_cons_self
    obtain ⟨haB, hacard⟩ := List.mem_filter.mp ha_filt
    rw [decide_eq_true_eq, suppCardOn_eq_card_support hC] at hacard
    have hT := LabeledTable.isNormalForm_iff.mp hL
    have ha_min : expFunToFinsupp C a ∈ minimalMonomialExponents (L.ideal K) :=
      hmin ▸ ⟨a, haB, rfl⟩
    rw [LabeledTable.ideal_def, L.table.minimalMonomialExponents_labeledIdeal_eq L.vars] at ha_min
    obtain ⟨δ, hδ, hδeq⟩ := ha_min
    obtain ⟨⟨⟨r, j⟩, hrj⟩, _, rfl⟩ := hT.mem_minimalMonomialExponents_ideal_iff.mp hδ
    have hr_pos : 0 < r.1 := by
      have hcard := congrArg Finset.card (congrArg Finsupp.support hδeq)
      rw [Finsupp.support_embDomain, Finset.card_map, hT.card_support_genExp r j hrj] at hcard
      rw [← hcard] at hacard
      omega
    have ha_val : a x₀ =
        L.table.entry 0 ⟨0, L.table.cols_pos⟩ - L.table.diagAlpha ⟨0, hs⟩ := by
      have hv := DFunLike.congr_fun hδeq x₀
      rw [expFunToFinsupp_apply_of_mem _ hx₀C] at hv
      rw [← hv, show x₀ = L.vars ⟨0, L.table.cols_pos⟩ from rfl, Finsupp.embDomain_apply_self,
        L.table.genExp_apply_of_lt r j ⟨0, L.table.cols_pos⟩ hr_pos,
        ← L.table.sum_entry_lt_eq_sum_le_of_lt ⟨1, Nat.succ_lt_succ hs⟩ _ Nat.zero_lt_one]
      have hsum1 : (∑ u : Fin L.s with u.1 < 1, L.table.entry u.succ ⟨0, L.table.cols_pos⟩) =
          L.table.diagAlpha ⟨0, hs⟩ := by
        rw [L.table.diagAlpha_apply]
        refine Finset.sum_eq_single (⟨0, hs⟩ : Fin L.s) (fun u hu hne ↦ ?_) (fun hnot ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          exact absurd (Fin.ext (by omega : u.1 = 0)) hne
        · exact absurd (by simp) hnot
      rw [hsum1]
    have hd_val : purePowerDegOn C B x₀ = L.table.entry 0 ⟨0, L.table.cols_pos⟩ :=
      purePowerDegOn_eq_topEntry hL hrng hmin ⟨0, L.table.cols_pos⟩
    have hc_pos : 0 < a x₀ := by
      have hmem0 : (⟨0, L.table.cols_pos⟩ : Fin L.m) ∈ (L.table.genExp r j).support := by
        rw [hT.support_genExp]
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨by simp, hr_pos⟩)
      have hv := DFunLike.congr_fun hδeq x₀
      rw [expFunToFinsupp_apply_of_mem _ hx₀C,
        show x₀ = L.vars ⟨0, L.table.cols_pos⟩ from rfl, Finsupp.embDomain_apply_self] at hv
      rw [← hv]; exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem0)
    have hc_lt : a x₀ < purePowerDegOn C B x₀ := by
      rw [ha_val, hd_val]
      have hdiag_pos : 0 < L.table.diagAlpha ⟨0, hs⟩ :=
        Nat.pos_of_ne_zero (((Table.isNormalForm_iff_of_pos hs).mp hT).1 ⟨0, hs⟩)
      have hle := L.table.diagAlpha_le_topEntry ⟨0, hs⟩
      omega
    rw [ha_val, ite_eq_left ⟨by omega, by rw [← ha_val]; exact hc_lt⟩]

private lemma expFunToFinsupp_subVar (C : List σ) (x : σ) (c : ℕ) (α : σ → ℕ) :
    expFunToFinsupp C (subVar x c α) = expFunToFinsupp C α - Finsupp.single x c := by
  ext w
  rw [Finsupp.tsub_apply, expFunToFinsupp_apply, expFunToFinsupp_apply, subVar_apply]
  by_cases hwC : w ∈ C
  · rw [ite_eq_left hwC, ite_eq_left hwC]
    by_cases hwx : w = x
    · subst hwx; simp
    · simp [hwx]
  · simp [hwC]

private lemma expIdeal_subVar_eq_colon {C : List σ} {B : List (σ → ℕ)}
    (K : Type*) [CommSemiring K] (x : σ) (c : ℕ) :
    expIdeal C K (B.map (subVar x c)) =
      (expIdeal C K B).colon ({(X x : MvPolynomial σ K) ^ c} : Set (MvPolynomial σ K)) := by
  rw [X_pow_eq_monomial,
    (isMonomialIdeal_expIdeal C K B).colon_singleton_monomial (Finsupp.single x c), expIdeal_def]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
    obtain ⟨α, hαB, rfl⟩ := List.mem_map.mp hβ
    rw [expFunToFinsupp_subVar]
    refine Ideal.subset_span ⟨expFunToFinsupp C α, ?_, rfl⟩
    exact mem_monomialUpperSet_iff.mpr
      (by rw [expIdeal_def]; exact Ideal.subset_span ⟨_, ⟨α, hαB, rfl⟩, rfl⟩)
  · rintro _ ⟨δ, hδ, rfl⟩
    rcases subsingleton_or_nontrivial K with _ | _
    · change monomial (δ - Finsupp.single x c) (1 : K) ∈ _
      rw [Subsingleton.elim (monomial (δ - Finsupp.single x c) (1 : K)) 0]
      exact Ideal.zero_mem _
    obtain ⟨α, hαB, hle⟩ := (mem_monomialUpperSet_expIdeal_iff (K := K)).mp hδ
    refine monomial_one_mem_of_le (α := expFunToFinsupp C (subVar x c α))
      (β := δ - Finsupp.single x c) ?_
      (Ideal.subset_span ⟨_, ⟨subVar x c α, List.mem_map.mpr ⟨α, hαB, rfl⟩, rfl⟩, rfl⟩)
    rw [expFunToFinsupp_subVar]
    exact fun w ↦ Nat.sub_le_sub_right (hle w) (Finsupp.single x c w)

/-- Completeness of inductive variable ordering `findConstrainedOrder`: recovers the exact
initial list `[L.vars 0, ..., L.vars (s - 1)]` of constrained variables in order. -/
theorem findConstrainedOrder_complete :
    ∀ rem : ℕ, 0 < rem → ∀ {C : List σ}, C.Nodup → ∀ {B : List (σ → ℕ)},
      ∀ {K : Type*} [CommSemiring K] [Nontrivial K], ∀ {L : LabeledTable σ},
      L.IsNormalForm → L.s = rem → Set.range L.vars = {v : σ | v ∈ C} →
      expFunToFinsupp C '' {α : σ → ℕ | α ∈ B} = minimalMonomialExponents (L.ideal K) →
      findConstrainedOrder rem C B =
        some (List.ofFn fun k : Fin L.s ↦ L.vars ⟨k.1, k.2.trans L.table.lt_cols⟩) := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | ind rem ih =>
    intro hrem C hC B K _ _ L hL hs hrng hmin
    rcases rem with _ | rem'
    · omega
    · rcases rem' with _ | rem''
      · rw [findConstrainedOrder_one]
        have hs1 : 0 < L.s := hs ▸ Nat.zero_lt_one
        rw [chooseFirstVar_complete hC hL hs1 hrng hmin]
        simp only [Option.map_some]
        congr 1
        refine List.ext_getElem (by simp [hs]) fun i hi _ ↦ ?_
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; simp [List.getElem_ofFn]
      · rw [findConstrainedOrder_succ_succ]
        have hs2 : 1 < L.s := by omega
        have hs0 : 0 < L.s := Nat.zero_lt_of_lt hs2
        rw [chooseFirstVar_complete hC hL hs0 hrng hmin]
        dsimp only
        let xstar := L.vars ⟨0, L.table.cols_pos⟩
        let c := L.table.entry 0 ⟨0, L.table.cols_pos⟩ - L.table.diagAlpha ⟨0, hs0⟩
        let Bcol := minimalizeOn C (B.map (subVar xstar c))
        let Cnext := C.filter (fun v ↦ Bcol.any (fun α ↦ decide (1 < suppCardOn C α ∧ 0 < α v)))
        let Bnext := Bcol.filter (fun α ↦ C.all (fun w ↦ decide (0 < α w → w ∈ Cnext)))
        obtain ⟨L'', isol, hL''nf, hL''s, hL''sub, hcon, hisol, hdisj, _, hid⟩ :=
          (LabeledTable.isNormalForm_iff.mp hL).tailSubtable_split hs2 L.vars
        let S0 := LabeledTable.singleton xstar (L.table.diagAlpha ⟨0, hs0⟩)
        let isol' := S0 :: isol
        have ha11_pos : 0 < L.table.diagAlpha ⟨0, hs0⟩ :=
          Nat.pos_of_ne_zero (((Table.isNormalForm_iff_of_pos hs0).mp
            (LabeledTable.isNormalForm_iff.mp hL)).1 ⟨0, hs0⟩)
        have hdisj_x : Disjoint (Set.range L''.vars) (Set.range S0.vars) := by
          rw [LabeledTable.range_singleton_vars, Set.disjoint_singleton_right]
          intro hmem
          obtain ⟨j, hj⟩ := hL''sub hmem
          have hval := congrArg Fin.val (L.vars.injective hj)
          change (Table.tailEmb L.m j).1 = 0 at hval
          rw [Table.tailEmb_apply] at hval; dsimp at hval; omega
        have hisol' : ∀ S ∈ isol', ∃ v d, 0 < d ∧ S = LabeledTable.singleton v d := fun S hS ↦ by
          rcases List.mem_cons.mp hS with rfl | hS'
          · exact ⟨xstar, L.table.diagAlpha ⟨0, hs0⟩, ha11_pos, rfl⟩
          · obtain ⟨v, d, hd, hS_eq, _⟩ := hisol S hS'
            exact ⟨v, d, hd, hS_eq⟩
        have hdisj' : ∀ S ∈ isol', Disjoint (Set.range L''.vars) (Set.range S.vars) := fun S hS ↦ by
          rcases List.mem_cons.mp hS with rfl | hS'
          · exact hdisj_x
          · exact hdisj S hS'
        have hsup_eq : L''.ideal K ⊔ ⨆ S ∈ isol', S.ideal K =
            (L.ideal K).colon ({(X xstar : MvPolynomial σ K) ^ c} : Set (MvPolynomial σ K)) := by
          have hbi : (⨆ S ∈ isol', S.ideal K) = S0.ideal K ⊔ ⨆ S ∈ isol, S.ideal K := by
            refine le_antisymm (iSup₂_le fun S hS ↦ (List.mem_cons.mp hS).elim (· ▸ le_sup_left)
              fun hS' ↦ (le_iSup₂ (f := fun A (_ : A ∈ isol) ↦ A.ideal K) S hS').trans
                le_sup_right)
              (sup_le (le_iSup₂ (f := fun A (_ : A ∈ isol') ↦ A.ideal K) S0 List.mem_cons_self)
                (iSup₂_le fun S hS ↦ le_iSup₂ (f := fun A (_ : A ∈ isol') ↦ A.ideal K) S
                  (List.mem_cons_of_mem S0 hS)))
          dsimp only [S0, xstar, c]
          rw [hbi, sup_left_comm, hid K,
            show L.ideal K = L.table.labeledIdeal K L.vars from LabeledTable.ideal_def K L]
          exact (L.table.colon_labeledIdeal_eq_singleton_sup_tailSubtable hs0 K L.vars).symm
        have hBcol_min : expFunToFinsupp C '' {α : σ → ℕ | α ∈ Bcol} =
            minimalMonomialExponents (L''.ideal K ⊔ ⨆ S ∈ isol', S.ideal K) := by
          rw [hsup_eq, ← expIdeal_eq_labeledIdeal (K := K) hmin,
            ← expIdeal_subVar_eq_colon, minimalMonomialExponents_expIdeal_minimalizeOn]
        obtain ⟨_, hL''rng, hL''min⟩ := Table.minimalMonomialExponents_tailSubtable_split (K := K)
          hL''nf (by omega) hisol' hdisj'
        have hL''subC : Set.range L''.vars ⊆ {v : σ | v ∈ C} := hrng ▸
          hL''sub.trans (by rintro _ ⟨j, rfl⟩; exact ⟨_, rfl⟩)
        have hCnext_nd : Cnext.Nodup := hC.filter _
        have hCnext_rng : Set.range L''.vars = {v : σ | v ∈ Cnext} := by
          ext v
          rw [hL''rng v, ← hBcol_min]
          change (∃ γ ∈ expFunToFinsupp C '' {α : σ → ℕ | α ∈ Bcol},
              1 < γ.support.card ∧ v ∈ γ.support) ↔
            v ∈ C.filter (fun w ↦ Bcol.any (fun α ↦ decide (1 < suppCardOn C α ∧ 0 < α w)))
          rw [List.mem_filter, List.any_eq_true]
          constructor
          · rintro ⟨γ, ⟨α, hα, rfl⟩, hcard, hv⟩
            have hvC : v ∈ C ∧ 0 < α v := mem_support_expFunToFinsupp_iff.mp hv
            exact ⟨hvC.1, α, hα, decide_eq_true
              ⟨by rwa [suppCardOn_eq_card_support hC], hvC.2⟩⟩
          · rintro ⟨hvC, α, hα, hdec⟩
            obtain ⟨hcard, hvpos⟩ := of_decide_eq_true hdec
            exact ⟨expFunToFinsupp C α, ⟨α, hα, rfl⟩,
              by rwa [← suppCardOn_eq_card_support hC],
              mem_support_expFunToFinsupp_iff.mpr ⟨hvC, hvpos⟩⟩
        have hBnext_zero : ∀ α ∈ Bnext, ∀ w ∉ Cnext, α w = 0 := fun α hα w hw ↦ by
          obtain ⟨hαBcol, hαall⟩ := List.mem_filter.mp hα
          by_cases hwC : w ∈ C
          · by_contra hne
            have := of_decide_eq_true (List.all_eq_true.mp hαall w hwC) (Nat.pos_of_ne_zero hne)
            exact hw this
          · exact minimalizeOn_not_mem_zero hαBcol hwC
        have hBnext_min : expFunToFinsupp Cnext '' {α : σ → ℕ | α ∈ Bnext} =
            minimalMonomialExponents (L''.ideal K) := by
          rw [hL''min, ← hBcol_min]
          ext γ; simp only [Set.mem_image, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨α, hα, rfl⟩
            obtain ⟨hαBcol, _⟩ := List.mem_filter.mp hα
            have hfin_eq : expFunToFinsupp C α = expFunToFinsupp Cnext α := Finsupp.ext fun w ↦ by
              by_cases hwCnext : w ∈ Cnext
              · rw [expFunToFinsupp_apply_of_mem _ hwCnext,
                  expFunToFinsupp_apply_of_mem _ (List.mem_filter.mp hwCnext).1]
              · rw [expFunToFinsupp_apply_of_notMem _ hwCnext]
                by_cases hwC : w ∈ C
                · rw [expFunToFinsupp_apply_of_mem _ hwC, hBnext_zero α hα w hwCnext]
                · rw [expFunToFinsupp_apply_of_notMem _ hwC]
            refine ⟨⟨α, hαBcol, hfin_eq⟩, fun w hw ↦ ?_⟩
            rw [Finset.mem_coe, Finsupp.mem_support_iff, expFunToFinsupp_apply] at hw
            split_ifs at hw with hwCnext
            · exact hCnext_rng ▸ hwCnext
            · exact absurd rfl hw
          · rintro ⟨⟨α, hαBcol, rfl⟩, hsub⟩
            have hαBnext : α ∈ Bnext := by
              refine List.mem_filter.mpr ⟨hαBcol, List.all_eq_true.mpr fun w hwC ↦ ?_⟩
              rw [decide_eq_true_eq]; intro hwpos
              have hwsupp : w ∈ (expFunToFinsupp C α).support :=
                mem_support_expFunToFinsupp_iff.mpr ⟨hwC, hwpos⟩
              exact (Set.ext_iff.mp hCnext_rng w).mp (hsub hwsupp)
            refine ⟨α, hαBnext, Finsupp.ext fun w ↦ ?_⟩
            by_cases hwCnext : w ∈ Cnext
            · rw [expFunToFinsupp_apply_of_mem _ hwCnext,
                expFunToFinsupp_apply_of_mem _ (List.mem_filter.mp hwCnext).1]
            · rw [expFunToFinsupp_apply_of_notMem _ hwCnext]
              by_cases hwC : w ∈ C
              · rw [expFunToFinsupp_apply_of_mem _ hwC, (hBnext_zero α hαBnext w hwCnext).symm]
              · rw [expFunToFinsupp_apply_of_notMem _ hwC]
        have ih_res := ih (rem'' + 1) (Nat.lt_succ_self _) (Nat.succ_pos _) hCnext_nd
          hL''nf (by omega) hCnext_rng hBnext_min
        change (findConstrainedOrder (rem'' + 1) Cnext Bnext).map (xstar :: ·) = _
        rw [ih_res, Option.map_some]
        congr 1
        refine List.ext_getElem (by simp [hL''s, hs]) fun i hi _ ↦ ?_
        rcases i with _ | i'
        · simp [xstar]
        · simp only [List.getElem_cons_succ, List.getElem_ofFn]
          have hi' : i' < L''.s := by simp at hi; omega
          have hi'm : i' < L''.m := hi'.trans L''.table.lt_cols
          exact hcon ⟨i', by omega⟩ hi'm

end Step1Completeness

/-! ### 3. Completeness of Step 2–3 (`buildAndValidateTable`, `classifyCompOn`) -/

section Step23Completeness
variable {σ : Type*} [DecidableEq σ]

private lemma superdiagLoop_eq_entry {C : List σ} {B : List (σ → ℕ)}
    {K : Type*} [CommSemiring K] [Nontrivial K] {s m : ℕ} {T : Table s m} (hT : T.IsNormalForm)
    (vars : Fin m ↪ σ) (hrng : Set.range vars = {v : σ | v ∈ C})
    (hmin : expFunToFinsupp C '' {α : σ → ℕ | α ∈ B} =
      minimalMonomialExponents (T.labeledIdeal K vars)) :
    ∀ k : ℕ, k ≤ s → ∀ (i : Fin s) (j : Fin m), i.1 < k → i.1 < j.1 →
      superdiagLoop B vars (fun t ↦ purePowerDegOn C B (vars t)) k (fun _ _ ↦ 0) i j =
        T.entry i.succ j := by
  let L : LabeledTable σ := ⟨s, m, T, vars⟩
  have hL : L.IsNormalForm := (LabeledTable.mk_isNormalForm_iff s m T vars).mpr hT
  have hLrng : Set.range L.vars = {v : σ | v ∈ C} := hrng
  have hLmin : expFunToFinsupp C '' {α : σ → ℕ | α ∈ B} = minimalMonomialExponents (L.ideal K) :=
    by rw [LabeledTable.mk_ideal]; exact hmin
  have htop : ∀ t : Fin m, purePowerDegOn C B (vars t) = T.entry 0 t := fun t ↦
    purePowerDegOn_eq_topEntry hL hLrng hLmin t
  intro k; induction k with
  | zero => intro _ i _ hik _; omega
  | succ k ih =>
    intro hks i j hik hij
    rw [superdiagLoop_succ]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hik) with hik' | rfl
    · rw [ite_eq_right (by omega), ih (Nat.le_of_lt hks) i j hik' hij]
    · rw [ite_eq_left ⟨rfl, hij⟩]
      let p : TableGenIdx s m := ⟨(i.succ, j), Nat.succ_le_of_lt hij⟩
      have hsupp_eq : (T.genExp i.succ j).support =
          Finset.univ.filter (fun t : Fin m ↦ t.1 ≤ i.1) ∪ {j} := by
        rw [hT.support_genExp]; ext t; simp
      have hall_support_eq : ∀ α ∈ B, hasSupportPrefixAdd vars i.1 j α = true →
          expFunToFinsupp C α = (T.genExp i.succ j).embDomain vars := fun α hα hhas ↦ by
        rw [hasSupportPrefixAdd_eq_true_iff] at hhas
        have hαmem : expFunToFinsupp C α ∈ minimalMonomialExponents (T.labeledIdeal K vars) :=
          hmin ▸ ⟨α, hα, rfl⟩
        rw [T.minimalMonomialExponents_labeledIdeal_eq vars] at hαmem
        obtain ⟨δ, hδ, hδeq⟩ := hαmem
        obtain ⟨q, _, rfl⟩ := hT.mem_minimalMonomialExponents_ideal_iff.mp hδ
        have hqsupp : (T.genExp q.1.1 q.1.2).support = (T.genExp i.succ j).support := by
          rw [hsupp_eq]; ext t
          have htC : vars t ∈ C := show vars t ∈ {v : σ | v ∈ C} from hrng ▸ ⟨t, rfl⟩
          have ht := DFunLike.congr_fun hδeq (vars t)
          rw [expFunToFinsupp_apply_of_mem _ htC, Finsupp.embDomain_apply_self] at ht
          simp only [Finsupp.mem_support_iff, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_singleton]
          rw [ht, ← Nat.pos_iff_ne_zero]; exact hhas t
        have hqp : q = p := hT.support_genExp_injective hqsupp
        rw [← hδeq, hqp]
      by_cases h0 : T.entry i.succ j = 0
      · cases hfind : B.find? (hasSupportPrefixAdd vars i.1 j) with
        | none => exact h0.symm
        | some α =>
          exfalso
          have hαB := List.mem_of_find?_eq_some hfind
          have hαp : hasSupportPrefixAdd vars i.1 j α = true :=
            List.find?_some (p := hasSupportPrefixAdd vars i.1 j) hfind
          have hα_exp := hall_support_eq α hαB hαp
          have hmin_mem : (T.genExp p.1.1 p.1.2).embDomain vars ∈
              minimalMonomialExponents (T.labeledIdeal K vars) := by
            rw [← hα_exp, ← hmin]; exact ⟨α, hαB, rfl⟩
          have hne := (hT.genAlpha_ne_zero_iff_mem_minimalMonomialExponents_labeledIdeal
            (K := K) vars p).mpr hmin_mem
          rw [Table.genAlpha_apply] at hne; exact hne h0
      · have hmem_exp : (T.genExp i.succ j).embDomain vars ∈
            expFunToFinsupp C '' {α : σ → ℕ | α ∈ B} := by
          rw [hmin]
          exact (hT.genAlpha_ne_zero_iff_mem_minimalMonomialExponents_labeledIdeal
            (K := K) vars p).mp (by rw [Table.genAlpha_apply]; exact h0)
        obtain ⟨α₀, hα₀B, hα₀eq⟩ := hmem_exp
        have hhas₀ : hasSupportPrefixAdd vars i.1 j α₀ = true := by
          rw [hasSupportPrefixAdd_eq_true_iff]; intro t
          have htC : vars t ∈ C := show vars t ∈ {v : σ | v ∈ C} from hrng ▸ ⟨t, rfl⟩
          have ht := DFunLike.congr_fun hα₀eq (vars t)
          rw [expFunToFinsupp_apply_of_mem _ htC, Finsupp.embDomain_apply_self] at ht
          rw [ht, Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, hsupp_eq]
          simp [or_comm]
        have hsome : (B.find? (hasSupportPrefixAdd vars i.1 j)).isSome :=
          List.find?_isSome.mpr ⟨α₀, hα₀B, hhas₀⟩
        obtain ⟨α, hfind⟩ := Option.isSome_iff_exists.mp hsome
        rw [hfind]; dsimp only
        have hαB := List.mem_of_find?_eq_some hfind
        have hαp : hasSupportPrefixAdd vars i.1 j α = true :=
          List.find?_some (p := hasSupportPrefixAdd vars i.1 j) hfind
        have hα_exp := hall_support_eq α hαB hαp
        have hjC : vars j ∈ C := show vars j ∈ {v : σ | v ∈ C} from hrng ▸ ⟨j, rfl⟩
        have hαj : α (vars j) =
            T.entry 0 j - ∑ u : Fin s with u.1 < i.1 + 1, T.entry u.succ j := by
          have hv := DFunLike.congr_fun hα_exp (vars j)
          rw [expFunToFinsupp_apply_of_mem _ hjC, Finsupp.embDomain_apply_self,
            T.genExp_apply_self] at hv
          exact hv
        have hsum_prev : sumFinFilter s (fun u ↦ decide (u.1 < i.1))
            (fun u ↦ superdiagLoop B vars (fun t ↦ purePowerDegOn C B (vars t)) i.1
              (fun _ _ ↦ 0) u j) =
            ∑ u : Fin s with u.1 < i.1, T.entry u.succ j := by
          rw [sumFinFilter_eq]
          refine Finset.sum_congr (by ext u; simp) fun u hu ↦ ?_
          have hui : u.1 < i.1 := by simpa using hu
          exact ih (Nat.le_of_lt hks) u j hui (hui.trans hij)
        have hsplit : (∑ u : Fin s with u.1 < i.1 + 1, T.entry u.succ j) =
            (∑ u : Fin s with u.1 < i.1, T.entry u.succ j) + T.entry i.succ j := by
          have heq : (Finset.univ.filter fun u : Fin s ↦ u.1 < i.1 + 1).erase i =
              Finset.univ.filter fun u : Fin s ↦ u.1 < i.1 := by
            ext u; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
              ne_eq, Fin.ext_iff]; omega
          rw [← heq]
          exact (Finset.add_sum_erase (Finset.univ.filter fun u : Fin s ↦ u.1 < i.1 + 1)
            (fun u : Fin s ↦ T.entry u.succ j)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.lt_succ_self i.1⟩)).symm.trans
            (add_comm _ _)
        have hlt_top := hT.sum_lt_topEntry i.succ j
        change (∑ u : Fin s with u.1 < i.1 + 1, T.entry u.succ j) < T.entry 0 j at hlt_top
        rw [hsplit] at hlt_top
        rw [htop j, hsum_prev, hαj, hsplit]
        rw [← Nat.sub_sub _ _ (T.entry i.succ j),
          Nat.sub_sub_self (Nat.le_sub_of_add_le' hlt_top.le)]

private lemma candidateEntry_eq_entry {C : List σ} (hC : C.Nodup) {B : List (σ → ℕ)}
    {K : Type*} [CommSemiring K] [Nontrivial K] {s : ℕ} (hs_pos : 0 < s)
    {ord : List σ} (hord : ord.Nodup) (hs : s < ord.length) {T : Table s ord.length}
    (hT : T.IsNormalForm) (hrng : Set.range (listToEmb ord hord) = {v : σ | v ∈ C})
    (hmin : expFunToFinsupp C '' {α : σ → ℕ | α ∈ B} =
      minimalMonomialExponents (T.labeledIdeal K (listToEmb ord hord)))
    {αlast : σ → ℕ} (hαlastB : αlast ∈ B)
    (hcard_last : suppCardOn C αlast = s + 1) :
    candidateEntry C B s ord hord hs αlast = T.entry := by
  let vars := listToEmb ord hord
  let L : LabeledTable σ := ⟨s, ord.length, T, vars⟩
  have hL : L.IsNormalForm := (LabeledTable.mk_isNormalForm_iff s ord.length T vars).mpr hT
  have hLrng : Set.range L.vars = {v : σ | v ∈ C} := hrng
  have hLmin : expFunToFinsupp C '' {α : σ → ℕ | α ∈ B} = minimalMonomialExponents (L.ideal K) :=
    by rw [LabeledTable.mk_ideal]; exact hmin
  have htop : ∀ t : Fin ord.length, purePowerDegOn C B (vars t) = T.entry 0 t := fun t ↦
    purePowerDegOn_eq_topEntry hL hLrng hLmin t
  have hsup := superdiagLoop_eq_entry hT vars hrng hmin s le_rfl
  have hαlast_min : expFunToFinsupp C αlast ∈ minimalMonomialExponents (T.labeledIdeal K vars) :=
    hmin ▸ ⟨αlast, hαlastB, rfl⟩
  rw [T.minimalMonomialExponents_labeledIdeal_eq vars] at hαlast_min
  obtain ⟨δ, hδ, hδeq⟩ := hαlast_min
  obtain ⟨⟨⟨r, j⟩, hrj⟩, _, rfl⟩ := hT.mem_minimalMonomialExponents_ideal_iff.mp hδ
  have hrs : r.1 = s := by
    have hc := congrArg Finset.card (congrArg Finsupp.support hδeq)
    rw [Finsupp.support_embDomain, Finset.card_map, hT.card_support_genExp r j hrj,
      ← suppCardOn_eq_card_support hC, hcard_last] at hc
    omega
  have hr_eq : r = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext hrs
  subst hr_eq
  ext row col
  rcases Fin.eq_zero_or_eq_succ row with rfl | ⟨i, rfl⟩
  · rw [candidateEntry_zero]; exact htop col
  · rw [candidateEntry_succ]
    rcases lt_trichotomy col.1 i.1 with hij | hij | hij
    · rw [ite_eq_left hij, T.entry_eq_zero_of_gt i col hij]
    · obtain rfl : col = ⟨i.1, i.2.trans hs⟩ := Fin.ext hij
      rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
      have hiC : vars ⟨i.1, i.2.trans hs⟩ ∈ C :=
        show vars ⟨i.1, i.2.trans hs⟩ ∈ {v : σ | v ∈ C} from hrng ▸ ⟨_, rfl⟩
      have hαlast_val : αlast (vars ⟨i.1, i.2.trans hs⟩) =
          T.entry 0 ⟨i.1, i.2.trans hs⟩ -
            ((∑ u : Fin s with u.1 < i.1, T.entry u.succ ⟨i.1, i.2.trans hs⟩) +
              T.diagAlpha i) := by
        have hv := DFunLike.congr_fun hδeq (vars ⟨i.1, i.2.trans hs⟩)
        rw [expFunToFinsupp_apply_of_mem _ hiC, Finsupp.embDomain_apply_self,
          T.genExp_apply_of_lt ⟨s, Nat.lt_succ_self s⟩ j ⟨i.1, i.2.trans hs⟩ i.2] at hv
        have hsplit : (∑ u : Fin s with u.1 ≤ i.1, T.entry u.succ ⟨i.1, i.2.trans hs⟩) =
            (∑ u : Fin s with u.1 < i.1, T.entry u.succ ⟨i.1, i.2.trans hs⟩) + T.diagAlpha i := by
          have heq : (Finset.univ.filter fun u : Fin s ↦ u.1 ≤ i.1).erase i =
              Finset.univ.filter fun u : Fin s ↦ u.1 < i.1 := by
            ext u; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
              ne_eq, Fin.ext_iff]; omega
          rw [← heq, T.diagAlpha_apply, add_comm]
          exact (Finset.add_sum_erase (Finset.univ.filter fun u : Fin s ↦ u.1 ≤ i.1)
            (fun u : Fin s ↦ T.entry u.succ ⟨i.1, i.2.trans hs⟩)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩)).symm
        rw [← hv, hsplit]
      have hsum_eq : sumFinFilter s (fun u ↦ decide (u.1 < i.1)) (fun u ↦
          superdiagLoop B vars (fun t ↦ purePowerDegOn C B (vars t)) s (fun _ _ ↦ 0)
            u ⟨i.1, i.2.trans hs⟩) =
          ∑ u : Fin s with u.1 < i.1, T.entry u.succ ⟨i.1, i.2.trans hs⟩ := by
        rw [sumFinFilter_eq]
        refine Finset.sum_congr (by ext u; simp) fun u hu ↦ ?_
        have hui : u.1 < i.1 := by simpa using hu
        exact hsup u ⟨i.1, i.2.trans hs⟩ u.2 hui
      have hlt_top : (∑ u : Fin s with u.1 < i.1, T.entry u.succ ⟨i.1, i.2.trans hs⟩) +
          T.diagAlpha i < T.entry 0 ⟨i.1, i.2.trans hs⟩ := by
        have hcol := ((Table.isNormalForm_iff_of_pos hs_pos).mp hT).2.2 ⟨i.1, i.2.trans hs⟩
        have hsub : (∑ u : Fin s with u.1 ≤ i.1, T.entry u.succ ⟨i.1, i.2.trans hs⟩) ≤
            ∑ u : Fin s, T.alpha u ⟨i.1, i.2.trans hs⟩ := by
          simpa [Table.alpha_apply] using Finset.sum_le_univ_sum_of_nonneg
            (fun u : Fin s ↦ Nat.zero_le (T.entry u.succ ⟨i.1, i.2.trans hs⟩))
        have hsplit : (∑ u : Fin s with u.1 ≤ i.1, T.entry u.succ ⟨i.1, i.2.trans hs⟩) =
            (∑ u : Fin s with u.1 < i.1, T.entry u.succ ⟨i.1, i.2.trans hs⟩) + T.diagAlpha i := by
          have heq : (Finset.univ.filter fun u : Fin s ↦ u.1 ≤ i.1).erase i =
              Finset.univ.filter fun u : Fin s ↦ u.1 < i.1 := by
            ext u; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
              ne_eq, Fin.ext_iff]; omega
          rw [← heq, T.diagAlpha_apply, add_comm]
          exact (Finset.add_sum_erase (Finset.univ.filter fun u : Fin s ↦ u.1 ≤ i.1)
            (fun u : Fin s ↦ T.entry u.succ ⟨i.1, i.2.trans hs⟩)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩)).symm
        rw [T.diagAlpha_apply] at hsplit ⊢
        omega
      rw [T.diagAlpha_apply] at hlt_top
      rw [htop ⟨i.1, i.2.trans hs⟩, hsum_eq, hαlast_val, T.diagAlpha_apply]
      omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), hsup i col i.2 hij]

/-- Completeness of `buildAndValidateTable`: given a valid normal-form `(s, m)`-table on ordered
variables `ord` matching `(C, B)` and `0 < s`, `buildAndValidateTable C B s ord hord` succeeds. -/
theorem buildAndValidateTable_complete {C : List σ} (hC : C.Nodup) {B : List (σ → ℕ)}
    {K : Type*} [CommSemiring K] [Nontrivial K] {s : ℕ} (hs_pos : 0 < s)
    {ord : List σ} (hord : ord.Nodup) (hs : s < ord.length) {T : Table s ord.length}
    (hT : T.IsNormalForm) (hrng : Set.range (listToEmb ord hord) = {v : σ | v ∈ C})
    (hmin : expFunToFinsupp C '' {α : σ → ℕ | α ∈ B} =
      minimalMonomialExponents (T.labeledIdeal K (listToEmb ord hord))) :
    (buildAndValidateTable C B s ord hord).isSome := by
  let vars := listToEmb ord hord
  rw [buildAndValidateTable_def]
  rw [dite_eq_left hs]
  obtain ⟨j₀, hj₀, hne₀⟩ := hT.exists_last_row_ne_zero hs_pos
  let p₀ : TableGenIdx s ord.length := ⟨(⟨s, Nat.lt_succ_self s⟩, j₀), hj₀⟩
  have hmem₀ : (T.genExp p₀.1.1 p₀.1.2).embDomain vars ∈
      minimalMonomialExponents (T.labeledIdeal K vars) :=
    (hT.genAlpha_ne_zero_iff_mem_minimalMonomialExponents_labeledIdeal (K := K) vars p₀).mp
      (by rw [Table.genAlpha_apply]; exact hne₀)
  obtain ⟨α₀, hα₀B, hα₀eq⟩ := hmin ▸ hmem₀
  have hcard₀ : suppCardOn C α₀ = s + 1 := by
    rw [suppCardOn_eq_card_support hC, hα₀eq, Finsupp.support_embDomain, Finset.card_map,
      hT.card_support_genExp _ _ hj₀]
  have hsome : (B.find? (fun α ↦ decide (suppCardOn C α = s + 1))).isSome :=
    List.find?_isSome.mpr ⟨α₀, hα₀B, decide_eq_true hcard₀⟩
  obtain ⟨αlast, hfind⟩ := Option.isSome_iff_exists.mp hsome
  rw [hfind]; dsimp only
  have hαlastB := List.mem_of_find?_eq_some hfind
  have hcard_last : suppCardOn C αlast = s + 1 :=
    of_decide_eq_true (List.find?_some (p := fun α ↦ decide (suppCardOn C α = s + 1)) hfind)
  have hentry_eq : candidateEntry C B s ord hord hs αlast = T.entry :=
    candidateEntry_eq_entry hC hs_pos hord hs hT hrng hmin hαlastB hcard_last
  have hcond : checkTableConds C B s ord hord hs αlast = true := by
    rw [checkTableConds_def]; dsimp only
    rw [hentry_eq, Bool.and_eq_true, allFin_eq_true_iff, allFin_eq_true_iff]
    refine ⟨fun j ↦ decide_eq_true ?_, fun k ↦ decide_eq_true ?_⟩
    · rw [sumFin_eq]; exact T.col_sum_le j
    · rw [sumFinFilter_eq, sumFinFilter_eq]
      simp only [decide_eq_true_eq]
      exact T.color_sum_eq k
  rw [dite_eq_left hcond]
  have hTeq : candidateTable C B s ord hord hs αlast hcond = T := Table.ext hentry_eq
  rw [hTeq]
  have hnf : checkTableNF T = true := (checkTableNF_eq_true_iff T).mpr hT
  have hmatch : checkTExpsMatch C B T vars = true := by
    rw [checkTExpsMatch_eq_true_iff]
    have hset_emb : ∀ v : σ, v ∈ Set.range vars ↔ v ∈ C := fun v ↦ by
      change v ∈ Set.range vars ↔ v ∈ {w : σ | w ∈ C}
      rw [hrng]
    constructor
    · intro α hα
      rw [mem_tableGenExps_iff] at hα
      obtain ⟨r, j, hrj, hne, rfl⟩ := hα
      have hmem : (T.genExp r j).embDomain vars ∈
          expFunToFinsupp C '' {β : σ → ℕ | β ∈ B} := by
        rw [hmin]
        exact (hT.genAlpha_ne_zero_iff_mem_minimalMonomialExponents_labeledIdeal (K := K) vars
          ⟨(r, j), hrj⟩).mp (by rw [Table.genAlpha_apply]; exact hne)
      obtain ⟨β, hβB, hβeq⟩ := hmem
      rw [← expFunToFinsupp_genExpFun T vars hset_emb r j, expFunToFinsupp_eq_iff] at hβeq
      exact ⟨β, hβB, expEqOn_symm hβeq⟩
    · intro β hβ
      have hmem : expFunToFinsupp C β ∈ minimalMonomialExponents (T.labeledIdeal K vars) :=
        hmin ▸ ⟨β, hβ, rfl⟩
      rw [T.minimalMonomialExponents_labeledIdeal_eq vars] at hmem
      obtain ⟨δ, hδ, hδeq⟩ := hmem
      obtain ⟨⟨⟨r, j⟩, hrj⟩, hne, rfl⟩ := hT.mem_minimalMonomialExponents_ideal_iff.mp hδ
      rw [Table.genAlpha_apply] at hne
      rw [← expFunToFinsupp_genExpFun T vars hset_emb r j, expFunToFinsupp_eq_iff] at hδeq
      exact ⟨genExpFun T vars r j, (mem_tableGenExps_iff T vars _).mpr ⟨r, j, hrj, hne, rfl⟩,
        expEqOn_symm hδeq⟩
  rw [hnf, hmatch, Bool.true_and, ite_eq_left rfl]
  rfl

omit [DecidableEq σ] in
private def castColsTable {s m n : ℕ} (T : Table s m) (h : n = m) : Table s n where
  lt_cols := h ▸ T.lt_cols
  entry := Matrix.of fun r j ↦ T.entry r (j.cast h)
  entry_eq_zero_of_gt := by subst h; exact T.entry_eq_zero_of_gt
  col_sum_le := by subst h; exact T.col_sum_le
  color_sum_eq := by subst h; exact T.color_sum_eq

omit [DecidableEq σ] in
private lemma castColsTable_isNormalForm_iff {s m n : ℕ} (T : Table s m) (h : n = m) :
    (castColsTable T h).IsNormalForm ↔ T.IsNormalForm := by
  subst h
  have hT : castColsTable T rfl = T := Table.ext (by ext r j; simp [castColsTable])
  rw [hT]

omit [DecidableEq σ] in
private lemma castColsTable_labeledIdeal (K : Type*) [CommSemiring K] {σ : Type*}
    {s m n : ℕ} (T : Table s m) (h : n = m) (vars : Fin n ↪ σ) :
    (castColsTable T h).labeledIdeal K vars =
      T.labeledIdeal K ((Fin.castOrderIso h.symm).toEquiv.toEmbedding.trans vars) := by
  subst h
  have hT : castColsTable T rfl = T := Table.ext (by ext r j; simp [castColsTable])
  have hv : (Fin.castOrderIso (rfl : _ = _)).toEquiv.toEmbedding.trans vars = vars :=
    Function.Embedding.ext fun _ ↦ by simp
  rw [hT, hv]

/-- Completeness of per-component classification `classifyCompOn`. -/
theorem classifyCompOn_complete {C : List σ} (hC : C.Nodup) {B : List (σ → ℕ)}
    {K : Type*} [CommSemiring K] [Nontrivial K] {L : LabeledTable σ} (hL : L.IsNormalForm)
    (h0 : L.s = 0 → L.m = 1) (hrng : Set.range L.vars = {v : σ | v ∈ C})
    (hmin : expFunToFinsupp C '' {α : σ → ℕ | α ∈ B} = minimalMonomialExponents (L.ideal K)) :
    (classifyCompOn C hC B).isSome := by
  have hm_eq : L.m = C.length := by
    have hcard := congrArg Set.ncard hrng
    rw [← Set.image_univ, Set.ncard_image_of_injective _ L.vars.injective, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
    have hCset : {v : σ | v ∈ C} = (C.toFinset : Set σ) := by ext v; simp
    rw [hCset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hC] at hcard
    exact hcard
  have hCne : C.length ≠ 0 := by have := L.table.cols_pos; omega
  rw [classifyCompOn_def]
  rw [dite_eq_right hCne]
  by_cases h1 : C.length = 1
  · rw [dite_eq_left h1]; dsimp only
    obtain ⟨v, hCv⟩ := List.length_eq_one_iff.mp h1
    have hv_eq : C[0]'(by omega) = v := by simp [hCv]
    simp only [hv_eq]
    have hm1 : L.m = 1 := hm_eq.trans h1
    have hLs0 : L.s = 0 := by have := L.table.lt_cols; omega
    have hv_vars : L.vars ⟨0, L.table.cols_pos⟩ = v := by
      have hm : L.vars ⟨0, L.table.cols_pos⟩ ∈ C :=
        show L.vars ⟨0, L.table.cols_pos⟩ ∈ {w : σ | w ∈ C} from hrng ▸ ⟨_, rfl⟩
      simpa [hCv] using hm
    have hd_eq : purePowerDegOn [v] B v = L.table.entry 0 ⟨0, L.table.cols_pos⟩ := by
      rw [← hCv, ← hv_vars]
      exact purePowerDegOn_eq_topEntry hL hrng hmin ⟨0, L.table.cols_pos⟩
    have hdpos : 0 < purePowerDegOn [v] B v :=
      hd_eq ▸ (LabeledTable.isProper_iff.mp hL.isProper).topEntry_pos ⟨0, L.table.cols_pos⟩
    have hBne : B ≠ [] := by
      intro hnil
      have hmem := single_mem_minimal_of_nf hL (K := K) ⟨0, L.table.cols_pos⟩
      rw [← hmin, hnil] at hmem
      simp at hmem
    have hall : B.all (expEqOn [v] (fun w ↦ if w = v then purePowerDegOn [v] B v else 0)) =
        true := by
      rw [List.all_eq_true]
      intro α hα
      have hα_min : expFunToFinsupp C α ∈ minimalMonomialExponents (L.ideal K) :=
        hmin ▸ ⟨α, hα, rfl⟩
      rw [LabeledTable.ideal_def, L.table.minimalMonomialExponents_labeledIdeal_eq L.vars] at hα_min
      obtain ⟨δ, hδ, hδeq⟩ := hα_min
      obtain ⟨⟨⟨r, j⟩, _⟩, _, rfl⟩ :=
        (LabeledTable.isNormalForm_iff.mp hL).mem_minimalMonomialExponents_ideal_iff.mp hδ
      have hr0 : r = 0 := Fin.ext (by omega)
      have hj0 : j = ⟨0, L.table.cols_pos⟩ := Fin.ext (by have := j.2; omega)
      subst hr0; subst hj0
      rw [Table.genExp_zero, Finsupp.embDomain_single, hv_vars] at hδeq
      have hval := DFunLike.congr_fun hδeq v
      rw [expFunToFinsupp_apply_of_mem _ (by simp [hCv]), Finsupp.single_eq_same, ← hd_eq] at hval
      rw [expEqOn_eq_true_iff]; intro w hw
      obtain rfl : w = v := List.mem_singleton.mp hw
      simp [hval]
    rw [ite_eq_left (by simp [hdpos, hBne, hall])]
    rfl
  · rw [dite_eq_right h1]; dsimp only
    have hs_pos : 0 < L.s := Nat.pos_of_ne_zero fun hz ↦ h1 (hm_eq.symm.trans (h0 hz))
    have hT := LabeledTable.isNormalForm_iff.mp hL
    have hs_eq : maxSuppMinusOneOn C B = L.s := by
      rw [maxSuppMinusOneOn_def]
      have hfold_ub : ∀ (xs : List (σ → ℕ)) (init : ℕ), init ≤ L.s → (∀ α ∈ xs, α ∈ B) →
          xs.foldl (fun acc α ↦ max acc (suppCardOn C α - 1)) init ≤ L.s := fun xs init h0 hsub ↦ by
        induction xs generalizing init with
        | nil => exact h0
        | cons α xs' ih =>
          refine ih (max init (suppCardOn C α - 1)) (max_le h0 ?_)
            (fun β hβ ↦ hsub β (List.mem_cons_of_mem α hβ))
          have hα_min : expFunToFinsupp C α ∈ minimalMonomialExponents (L.ideal K) :=
            hmin ▸ ⟨α, hsub α List.mem_cons_self, rfl⟩
          rw [LabeledTable.ideal_def, L.table.minimalMonomialExponents_labeledIdeal_eq L.vars]
            at hα_min
          obtain ⟨δ, hδ, hδeq⟩ := hα_min
          obtain ⟨⟨⟨r, j⟩, hrj⟩, _, rfl⟩ := hT.mem_minimalMonomialExponents_ideal_iff.mp hδ
          have hc := congrArg Finset.card (congrArg Finsupp.support hδeq)
          rw [Finsupp.support_embDomain, Finset.card_map, hT.card_support_genExp r j hrj,
            ← suppCardOn_eq_card_support hC] at hc
          have hr_le : r.1 ≤ L.s := Nat.le_of_lt_succ r.2
          omega
      have hfold_lb : ∀ (xs : List (σ → ℕ)) (init : ℕ) (α : σ → ℕ),
          α ∈ xs → suppCardOn C α - 1 ≤ xs.foldl (fun acc β ↦ max acc (suppCardOn C β - 1)) init :=
        fun xs init α hα ↦ by
        induction xs generalizing init with
        | nil => cases hα
        | cons x xs' ih =>
          have hinit_le : ∀ (ys : List (σ → ℕ)) (k : ℕ),
              k ≤ ys.foldl (fun acc β ↦ max acc (suppCardOn C β - 1)) k := fun ys k ↦ by
            induction ys generalizing k with
            | nil => exact le_rfl
            | cons y ys' ihy => exact (le_max_left _ _).trans (ihy _)
          rcases List.mem_cons.mp hα with rfl | hα'
          · exact (le_max_right _ _).trans (hinit_le xs' _)
          · exact ih (max init (suppCardOn C x - 1)) hα'
      obtain ⟨j₀, hj₀, hne₀⟩ := hT.exists_last_row_ne_zero hs_pos
      have hmem₀ : (L.table.genExp ⟨L.s, Nat.lt_succ_self L.s⟩ j₀).embDomain L.vars ∈
          expFunToFinsupp C '' {α : σ → ℕ | α ∈ B} := by
        rw [hmin, LabeledTable.ideal_def]
        exact (hT.genAlpha_ne_zero_iff_mem_minimalMonomialExponents_labeledIdeal (K := K) L.vars
          ⟨(⟨L.s, Nat.lt_succ_self L.s⟩, j₀), hj₀⟩).mp (by rw [Table.genAlpha_apply]; exact hne₀)
      obtain ⟨α₀, hα₀B, hα₀eq⟩ := hmem₀
      have hcard₀ : suppCardOn C α₀ = L.s + 1 := by
        rw [suppCardOn_eq_card_support hC, hα₀eq, Finsupp.support_embDomain, Finset.card_map,
          hT.card_support_genExp _ _ hj₀]
      exact le_antisymm (hfold_ub B 0 (Nat.zero_le _) fun _ h ↦ h)
        (by simpa [hcard₀] using hfold_lb B 0 α₀ hα₀B)
    have hlt_cols_alg : 0 < maxSuppMinusOneOn C B ∧ maxSuppMinusOneOn C B < C.length :=
      hs_eq ▸ ⟨hs_pos, hm_eq ▸ L.table.lt_cols⟩
    rw [dite_eq_left hlt_cols_alg]
    let conVars := List.ofFn fun k : Fin L.s ↦ L.vars ⟨k.1, k.2.trans L.table.lt_cols⟩
    have hfind_ord : findConstrainedOrder (maxSuppMinusOneOn C B) C B = some conVars :=
      hs_eq.symm ▸ findConstrainedOrder_complete L.s hs_pos hC hL rfl hrng hmin
    rw [hfind_ord]; dsimp only
    have hcon_nd : conVars.Nodup :=
      List.nodup_ofFn.mpr fun i j hij ↦ Fin.ext (Fin.mk.inj (L.vars.injective hij))
    have hcon_len : conVars.length = L.s := List.length_ofFn
    have hcon_mem : ∀ v ∈ conVars, v ∈ C := fun v hv ↦ by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hv
      exact show L.vars ⟨k.1, k.2.trans L.table.lt_cols⟩ ∈ {w : σ | w ∈ C} from hrng ▸ ⟨_, rfl⟩
    have hcon_alg : conVars.Nodup ∧ conVars.length = maxSuppMinusOneOn C B ∧
        ∀ v ∈ conVars, v ∈ C := ⟨hcon_nd, hcon_len.trans hs_eq.symm, hcon_mem⟩
    rw [dite_eq_left hcon_alg]
    let unconVars := C.filter (fun v ↦ !(decide (v ∈ conVars)))
    let ord := conVars ++ unconVars
    have hord_nd : ord.Nodup := List.nodup_append.mpr ⟨hcon_nd, hC.filter _,
      fun v hv₁ w hw hvw ↦ by
        subst hvw; have hw' := (List.mem_filter.mp hw).2; simp [hv₁] at hw'⟩
    have hbuild_eq : ∀ (s₁ s₂ : ℕ) (_ : s₁ = s₂) (hp₁ hp₂ : ord.Nodup),
        buildAndValidateTable C B s₁ ord hp₁ = buildAndValidateTable C B s₂ ord hp₂ := by
      rintro s₁ _ rfl hp₁ hp₂; rfl
    rw [hbuild_eq (maxSuppMinusOneOn C B) L.s hs_eq _ hord_nd]
    have hord_set : ∀ v : σ, v ∈ ord ↔ v ∈ C := fun v ↦ by
      simp only [ord, unconVars, List.mem_append, List.mem_filter, Bool.not_eq_true',
        decide_eq_false_iff_not]
      exact ⟨fun h ↦ h.elim (hcon_mem v) (·.1), fun hvC ↦ or_iff_not_imp_left.mpr fun h ↦ ⟨hvC, h⟩⟩
    have hord_len : ord.length = L.m := by
      have h1 : (ord.toFinset : Set σ) = {v : σ | v ∈ C} := by ext v; simpa using hord_set v
      have h2 := congrArg Set.ncard h1
      rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hord_nd, ← hrng,
        ← Set.image_univ, Set.ncard_image_of_injective _ L.vars.injective, Set.ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_fin] at h2
      exact h2
    have hord_rng : Set.range (listToEmb ord hord_nd) = {v : σ | v ∈ C} := by
      ext v; constructor
      · rintro ⟨j, rfl⟩; exact (hord_set _).mp (List.getElem_mem _)
      · intro hvC
        obtain ⟨k, hk, hvk⟩ := List.mem_iff_getElem.mp ((hord_set v).mpr hvC)
        exact ⟨⟨k, hk⟩, hvk⟩
    let vars := listToEmb ord hord_nd
    let Lvars : Fin ord.length ↪ σ :=
      (Fin.castOrderIso hord_len).toEquiv.toEmbedding.trans L.vars
    have hLvars_rng : Set.range Lvars = Set.range L.vars := by
      ext x
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨(Fin.castOrderIso hord_len) k, hk⟩,
        fun ⟨k, hk⟩ ↦ ⟨(Fin.castOrderIso hord_len).symm k, by
          change L.vars ((Fin.castOrderIso hord_len) ((Fin.castOrderIso hord_len).symm k)) = x
          simpa using hk⟩⟩
    let π : Equiv.Perm (Fin ord.length) := (Equiv.ofInjective vars vars.injective).trans
      ((Equiv.subtypeEquivRight fun x ↦ by rw [hord_rng, hLvars_rng, hrng]).trans
        (Equiv.ofInjective Lvars Lvars.injective).symm)
    have hvars_eq : ∀ j : Fin ord.length, vars j = L.vars ((π j).cast hord_len) := fun j ↦ by
      have heq := congrArg Subtype.val
        ((Equiv.ofInjective Lvars Lvars.injective).apply_symm_apply
          ⟨vars j, by rw [hLvars_rng, hrng, ← hord_rng]; exact ⟨j, rfl⟩⟩)
      exact heq.symm
    have hcon_get : ∀ i : Fin ord.length, i.1 < L.s →
        vars i = L.vars ⟨i.1, (i.2.trans_eq hord_len)⟩ := fun i hi ↦ by
      change ord[i.1] = _
      have hi_con : i.1 < conVars.length := by simpa [hcon_len] using hi
      rw [List.getElem_append_left hi_con]
      simp [conVars]
    have hfix : ∀ i : Fin ord.length, i.1 < L.s → π i = i := fun i hi ↦ by
      have hv : L.vars ((π i).cast hord_len) = L.vars ⟨i.1, i.2.trans_eq hord_len⟩ :=
        (hvars_eq i).symm.trans (hcon_get i hi)
      exact Fin.ext (by simpa using congrArg Fin.val (L.vars.injective hv))
    let T₀ : Table L.s ord.length :=
      (castColsTable L.table hord_len).permuteCols π hfix
    have hT₀_nf : T₀.IsNormalForm :=
      (Table.permuteCols_isNormalForm_iff _ π hfix).mpr
        ((castColsTable_isNormalForm_iff L.table hord_len).mpr hT)
    have hT₀_ideal : T₀.labeledIdeal K vars = L.ideal K := by
      have hv_comp : vars = π.toEmbedding.trans
          ((Fin.castOrderIso hord_len).toEquiv.toEmbedding.trans L.vars) :=
        Function.Embedding.ext fun j ↦ by
          simpa [Function.Embedding.trans_apply] using hvars_eq j
      rw [hv_comp, Table.permuteCols_labeledIdeal]
      have hid := castColsTable_labeledIdeal K L.table hord_len
        ((Fin.castOrderIso hord_len).toEquiv.toEmbedding.trans L.vars)
      have hv2 : ((Fin.castOrderIso hord_len.symm).toEquiv.toEmbedding.trans
          ((Fin.castOrderIso hord_len).toEquiv.toEmbedding.trans L.vars)) = L.vars :=
        Function.Embedding.ext fun j ↦ by simp
      change (castColsTable L.table hord_len).labeledIdeal K _ = L.ideal K
      rw [hid, hv2, LabeledTable.ideal_def]
    exact buildAndValidateTable_complete hC hs_pos hord_nd (hord_len.symm ▸ L.table.lt_cols) hT₀_nf
      hord_rng (hT₀_ideal.symm ▸ hmin)

end Step23Completeness

/-! ### 4. Full classifier completeness, §5.1 Claim 5.1, and base-ring invariance -/

section FullCompleteness
variable {σ : Type*} [DecidableEq σ]

private lemma adjOn_minimalizeOn_iff {V : List σ} {B : List (σ → ℕ)}
    {K : Type*} [CommSemiring K] [Nontrivial K] {u v : σ} :
    adjOn (minimalizeOn V B) u v = true ↔
      (idealSimplicialComplex (expIdeal V K B)).oneSkeleton.Adj u v := by
  rw [oneSkeleton_idealSimplicialComplex_adj_iff_exists_minimalMonomialExponents,
    minimalMonomialExponents_expIdeal_minimalizeOn]
  simp only [adjOn_eq_true_iff, Set.mem_image, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ⟨fun ⟨α, hα, hu, hv⟩ ↦ ?_, fun ⟨_, ⟨α, hα, rfl⟩, hu, hv⟩ ↦ ?_⟩
  · have huV : u ∈ V := by
      by_contra hnot; have := minimalizeOn_not_mem_zero hα hnot; omega
    have hvV : v ∈ V := by
      by_contra hnot; have := minimalizeOn_not_mem_zero hα hnot; omega
    exact ⟨expFunToFinsupp V α, ⟨α, hα, rfl⟩,
      mem_support_expFunToFinsupp_iff.mpr ⟨huV, hu⟩,
      mem_support_expFunToFinsupp_iff.mpr ⟨hvV, hv⟩⟩
  · exact ⟨α, hα, (mem_support_expFunToFinsupp_iff.mp hu).2,
      (mem_support_expFunToFinsupp_iff.mp hv).2⟩

private lemma classifyProperComps_complete {V : List σ} (hV : V.Nodup) {B : List (σ → ℕ)}
    {K : Type*} [CommSemiring K] [Nontrivial K] (hI : IsProperTableIdeal (expIdeal V K B)) :
    (classifyProperComps V B).isSome := by
  obtain ⟨G, hG, hid⟩ := hI.exists_isNormalForm
  let Bmin := minimalizeOn V B
  have hBmin_eq : expFunToFinsupp V '' {α : σ → ℕ | α ∈ Bmin} =
      minimalMonomialExponents (G.ideal K) := by
    rw [hid, minimalMonomialExponents_expIdeal_minimalizeOn]
  have hnounit : hasUnitGen V Bmin = false := Bool.eq_false_iff.mpr fun hunit ↦
    (isProperTableIdeal_iff_isTableIdeal_and_ne_top.mp hI).2
      ((expIdeal_minimalizeOn_eq V K B).symm.trans (expIdeal_eq_top_of_hasUnitGen K hunit))
  have hallpow : hasAllPurePowers V Bmin = true := by
    rw [hasAllPurePowers_eq_true_iff]
    intro v hvV
    have hsing := hI.singleton_mem_idealSimplicialComplex (K := K) v
    have hmin_sing :=
      (hI.exists_unique_minimalMonomialExponents_support_singleton (K := K) v).exists
    obtain ⟨γ, hγmin, hγsupp⟩ := hmin_sing
    have hmem : γ ∈ expFunToFinsupp V '' {α : σ → ℕ | α ∈ Bmin} := by
      rw [hBmin_eq, hid]; exact hγmin
    obtain ⟨α, hαBmin, hαeq⟩ := hmem
    refine ⟨α, hαBmin, isPurePowerOfOn_eq_true_iff.mpr ⟨?_, fun w hwV ↦ ?_⟩⟩
    · have hvγ : v ∈ γ.support := hγsupp ▸ Finset.mem_singleton_self v
      rw [← hαeq, mem_support_expFunToFinsupp_iff] at hvγ; exact hvγ.2
    · by_cases hwv : w = v
      · exact Or.inl hwv
      · right; by_contra hne
        have hwγ : w ∈ γ.support := by
          rw [← hαeq, mem_support_expFunToFinsupp_iff]; exact ⟨hwV, Nat.pos_of_ne_zero hne⟩
        rw [hγsupp, Finset.mem_singleton] at hwγ; exact hwv hwγ
  rw [classifyProperComps_def]; dsimp only
  rw [ite_eq_right (by dsimp only [Bmin] at hnounit hallpow; simp [hnounit, hallpow])]
  have hspec := splitComps_spec hV Bmin (fun _ _ hadj ↦ minimalizeOn_adjOn_mem hadj)
  have hall_comp : ∀ C ∈ splitComps V Bmin, ∃ L : LabeledTable σ,
      (if hC : C.Nodup then
        classifyCompOn C hC (Bmin.filter (fun α ↦ V.all (fun w ↦ decide (0 < α w → w ∈ C))))
      else none) = some L := fun C hCmem ↦ by
    obtain ⟨hC_nd, hC_ne, hC_sub, hC_closed, hC_conn⟩ := hspec.1 C hCmem
    obtain ⟨v₀, hv₀C⟩ := List.exists_mem_of_ne_nil C hC_ne
    obtain ⟨A, hAmem, hv₀A⟩ := Set.mem_iUnion₂.mp
      ((G.ofAtomize_components ▸ G.ofAtomize.iUnion_vars_eq_univ).symm ▸ Set.mem_univ v₀)
    have hG_at_nf := G.ofAtomize_isNormalForm_iff.mpr hG
    have hAnf : A.IsNormalForm := (GenTable.isNormalForm_iff.mp hG_at_nf) A
      (G.ofAtomize_components ▸ hAmem)
    have hA0 : A.s = 0 → A.m = 1 := G.eq_one_of_mem_atomize hAmem
    have hA_conn := hAnf.connected_induce_oneSkeleton (K := K) hA0
    have hG_at_prop := G.ofAtomize_isProper_iff.mpr hG.isProper
    have hC_rng : Set.range A.vars = {v : σ | v ∈ C} := by
      ext w
      have hreach_iff : (idealSimplicialComplex (G.ideal K)).oneSkeleton.Reachable v₀ w ↔
          w ∈ C := by
        rw [SimpleGraph.reachable_iff_reflTransGen]
        constructor
        · intro h
          suffices ∀ x, Relation.ReflTransGen
              (idealSimplicialComplex (G.ideal K)).oneSkeleton.Adj v₀ x → x ∈ C from this w h
          intro x hx; induction hx with
          | refl => exact hv₀C
          | tail _ hadj ih =>
            rw [hid, ← adjOn_minimalizeOn_iff] at hadj
            exact hC_closed _ ih _ hadj
        · intro hwC
          exact Relation.ReflTransGen.mono
            (fun x y hadj ↦ hid ▸ adjOn_minimalizeOn_iff.mp hadj) _ _ (hC_conn v₀ hv₀C w hwC)
      change w ∈ Set.range A.vars ↔ w ∈ C
      rw [← hreach_iff, ← G.ofAtomize_ideal K,
        hG_at_prop.reachable_oneSkeleton_iff_of_mem_components
          (G.ofAtomize_components ▸ hAmem) hv₀A]
      exact ⟨fun hw ↦ ⟨hw, hA_conn ⟨v₀, hv₀A⟩ ⟨w, hw⟩⟩, fun ⟨hw, _⟩ ↦ hw⟩
    let B_C := Bmin.filter (fun α ↦ V.all (fun w ↦ decide (0 < α w → w ∈ C)))
    have hBC_zero : ∀ α ∈ B_C, ∀ w ∉ C, α w = 0 := fun α hα w hwC ↦ by
      obtain ⟨hαmin, hαC⟩ := List.mem_filter.mp hα
      by_cases hwV : w ∈ V
      · by_contra hne
        exact hwC (of_decide_eq_true (List.all_eq_true.mp hαC w hwV) (Nat.pos_of_ne_zero hne))
      · exact minimalizeOn_not_mem_zero hαmin hwV
    have hA_part : minimalMonomialExponents (A.ideal K) =
        {γ ∈ minimalMonomialExponents (G.ideal K) | (γ.support : Set σ) ⊆ Set.range A.vars} := by
      have hAmin := hG_at_prop.minimalMonomialExponents_ideal_eq (K := K)
      rw [G.ofAtomize_ideal K, G.ofAtomize_components] at hAmin
      ext γ; simp only [hAmin, Set.mem_iUnion, exists_prop]
      refine ⟨fun hγ ↦ ⟨⟨A, hAmem, hγ⟩, support_subset_range_of_mem_minimal_labeledIdeal
        A.table A.vars (LabeledTable.ideal_def K A ▸ hγ)⟩, ?_⟩
      rintro ⟨⟨A', hA', hγ⟩, hsub⟩
      have hne : γ ≠ 0 := ne_zero_of_mem_minimalMonomialExponents
        ((A'.isProper_iff_ideal_ne_top K).mp (GenTable.isProper_iff.mp hG_at_prop A'
          (G.ofAtomize_components ▸ hA'))) hγ
      obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hne
      have hvA' := support_subset_range_of_mem_minimal_labeledIdeal A'.table A'.vars
        (LabeledTable.ideal_def K A' ▸ hγ) hv
      have hAeq : A' = A := by
        by_contra hneA
        exact (@List.Pairwise.forall _ _ _ ⟨fun _ _ h ↦ h.symm⟩ G.ofAtomize.pairwise_disjoint
          _ (G.ofAtomize_components ▸ hA') _ (G.ofAtomize_components ▸ hAmem) hneA).le_bot
          ⟨hvA', hsub hv⟩
      exact hAeq ▸ hγ
    have hBC_min : expFunToFinsupp C '' {α : σ → ℕ | α ∈ B_C} =
        minimalMonomialExponents (A.ideal K) := by
      rw [hA_part, ← hBmin_eq]
      ext γ; simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨α, hα, rfl⟩
        obtain ⟨hαBmin, _⟩ := List.mem_filter.mp hα
        have hfin_eq : expFunToFinsupp V α = expFunToFinsupp C α := Finsupp.ext fun w ↦ by
          by_cases hwC : w ∈ C
          · rw [expFunToFinsupp_apply_of_mem _ (hC_sub w hwC), expFunToFinsupp_apply_of_mem _ hwC]
          · rw [expFunToFinsupp_apply_of_notMem _ hwC]
            by_cases hwV : w ∈ V
            · rw [expFunToFinsupp_apply_of_mem _ hwV, hBC_zero α hα w hwC]
            · rw [expFunToFinsupp_apply_of_notMem _ hwV]
        refine ⟨⟨α, hαBmin, hfin_eq⟩, fun w hw ↦ ?_⟩
        rw [Finset.mem_coe, Finsupp.mem_support_iff, expFunToFinsupp_apply] at hw
        split_ifs at hw with hwC
        · exact hC_rng ▸ hwC
        · exact absurd rfl hw
      · rintro ⟨⟨α, hαBmin, rfl⟩, hsub⟩
        have hαBC : α ∈ B_C := List.mem_filter.mpr ⟨hαBmin, List.all_eq_true.mpr fun w hwV ↦
          decide_eq_true_eq.mpr fun hwpos ↦ (Set.ext_iff.mp hC_rng w).mp
            (hsub (mem_support_expFunToFinsupp_iff.mpr ⟨hwV, hwpos⟩))⟩
        refine ⟨α, hαBC, Finsupp.ext fun w ↦ ?_⟩
        by_cases hwC : w ∈ C
        · rw [expFunToFinsupp_apply_of_mem _ hwC, expFunToFinsupp_apply_of_mem _ (hC_sub w hwC)]
        · rw [expFunToFinsupp_apply_of_notMem _ hwC]
          by_cases hwV : w ∈ V
          · rw [expFunToFinsupp_apply_of_mem _ hwV, (hBC_zero α hαBC w hwC).symm]
          · rw [expFunToFinsupp_apply_of_notMem _ hwV]
    rw [dite_eq_left hC_nd]
    exact Option.isSome_iff_exists.mp
      (classifyCompOn_complete hC_nd hAnf hA0 hC_rng hBC_min)
  let f : List σ → Option (LabeledTable σ) := fun C ↦
    if hC : C.Nodup then
      classifyCompOn C hC (Bmin.filter (fun α ↦ V.all (fun w ↦ decide (0 < α w → w ∈ C))))
    else none
  suffices h : ∀ (Cs : List (List σ)), (∀ C ∈ Cs, ∃ L, f C = some L) → (Cs.mapM f).isSome from
    h (splitComps V Bmin) hall_comp
  intro Cs hCs
  induction Cs with
  | nil => simp
  | cons C Cs' ih =>
    obtain ⟨L, hL⟩ := hCs C List.mem_cons_self
    obtain ⟨Ls', hLs'⟩ := Option.isSome_iff_exists.mp
      (ih fun C' hC' ↦ hCs C' (List.mem_cons_of_mem C hC'))
    rw [List.mapM_cons, hL, hLs']
    simp

/-- Soundness and completeness of `classifyProperTableOn`: returns `some G` if and only if
`expIdeal V K B` is a proper table ideal over any `[CommSemiring K] [Nontrivial K]`. -/
theorem classifyProperTableOn_isSome_iff_isProperTableIdeal {V : List σ} (hV : V.Nodup)
    (hVall : ∀ v : σ, v ∈ V) (B : List (σ → ℕ)) (K : Type*) [CommSemiring K] [Nontrivial K] :
    (classifyProperTableOn V hV hVall B).isSome ↔ IsProperTableIdeal (expIdeal V K B) := by
  constructor
  · intro hsome
    obtain ⟨G, hG⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hGnf, hGid⟩ := classifyProperTableOn_sound hG
    exact isProperTableIdeal_iff.mpr ⟨G, hGnf.isProper, hGid K⟩
  · intro hI
    rw [classifyProperTableOn_isSome_iff]
    exact classifyProperComps_complete hV hI

/-- Soundness and completeness of `classifyTableOn`: returns `some G` if and only if
`expIdeal V K B` is a table ideal over any `[CommSemiring K] [Nontrivial K]`. -/
theorem classifyTableOn_isSome_iff_isTableIdeal {V : List σ} (hV : V.Nodup)
    (hVall : ∀ v : σ, v ∈ V) (B : List (σ → ℕ)) (K : Type*) [CommSemiring K] [Nontrivial K] :
    (classifyTableOn V hV hVall B).isSome ↔ IsTableIdeal (expIdeal V K B) := by
  constructor
  · intro hsome
    obtain ⟨G, hG⟩ := Option.isSome_iff_exists.mp hsome
    exact isTableIdeal_iff.mpr ⟨G, classifyTableOn_sound hG K⟩
  · intro hI
    by_cases htop : expIdeal V K B = ⊤
    · have hVne : V ≠ [] := by
        rintro rfl
        rw [isTableIdeal_iff] at hI
        obtain ⟨G, hGid⟩ := hI
        have hcomp : G.components = [] := by
          rcases hcs : G.components with _ | ⟨L, _⟩
          · rfl
          · exfalso
            have hv := hVall (L.vars ⟨0, L.table.cols_pos⟩)
            simp at hv
        have hGbot : G.ideal K = ⊥ := by simp [GenTable.ideal_def, hcomp]
        rw [htop] at hGid
        exact bot_ne_top (hGbot.symm.trans hGid)
      have hunit : hasUnitGen V (minimalizeOn V B) = true := by
        have hmem : (0 : σ →₀ ℕ) ∈ minimalMonomialExponents (expIdeal V K B) := by
          refine ⟨mem_monomialUpperSet_iff.mpr ?_, fun _ _ _ ↦ zero_le⟩
          rw [htop]; exact Submodule.mem_top
        rw [minimalMonomialExponents_expIdeal_minimalizeOn] at hmem
        obtain ⟨α, hα, hα0⟩ := hmem
        refine hasUnitGen_eq_true_iff.mpr ⟨α, hα, fun v hvV ↦ ?_⟩
        have h := DFunLike.congr_fun hα0 v
        rwa [expFunToFinsupp_apply_of_mem _ hvV, Finsupp.zero_apply] at h
      rw [classifyTableOn_def]; dsimp only
      rw [ite_eq_left hunit, dite_eq_right hVne]
      rfl
    · have hprop : IsProperTableIdeal (expIdeal V K B) :=
        isProperTableIdeal_iff_isTableIdeal_and_ne_top.mpr ⟨hI, htop⟩
      have hnounit : hasUnitGen V (minimalizeOn V B) = false := Bool.eq_false_iff.mpr fun hunit ↦
        htop ((expIdeal_minimalizeOn_eq V K B).symm.trans (expIdeal_eq_top_of_hasUnitGen K hunit))
      rw [classifyTableOn_def]; dsimp only
      rw [ite_eq_right (by simp [hnounit])]
      exact (classifyProperTableOn_isSome_iff_isProperTableIdeal hV hVall B K).mpr hprop

/-- Soundness and completeness of `isTableIdealOn`: returns `true` if and only if `expIdeal V K B`
is a table ideal over any `[CommSemiring K] [Nontrivial K]`. -/
theorem isTableIdealOn_eq_true_iff {V : List σ} (hV : V.Nodup) (hVall : ∀ v : σ, v ∈ V)
    (B : List (σ → ℕ)) (K : Type*) [CommSemiring K] [Nontrivial K] :
    isTableIdealOn V B = true ↔ IsTableIdeal (expIdeal V K B) :=
  (classifyTableOn_isSome_iff (hV := hV) (hVall := hVall)).symm.trans
    (classifyTableOn_isSome_iff_isTableIdeal hV hVall B K)

/-- Completeness of `classifyProperTableFin`. -/
theorem classifyProperTableFin_isSome_iff (n : ℕ) (B : List (Fin n → ℕ))
    (K : Type*) [CommSemiring K] [Nontrivial K] :
    (classifyProperTableFin n B).isSome ↔ IsProperTableIdeal (expIdeal (List.finRange n) K B) :=
  classifyProperTableOn_isSome_iff_isProperTableIdeal
    (List.nodup_finRange n) (fun v ↦ List.mem_finRange v) B K

/-- Completeness of `classifyTableFin`. -/
theorem classifyTableFin_isSome_iff (n : ℕ) (B : List (Fin n → ℕ))
    (K : Type*) [CommSemiring K] [Nontrivial K] :
    (classifyTableFin n B).isSome ↔ IsTableIdeal (expIdeal (List.finRange n) K B) :=
  classifyTableOn_isSome_iff_isTableIdeal
    (List.nodup_finRange n) (fun v ↦ List.mem_finRange v) B K

/-- Soundness and completeness of `isTableIdealFin`. -/
theorem isTableIdealFin_eq_true_iff (n : ℕ) (B : List (Fin n → ℕ))
    (K : Type*) [CommSemiring K] [Nontrivial K] :
    isTableIdealFin n B = true ↔ IsTableIdeal (expIdeal (List.finRange n) K B) :=
  isTableIdealOn_eq_true_iff (List.nodup_finRange n) (fun v ↦ List.mem_finRange v) B K

/-- Invariance of `IsTableIdeal (expIdeal V K B)` across all nontrivial commutative semirings `K`.
-/
theorem isTableIdeal_expIdeal_iff_of_nontrivial {V : List σ} (hV : V.Nodup)
    (hVall : ∀ v : σ, v ∈ V) (B : List (σ → ℕ))
    (K₁ K₂ : Type*) [CommSemiring K₁] [Nontrivial K₁] [CommSemiring K₂] [Nontrivial K₂] :
    IsTableIdeal (expIdeal V K₁ B) ↔ IsTableIdeal (expIdeal V K₂ B) := by
  rw [← isTableIdealOn_eq_true_iff hV hVall B K₁, ← isTableIdealOn_eq_true_iff hV hVall B K₂]

/-- On a fixed variable list `V`, there exists an algorithm `alg : List (σ → ℕ) → Bool` deciding
whether `expIdeal V K B` is a table ideal over every `[CommSemiring K] [Nontrivial K]`. -/
theorem exists_algorithm_deciding_isTableIdealOn {V : List σ} (hV : V.Nodup)
    (hVall : ∀ v : σ, v ∈ V) :
    ∃ alg : List (σ → ℕ) → Bool, ∀ (B : List (σ → ℕ)) (K : Type*) [CommSemiring K] [Nontrivial K],
      alg B = true ↔ IsTableIdeal (expIdeal V K B) :=
  ⟨isTableIdealOn V, fun B K _ _ ↦ isTableIdealOn_eq_true_iff hV hVall B K⟩

/-- Over `Fin n`, `isTableIdealFin n` decides whether any monomial ideal in
`MvPolynomial (Fin n) K` generated by `B` is a table ideal. -/
theorem exists_algorithm_deciding_isTableIdeal_fin (n : ℕ) :
    ∃ alg : List (Fin n → ℕ) → Bool,
      ∀ (B : List (Fin n → ℕ)) (K : Type*) [CommSemiring K] [Nontrivial K],
        alg B = true ↔ IsTableIdeal (expIdeal (List.finRange n) K B) :=
  ⟨isTableIdealFin n, fun B K _ _ ↦ isTableIdealFin_eq_true_iff n B K⟩

end FullCompleteness

/-- Existence of an algorithm `alg : List (σ →₀ ℕ) → Bool` deciding whether any finitely
generated monomial ideal `Ideal.span {monomial α 1 | α ∈ B}` in `MvPolynomial σ K` (`[Finite σ]`)
is a table ideal over every `[CommSemiring K] [Nontrivial K]`. -/
theorem exists_algorithm_deciding_isTableIdeal {σ : Type*} [Finite σ] :
    ∃ alg : List (σ →₀ ℕ) → Bool,
      ∀ (B : List (σ →₀ ℕ)) (K : Type*) [CommSemiring K] [Nontrivial K],
        alg B = true ↔
          IsTableIdeal (Ideal.span ((fun α : σ →₀ ℕ ↦ monomial α (1 : K)) '' {α | α ∈ B})) := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  let V : List σ := Finset.univ.toList
  have hV : V.Nodup := Finset.nodup_toList Finset.univ
  have hVall : ∀ v : σ, v ∈ V := fun v ↦ Finset.mem_toList.mpr (Finset.mem_univ v)
  refine ⟨fun B ↦ isTableIdealOn V (B.map DFunLike.coe), fun B K _ _ ↦ ?_⟩
  have hid : expIdeal V K (B.map DFunLike.coe) =
      Ideal.span ((fun α : σ →₀ ℕ ↦ monomial α (1 : K)) '' {α | α ∈ B}) := by
    rw [expIdeal_def]; congr 1; ext f
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
    constructor
    · rintro ⟨_, ⟨_, ⟨α, hαB, rfl⟩, rfl⟩, rfl⟩
      have hαeq : expFunToFinsupp V (α : σ → ℕ) = α :=
        Finsupp.ext fun v ↦ expFunToFinsupp_apply_of_mem _ (hVall v)
      exact ⟨α, hαB, congrArg (fun γ ↦ monomial γ (1 : K)) hαeq.symm⟩
    · rintro ⟨α, hαB, rfl⟩
      have hαeq : expFunToFinsupp V (α : σ → ℕ) = α :=
        Finsupp.ext fun v ↦ expFunToFinsupp_apply_of_mem _ (hVall v)
      exact ⟨_, ⟨_, ⟨α, hαB, rfl⟩, hαeq⟩, rfl⟩
  rw [← hid]
  exact isTableIdealOn_eq_true_iff hV hVall (B.map DFunLike.coe) K

end Papers.arxiv_2109_11417

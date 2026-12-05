module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigorii Trofimiuk, "Shortened Polarization
   Kernels", arXiv:2110.07351 (v1), https://arxiv.org/abs/2110.07351. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07351.SingleShortening

import TauCeti.InformationTheory.Coding.Puncture.Coherence

/-!
# Multi-Coordinate Shortening and Permutation Invariance of Polarization Kernels

Formalization of multi-coordinate kernel shortening (`shortening.tex` §II-A, Eqs. (7)–(9), and
Theorem 1):

- **Iterated multi-coordinate shortening (`shortening.tex` §II-A, Eqs. (7)–(9))**:
  `shortenByList`, `retainedRowEmbOfList`, `retainedColEmbOfList`, `removedRowList`,
  `removedRowSetOfList`, `modifiedRowsOfList`, `isUnit_shortenByList`,
  `colSetComplOrderIso`, `colSetComplEquiv`, `shortenPattern`, `isUnit_shortenPattern`, and
  `patternModifiedRows`.
- **Permutation invariance (`Theorem 1` / `\label{thPermutation}`)**:
  `kernelCode_shortenByList`, `retainedRowEmbOfList_eq_of_toFinset_eq`,
  `kernelCode_shortenByList_perm_invariant`, `partialDist_shortenByList_perm_invariant`, and
  `kernelErrorExponent_shortenByList_perm_invariant`.

## Main declarations

- `Papers.arxiv_2110_07351.shortenByList`,
  `Papers.arxiv_2110_07351.retainedRowEmbOfList`,
  `Papers.arxiv_2110_07351.retainedColEmbOfList`,
  `Papers.arxiv_2110_07351.removedRowList`,
  `Papers.arxiv_2110_07351.removedRowSetOfList`,
  `Papers.arxiv_2110_07351.modifiedRowsOfList`,
  `Papers.arxiv_2110_07351.isUnit_shortenByList`.
- `Papers.arxiv_2110_07351.colSetComplOrderIso`,
  `Papers.arxiv_2110_07351.colSetComplEquiv`,
  `Papers.arxiv_2110_07351.shortenPattern`,
  `Papers.arxiv_2110_07351.isUnit_shortenPattern`,
  `Papers.arxiv_2110_07351.patternModifiedRows`.
- `Papers.arxiv_2110_07351.kernelCode_shortenByList`,
  `Papers.arxiv_2110_07351.kernelCode_shortenByList_perm_invariant`,
  `Papers.arxiv_2110_07351.partialDist_shortenByList_perm_invariant`,
  `Papers.arxiv_2110_07351.kernelErrorExponent_shortenByList_perm_invariant`.

## Source correspondence

From `shortening.tex` (`arXiv:2110.07351v1`):

- §II-A (Eqs. (7)–(9)): `shortenByList`, `retainedRowEmbOfList`, `retainedColEmbOfList`,
  `removedRowList`, `removedRowSetOfList`, `isUnit_shortenByList`.
- §II-A: `kernelCode_shortenByList`,
  `kernelCode_shortenByList_perm_invariant`, `partialDist_shortenByList_perm_invariant`,
  `kernelErrorExponent_shortenByList_perm_invariant`.
- §III-A (`shortening.tex:212`): `modifiedRowsOfList`, `patternModifiedRows`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for the channel-output index
discrepancy in `shortening.tex` §II-B (Eq. (12)).
-/

public section

open scoped Matrix BigOperators
open Finset Function Matrix

namespace Papers.arxiv_2110_07351

/-! ### Order-isomorphism and linear-code helpers -/

section Helpers

/-- Canonical order isomorphism `Fin m ≃o Fin n` from `m = n`. -/
def finOrderIso {m n : ℕ} (h : m = n) : Fin m ≃o Fin n where
  toEquiv := finCongr h
  map_rel_iff' := Iff.rfl

private lemma hammingNorm_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (y : β → ZMod 2) :
    hammingNorm (fun j ↦ y (e j)) = hammingNorm y := by
  simp only [hammingNorm]
  refine Finset.card_bij (fun j _ ↦ e j)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun j hj ↦ ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa using (Finset.mem_filter.mp hj).2⟩, e.apply_symm_apply j⟩)

lemma orderIso_fin_refl_eq {m : ℕ} (e : Fin m ≃o Fin m) :
    e = OrderIso.refl (Fin m) := by
  have hle : ∀ (σ : Fin m ≃o Fin m) (i : Fin m), i ≤ σ i := by
    intro σ i
    rcases i with ⟨k, hk⟩
    induction k with
    | zero => exact Fin.le_def.mpr (Nat.zero_le _)
    | succ k ih =>
      have hk' : k < m := Nat.lt_of_succ_lt hk
      have h1 : k ≤ (σ ⟨k, hk'⟩).1 := Fin.le_def.mp (ih hk')
      have h2 : (σ ⟨k, hk'⟩).1 < (σ ⟨k + 1, hk⟩).1 :=
        Fin.lt_def.mp (σ.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self k)))
      exact Fin.le_def.mpr (Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2))
  ext i
  have h1 : i ≤ e i := hle e i
  have h2 : e i ≤ i := by simpa using hle e.symm (e i)
  exact le_antisymm h2 h1

private lemma orderIso_fin_eq {m : ℕ} {α : Type*} [LinearOrder α] (e₁ e₂ : Fin m ≃o α) :
    e₁ = e₂ := by
  have hrefl : e₁.trans e₂.symm = OrderIso.refl (Fin m) := orderIso_fin_refl_eq _
  ext i
  have hi : e₂.symm (e₁ i) = i := congrArg (fun f ↦ f i) hrefl
  exact e₂.symm.injective (hi.trans (e₂.symm_apply_apply i).symm)

lemma strictMono_fin_eq_of_range_eq {m : ℕ} {α : Type*} [LinearOrder α]
    {f g : Fin m → α} (hf : StrictMono f) (hg : StrictMono g)
    (hrange : Set.range f = Set.range g) :
    f = g := by
  let ef : Fin m ≃o Set.range f :=
    { toEquiv := Equiv.ofInjective f hf.injective
      map_rel_iff' := hf.le_iff_le }
  let eg : Fin m ≃o Set.range g :=
    { toEquiv := Equiv.ofInjective g hg.injective
      map_rel_iff' := hg.le_iff_le }
  let e_rng : Set.range f ≃o Set.range g :=
    { toFun := fun x ↦ ⟨x.1, hrange ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, hrange.symm ▸ x.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  have heq : ef.trans e_rng = eg := orderIso_fin_eq _ _
  ext x
  exact congrArg (fun e : Fin m ≃o Set.range g ↦ (e x : α)) heq

private lemma finrank_kernelCode_of_isUnit {m : ℕ}
    {M : Matrix (Fin m) (Fin m) (ZMod 2)} (hM : IsUnit M) (i : ℕ) :
    Module.finrank (ZMod 2) (kernelCode M i) = m - i := by
  let S : Finset (Fin m) := Finset.univ.filter (fun r : Fin m ↦ i ≤ r.1)
  have hli : LinearIndependent (ZMod 2) (fun r : S ↦ M.row r.1) :=
    (Matrix.linearIndependent_row_iff_isUnit.mpr hM).comp Subtype.val Subtype.val_injective
  have hspan : Submodule.span (ZMod 2) (Set.range (fun r : S ↦ M.row r.1)) = kernelCode M i := by
    rw [kernelCode_def]
    congr 1
    ext v
    simp only [Set.mem_range, Subtype.exists, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq, S]
    exact ⟨fun ⟨r, hr, hrv⟩ ↦ ⟨r, hr, hrv⟩, fun ⟨r, hr, hrv⟩ ↦ ⟨r, hr, hrv⟩⟩
  rw [← hspan, finrank_span_eq_card hli, Fintype.card_coe]
  have hbij : S.card = (Finset.Ico i m).card := by
    refine Finset.card_bij (fun r _ ↦ r.1) ?_ ?_ ?_
    · intro r hr
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact Finset.mem_Ico.mpr ⟨hr, r.2⟩
    · intro r₁ _ r₂ _ h
      exact Fin.ext h
    · intro x hx
      rw [Finset.mem_Ico] at hx
      exact ⟨⟨x, hx.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩, rfl⟩
  rw [hbij, Nat.card_Ico]

private lemma partialDist_eq_sInf_hammingNorm_diff {l : ℕ}
    {K : Matrix (Fin l) (Fin l) (ZMod 2)} (hK : IsUnit K) (k : Fin l) :
    partialDist K k =
      sInf {d : ℕ | ∃ x ∈ kernelCode K k.1, x ∉ kernelCode K (k.1 + 1) ∧ hammingNorm x = d} := by
  apply le_antisymm
  · refine le_csInf ?_ ?_
    · refine ⟨hammingNorm (K.row k), K.row k, row_mem_kernelCode K le_rfl, ?_, rfl⟩
      intro hmem
      have hle := partialDist_le K k hmem
      rw [hammingDist_self] at hle
      have h1 := one_le_partialDist_of_isUnit hK k
      omega
    · rintro d ⟨x, hxk, hxnot, rfl⟩
      rw [kernelCode_eq_sup_succ K k.2, Submodule.mem_sup] at hxk
      rcases hxk with ⟨u, hu, c, hc, rfl⟩
      rw [Submodule.mem_span_singleton] at hu
      rcases hu with ⟨a, rfl⟩
      have ha01 : a = 0 ∨ a = 1 := by
        fin_cases a
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases ha01 with rfl | rfl
      · rw [zero_smul, zero_add] at hxnot
        exact absurd hc hxnot
      · rw [one_smul]
        have hsub : K.row k + c = K.row k - c := by
          ext j
          simp only [Pi.add_apply, Pi.sub_apply]
          have h2 : c j + c j = 0 := CharTwo.add_self_eq_zero (c j)
          calc K.row k j + c j = K.row k j + c j - (c j + c j) := by rw [h2, sub_zero]
            _ = K.row k j - c j := by ring
        rw [hsub]
        have hd : hammingNorm (K.row k - c) = hammingDist (K.row k) c := by
          simp [hammingDist, hammingNorm, sub_eq_zero]
          rfl
        rw [hd]
        exact partialDist_le K k hc
  · obtain ⟨c, hc, hceq⟩ := exists_partialDist_eq K k
    rw [← hceq]
    refine Nat.sInf_le ⟨K.row k - c, ?_, ?_, ?_⟩
    · exact Submodule.sub_mem _ (row_mem_kernelCode K le_rfl)
        (kernelCode_antitone K (Nat.le_succ _) hc)
    · intro hmem
      have hrow : K.row k = K.row k - c + c := (sub_add_cancel (K.row k) c).symm
      have hrow_mem : K.row k ∈ kernelCode K (k.1 + 1) := hrow ▸ Submodule.add_mem _ hmem hc
      have hle := partialDist_le K k hrow_mem
      rw [hammingDist_self] at hle
      have h1 := one_le_partialDist_of_isUnit hK k
      omega
    · simp [hammingDist, hammingNorm, sub_eq_zero]
      rfl

end Helpers

/-! ### Iterated multi-coordinate shortening (`shortening.tex` §II-A, Eqs. (7)–(9)) -/

section MultiStep

/-- Preimage of `x : Fin (n + 1)` under `j₀.succAbove`, defaulting to `⟨0, hn⟩` when `x = j₀`. -/
noncomputable def pullBackCol {n : ℕ} (j₀ : Fin (n + 1)) (x : Fin (n + 1))
    (hn : 0 < n) : Fin n :=
  if h : x = j₀ then ⟨0, hn⟩ else Classical.choose (Fin.exists_succAbove_eq h)

private lemma succAbove_pullBackCol {n : ℕ} {j₀ x : Fin (n + 1)} (hx : x ≠ j₀) (hn : 0 < n) :
    j₀.succAbove (pullBackCol j₀ x hn) = x := by
  simp only [pullBackCol, dite_eq_right hx]
  exact Classical.choose_spec (Fin.exists_succAbove_eq hx)

private lemma pullBackCol_nodup {n : ℕ} (j₀ : Fin (n + 1)) (xs : List (Fin (n + 1)))
    (hn : 0 < n) (hnodup : xs.Nodup) (hnot : j₀ ∉ xs) :
    (xs.map (fun x ↦ pullBackCol j₀ x hn)).Nodup := by
  rw [List.nodup_map_iff_inj_on hnodup]
  intro x hx y hy hxy
  have hxj : x ≠ j₀ := fun h ↦ hnot (h ▸ hx)
  have hyj : y ≠ j₀ := fun h ↦ hnot (h ▸ hy)
  calc x = j₀.succAbove (pullBackCol j₀ x hn) := (succAbove_pullBackCol hxj hn).symm
    _ = j₀.succAbove (pullBackCol j₀ y hn) := congrArg j₀.succAbove hxy
    _ = y := succAbove_pullBackCol hyj hn

/-- Reindex remaining target columns `rest` in `Fin l` to `Fin (l - 1)` after deleting `c`. -/
noncomputable def pullBackRest {l : ℕ} (c : Fin l) (rest : List (Fin l)) : List (Fin (l - 1)) :=
  if hn : 0 < l - 1 then
    let e₀ : Fin ((l - 1) + 1) ≃o Fin l := finOrderIso (by omega)
    rest.map (fun x ↦ pullBackCol (e₀.symm c) (e₀.symm x) hn)
  else []

lemma pullBackRest_length {l : ℕ} (c : Fin l) (rest : List (Fin l))
    (hlen : rest.length + 1 ≤ l) :
    (pullBackRest c rest).length = rest.length := by
  by_cases hn : 0 < l - 1
  · simp [pullBackRest, hn]
  · have hrest0 : rest = [] := by
      cases rest with
      | nil => rfl
      | cons d ds => have : ds.length + 2 ≤ l := hlen; omega
    simp [pullBackRest, hn, hrest0]

lemma pullBackRest_le {l : ℕ} (c : Fin l) (rest : List (Fin l))
    (hlen : rest.length + 1 ≤ l) :
    (pullBackRest c rest).length ≤ l - 1 := by
  rw [pullBackRest_length c rest hlen]
  omega

lemma mem_pullBackRest_iff {l : ℕ} {c : Fin l} {rest : List (Fin l)} {k : Fin (l - 1)}
    (hn : 0 < l - 1) :
    k ∈ pullBackRest c rest ↔
      ∃ y ∈ rest,
        pullBackCol ((finOrderIso (by omega : (l - 1) + 1 = l)).symm c)
          ((finOrderIso (by omega : (l - 1) + 1 = l)).symm y) hn = k := by
  simp [pullBackRest, hn]

lemma pullBackRest_nodup {l : ℕ} {c : Fin l} {rest : List (Fin l)}
    (hc_not : c ∉ rest) (hrest_nodup : rest.Nodup) :
    (pullBackRest c rest).Nodup := by
  by_cases hn : 0 < l - 1
  · simp only [pullBackRest, hn, dite_true]
    let e₀ : Fin ((l - 1) + 1) ≃o Fin l := finOrderIso (by omega)
    have hmap := pullBackCol_nodup (e₀.symm c) (rest.map e₀.symm) hn
      (hrest_nodup.map e₀.symm.injective) (fun h ↦ by
        rw [List.mem_map] at h
        rcases h with ⟨y, hy_mem, hy_eq⟩
        exact hc_not (e₀.symm.injective hy_eq ▸ hy_mem))
    rwa [List.map_map] at hmap
  · simp [pullBackRest, hn]

/-- Recursive state bundling the shortened matrix, remaining-row embedding $A^{(t)}$,
remaining-column embedding $J^{(t)}$, removed original row indices $r_0, \dots, r_{t-1}$, and
cumulative modified original row indices (`shortening.tex` §II-A, Eqs. (7)–(9), and §III-A). -/
structure MultiShortenState (l t : ℕ) where
  /-- Current $(l - t) \times (l - t)$ shortened kernel matrix. -/
  kernel : Matrix (Fin (l - t)) (Fin (l - t)) (ZMod 2)
  /-- Order embedding $A^{(t)}$ of retained rows in $\mathrm{Fin}\,l$. -/
  rowEmb : Fin (l - t) ↪o Fin l
  /-- Order embedding $J^{(t)}$ of retained columns in $\mathrm{Fin}\,l$. -/
  colEmb : Fin (l - t) ↪o Fin l
  /-- List of original row indices removed at each step. -/
  removedRows : List (Fin l)
  /-- Set of original row indices modified by equivalent additions. -/
  modifiedRows : Finset (Fin l)

/-- Recursively execute multi-coordinate shortening along `cols`, returning the full state. -/
noncomputable def runMultiShorten (l : ℕ) (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (cols : List (Fin l)) (hlen : cols.length ≤ l) : MultiShortenState l cols.length :=
  match cols with
  | [] =>
    { kernel := K
      rowEmb := RelEmbedding.refl (· ≤ ·)
      colEmb := RelEmbedding.refl (· ≤ ·)
      removedRows := []
      modifiedRows := ∅ }
  | c :: rest =>
    have hlen_cons : rest.length + 1 ≤ l := hlen
    let n := l - 1
    have hn_def : n = l - 1 := rfl
    have hn_eq : n + 1 = l := by omega
    let e₀ : Fin (n + 1) ≃o Fin l := finOrderIso hn_eq
    let K₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) := K.submatrix e₀ e₀
    let j₀ : Fin (n + 1) := e₀.symm c
    let a₀ : Fin (n + 1) := lastNonzeroRowInCol K₀ j₀
    let K₁ : Matrix (Fin n) (Fin n) (ZMod 2) := shortenSingleCoordinate K₀ j₀
    let stepJ : Fin n ↪o Fin l := j₀.succAboveOrderEmb.trans e₀.toOrderEmbedding
    let stepA : Fin n ↪o Fin l := a₀.succAboveOrderEmb.trans e₀.toOrderEmbedding
    let r₀ : Fin l := e₀ a₀
    let rest' : List (Fin n) :=
      if hn : 0 < n then
        rest.map (fun x ↦ pullBackCol j₀ (e₀.symm x) hn)
      else []
    have hrest_len : rest'.length = rest.length := by
      by_cases hn : 0 < n
      · simp [rest', hn]
      · have hrest0 : rest = [] := by
          cases rest with
          | nil => rfl
          | cons d ds =>
            have : ds.length + 2 ≤ l := hlen_cons
            omega
        simp [rest', hn, hrest0]
    have hrest_le : rest'.length ≤ n := by omega
    let recState := runMultiShorten n K₁ rest' hrest_le
    have hdim : n - rest'.length = l - (c :: rest).length := by
      change n - rest'.length = l - (rest.length + 1)
      omega
    let e_dim : Fin (l - (c :: rest).length) ≃o Fin (n - rest'.length) := finOrderIso hdim.symm
    { kernel := recState.kernel.submatrix e_dim e_dim
      rowEmb := e_dim.toOrderEmbedding.trans (recState.rowEmb.trans stepA)
      colEmb := e_dim.toOrderEmbedding.trans (recState.colEmb.trans stepJ)
      removedRows := r₀ :: recState.removedRows.map stepA
      modifiedRows :=
        (singleModifiedRows K₀ j₀).image e₀ ∪ recState.modifiedRows.image stepA }

private lemma runMultiShorten_colEmb_congr {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    {cols₁ cols₂ : List (Fin l)} (hlen₁ : cols₁.length ≤ l) (hlen₂ : cols₂.length ≤ l)
    (heq : cols₁ = cols₂) :
    (runMultiShorten l K cols₁ hlen₁).colEmb =
      (finOrderIso (by rw [heq])).toOrderEmbedding.trans
        (runMultiShorten l K cols₂ hlen₂).colEmb := by
  subst heq
  have hrefl : finOrderIso (rfl : l - cols₁.length = l - cols₁.length) = OrderIso.refl _ :=
    orderIso_fin_refl_eq _
  rw [hrefl]
  ext i
  rfl

private lemma runMultiShorten_colEmb_eq {l : ℕ} (K₁ K₂ : Matrix (Fin l) (Fin l) (ZMod 2))
    (cols : List (Fin l)) (hlen : cols.length ≤ l) :
    (runMultiShorten l K₁ cols hlen).colEmb = (runMultiShorten l K₂ cols hlen).colEmb := by
  obtain ⟨t, ht⟩ : ∃ t, cols.length = t := ⟨cols.length, rfl⟩
  induction t generalizing l cols with
  | zero =>
    have hnil : cols = [] := List.eq_nil_of_length_eq_zero ht
    subst hnil
    simp only [runMultiShorten]
  | succ t ih =>
    cases cols with
    | nil => simp at ht
    | cons c rest =>
      let n := l - 1
      have hn_eq : n + 1 = l := by omega
      let e₀ : Fin (n + 1) ≃o Fin l := finOrderIso hn_eq
      let j₀ : Fin (n + 1) := e₀.symm c
      let rest' : List (Fin n) := pullBackRest c rest
      have hrest_le : rest'.length ≤ n := pullBackRest_le c rest hlen
      have hrest_t : rest'.length = t := by
        rw [pullBackRest_length c rest hlen]
        exact Nat.succ.inj ht
      have ih' := ih
        (shortenSingleCoordinate (K₁.submatrix e₀ e₀) j₀)
        (shortenSingleCoordinate (K₂.submatrix e₀ e₀) j₀) rest' hrest_le hrest_t
      have hrest_eq : (if hn : 0 < n then
          rest.map (fun x ↦ pullBackCol j₀ (e₀.symm x) hn) else []) = rest' := rfl
      ext i
      simp only [runMultiShorten, RelEmbedding.coe_trans, OrderIso.coe_toOrderEmbedding,
        Function.comp_apply, Fin.succAboveOrderEmb_apply]
      rw [runMultiShorten_colEmb_congr _ _ hrest_le hrest_eq]
      conv_rhs => rw [runMultiShorten_colEmb_congr _ _ hrest_le hrest_eq]
      simp only [RelEmbedding.coe_trans, OrderIso.coe_toOrderEmbedding, Function.comp_apply]
      rw [ih']

private lemma runMultiShorten_kernel_congr {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    {cols₁ cols₂ : List (Fin l)} (hlen₁ : cols₁.length ≤ l) (hlen₂ : cols₂.length ≤ l)
    (heq : cols₁ = cols₂) :
    (runMultiShorten l K cols₁ hlen₁).kernel =
      (runMultiShorten l K cols₂ hlen₂).kernel.submatrix
        (finOrderIso (by rw [heq])) (finOrderIso (by rw [heq])) := by
  subst heq
  have hrefl : finOrderIso (rfl : l - cols₁.length = l - cols₁.length) = OrderIso.refl _ :=
    orderIso_fin_refl_eq _
  rw [hrefl]
  ext i j
  rfl

private lemma runMultiShorten_rowEmb_congr {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    {cols₁ cols₂ : List (Fin l)} (hlen₁ : cols₁.length ≤ l) (hlen₂ : cols₂.length ≤ l)
    (heq : cols₁ = cols₂) :
    (runMultiShorten l K cols₁ hlen₁).rowEmb =
      (finOrderIso (by rw [heq])).toOrderEmbedding.trans
        (runMultiShorten l K cols₂ hlen₂).rowEmb := by
  subst heq
  have hrefl : finOrderIso (rfl : l - cols₁.length = l - cols₁.length) = OrderIso.refl _ :=
    orderIso_fin_refl_eq _
  rw [hrefl]
  ext i
  rfl

/-- The $(l - t) \times (l - t)$ matrix $K^{(t)}$ obtained by applying Algorithm 1 sequentially
along `cols` (`shortening.tex` §II-A). -/
@[expose] noncomputable def shortenByList {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (cols : List (Fin l)) (hlen : cols.length ≤ l) :
    Matrix (Fin (l - cols.length)) (Fin (l - cols.length)) (ZMod 2) :=
  (runMultiShorten l K cols hlen).kernel

/-- Order embedding $A^{(t)} : \mathrm{Fin}(l - t) \hookrightarrow_o \mathrm{Fin}\,l$ mapping
row indices of $K^{(t)}$ to retained original row indices of $K$ (`shortening.tex` Eq. (7)). -/
@[expose] noncomputable def retainedRowEmbOfList {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (cols : List (Fin l)) (hlen : cols.length ≤ l) :
    Fin (l - cols.length) ↪o Fin l :=
  (runMultiShorten l K cols hlen).rowEmb

/-- Order embedding $J^{(t)} : \mathrm{Fin}(l - t) \hookrightarrow_o \mathrm{Fin}\,l$ mapping
column indices of $K^{(t)}$ to retained original column indices of $K$
(`shortening.tex` Eq. (8)). -/
@[expose] noncomputable def retainedColEmbOfList {l : ℕ} (cols : List (Fin l))
    (hlen : cols.length ≤ l) :
    Fin (l - cols.length) ↪o Fin l :=
  (runMultiShorten l (1 : Matrix (Fin l) (Fin l) (ZMod 2)) cols hlen).colEmb

/-- Ordered list $[r_0, \dots, r_{t-1}]$ of original row indices removed from $K$ during
multi-coordinate shortening along `cols` (`shortening.tex` Eq. (9)). -/
@[expose] noncomputable def removedRowList {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (cols : List (Fin l)) (hlen : cols.length ≤ l) : List (Fin l) :=
  (runMultiShorten l K cols hlen).removedRows

/-- Set $\mathcal{R}_{\mathcal{P}}(K) = \{r_0, \dots, r_{t-1}\}$ of removed original row indices
for `cols`. -/
@[expose] noncomputable def removedRowSetOfList {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (cols : List (Fin l)) (hlen : cols.length ≤ l) : Finset (Fin l) :=
  (removedRowList K cols hlen).toFinset

/-- Set of original row indices of $K$ modified by equivalent additions at any step of
shortening along `cols` (`shortening.tex:212`). -/
@[expose] noncomputable def modifiedRowsOfList {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (cols : List (Fin l)) (hlen : cols.length ≤ l) : Finset (Fin l) :=
  (runMultiShorten l K cols hlen).modifiedRows

/-- Phase index $A^{(t)}_i$ for $i < l - t$, defaulting to $l$ for $l - t \le i$. -/
@[expose] noncomputable def rowNatOfList {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (cols : List (Fin l)) (hlen : cols.length ≤ l) (i : ℕ) : ℕ :=
  if hi : i < l - cols.length then (retainedRowEmbOfList K cols hlen ⟨i, hi⟩).1 else l

theorem rowNatOfList_def {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (cols : List (Fin l)) (hlen : cols.length ≤ l) (i : ℕ) :
    rowNatOfList K cols hlen i =
      if hi : i < l - cols.length then (retainedRowEmbOfList K cols hlen ⟨i, hi⟩).1 else l :=
  rfl

@[simp] theorem shortenByList_nil {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (hlen : ([] : List (Fin l)).length ≤ l) :
    shortenByList K [] hlen = K := by
  simp only [shortenByList, runMultiShorten]

theorem shortenByList_cons {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (c : Fin l) (rest : List (Fin l)) (hlen : (c :: rest).length ≤ l) :
    let e₀ : Fin ((l - 1) + 1) ≃o Fin l := finOrderIso (by have := c.pos; omega)
    let K₁ := shortenSingleCoordinate (K.submatrix e₀ e₀) (e₀.symm c)
    let rest' := pullBackRest c rest
    let hrest_le : rest'.length ≤ l - 1 := pullBackRest_le c rest hlen
    let hdim : (l - 1) - rest'.length = l - (c :: rest).length := by
      have := pullBackRest_length c rest hlen
      change (l - 1) - (pullBackRest c rest).length = l - (rest.length + 1)
      omega
    let e_dim : Fin (l - (c :: rest).length) ≃o Fin ((l - 1) - rest'.length) :=
      finOrderIso hdim.symm
    shortenByList K (c :: rest) hlen =
      (shortenByList K₁ rest' hrest_le).submatrix e_dim e_dim := by
  simp only [shortenByList, runMultiShorten, pullBackRest]
  rfl

@[simp] theorem retainedRowEmbOfList_nil {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (hlen : ([] : List (Fin l)).length ≤ l) :
    retainedRowEmbOfList K [] hlen = RelEmbedding.refl (· ≤ ·) := by
  simp only [retainedRowEmbOfList, runMultiShorten]

theorem retainedRowEmbOfList_cons {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (c : Fin l) (rest : List (Fin l)) (hlen : (c :: rest).length ≤ l) :
    let e₀ : Fin ((l - 1) + 1) ≃o Fin l := finOrderIso (by have := c.pos; omega)
    let a₀ := lastNonzeroRowInCol (K.submatrix e₀ e₀) (e₀.symm c)
    let K₁ := shortenSingleCoordinate (K.submatrix e₀ e₀) (e₀.symm c)
    let stepA : Fin (l - 1) ↪o Fin l := a₀.succAboveOrderEmb.trans e₀.toOrderEmbedding
    let rest' := pullBackRest c rest
    let hrest_le : rest'.length ≤ l - 1 := pullBackRest_le c rest hlen
    let hdim : (l - 1) - rest'.length = l - (c :: rest).length := by
      have := pullBackRest_length c rest hlen
      change (l - 1) - (pullBackRest c rest).length = l - (rest.length + 1)
      omega
    let e_dim : Fin (l - (c :: rest).length) ≃o Fin ((l - 1) - rest'.length) :=
      finOrderIso hdim.symm
    retainedRowEmbOfList K (c :: rest) hlen =
      e_dim.toOrderEmbedding.trans ((retainedRowEmbOfList K₁ rest' hrest_le).trans stepA) := by
  simp only [retainedRowEmbOfList, runMultiShorten, pullBackRest]
  rfl

@[simp] theorem removedRowSetOfList_nil {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (hlen : ([] : List (Fin l)).length ≤ l) :
    removedRowSetOfList K [] hlen = ∅ := by
  simp only [removedRowSetOfList, removedRowList, runMultiShorten, List.toFinset_nil]

theorem removedRowSetOfList_cons {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (c : Fin l) (rest : List (Fin l)) (hlen : (c :: rest).length ≤ l) :
    let e₀ : Fin ((l - 1) + 1) ≃o Fin l := finOrderIso (by have := c.pos; omega)
    let a₀ := lastNonzeroRowInCol (K.submatrix e₀ e₀) (e₀.symm c)
    let K₁ := shortenSingleCoordinate (K.submatrix e₀ e₀) (e₀.symm c)
    let stepA : Fin (l - 1) ↪o Fin l := a₀.succAboveOrderEmb.trans e₀.toOrderEmbedding
    let rest' := pullBackRest c rest
    let hrest_le : rest'.length ≤ l - 1 := pullBackRest_le c rest hlen
    removedRowSetOfList K (c :: rest) hlen =
      insert (e₀ a₀) ((removedRowSetOfList K₁ rest' hrest_le).image stepA) := by
  ext x
  simp only [removedRowSetOfList, removedRowList, runMultiShorten, pullBackRest, List.mem_toFinset,
    List.mem_cons, List.mem_map, Finset.mem_insert, Finset.mem_image]

theorem modifiedRowsOfList_cons {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (c : Fin l) (rest : List (Fin l)) (hlen : (c :: rest).length ≤ l) :
    let e₀ : Fin ((l - 1) + 1) ≃o Fin l := finOrderIso (by have := c.pos; omega)
    let K₀ := K.submatrix e₀ e₀
    let j₀ := e₀.symm c
    let a₀ := lastNonzeroRowInCol K₀ j₀
    let K₁ := shortenSingleCoordinate K₀ j₀
    let stepA : Fin (l - 1) ↪o Fin l := a₀.succAboveOrderEmb.trans e₀.toOrderEmbedding
    let rest' := pullBackRest c rest
    let hrest_le : rest'.length ≤ l - 1 := pullBackRest_le c rest hlen
    modifiedRowsOfList K (c :: rest) hlen =
      (singleModifiedRows K₀ j₀).image e₀ ∪ (modifiedRowsOfList K₁ rest' hrest_le).image stepA := by
  simp only [modifiedRowsOfList, runMultiShorten, pullBackRest]

private lemma retainedColEmbOfList_range {l : ℕ} (cols : List (Fin l)) (hlen : cols.length ≤ l)
    (hnodup : cols.Nodup) :
    Set.range (retainedColEmbOfList cols hlen) = ((cols.toFinset : Set (Fin l))ᶜ) := by
  obtain ⟨t, ht⟩ : ∃ t, cols.length = t := ⟨cols.length, rfl⟩
  induction t generalizing l cols with
  | zero =>
    have hnil : cols = [] := List.eq_nil_of_length_eq_zero ht
    subst hnil
    ext x
    simp [retainedColEmbOfList, runMultiShorten]
  | succ t ih =>
    cases cols with
    | nil => simp at ht
    | cons c rest =>
      rw [List.nodup_cons] at hnodup
      rcases hnodup with ⟨hc_not, hrest_nodup⟩
      let n := l - 1
      have hn_eq : n + 1 = l := by omega
      let e₀ : Fin (n + 1) ≃o Fin l := finOrderIso hn_eq
      let j₀ : Fin (n + 1) := e₀.symm c
      let stepJ : Fin n ↪o Fin l := j₀.succAboveOrderEmb.trans e₀.toOrderEmbedding
      let rest' : List (Fin n) := pullBackRest c rest
      have hrest_len : rest'.length = rest.length := pullBackRest_length c rest hlen
      have hrest_le : rest'.length ≤ n := pullBackRest_le c rest hlen
      have hrest_t : rest'.length = t := by
        have hlen_t : rest.length = t := Nat.succ.inj ht
        omega
      cases rest with
      | nil =>
        ext x
        have hsingle :
            (retainedColEmbOfList [c] hlen : Fin (l - [c].length) → Fin l) =
              stepJ ∘ (finOrderIso (by change l - 1 = n; omega : l - [c].length = n)) := by
          ext i
          simp only [retainedColEmbOfList, runMultiShorten, RelEmbedding.coe_trans,
            OrderIso.coe_toOrderEmbedding, Function.comp_apply]
          have hite :
              (if hn : 0 < n then
                ([] : List (Fin l)).map (fun x ↦ pullBackCol j₀ (e₀.symm x) hn)
              else []) = [] := by
            split_ifs <;> rfl
          rw [runMultiShorten_colEmb_congr _ _ (Nat.zero_le n) hite]
          simp only [RelEmbedding.coe_trans, OrderIso.coe_toOrderEmbedding, Function.comp_apply]
          congr 1
          dsimp only [stepJ, j₀, RelEmbedding.coe_trans, OrderIso.coe_toOrderEmbedding,
            Function.comp_apply, Fin.succAboveOrderEmb_apply]
          congr 1
          ext
          simp [e₀, runMultiShorten, finOrderIso, finCongr]
        rw [hsingle, Set.range_comp, (finOrderIso _).surjective.range_eq, Set.image_univ]
        simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.coe_singleton,
          Set.mem_range, stepJ, RelEmbedding.coe_trans, OrderIso.coe_toOrderEmbedding,
          Function.comp_apply, Fin.succAboveOrderEmb_apply, Set.mem_compl_iff,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨k, rfl⟩ heq
          exact Fin.succAbove_ne j₀ k (e₀.injective heq)
        · intro hxc
          have hne : e₀.symm x ≠ j₀ := fun h ↦ hxc (e₀.symm.injective h)
          obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
          exact ⟨k, by rw [hk, e₀.apply_symm_apply]⟩
      | cons d ds =>
        have hn : 0 < n := by
          have hlen2 : ds.length + 2 ≤ l := hlen
          dsimp only [n]
          omega
        have hrest'_nodup : rest'.Nodup := pullBackRest_nodup hc_not hrest_nodup
        have ih' := ih rest' hrest_le hrest'_nodup hrest_t
        have h1 :
            (runMultiShorten n
              (shortenSingleCoordinate
                ((1 : Matrix (Fin l) (Fin l) (ZMod 2)).submatrix e₀ e₀) j₀)
              rest' hrest_le).colEmb =
            retainedColEmbOfList rest' hrest_le :=
          runMultiShorten_colEmb_eq _ _ rest' hrest_le
        have hcol_eq :
            (retainedColEmbOfList (c :: d :: ds) hlen : Fin (l - (c :: d :: ds).length) → Fin l) =
              stepJ ∘ (retainedColEmbOfList rest' hrest_le) ∘
                (finOrderIso (by
                  rw [hrest_len]
                  change l - (ds.length + 2) = n - (ds.length + 1)
                  dsimp only [n]
                  omega)) := by
          ext i
          simp only [retainedColEmbOfList, runMultiShorten, RelEmbedding.coe_trans,
            OrderIso.coe_toOrderEmbedding, Function.comp_apply]
          have hrest'_def :
              (if hn : 0 < l - 1 then
                (d :: ds).map (fun x ↦
                  pullBackCol ((finOrderIso (by omega : (l - 1) + 1 = l)).symm c)
                    ((finOrderIso (by omega : (l - 1) + 1 = l)).symm x) hn)
              else []) = rest' := rfl
          rw [runMultiShorten_colEmb_congr _ _ hrest_le hrest'_def]
          simp only [RelEmbedding.coe_trans, OrderIso.coe_toOrderEmbedding, Function.comp_apply]
          rw [h1]
          rfl
        rw [hcol_eq, Set.range_comp, Set.range_comp, (finOrderIso _).surjective.range_eq,
          Set.image_univ, ih']
        ext x
        simp only [Set.mem_image, Set.mem_compl_iff, Finset.mem_coe, List.mem_toFinset,
          List.mem_cons, not_or, stepJ, RelEmbedding.coe_trans, OrderIso.coe_toOrderEmbedding,
          Function.comp_apply, Fin.succAboveOrderEmb_apply]
        constructor
        · rintro ⟨k, hk_not, rfl⟩
          refine ⟨fun heq ↦ Fin.succAbove_ne j₀ k (e₀.injective heq), ?_⟩
          have hnot_mem : e₀ (j₀.succAbove k) ∉ (d :: ds) := by
            intro hmem
            apply hk_not
            rw [mem_pullBackRest_iff (show 0 < l - 1 from hn)]
            refine ⟨e₀ (j₀.succAbove k), hmem, ?_⟩
            rw [e₀.symm_apply_apply]
            exact Fin.succAbove_right_injective
              (succAbove_pullBackCol (Fin.succAbove_ne j₀ k) hn)
          simp only [List.mem_cons, not_or] at hnot_mem
          exact hnot_mem
        · rintro ⟨hxc, hxd, hxds⟩
          have hne : e₀.symm x ≠ j₀ := fun h ↦ hxc (e₀.symm.injective h)
          obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
          refine ⟨k, fun hmem ↦ ?_, ?_⟩
          · rw [mem_pullBackRest_iff (show 0 < l - 1 from hn)] at hmem
            rcases hmem with ⟨y, hy_mem, hy_eq⟩
            have hyj : e₀.symm y ≠ j₀ := fun h ↦ hc_not (e₀.symm.injective h ▸ hy_mem)
            have hxy : x = y := by
              apply e₀.symm.injective
              rw [← hk, ← hy_eq, succAbove_pullBackCol hyj hn]
            rw [hxy] at hxd hxds
            rcases List.mem_cons.mp hy_mem with rfl | hy_ds
            · exact hxd rfl
            · exact hxds hy_ds
          · rw [hk, e₀.apply_symm_apply]

/-- Multi-coordinate shortening preserves matrix invertibility (`IsUnit`). -/
theorem isUnit_shortenByList {l : ℕ} {K : Matrix (Fin l) (Fin l) (ZMod 2)} (hK : IsUnit K)
    (cols : List (Fin l)) (hlen : cols.length ≤ l) :
    IsUnit (shortenByList K cols hlen) := by
  obtain ⟨t, ht⟩ : ∃ t, cols.length = t := ⟨cols.length, rfl⟩
  induction t generalizing l cols with
  | zero =>
    have hnil : cols = [] := List.eq_nil_of_length_eq_zero ht
    subst hnil
    rw [shortenByList_nil]
    exact hK
  | succ t ih =>
    cases cols with
    | nil => simp at ht
    | cons c rest =>
      let n := l - 1
      have hn_eq : n + 1 = l := by omega
      let e₀ : Fin (n + 1) ≃o Fin l := finOrderIso hn_eq
      have hK₀ : IsUnit (K.submatrix e₀ e₀) := by
        have hdet : IsUnit (K.submatrix e₀.toEquiv e₀.toEquiv).det := by
          rw [Matrix.det_submatrix_equiv_self]
          exact (Matrix.isUnit_iff_isUnit_det _).mp hK
        exact (Matrix.isUnit_iff_isUnit_det _).mpr hdet
      have hK₁ : IsUnit (shortenSingleCoordinate (K.submatrix e₀ e₀) (e₀.symm c)) :=
        isUnit_shortenSingleCoordinate hK₀ (e₀.symm c)
      let rest' : List (Fin n) := pullBackRest c rest
      have hrest_le : rest'.length ≤ n := pullBackRest_le c rest hlen
      have hrest_t : rest'.length = t := by
        rw [pullBackRest_length c rest hlen]
        exact Nat.succ.inj ht
      have hrec := ih hK₁ rest' hrest_le hrest_t
      have hdet : IsUnit (shortenByList K (c :: rest) hlen).det := by
        rw [shortenByList_cons]
        let e_dim : Fin (l - (c :: rest).length) ≃o Fin (n - rest'.length) :=
          finOrderIso (by
            change l - (rest.length + 1) = n - rest'.length
            rw [pullBackRest_length c rest hlen]; omega)
        change IsUnit ((shortenByList _ rest' hrest_le).submatrix e_dim.toEquiv e_dim.toEquiv).det
        rw [Matrix.det_submatrix_equiv_self]
        exact (Matrix.isUnit_iff_isUnit_det _).mp hrec
      exact (Matrix.isUnit_iff_isUnit_det _).mpr hdet

/-- Canonical order isomorphism `Fin (l - P.card) ≃o ↥((P : Set (Fin l))ᶜ)` onto the
complement of a coordinate subset `P : Finset (Fin l)`. -/
@[expose] noncomputable def colSetComplOrderIso {l : ℕ} (P : Finset (Fin l)) :
    Fin (l - P.card) ≃o ↥((P : Set (Fin l))ᶜ) :=
  have hset : ((Finset.univ \ P : Finset (Fin l)) : Set (Fin l)) =
      ((P : Set (Fin l))ᶜ) := by
    ext x; simp
  have hcard_sdiff : (Finset.univ \ P).card = l - P.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  let e_set : ↥((Finset.univ \ P : Finset (Fin l)) : Set (Fin l)) ≃o
      ↥((P : Set (Fin l))ᶜ) :=
    { toFun := fun x ↦ ⟨x.1, hset ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, hset.symm ▸ x.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  ((finOrderIso hcard_sdiff.symm).trans
    ((Finset.univ \ P).orderIsoOfFin rfl)).trans
    e_set

/-- Canonical order-preserving bijection `Fin (l - P.card) ≃ ↥((P : Set (Fin l))ᶜ)`. -/
@[expose] noncomputable def colSetComplEquiv {l : ℕ} (P : Finset (Fin l)) :
    Fin (l - P.card) ≃ ↥((P : Set (Fin l))ᶜ) :=
  (colSetComplOrderIso P).toEquiv

/-- Canonical shortened kernel $s_{\mathcal{P}}(K)$ on a coordinate pattern `P : Finset (Fin l)`,
obtained by shortening along `P.sort (· ≤ ·)`. -/
@[expose] noncomputable def shortenPattern {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (P : Finset (Fin l)) :
    Matrix (Fin (l - P.card)) (Fin (l - P.card)) (ZMod 2) :=
  let e := finOrderIso (by rw [Finset.length_sort] : l - P.card = l - (P.sort (· ≤ ·)).length)
  (shortenByList K (P.sort (· ≤ ·))
    (by rw [Finset.length_sort]; simpa using Finset.card_le_univ P)).submatrix e e

theorem shortenPattern_def {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (P : Finset (Fin l)) :
    shortenPattern K P =
      (shortenByList K (P.sort (· ≤ ·))
        (by rw [Finset.length_sort]; simpa using Finset.card_le_univ P)).submatrix
        (finOrderIso (by rw [Finset.length_sort] : l - P.card = l - (P.sort (· ≤ ·)).length))
        (finOrderIso (by rw [Finset.length_sort] : l - P.card = l - (P.sort (· ≤ ·)).length)) :=
  rfl

/-- Shortening an invertible kernel $K$ on any pattern `P` produces an invertible kernel
$s_{\mathcal{P}}(K)$. -/
theorem isUnit_shortenPattern {l : ℕ} {K : Matrix (Fin l) (Fin l) (ZMod 2)} (hK : IsUnit K)
    (P : Finset (Fin l)) :
    IsUnit (shortenPattern K P) := by
  have hunit := isUnit_shortenByList hK (P.sort (· ≤ ·))
    (by rw [Finset.length_sort]; simpa using Finset.card_le_univ P)
  rw [Matrix.isUnit_iff_isUnit_det] at hunit ⊢
  let e := finOrderIso (by rw [Finset.length_sort] : l - P.card = l - (P.sort (· ≤ ·)).length)
  change IsUnit ((shortenByList K (P.sort (· ≤ ·)) _).submatrix e.toEquiv e.toEquiv).det
  rw [Matrix.det_submatrix_equiv_self]
  exact hunit

/-- Set of original row indices of $K$ modified by equivalent additions when shortening $K$ on
pattern `P : Finset (Fin l)` (`shortening.tex:212`). -/
@[expose] noncomputable def patternModifiedRows {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (P : Finset (Fin l)) : Finset (Fin l) :=
  modifiedRowsOfList K (P.sort (· ≤ ·))
    (by rw [Finset.length_sort]; simpa using Finset.card_le_univ P)

theorem patternModifiedRows_def {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (P : Finset (Fin l)) :
    patternModifiedRows K P =
      modifiedRowsOfList K (P.sort (· ≤ ·))
        (by rw [Finset.length_sort]; simpa using Finset.card_le_univ P) :=
  rfl

end MultiStep

/-! ### Permutation invariance (`Theorem 1` / `\label{thPermutation}`) -/

section Theorem1

lemma reindex_submatrix_finOrderIso {m n : ℕ} (h : m = n)
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) (i : ℕ) :
    kernelCode (M.submatrix (finOrderIso h) (finOrderIso h)) i =
      TauCeti.reindex (kernelCode M i) (finOrderIso h).toEquiv := by
  subst h
  have hrefl : finOrderIso (rfl : m = m) = OrderIso.refl (Fin m) := orderIso_fin_refl_eq _
  rw [hrefl]
  simp [TauCeti.reindex_refl]

private lemma shorten_univ_reindex {l : ℕ} (C : TauCeti.LinearCode (ZMod 2) (Fin l))
    {s : Set (Fin l)} (hs : s = Set.univ) (e : Fin l ≃o ↥s) :
    TauCeti.reindex (TauCeti.shorten C s) e.toEquiv = C := by
  subst hs
  let e₀ : Fin l ≃o ↥(Set.univ : Set (Fin l)) :=
    { toFun := fun j ↦ ⟨j, Set.mem_univ j⟩
      invFun := fun x ↦ x.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  have he_val : ∀ j : Fin l, (e j).1 = j := fun j ↦
    congrArg (fun f : Fin l ≃o ↥(Set.univ : Set (Fin l)) ↦ (f j).1) (orderIso_fin_eq e e₀)
  ext y
  rw [TauCeti.mem_reindex]
  constructor
  · rintro ⟨z, hz, hzy⟩
    rw [TauCeti.mem_shorten] at hz
    rcases hz with ⟨x, hxC, _, hxz⟩
    convert hxC using 1
    ext j
    have h1 : x (e j).1 = z (e j) := hxz (e j)
    have h2 : z (e j) = y j := hzy j
    rw [he_val j] at h1
    exact (h1.trans h2).symm
  · intro hyC
    refine ⟨fun x ↦ y x.1, ?_, fun j ↦ by simp [he_val j]⟩
    rw [TauCeti.mem_shorten]
    exact ⟨y, hyC, fun _ hj ↦ absurd (Set.mem_univ _) hj, fun _ ↦ rfl⟩

private lemma reindex_shorten_set_eq {α : Type*} (C : TauCeti.LinearCode (ZMod 2) α)
    {s₁ s₂ : Set α} (hs : s₁ = s₂) :
    TauCeti.shorten C s₁ =
      TauCeti.reindex (TauCeti.shorten C s₂)
        { toFun := fun x ↦ ⟨x.1, hs ▸ x.2⟩
          invFun := fun x ↦ ⟨x.1, hs.symm ▸ x.2⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl } := by
  ext x
  simp only [TauCeti.mem_reindex, TauCeti.mem_shorten]
  constructor
  · rintro ⟨w, hwC, hw0, hwx⟩
    refine ⟨fun y ↦ x ⟨y.1, hs.symm ▸ y.2⟩,
      ⟨w, hwC, fun y hy ↦ hw0 y (fun h ↦ hy (hs ▸ h)), fun y ↦ hwx ⟨y.1, hs.symm ▸ y.2⟩⟩,
      fun _ ↦ rfl⟩
  · rintro ⟨z, ⟨w, hwC, hw0, hwz⟩, hxz⟩
    refine ⟨w, hwC, fun y hy ↦ hw0 y (fun h ↦ hy (hs.symm ▸ h)), fun y ↦ ?_⟩
    rw [← hxz ⟨y.1, hs ▸ y.2⟩]
    exact hwz ⟨y.1, hs ▸ y.2⟩

/-- Multi-step kernel code formula (`shortening.tex` lines 88–90): for any duplicate-free list
`cols` with coordinate set `P = cols.toFinset`,
$\mathcal{C}_{K^{(t)}}^{(i)} = s_{\mathcal{P}}(\mathcal{C}_K^{(A^{(t)}_i)})$ for all $i$. -/
theorem kernelCode_shortenByList {l : ℕ} {K : Matrix (Fin l) (Fin l) (ZMod 2)} (hK : IsUnit K)
    (cols : List (Fin l)) (hlen : cols.length ≤ l) (hnodup : cols.Nodup) (i : ℕ) :
    kernelCode (shortenByList K cols hlen) i =
      TauCeti.reindex
        (TauCeti.shorten (kernelCode K (rowNatOfList K cols hlen i))
          ((cols.toFinset : Set (Fin l))ᶜ))
        ((finOrderIso (by rw [List.toFinset_card_of_nodup hnodup])).toEquiv.trans
          (colSetComplEquiv cols.toFinset)) := by
  obtain ⟨t, ht⟩ : ∃ t, cols.length = t := ⟨cols.length, rfl⟩
  induction t generalizing l cols with
  | zero =>
    have hnil : cols = [] := List.eq_nil_of_length_eq_zero ht
    subst hnil
    by_cases hi : i < l
    · have hrow' : rowNatOfList K [] (Nat.zero_le l) i = i := by
        simp [rowNatOfList, retainedRowEmbOfList, runMultiShorten, hi]
      have hset_nil : ((([] : List (Fin l)).toFinset : Set (Fin l))ᶜ) = Set.univ := by simp
      simp only [shortenByList, runMultiShorten, hrow']
      exact (shorten_univ_reindex (kernelCode K i) hset_nil
        ((finOrderIso (by simp)).trans (colSetComplOrderIso ([] : List (Fin l)).toFinset))).symm
    · have hrow' : rowNatOfList K [] (Nat.zero_le l) i = l := by
        simp [rowNatOfList, hi]
      simp only [shortenByList, runMultiShorten, hrow', kernelCode_of_le K (Nat.le_of_not_lt hi),
        kernelCode_of_le K le_rfl, TauCeti.shorten_bot, TauCeti.reindex_bot]
  | succ t ih =>
    cases cols with
    | nil => simp at ht
    | cons c rest =>
      by_cases hi : i < l - (c :: rest).length
      · rw [List.nodup_cons] at hnodup
        rcases hnodup with ⟨hc_not, hrest_nodup⟩
        let n := l - 1
        have hn_eq : n + 1 = l := by omega
        let e₀ : Fin (n + 1) ≃o Fin l := finOrderIso hn_eq
        let K₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) := K.submatrix e₀ e₀
        let j₀ : Fin (n + 1) := e₀.symm c
        let a₀ : Fin (n + 1) := lastNonzeroRowInCol K₀ j₀
        let K₁ : Matrix (Fin n) (Fin n) (ZMod 2) := shortenSingleCoordinate K₀ j₀
        have hK₀ : IsUnit K₀ := by
          have hdet : IsUnit (K.submatrix e₀.toEquiv e₀.toEquiv).det := by
            rw [Matrix.det_submatrix_equiv_self]
            exact (Matrix.isUnit_iff_isUnit_det _).mp hK
          exact (Matrix.isUnit_iff_isUnit_det _).mpr hdet
        have hK₁ : IsUnit K₁ := isUnit_shortenSingleCoordinate hK₀ j₀
        let rest' : List (Fin n) := pullBackRest c rest
        have hrest_len : rest'.length = rest.length := pullBackRest_length c rest hlen
        have hrest_le : rest'.length ≤ n := pullBackRest_le c rest hlen
        have hrest_t : rest'.length = t := by
          have hlen_t : rest.length = t := Nat.succ.inj ht
          omega
        have hrest'_nodup : rest'.Nodup := pullBackRest_nodup hc_not hrest_nodup
        have hdim : l - (c :: rest).length = n - rest'.length := by
          change l - (rest.length + 1) = n - rest'.length
          omega
        let e_dim : Fin (l - (c :: rest).length) ≃o Fin (n - rest'.length) := finOrderIso hdim
        have hstep_kernel :
            kernelCode (shortenByList K (c :: rest) hlen) i =
              TauCeti.reindex (kernelCode (shortenByList K₁ rest' hrest_le) i) e_dim.toEquiv := by
          rw [shortenByList_cons]
          exact reindex_submatrix_finOrderIso hdim _ i
        have ih' := ih hK₁ rest' hrest_le hrest'_nodup hrest_t
        have hi' : i < n - rest'.length := by omega
        let r₁ : Fin n := retainedRowEmbOfList K₁ rest' hrest_le ⟨i, hi'⟩
        have hrow₁ : rowNatOfList K₁ rest' hrest_le i = r₁.1 := dite_eq_left hi'
        let r : Fin l := retainedRowEmbOfList K (c :: rest) hlen ⟨i, hi⟩
        have hrow_full : rowNatOfList K (c :: rest) hlen i = r.1 := dite_eq_left hi
        have hr_eq : r = e₀ (a₀.succAbove r₁) := by
          dsimp only [r]
          rw [retainedRowEmbOfList_cons]
          rfl
        have hsingle :
            kernelCode K₁ r₁.1 =
              TauCeti.reindex (TauCeti.shortenAt (kernelCode K₀ r.1) j₀) (colComplEquiv j₀) := by
          rw [hr_eq]
          change kernelCode K₁ r₁.1 =
            TauCeti.reindex (TauCeti.shortenAt (kernelCode K₀ (a₀.succAbove r₁).1) j₀)
              (colComplEquiv j₀)
          rcases lt_or_ge r₁.1 a₀.1 with hlt | hge
          · have hval : (a₀.succAbove r₁).1 = r₁.1 := by
              rw [Fin.succAbove_of_castSucc_lt a₀ r₁ (Fin.lt_def.mpr hlt), Fin.val_castSucc]
            rw [hval]
            exact shortened_kernel_codes_before hK₀ j₀ hlt.le
          · have hval : (a₀.succAbove r₁).1 = r₁.1 + 1 := by
              rw [Fin.succAbove_of_le_castSucc a₀ r₁ (Fin.le_def.mpr hge), Fin.val_succ]
            rw [hval]
            exact shortened_kernel_codes_from hK₀ j₀ hge
        have hK₀_code : kernelCode K₀ r.1 = TauCeti.reindex (kernelCode K r.1) e₀.toEquiv :=
          reindex_submatrix_finOrderIso hn_eq K r.1
        rw [hstep_kernel, ih', hrow₁, hrow_full, hsingle, hK₀_code]
        let e_rec : Fin (n - rest'.length) ≃ ↥((rest'.toFinset : Set (Fin n))ᶜ) :=
          (finOrderIso (by rw [List.toFinset_card_of_nodup hrest'_nodup])).toEquiv.trans
            (colSetComplEquiv rest'.toFinset)
        let s_rec : Set (Fin n) := (rest'.toFinset : Set (Fin n))ᶜ
        have hs_pre : (rest'.toFinset : Set (Fin n))ᶜ =
            (colComplEquiv j₀) ⁻¹' ((colComplEquiv j₀) '' s_rec) :=
          (Equiv.preimage_image (colComplEquiv j₀) s_rec).symm
        conv_lhs =>
          arg 1
          arg 1
          rw [TauCeti.shortenAt_def, reindex_shorten_set_eq _ hs_pre]
        rw [TauCeti.reindex_reindex]
        conv_lhs =>
          arg 1
          arg 1
          rw [TauCeti.shorten_reindex]
        rw [TauCeti.reindex_reindex, TauCeti.reindex_reindex]
        let T : Set (Fin (n + 1)) :=
          {x | ∃ hx : x ∈ ({j₀}ᶜ : Set (Fin (n + 1))),
            (⟨x, hx⟩ : ↥({j₀}ᶜ : Set (Fin (n + 1)))) ∈ (colComplEquiv j₀) '' s_rec}
        have hsh2 :
            TauCeti.shorten (TauCeti.shorten (TauCeti.reindex (kernelCode K r.1) e₀.toEquiv)
              ({j₀}ᶜ : Set (Fin (n + 1)))) ((colComplEquiv j₀) '' s_rec) =
            TauCeti.reindex (TauCeti.shorten (TauCeti.reindex (kernelCode K r.1) e₀.toEquiv) T)
              (Equiv.subtypeSubtypeEquivSubtypeExists
                (· ∈ ({j₀}ᶜ : Set (Fin (n + 1))))
                (· ∈ (colComplEquiv j₀) '' s_rec)) := by
          have hss := TauCeti.shorten_shorten (TauCeti.reindex (kernelCode K r.1) e₀.toEquiv)
            ({j₀}ᶜ : Set (Fin (n + 1))) ((colComplEquiv j₀) '' s_rec)
          rw [← hss, TauCeti.reindex_reindex, Equiv.self_trans_symm, TauCeti.reindex_refl]
        rw [hsh2, TauCeti.reindex_reindex]
        have hT_pre : T = e₀.toEquiv ⁻¹' (((c :: rest).toFinset : Set (Fin l))ᶜ) := by
          ext x
          simp only [T, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_image,
            s_rec, Finset.mem_coe, List.mem_toFinset, Set.mem_preimage, OrderIso.coe_toEquiv,
            List.mem_cons, not_or]
          constructor
          · rintro ⟨hxj, k, hk_not, hk_eq⟩
            have hkx : j₀.succAbove k = x := congrArg Subtype.val hk_eq
            refine ⟨fun hxc ↦ hxj (e₀.injective (by simpa [j₀] using hxc)), fun hx_rest ↦ ?_⟩
            apply hk_not
            have hn : 0 < n := by omega
            rw [mem_pullBackRest_iff (show 0 < l - 1 from hn)]
            refine ⟨e₀ x, hx_rest, ?_⟩
            rw [e₀.symm_apply_apply]
            exact Fin.succAbove_right_injective
              ((succAbove_pullBackCol hxj hn).trans hkx.symm)
          · rintro ⟨hxc, hx_rest⟩
            have hxj : x ≠ j₀ := fun h ↦ hxc (by simpa [j₀] using congrArg e₀ h)
            obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hxj
            refine ⟨hxj, k, fun hk_mem ↦ hx_rest ?_, Subtype.ext hk⟩
            have hn : 0 < n := by omega
            rw [mem_pullBackRest_iff (show 0 < l - 1 from hn)] at hk_mem
            rcases hk_mem with ⟨y, hy_mem, hy_eq⟩
            have hyj : e₀.symm y ≠ j₀ := fun h ↦ hc_not (e₀.symm.injective h ▸ hy_mem)
            have hxy : e₀ x = y := by
              apply e₀.symm.injective
              rw [e₀.symm_apply_apply, ← hk, ← hy_eq, succAbove_pullBackCol hyj hn]
            exact hxy ▸ hy_mem
        rw [reindex_shorten_set_eq _ hT_pre, TauCeti.reindex_reindex,
          TauCeti.shorten_reindex, TauCeti.reindex_reindex]
        congr 1
        let e_lhs_eq :
            Fin (l - (c :: rest).length) ≃ ↥(((c :: rest).toFinset : Set (Fin l))ᶜ) :=
          e_dim.toEquiv.trans
            (e_rec.trans
              (((colComplEquiv j₀).subtypeEquiv fun x ↦
                ⟨fun hx ↦ Set.mem_image_of_mem _ hx,
                  fun ⟨y, hy, hyx⟩ ↦ (colComplEquiv j₀).injective hyx ▸ hy⟩).trans
              ((Equiv.subtypeSubtypeEquivSubtypeExists
                (· ∈ ({j₀}ᶜ : Set (Fin (n + 1))))
                (· ∈ (colComplEquiv j₀) '' s_rec)).trans
                (e₀.toEquiv.subtypeEquiv fun x ↦ iff_of_eq (congrArg (x ∈ ·) hT_pre)))))
        let e_lhs_ord :
            Fin (l - (c :: rest).length) ≃o ↥(((c :: rest).toFinset : Set (Fin l))ᶜ) :=
          { toEquiv := e_lhs_eq
            map_rel_iff' := by
              intro a b
              have hstep_strict :
                  StrictMono (fun u : Fin (l - (c :: rest).length) ↦ (e_lhs_eq u : Fin l)) := by
                intro u v huv
                have huv' : e_dim u < e_dim v := e_dim.strictMono huv
                have hrec_lt : (e_rec (e_dim u) : Fin n) < (e_rec (e_dim v) : Fin n) := by
                  have hord :
                      ((finOrderIso (by rw [List.toFinset_card_of_nodup hrest'_nodup])).trans
                        (colSetComplOrderIso rest'.toFinset)) (e_dim u) <
                      ((finOrderIso (by rw [List.toFinset_card_of_nodup hrest'_nodup])).trans
                        (colSetComplOrderIso rest'.toFinset)) (e_dim v) :=
                    OrderIso.strictMono _ huv'
                  exact hord
                have hsucc_lt : j₀.succAbove (e_rec (e_dim u) : Fin n) <
                    j₀.succAbove (e_rec (e_dim v) : Fin n) :=
                  j₀.succAboveOrderEmb.strictMono hrec_lt
                exact e₀.strictMono hsucc_lt
              exact hstep_strict.le_iff_le }
        let e_rhs_ord :
            Fin (l - (c :: rest).length) ≃o ↥(((c :: rest).toFinset : Set (Fin l))ᶜ) :=
          (finOrderIso (by
            rw [List.toFinset_card_of_nodup (List.nodup_cons.mpr ⟨hc_not, hrest_nodup⟩)])).trans
            (colSetComplOrderIso (c :: rest).toFinset)
        have heq_ord : e_lhs_ord = e_rhs_ord := orderIso_fin_eq e_lhs_ord e_rhs_ord
        exact congrArg RelIso.toEquiv heq_ord
      · have hrow_full : rowNatOfList K (c :: rest) hlen i = l := dite_eq_right hi
        rw [kernelCode_of_le _ (by omega), hrow_full, kernelCode_of_le _ le_rfl,
          TauCeti.shorten_bot, TauCeti.reindex_bot]

private lemma exists_row_lift_shortenByList {l : ℕ}
    {K : Matrix (Fin l) (Fin l) (ZMod 2)} (hK : IsUnit K)
    (cols : List (Fin l)) (hlen : cols.length ≤ l) (k : Fin (l - cols.length)) :
    ∃ w : Fin l → ZMod 2,
      w - K.row (retainedRowEmbOfList K cols hlen k) ∈
        kernelCode K ((retainedRowEmbOfList K cols hlen k).1 + 1) ∧
      (∀ j ∈ cols.toFinset, w j = 0) := by
  obtain ⟨t, ht⟩ : ∃ t, cols.length = t := ⟨cols.length, rfl⟩
  induction t generalizing l cols with
  | zero =>
    have hnil : cols = [] := List.eq_nil_of_length_eq_zero ht
    subst hnil
    exact ⟨K.row k, by simp [retainedRowEmbOfList_nil], by simp⟩
  | succ t ih =>
    cases cols with
    | nil => simp at ht
    | cons c rest =>
      let n := l - 1
      have hn_eq : n + 1 = l := by omega
      let e₀ : Fin (n + 1) ≃o Fin l := finOrderIso hn_eq
      let K₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) := K.submatrix e₀ e₀
      let j₀ : Fin (n + 1) := e₀.symm c
      let a₀ : Fin (n + 1) := lastNonzeroRowInCol K₀ j₀
      let K₁ : Matrix (Fin n) (Fin n) (ZMod 2) := shortenSingleCoordinate K₀ j₀
      have hK₀ : IsUnit K₀ := by
        have hdet : IsUnit (K.submatrix e₀.toEquiv e₀.toEquiv).det := by
          rw [Matrix.det_submatrix_equiv_self]
          exact (Matrix.isUnit_iff_isUnit_det _).mp hK
        exact (Matrix.isUnit_iff_isUnit_det _).mpr hdet
      have hK₁ : IsUnit K₁ := isUnit_shortenSingleCoordinate hK₀ j₀
      let rest' : List (Fin n) := pullBackRest c rest
      have hrest_len : rest'.length = rest.length := pullBackRest_length c rest hlen
      have hrest_le : rest'.length ≤ n := pullBackRest_le c rest hlen
      have hrest_t : rest'.length = t := by have hlen_t : rest.length = t := Nat.succ.inj ht; omega
      have hdim : l - (c :: rest).length = n - rest'.length := by
        change l - (rest.length + 1) = n - rest'.length; omega
      let e_dim : Fin (l - (c :: rest).length) ≃o Fin (n - rest'.length) := finOrderIso hdim
      let k₁ : Fin (n - rest'.length) := e_dim k
      let r₁ : Fin n := retainedRowEmbOfList K₁ rest' hrest_le k₁
      let r : Fin l := retainedRowEmbOfList K (c :: rest) hlen k
      have hr_eq : r = e₀ (a₀.succAbove r₁) := by
        dsimp only [r]
        rw [retainedRowEmbOfList_cons]
        rfl
      obtain ⟨w₁, hw₁_code, hw₁_zero⟩ := ih hK₁ rest' hrest_le k₁ hrest_t
      let w₀ : Fin (n + 1) → ZMod 2 := fun x ↦
        if hx : x ∈ ({j₀}ᶜ : Set (Fin (n + 1))) then w₁ ((colComplEquiv j₀).symm ⟨x, hx⟩) else 0
      have hw₀_j₀ : w₀ j₀ = 0 := dite_eq_right (by simp)
      have hw₀_succ : ∀ d : Fin n, w₀ (j₀.succAbove d) = w₁ d := by
        intro d
        have hd_mem : j₀.succAbove d ∈ ({j₀}ᶜ : Set (Fin (n + 1))) := Fin.succAbove_ne j₀ d
        dsimp only [w₀]
        rw [dite_eq_left hd_mem]
        have hsub : (⟨j₀.succAbove d, hd_mem⟩ : ↥({j₀}ᶜ : Set (Fin (n + 1)))) =
            colComplEquiv j₀ d := Subtype.ext rfl
        rw [hsub, Equiv.symm_apply_apply]
      let w : Fin l → ZMod 2 := fun x ↦ w₀ (e₀.symm x)
      refine ⟨w, ?_, ?_⟩
      · have hdiff_K₀ : w₀ - (shortenSingleRowOp K₀ j₀).row (a₀.succAbove r₁) ∈
            kernelCode K₀ ((a₀.succAbove r₁).1 + 1) := by
          have hmem_re : (fun d : Fin n ↦ (w₀ - (shortenSingleRowOp K₀ j₀).row (a₀.succAbove r₁))
              (j₀.succAbove d)) ∈ kernelCode K₁ (r₁.1 + 1) := by
            have heq_row : (fun d : Fin n ↦
                (w₀ - (shortenSingleRowOp K₀ j₀).row (a₀.succAbove r₁)) (j₀.succAbove d)) =
                w₁ - K₁.row r₁ := by
              ext d
              simp only [Pi.sub_apply, hw₀_succ, Matrix.row_apply, K₁,
                shortenSingleCoordinate_apply, a₀]
            rwa [heq_row]
          have hcode_step : kernelCode K₁ (r₁.1 + 1) =
              TauCeti.reindex (TauCeti.shortenAt (kernelCode K₀ ((a₀.succAbove r₁).1 + 1)) j₀)
                (colComplEquiv j₀) := by
            rcases lt_or_ge r₁.1 a₀.1 with hlt | hge
            · have hval : (a₀.succAbove r₁).1 + 1 = r₁.1 + 1 := by
                rw [Fin.succAbove_of_castSucc_lt a₀ r₁ (Fin.lt_def.mpr hlt), Fin.val_castSucc]
              rw [hval]
              exact shortened_kernel_codes_before hK₀ j₀ (by omega)
            · have hval : (a₀.succAbove r₁).1 + 1 = r₁.1 + 2 := by
                rw [Fin.succAbove_of_le_castSucc a₀ r₁ (Fin.le_def.mpr hge), Fin.val_succ]
              rw [hval]
              exact shortened_kernel_codes_from hK₀ j₀ (by omega)
          rw [hcode_step, TauCeti.mem_reindex] at hmem_re
          obtain ⟨z, hz, hy⟩ := hmem_re
          rw [TauCeti.shortenAt_def, TauCeti.mem_shorten] at hz
          obtain ⟨u, huK, huj, huz⟩ := hz
          have heq_u : w₀ - (shortenSingleRowOp K₀ j₀).row (a₀.succAbove r₁) = u := by
            ext x
            by_cases hxj : x = j₀
            · subst hxj
              simp only [Pi.sub_apply, hw₀_j₀, huj j₀ (fun h ↦ h rfl), Matrix.row_apply,
                shortenSingleRowOp_apply_col_of_ne hK₀ j₀ (Fin.succAbove_ne a₀ r₁), sub_self]
            · obtain ⟨d, rfl⟩ := Fin.exists_succAbove_eq hxj
              exact (hy d).symm.trans (huz ⟨j₀.succAbove d, Fin.succAbove_ne j₀ d⟩).symm
          rwa [heq_u]
        have hop_diff :
            (shortenSingleRowOp K₀ j₀).row (a₀.succAbove r₁) - K₀.row (a₀.succAbove r₁) ∈
              kernelCode K₀ ((a₀.succAbove r₁).1 + 1) := by
          rw [row_shortenSingleRowOp]
          split_ifs with hcond
          · have hsub : K₀.row (a₀.succAbove r₁) + K₀.row a₀ - K₀.row (a₀.succAbove r₁) =
                K₀.row a₀ := add_sub_cancel_left _ _
            rw [hsub]
            exact row_mem_kernelCode K₀ (Nat.succ_le_of_lt (Fin.lt_def.mp hcond.1))
          · rw [sub_self]
            exact Submodule.zero_mem _
        have hK₀_mem : w₀ - K₀.row (a₀.succAbove r₁) ∈ kernelCode K₀ ((a₀.succAbove r₁).1 + 1) := by
          have hsum := Submodule.add_mem _ hdiff_K₀ hop_diff
          rwa [sub_add_sub_cancel] at hsum
        have hre := reindex_submatrix_finOrderIso hn_eq K (r.1 + 1)
        have hval_r : (a₀.succAbove r₁).1 + 1 = r.1 + 1 := by
          rw [hr_eq]
          rfl
        dsimp only [K₀, e₀] at hK₀_mem
        rw [hval_r, hre, TauCeti.mem_reindex] at hK₀_mem
        obtain ⟨z, hzK, hzeq⟩ := hK₀_mem
        have hw_z : w - K.row r = z := by
          ext x
          have h1 := hzeq (e₀.symm x)
          simp only [Pi.sub_apply, Matrix.row_apply, Matrix.submatrix_apply,
            OrderIso.coe_toEquiv] at h1
          rw [e₀.apply_symm_apply] at h1
          have hr_val : e₀ (a₀.succAbove r₁) = r := hr_eq.symm
          rw [hr_val] at h1
          exact h1.symm
        rwa [hw_z]
      · intro j hj
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hj
        rcases hj with rfl | hj_rest
        · exact hw₀_j₀
        · by_cases hjc : j = c
          · subst hjc; exact hw₀_j₀
          · have hne : e₀.symm j ≠ j₀ := fun h ↦ hjc (e₀.symm.injective h)
            have hn : 0 < n := by omega
            have hmem' : pullBackCol j₀ (e₀.symm j) hn ∈ rest'.toFinset := by
              rw [List.mem_toFinset, mem_pullBackRest_iff (show 0 < l - 1 from hn)]
              exact ⟨j, hj_rest, by dsimp only [j₀, e₀]⟩
            have hpull := succAbove_pullBackCol hne hn
            dsimp only [w]
            rw [← hpull, hw₀_succ]
            exact hw₁_zero _ hmem'

/-- The set of retained row indices `Set.range (retainedRowEmbOfList K cols hlen)` is
uniquely determined by `K` and `P = cols.toFinset` via the dimension jumps of
`TauCeti.shorten (kernelCode K φ) ((P : Set (Fin l))ᶜ)`. -/
theorem mem_range_retainedRowEmbOfList_iff {l : ℕ}
    {K : Matrix (Fin l) (Fin l) (ZMod 2)} (hK : IsUnit K)
    (cols : List (Fin l)) (hlen : cols.length ≤ l) (hnodup : cols.Nodup) (r : Fin l) :
    r ∈ Set.range (retainedRowEmbOfList K cols hlen) ↔
      Module.finrank (ZMod 2)
          (TauCeti.shorten (kernelCode K (r.1 + 1)) ((cols.toFinset : Set (Fin l))ᶜ)) <
        Module.finrank (ZMod 2)
          (TauCeti.shorten (kernelCode K r.1) ((cols.toFinset : Set (Fin l))ᶜ)) := by
  let P := cols.toFinset
  let m := l - cols.length
  have hm_def : m = l - cols.length := rfl
  let A := retainedRowEmbOfList K cols hlen
  let f : ℕ → ℕ := fun φ ↦
    Module.finrank (ZMod 2) (TauCeti.shorten (kernelCode K φ) ((P : Set (Fin l))ᶜ))
  have hf_at : ∀ (k : ℕ) (hk : k < m), f (A ⟨k, hk⟩).1 = m - k := by
    intro k hk
    have hkcode := kernelCode_shortenByList hK cols hlen hnodup k
    have hrow : rowNatOfList K cols hlen k = (A ⟨k, hk⟩).1 := dite_eq_left hk
    rw [hrow] at hkcode
    have hdim := congrArg
      (fun C : TauCeti.LinearCode (ZMod 2) (Fin (l - cols.length)) ↦ Module.finrank (ZMod 2) C)
      hkcode
    rw [finrank_kernelCode_of_isUnit (isUnit_shortenByList hK cols hlen) k,
      TauCeti.finrank_reindex] at hdim
    exact hdim.symm
  have hf_zero : f 0 = m := by
    dsimp only [f]
    rw [kernelCode_zero_of_isUnit hK, TauCeti.shorten_top, finrank_top,
      Module.finrank_fintype_fun_eq_card]
    let e_compl : ↥((P : Set (Fin l))ᶜ) ≃ (Pᶜ : Finset (Fin l)) :=
      { toFun := fun x ↦ ⟨x.1, Finset.mem_compl.mpr x.2⟩
        invFun := fun x ↦ ⟨x.1, Finset.mem_compl.mp x.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    rw [Fintype.card_congr e_compl, Fintype.card_coe, Finset.card_compl, Fintype.card_fin,
      List.toFinset_card_of_nodup hnodup]
  have hf_end : f l = 0 := by
    dsimp only [f]
    rw [kernelCode_of_le K le_rfl, TauCeti.shorten_bot]
    simp
  have hf_anti : Antitone f := by
    intro φ₁ φ₂ hφ
    exact Submodule.finrank_mono (TauCeti.shorten_mono (kernelCode_antitone K hφ) _)
  have hf_drop : ∀ (k : ℕ) (hk : k < m), f ((A ⟨k, hk⟩).1 + 1) < f (A ⟨k, hk⟩).1 := by
    intro k hk
    let rk : Fin l := A ⟨k, hk⟩
    obtain ⟨w, hw_diff, hw_zero⟩ := exists_row_lift_shortenByList hK cols hlen ⟨k, hk⟩
    have hw_mem : w ∈ kernelCode K rk.1 := by
      have h1 := Submodule.add_mem (kernelCode K rk.1)
        (kernelCode_antitone K (Nat.le_succ rk.1) hw_diff)
        (row_mem_kernelCode K (le_rfl : rk.1 ≤ rk.1))
      rwa [sub_add_cancel] at h1
    let wP : ↥((P : Set (Fin l))ᶜ) → ZMod 2 := fun x ↦ w x.1
    have hwP_mem : wP ∈ TauCeti.shorten (kernelCode K rk.1) ((P : Set (Fin l))ᶜ) :=
      TauCeti.mem_shorten.mpr ⟨w, hw_mem, fun j hj ↦ hw_zero j (by simpa [P] using hj),
        fun _ ↦ rfl⟩
    have hwP_not : wP ∉ TauCeti.shorten (kernelCode K (rk.1 + 1)) ((P : Set (Fin l))ᶜ) := by
      intro hmem1
      obtain ⟨w', hw'K, hw'0, hw'eq⟩ := TauCeti.mem_shorten.mp hmem1
      have hww' : w = w' := funext fun j ↦ by
        by_cases hjP : j ∈ P
        · rw [hw_zero j hjP, hw'0 j (by simpa [P] using hjP)]
        · exact (hw'eq ⟨j, by simpa [P] using hjP⟩).symm
      have hrow_mem : K.row rk ∈ kernelCode K (rk.1 + 1) := by
        have hsub := Submodule.sub_mem _ (hww' ▸ hw'K) hw_diff
        rwa [sub_sub_cancel] at hsub
      have hle := partialDist_le K rk hrow_mem
      rw [hammingDist_self] at hle
      have h1 := one_le_partialDist_of_isUnit hK rk
      omega
    have hlt_sub : TauCeti.shorten (kernelCode K (rk.1 + 1)) ((P : Set (Fin l))ᶜ) <
        TauCeti.shorten (kernelCode K rk.1) ((P : Set (Fin l))ᶜ) :=
      lt_of_le_of_ne (TauCeti.shorten_mono (kernelCode_antitone K (Nat.le_succ _)) _)
        (fun h ↦ hwP_not (h ▸ hwP_mem))
    exact Submodule.finrank_strictMono hlt_sub
  have hbetween : ∀ (k : ℕ) (hk : k < m) (φ : ℕ),
      (A ⟨k, hk⟩).1 + 1 ≤ φ → φ ≤ (if hk1 : k + 1 < m then (A ⟨k + 1, hk1⟩).1 else l) →
      f φ = m - (k + 1) := by
    intro k hk φ hlo hhi
    have htop : f ((A ⟨k, hk⟩).1 + 1) ≤ m - (k + 1) := by
      have hlt := hf_drop k hk
      rw [hf_at k hk] at hlt
      omega
    have hbot : m - (k + 1) ≤ f (if hk1 : k + 1 < m then (A ⟨k + 1, hk1⟩).1 else l) := by
      split_ifs with hk1
      · rw [hf_at (k + 1) hk1]
      · rw [hf_end]
        omega
    exact le_antisymm ((hf_anti hlo).trans htop) (hbot.trans (hf_anti hhi))
  change r ∈ Set.range A ↔ f (r.1 + 1) < f r.1
  constructor
  · rintro ⟨⟨k, hk⟩, rfl⟩
    rw [hf_at k hk]
    have hnext : f ((A ⟨k, hk⟩).1 + 1) = m - (k + 1) := by
      refine hbetween k hk ((A ⟨k, hk⟩).1 + 1) le_rfl ?_
      split_ifs with hk1
      · exact Nat.succ_le_of_lt (A.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self k)))
      · exact (A ⟨k, hk⟩).2
    rw [hnext]
    omega
  · intro hdrop
    by_contra hnot
    rcases eq_or_ne m 0 with hm0 | hmpos
    · have hfl : f 0 = f l := by rw [hf_zero, hf_end, hm0]
      have h1 : f r.1 ≤ f (r.1 + 1) := by
        calc f r.1 ≤ f 0 := hf_anti (Nat.zero_le r.1)
          _ = f l := hfl
          _ ≤ f (r.1 + 1) := hf_anti (Nat.succ_le_of_lt r.2)
      omega
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hmpos
      rcases lt_or_ge r.1 (A ⟨0, hm_pos⟩).1 with hlt0 | hge0
      · have h1 : f r.1 ≤ m := by rw [← hf_zero]; exact hf_anti (Nat.zero_le r.1)
        have h2 : m ≤ f (r.1 + 1) := by
          have h0 := hf_at 0 hm_pos
          rw [Nat.sub_zero] at h0
          rw [← h0]
          exact hf_anti (Nat.succ_le_of_lt hlt0)
        omega
      · let S := Finset.univ.filter (fun j : Fin m ↦ (A j).1 ≤ r.1)
        have hS : S.Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge0⟩⟩
        let j := S.max' hS
        have hj_mem := Finset.max'_mem S hS
        rw [Finset.mem_filter] at hj_mem
        have hj_ne : (A j).1 ≠ r.1 := fun h ↦ hnot ⟨j, Fin.ext h⟩
        have hj_lt : (A j).1 + 1 ≤ r.1 := Nat.succ_le_of_lt (lt_of_le_of_ne hj_mem.2 hj_ne)
        have hj_hi : r.1 + 1 ≤ (if hj1 : j.1 + 1 < m then (A ⟨j.1 + 1, hj1⟩).1 else l) := by
          split_ifs with hj1
          · by_contra! hlt_next
            have hmem1 : (⟨j.1 + 1, hj1⟩ : Fin m) ∈ S :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ hlt_next⟩
            have hle := Finset.le_max' S ⟨j.1 + 1, hj1⟩ hmem1
            have hle_nat : j.1 + 1 ≤ j.1 := Fin.le_def.mp hle
            have hsucc : j.1 < j.1 + 1 := Nat.lt_succ_self j.1
            omega
          · exact Nat.succ_le_of_lt r.2
        have heq1 := hbetween j.1 j.2 r.1 hj_lt ((Nat.le_succ r.1).trans hj_hi)
        have heq2 := hbetween j.1 j.2 (r.1 + 1) (hj_lt.trans (Nat.le_succ _)) hj_hi
        omega

/-- **Permutation invariance of `retainedRowEmbOfList`**: if `cols₁` and `cols₂` are
duplicate-free lists with the same coordinate set (`cols₁.toFinset = cols₂.toFinset`),
their retained-row order embeddings coincide. -/
theorem retainedRowEmbOfList_eq_of_toFinset_eq {l : ℕ}
    {K : Matrix (Fin l) (Fin l) (ZMod 2)} (hK : IsUnit K)
    {cols₁ cols₂ : List (Fin l)} (hlen₁ : cols₁.length ≤ l) (hlen₂ : cols₂.length ≤ l)
    (hnodup₁ : cols₁.Nodup) (hnodup₂ : cols₂.Nodup)
    (hset : cols₁.toFinset = cols₂.toFinset) :
    (retainedRowEmbOfList K cols₁ hlen₁ : Fin (l - cols₁.length) → Fin l) =
      (retainedRowEmbOfList K cols₂ hlen₂) ∘
        (finOrderIso (by
          rw [← List.toFinset_card_of_nodup hnodup₁,
            ← List.toFinset_card_of_nodup hnodup₂, hset])) := by
  have hlen_eq : l - cols₁.length = l - cols₂.length := by
    rw [← List.toFinset_card_of_nodup hnodup₁, ← List.toFinset_card_of_nodup hnodup₂, hset]
  let g : Fin (l - cols₁.length) → Fin l :=
    (retainedRowEmbOfList K cols₂ hlen₂) ∘ (finOrderIso hlen_eq)
  have hg_strict : StrictMono g :=
    (retainedRowEmbOfList K cols₂ hlen₂).strictMono.comp (finOrderIso hlen_eq).strictMono
  have hrange : Set.range (retainedRowEmbOfList K cols₁ hlen₁) = Set.range g := by
    ext r
    rw [mem_range_retainedRowEmbOfList_iff hK cols₁ hlen₁ hnodup₁ r]
    have hg_rng : Set.range g = Set.range (retainedRowEmbOfList K cols₂ hlen₂) := by
      simp only [g, Set.range_comp, (finOrderIso hlen_eq).surjective.range_eq, Set.image_univ]
    rw [hg_rng, mem_range_retainedRowEmbOfList_iff hK cols₂ hlen₂ hnodup₂ r, hset]
  exact strictMono_fin_eq_of_range_eq
    (retainedRowEmbOfList K cols₁ hlen₁).strictMono hg_strict hrange

lemma reindex_shorten_compl_congr {l m₁ m₂ : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin l))
    (P₁ P₂ : Finset (Fin l)) (hP : P₁ = P₂)
    (h₁ : m₁ = l - P₁.card) (h₂ : m₂ = l - P₂.card) (h₁₂ : m₁ = m₂) :
    TauCeti.reindex (TauCeti.shorten C ((P₁ : Set (Fin l))ᶜ))
        ((finOrderIso h₁).toEquiv.trans (colSetComplEquiv P₁)) =
      TauCeti.reindex (TauCeti.shorten C ((P₂ : Set (Fin l))ᶜ))
        ((finOrderIso h₁₂).toEquiv.trans
          ((finOrderIso h₂).toEquiv.trans (colSetComplEquiv P₂))) := by
  subst hP
  congr 1

/-- **Theorem 1 (`\label{thPermutation}`, kernel-code permutation invariance)**: for any
invertible kernel $K$ and any two duplicate-free column sequences `cols₁`, `cols₂` with
`cols₁.Perm cols₂`, the shortened kernels $K^{(t)}_1$ and $K^{(t)}_2$ have identical kernel
codes $\mathcal{C}_{K^{(t)}_1}^{(i)} = \mathcal{C}_{K^{(t)}_2}^{(i)}$ for all $i$. -/
theorem kernelCode_shortenByList_perm_invariant {l : ℕ}
    {K : Matrix (Fin l) (Fin l) (ZMod 2)} (hK : IsUnit K)
    {cols₁ cols₂ : List (Fin l)} (hlen₁ : cols₁.length ≤ l) (hlen₂ : cols₂.length ≤ l)
    (hnodup₁ : cols₁.Nodup) (hperm : cols₁.Perm cols₂) (i : ℕ) :
    kernelCode (shortenByList K cols₁ hlen₁) i =
      TauCeti.reindex (kernelCode (shortenByList K cols₂ hlen₂) i)
        (finOrderIso (by rw [hperm.length_eq])).toEquiv := by
  have hnodup₂ : cols₂.Nodup := hperm.nodup_iff.mp hnodup₁
  have hset : cols₁.toFinset = cols₂.toFinset := Finset.ext fun x ↦ by simp [hperm.mem_iff]
  have hrow_eq : rowNatOfList K cols₁ hlen₁ i = rowNatOfList K cols₂ hlen₂ i := by
    have hlen_eq : l - cols₁.length = l - cols₂.length := by rw [hperm.length_eq]
    by_cases hi : i < l - cols₁.length
    · have hi₂ : i < l - cols₂.length := hlen_eq ▸ hi
      rw [rowNatOfList, dite_eq_left hi, rowNatOfList, dite_eq_left hi₂]
      have hfun := congrFun
        (retainedRowEmbOfList_eq_of_toFinset_eq hK hlen₁ hlen₂ hnodup₁ hnodup₂ hset) ⟨i, hi⟩
      exact congrArg Fin.val hfun
    · have hi₂ : ¬ i < l - cols₂.length := fun h ↦ hi (hlen_eq.symm ▸ h)
      rw [rowNatOfList, dite_eq_right hi, rowNatOfList, dite_eq_right hi₂]
  rw [kernelCode_shortenByList hK cols₁ hlen₁ hnodup₁ i,
    kernelCode_shortenByList hK cols₂ hlen₂ hnodup₂ i,
    TauCeti.reindex_reindex, hrow_eq]
  exact reindex_shorten_compl_congr _ cols₁.toFinset cols₂.toFinset hset
    (by rw [List.toFinset_card_of_nodup hnodup₁])
    (by rw [List.toFinset_card_of_nodup hnodup₂])
    (by rw [hperm.length_eq])

/-- **Theorem 1 (`\label{thPermutation}`, partial-distance permutation invariance)**:
permutation-equivalent shortening sequences produce identical partial distance profiles. -/
theorem partialDist_shortenByList_perm_invariant {l : ℕ}
    {K : Matrix (Fin l) (Fin l) (ZMod 2)} (hK : IsUnit K)
    {cols₁ cols₂ : List (Fin l)} (hlen₁ : cols₁.length ≤ l) (hlen₂ : cols₂.length ≤ l)
    (hnodup₁ : cols₁.Nodup) (hperm : cols₁.Perm cols₂) (k : Fin (l - cols₁.length)) :
    partialDist (shortenByList K cols₁ hlen₁) k =
      partialDist (shortenByList K cols₂ hlen₂)
        (finOrderIso (by rw [hperm.length_eq]) k) := by
  have hunit₁ := isUnit_shortenByList hK cols₁ hlen₁
  have hunit₂ := isUnit_shortenByList hK cols₂ hlen₂
  rw [partialDist_eq_sInf_hammingNorm_diff hunit₁ k,
    partialDist_eq_sInf_hammingNorm_diff hunit₂ (finOrderIso (by rw [hperm.length_eq]) k)]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq]
  have hc0 := kernelCode_shortenByList_perm_invariant hK hlen₁ hlen₂ hnodup₁ hperm k.1
  have hc1 := kernelCode_shortenByList_perm_invariant hK hlen₁ hlen₂ hnodup₁ hperm (k.1 + 1)
  constructor
  · rintro ⟨x, hx0, hx1, rfl⟩
    rw [hc0, TauCeti.mem_reindex] at hx0
    obtain ⟨y, hy0, hxy⟩ := hx0
    refine ⟨y, hy0, ?_, ?_⟩
    · intro hy1
      apply hx1
      rw [hc1, TauCeti.mem_reindex]
      exact ⟨y, hy1, hxy⟩
    · have hx_eq : x = fun j ↦ y ((finOrderIso (by rw [hperm.length_eq])).toEquiv j) :=
        funext fun j ↦ (hxy j).symm
      rw [hx_eq, hammingNorm_comp_equiv]
  · rintro ⟨y, hy0, hy1, rfl⟩
    refine ⟨fun j ↦ y ((finOrderIso (by rw [hperm.length_eq])).toEquiv j), ?_, ?_, ?_⟩
    · rw [hc0, TauCeti.mem_reindex]
      exact ⟨y, hy0, fun _ ↦ rfl⟩
    · intro hx1
      rw [hc1, TauCeti.mem_reindex] at hx1
      obtain ⟨z, hz1, hzy⟩ := hx1
      have hyz : y = z := funext fun j ↦ by
        have h1 := hzy ((finOrderIso (by rw [hperm.length_eq])).toEquiv.symm j)
        rw [(finOrderIso (by rw [hperm.length_eq])).toEquiv.apply_symm_apply] at h1
        exact h1.symm
      exact hy1 (hyz ▸ hz1)
    · exact hammingNorm_comp_equiv _ y

/-- **Theorem 1 (`\label{thPermutation}`, error-exponent permutation invariance)**:
shortening $K$ along any two permutations of the same duplicate-free column list yields the
exact same error exponent $E(K^{(t)}_1) = E(K^{(t)}_2)$. -/
theorem kernelErrorExponent_shortenByList_perm_invariant {l : ℕ}
    {K : Matrix (Fin l) (Fin l) (ZMod 2)} (hK : IsUnit K)
    {cols₁ cols₂ : List (Fin l)} (hlen₁ : cols₁.length ≤ l) (hlen₂ : cols₂.length ≤ l)
    (hnodup₁ : cols₁.Nodup) (hperm : cols₁.Perm cols₂) :
    kernelErrorExponent (shortenByList K cols₁ hlen₁) =
      kernelErrorExponent (shortenByList K cols₂ hlen₂) := by
  simp only [kernelErrorExponent_def, hperm.length_eq]
  congr 1
  let e := finOrderIso (by rw [hperm.length_eq] : l - cols₁.length = l - cols₂.length)
  refine Finset.sum_bij (fun k _ ↦ e k) ?_ ?_ ?_ ?_
  · intro k _; exact Finset.mem_univ _
  · intro k₁ _ k₂ _ h; exact e.injective h
  · intro k _; exact ⟨e.symm k, Finset.mem_univ _, e.apply_symm_apply k⟩
  · intro k _
    rw [partialDist_shortenByList_perm_invariant hK hlen₁ hlen₂ hnodup₁ hperm k]

end Theorem1

end Papers.arxiv_2110_07351

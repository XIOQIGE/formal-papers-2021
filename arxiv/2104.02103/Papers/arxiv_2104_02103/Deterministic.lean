module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghazaleh Parvini, David Fernández-Baca,
   "Exact Algorithms for No-Rainbow Coloring and Phylogenetic Decisiveness", arXiv:2104.02103,
   https://arxiv.org/abs/2104.02103. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2104_02103.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Local Search for No-Rainbow Coloring

This module formalizes Section 3 of Parvini and Fernández-Baca, *"Exact Algorithms for No-Rainbow
Coloring and Phylogenetic Decisiveness"* (`arXiv:2104.02103`): Algorithm 1 (`DetNRC` and
`DetLocalSearch`), Lemmas 1–3 (`lem:initial`, `lem:freeze1`, `lem:localSearchAndFreeze`), and
Theorem 1 (`main.tex:277–279`), tracking running time explicitly in `Cslib.Algorithms.Lean.TimeM`.

## Main definitions

- `nodeWork`, `tryColors`: per-node cost model (`H.edges.card + 1`) and short-circuiting `TimeM`
  branch search.
- `detLocalSearchWith`, `detNRCWith`, `detNRC`: faithful Lean 4 formalizations of `DetLocalSearch`
  and `DetNRC` (`main.tex:183–225`) parameterized by an arbitrary valid edge selector.
- `detNRCWorstCaseTime`: worst-case running time of `detNRC` over all `r`-uniform hypergraphs on
  `Fin n`.

## Main results

- `exists_initialCandidatePair_hammingDist_le`, `exists_initialCandidatePair_hammingDist_le_real`:
  Lemma 1 (`lem:initial`, `main.tex:237–239`).
- `exists_noRainbowColoring_of_card_inter_ne`: Lemma 2 (`lem:freeze1`, `main.tex:247–250`).
- `detLocalSearchWith_sound`, `detLocalSearchWith_ret_iff_isWithinNoRainbow`,
  `detLocalSearchWith_time_le`: sharp repaired Lemma 3 (`lem:localSearchAndFreeze`,
  `main.tex:262–265`) under the `ConstOutside` invariant preserved by `DetNRC`, together with
  compiled counterexamples to the unguarded literal statement (`exists_counterexample_*`).
- `detNRCWith_ret_iff_hasNoRainbowColoring`, `detNRC_ret_iff_hasNoRainbowColoring`,
  `isOStar_detNRCWorstCaseTime`, `isOStar_detNRCWorstCaseTime_three`,
  `isOStar_detNRCWorstCaseTime_four`: Theorem 1 (`main.tex:277–279`), including the `O*(1.59^n)`
  (`r = 3`) and `O*(2.28^n)` (`r = 4`) running-time bounds.
-/

public section

open Finset Filter Cslib.Algorithms.Lean
open scoped Asymptotics

namespace Papers.arxiv_2104_02103

section LemmasOneAndTwo

variable {r : ℕ} {V : Type*}

/-- **Lemma 1 (`lem:initial`, `main.tex:237–239`, natural-number form).** If an `r`-uniform
hypergraph `H` on a finite vertex set `V` admits a no-rainbow `r`-coloring `cStar` (`1 ≤ r`),
then there exists an initial candidate pair `(c, F)` agreeing with `cStar` on `F` such that
`hammingDist c cStar ≤ (r - 1) * Fintype.card V / r`. -/
theorem exists_initialCandidatePair_hammingDist_le [Fintype V]
    {H : TauCeti.UniformHypergraph r V} (hr : 1 ≤ r)
    {cStar : V → Fin r} (hStar : IsNoRainbowColoring H cStar) :
    ∃ (c : V → Fin r) (F : Finset V),
      IsInitialCandidatePair c F ∧ AgreeOn c cStar F ∧
        hammingDist c cStar ≤ (r - 1) * Fintype.card V / r := by
  classical
  have hsurj : Function.Surjective cStar := hStar.surjective
  choose v hv using hsurj
  have hv_inj : Function.Injective v := by
    intro i j hij
    have h1 := congrArg cStar hij
    rw [hv i, hv j] at h1
    exact h1
  let F : Finset V := Finset.univ.image v
  have hF_card : F.card = r := by
    rw [card_image_of_injective _ hv_inj, card_univ, Fintype.card_fin]
  have hsum : ∑ i : Fin r, (Finset.univ.filter (fun u : V ↦ cStar u = i)).card =
      Fintype.card V := by
    rw [← card_univ]
    symm
    exact Finset.card_eq_sum_card_fiberwise (f := cStar) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ mem_univ _)
  have hex : ∃ i₀ : Fin r,
      Fintype.card V ≤ r * (Finset.univ.filter (fun u : V ↦ cStar u = i₀)).card := by
    by_contra hno
    push Not at hno
    have hlt : ∑ i : Fin r, r * (Finset.univ.filter (fun u : V ↦ cStar u = i)).card <
        ∑ _i : Fin r, Fintype.card V := by
      refine Finset.sum_lt_sum_of_nonempty ?_ fun i _ ↦ hno i
      exact ⟨⟨0, by omega⟩, mem_univ _⟩
    rw [← Finset.mul_sum, hsum, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨i₀, hi₀⟩ := hex
  let c : V → Fin r := fun u ↦ if u ∈ F then cStar u else i₀
  refine ⟨c, F, ?_, ?_, ?_⟩
  · refine isInitialCandidatePair_iff.mpr ⟨isCandidatePair_iff.mpr fun i ↦
      ⟨v i, mem_image_of_mem v (mem_univ i), ?_⟩, hF_card,
      constOutside_iff.mpr ⟨i₀, fun u hu ↦ by simp only [c, hu, ↓reduceIte]⟩⟩
    have hvmem : v i ∈ F := mem_image_of_mem v (mem_univ i)
    simp only [c, hvmem, ↓reduceIte, hv i]
  · exact agreeOn_iff.mpr fun u hu ↦ by simp only [c, hu, ↓reduceIte]
  · have hdisj : Disjoint (Finset.univ.filter (fun u : V ↦ c u ≠ cStar u))
        (Finset.univ.filter (fun u : V ↦ cStar u = i₀)) := by
      rw [Finset.disjoint_filter]
      intro u _ hne heq
      apply hne
      by_cases hu : u ∈ F
      · simp only [c, hu, ↓reduceIte]
      · simp only [c, hu, ↓reduceIte, heq]
    have hadd_le : hammingDist c cStar +
        (Finset.univ.filter (fun u : V ↦ cStar u = i₀)).card ≤ Fintype.card V := by
      rw [hammingDist, ← card_union_of_disjoint hdisj]
      exact card_le_univ _
    have hmul : hammingDist c cStar * r ≤ (r - 1) * Fintype.card V := by
      have h1 : r * hammingDist c cStar +
          r * (Finset.univ.filter (fun u : V ↦ cStar u = i₀)).card ≤ r * Fintype.card V := by
        rw [← mul_add]
        exact Nat.mul_le_mul_left r hadd_le
      have h2 : r * Fintype.card V = (r - 1) * Fintype.card V + Fintype.card V := by
        cases r with
        | zero => omega
        | succ m =>
          simp only [Nat.add_sub_cancel]
          ring
      nlinarith
    exact (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr hmul

/-- **Lemma 1 (`lem:initial`, `main.tex:237–239`, real-valued form).** Under the hypotheses of
Lemma 1, `(hammingDist c cStar : ℝ) ≤ ((r - 1 : ℝ) * Fintype.card V) / r`. -/
theorem exists_initialCandidatePair_hammingDist_le_real [Fintype V]
    {H : TauCeti.UniformHypergraph r V} (hr : 1 ≤ r)
    {cStar : V → Fin r} (hStar : IsNoRainbowColoring H cStar) :
    ∃ (c : V → Fin r) (F : Finset V),
      IsInitialCandidatePair c F ∧ AgreeOn c cStar F ∧
        (hammingDist c cStar : ℝ) ≤ ((r - 1 : ℝ) * Fintype.card V) / r := by
  obtain ⟨c, F, hinit, hagree, hle⟩ := exists_initialCandidatePair_hammingDist_le hr hStar
  refine ⟨c, F, hinit, hagree, ?_⟩
  have hr_pos : (0 : ℝ) < r := by positivity
  rw [le_div_iff₀ hr_pos]
  have hnat : hammingDist c cStar * r ≤ (r - 1) * Fintype.card V :=
    (Nat.le_div_iff_mul_le (by omega : 0 < r)).mp hle
  have hcast : ((hammingDist c cStar * r : ℕ) : ℝ) ≤ (((r - 1) * Fintype.card V : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat
  push_cast [Nat.cast_sub hr] at hcast
  linarith

/-- Color-symmetry-reduced form of Lemma 1: if `H` admits a no-rainbow `r`-coloring, then some pair
`(c, F) ∈ canonInitialCandidatePairs V r` agrees on `F` with a (color-permuted) no-rainbow
coloring within Hamming distance `(r - 1) * Fintype.card V / r`. -/
theorem exists_mem_canonInitialCandidatePairs_of_hasNoRainbowColoring [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph r V} (hr : 1 ≤ r) (hH : HasNoRainbowColoring H) :
    ∃ p ∈ canonInitialCandidatePairs V r, ∃ cStar : V → Fin r,
      IsNoRainbowColoring H cStar ∧ AgreeOn p.1 cStar p.2 ∧
        hammingDist p.1 cStar ≤ (r - 1) * Fintype.card V / r := by
  classical
  obtain ⟨c₀, hc₀⟩ := hasNoRainbowColoring_iff.mp hH
  obtain ⟨c, F, hinit, hagree, hle⟩ := exists_initialCandidatePair_hammingDist_le hr hc₀
  have hF : F.card = r := hinit.card_eq
  let eF : F ≃ Fin r := Fintype.equivFinOfCardEq (by simp [hF])
  have hinj : Function.Injective (fun x : F ↦ c x.1) := fun x y hxy ↦
    Subtype.ext (hinit.injOn x.2 y.2 hxy)
  have hsurj : Function.Surjective (fun x : F ↦ c x.1) := fun j ↦
    let ⟨v, hv, hcv⟩ := isCandidatePair_iff.mp hinit.isCandidatePair j; ⟨⟨v, hv⟩, hcv⟩
  let eC : F ≃ Fin r := Equiv.ofBijective (fun x : F ↦ c x.1) ⟨hinj, hsurj⟩
  let σ : Equiv.Perm (Fin r) := eC.symm.trans eF
  obtain ⟨i₀, hi₀⟩ := constOutside_iff.mp hinit.constOutside
  have hc_perm : σ ∘ c = extendByConst F eF (σ i₀) := by
    ext v
    by_cases hv : v ∈ F
    · simp only [Function.comp_apply, extendByConst_of_mem hv, σ, Equiv.trans_apply]
      have hsymm : eC.symm (c v) = ⟨v, hv⟩ := by
        apply eC.injective
        rw [Equiv.apply_symm_apply]
        rfl
      rw [hsymm]
    · simp only [Function.comp_apply, extendByConst_of_notMem hv, hi₀ v hv]
  have hmem : (extendByConst F eF (σ i₀), F) ∈ canonInitialCandidatePairs V r :=
    mem_canonInitialCandidatePairs_of_extend hF (σ i₀)
  refine ⟨(extendByConst F eF (σ i₀), F), hmem, σ ∘ c₀,
    (isNoRainbowColoring_comp_perm σ c₀).mpr hc₀, ?_, ?_⟩
  · refine agreeOn_iff.mpr fun v hv ↦ ?_
    rw [← hc_perm]
    simp only [Function.comp_apply, hagree.apply hv]
  · rw [← hc_perm]
    have hhd : hammingDist (σ ∘ c) (σ ∘ c₀) = hammingDist c c₀ := by
      simp only [hammingDist, Function.comp_apply]
      congr 1
      ext v
      simp [σ.injective.eq_iff]
    rw [hhd]
    exact hle

/-- **Lemma 2 (`lem:freeze1`, `main.tex:247–250`).** Suppose `(c, F)` is a candidate pair for an
`r`-uniform hypergraph `H` (`1 ≤ r`) such that no rainbow edge `e` satisfies `e ⊆ F`. If
`(e ∩ F).card ≠ r - 1` for every edge `e ∈ H.edges`, then `H` admits a no-rainbow `r`-coloring
that agrees with `c` on `F`. -/
theorem exists_noRainbowColoring_of_card_inter_ne [DecidableEq V]
    {H : TauCeti.UniformHypergraph r V} (hr : 1 ≤ r) {c : V → Fin r} {F : Finset V}
    (hcand : IsCandidatePair c F)
    (hnoF : ¬ InducesRainbowEdgeIn H c F)
    (hne : ∀ e ∈ H.edges, (e ∩ F).card ≠ r - 1) :
    ∃ cStar : V → Fin r, IsNoRainbowColoring H cStar ∧ AgreeOn c cStar F := by
  let cStar : V → Fin r := fun v ↦ if v ∈ F then c v else ⟨0, by omega⟩
  have hagree : AgreeOn c cStar F := agreeOn_iff.mpr fun v hv ↦ by simp [cStar, hv]
  have hcandStar : IsCandidatePair cStar F := hcand.of_agreeOn hagree
  have hconst : ConstOutside cStar F :=
    constOutside_iff.mpr ⟨⟨0, by omega⟩, fun v hv ↦ by simp [cStar, hv]⟩
  refine ⟨cStar, isNoRainbowColoring_iff.mpr ⟨hcandStar.surjective, ?_⟩, hagree⟩
  intro hrb_ind
  obtain ⟨e, he, hrb⟩ := inducesRainbowEdge_iff.mp hrb_ind
  have hecard : e.card = r := H.edge_card e he
  have hle : (e ∩ F).card ≤ r := (card_le_card inter_subset_left).trans_eq hecard
  have hner : (e ∩ F).card ≠ r - 1 := hne e he
  by_cases hEq : (e ∩ F).card = r
  · have hsub : e ⊆ F := by
      have h1 : e ∩ F = e := eq_of_subset_of_card_le inter_subset_left (by omega)
      exact h1 ▸ inter_subset_right
    have hrbc : IsRainbowEdge c e := (isRainbowEdge_congr (hagree.mono hsub)).mpr hrb
    exact hnoF (inducesRainbowEdgeIn_iff.mpr ⟨e, he, hrbc, hsub⟩)
  · exact not_isRainbowEdge_of_constOutside_of_card_inter_le (by omega) hconst hecard (by omega) hrb

end LemmasOneAndTwo

section AlgorithmOne

variable {r : ℕ} {V : Type*}

/-- Per-node work charged by `detLocalSearchWith`: inspecting all hyperedges of `H` plus one unit
for the recursive call itself. -/
def nodeWork (H : TauCeti.UniformHypergraph r V) : ℕ :=
  H.edges.card + 1

/-- Characterization of `nodeWork`. -/
theorem nodeWork_eq (H : TauCeti.UniformHypergraph r V) :
    nodeWork H = H.edges.card + 1 := by
  rfl

/-- Short-circuiting search over a list of branches in `TimeM ℕ Bool`, returning the first `true`
result and summing the times of evaluated branches. -/
def tryColors {α : Type*} (f : α → TimeM ℕ Bool) : List α → TimeM ℕ Bool
  | [] => ⟨false, 0⟩
  | a :: as =>
    let r₁ := f a
    if r₁.ret then r₁
    else
      let r₂ := tryColors f as
      ⟨r₂.ret, r₁.time + r₂.time⟩

/-- `tryColors f l` returns `true` iff some element of `l` returns `true`. -/
theorem tryColors_ret_eq_true_iff {α : Type*} (f : α → TimeM ℕ Bool) (l : List α) :
    (tryColors f l).ret = true ↔ ∃ a ∈ l, (f a).ret = true := by
  induction l with
  | nil => simp [tryColors]
  | cons a as ih =>
    simp only [tryColors]
    by_cases h : (f a).ret = true
    · simp [h]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons, exists_eq_or_imp,
        false_or]

/-- Worst-case time bound for `tryColors`: at most `l.length * M` when each branch costs `≤ M`. -/
theorem tryColors_time_le {α : Type*} (f : α → TimeM ℕ Bool) (l : List α) {M : ℕ}
    (hM : ∀ a ∈ l, (f a).time ≤ M) :
    (tryColors f l).time ≤ l.length * M := by
  induction l with
  | nil => simp [tryColors]
  | cons a as ih =>
    simp only [tryColors, List.length_cons, Nat.add_mul, one_mul]
    have ha : (f a).time ≤ M := hM a (List.mem_cons_self ..)
    have has : (tryColors f as).time ≤ as.length * M :=
      ih fun b hb ↦ hM b (List.mem_cons_of_mem a hb)
    by_cases h : (f a).ret = true
    · simp only [h, ↓reduceIte]
      omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      omega

/-- Exact Lean 4 formalization of `DetLocalSearch(H, (c, F), g)` (`main.tex:199–222`), tracked in
`TimeM ℕ Bool` and parameterized by an arbitrary edge-selection oracle `sel`. -/
def detLocalSearchWith [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V)
    (sel : (V → Fin r) → Finset V → Option (Finset V))
    (c : V → Fin r) (F : Finset V) : ℕ → TimeM ℕ Bool
  | 0 =>
    let base : Bool :=
      if InducesRainbowEdge H c then false
      else if InducesRainbowEdgeIn H c F then false
      else if IsNoRainbowColoring H c then true
      else if ∀ e ∈ H.edges, (e ∩ F).card ≠ r - 1 then true
      else false
    ⟨base, nodeWork H⟩
  | g + 1 =>
    if InducesRainbowEdgeIn H c F then ⟨false, nodeWork H⟩
    else if IsNoRainbowColoring H c then ⟨true, nodeWork H⟩
    else if ∀ e ∈ H.edges, (e ∩ F).card ≠ r - 1 then ⟨true, nodeWork H⟩
    else
      match sel c F with
      | none => ⟨false, nodeWork H⟩
      | some e =>
        if h1 : (e \ F).card = 1 then
          let v := uniqueUnfrozen e F h1
          let branches := (List.finRange r).filter (fun j ↦ decide (j ≠ c v))
          let sub := tryColors
            (fun j ↦ detLocalSearchWith H sel (Function.update c v j) (insert v F) g) branches
          ⟨sub.ret, nodeWork H + sub.time⟩
        else ⟨false, nodeWork H⟩

/-- Exact Lean 4 formalization of `DetNRC(H)` (`main.tex:185–195`) with an arbitrary edge selector
`sel`, iterating over all initial candidate pairs with search radius `⌊(r - 1)n / r⌋`. -/
noncomputable def detNRCWith [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V)
    (sel : (V → Fin r) → Finset V → Option (Finset V)) : TimeM ℕ Bool :=
  let g := (r - 1) * Fintype.card V / r
  tryColors (fun p ↦ detLocalSearchWith H sel p.1 p.2 g) (initialCandidatePairs V r).toList

/-- Canonical specialization of `DetNRC(H)` using `defaultEdgeSelector H`. -/
noncomputable def detNRC [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) : TimeM ℕ Bool :=
  detNRCWith H (defaultEdgeSelector H)

/-- Length of `(List.finRange r).filter (fun j ↦ decide (j ≠ a))` equals `r - 1`. -/
private theorem length_finRange_filter_ne (a : Fin r) :
    ((List.finRange r).filter (fun j ↦ decide (j ≠ a))).length = r - 1 := by
  have hcard : (Finset.univ.erase a : Finset (Fin r)).card = r - 1 := by
    rw [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
  rw [← hcard]
  have hnodup : ((List.finRange r).filter (fun j ↦ decide (j ≠ a))).Nodup :=
    (List.nodup_finRange r).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext j
  simp

/-- **Unconditional soundness of `DetLocalSearch`**: for any candidate pair `(c, F)` (even without
`ConstOutside`), any valid selector `sel`, and any `g : ℕ`, if `detLocalSearchWith` returns `true`
then `H` admits a no-rainbow `r`-coloring agreeing with `c` on `F`. -/
theorem detLocalSearchWith_sound [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph r V} (hr : 1 ≤ r)
    {sel : (V → Fin r) → Finset V → Option (Finset V)}
    {c : V → Fin r} {F : Finset V} {g : ℕ}
    (hcand : IsCandidatePair c F)
    (hret : (detLocalSearchWith H sel c F g).ret = true) :
    ∃ cStar : V → Fin r, IsNoRainbowColoring H cStar ∧ AgreeOn c cStar F := by
  induction g generalizing c F with
  | zero =>
    simp only [detLocalSearchWith] at hret
    split_ifs at hret with hrb hrbF hnr hne
    · exact ⟨c, hnr, agreeOn_refl c F⟩
    · exact exists_noRainbowColoring_of_card_inter_ne hr hcand hrbF hne
  | succ g ih =>
    simp only [detLocalSearchWith] at hret
    split_ifs at hret with hrbF hnr hne
    · exact ⟨c, hnr, agreeOn_refl c F⟩
    · exact exists_noRainbowColoring_of_card_inter_ne hr hcand hrbF hne
    · cases hsel : sel c F with
      | none => simp [hsel] at hret
      | some e =>
        simp only [hsel] at hret
        split_ifs at hret with h1
        rw [tryColors_ret_eq_true_iff] at hret
        obtain ⟨j, -, hsub⟩ := hret
        set v := uniqueUnfrozen e F h1
        have hvF : v ∉ F := uniqueUnfrozen_notMem e F h1
        have hcand' : IsCandidatePair (Function.update c v j) (insert v F) :=
          hcand.update_insert hvF j
        obtain ⟨cStar, hStar, hagree'⟩ := ih hcand' hsub
        exact ⟨cStar, hStar, (agreeOn_update_of_notMem hvF j).trans
          (hagree'.mono (subset_insert v F))⟩

/-- **Lemma 3 (`lem:localSearchAndFreeze`, `main.tex:262–265`, sharp repaired correctness under
`ConstOutside`).** For any `r`-uniform hypergraph `H` (`1 ≤ r`), any valid edge selector `sel`,
any candidate pair `(c, F)` that is constant outside `F`, and any `g : ℕ`,
`detLocalSearchWith H sel c F g` returns `true` if and only if `(c, F)` is within Hamming distance
`g` of a no-rainbow `r`-coloring of `H`. -/
theorem detLocalSearchWith_ret_iff_isWithinNoRainbow [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph r V} (hr : 1 ≤ r)
    {sel : (V → Fin r) → Finset V → Option (Finset V)} (hsel : IsValidEdgeSelector H sel)
    {c : V → Fin r} {F : Finset V} {g : ℕ}
    (hcand : IsCandidatePair c F) (hconst : ConstOutside c F) :
    (detLocalSearchWith H sel c F g).ret = true ↔ IsWithinNoRainbow H c F g := by
  induction g generalizing c F with
  | zero =>
    rw [isWithinNoRainbow_iff]
    simp only [detLocalSearchWith]
    constructor
    · intro hret
      split_ifs at hret with hrb hrbF hnr hne
      · exact ⟨c, hnr, agreeOn_refl c F, by simp⟩
      · exact absurd (hcand.isNoRainbowColoring_iff.mpr hrb) hnr
    · rintro ⟨cStar, hStar, hagree, hdist⟩
      have heq : c = cStar := hammingDist_eq_zero.mp (Nat.le_zero.mp hdist)
      subst heq
      have hno : ¬ InducesRainbowEdge H c := hStar.not_inducesRainbowEdge
      have hnoF : ¬ InducesRainbowEdgeIn H c F := fun h ↦ hno h.inducesRainbowEdge
      simp [hno, hnoF, hStar]
  | succ g ih =>
    rw [isWithinNoRainbow_iff]
    constructor
    · intro hret
      simp only [detLocalSearchWith] at hret
      split_ifs at hret with hrbF hnr hne
      · exact ⟨c, hnr, agreeOn_refl c F, by simp⟩
      · exfalso
        have hrb : InducesRainbowEdge H c := by
          by_contra h
          exact hnr (hcand.isNoRainbowColoring_iff.mpr h)
        obtain ⟨e, he, -, hinter⟩ :=
          exists_rainbow_card_inter_eq_sub_one_of_constOutside hconst hrb hrbF
        exact hne e he hinter
      · cases hopt : sel c F with
        | none => simp [hopt] at hret
        | some e =>
          simp only [hopt] at hret
          split_ifs at hret with h1
          rw [tryColors_ret_eq_true_iff] at hret
          obtain ⟨j, -, hsub⟩ := hret
          set v := uniqueUnfrozen e F h1
          have hvF : v ∉ F := uniqueUnfrozen_notMem e F h1
          have hcand' : IsCandidatePair (Function.update c v j) (insert v F) :=
            hcand.update_insert hvF j
          have hconst' : ConstOutside (Function.update c v j) (insert v F) :=
            hconst.update_insert v j
          obtain ⟨cStar, hStar, hagree', hdist'⟩ :=
            isWithinNoRainbow_iff.mp ((ih hcand' hconst').mp hsub)
          refine ⟨cStar, hStar,
            (agreeOn_update_of_notMem hvF j).trans (hagree'.mono (subset_insert v F)), ?_⟩
          have hstep : hammingDist c (Function.update c v j) ≤ 1 := by
            rw [hammingDist]
            refine (card_le_card (s := Finset.univ.filter (fun u ↦ c u ≠ Function.update c v j u))
              (t := {v}) ?_).trans (by simp)
            intro u hu
            rw [mem_filter] at hu
            rw [mem_singleton]
            by_contra huv
            exact hu.2 (by simp [Function.update_of_ne huv])
          calc hammingDist c cStar
              ≤ hammingDist c (Function.update c v j) +
                  hammingDist (Function.update c v j) cStar := hammingDist_triangle ..
            _ ≤ 1 + g := Nat.add_le_add hstep hdist'
            _ = g + 1 := Nat.add_comm 1 g
    · rintro ⟨cStar, hStar, hagree, hdist⟩
      simp only [detLocalSearchWith]
      have hnoF : ¬ InducesRainbowEdgeIn H c F := by
        intro hrbF
        obtain ⟨e, he, hrb, hsub⟩ := inducesRainbowEdgeIn_iff.mp hrbF
        exact hStar.not_inducesRainbowEdge
          (inducesRainbowEdge_iff.mpr ⟨e, he, (isRainbowEdge_congr (hagree.mono hsub)).mp hrb⟩)
      simp only [hnoF, ↓reduceIte]
      by_cases hnr : IsNoRainbowColoring H c
      · simp [hnr]
      · simp only [hnr, ↓reduceIte]
        have hrb : InducesRainbowEdge H c := by
          by_contra hno
          exact hnr (hcand.isNoRainbowColoring_iff.mpr hno)
        obtain ⟨e₀, he₀, hrb₀, hinter₀⟩ :=
          exists_rainbow_card_inter_eq_sub_one_of_constOutside hconst hrb hnoF
        have hnot_all : ¬ ∀ e ∈ H.edges, (e ∩ F).card ≠ r - 1 :=
          fun hall ↦ hall e₀ he₀ hinter₀
        simp only [hnot_all, ↓reduceIte]
        cases hopt : sel c F with
        | none =>
          exact absurd hinter₀ (hsel.none_spec hopt he₀ hrb₀)
        | some e =>
          obtain ⟨he, hrbe, hinter⟩ := hsel.some_spec hopt
          have h1 : (e \ F).card = 1 :=
            card_sdiff_eq_one_of_card_inter_eq_sub_one hr (H.edge_card e he) hinter
          simp only [h1, ↓reduceDIte]
          rw [tryColors_ret_eq_true_iff]
          set v := uniqueUnfrozen e F h1
          have hvF : v ∉ F := uniqueUnfrozen_notMem e F h1
          have hcv_ne : cStar v ≠ c v := by
            intro heq
            have hagree_e : AgreeOn c cStar e := by
              refine agreeOn_iff.mpr fun u hu ↦ ?_
              by_cases huv : u = v
              · rw [huv, heq]
              · exact hagree.apply (mem_of_mem_edge_of_ne_uniqueUnfrozen h1 hu huv)
            exact hStar.not_inducesRainbowEdge
              (inducesRainbowEdge_iff.mpr ⟨e, he, (isRainbowEdge_congr hagree_e).mp hrbe⟩)
          refine ⟨cStar v, ?_, ?_⟩
          · simp [List.mem_finRange, hcv_ne]
          · apply (ih (hcand.update_insert hvF (cStar v)) (hconst.update_insert v (cStar v))).mpr
            refine isWithinNoRainbow_iff.mpr ⟨cStar, hStar, ?_, ?_⟩
            · refine agreeOn_iff.mpr fun u hu ↦ ?_
              rw [mem_insert] at hu
              rcases hu with rfl | huF
              · simp
              · rw [Function.update_of_ne (fun (h : u = v) ↦ hvF (h ▸ huF))]
                exact hagree.apply huF
            · have hdec : hammingDist (Function.update c v (cStar v)) cStar + 1 =
                  hammingDist c cStar := by
                have hset : Finset.univ.filter (fun u ↦ c u ≠ cStar u) =
                    insert v (Finset.univ.filter
                      (fun u ↦ Function.update c v (cStar v) u ≠ cStar u)) := by
                  ext u
                  simp only [mem_filter, mem_univ, true_and, mem_insert]
                  by_cases huv : u = v
                  · subst huv
                    simp [Ne.symm hcv_ne]
                  · simp [huv]
                have hv_not : v ∉ Finset.univ.filter
                    (fun u ↦ Function.update c v (cStar v) u ≠ cStar u) := by
                  simp
                simp only [hammingDist, hset, card_insert_of_notMem hv_not]
              omega

/-- **Lemma 3 running-time bound (`main.tex:263, 273`, geometric-series form).**
`detLocalSearchWith H sel c F g` uses at most `nodeWork H * ∑ k ∈ range (g + 1), (r - 1) ^ k`
time steps. -/
theorem detLocalSearchWith_time_le_sum [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V)
    (sel : (V → Fin r) → Finset V → Option (Finset V))
    (c : V → Fin r) (F : Finset V) (g : ℕ) :
    (detLocalSearchWith H sel c F g).time ≤
      nodeWork H * ∑ k ∈ Finset.range (g + 1), (r - 1) ^ k := by
  induction g generalizing c F with
  | zero =>
    simp [detLocalSearchWith]
  | succ g ih =>
    have hsum_step : ∑ k ∈ Finset.range (g + 2), (r - 1) ^ k =
        1 + (r - 1) * ∑ k ∈ Finset.range (g + 1), (r - 1) ^ k := by
      rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ']
    have h1_le : nodeWork H ≤ nodeWork H * ∑ k ∈ Finset.range (g + 2), (r - 1) ^ k := by
      rw [hsum_step, mul_add, mul_one]
      exact Nat.le_add_right _ _
    simp only [detLocalSearchWith]
    split_ifs
    · exact h1_le
    · exact h1_le
    · exact h1_le
    · cases hopt : sel c F with
      | none => exact h1_le
      | some e =>
        dsimp only
        split_ifs with h1
        · dsimp only
          set v := uniqueUnfrozen e F h1
          set branches := (List.finRange r).filter (fun j ↦ decide (j ≠ c v))
          have hlen : branches.length = r - 1 := length_finRange_filter_ne (c v)
          have hsub := tryColors_time_le
            (fun j ↦ detLocalSearchWith H sel (Function.update c v j) (insert v F) g)
            branches (M := nodeWork H * ∑ k ∈ Finset.range (g + 1), (r - 1) ^ k)
            (fun j _ ↦ ih (Function.update c v j) (insert v F))
          rw [hlen] at hsub
          calc nodeWork H + (tryColors _ branches).time
              ≤ nodeWork H + (r - 1) * (nodeWork H * ∑ k ∈ Finset.range (g + 1), (r - 1) ^ k) :=
                Nat.add_le_add_left hsub _
            _ = nodeWork H * (1 + (r - 1) * ∑ k ∈ Finset.range (g + 1), (r - 1) ^ k) := by ring
            _ = nodeWork H * ∑ k ∈ Finset.range (g + 2), (r - 1) ^ k := by rw [← hsum_step]
        · exact h1_le

/-- **Lemma 3 running-time bound (`main.tex:263`, closed form).** For `2 ≤ r`,
`(detLocalSearchWith H sel c F g).time ≤ (H.edges.card + 1) * (g + 1) * (r - 1) ^ g`. -/
theorem detLocalSearchWith_time_le [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (sel : (V → Fin r) → Finset V → Option (Finset V))
    (c : V → Fin r) (F : Finset V) (g : ℕ) :
    (detLocalSearchWith H sel c F g).time ≤ (H.edges.card + 1) * (g + 1) * (r - 1) ^ g := by
  have hle := detLocalSearchWith_time_le_sum H sel c F g
  have hsum : ∑ k ∈ Finset.range (g + 1), (r - 1) ^ k ≤ (g + 1) * (r - 1) ^ g := by
    calc ∑ k ∈ Finset.range (g + 1), (r - 1) ^ k
        ≤ ∑ _k ∈ Finset.range (g + 1), (r - 1) ^ g := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          exact Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      _ = (g + 1) * (r - 1) ^ g := by simp
  calc (detLocalSearchWith H sel c F g).time
      ≤ nodeWork H * ∑ k ∈ Finset.range (g + 1), (r - 1) ^ k := hle
    _ ≤ nodeWork H * ((g + 1) * (r - 1) ^ g) := Nat.mul_le_mul_left _ hsum
    _ = (H.edges.card + 1) * (g + 1) * (r - 1) ^ g := by simp [nodeWork, mul_assoc]

end AlgorithmOne

section TheoremOne

variable {r : ℕ} {V : Type*}

/-- **Theorem 1 (Correctness, `main.tex:277–279`).** For any `1 ≤ r`, finite vertex type `V`,
`r`-uniform hypergraph `H`, and valid edge selector `sel`, `detNRCWith H sel` returns `true`
if and only if `H` admits a no-rainbow `r`-coloring. -/
theorem detNRCWith_ret_iff_hasNoRainbowColoring [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph r V} (hr : 1 ≤ r)
    {sel : (V → Fin r) → Finset V → Option (Finset V)} (hsel : IsValidEdgeSelector H sel) :
    (detNRCWith H sel).ret = true ↔ HasNoRainbowColoring H := by
  unfold detNRCWith
  rw [tryColors_ret_eq_true_iff, hasNoRainbowColoring_iff]
  constructor
  · rintro ⟨⟨c, F⟩, hmem, hret⟩
    have hinit : IsInitialCandidatePair c F :=
      mem_initialCandidatePairs.mp (Finset.mem_toList.mp hmem)
    obtain ⟨cStar, hStar, -⟩ := detLocalSearchWith_sound hr hinit.isCandidatePair hret
    exact ⟨cStar, hStar⟩
  · rintro ⟨cStar, hStar⟩
    obtain ⟨c, F, hinit, hagree, hdist⟩ :=
      exists_initialCandidatePair_hammingDist_le hr hStar
    refine ⟨(c, F), Finset.mem_toList.mpr (mem_initialCandidatePairs.mpr hinit), ?_⟩
    exact (detLocalSearchWith_ret_iff_isWithinNoRainbow hr hsel hinit.isCandidatePair
      hinit.constOutside).mpr (isWithinNoRainbow_iff.mpr ⟨cStar, hStar, hagree, hdist⟩)

/-- **Theorem 1 (Correctness for canonical `detNRC`, `main.tex:277–279`).** -/
theorem detNRC_ret_iff_hasNoRainbowColoring [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (hr : 1 ≤ r) :
    (detNRC H).ret = true ↔ HasNoRainbowColoring H :=
  detNRCWith_ret_iff_hasNoRainbowColoring hr (isValidEdgeSelector_defaultEdgeSelector H)

/-- Explicit worst-case running-time bound for `detNRCWith H sel` when `2 ≤ r`:
at most `C(n, r) * (r! * r) * (C(n, r) + 1) * (n + 1) * (r - 1) ^ ((r - 1) * n / r)`. -/
theorem detNRCWith_time_le [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (sel : (V → Fin r) → Finset V → Option (Finset V)) :
    (detNRCWith H sel).time ≤
      ((Fintype.card V).choose r * (r.factorial * r)) *
        (((Fintype.card V).choose r + 1) * (Fintype.card V + 1) *
          (r - 1) ^ ((r - 1) * Fintype.card V / r)) := by
  unfold detNRCWith
  dsimp only
  set g := (r - 1) * Fintype.card V / r
  have hg_le : g ≤ Fintype.card V :=
    Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (by omega))
  have hedge : H.edges.card ≤ (Fintype.card V).choose r := H.card_edges_le
  have hbranch : ∀ p ∈ (initialCandidatePairs V r).toList,
      (detLocalSearchWith H sel p.1 p.2 g).time ≤
        ((Fintype.card V).choose r + 1) * (Fintype.card V + 1) * (r - 1) ^ g := fun p _ ↦
    (detLocalSearchWith_time_le H hr sel p.1 p.2 g).trans
      (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.add_le_add_right hedge 1) (Nat.add_le_add_right hg_le 1)))
  have hsub := tryColors_time_le (fun p ↦ detLocalSearchWith H sel p.1 p.2 g)
    (initialCandidatePairs V r).toList hbranch
  rw [Finset.length_toList] at hsub
  exact hsub.trans (Nat.mul_le_mul_right _ (card_initialCandidatePairs_le (by omega)))

/-- Worst-case running time of `detNRC` over all `r`-uniform hypergraphs on `Fin n`. -/
noncomputable def detNRCWorstCaseTime (r n : ℕ) : ℕ :=
  (Finset.univ : Finset (Finset (Finset (Fin n)))).sup fun E ↦
    if hE : ∀ e ∈ E, e.card = r then (detNRC (⟨E, hE⟩ : TauCeti.UniformHypergraph r (Fin n))).time
    else 0

/-- Every `r`-uniform hypergraph on `Fin n` has `(detNRC H).time ≤ detNRCWorstCaseTime r n`. -/
theorem detNRC_time_le_worstCase {n : ℕ} (H : TauCeti.UniformHypergraph r (Fin n)) :
    (detNRC H).time ≤ detNRCWorstCaseTime r n := by
  rcases H with ⟨E, hE⟩
  unfold detNRCWorstCaseTime
  have hmem : E ∈ (Finset.univ : Finset (Finset (Finset (Fin n)))) := mem_univ _
  have hsup := Finset.le_sup (f := fun E' ↦
    if hE' : ∀ e ∈ E', e.card = r then
      (detNRC (⟨E', hE'⟩ : TauCeti.UniformHypergraph r (Fin n))).time
    else 0) hmem
  split_ifs at hsup
  exact hsup

/-- Polynomial-times-exponential upper bound on `detNRCWorstCaseTime r n` for `2 ≤ r`. -/
theorem detNRCWorstCaseTime_le (hr : 2 ≤ r) (n : ℕ) :
    detNRCWorstCaseTime r n ≤
      (n.choose r * (r.factorial * r)) *
        ((n.choose r + 1) * (n + 1) * (r - 1) ^ ((r - 1) * n / r)) := by
  unfold detNRCWorstCaseTime
  refine Finset.sup_le fun E _ ↦ ?_
  split_ifs with hE
  · simp only [detNRC]
    simpa [Fintype.card_fin] using
      detNRCWith_time_le (⟨E, hE⟩ : TauCeti.UniformHypergraph r (Fin n)) hr _
  · exact Nat.zero_le _

/-- Real power comparison between the integer floor exponent `(r - 1) * n / r` and the real
exponent `(r - 1) * n / r`. -/
private theorem pow_div_le_rpow (hr : 2 ≤ r) (n : ℕ) :
    (((r - 1 : ℕ) ^ ((r - 1) * n / r) : ℕ) : ℝ) ≤
      ((r : ℝ) - 1) ^ (((r : ℝ) - 1) * (n : ℝ) / (r : ℝ)) := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
    linarith
  have hbase : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [Nat.cast_pow, hbase, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le hr1 ?_
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  rw [le_div_iff₀ hr_pos]
  have hmul : ((r - 1) * n / r) * r ≤ (r - 1) * n := Nat.div_mul_le_self _ _
  have hcast : ((((r - 1) * n / r) * r : ℕ) : ℝ) ≤ (((r - 1) * n : ℕ) : ℝ) :=
    Nat.cast_le.mpr hmul
  push_cast [Nat.cast_sub (by omega : 1 ≤ r)] at hcast
  linarith

/-- **Theorem 1 (Worst-case running time, `main.tex:278`).** For every `r ≥ 2`, the worst-case
running time of `DetNRC` is `O*((r - 1)^((r - 1)n/r))`. -/
theorem isOStar_detNRCWorstCaseTime (hr : 2 ≤ r) :
    IsOStar (fun n ↦ (detNRCWorstCaseTime r n : ℝ))
      (fun n ↦ ((r : ℝ) - 1) ^ (((r : ℝ) - 1) * (n : ℝ) / (r : ℝ))) := by
  rw [isOStar_iff]
  refine ⟨2 * r + 1, ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨(r.factorial * r : ℝ) * 4, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hchoose : (n.choose r : ℝ) ≤ (n : ℝ) ^ r := by
    exact_mod_cast Nat.choose_le_pow n r
  have hchoose1 : (n.choose r : ℝ) + 1 ≤ 2 * (n : ℝ) ^ r := by
    have hpow : (1 : ℝ) ≤ (n : ℝ) ^ r := one_le_pow₀ h1
    linarith
  have hn1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
  have hexp_nonneg : 0 ≤ ((r : ℝ) - 1) ^ (((r : ℝ) - 1) * (n : ℝ) / (r : ℝ)) := by
    have : (0 : ℝ) ≤ (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
      linarith
    exact Real.rpow_nonneg this _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) _) hexp_nonneg)]
  have hle_real : (detNRCWorstCaseTime r n : ℝ) ≤
      ((n.choose r : ℝ) * (r.factorial * r : ℝ)) *
        (((n.choose r : ℝ) + 1) * ((n : ℝ) + 1) *
          (((r - 1 : ℕ) ^ ((r - 1) * n / r) : ℕ) : ℝ)) := by
    exact_mod_cast detNRCWorstCaseTime_le hr n
  calc (detNRCWorstCaseTime r n : ℝ)
      ≤ ((n.choose r : ℝ) * (r.factorial * r : ℝ)) *
          (((n.choose r : ℝ) + 1) * ((n : ℝ) + 1) *
            (((r - 1 : ℕ) ^ ((r - 1) * n / r) : ℕ) : ℝ)) := hle_real
    _ ≤ ((n : ℝ) ^ r * (r.factorial * r : ℝ)) *
          ((2 * (n : ℝ) ^ r) * (2 * (n : ℝ)) *
            ((r : ℝ) - 1) ^ (((r : ℝ) - 1) * (n : ℝ) / (r : ℝ))) := by
        gcongr
        exact pow_div_le_rpow hr n
    _ = ((r.factorial * r : ℝ) * 4) *
          ((n : ℝ) ^ (2 * r + 1) * ((r : ℝ) - 1) ^ (((r : ℝ) - 1) * (n : ℝ) / (r : ℝ))) := by
        have hpow : (n : ℝ) ^ (2 * r + 1) = (n : ℝ) ^ r * (n : ℝ) ^ r * (n : ℝ) := by
          rw [pow_succ, two_mul, pow_add]
        rw [hpow]
        ring

/-- Monotonicity of `IsOStar` when `0 ≤ g n ≤ h n` for all `n`. -/
theorem IsOStar.mono {f g h : ℕ → ℝ} (hfg : IsOStar f g)
    (hnonneg : ∀ n, 0 ≤ g n) (hgh : ∀ n, g n ≤ h n) : IsOStar f h := by
  obtain ⟨d, hd⟩ := isOStar_iff.mp hfg
  refine isOStar_iff.mpr ⟨d, hd.trans ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.Eventually.of_forall fun n ↦ ?_⟩
  have hnd : 0 ≤ (n : ℝ) ^ d := pow_nonneg (Nat.cast_nonneg n) d
  rw [one_mul, Real.norm_of_nonneg (mul_nonneg hnd (hnonneg n)),
    Real.norm_of_nonneg (mul_nonneg hnd ((hnonneg n).trans (hgh n)))]
  exact mul_le_mul_of_nonneg_left (hgh n) hnd

/-- Exact numerical bound `2^(2/3) < 1.59` (`4 < 1.59^3 = 4.019679`). -/
theorem rpow_two_two_thirds_lt : (2 : ℝ) ^ ((2 : ℝ) / 3) < (1.59 : ℝ) := by
  have h3 : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) < (1.59 : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  by_contra hge
  push Not at hge
  have h3' : (1.59 : ℝ) ^ (3 : ℕ) ≤ ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) hge 3
  linarith

/-- Exact numerical bound `3^(3/4) < 2.28` (`27 < 2.28^4 = 27.02336256`). -/
theorem rpow_three_three_fourths_lt : (3 : ℝ) ^ ((3 : ℝ) / 4) < (2.28 : ℝ) := by
  have h4 : ((3 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) < (2.28 : ℝ) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  by_contra hge
  push Not at hge
  have h4' : (2.28 : ℝ) ^ (4 : ℕ) ≤ ((3 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) hge 4
  linarith

/-- **Theorem 1 (`r = 3` specialization, `main.tex:278–279`).** The worst-case running time of
`DetNRC` on `3`-uniform hypergraphs is `O*(1.59^n)`. -/
theorem isOStar_detNRCWorstCaseTime_three :
    IsOStar (fun n ↦ (detNRCWorstCaseTime 3 n : ℝ)) (fun n ↦ (1.59 : ℝ) ^ n) := by
  refine (isOStar_detNRCWorstCaseTime (r := 3) (by omega)).mono
    (fun n ↦ Real.rpow_nonneg (by norm_num) _) (fun n ↦ ?_)
  have hbase : (((3 : ℕ) : ℝ) - 1) ^ ((((3 : ℕ) : ℝ) - 1) * (n : ℝ) / ((3 : ℕ) : ℝ)) =
      ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ n := by
    rw [show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num, show ((3 : ℕ) : ℝ) = 3 by norm_num,
      show (2 : ℝ) * (n : ℝ) / 3 = ((2 : ℝ) / 3) * (n : ℝ) by ring,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  rw [hbase]
  exact pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) rpow_two_two_thirds_lt.le n

/-- **Theorem 1 (`r = 4` specialization, `main.tex:278–279`).** The worst-case running time of
`DetNRC` on `4`-uniform hypergraphs is `O*(2.28^n)`. -/
theorem isOStar_detNRCWorstCaseTime_four :
    IsOStar (fun n ↦ (detNRCWorstCaseTime 4 n : ℝ)) (fun n ↦ (2.28 : ℝ) ^ n) := by
  refine (isOStar_detNRCWorstCaseTime (r := 4) (by omega)).mono
    (fun n ↦ Real.rpow_nonneg (by norm_num) _) (fun n ↦ ?_)
  have hbase : (((4 : ℕ) : ℝ) - 1) ^ ((((4 : ℕ) : ℝ) - 1) * (n : ℝ) / ((4 : ℕ) : ℝ)) =
      ((3 : ℝ) ^ ((3 : ℝ) / 4)) ^ n := by
    rw [show ((4 : ℕ) : ℝ) - 1 = 3 by norm_num, show ((4 : ℕ) : ℝ) = 4 by norm_num,
      show (3 : ℝ) * (n : ℝ) / 4 = ((3 : ℝ) / 4) * (n : ℝ) by ring,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast]
  rw [hbase]
  exact pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) rpow_three_three_fourths_lt.le n

end TheoremOne

section SectionThreeCounterexamplesAndWitnesses

/-- **Formalization Note witness (line 234 prose count):** for `r = 3` and `n = 4`, the number of
initial candidate pairs is `C(4, 3) * 3! * 3 = 72`, rather than `C(4, 3) * 3 = 12` (the latter is
the color-symmetry-reduced count `canonInitialCandidatePairs`). -/
theorem card_initialCandidatePairs_fin4_three_ne :
    (initialCandidatePairs (Fin 4) 3).card = 72 ∧
      (initialCandidatePairs (Fin 4) 3).card ≠ (4 : ℕ).choose 3 * 3 := by
  have h : (initialCandidatePairs (Fin 4) 3).card = 72 := by
    rw [card_initialCandidatePairs_of_lt (by simp : 3 < Fintype.card (Fin 4))]
    decide
  have h2 : (4 : ℕ).choose 3 * 3 = 12 := by decide
  exact ⟨h, by omega⟩

/-- **Formalization Note witness (`main.tex:258`, literal "within `g`" definition):** on the
single-edge `3`-uniform hypergraph `({0, 1, 2}, {{0, 1, 2}})`, the literal line 258 predicate
`IsWithinNoRainbowLiteral` holds (since `|e ∩ F| = 3 ≠ 2`) even though `H` has no no-rainbow
coloring and `detLocalSearchWith` returns `false`. -/
theorem exists_counterexample_isWithinNoRainbowLiteral :
    ∃ (H : TauCeti.UniformHypergraph 3 (Fin 3)) (c : Fin 3 → Fin 3) (F : Finset (Fin 3)),
      IsCandidatePair c F ∧ IsWithinNoRainbowLiteral H c F 1 ∧
        ¬ HasNoRainbowColoring H ∧
        ∀ sel, IsValidEdgeSelector H sel → (detLocalSearchWith H sel c F 1).ret = false := by
  let H : TauCeti.UniformHypergraph 3 (Fin 3) :=
    ⟨{Finset.univ}, fun e he ↦ by
      rw [mem_singleton.mp he, card_univ, Fintype.card_fin]⟩
  refine ⟨H, id, Finset.univ, isCandidatePair_iff.mpr fun i ↦ ⟨i, mem_univ i, rfl⟩, ?_, ?_, ?_⟩
  · refine isWithinNoRainbowLiteral_iff.mpr
      ⟨id, Finset.univ, isCandidatePair_iff.mpr fun i ↦ ⟨i, mem_univ i, rfl⟩, Subset.rfl,
        agreeOn_refl _ _, by simp, Or.inr fun e he ↦ ?_⟩
    rw [mem_singleton.mp he]
    decide
  · intro hH
    obtain ⟨cStar, hStar⟩ := hasNoRainbowColoring_iff.mp hH
    exact hStar.not_inducesRainbowEdge
      (inducesRainbowEdge_iff.mpr ⟨Finset.univ, mem_singleton_self _,
        isRainbowEdge_iff.mpr fun i ↦ let ⟨v, hv⟩ := hStar.surjective i; ⟨v, mem_univ v, hv⟩⟩)
  · intro sel _
    have hrbF : InducesRainbowEdgeIn H id Finset.univ :=
      inducesRainbowEdgeIn_iff.mpr
        ⟨Finset.univ, mem_singleton_self _, isRainbowEdge_iff.mpr fun i ↦ ⟨i, mem_univ i, rfl⟩,
          Subset.rfl⟩
    simp [detLocalSearchWith, hrbF]

/-- **Formalization Note witness (Lemma 3 on general non-`ConstOutside` candidate pairs):**
without the `ConstOutside c F` invariant, `detLocalSearchWith` can fail to find a no-rainbow
coloring at Hamming distance `1 ≤ g` because every rainbow edge meets `F` in `≤ r - 2` vertices
while a non-rainbow edge meets `F` in `r - 1` vertices (causing Line 215 to find no rainbow edge
with `|e ∩ F| = r - 1`). -/
theorem exists_counterexample_detLocalSearch_nonConstOutside :
    ∃ (H : TauCeti.UniformHypergraph 3 (Fin 5)) (c : Fin 5 → Fin 3) (F : Finset (Fin 5)),
      IsCandidatePair c F ∧ IsWithinNoRainbow H c F 1 ∧
        ∀ sel, IsValidEdgeSelector H sel → (detLocalSearchWith H sel c F 1).ret = false := by
  let e₁ : Finset (Fin 5) := {0, 3, 4}
  let e₂ : Finset (Fin 5) := {0, 1, 3}
  let H : TauCeti.UniformHypergraph 3 (Fin 5) :=
    ⟨{e₁, e₂}, fun e he ↦ by
      rcases mem_insert.mp he with rfl | h
      · decide
      · rw [mem_singleton.mp h]; decide⟩
  let c : Fin 5 → Fin 3 := ![0, 1, 2, 1, 2]
  let cStar : Fin 5 → Fin 3 := ![0, 1, 2, 1, 1]
  let F : Finset (Fin 5) := {0, 1, 2}
  have hcand : IsCandidatePair c F := by decide
  have hStar : IsNoRainbowColoring H cStar := by
    refine isNoRainbowColoring_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩], ?_⟩
    intro hrb_ind
    obtain ⟨e, he, hrb⟩ := inducesRainbowEdge_iff.mp hrb_ind
    rcases mem_insert.mp he with rfl | h
    · obtain ⟨v, hv, hcv⟩ := isRainbowEdge_iff.mp hrb 2
      fin_cases v <;> simp [e₁, cStar] at hv hcv
    · rw [mem_singleton.mp h] at hrb
      obtain ⟨v, hv, hcv⟩ := isRainbowEdge_iff.mp hrb 2
      fin_cases v <;> simp [e₂, cStar] at hv hcv
  have hagree : AgreeOn c cStar F := by
    refine agreeOn_iff.mpr fun v hv ↦ ?_
    fin_cases v <;> simp [F, c, cStar] at hv ⊢
  have hdist : hammingDist c cStar ≤ 1 := by decide
  refine ⟨H, c, F, hcand, isWithinNoRainbow_iff.mpr ⟨cStar, hStar, hagree, hdist⟩, ?_⟩
  intro sel hsel
  have hrbF : ¬ InducesRainbowEdgeIn H c F := by
    intro hrbF
    obtain ⟨e, he, -, hsub⟩ := inducesRainbowEdgeIn_iff.mp hrbF
    rcases mem_insert.mp he with rfl | h
    · exact absurd (hsub (by decide : (3 : Fin 5) ∈ e₁)) (by decide)
    · rw [mem_singleton.mp h] at hsub
      exact absurd (hsub (by decide : (3 : Fin 5) ∈ e₂)) (by decide)
  have hnr : ¬ IsNoRainbowColoring H c := by
    intro hnr
    apply hnr.not_inducesRainbowEdge
    refine inducesRainbowEdge_iff.mpr ⟨e₁, mem_insert_self .., isRainbowEdge_iff.mpr fun i ↦ ?_⟩
    fin_cases i
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩
    · exact ⟨4, by decide, rfl⟩
  have hnot_all : ¬ ∀ e ∈ H.edges, (e ∩ F).card ≠ 2 := by
    intro hall
    exact hall e₂ (mem_insert_of_mem (mem_singleton_self _)) (by decide)
  have hnone : sel c F = none := by
    cases hopt : sel c F with
    | none => rfl
    | some e =>
      obtain ⟨he, hrbe, hinter⟩ := hsel.some_spec hopt
      rcases mem_insert.mp he with rfl | h
      · exact absurd hinter (by decide)
      · rw [mem_singleton.mp h] at hrbe
        obtain ⟨v, hv, hcv⟩ := isRainbowEdge_iff.mp hrbe 2
        fin_cases v <;> simp [e₂, c] at hv hcv
  simp [detLocalSearchWith, hrbF, hnr, hnot_all, hnone]

/-- **Formalization Note witness (`main.tex:205` vs `main.tex:211` ordering):** on a
non-`ConstOutside` candidate pair with `g = 1`, after one step to `g = 0` where `(c', F')`
satisfies Lemma 2 (`|e ∩ F'| ≠ r - 1` for all `e`) while `c'` still induces a rainbow edge outside
`F'`, Line 205 fires before Line 211 and returns `false`. -/
theorem exists_counterexample_detLocalSearch_baseOrder :
    ∃ (H : TauCeti.UniformHypergraph 3 (Fin 6)) (c : Fin 6 → Fin 3) (F : Finset (Fin 6)),
      IsCandidatePair c F ∧
        (∃ c' F', IsCandidatePair c' F' ∧ F ⊆ F' ∧ AgreeOn c c' F ∧ hammingDist c c' ≤ 1 ∧
          ¬ InducesRainbowEdgeIn H c' F' ∧ ∀ e ∈ H.edges, (e ∩ F').card ≠ 2) ∧
        ∀ sel, IsValidEdgeSelector H sel → (detLocalSearchWith H sel c F 1).ret = false := by
  let e₁ : Finset (Fin 6) := {0, 1, 3}
  let e₂ : Finset (Fin 6) := {0, 4, 5}
  let H : TauCeti.UniformHypergraph 3 (Fin 6) :=
    ⟨{e₁, e₂}, fun e he ↦ by
      rcases mem_insert.mp he with rfl | h
      · decide
      · rw [mem_singleton.mp h]; decide⟩
  let c : Fin 6 → Fin 3 := ![0, 1, 2, 2, 1, 2]
  let F : Finset (Fin 6) := {0, 1, 2}
  let c' : Fin 6 → Fin 3 := Function.update c 3 0
  let F' : Finset (Fin 6) := insert 3 F
  have hcand : IsCandidatePair c F := by decide
  refine ⟨H, c, F, hcand, ?_, ?_⟩
  · refine ⟨c', F', hcand.update_insert (by decide) 0, subset_insert 3 F,
      agreeOn_update_of_notMem (by decide) 0, by decide, ?_, ?_⟩
    · intro hrbF
      obtain ⟨e, he, hrbe, hsub⟩ := inducesRainbowEdgeIn_iff.mp hrbF
      rcases mem_insert.mp he with rfl | h
      · obtain ⟨v, hv, hcv⟩ := isRainbowEdge_iff.mp hrbe 2
        fin_cases v <;> simp [e₁, c', c] at hv hcv
      · rw [mem_singleton.mp h] at hsub
        exact absurd (hsub (by decide : (4 : Fin 6) ∈ e₂)) (by decide)
    · intro e he
      rcases mem_insert.mp he with rfl | h
      · decide
      · rw [mem_singleton.mp h]; decide
  · intro sel hsel
    have hrbF : ¬ InducesRainbowEdgeIn H c F := by
      intro hrbF
      obtain ⟨e, he, -, hsub⟩ := inducesRainbowEdgeIn_iff.mp hrbF
      rcases mem_insert.mp he with rfl | h
      · exact absurd (hsub (by decide : (3 : Fin 6) ∈ e₁)) (by decide)
      · rw [mem_singleton.mp h] at hsub
        exact absurd (hsub (by decide : (4 : Fin 6) ∈ e₂)) (by decide)
    have hnr : ¬ IsNoRainbowColoring H c := by
      intro hnr
      apply hnr.not_inducesRainbowEdge
      refine inducesRainbowEdge_iff.mpr ⟨e₁, mem_insert_self .., isRainbowEdge_iff.mpr fun i ↦ ?_⟩
      fin_cases i
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨3, by decide, rfl⟩
    have hnot_all : ¬ ∀ e ∈ H.edges, (e ∩ F).card ≠ 2 :=
      fun hall ↦ hall e₁ (mem_insert_self ..) (by decide)
    have hsel_eq : sel c F = some e₁ := by
      cases hopt : sel c F with
      | none =>
        exfalso
        refine hsel.none_spec hopt (mem_insert_self ..) (isRainbowEdge_iff.mpr fun i ↦ ?_)
          (by decide)
        fin_cases i
        · exact ⟨0, by decide, rfl⟩
        · exact ⟨1, by decide, rfl⟩
        · exact ⟨3, by decide, rfl⟩
      | some e =>
        obtain ⟨he, -, hinter⟩ := hsel.some_spec hopt
        rcases mem_insert.mp he with rfl | h
        · rfl
        · rw [mem_singleton.mp h] at hinter
          exact absurd hinter (by decide)
    simp only [detLocalSearchWith, hrbF, hnr, hnot_all, ↓reduceIte, hsel_eq]
    have h1 : (e₁ \ F).card = 1 := by decide
    simp only [h1, ↓reduceDIte]
    have hv3 : uniqueUnfrozen e₁ F h1 = 3 := by
      have hm := uniqueUnfrozen_mem_sdiff e₁ F h1
      have hs : e₁ \ F = {3} := by decide
      rw [hs, mem_singleton] at hm
      exact hm
    rw [Bool.eq_false_iff]
    intro hret
    rw [tryColors_ret_eq_true_iff] at hret
    obtain ⟨j, -, hsub⟩ := hret
    rw [hv3] at hsub
    have hrb2 : InducesRainbowEdge H (Function.update c 3 j) := by
      refine inducesRainbowEdge_iff.mpr
        ⟨e₂, mem_insert_of_mem (mem_singleton_self _), isRainbowEdge_iff.mpr fun i ↦ ?_⟩
      fin_cases i
      · exact ⟨0, by decide, by simp [c]⟩
      · exact ⟨4, by decide, by simp [c]⟩
      · exact ⟨5, by decide, by simp [c]⟩
    simp [hrb2] at hsub

/-- Non-vacuity witness for Theorem 1 (`r = 3` and `r = 4`): concrete nontrivial hypergraphs with
positive and negative no-rainbow coloring answers via `detNRC`. -/
theorem exists_nonvacuous_detNRC_pos_and_neg :
    (∃ H₁ : TauCeti.UniformHypergraph 3 (Fin 5),
      H₁.edges.Nonempty ∧ (detNRC H₁).ret = true) ∧
    (∃ H₂ : TauCeti.UniformHypergraph 3 (Fin 4),
      H₂.edges.Nonempty ∧ (detNRC H₂).ret = false) ∧
    (∃ H₃ : TauCeti.UniformHypergraph 4 (Fin 5),
      H₃.edges.Nonempty ∧ (detNRC H₃).ret = true) := by
  refine ⟨?_, ?_, ?_⟩
  · let H₁ : TauCeti.UniformHypergraph 3 (Fin 5) :=
      ⟨{{0, 1, 2}}, fun e he ↦ by rw [mem_singleton.mp he]; decide⟩
    refine ⟨H₁, ⟨{0, 1, 2}, mem_singleton_self _⟩,
      (detNRC_ret_iff_hasNoRainbowColoring H₁ (by omega)).mpr ?_⟩
    refine hasNoRainbowColoring_iff.mpr
      ⟨![0, 0, 0, 1, 2], isNoRainbowColoring_iff.mpr ⟨fun i ↦ ?_, ?_⟩⟩
    · fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
    · intro hrb_ind
      obtain ⟨e, he, hrb⟩ := inducesRainbowEdge_iff.mp hrb_ind
      rw [mem_singleton.mp he] at hrb
      obtain ⟨v, hv, hcv⟩ := isRainbowEdge_iff.mp hrb 1
      fin_cases v <;> simp at hv hcv
  · let H₂ : TauCeti.UniformHypergraph 3 (Fin 4) := TauCeti.UniformHypergraph.complete 3 (Fin 4)
    refine ⟨H₂, ⟨{0, 1, 2}, by simp [H₂]⟩, ?_⟩
    rw [Bool.eq_false_iff]
    intro hret
    obtain ⟨c, hStar⟩ := hasNoRainbowColoring_iff.mp
      ((detNRC_ret_iff_hasNoRainbowColoring H₂ (by omega)).mp hret)
    obtain ⟨v₀, hv₀⟩ := hStar.surjective 0
    obtain ⟨v₁, hv₁⟩ := hStar.surjective 1
    obtain ⟨v₂, hv₂⟩ := hStar.surjective 2
    have h01 : v₀ ≠ v₁ := fun h ↦ by simp [h, hv₁] at hv₀
    have h02 : v₀ ≠ v₂ := fun h ↦ by simp [h, hv₂] at hv₀
    have h12 : v₁ ≠ v₂ := fun h ↦ by simp [h, hv₂] at hv₁
    have hcard : ({v₀, v₁, v₂} : Finset (Fin 4)).card = 3 := by
      rw [card_insert_of_notMem (by simp [h01, h02]), card_insert_of_notMem (by simp [h12]),
        card_singleton]
    refine hStar.not_inducesRainbowEdge (inducesRainbowEdge_iff.mpr
      ⟨{v₀, v₁, v₂}, by simp [H₂, hcard], isRainbowEdge_iff.mpr fun i ↦ ?_⟩)
    fin_cases i
    · exact ⟨v₀, by simp, hv₀⟩
    · exact ⟨v₁, by simp, hv₁⟩
    · exact ⟨v₂, by simp, hv₂⟩
  · let H₃ : TauCeti.UniformHypergraph 4 (Fin 5) :=
      ⟨{{0, 1, 2, 3}}, fun e he ↦ by rw [mem_singleton.mp he]; decide⟩
    refine ⟨H₃, ⟨{0, 1, 2, 3}, mem_singleton_self _⟩,
      (detNRC_ret_iff_hasNoRainbowColoring H₃ (by omega)).mpr ?_⟩
    refine hasNoRainbowColoring_iff.mpr
      ⟨![0, 0, 1, 2, 3], isNoRainbowColoring_iff.mpr ⟨fun i ↦ ?_, ?_⟩⟩
    · fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
    · intro hrb_ind
      obtain ⟨e, he, hrb⟩ := inducesRainbowEdge_iff.mp hrb_ind
      rw [mem_singleton.mp he] at hrb
      obtain ⟨v, hv, hcv⟩ := isRainbowEdge_iff.mp hrb 3
      fin_cases v <;> simp at hv hcv

end SectionThreeCounterexamplesAndWitnesses

end Papers.arxiv_2104_02103

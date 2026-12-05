module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel S. Joslin, Paul C. Kainen, Shannon
   Overbay, "On dispersability of some products of cycles", arXiv:2108.11839,
   https://arxiv.org/abs/2108.11839. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MatchingBookProduct
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.FinCases

/-!
# Counterexamples to Unregularized Product Claims

This module formalizes two explicit counterexamples showing that the bipartiteness-product
near-dispersability property fails when the bipartite dispersable factor is not regular,
refuting both the literal statement of Corollary 3.4 (in both parenthesizations) and the
accompanying prose remark in Joslin–Kainen–Overbay (*On dispersability of some products of
cycles*, `arXiv:2108.11839`).

## Main declarations

- `Papers.arxiv_2108_11839.pathGraph3_isBipartite`,
  `Papers.arxiv_2108_11839.pathGraph3_maxDegree`,
  `Papers.arxiv_2108_11839.pathGraph3_matchingBookThickness`,
  `Papers.arxiv_2108_11839.pathGraph3_isDispersable`: verification that `P_3 = pathGraph 3`
  is bipartite, has maximum degree `2`, has matching book thickness `2`, and is dispersable.
- `Papers.arxiv_2108_11839.c3p3Order`, `Papers.arxiv_2108_11839.c3p3Coloring`,
  `Papers.arxiv_2108_11839.c3p3_isMatchingBookEmbedding`,
  `Papers.arxiv_2108_11839.c3_boxProd_p3_maxDegree`,
  `Papers.arxiv_2108_11839.c3_boxProd_p3_matchingBookThickness`,
  `Papers.arxiv_2108_11839.c3_boxProd_p3_isDispersable`,
  `Papers.arxiv_2108_11839.c3_boxProd_p3_not_isNearlyDispersable`,
  `Papers.arxiv_2108_11839.not_prose_nearly_dispersable_boxProd`: explicit `4`-page matching
  book embedding of `C_3 □ P_3`, showing `mbt(C_3 □ P_3) = 4 = Δ(C_3 □ P_3)` and refuting the
  general prose claim that `G` nearly dispersable and `H` bipartite dispersable imply `G □ H`
  nearly dispersable.
- `Papers.arxiv_2108_11839.starGraph4_isBipartite`,
  `Papers.arxiv_2108_11839.starGraph4_maxDegree`,
  `Papers.arxiv_2108_11839.starGraph4_matchingBookThickness`,
  `Papers.arxiv_2108_11839.starGraph4_isDispersable`: verification that `K_{1,4}`
  (`SimpleGraph.starGraph (0 : Fin 5)`) is bipartite, has maximum degree `4`, has matching book
  thickness `4`, and is dispersable.
- `Papers.arxiv_2108_11839.c3c3Star4Order`, `Papers.arxiv_2108_11839.c3c3Star4Coloring`,
  `Papers.arxiv_2108_11839.c3c3Star4_isMatchingBookEmbedding`,
  `Papers.arxiv_2108_11839.c3_c3_star4_maxDegree`,
  `Papers.arxiv_2108_11839.c3_c3_star4_matchingBookThickness`,
  `Papers.arxiv_2108_11839.c3_c3_star4_isDispersable`,
  `Papers.arxiv_2108_11839.c3_c3_star4_not_isNearlyDispersable`,
  `Papers.arxiv_2108_11839.not_corollary_3_4`,
  `Papers.arxiv_2108_11839.not_corollary_3_4_right`: explicit `8`-page matching book
  embedding of `(C_3 □ C_3) □ K_{1,4}`, showing `mbt((C_3 □ C_3) □ K_{1,4}) = 8 = Δ` and
  refuting the literal statement of Corollary 3.4 under both left and right association.
-/

public section

namespace Papers.arxiv_2108_11839

open SimpleGraph

/-! ### Fast grouped-by-color decidable matching book embedding checker -/

private def listLookupFin {N : ℕ} [NeZero N] (xs : List (Fin N)) (i : Fin N) : Fin N :=
  xs.getD i.val 0

private def permOfFns {N : ℕ} (f g : Fin N → Fin N)
    (hfg : (List.finRange N).all (fun i ↦ g (f i) == i) = true)
    (hgf : (List.finRange N).all (fun i ↦ f (g i) == i) = true) : Equiv.Perm (Fin N) where
  toFun := f
  invFun := g
  left_inv i := by
    rw [List.all_eq_true] at hfg
    exact beq_iff_eq.mp (hfg i (List.mem_finRange i))
  right_inv i := by
    rw [List.all_eq_true] at hgf
    exact beq_iff_eq.mp (hgf i (List.mem_finRange i))

private def bucketLookupAux {N : ℕ} (x : Fin N × Fin N) :
    List (List (Fin N × Fin N)) → ℕ
  | [] => 0
  | b :: bs => if x ∈ b then 0 else 1 + bucketLookupAux x bs

private lemma bucketLookupAux_eq_of_mem_get {N : ℕ} {x : Fin N × Fin N}
    (L : List (List (Fin N × Fin N))) (hnodup : L.flatten.Nodup) (k : Fin L.length)
    (hx : x ∈ L[k]) : bucketLookupAux x L = k.val := by
  induction L with
  | nil => exact Fin.elim0 k
  | cons b bs ih =>
    cases k using Fin.cases with
    | zero =>
      change x ∈ b at hx
      simp [bucketLookupAux, hx]
    | succ k' =>
      change x ∈ bs[k'] at hx
      simp only [List.flatten_cons, List.nodup_append] at hnodup
      have hnot : x ∉ b := fun hxb ↦
        hnodup.2.2 x hxb x (List.mem_flatten.mpr ⟨bs[k'], List.getElem_mem k'.isLt, hx⟩) rfl
      simp [bucketLookupAux, hnot, ih hnodup.2.1 k' hx, Nat.add_comm]

private def bucketCol {N K : ℕ} [NeZero K] (buckets : List (List (Fin N × Fin N)))
    (u v : Fin N) : Fin K :=
  ⟨bucketLookupAux (min u v, max u v) buckets % K, Nat.mod_lt _ (NeZero.pos K)⟩

private lemma bucketCol_symm {N K : ℕ} [NeZero K] (buckets : List (List (Fin N × Fin N)))
    (u v : Fin N) :
    bucketCol (K := K) buckets v u = bucketCol (K := K) buckets u v := by
  simp [bucketCol, min_comm, max_comm]

private def pairCrossingNat (lo₁ hi₁ lo₂ hi₂ : ℕ) : Bool :=
  (Nat.blt lo₁ lo₂ && Nat.blt lo₂ hi₁ && Nat.blt hi₁ hi₂) ||
    (Nat.blt lo₂ lo₁ && Nat.blt lo₁ hi₂ && Nat.blt hi₂ hi₁)

private lemma pairCrossingNat_comm (lo₁ hi₁ lo₂ hi₂ : ℕ) :
    pairCrossingNat lo₁ hi₁ lo₂ hi₂ = pairCrossingNat lo₂ hi₂ lo₁ hi₁ := by
  simp [pairCrossingNat, Bool.or_comm]

private def validPosBucketBool : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (u₁, v₁, lo₁, hi₁) :: rest =>
    rest.all (fun (u₂, v₂, lo₂, hi₂) ↦
      u₁ != u₂ && u₁ != v₂ && v₁ != u₂ && v₁ != v₂ &&
        !(pairCrossingNat lo₁ hi₁ lo₂ hi₂)) &&
    validPosBucketBool rest

private def validBucketBool {N : ℕ} (pos : Fin N → Fin N)
    (b : List (Fin N × Fin N)) : Bool :=
  validPosBucketBool <| b.map fun e ↦
    let p₁ := (pos e.1).val
    let p₂ := (pos e.2).val
    (e.1.val, e.2.val, min p₁ p₂, max p₁ p₂)

private lemma validPosBucketBool_spec (L : List (ℕ × ℕ × ℕ × ℕ))
    (h : validPosBucketBool L = true) :
    ∀ x ∈ L, ∀ y ∈ L, x ≠ y →
      (x.1 ≠ y.1 ∧ x.1 ≠ y.2.1 ∧ x.2.1 ≠ y.1 ∧ x.2.1 ≠ y.2.1) ∧
        pairCrossingNat x.2.2.1 x.2.2.2 y.2.2.1 y.2.2.2 = false := by
  induction L with
  | nil => intro x hx; cases hx
  | cons hd tl ih =>
    rcases hd with ⟨u₀, v₀, l₀, r₀⟩
    simp only [validPosBucketBool, Bool.and_eq_true, List.all_eq_true] at h
    intro x hx y hy hne
    rcases List.mem_cons.mp hx with rfl | hx' <;>
      rcases List.mem_cons.mp hy with rfl | hy'
    · exact absurd rfl hne
    · have hp := h.1 y hy'
      rcases y with ⟨u₂, v₂, l₂, r₂⟩
      simp only [bne_iff_ne, Bool.not_eq_true'] at hp
      exact ⟨⟨hp.1.1.1.1, hp.1.1.1.2, hp.1.1.2, hp.1.2⟩, hp.2⟩
    · have hp := h.1 x hx'
      rcases x with ⟨u₁, v₁, l₁, r₁⟩
      simp only [bne_iff_ne, Bool.not_eq_true'] at hp
      refine ⟨⟨hp.1.1.1.1.symm, hp.1.1.2.symm, hp.1.1.1.2.symm, hp.1.2.symm⟩, ?_⟩
      rw [pairCrossingNat_comm]
      exact hp.2
    · exact ih h.2 x hx' y hy' hne

private def lePairBool {N : ℕ} (a b : Fin N × Fin N) : Bool :=
  Nat.blt a.1.val b.1.val || (a.1.val == b.1.val && Nat.ble a.2.val b.2.val)

private def insSortInsert {α : Type*} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insSortInsert le x ys

private def insSort {α : Type*} (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insSortInsert le x (insSort le xs)

private lemma insSortInsert_perm {α : Type*} (le : α → α → Bool) (x : α) (l : List α) :
    (insSortInsert le x l).Perm (x :: l) := by
  induction l with
  | nil => simp [insSortInsert]
  | cons y ys ih =>
    dsimp [insSortInsert]
    split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

private lemma insSort_perm {α : Type*} (le : α → α → Bool) (l : List α) :
    (insSort le l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    exact (insSortInsert_perm le x (insSort le xs)).trans (ih.cons x)

private def trueEdges {N : ℕ} (adjBool : Fin N → Fin N → Bool) : List (Fin N × Fin N) :=
  (List.finRange N).flatMap fun u ↦
    (List.finRange N).filterMap fun v ↦
      if decide (u < v) && adjBool u v then some (u, v) else none

private lemma mem_trueEdges {N : ℕ} (adjBool : Fin N → Fin N → Bool) (p : Fin N × Fin N) :
    p ∈ trueEdges adjBool ↔ p.1 < p.2 ∧ adjBool p.1 p.2 = true := by
  simp only [trueEdges, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨u, v, hv⟩
    split_ifs at hv with hcond
    cases hv
    simpa [Bool.and_eq_true, decide_eq_true_eq] using hcond
  · rintro ⟨hlt, hadj⟩
    refine ⟨p.1, p.2, ?_⟩
    simp [hlt, hadj]

private lemma nodup_trueEdges {N : ℕ} (adjBool : Fin N → Fin N → Bool) :
    (trueEdges adjBool).Nodup := by
  rw [trueEdges, List.nodup_flatMap]
  refine ⟨fun u _ ↦ ?_, ?_⟩
  · refine (List.nodup_finRange N).filterMap fun a a' b ha ha' ↦ ?_
    split_ifs at ha
    · cases ha; split_ifs at ha'
      · cases ha'; rfl
      · simp at ha'
    · simp at ha
  · refine (List.nodup_finRange N).pairwise_of_forall_ne fun u _ v _ huv p hpu hpv ↦ ?_
    simp only [List.mem_filterMap, List.mem_finRange, true_and] at hpu hpv
    obtain ⟨a, ha⟩ := hpu
    obtain ⟨b, hb⟩ := hpv
    split_ifs at ha; cases ha
    split_ifs at hb; cases hb
    exact huv rfl

private lemma isMatchingBookEmbedding_of_buckets
    {V : Type*} [Fintype V] {G : SimpleGraph V} {N K : ℕ} [NeZero K]
    (eqv : V ≃ Fin N) (hcard : N = Fintype.card V)
    (posPerm : Equiv.Perm (Fin N))
    (buckets : List (List (Fin N × Fin N)))
    (adjBool : Fin N → Fin N → Bool)
    (hadj : ∀ u v : Fin N, G.Adj (eqv.symm u) (eqv.symm v) ↔ adjBool u v = true)
    (hlen : buckets.length = K)
    (hnonempty : buckets.all (fun b ↦ !b.isEmpty) = true)
    (hsort : (insSort lePairBool buckets.flatten == trueEdges adjBool) = true)
    (hvalid : buckets.all (validBucketBool posPerm) = true) :
    G.IsMatchingBookEmbedding K
      ((eqv.trans posPerm).trans (finCongr hcard))
      (EdgeLabeling.mk (fun x y _ ↦ bucketCol buckets (eqv x) (eqv y))
        (fun x y _ ↦ bucketCol_symm buckets (eqv x) (eqv y))) := by
  let ω : V ≃ Fin (Fintype.card V) := (eqv.trans posPerm).trans (finCongr hcard)
  let c : G.EdgeLabeling (Fin K) :=
    EdgeLabeling.mk (fun x y _ ↦ bucketCol buckets (eqv x) (eqv y))
      (fun x y _ ↦ bucketCol_symm buckets (eqv x) (eqv y))
  have hperm : buckets.flatten.Perm (trueEdges adjBool) := by
    have heq := beq_iff_eq.mp hsort
    rw [← heq]
    exact (insSort_perm lePairBool buckets.flatten).symm
  have hnodup : buckets.flatten.Nodup := (hperm.nodup_iff).mpr (nodup_trueEdges adjBool)
  have hmem_flat : ∀ p : Fin N × Fin N,
      p ∈ buckets.flatten ↔ p.1 < p.2 ∧ adjBool p.1 p.2 = true := fun p ↦
    (hperm.mem_iff).trans (mem_trueEdges adjBool p)
  have hbucket_col : ∀ (k : Fin buckets.length) (p : Fin N × Fin N),
      p ∈ buckets[k] → p.1 < p.2 → bucketCol buckets p.1 p.2 = Fin.cast hlen k := by
    intro k p hp hlt
    ext
    simp only [bucketCol, min_eq_left hlt.le, max_eq_right hlt.le, Fin.val_cast]
    rw [bucketLookupAux_eq_of_mem_get buckets hnodup k hp, Nat.mod_eq_of_lt (hlen ▸ k.isLt)]
  have hrep : ∀ e : G.edgeSet, ∃ (k : Fin buckets.length) (p : Fin N × Fin N),
      p ∈ buckets[k] ∧ p.1 < p.2 ∧ e.1 = s(eqv.symm p.1, eqv.symm p.2) ∧
        c e = Fin.cast hlen k := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ x y =>
    have hne : eqv x ≠ eqv y := eqv.injective.ne (G.ne_of_adj he)
    rcases lt_trichotomy (eqv x) (eqv y) with hlt | heq | hgt
    · have hadjb : adjBool (eqv x) (eqv y) = true :=
        (hadj (eqv x) (eqv y)).mp (by simpa using he)
      have hflat : (eqv x, eqv y) ∈ buckets.flatten := (hmem_flat _).mpr ⟨hlt, hadjb⟩
      obtain ⟨b, hb_mem, hp_mem⟩ := List.mem_flatten.mp hflat
      obtain ⟨k, _, rfl⟩ := List.mem_iff_getElem.mp hb_mem
      refine ⟨⟨k, ‹_›⟩, (eqv x, eqv y), hp_mem, hlt, by simp, ?_⟩
      change bucketCol buckets (eqv x) (eqv y) = Fin.cast hlen ⟨k, ‹_›⟩
      exact hbucket_col ⟨k, ‹_›⟩ (eqv x, eqv y) hp_mem hlt
    · exact absurd heq hne
    · have hadjb : adjBool (eqv y) (eqv x) = true :=
        (hadj (eqv y) (eqv x)).mp (by simpa using he.symm)
      have hflat : (eqv y, eqv x) ∈ buckets.flatten := (hmem_flat _).mpr ⟨hgt, hadjb⟩
      obtain ⟨b, hb_mem, hp_mem⟩ := List.mem_flatten.mp hflat
      obtain ⟨k, _, rfl⟩ := List.mem_iff_getElem.mp hb_mem
      refine ⟨⟨k, ‹_›⟩, (eqv y, eqv x), hp_mem, hgt, by simp [Sym2.eq_swap], ?_⟩
      change bucketCol buckets (eqv x) (eqv y) = Fin.cast hlen ⟨k, ‹_›⟩
      rw [bucketCol_symm]
      exact hbucket_col ⟨k, ‹_›⟩ (eqv y, eqv x) hp_mem hgt
  have hvalid_bucket : ∀ (k : Fin buckets.length) (p₁ p₂ : Fin N × Fin N),
      p₁ ∈ buckets[k] → p₂ ∈ buckets[k] → p₁ ≠ p₂ →
      (p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₂.2 ∧ p₁.2 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2) ∧
        pairCrossingNat (min (posPerm p₁.1).val (posPerm p₁.2).val)
          (max (posPerm p₁.1).val (posPerm p₁.2).val)
          (min (posPerm p₂.1).val (posPerm p₂.2).val)
          (max (posPerm p₂.1).val (posPerm p₂.2).val) = false := by
    intro k p₁ p₂ hp₁ hp₂ hne
    have hvb : validBucketBool posPerm buckets[k] = true :=
      List.all_eq_true.mp hvalid buckets[k] (List.getElem_mem _)
    let f : Fin N × Fin N → ℕ × ℕ × ℕ × ℕ := fun e ↦
      (e.1.val, e.2.val, min (posPerm e.1).val (posPerm e.2).val,
        max (posPerm e.1).val (posPerm e.2).val)
    have hf_ne : f p₁ ≠ f p₂ := by
      intro hfeq
      apply hne
      have h1 : p₁.1.val = p₂.1.val := congrArg Prod.fst hfeq
      have h2 : p₁.2.val = p₂.2.val := congrArg (fun z ↦ z.2.1) hfeq
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    have hspec := validPosBucketBool_spec _ hvb (f p₁) (List.mem_map_of_mem hp₁)
      (f p₂) (List.mem_map_of_mem hp₂) hf_ne
    refine ⟨⟨?_, ?_, ?_, ?_⟩, hspec.2⟩
    · exact fun h ↦ hspec.1.1 (congrArg Fin.val h)
    · exact fun h ↦ hspec.1.2.1 (congrArg Fin.val h)
    · exact fun h ↦ hspec.1.2.2.1 (congrArg Fin.val h)
    · exact fun h ↦ hspec.1.2.2.2 (congrArg Fin.val h)
  rw [isMatchingBookEmbedding_iff, isNoncrossingEdgeColoring_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [isProperEdgeColoring_iff]
    intro e₁ e₂ hadjE hcol
    obtain ⟨k₁, p₁, hp₁, _, he₁, hc₁⟩ := hrep e₁
    obtain ⟨k₂, p₂, hp₂, _, he₂, hc₂⟩ := hrep e₂
    have hk : k₁ = k₂ := Fin.cast_injective hlen (hc₁.symm.trans (hcol.trans hc₂))
    subst hk
    rw [lineGraph_adj_iff_exists] at hadjE
    obtain ⟨hneE, w, hw₁, hw₂⟩ := hadjE
    have hneP : p₁ ≠ p₂ := by
      rintro rfl
      exact hneE (Subtype.ext (he₁.trans he₂.symm))
    have hdisj := (hvalid_bucket k₁ p₁ p₂ hp₁ hp₂ hneP).1
    rw [he₁, Sym2.mem_iff] at hw₁
    rw [he₂, Sym2.mem_iff] at hw₂
    rcases hw₁ with rfl | rfl <;> rcases hw₂ with hw | hw
    · exact hdisj.1 (eqv.symm.injective hw)
    · exact hdisj.2.1 (eqv.symm.injective hw)
    · exact hdisj.2.2.1 (eqv.symm.injective hw)
    · exact hdisj.2.2.2 (eqv.symm.injective hw)
  · intro e₁ e₂ hcross hcol
    obtain ⟨k₁, p₁, hp₁, _, he₁, hc₁⟩ := hrep e₁
    obtain ⟨k₂, p₂, hp₂, _, he₂, hc₂⟩ := hrep e₂
    have hk : k₁ = k₂ := Fin.cast_injective hlen (hc₁.symm.trans (hcol.trans hc₂))
    subst hk
    have hneE : e₁.1 ≠ e₂.1 := ne_of_isChordCrossing hcross
    have hneP : p₁ ≠ p₂ := by
      rintro rfl
      exact hneE (he₁.trans he₂.symm)
    have hnc := (hvalid_bucket k₁ p₁ p₂ hp₁ hp₂ hneP).2
    rw [he₁, he₂, isChordCrossing_iff] at hcross
    have hlo_eq : ∀ a b : Fin N, (chordLo ω s(eqv.symm a, eqv.symm b)).val =
        min (posPerm a).val (posPerm b).val := fun a b ↦ by
      simp only [chordLo_mk, ω, Equiv.trans_apply, Equiv.apply_symm_apply, finCongr_apply]
      rcases le_total (posPerm a) (posPerm b) with hab | hba
      · have hab' : Fin.cast hcard (posPerm a) ≤ Fin.cast hcard (posPerm b) := hab
        rw [min_eq_left hab', min_eq_left (Fin.le_iff_val_le_val.mp hab)]
        rfl
      · have hba' : Fin.cast hcard (posPerm b) ≤ Fin.cast hcard (posPerm a) := hba
        rw [min_eq_right hba', min_eq_right (Fin.le_iff_val_le_val.mp hba)]
        rfl
    have hhi_eq : ∀ a b : Fin N, (chordHi ω s(eqv.symm a, eqv.symm b)).val =
        max (posPerm a).val (posPerm b).val := fun a b ↦ by
      simp only [chordHi_mk, ω, Equiv.trans_apply, Equiv.apply_symm_apply, finCongr_apply]
      rcases le_total (posPerm a) (posPerm b) with hab | hba
      · have hab' : Fin.cast hcard (posPerm a) ≤ Fin.cast hcard (posPerm b) := hab
        rw [max_eq_right hab', max_eq_right (Fin.le_iff_val_le_val.mp hab)]
        rfl
      · have hba' : Fin.cast hcard (posPerm b) ≤ Fin.cast hcard (posPerm a) := hba
        rw [max_eq_left hba', max_eq_left (Fin.le_iff_val_le_val.mp hba)]
        rfl
    have hcb : pairCrossingNat (min (posPerm p₁.1).val (posPerm p₁.2).val)
        (max (posPerm p₁.1).val (posPerm p₁.2).val)
        (min (posPerm p₂.1).val (posPerm p₂.2).val)
        (max (posPerm p₂.1).val (posPerm p₂.2).val) = true := by
      simp only [pairCrossingNat, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq]
      rcases hcross with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl
          ⟨⟨by rw [← hlo_eq, ← hlo_eq]; exact Fin.lt_def.mp h1,
            by rw [← hlo_eq, ← hhi_eq]; exact Fin.lt_def.mp h2⟩,
           by rw [← hhi_eq, ← hhi_eq]; exact Fin.lt_def.mp h3⟩
      · exact Or.inr
          ⟨⟨by rw [← hlo_eq, ← hlo_eq]; exact Fin.lt_def.mp h1,
            by rw [← hlo_eq, ← hhi_eq]; exact Fin.lt_def.mp h2⟩,
           by rw [← hhi_eq, ← hhi_eq]; exact Fin.lt_def.mp h3⟩
    rw [hcb] at hnc
    exact Bool.noConfusion hnc
  · intro k
    let k' : Fin buckets.length := Fin.cast hlen.symm k
    have hne_b : !buckets[k'].isEmpty = true :=
      List.all_eq_true.mp hnonempty buckets[k'] (List.getElem_mem _)
    have hne_list : buckets[k'] ≠ [] := by
      intro hnil
      simp [hnil] at hne_b
    obtain ⟨p, hp_hd⟩ := List.exists_mem_of_ne_nil _ hne_list
    have hflat : p ∈ buckets.flatten :=
      List.mem_flatten.mpr ⟨buckets[k'], List.getElem_mem _, hp_hd⟩
    obtain ⟨hlt, hadjb⟩ := (hmem_flat p).mp hflat
    have hadjP : G.Adj (eqv.symm p.1) (eqv.symm p.2) := (hadj p.1 p.2).mpr hadjb
    refine ⟨⟨s(eqv.symm p.1, eqv.symm p.2), hadjP⟩, ?_⟩
    change bucketCol buckets (eqv (eqv.symm p.1)) (eqv (eqv.symm p.2)) = k
    simp only [Equiv.apply_symm_apply]
    rw [hbucket_col k' p hp_hd hlt]
    ext
    rfl

/-! ### Auxiliary coordinate equivalences and adjacency characterizations -/

private def prod3Equiv : Fin 3 × Fin 3 ≃ Fin 9 where
  toFun p := ⟨p.1.val + 3 * p.2.val, by omega⟩
  invFun k := (⟨k.val % 3, Nat.mod_lt _ (by decide)⟩, ⟨k.val / 3, by omega⟩)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv k := by ext; dsimp; omega

private lemma prod3Equiv_symm_fst (k : Fin 9) : (prod3Equiv.symm k).1.val = k.val % 3 := rfl
private lemma prod3Equiv_symm_snd (k : Fin 9) : (prod3Equiv.symm k).2.val = k.val / 3 := rfl

private def prod335Equiv : (Fin 3 × Fin 3) × Fin 5 ≃ Fin 45 where
  toFun p := ⟨p.1.1.val + 3 * p.1.2.val + 9 * p.2.val, by omega⟩
  invFun k :=
    ((⟨k.val % 3, Nat.mod_lt _ (by decide)⟩, ⟨(k.val / 3) % 3, Nat.mod_lt _ (by decide)⟩),
      ⟨k.val / 9, by omega⟩)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv k := by ext; dsimp; omega

private lemma prod335Equiv_symm_fst_fst (k : Fin 45) :
    (prod335Equiv.symm k).1.1.val = k.val % 3 := rfl

private lemma prod335Equiv_symm_fst_snd (k : Fin 45) :
    (prod335Equiv.symm k).1.2.val = (k.val / 3) % 3 := rfl

private lemma prod335Equiv_symm_snd (k : Fin 45) :
    (prod335Equiv.symm k).2.val = k.val / 9 := rfl

private lemma cycleGraph3_adj_iff (a b : Fin 3) : (cycleGraph 3).Adj a b ↔ a ≠ b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma cycleGraph3_maxDegree : (cycleGraph 3).maxDegree = 2 := by
  have hreg : (cycleGraph 3).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le
  exact hreg.maxDegree_eq

/-! ### Counterexample 1: $C_3 \square P_3$ -/

private def pathGraph3AdjBool (u v : Fin 3) : Bool :=
  u.val + 1 == v.val || v.val + 1 == u.val

private lemma pathGraph3_adj_iff (u v : Fin 3) :
    (pathGraph 3).Adj u v ↔ pathGraph3AdjBool u v = true := by
  rw [pathGraph_adj]
  simp [pathGraph3AdjBool]

private def pathGraph3Buckets : List (List (Fin 3 × Fin 3)) :=
  [[(0, 1)], [(1, 2)]]

/-- `pathGraph 3` is bipartite. -/
theorem pathGraph3_isBipartite : (pathGraph 3).IsBipartite :=
  IsBipartite.pathGraph 3

/-- The maximum degree of `pathGraph 3` is `2`. -/
theorem pathGraph3_maxDegree : (pathGraph 3).maxDegree = 2 := by
  have hdeg1 : (pathGraph 3).degree 1 = 2 := by decide
  refine le_antisymm (maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_) ?_
  · fin_cases v <;> decide
  · simpa [hdeg1] using (pathGraph 3).degree_le_maxDegree 1

/-- Identity spine ordering of `pathGraph 3`. -/
def pathGraph3Order : Fin 3 ≃ Fin (Fintype.card (Fin 3)) :=
  finCongr (Fintype.card_fin 3).symm

/-- Explicit `2`-page edge coloring of `pathGraph 3` (`0-1 ↦ 0`, `1-2 ↦ 1`). -/
def pathGraph3Coloring : (pathGraph 3).EdgeLabeling (Fin 2) :=
  EdgeLabeling.mk (fun x y _ ↦ bucketCol pathGraph3Buckets x y)
    (fun x y _ ↦ bucketCol_symm pathGraph3Buckets x y)

/-- Explicit `2`-page matching book embedding of `pathGraph 3`. -/
theorem pathGraph3_isMatchingBookEmbedding :
    (pathGraph 3).IsMatchingBookEmbedding 2 pathGraph3Order pathGraph3Coloring :=
  isMatchingBookEmbedding_of_buckets (Equiv.refl (Fin 3)) (Fintype.card_fin 3).symm
    (Equiv.refl (Fin 3)) pathGraph3Buckets pathGraph3AdjBool pathGraph3_adj_iff
    rfl (by decide) (by decide) (by decide)

/-- The matching book thickness of `pathGraph 3` is `2`. -/
theorem pathGraph3_matchingBookThickness : (pathGraph 3).matchingBookThickness = 2 := by
  refine le_antisymm
    (matchingBookThickness_le_of_isMatchingBookEmbedding pathGraph3_isMatchingBookEmbedding) ?_
  rw [← pathGraph3_maxDegree]
  exact (pathGraph 3).maxDegree_le_matchingBookThickness

/-- `pathGraph 3` is dispersable. -/
theorem pathGraph3_isDispersable : (pathGraph 3).IsDispersable := by
  rw [isDispersable_iff, pathGraph3_matchingBookThickness, pathGraph3_maxDegree]

private def c3p3OrdList : List (Fin 9) :=
  [0, 8, 5, 1, 4, 7, 2, 6, 3]

private def c3p3PosList : List (Fin 9) :=
  [0, 3, 6, 8, 4, 2, 7, 5, 1]

private def c3p3Buckets : List (List (Fin 9 × Fin 9)) :=
  [ [(0, 1), (3, 4), (5, 8), (6, 7)],
    [(0, 2), (3, 6), (4, 5), (7, 8)],
    [(0, 3), (1, 4), (2, 5), (6, 8)],
    [(1, 2), (3, 5), (4, 7)] ]

private def c3p3AdjBool (u v : Fin 9) : Bool :=
  let x₁ := u.val % 3; let y₁ := u.val / 3
  let x₂ := v.val % 3; let y₂ := v.val / 3
  (x₁ != x₂ && y₁ == y₂) || (x₁ == x₂ && (y₁ + 1 == y₂ || y₂ + 1 == y₁))

private lemma c3p3_adj_iff (u v : Fin 9) :
    (cycleGraph 3 □ pathGraph 3).Adj (prod3Equiv.symm u) (prod3Equiv.symm v) ↔
      c3p3AdjBool u v = true := by
  rw [boxProd_adj, cycleGraph3_adj_iff, pathGraph_adj]
  simp only [c3p3AdjBool, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
    prod3Equiv_symm_fst, prod3Equiv_symm_snd, Fin.ext_iff, ne_eq]
  exact or_congr_right and_comm

/-- Explicit spine ordering `[0, 8, 5, 1, 4, 7, 2, 6, 3]` (in `i + 3 * j` coordinates) of
`cycleGraph 3 □ pathGraph 3`. -/
def c3p3Order : (Fin 3 × Fin 3) ≃ Fin (Fintype.card (Fin 3 × Fin 3)) :=
  (prod3Equiv.trans
    (permOfFns (listLookupFin c3p3PosList) (listLookupFin c3p3OrdList)
      (by decide) (by decide))).trans
    (finCongr (by decide : 9 = Fintype.card (Fin 3 × Fin 3)))

/-- Explicit `4`-page edge coloring of `cycleGraph 3 □ pathGraph 3`. -/
def c3p3Coloring : (cycleGraph 3 □ pathGraph 3).EdgeLabeling (Fin 4) :=
  EdgeLabeling.mk (fun x y _ ↦ bucketCol c3p3Buckets (prod3Equiv x) (prod3Equiv y))
    (fun x y _ ↦ bucketCol_symm c3p3Buckets (prod3Equiv x) (prod3Equiv y))

/-- Explicit `4`-page matching book embedding of `cycleGraph 3 □ pathGraph 3`. -/
theorem c3p3_isMatchingBookEmbedding :
    (cycleGraph 3 □ pathGraph 3).IsMatchingBookEmbedding 4 c3p3Order c3p3Coloring :=
  isMatchingBookEmbedding_of_buckets prod3Equiv (by decide : 9 = Fintype.card (Fin 3 × Fin 3))
    (permOfFns (listLookupFin c3p3PosList) (listLookupFin c3p3OrdList) (by decide) (by decide))
    c3p3Buckets c3p3AdjBool c3p3_adj_iff rfl (by decide) (by decide) (by decide)

/-- The maximum degree of `cycleGraph 3 □ pathGraph 3` is `4`. -/
theorem c3_boxProd_p3_maxDegree [DecidableRel (cycleGraph 3 □ pathGraph 3).Adj] :
    (cycleGraph 3 □ pathGraph 3).maxDegree = 4 := by
  rw [maxDegree_boxProd, cycleGraph3_maxDegree, pathGraph3_maxDegree]

/-- The matching book thickness of `cycleGraph 3 □ pathGraph 3` is `4`. -/
theorem c3_boxProd_p3_matchingBookThickness :
    (cycleGraph 3 □ pathGraph 3).matchingBookThickness = 4 := by
  classical
  refine le_antisymm
    (matchingBookThickness_le_of_isMatchingBookEmbedding c3p3_isMatchingBookEmbedding) ?_
  rw [← c3_boxProd_p3_maxDegree]
  exact (cycleGraph 3 □ pathGraph 3).maxDegree_le_matchingBookThickness

/-- `cycleGraph 3 □ pathGraph 3` is dispersable. -/
theorem c3_boxProd_p3_isDispersable [DecidableRel (cycleGraph 3 □ pathGraph 3).Adj] :
    (cycleGraph 3 □ pathGraph 3).IsDispersable := by
  rw [isDispersable_iff, c3_boxProd_p3_matchingBookThickness, c3_boxProd_p3_maxDegree]

/-- `cycleGraph 3 □ pathGraph 3` is not nearly dispersable (`mbt = 4 ≠ 5`). -/
theorem c3_boxProd_p3_not_isNearlyDispersable [DecidableRel (cycleGraph 3 □ pathGraph 3).Adj] :
    ¬ (cycleGraph 3 □ pathGraph 3).IsNearlyDispersable := by
  rw [isNearlyDispersable_iff, c3_boxProd_p3_matchingBookThickness, c3_boxProd_p3_maxDegree]
  decide

/-! ### Counterexample 2: $(C_3 \square C_3) \square K_{1,4}$ -/

private def starGraph4AdjBool (u v : Fin 5) : Bool :=
  u != v && (u == 0 || v == 0)

private lemma starGraph4_adj_iff (u v : Fin 5) :
    (starGraph (0 : Fin 5)).Adj u v ↔ starGraph4AdjBool u v = true := by
  rw [starGraph_adj]
  simp [starGraph4AdjBool]

private def starGraph4Buckets : List (List (Fin 5 × Fin 5)) :=
  [[(0, 1)], [(0, 2)], [(0, 3)], [(0, 4)]]

/-- The star graph `K_{1,4} = starGraph (0 : Fin 5)` is bipartite. -/
theorem starGraph4_isBipartite : (starGraph (0 : Fin 5)).IsBipartite :=
  IsBipartite.starGraph (0 : Fin 5)

/-- The maximum degree of `K_{1,4} = starGraph (0 : Fin 5)` is `4`. -/
theorem starGraph4_maxDegree : (starGraph (0 : Fin 5)).maxDegree = 4 := by
  have h0 : (starGraph (0 : Fin 5)).degree 0 = 4 := by simp [degree_starGraph_center]
  refine le_antisymm (maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_) ?_
  · by_cases hv : v = 0
    · rw [hv, h0]
    · rw [degree_starGraph_of_ne_center hv]
      decide
  · simpa [h0] using (starGraph (0 : Fin 5)).degree_le_maxDegree 0

/-- Identity spine ordering of `K_{1,4} = starGraph (0 : Fin 5)`. -/
def starGraph4Order : Fin 5 ≃ Fin (Fintype.card (Fin 5)) :=
  finCongr (Fintype.card_fin 5).symm

/-- Explicit `4`-page edge coloring of `K_{1,4} = starGraph (0 : Fin 5)`. -/
def starGraph4Coloring : (starGraph (0 : Fin 5)).EdgeLabeling (Fin 4) :=
  EdgeLabeling.mk (fun x y _ ↦ bucketCol starGraph4Buckets x y)
    (fun x y _ ↦ bucketCol_symm starGraph4Buckets x y)

/-- Explicit `4`-page matching book embedding of `K_{1,4} = starGraph (0 : Fin 5)`. -/
theorem starGraph4_isMatchingBookEmbedding :
    (starGraph (0 : Fin 5)).IsMatchingBookEmbedding 4 starGraph4Order starGraph4Coloring :=
  isMatchingBookEmbedding_of_buckets (Equiv.refl (Fin 5)) (Fintype.card_fin 5).symm
    (Equiv.refl (Fin 5)) starGraph4Buckets starGraph4AdjBool starGraph4_adj_iff
    rfl (by decide) (by decide) (by decide)

/-- The matching book thickness of `K_{1,4} = starGraph (0 : Fin 5)` is `4`. -/
theorem starGraph4_matchingBookThickness : (starGraph (0 : Fin 5)).matchingBookThickness = 4 := by
  refine le_antisymm
    (matchingBookThickness_le_of_isMatchingBookEmbedding starGraph4_isMatchingBookEmbedding) ?_
  have hlb := (starGraph (0 : Fin 5)).maxDegree_le_matchingBookThickness
  rwa [starGraph4_maxDegree] at hlb

/-- `K_{1,4} = starGraph (0 : Fin 5)` is dispersable. -/
theorem starGraph4_isDispersable : (starGraph (0 : Fin 5)).IsDispersable := by
  rw [isDispersable_iff, starGraph4_matchingBookThickness, starGraph4_maxDegree]

private def c3c3Star4OrdList : List (Fin 45) :=
  [ 0, 18, 38, 2, 20, 15, 26, 8, 44, 17, 29, 34, 35, 28, 32,
    31, 11, 30, 27, 33, 9, 37, 10, 19, 1, 42, 12, 21, 3, 39,
    40, 14, 4, 22, 13, 43, 7, 25, 16, 5, 41, 24, 6, 23, 36 ]

private def c3c3Star4PosList : List (Fin 45) :=
  [ 0, 24, 3, 28, 32, 39, 42, 36, 7, 20, 22, 16, 26, 34, 31,
    5, 38, 9, 1, 23, 4, 27, 33, 43, 41, 37, 6, 18, 13, 10,
    17, 15, 14, 19, 11, 12, 44, 21, 2, 29, 30, 40, 25, 35, 8 ]

private def c3c3Star4Buckets : List (List (Fin 45 × Fin 45)) :=
  [ [(0, 1), (2, 29), (3, 6), (4, 5), (7, 25), (8, 44), (13, 16), (15, 17),
     (18, 19), (21, 23), (27, 28), (30, 32), (33, 34), (36, 42), (37, 38), (40, 41)],
    [(0, 2), (1, 4), (3, 39), (5, 8), (6, 15), (7, 34), (9, 11), (10, 13),
     (12, 14), (16, 17), (19, 22), (20, 23), (24, 26), (27, 30), (32, 35), (37, 43)],
    [(0, 3), (1, 28), (2, 20), (4, 40), (5, 41), (6, 7), (8, 26), (10, 11),
     (12, 15), (18, 21), (22, 23), (24, 25), (27, 33), (29, 35), (31, 32), (36, 39), (42, 44)],
    [(0, 6), (1, 10), (2, 5), (3, 12), (4, 13), (7, 8), (14, 17), (15, 16),
     (18, 24), (25, 26), (30, 31), (33, 35), (37, 40), (38, 41), (39, 42), (43, 44)],
    [(0, 9), (1, 7), (2, 11), (3, 4), (5, 23), (6, 24), (8, 35), (10, 16),
     (12, 13), (19, 25), (21, 22), (28, 31), (30, 33), (36, 37), (42, 43)],
    [(0, 18), (1, 2), (3, 21), (4, 7), (5, 14), (6, 42), (8, 17), (9, 15),
     (19, 20), (27, 29), (31, 34), (36, 38), (39, 41)],
    [(0, 27), (1, 19), (2, 8), (3, 5), (4, 22), (6, 33), (7, 16), (9, 10),
     (11, 17), (13, 14), (20, 26), (21, 24), (28, 34), (29, 32), (38, 44), (40, 43)],
    [(0, 36), (1, 37), (2, 38), (3, 30), (4, 31), (5, 32), (6, 8), (7, 43),
     (9, 12), (11, 14), (18, 20), (22, 25), (23, 26), (28, 29), (34, 35), (39, 40), (41, 44)] ]

private def c3c3Star4AdjBool (u v : Fin 45) : Bool :=
  let x₁ := u.val % 3; let y₁ := (u.val / 3) % 3; let h₁ := u.val / 9
  let x₂ := v.val % 3; let y₂ := (v.val / 3) % 3; let h₂ := v.val / 9
  (x₁ != x₂ && y₁ == y₂ && h₁ == h₂) ||
    (x₁ == x₂ && y₁ != y₂ && h₁ == h₂) ||
    (x₁ == x₂ && y₁ == y₂ && h₁ != h₂ && (h₁ == 0 || h₂ == 0))

private lemma c3c3Star4_adj_iff (u v : Fin 45) :
    ((cycleGraph 3 □ cycleGraph 3) □ starGraph (0 : Fin 5)).Adj
        (prod335Equiv.symm u) (prod335Equiv.symm v) ↔
      c3c3Star4AdjBool u v = true := by
  rw [boxProd_adj, boxProd_adj, cycleGraph3_adj_iff, cycleGraph3_adj_iff, starGraph_adj]
  simp only [c3c3Star4AdjBool, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
    prod335Equiv_symm_fst_fst, prod335Equiv_symm_fst_snd, prod335Equiv_symm_snd,
    Prod.ext_iff, Fin.ext_iff, ne_eq]
  change _ ∨ (u.val / 9 ≠ v.val / 9 ∧ (u.val / 9 = 0 ∨ v.val / 9 = 0)) ∧
      (u.val % 3 = v.val % 3 ∧ (u.val / 3) % 3 = (v.val / 3) % 3) ↔ _
  tauto

/-- Explicit spine ordering of `(cycleGraph 3 □ cycleGraph 3) □ starGraph (0 : Fin 5)`
in `i + 3 * j + 9 * h` coordinates. -/
def c3c3Star4Order :
    ((Fin 3 × Fin 3) × Fin 5) ≃ Fin (Fintype.card ((Fin 3 × Fin 3) × Fin 5)) :=
  (prod335Equiv.trans
    (permOfFns (listLookupFin c3c3Star4PosList) (listLookupFin c3c3Star4OrdList)
      (by decide) (by decide))).trans
    (finCongr (by decide : 45 = Fintype.card ((Fin 3 × Fin 3) × Fin 5)))

/-- Explicit `8`-page edge coloring of `(cycleGraph 3 □ cycleGraph 3) □ starGraph (0 : Fin 5)`. -/
def c3c3Star4Coloring :
    ((cycleGraph 3 □ cycleGraph 3) □ starGraph (0 : Fin 5)).EdgeLabeling (Fin 8) :=
  EdgeLabeling.mk (fun x y _ ↦ bucketCol c3c3Star4Buckets (prod335Equiv x) (prod335Equiv y))
    (fun x y _ ↦ bucketCol_symm c3c3Star4Buckets (prod335Equiv x) (prod335Equiv y))

/-- Explicit `8`-page matching book embedding of
`(cycleGraph 3 □ cycleGraph 3) □ starGraph (0 : Fin 5)`. -/
theorem c3c3Star4_isMatchingBookEmbedding :
    ((cycleGraph 3 □ cycleGraph 3) □ starGraph (0 : Fin 5)).IsMatchingBookEmbedding
      8 c3c3Star4Order c3c3Star4Coloring :=
  isMatchingBookEmbedding_of_buckets prod335Equiv
    (by decide : 45 = Fintype.card ((Fin 3 × Fin 3) × Fin 5))
    (permOfFns (listLookupFin c3c3Star4PosList) (listLookupFin c3c3Star4OrdList)
      (by decide) (by decide))
    c3c3Star4Buckets c3c3Star4AdjBool c3c3Star4_adj_iff
    rfl (by decide) (by decide) (by decide)

/-- The maximum degree of `(cycleGraph 3 □ cycleGraph 3) □ starGraph (0 : Fin 5)` is `8`. -/
theorem c3_c3_star4_maxDegree
    [DecidableRel ((cycleGraph 3 □ cycleGraph 3) □ starGraph (0 : Fin 5)).Adj] :
    ((cycleGraph 3 □ cycleGraph 3) □ starGraph (0 : Fin 5)).maxDegree = 8 := by
  classical
  rw [maxDegree_boxProd, maxDegree_boxProd, cycleGraph3_maxDegree, starGraph4_maxDegree]

/-- The matching book thickness of `(cycleGraph 3 □ cycleGraph 3) □ starGraph (0 : Fin 5)`
is `8`. -/
theorem c3_c3_star4_matchingBookThickness :
    ((cycleGraph 3 □ cycleGraph 3) □ starGraph (0 : Fin 5)).matchingBookThickness = 8 := by
  classical
  refine le_antisymm
    (matchingBookThickness_le_of_isMatchingBookEmbedding c3c3Star4_isMatchingBookEmbedding) ?_
  rw [← c3_c3_star4_maxDegree]
  exact ((cycleGraph 3 □ cycleGraph 3) □ starGraph (0 : Fin 5)).maxDegree_le_matchingBookThickness

/-- `(cycleGraph 3 □ cycleGraph 3) □ starGraph (0 : Fin 5)` is dispersable. -/
theorem c3_c3_star4_isDispersable
    [DecidableRel ((cycleGraph 3 □ cycleGraph 3) □ starGraph (0 : Fin 5)).Adj] :
    ((cycleGraph 3 □ cycleGraph 3) □ starGraph (0 : Fin 5)).IsDispersable := by
  rw [isDispersable_iff, c3_c3_star4_matchingBookThickness, c3_c3_star4_maxDegree]

/-- `(cycleGraph 3 □ cycleGraph 3) □ starGraph (0 : Fin 5)` is not nearly dispersable
(`mbt = 8 ≠ 9`). -/
theorem c3_c3_star4_not_isNearlyDispersable
    [DecidableRel ((cycleGraph 3 □ cycleGraph 3) □ starGraph (0 : Fin 5)).Adj] :
    ¬ ((cycleGraph 3 □ cycleGraph 3) □ starGraph (0 : Fin 5)).IsNearlyDispersable := by
  rw [isNearlyDispersable_iff, c3_c3_star4_matchingBookThickness, c3_c3_star4_maxDegree]
  decide

/-! ### Formal refutations of the unregularized product claims -/

section Refutations

/-- Disproof of the unregularized prose product claim: there exist nonempty finite graphs `G`
(nearly dispersable) and `H` (bipartite and dispersable) such that `G □ H` is not nearly
dispersable, witnessed by `G = cycleGraph 3` and `H = pathGraph 3`. -/
theorem not_prose_nearly_dispersable_boxProd :
    ¬ ∀ (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
      (G : SimpleGraph V) (H : SimpleGraph W)
      [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj],
      G.IsNearlyDispersable → H.IsBipartite → H.IsDispersable → (G □ H).IsNearlyDispersable := by
  intro h
  classical
  exact c3_boxProd_p3_not_isNearlyDispersable
    (h (Fin 3) (Fin 3) (cycleGraph 3) (pathGraph 3)
      isNearlyDispersable_cycleGraph_three pathGraph3_isBipartite pathGraph3_isDispersable)

/-- Disproof of the literal left-associated triple product claim: there exist a nonempty finite
bipartite dispersable graph `H` and parameters `m ∈ {3, 5}`, `n ≥ 3` odd such that
`(cycleGraph m □ cycleGraph n) □ H` is not nearly dispersable, witnessed by `m = n = 3` and
`H = starGraph (0 : Fin 5)`. -/
theorem not_corollary_3_4 :
    ¬ ∀ (W : Type) [Fintype W] [Nonempty W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.IsBipartite → H.IsDispersable →
      ∀ (m n : ℕ) [DecidableRel ((cycleGraph m □ cycleGraph n) □ H).Adj],
        (m = 3 ∨ m = 5) → 3 ≤ n → Odd n →
          ((cycleGraph m □ cycleGraph n) □ H).IsNearlyDispersable := by
  intro h
  classical
  exact c3_c3_star4_not_isNearlyDispersable
    (h (Fin 5) (starGraph (0 : Fin 5)) starGraph4_isBipartite starGraph4_isDispersable
      3 3 (Or.inl rfl) (le_refl 3) ⟨1, rfl⟩)

/-- Disproof of the literal right-associated triple product claim, obtained via `boxProdAssoc`
from `c3_c3_star4_not_isNearlyDispersable`. -/
theorem not_corollary_3_4_right :
    ¬ ∀ (W : Type) [Fintype W] [Nonempty W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.IsBipartite → H.IsDispersable →
      ∀ (m n : ℕ) [DecidableRel (cycleGraph m □ (cycleGraph n □ H)).Adj],
        (m = 3 ∨ m = 5) → 3 ≤ n → Odd n →
          (cycleGraph m □ (cycleGraph n □ H)).IsNearlyDispersable := by
  intro h
  classical
  have hright : (cycleGraph 3 □ (cycleGraph 3 □ starGraph (0 : Fin 5))).IsNearlyDispersable :=
    h (Fin 5) (starGraph (0 : Fin 5)) starGraph4_isBipartite starGraph4_isDispersable
      3 3 (Or.inl rfl) (le_refl 3) ⟨1, rfl⟩
  have hleft : ((cycleGraph 3 □ cycleGraph 3) □ starGraph (0 : Fin 5)).IsNearlyDispersable :=
    (SimpleGraph.boxProdAssoc (cycleGraph 3) (cycleGraph 3)
      (starGraph (0 : Fin 5))).isNearlyDispersable_iff.mpr hright
  exact c3_c3_star4_not_isNearlyDispersable hleft

end Refutations

end Papers.arxiv_2108_11839

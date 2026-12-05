module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Sanitt, John Talbot, "The density
   Tur\'an problem for hypergraphs", arXiv:2108.13709, https://arxiv.org/abs/2108.13709.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePath.GenDyck
public import PaperLib.Combinatorics.LatticePath.GenDyckDescent
public import Papers.arxiv_2108_13709.LowerBound

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Algorithm (A), Entropy Compression, and First Main Bound (`arXiv:2108.13709`)

Formalization of Algorithm (A) (`AlgAState`, `algAStep`, `algARun`), its invariant and backward
reconstruction (`algARun_invariant`, `algARun_injective`), projection onto height- and
descent-bounded generalized `(k - 1)`-Dyck paths (`stepsOfRecords`, `algADyckPath`,
`algADyckPath_isHeightBounded`, `algADyckPath_isDescentBounded`), counting inequality
(`algA_counting_ineq`), growth constant `algAConst`, and the first bound of Theorem `main:thm`
(`criticalEdgeDensity_le_of_algA`) from Section 4 of Adam Sanitt and John Talbot, *"The density
Turán problem for hypergraphs"* (`arXiv:2108.13709`).

## Main declarations

- **Algorithm (A) state machine and reconstruction**: `Papers.arxiv_2108_13709.AlgAState`,
  `Papers.arxiv_2108_13709.algAInit`, `Papers.arxiv_2108_13709.algAReplay`,
  `Papers.arxiv_2108_13709.algAStep`, `Papers.arxiv_2108_13709.algARun`,
  `Papers.arxiv_2108_13709.algAStep_spec`, `Papers.arxiv_2108_13709.algARun_invariant`,
  `Papers.arxiv_2108_13709.algARun_injective`.
- **Dyck-path projection and bounds**: `Papers.arxiv_2108_13709.stepsOfRecords`,
  `Papers.arxiv_2108_13709.algADyckPath`,
  `Papers.arxiv_2108_13709.algADyckPath_isHeightBounded`,
  `Papers.arxiv_2108_13709.algADyckPath_isDescentBounded`.
- **Counting inequality and first main bound**: `Papers.arxiv_2108_13709.algA_counting_ineq`,
  `Papers.arxiv_2108_13709.algAConst`, `Papers.arxiv_2108_13709.algAConst_lt_gammaConst`,
  `Papers.arxiv_2108_13709.algAConst_lt_mul_exp`,
  `Papers.arxiv_2108_13709.criticalEdgeDensity_le_of_algA`.

## Source correspondence

- `arxiv.tex`:
  - Section `proof:sec` (lines 225–276): `AlgAState`, `algAStep`, `algARun`, `algARun_invariant`,
    `algARun_injective`.
  - Section `proof:sec` (lines 280–305) & Section 1, Theorem `main:thm` (lines 99–101, 105):
    `algADyckPath`, `algADyckPath_isHeightBounded`, `algADyckPath_isDescentBounded`,
    `algA_counting_ineq`, `algAConst`, `algAConst_lt_gammaConst`, `algAConst_lt_mul_exp`,
    `criticalEdgeDensity_le_of_algA`.

## Formalization Notes

- `arxiv.tex` line 274 (`r_t ≠ 1`) writes `P_{t-1} = P_t ∪ r_t`,
  omitting removal of `w_{z_t}^{i_t}`; the exact identity is `(P_t ∪ r_t) \ {w_{z_t}^{i_t}}`.
-/

public section

namespace Papers.arxiv_2108_13709

open Finset Function Combinatorics TauCeti TauCeti.UniformHypergraph

/-! ### Partial transversal step helpers -/

section PartialTransversalHelpers

variable {V : Type*} [DecidableEq V] {A : V → Type*} [∀ v, DecidableEq (A v)]

private lemma insert_filter_eq_singleton {P : Finset (Σ v, A v)} {i : V}
    (hi : i ∉ P.image Sigma.fst) (z : A i) : (insert ⟨i, z⟩ P).filter (·.1 = i) = {⟨i, z⟩} := by
  ext x; simp only [mem_filter, mem_insert, mem_singleton]; exact ⟨fun ⟨hx, h⟩ ↦
    hx.elim id fun hp ↦ absurd (h ▸ mem_image_of_mem _ hp) hi, fun h ↦ ⟨Or.inl h, h ▸ rfl⟩⟩

private lemma insert_card_filter_le_one {P : Finset (Σ v, A v)}
    (hP : ∀ v : V, #(P.filter (·.1 = v)) ≤ 1) {i : V} (hi : i ∉ P.image Sigma.fst) (z : A i)
    (v : V) : #((insert ⟨i, z⟩ P).filter (·.1 = v)) ≤ 1 := by
  by_cases hvi : v = i; · subst hvi; rw [insert_filter_eq_singleton hi z, card_singleton]
  rw [filter_insert, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hvi]; exact hP v

private lemma filter_mem_edge_spec {k : ℕ} {H : UniformHypergraph k V}
    {G : UniformHypergraph k (Σ v, A v)} {P : Finset (Σ v, A v)}
    (hP : IsPartialTransversal H G P) {i : V} (hi : i ∉ P.image Sigma.fst) (z : A i)
    {e : Finset V} (he : e ∈ H.edges) (hesub : e ⊆ (insert ⟨i, z⟩ P).image Sigma.fst)
    (henot : (insert ⟨i, z⟩ P).filter (·.1 ∈ e) ∉ G.edges) :
    let P' := insert ⟨i, z⟩ P; let R := P'.filter (·.1 ∈ e)
    i ∈ e ∧ R.image Sigma.fst = e ∧ #R = k ∧ (P' \ R).image Sigma.fst = P.image Sigma.fst \ e ∧
      i ∉ (P' \ R).image Sigma.fst ∧ IsPartialTransversal H G (P' \ R) ∧
      #(P' \ R) + k = #P + 1 ∧ ((P' \ R) ∪ R).erase ⟨i, z⟩ = P ∧
      R.filter (·.1 = i) = {⟨i, z⟩} := by
  intro P' R
  have hie : i ∈ e := by_contra fun hni ↦ henot ((show P'.filter (·.1 ∈ e) = P.filter (·.1 ∈ e)
    by rw [filter_insert]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hni) ▸
    (isPartialTransversal_iff.mp hP).2 e he fun v hv ↦ (mem_insert.mp (image_insert Sigma.fst
      ⟨i, z⟩ P ▸ hesub hv)).resolve_left fun h ↦ hni (by subst h; exact hv))
  have hRi : R.image Sigma.fst = e := ext fun v ↦ by
    simp only [R, mem_image, mem_filter]; exact ⟨fun ⟨_, ⟨_, h⟩, h'⟩ ↦ h' ▸ h, fun h ↦
      let ⟨x, hx, hx'⟩ := mem_image.mp (hesub h); ⟨x, ⟨hx, hx'.symm ▸ h⟩, hx'⟩⟩
  have hRc : #R = k := by rw [← card_image_of_injOn ((forall_card_filter_le_one_iff_injOn.mp
    (insert_card_filter_le_one (isPartialTransversal_iff.mp hP).1 hi z)).mono
    (filter_subset _ _)), hRi, H.edge_card e he]
  have hsimg : (P' \ R).image Sigma.fst = P.image Sigma.fst \ e := ext fun v ↦ by
    simp only [mem_image, mem_sdiff, R, mem_filter, P', mem_insert]
    exact ⟨fun ⟨x, ⟨hx, hne⟩, hv⟩ ↦ hx.elim (fun h ↦ absurd hie fun h' ↦ hne ⟨Or.inl h, h ▸ h'⟩)
      fun hxP ↦ ⟨⟨x, hxP, hv⟩, fun h ↦ hne ⟨Or.inr hxP, hv.symm ▸ h⟩⟩,
      fun ⟨⟨x, hxP, hv⟩, hne⟩ ↦ ⟨x, ⟨Or.inr hxP, fun h ↦ hne (hv ▸ h.2)⟩, hv⟩⟩
  have hnot : (⟨i, z⟩ : Σ v, A v) ∉ P := fun hm ↦ hi (mem_image_of_mem Sigma.fst hm)
  exact ⟨hie, hRi, hRc, hsimg, fun hm ↦ (mem_sdiff.mp (hsimg ▸ hm)).2 hie, hP.subset fun x hx ↦
    (mem_insert.mp (mem_sdiff.mp hx).1).resolve_left fun h ↦ (mem_sdiff.mp hx).2
      (mem_filter.mpr ⟨h ▸ mem_insert_self ⟨i, z⟩ P, h ▸ hie⟩),
    hRc ▸ (card_sdiff_add_card_eq_card (filter_subset _ P')).trans (card_insert_of_notMem hnot),
    by rw [sdiff_union_of_subset (filter_subset _ _), erase_insert hnot],
    by rw [filter_filter, filter_congr fun x _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hie, h⟩⟩]
       exact insert_filter_eq_singleton hi z⟩

end PartialTransversalHelpers

/-! ### Algorithm (A) state machine and execution -/

/-- State of Algorithm (A): current partial `H`-transversal `P` and active index `i : V`. -/
@[ext] structure AlgAState (V : Type*) (n : ℕ) where
  /-- Current partial `H`-transversal. -/
  P : Finset (Σ _ : V, Fin n)
  /-- Active vertex class index in `V` to extend next. -/
  i : V
  deriving DecidableEq

/-- Initial state of Algorithm (A): empty partial transversal and minimum vertex of `V`. -/
def algAInit (V : Type*) [Fintype V] [LinearOrder V] [Nonempty V] (n : ℕ) : AlgAState V n :=
  ⟨∅, Finset.univ.min' Finset.univ_nonempty⟩

/-- Definitional unfolding of `algAInit`. -/
lemma algAInit_def (V : Type*) [Fintype V] [LinearOrder V] [Nonempty V] (n : ℕ) :
    algAInit V n = ⟨∅, Finset.univ.min' Finset.univ_nonempty⟩ := by rfl

/-- Forward replay step updating `(π_H(P), i)` from step record `r_t`. -/
def algAReplayStep {V : Type*} [Fintype V] [LinearOrder V] (S : Finset V) (i : V) {n : ℕ} :
    Option (Finset (Σ _ : V, Fin n)) → Finset V × V
  | none => let S' := insert i S
    (S', if h : (Finset.univ \ S').Nonempty then (Finset.univ \ S').min' h else i)
  | some R => (S \ R.image Sigma.fst, i)

/-- Unfolding of `algAReplayStep` on `none`. -/
@[simp] lemma algAReplayStep_none {V : Type*} [Fintype V] [LinearOrder V] (S : Finset V)
    (i : V) (n : ℕ) :
    algAReplayStep S i (none : Option (Finset (Σ _ : V, Fin n))) =
      let S' := insert i S
      (S', if h : (Finset.univ \ S').Nonempty then (Finset.univ \ S').min' h else i) := by
  rfl

/-- Unfolding of `algAReplayStep` on `some R`. -/
@[simp] lemma algAReplayStep_some {V : Type*} [Fintype V] [LinearOrder V] (S : Finset V)
    (i : V) {n : ℕ} (R : Finset (Σ _ : V, Fin n)) :
    algAReplayStep S i (some R) = (S \ R.image Sigma.fst, i) := by rfl

/-- Forward replay reconstructing `(π_H(P_m), i_{m+1})` purely from `(r_t)_{t=0}^{m-1}`. -/
def algAReplay (V : Type*) [Fintype V] [LinearOrder V] [Nonempty V] (n : ℕ) :
    (m : ℕ) → (Fin m → Option (Finset (Σ _ : V, Fin n))) → Finset V × V
  | 0, _ => (∅, Finset.univ.min' Finset.univ_nonempty)
  | m + 1, r => let p := algAReplay V n m (Fin.init r); algAReplayStep p.1 p.2 (r (Fin.last m))

/-- Definitional unfolding of `algAReplay` at step `0`. -/
@[simp] lemma algAReplay_zero (V : Type*) [Fintype V] [LinearOrder V] [Nonempty V] (n : ℕ)
    (r : Fin 0 → Option (Finset (Σ _ : V, Fin n))) :
    algAReplay V n 0 r = (∅, Finset.univ.min' Finset.univ_nonempty) := by rfl

/-- Definitional unfolding of `algAReplay` at step `m + 1`. -/
@[simp] lemma algAReplay_succ (V : Type*) [Fintype V] [LinearOrder V] [Nonempty V] (n : ℕ)
    (m : ℕ) (r : Fin (m + 1) → Option (Finset (Σ _ : V, Fin n))) :
    algAReplay V n (m + 1) r = algAReplayStep (algAReplay V n m (Fin.init r)).1
      (algAReplay V n m (Fin.init r)).2 (r (Fin.last m)) := by rfl

section AlgorithmARun

variable {k : ℕ} {V : Type*} [Fintype V] [LinearOrder V]

private def algAStepNextIdx {n : ℕ} (P' : Finset (Σ _ : V, Fin n)) (fallback : V) : V :=
  if h : (Finset.univ \ P'.image Sigma.fst).Nonempty then
    (Finset.univ \ P'.image Sigma.fst).min' h else fallback

/-- One iteration of Algorithm (A) consuming `z : Fin n`, returning the next state and record. -/
noncomputable def algAStep {n : ℕ} (H : UniformHypergraph k V)
    (G : UniformHypergraph k (Σ _ : V, Fin n)) (st : AlgAState V n) (z : Fin n) :
    AlgAState V n × Option (Finset (Σ _ : V, Fin n)) := by
  classical
  let P' := insert ⟨st.i, z⟩ st.P
  exact if IsPartialTransversal H G P' then (⟨P', algAStepNextIdx P' st.i⟩, none)
  else if h : ∃ e ∈ H.edges, e ⊆ P'.image Sigma.fst ∧ P'.filter (·.1 ∈ e) ∉ G.edges then
    let R := P'.filter (·.1 ∈ h.choose); (⟨P' \ R, st.i⟩, some R) else (st, none)

/-- `s`-step execution of Algorithm (A) on `z : Fin s → Fin n`. -/
noncomputable def algARun [Nonempty V] {n : ℕ} (H : UniformHypergraph k V)
    (G : UniformHypergraph k (Σ _ : V, Fin n)) :
    (s : ℕ) → (Fin s → Fin n) → AlgAState V n × (Fin s → Option (Finset (Σ _ : V, Fin n)))
  | 0, _ => (algAInit V n, Fin.elim0)
  | s + 1, z => let p := algARun H G s (Fin.init z); let st := algAStep H G p.1 (z (Fin.last s))
    (st.1, Fin.snoc p.2 st.2)

/-- Unfolding of `algARun` at step `0`. -/
@[simp] lemma algARun_zero [Nonempty V] {n : ℕ} (H : UniformHypergraph k V)
    (G : UniformHypergraph k (Σ _ : V, Fin n)) (z : Fin 0 → Fin n) :
    algARun H G 0 z = (algAInit V n, Fin.elim0) := by rfl

/-- Unfolding of `algARun` at step `s + 1`. -/
@[simp] lemma algARun_succ [Nonempty V] {n : ℕ} (H : UniformHypergraph k V)
    (G : UniformHypergraph k (Σ _ : V, Fin n)) (s : ℕ) (z : Fin (s + 1) → Fin n) :
    algARun H G (s + 1) z =
      let p := algARun H G s (Fin.init z); let st := algAStep H G p.1 (z (Fin.last s))
      (st.1, Fin.snoc p.2 st.2) := by rfl

/-- Characterization of `algAStep` when `insert ⟨st.i, z⟩ st.P` is a partial transversal. -/
theorem algAStep_none_of_isPartialTransversal {n : ℕ} {H : UniformHypergraph k V}
    {G : UniformHypergraph k (Σ _ : V, Fin n)} {st : AlgAState V n} {z : Fin n}
    (hP' : IsPartialTransversal H G (insert ⟨st.i, z⟩ st.P)) :
    (algAStep H G st z).1.P = insert ⟨st.i, z⟩ st.P ∧ (algAStep H G st z).2 = none := by
  classical
  dsimp only [algAStep]
  split_ifs
  exact ⟨rfl, rfl⟩

/-- When `st.P` is a partial transversal with `st.i ∉ st.P.image Sigma.fst` and
`insert ⟨st.i, z⟩ st.P` fails to be a partial transversal, `algAStep` emits `some R`. -/
theorem algAStep_ne_none_of_not_isPartialTransversal {n : ℕ} {H : UniformHypergraph k V}
    {G : UniformHypergraph k (Σ _ : V, Fin n)} {st : AlgAState V n}
    (hP : IsPartialTransversal H G st.P) (hi : st.i ∉ st.P.image Sigma.fst) {z : Fin n}
    (hnot : ¬ IsPartialTransversal H G (insert ⟨st.i, z⟩ st.P)) :
    (algAStep H G st z).2 ≠ none := by
  classical
  let P' := insert ⟨st.i, z⟩ st.P
  have hbad : ∃ e ∈ H.edges, e ⊆ P'.image Sigma.fst ∧ P'.filter (·.1 ∈ e) ∉ G.edges := by
    rw [isPartialTransversal_iff] at hnot; push Not at hnot
    exact hnot (insert_card_filter_le_one (isPartialTransversal_iff.mp hP).1 hi z)
  dsimp only [algAStep]
  split_ifs
  simp

/-- One-step invariant and backward-reconstruction specification for Algorithm (A). -/
theorem algAStep_spec {n : ℕ} {H : UniformHypergraph k V}
    {G : UniformHypergraph k (Σ _ : V, Fin n)} (hG : IsBlowUp H (fun _ ↦ Fin n) G)
    (hfree : ¬ HasTransversal H (fun _ ↦ Fin n) G) {st : AlgAState V n}
    (hP : IsPartialTransversal H G st.P) (hi : st.i ∉ st.P.image Sigma.fst) (z : Fin n) :
    let res := algAStep H G st z
    IsPartialTransversal H G res.1.P ∧ res.1.i ∉ res.1.P.image Sigma.fst ∧
      algAReplayStep (st.P.image Sigma.fst) st.i res.2 = (res.1.P.image Sigma.fst, res.1.i) ∧
      (res.2 = none → #res.1.P = #st.P + 1 ∧ res.1.P.filter (·.1 = st.i) = {⟨st.i, z⟩} ∧
        st.P = res.1.P.erase ⟨st.i, z⟩) ∧
      (∀ R, res.2 = some R → res.1.i = st.i ∧
        R ∈ (uniformCompleteBlowUp H n).edges \ G.edges ∧ st.i ∈ R.image Sigma.fst ∧
        R.image Sigma.fst ⊆ insert st.i (st.P.image Sigma.fst) ∧
        R.filter (·.1 = st.i) = {⟨st.i, z⟩} ∧
        res.1.P.image Sigma.fst = st.P.image Sigma.fst \ R.image Sigma.fst ∧
        st.P = (res.1.P ∪ R).erase ⟨st.i, z⟩ ∧ #res.1.P + k = #st.P + 1) := by
  classical
  intro res; let P' := insert ⟨st.i, z⟩ st.P
  by_cases hP' : IsPartialTransversal H G P'
  · have hne : (univ \ P'.image Sigma.fst).Nonempty := nonempty_iff_ne_empty.mpr fun he ↦
      image_fst_ne_univ_of_not_hasTransversal hG hfree hP'
        (eq_univ_iff_forall.mpr fun v ↦ sdiff_eq_empty_iff_subset.mp he (mem_univ v))
    have hnot : (⟨st.i, z⟩ : Σ _ : V, Fin n) ∉ st.P := fun hm ↦ hi (mem_image_of_mem _ hm)
    rw [show res = (⟨P', algAStepNextIdx P' st.i⟩, none) by
      dsimp only [res, algAStep]; split_ifs with h1 <;> [rfl; exact absurd hP' h1]]
    exact ⟨hP', by rw [algAStepNextIdx]; split_ifs; exact (mem_sdiff.mp (min'_mem _ hne)).2,
      by simp [algAReplayStep, algAStepNextIdx, P', image_insert], fun _ ↦
      ⟨card_insert_of_notMem hnot, insert_filter_eq_singleton hi z, (erase_insert hnot).symm⟩,
      fun _ hR ↦ by simp at hR⟩
  · have hbad : ∃ e ∈ H.edges, e ⊆ P'.image Sigma.fst ∧ P'.filter (·.1 ∈ e) ∉ G.edges := by
      rw [isPartialTransversal_iff] at hP'; push Not at hP'
      exact hP' (insert_card_filter_le_one (isPartialTransversal_iff.mp hP).1 hi z)
    obtain ⟨he, hesub, henot⟩ := hbad.choose_spec
    obtain ⟨_, hRi, hRc, hsimg, hinot, hPTs, hcsum, hback, hRfilt⟩ :=
      filter_mem_edge_spec hP hi z he hesub henot
    rw [show res = (⟨P' \ P'.filter (·.1 ∈ hbad.choose), st.i⟩,
        some (P'.filter (·.1 ∈ hbad.choose))) by
      dsimp only [res, algAStep]; split_ifs with h1 <;> [exact absurd h1 hP'; rfl]]
    refine ⟨hPTs, hinot, by dsimp only [algAReplayStep]; rw [hsimg, hRi],
      fun h ↦ by simp at h, fun R hR ↦ ?_⟩; obtain rfl := Option.some.inj hR
    exact ⟨rfl, mem_sdiff.mpr ⟨mem_uniformCompleteBlowUp_edges_iff.mpr ⟨hRc,
      by rw [hRi, H.edge_card _ he], by rwa [hRi]⟩, henot⟩, by rwa [hRi],
      by rw [hRi, ← image_insert Sigma.fst ⟨st.i, z⟩ st.P]; exact hesub, hRfilt,
      by rw [hsimg, hRi], hback.symm, hcsum⟩

/-- Loop invariant for Algorithm (A): `P_s` is a partial `H`-transversal, `i_s ∉ π_H(P_s)`, and
`algAReplay` tracks `(π_H(P_s), i_s)`. -/
theorem algARun_invariant [Nonempty V] {n : ℕ} {H : UniformHypergraph k V}
    {G : UniformHypergraph k (Σ _ : V, Fin n)} (hk : 1 ≤ k)
    (hG : IsBlowUp H (fun _ ↦ Fin n) G) (hfree : ¬ HasTransversal H (fun _ ↦ Fin n) G) :
    ∀ (s : ℕ) (z : Fin s → Fin n), IsPartialTransversal H G (algARun H G s z).1.P ∧
      (algARun H G s z).1.i ∉ (algARun H G s z).1.P.image Sigma.fst ∧
      algAReplay V n s (algARun H G s z).2 =
        ((algARun H G s z).1.P.image Sigma.fst, (algARun H G s z).1.i)
  | 0, _ => ⟨isPartialTransversal_empty H G hk, by simp [algARun, algAInit_def], rfl⟩
  | s + 1, z => by
    obtain ⟨hP, hi, hrep⟩ := algARun_invariant hk hG hfree s (Fin.init z)
    have hs := algAStep_spec hG hfree hP hi (z (Fin.last s)); dsimp only [algARun]
    rw [algAReplay_succ, Fin.init_snoc, Fin.snoc_last, hrep]; exact ⟨hs.1, hs.2.1, hs.2.2.1⟩

/-- **Injectivity of Algorithm (A)**: on any `H`-free uniform blow-up `G`, the input sequence
`z : Fin s → Fin n` is uniquely determined by `(P_s, (r_t)_{t=0}^{s-1})`. -/
theorem algARun_injective [Nonempty V] {n : ℕ} {H : UniformHypergraph k V}
    {G : UniformHypergraph k (Σ _ : V, Fin n)} (hk : 1 ≤ k)
    (hG : IsBlowUp H (fun _ ↦ Fin n) G) (hfree : ¬ HasTransversal H (fun _ ↦ Fin n) G) :
    ∀ (s : ℕ) {z₁ z₂ : Fin s → Fin n},
      (algARun H G s z₁).1.P = (algARun H G s z₂).1.P →
      (algARun H G s z₁).2 = (algARun H G s z₂).2 → z₁ = z₂
  | 0, z₁, z₂, _, _ => Subsingleton.elim z₁ z₂
  | s + 1, z₁, z₂, hP_eq, hr_eq => by
    dsimp only [algARun] at hP_eq hr_eq
    set p₁ := algARun H G s (Fin.init z₁); set p₂ := algARun H G s (Fin.init z₂)
    set x₁ := z₁ (Fin.last s); set x₂ := z₂ (Fin.last s)
    obtain ⟨hr_init, hr_last⟩ := Fin.snoc_injective2 hr_eq
    have hi₁ := algARun_invariant hk hG hfree s (Fin.init z₁)
    have hi₂ := algARun_invariant hk hG hfree s (Fin.init z₂)
    have hi_eq : p₁.1.i = p₂.1.i := congrArg Prod.snd (hi₁.2.2.symm.trans (hr_init ▸ hi₂.2.2))
    have hs₁ := algAStep_spec hG hfree hi₁.1 hi₁.2.1 x₁
    have hs₂ := algAStep_spec hG hfree hi₂.1 hi₂.2.1 x₂
    have of_filt : ∀ {S : Finset (Σ _ : V, Fin n)}, S.filter (·.1 = p₁.1.i) = {⟨p₁.1.i, x₁⟩} →
        S.filter (·.1 = p₂.1.i) = {⟨p₂.1.i, x₂⟩} → x₁ = x₂ := fun h₁ h₂ ↦ by
      have hm := h₁ ▸ mem_singleton_self (⟨p₁.1.i, x₁⟩ : Σ _ : V, Fin n)
      rw [hi_eq, h₂, mem_singleton, Sigma.ext_iff] at hm; exact eq_of_heq hm.2
    have ⟨hz, hPp⟩ : x₁ = x₂ ∧ p₁.1.P = p₂.1.P := by
      cases hr₁ : (algAStep H G p₁.1 x₁).2 with
      | none =>
        obtain ⟨_, hf₁, hb₁⟩ := hs₁.2.2.2.1 hr₁
        obtain ⟨_, hf₂, hb₂⟩ := hs₂.2.2.2.1 (hr_last.symm.trans hr₁)
        have hx := of_filt hf₁ (hP_eq ▸ hf₂); exact ⟨hx, by rw [hb₁, hb₂, hP_eq, hi_eq, hx]⟩
      | some R =>
        obtain ⟨_, _, _, _, hf₁, _, hb₁, _⟩ := hs₁.2.2.2.2 R hr₁
        obtain ⟨_, _, _, _, hf₂, _, hb₂, _⟩ := hs₂.2.2.2.2 R (hr_last.symm.trans hr₁)
        have hx := of_filt hf₁ hf₂; exact ⟨hx, by rw [hb₁, hb₂, hP_eq, hi_eq, hx]⟩
    exact funext <| Fin.lastCases hz (congrFun (algARun_injective hk hG hfree s hPp hr_init))

end AlgorithmARun

/-! ### Generalized Dyck path projection and descent bound -/

/-- Lattice step sequence `(r_t^\circ)` associated with an Algorithm (A) record sequence `r`. -/
def stepsOfRecords {s : ℕ} {α : Type*} (r : Fin s → Option α) : Fin s → GenDyckStep :=
  fun t ↦ if (r t).isNone then .rise else .fall

/-- Definitional unfolding of `stepsOfRecords`. -/
lemma stepsOfRecords_def {s : ℕ} {α : Type*} (r : Fin s → Option α) (t : Fin s) :
    stepsOfRecords r t = if (r t).isNone then .rise else .fall := by rfl

private abbrev prefixOf {α : Type*} {s : ℕ} (r : Fin s → α) (t : ℕ) (ht : t ≤ s) : Fin t → α :=
  fun i ↦ r (Fin.castLE ht i)

section DyckRun

variable {k : ℕ} {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]

private lemma algARun_prefix_eq {n : ℕ} (H : UniformHypergraph k V)
    (G : UniformHypergraph k (Σ _ : V, Fin n)) : ∀ {s j : ℕ} (hj : j ≤ s) (z : Fin s → Fin n)
    (t : Fin j), (algARun H G j (prefixOf z j hj)).2 t = (algARun H G s z).2 (Fin.castLE hj t)
  | 0, _, hj, _, t => (Nat.le_zero.mp hj ▸ Fin.elim0) t
  | s + 1, j, hj, z, t => (eq_or_lt_of_le hj).elim (fun h ↦ by subst h; rfl) fun hlt ↦ by
    have hj' : j ≤ s := Nat.lt_succ_iff.mp hlt; rw [algARun]; dsimp only
    rw [show Fin.castLE hj t = (Fin.castLE hj' t).castSucc from rfl, Fin.snoc_castSucc]
    exact algARun_prefix_eq H G hj' (Fin.init z) t

private lemma algARun_entry_eq {n : ℕ} (H : UniformHypergraph k V)
    (G : UniformHypergraph k (Σ _ : V, Fin n)) {s t : ℕ} (ht : t < s) (z : Fin s → Fin n) :
    (algARun H G s z).2 ⟨t, ht⟩ =
      (algAStep H G (algARun H G t (prefixOf z t ht.le)).1 (z ⟨t, ht⟩)).2 := by
  have h := algARun_prefix_eq H G ht z (Fin.last t); dsimp only [algARun] at h
  rw [Fin.snoc_last] at h; exact h.symm

private lemma algARun_prefixSum_eq {n : ℕ} {H : UniformHypergraph k V}
    {G : UniformHypergraph k (Σ _ : V, Fin n)} (hk : 1 ≤ k)
    (hG : IsBlowUp H (fun _ ↦ Fin n) G) (hfree : ¬ HasTransversal H (fun _ ↦ Fin n) G)
    {s : ℕ} (z : Fin s → Fin n) : ∀ (j : ℕ) (hj : j ≤ s),
      (∑ i : Fin s, if (i : ℕ) < j then
          stepDelta (k - 1) (stepsOfRecords (algARun H G s z).2 i) else 0) =
        ((algARun H G j (prefixOf z j hj)).1.P.card : ℤ)
  | 0, _ => by simp [algARun, algAInit_def]
  | j + 1, hj => by
    have hj' : j ≤ s := Nat.le_of_succ_le hj
    let f : Fin s → ℤ := fun i ↦ stepDelta (k - 1) (stepsOfRecords (algARun H G s z).2 i)
    rw [show (∑ i : Fin s, if (i : ℕ) < j + 1 then f i else 0) =
        (∑ i : Fin s, if (i : ℕ) < j then f i else 0) + f ⟨j, hj⟩ by
      rw [show f ⟨j, hj⟩ = ∑ i : Fin s, if i = ⟨j, hj⟩ then f i else 0 by simp, ← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ by split_ifs <;> simp_all [Fin.ext_iff] <;> omega,
      algARun_prefixSum_eq hk hG hfree z j hj']
    have hinv := algARun_invariant hk hG hfree j (prefixOf z j hj')
    have hstep := algAStep_spec hG hfree hinv.1 hinv.2.1 (z ⟨j, hj⟩)
    dsimp only [f, algARun]
    rw [show Fin.init (prefixOf z (j + 1) hj) = prefixOf z j hj' from rfl,
      show prefixOf z (j + 1) hj (Fin.last j) = z ⟨j, hj⟩ from rfl,
      stepsOfRecords_def, algARun_entry_eq H G hj z]
    cases hr : (algAStep H G (algARun H G j (prefixOf z j hj')).1 (z ⟨j, hj⟩)).2 with
    | none => obtain ⟨hc, _⟩ := hstep.2.2.2.1 hr; simp [stepDelta_rise]; omega
    | some R =>
      obtain ⟨_, _, _, _, _, _, _, hc⟩ := hstep.2.2.2.2 R hr; simp [stepDelta_fall]; omega

/-- The partial `(k - 1)`-Dyck path `(r_t^\circ)_{t=0}^{s-1}` generated by Algorithm (A). -/
noncomputable def algADyckPath {n : ℕ} {H : UniformHypergraph k V}
    {G : UniformHypergraph k (Σ _ : V, Fin n)} (hk : 1 ≤ k)
    (hG : IsBlowUp H (fun _ ↦ Fin n) G) (hfree : ¬ HasTransversal H (fun _ ↦ Fin n) G)
    (s : ℕ) (z : Fin s → Fin n) : GenDyckPath (k - 1) s 0 (algARun H G s z).1.P.card where
  steps := stepsOfRecords (algARun H G s z).2
  prefix_nonneg j hj := by
    rw [Nat.cast_zero, zero_add, algARun_prefixSum_eq hk hG hfree z j hj]; positivity
  final_eq := by
    have h := algARun_prefixSum_eq hk hG hfree z s le_rfl
    change _ = ((algARun H G s z).1.P.card : ℤ) at h; rw [Nat.cast_zero, zero_add, ← h]
    exact sum_congr rfl fun i _ ↦ (ite_eq_left_iff.mpr fun hi ↦ absurd i.isLt hi).symm

/-- Step-sequence unfolding of `algADyckPath`. -/
@[simp] lemma steps_algADyckPath {n : ℕ} {H : UniformHypergraph k V}
    {G : UniformHypergraph k (Σ _ : V, Fin n)} (hk : 1 ≤ k)
    (hG : IsBlowUp H (fun _ ↦ Fin n) G) (hfree : ¬ HasTransversal H (fun _ ↦ Fin n) G)
    (s : ℕ) (z : Fin s → Fin n) :
    (algADyckPath hk hG hfree s z).steps = stepsOfRecords (algARun H G s z).2 := by rfl

/-- The Dyck path produced by Algorithm (A) has height bounded above by `|V| - 1`. -/
theorem algADyckPath_isHeightBounded {n : ℕ} {H : UniformHypergraph k V}
    {G : UniformHypergraph k (Σ _ : V, Fin n)} (hk : 1 ≤ k)
    (hG : IsBlowUp H (fun _ ↦ Fin n) G) (hfree : ¬ HasTransversal H (fun _ ↦ Fin n) G)
    (s : ℕ) (z : Fin s → Fin n) :
    (algADyckPath hk hG hfree s z).IsHeightBounded (Fintype.card V - 1) := fun j hj ↦ by
  have hht := (GenDyckPath.intCast_height (algADyckPath hk hG hfree s z) j).trans (by
    rw [GenDyckPath.prefixSum_def, Nat.cast_zero, zero_add, steps_algADyckPath,
      algARun_prefixSum_eq hk hG hfree z j hj])
  exact Nat.le_sub_one_of_lt (Int.ofNat.inj hht ▸ card_lt_card_verts_of_isPartialTransversal
    hG hfree (algARun_invariant hk hG hfree j (prefixOf z j hj)).1)

private lemma algARun_fall_run_invariant {n : ℕ} {H : UniformHypergraph k V}
    {G : UniformHypergraph k (Σ _ : V, Fin n)} (hk : 1 ≤ k)
    (hG : IsBlowUp H (fun _ ↦ Fin n) G) (hfree : ¬ HasTransversal H (fun _ ↦ Fin n) G)
    {s : ℕ} (z : Fin s → Fin n) (a b : ℕ) (hbs : b ≤ s) (hab : a ≤ b)
    (hfall : ∀ i : Fin s, a ≤ i.1 → i.1 < b → (algADyckPath hk hG hfree s z).steps i = .fall) :
    ∀ u (hub : u ≤ b), a ≤ u →
      (algARun H G u (prefixOf z u (hub.trans hbs))).1.i =
        (algARun H G a (prefixOf z a (hab.trans hbs))).1.i ∧
      (algARun H G u (prefixOf z u (hub.trans hbs))).1.P.image Sigma.fst ⊆
        (algARun H G a (prefixOf z a (hab.trans hbs))).1.P.image Sigma.fst
  | 0, _, hau => by obtain rfl : a = 0 := Nat.le_zero.mp hau; exact ⟨rfl, Subset.rfl⟩
  | u + 1, hub, hau => (eq_or_lt_of_le hau).elim (fun h ↦ by subst h; exact ⟨rfl, Subset.rfl⟩)
      fun hlt ↦ by
    obtain ⟨hih_i, hih_sub⟩ := algARun_fall_run_invariant hk hG hfree z a b hbs hab hfall u
      (Nat.le_of_succ_le hub) (by omega)
    have hu : u < s := Nat.lt_of_lt_of_le hub hbs; let zu := prefixOf z u (Nat.le_of_lt hu)
    have hne : (algAStep H G (algARun H G u zu).1 (z ⟨u, hu⟩)).2 ≠ none := fun hn ↦ by
      have hf := hfall ⟨u, hu⟩ (Nat.lt_succ_iff.mp hlt) hub
      rw [steps_algADyckPath, stepsOfRecords_def, algARun_entry_eq H G hu z, hn] at hf; cases hf
    obtain ⟨R, hR⟩ := Option.ne_none_iff_exists'.mp hne
    have hinv := algARun_invariant hk hG hfree u zu
    obtain ⟨hi_eq, _, _, _, _, himg_sub, _⟩ :=
      (algAStep_spec hG hfree hinv.1 hinv.2.1 (z ⟨u, hu⟩)).2.2.2.2 R hR
    exact ⟨hi_eq.trans hih_i, himg_sub.symm ▸ sdiff_subset.trans hih_sub⟩

/-- **Descent bound for Algorithm (A)**: the Dyck path `(r_t^\circ)` has maximum descent at
most `maxDisjointDegree H`. -/
theorem algADyckPath_isDescentBounded {n : ℕ} {H : UniformHypergraph k V}
    {G : UniformHypergraph k (Σ _ : V, Fin n)} (hk : 2 ≤ k)
    (hG : IsBlowUp H (fun _ ↦ Fin n) G) (hfree : ¬ HasTransversal H (fun _ ↦ Fin n) G)
    (s : ℕ) (z : Fin s → Fin n) :
    (algADyckPath (by omega) hG hfree s z).IsDescentBounded (maxDisjointDegree H) := by
  intro a b hab hbs hfall; rcases eq_or_lt_of_le hab with rfl | hlt; · simp
  let v := (algARun H G a (prefixOf z a (hab.trans hbs))).1.i
  have hstep_at : ∀ t (ht : t < b) (hat : a ≤ t), ∃ B ∈ link H v,
      B ⊆ (algARun H G t (prefixOf z t (ht.le.trans hbs))).1.P.image Sigma.fst ∧
      Disjoint B ((algARun H G (t + 1) (prefixOf z (t + 1) (by omega))).1.P.image Sigma.fst) :=
    fun t ht hat ↦ by
    have hts : t < s := lt_of_lt_of_le ht hbs; let zt := prefixOf z t hts.le
    have hne : (algAStep H G (algARun H G t zt).1 (z ⟨t, hts⟩)).2 ≠ none := fun hn ↦ by
      have hf := hfall ⟨t, hts⟩ hat ht
      rw [steps_algADyckPath, stepsOfRecords_def, algARun_entry_eq H G hts z, hn] at hf; cases hf
    obtain ⟨R, hR⟩ := Option.ne_none_iff_exists'.mp hne
    have hinv := algARun_invariant (by omega) hG hfree t zt
    obtain ⟨_, hR_sdiff, hv_mem, hRsub, _, himg_next, _⟩ :=
      (algAStep_spec hG hfree hinv.1 hinv.2.1 (z ⟨t, hts⟩)).2.2.2.2 R hR
    have hi_a :=
      (algARun_fall_run_invariant (by omega) hG hfree z a b hbs hab hfall t ht.le hat).1
    rw [hi_a] at hv_mem hRsub
    refine ⟨(R.image Sigma.fst).erase v, mem_link_iff.mpr ⟨notMem_erase v _, by
      rw [insert_erase hv_mem]
      exact (mem_uniformCompleteBlowUp_edges_iff.mp (mem_sdiff.mp hR_sdiff).1).2.2⟩,
      fun w hw ↦ (mem_insert.mp (hRsub (mem_erase.mp hw).2)).resolve_left (mem_erase.mp hw).1,
      disjoint_left.mpr fun w hwB hw_next ↦ (mem_sdiff.mp (himg_next ▸ hw_next)).2
        (erase_subset _ _ hwB)⟩
  let B : Fin (b - a) → Finset V := fun j ↦ (hstep_at (a + j.1) (by omega) (by omega)).choose
  have hB := fun j : Fin (b - a) ↦ (hstep_at (a + j.1) (by omega) (by omega)).choose_spec
  have hdisj_lt : ∀ {j₁ j₂ : Fin (b - a)}, j₁.1 < j₂.1 → Disjoint (B j₁) (B j₂) := fun {j₁ j₂} _ ↦
    ((hB j₁).2.2.mono_right (algARun_fall_run_invariant (by omega) hG hfree z (a + j₁.1 + 1) b
      hbs (by omega) (fun i _ hi2 ↦ hfall i (by omega) hi2) (a + j₂.1) (by omega)
      (by omega)).2).mono_right (hB j₂).2.1
  exact ((le_disjointDegree_iff_exists_fin hk).mpr ⟨B, fun j ↦ (hB j).1, fun j₁ j₂ hjne ↦
    (Nat.lt_or_gt.mp (Fin.val_ne_of_ne hjne)).elim hdisj_lt fun h ↦ (hdisj_lt h).symm⟩).trans
    (disjointDegree_le_maxDisjointDegree H v)

end DyckRun

/-! ### Algorithm (A) counting inequality -/

private abbrev AlgARec (V : Type*) (n : ℕ) := Option (Finset (Σ _ : V, Fin n))

private noncomputable def algACandBlowUpEdges {k : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph k V) (n : ℕ) (G : UniformHypergraph k (Σ _ : V, Fin n)) (i : V) :
    Finset (Finset (Σ _ : V, Fin n)) :=
  ((uniformCompleteBlowUp H n).edges \ G.edges).filter (fun f ↦ i ∈ f.image Sigma.fst)

private lemma card_algACandBlowUpEdges_le {k : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {H : UniformHypergraph k V} {n : ℕ} (hn : 0 < n)
    {G : UniformHypergraph k (Σ _ : V, Fin n)} (hG : IsBlowUp H (fun _ ↦ Fin n) G) (i : V) :
    (#(algACandBlowUpEdges H n G i) : ℝ) ≤
      (H.maxDegree : ℝ) * (1 - blowUpDensity H (fun _ ↦ Fin n) G) * (n : ℝ) ^ k := by
  have hmaps : ∀ f ∈ algACandBlowUpEdges H n G i, f.image Sigma.fst ∈ H.incEdges i := fun f hf ↦
    mem_incEdges_iff.mpr ⟨(mem_uniformCompleteBlowUp_edges_iff.mp
      (mem_sdiff.mp (mem_filter.mp hf).1).1).2.2, (mem_filter.mp hf).2⟩
  rw [card_eq_sum_card_fiberwise hmaps]; push_cast
  refine (sum_le_sum fun e he ↦ ?_).trans (by
    rw [sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast degree_def H i ▸ H.degree_le_maxDegree i)
      (mul_nonneg (sub_nonneg.mpr (blowUpDensity_le_one hG)) (by positivity))).trans_eq
      (mul_assoc _ _ _).symm)
  rcases mem_incEdges_iff.mp he with ⟨heH, hie⟩
  have hfilt : (algACandBlowUpEdges H n G i).filter (·.image Sigma.fst = e) =
      (uniformCompleteBlowUp H n).edges.filter (·.image Sigma.fst = e) \
        G.edges.filter (·.image Sigma.fst = e) := ext fun f ↦ by
    simp only [algACandBlowUpEdges, mem_filter, mem_sdiff]
    exact ⟨fun ⟨⟨⟨h1, h2⟩, _⟩, h⟩ ↦ ⟨⟨h1, h⟩, fun hg ↦ h2 hg.1⟩,
      fun ⟨⟨h1, h⟩, hn⟩ ↦ ⟨⟨⟨h1, fun hg ↦ hn ⟨hg, h⟩⟩, h ▸ hie⟩, h⟩⟩
  have hsub := filter_subset_filter (·.image Sigma.fst = e)
    (uniformCompleteBlowUp_def H n ▸ isBlowUp_iff.mp hG)
  have hG_eq : (#(G.edges.filter (·.image Sigma.fst = e)) : ℝ) =
      edgeDensityAt H (fun _ ↦ Fin n) G e * (n : ℝ) ^ k := by rw [edgeDensityAt_eq, prod_const,
    H.edge_card e heH, Fintype.card_fin, div_mul_cancel₀ _ (by positivity)]
  rw [hfilt, card_sdiff_of_subset hsub, card_uniformCompleteBlowUp_filter_eq n heH,
    Nat.cast_sub ((card_le_card hsub).trans_eq (card_uniformCompleteBlowUp_filter_eq n heH)),
    Nat.cast_pow, hG_eq, ← one_sub_mul]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left (blowUpDensity_le_edgeDensityAt heH) 1)
    (by positivity)

section CountingRun

variable {k : ℕ} {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]

private noncomputable def recordBranch (H : UniformHypergraph k V) (n : ℕ)
    (G : UniformHypergraph k (Σ _ : V, Fin n)) (t : ℕ) (r : Fin t → AlgARec V n) :
    GenDyckStep → Finset (Fin (t + 1) → AlgARec V n)
  | .rise => {Fin.snoc (α := fun _ ↦ AlgARec V n) r none}
  | .fall => (algACandBlowUpEdges H n G (algAReplay V n t r).2).image fun f ↦
      Fin.snoc (α := fun _ ↦ AlgARec V n) r (some f)

private noncomputable def validAlgARecordPrefixes (H : UniformHypergraph k V) (n : ℕ)
    (G : UniformHypergraph k (Σ _ : V, Fin n)) {s : ℕ} (steps : Fin s → GenDyckStep) :
    (t : ℕ) → t ≤ s → Finset (Fin t → AlgARec V n)
  | 0, _ => {Fin.elim0}
  | t + 1, ht => (validAlgARecordPrefixes H n G steps t (Nat.le_of_succ_le ht)).biUnion
      fun r ↦ recordBranch H n G t r (steps ⟨t, ht⟩)

private lemma algARun_records_prefix_mem {H : UniformHypergraph k V} (hk : 2 ≤ k) {n : ℕ}
    {G : UniformHypergraph k (Σ _ : V, Fin n)} (hG : IsBlowUp H (fun _ ↦ Fin n) G)
    (hfree : ¬ HasTransversal H (fun _ ↦ Fin n) G) {s : ℕ} (z : Fin s → Fin n) :
    ∀ (t : ℕ) (ht : t ≤ s), prefixOf (algARun H G s z).2 t ht ∈
      validAlgARecordPrefixes H n G (algADyckPath (by omega) hG hfree s z).steps t ht
  | 0, _ => by rw [validAlgARecordPrefixes, mem_singleton]; funext i; exact Fin.elim0 i
  | t + 1, ht => by
    have ht' : t ≤ s := Nat.le_of_succ_le ht; let zt := prefixOf z t ht'
    have hi := algARun_invariant (by omega) hG hfree t zt
    refine mem_biUnion.mpr ⟨_, algARun_records_prefix_mem hk hG hfree z t ht', ?_⟩
    rw [show prefixOf (algARun H G s z).2 (t + 1) ht = Fin.snoc (α := fun _ ↦ AlgARec V n)
        (prefixOf (algARun H G s z).2 t ht') ((algARun H G s z).2 ⟨t, ht⟩) from funext <|
        Fin.lastCases (by rw [Fin.snoc_last]; rfl) (fun _ ↦ by rw [Fin.snoc_castSucc]; rfl),
      steps_algADyckPath, stepsOfRecords_def, algARun_entry_eq H G ht z]
    cases hr : (algAStep H G (algARun H G t zt).1 (z ⟨t, ht⟩)).2 <;> dsimp only [recordBranch]
    · simp [mem_singleton]
    · simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, mem_image]
      rw [show prefixOf (algARun H G s z).2 t ht' = (algARun H G t zt).2 from
        funext fun u ↦ (algARun_prefix_eq H G ht' z u).symm, hi.2.2]
      obtain ⟨_, hRs, hiR, _⟩ := (algAStep_spec hG hfree hi.1 hi.2.1 (z ⟨t, ht⟩)).2.2.2.2 _ hr
      exact ⟨_, mem_filter.mpr ⟨hRs, hiR⟩, rfl⟩

private lemma card_validAlgARecordPrefixes_le {H : UniformHypergraph k V} {n : ℕ} (hn : 0 < n)
    {G : UniformHypergraph k (Σ _ : V, Fin n)} (hG : IsBlowUp H (fun _ ↦ Fin n) G) {s : ℕ}
    (steps : Fin s → GenDyckStep) : ∀ (t : ℕ) (ht : t ≤ s),
      (#(validAlgARecordPrefixes H n G steps t ht) : ℝ) ≤
        ((H.maxDegree : ℝ) * (1 - blowUpDensity H (fun _ ↦ Fin n) G) * (n : ℝ) ^ k) ^
          #{i : Fin t | steps (Fin.castLE ht i) = .fall}
  | 0, _ => by rw [validAlgARecordPrefixes, card_singleton, Nat.cast_one,
      filter_eq_empty_iff.mpr (fun i _ ↦ Fin.elim0 i), card_empty, pow_zero]
  | t + 1, ht => by
    have ih' := card_validAlgARecordPrefixes_le hn hG steps t (Nat.le_of_succ_le ht)
    have hdisj : (validAlgARecordPrefixes H n G steps t (Nat.le_of_succ_le ht) :
        Set _).PairwiseDisjoint fun r ↦ recordBranch H n G t r (steps ⟨t, ht⟩) :=
      fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ hy₁ hy₂ ↦ by
        cases hst : steps ⟨t, ht⟩ <;> rw [hst] at hy₁ hy₂ <;> dsimp only [recordBranch] at hy₁ hy₂
        · exact hne (Fin.snoc_injective2 ((mem_singleton.mp hy₁).symm.trans
            (mem_singleton.mp hy₂))).1
        · rcases mem_image.mp hy₁ with ⟨_, -, rfl⟩; rcases mem_image.mp hy₂ with ⟨_, -, hEq⟩
          exact hne (Fin.snoc_injective2 hEq).1.symm
    rw [validAlgARecordPrefixes, card_biUnion hdisj, Nat.cast_sum,
      show #{i : Fin (t + 1) | steps (Fin.castLE ht i) = .fall} = #{i : Fin t |
        steps (Fin.castLE (Nat.le_of_succ_le ht) i) = .fall} +
        (if steps ⟨t, ht⟩ = .fall then 1 else 0) by
        rw [card_filter, Fin.sum_univ_castSucc, ← card_filter]; congr 1]
    cases steps ⟨t, ht⟩ <;> dsimp only [recordBranch]
    · simpa [show (GenDyckStep.rise = .fall ↔ False) by decide] using ih'
    · simp only [ite_true]; refine (sum_le_sum fun r _ ↦ ?_).trans (by
        rw [sum_const, nsmul_eq_mul, pow_succ]
        exact mul_le_mul_of_nonneg_right ih' (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (sub_nonneg.mpr (blowUpDensity_le_one hG))) (by positivity)))
      rw [card_image_of_injective _ fun _ _ h ↦ Option.some.inj (Fin.snoc_injective2 h).2]
      exact card_algACandBlowUpEdges_le hn hG _

end CountingRun

private lemma card_injOn_fst_finsets_le {V : Type*} [Fintype V] [DecidableEq V] (n : ℕ) :
    (#(Finset.univ.filter fun P : Finset (Σ _ : V, Fin n) ↦
        ∀ v : V, #(P.filter (·.1 = v)) ≤ 1) : ℝ) ≤ (n + 1 : ℝ) ^ Fintype.card V := by
  classical
  let toSec : Finset (Σ _ : V, Fin n) → (V → Option (Fin n)) := fun P v ↦
    if h : ∃ a : Fin n, ⟨v, a⟩ ∈ P then some h.choose else none
  have hsub : ∀ {Q₁ Q₂ : Finset (Σ _ : V, Fin n)}, (∀ v : V, #(Q₁.filter (·.1 = v)) ≤ 1) →
      toSec Q₁ = toSec Q₂ → Q₁ ⊆ Q₂ := fun {Q₁ Q₂} hq₁ hqEq ⟨v, a⟩ hmem ↦ by
    have hv := congrFun hqEq v; dsimp only [toSec] at hv
    have hex₁ : ∃ b, ⟨v, b⟩ ∈ Q₁ := ⟨a, hmem⟩
    simp only [hex₁, ↓reduceDIte] at hv; split_ifs at hv with hex₂
    have hch := eq_of_heq (Sigma.ext_iff.mp (card_le_one.mp (hq₁ v) ⟨v, hex₁.choose⟩
      (mem_filter.mpr ⟨hex₁.choose_spec, rfl⟩) ⟨v, a⟩ (mem_filter.mpr ⟨hmem, rfl⟩))).2
    exact (show hex₂.choose = a from (Option.some.inj hv).symm.trans hch) ▸ hex₂.choose_spec
  exact_mod_cast (card_le_card_of_injOn toSec (fun _ _ ↦ mem_univ _) fun _ h₁ _ h₂ hEq ↦
    Subset.antisymm (hsub (mem_filter.mp h₁).2 hEq) (hsub (mem_filter.mp h₂).2 hEq.symm)).trans_eq
    (by rw [card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fin])

/-- **Algorithm (A) counting inequality**: for any `H`-free uniform `n`-blow-up `G` of a
`k`-uniform hypergraph `H` (`2 ≤ k`), `n ^ s` is bounded by the height- and descent-bounded
`(k - 1)`-Dyck path sum weighted by `(Δ * (1 - d(G)) * n ^ k) ^ ((s - l)/k)`. -/
theorem algA_counting_ineq {k : ℕ} {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (H : UniformHypergraph k V) (hk : 2 ≤ k) {n : ℕ} (hn : 0 < n)
    (G : UniformHypergraph k (Σ _ : V, Fin n)) (hG : IsBlowUp H (fun _ ↦ Fin n) G)
    (hfree : ¬ HasTransversal H (fun _ ↦ Fin n) G) (s : ℕ) :
    (n : ℝ) ^ s ≤ (n + 1 : ℝ) ^ Fintype.card V * ∑ l ∈ Finset.range (Fintype.card V),
      ((genDyckFinset (k - 1) s 0 l (some (Fintype.card V - 1))
          (some (maxDisjointDegree H))).card : ℝ) *
        ((H.maxDegree : ℝ) * (1 - blowUpDensity H (fun _ ↦ Fin n) G) * (n : ℝ) ^ k) ^
          ((s - l) / k) := by
  classical
  let _ : LinearOrder V := (Fintype.equivFin V).linearOrder
  let PTV := univ.filter fun P : Finset (Σ _ : V, Fin n) ↦ ∀ v, #(P.filter (·.1 = v)) ≤ 1
  let D l := genDyckFinset (k - 1) s 0 l (some (Fintype.card V - 1)) (some (maxDisjointDegree H))
  let out : (Fin s → Fin n) → Finset (Σ _ : V, Fin n) × (Fin s → AlgARec V n) :=
    fun z ↦ ((algARun H G s z).1.P, (algARun H G s z).2)
  have hruns_sub : univ.image out ⊆ (range (Fintype.card V)).biUnion fun l ↦
      (D l).biUnion fun p ↦ PTV ×ˢ validAlgARecordPrefixes H n G p.steps s le_rfl := fun _ hx ↦ by
    rcases mem_image.mp hx with ⟨z, -, rfl⟩
    have hinv := algARun_invariant (by omega) hG hfree s z
    exact mem_biUnion.mpr ⟨#(algARun H G s z).1.P, mem_range.mpr
      (card_lt_card_verts_of_isPartialTransversal hG hfree hinv.1),
      mem_biUnion.mpr ⟨algADyckPath (by omega) hG hfree s z, mem_genDyckFinset_iff.mpr
        ⟨fun _ hh ↦ Option.some.inj hh ▸ algADyckPath_isHeightBounded (by omega) hG hfree s z,
          fun _ hd ↦ Option.some.inj hd ▸ algADyckPath_isDescentBounded hk hG hfree s z⟩,
        mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (isPartialTransversal_iff.mp hinv.1).1⟩,
          algARun_records_prefix_mem hk hG hfree z s le_rfl⟩⟩⟩
  have hle_nat : (n : ℝ) ^ s ≤ ∑ l ∈ range (Fintype.card V),
      ∑ p ∈ D l, (#PTV : ℝ) * (#(validAlgARecordPrefixes H n G p.steps s le_rfl) : ℝ) := by
    exact_mod_cast (by simp [card_image_of_injective _ (fun _ _ h ↦ algARun_injective (by omega)
      hG hfree s (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp h).2 : Function.Injective out)] :
        n ^ s = #(univ.image out)) ▸ (card_le_card hruns_sub).trans (card_biUnion_le.trans
      (sum_le_sum fun _ _ ↦ card_biUnion_le.trans (by simp_rw [card_product]; rfl)))
  rw [mul_sum]; refine hle_nat.trans (sum_le_sum fun l _ ↦ ?_)
  rw [mul_left_comm, ← nsmul_eq_mul, ← sum_const]; refine sum_le_sum fun p _ ↦ ?_
  have hV := card_validAlgARecordPrefixes_le hn hG p.steps s le_rfl
  have hb := p.intCast_riseCount_sub_mul_fallCount; have ht := p.riseCount_add_fallCount
  have hmul : k * p.fallCount + l = s := by
    rw [Nat.cast_zero, zero_add] at hb
    rw [congrArg (· * p.fallCount) (show k = (k - 1) + 1 by omega), add_mul, one_mul]
    zify at ht ⊢; linarith
  rw [show #{i : Fin s | p.steps (Fin.castLE le_rfl i) = .fall} = (s - l) / k by rw [show
    #{i : Fin s | p.steps (Fin.castLE le_rfl i) = .fall} = p.fallCount from p.fallCount_def ▸ rfl,
    show s - l = k * p.fallCount by omega, Nat.mul_div_right _ (by omega)]] at hV
  exact mul_le_mul (card_injOn_fst_finsets_le n) hV (Nat.cast_nonneg _) (by positivity)

/-! ### Growth constant and first inequality of Theorem `main:thm` -/

/-- Growth constant `α(k - 1, Δ₀)` from Theorem `main:thm`, equal to `1` in the degenerate case
`d = 0 ∨ (k = 2 ∧ d ≤ 1)` and `alphaConst (k - 1) d` otherwise. -/
noncomputable def algAConst (k d : ℕ) : ℝ :=
  if d = 0 ∨ (k - 1 = 1 ∧ d ≤ 1) then 1 else alphaConst (k - 1) d

/-- Definitional unfolding of `algAConst`. -/
lemma algAConst_def (k d : ℕ) :
    algAConst k d = if d = 0 ∨ (k - 1 = 1 ∧ d ≤ 1) then 1 else alphaConst (k - 1) d := by rfl

/-- Lower bound `1 ≤ algAConst k d` for `2 ≤ k`. -/
theorem one_le_algAConst {k d : ℕ} (hk : 2 ≤ k) : 1 ≤ algAConst k d := by
  rw [algAConst_def]; split_ifs
  exacts [le_rfl, one_le_alphaConst (by omega) (by omega) (by omega)]

/-- Strict comparison `algAConst k d < gammaConst (k - 1)` for `2 ≤ k`. -/
theorem algAConst_lt_gammaConst {k d : ℕ} (hk : 2 ≤ k) : algAConst k d < gammaConst (k - 1) := by
  rw [algAConst_def]; split_ifs
  · rw [gammaConst_def]; nlinarith
      [(by exact_mod_cast (by omega : 1 ≤ k - 1) : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ)),
      one_le_pow₀ (n := k - 1) (le_add_of_nonneg_right (by positivity :
        0 ≤ 1 / ((k - 1 : ℕ) : ℝ)) : (1 : ℝ) ≤ (1 + 1 / ((k - 1 : ℕ) : ℝ)))]
  · exact alphaConst_lt_gammaConst (by omega) (by omega) (by omega)

/-- Strict comparison `algAConst k d < k * e` for `2 ≤ k`. -/
theorem algAConst_lt_mul_exp {k d : ℕ} (hk : 2 ≤ k) : algAConst k d < (k : ℝ) * Real.exp 1 :=
  (algAConst_lt_gammaConst hk).trans ((by exact_mod_cast Nat.sub_add_cancel (by omega) :
    ((k - 1 : ℕ) + 1 : ℝ) = (k : ℝ)) ▸ gammaConst_lt_mul_exp (by omega : 1 ≤ k - 1))

private lemma blowUpDensity_le_zero_of_maxDegree_one {k : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {H : UniformHypergraph k V} (hΔ_one : H.maxDegree = 1) {a : V → ℕ}
    (ha : ∀ v, 0 < a v) {G : UniformHypergraph k (Σ v, Fin (a v))}
    (hG : IsBlowUp H (fun v ↦ Fin (a v)) G) (hfree : ¬ HasTransversal H (fun v ↦ Fin (a v)) G) :
    blowUpDensity H (fun v ↦ Fin (a v)) G ≤ 0 := by
  classical
  by_contra hpos; rw [not_le] at hpos
  have hex : ∀ e ∈ H.edges, ∃ f ∈ G.edges, f.image Sigma.fst = e := fun e he ↦ by
    have hed := lt_of_lt_of_le hpos (blowUpDensity_le_edgeDensityAt he)
    rw [edgeDensityAt_eq] at hed
    obtain ⟨f, hf⟩ := card_pos.mp (Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, Nat.cast_zero, zero_div] at hed; linarith)
    exact ⟨f, (mem_filter.mp hf).1, (mem_filter.mp hf).2⟩
  let fOf (e : Finset V) := if he : e ∈ H.edges then (hex e he).choose else ∅
  have hfOf : ∀ e (he : e ∈ H.edges), fOf e ∈ G.edges ∧ (fOf e).image Sigma.fst = e :=
    fun e he ↦ by dsimp only [fOf]; split_ifs; exact (hex e he).choose_spec
  have hmem : ∀ v (hv : ∃ e ∈ H.edges, v ∈ e), ∃ x ∈ fOf hv.choose, x.1 = v := fun v hv ↦
    mem_image.mp ((hfOf _ hv.choose_spec.1).2.symm ▸ hv.choose_spec.2)
  let s : ∀ v : V, Fin (a v) := fun v ↦ if hv : ∃ e ∈ H.edges, v ∈ e then
    ⟨(hmem v hv).choose.2.1, lt_of_lt_of_eq (hmem v hv).choose.2.2
      (congrArg a (hmem v hv).choose_spec.2)⟩ else ⟨0, ha v⟩
  refine hfree ((hasTransversal_iff_exists_section hG).mpr ⟨s, fun e he ↦ ?_⟩)
  have hsub : e.image (fun v ↦ (⟨v, s v⟩ : Σ w, Fin (a w))) ⊆ fOf e := fun x hx ↦ by
    rcases mem_image.mp hx with ⟨v, hv, rfl⟩
    have hexv : ∃ e' ∈ H.edges, v ∈ e' := ⟨e, he, hv⟩
    have hch : hexv.choose = e := card_le_one.mp ((degree_def H v ▸
      H.degree_le_maxDegree v).trans_eq hΔ_one) _ (mem_incEdges_iff.mpr hexv.choose_spec) _
      (mem_incEdges_iff.mpr ⟨he, hv⟩)
    have hsig : ∀ (x : Σ w, Fin (a w)) (hx : x.1 = v), (⟨v, ⟨x.2.1, lt_of_lt_of_eq x.2.2
        (congrArg a hx)⟩⟩ : Σ w, Fin (a w)) = x := by rintro ⟨_, ⟨_, _⟩⟩ rfl; rfl
    rw [show (⟨v, s v⟩ : Σ w, Fin (a w)) = (hmem v hexv).choose by
      dsimp only [s]; simp only [hexv, ↓reduceDIte]; exact hsig _ (hmem v hexv).choose_spec.2,
      ← hch]; exact (hmem v hexv).choose_spec.1
  rw [eq_of_subset_of_card_le hsub (by rw [card_image_of_injective _ (fun _ _ h ↦
    congrArg Sigma.fst h), H.edge_card e he, G.edge_card _ (hfOf e he).1])]; exact (hfOf e he).1

private lemma one_le_one_sub_density_mul_pow {k : ℕ} {V : Type*} [Finite V]
    {H : UniformHypergraph k V} {n : ℕ} (hn : 0 < n) {G : UniformHypergraph k (Σ _ : V, Fin n)}
    (hG : IsBlowUp H (fun _ ↦ Fin n) G) (hfree : ¬ HasTransversal H (fun _ ↦ Fin n) G) :
    1 ≤ (1 - blowUpDensity H (fun _ ↦ Fin n) G) * (n : ℝ) ^ k := by
  classical
  have hex : ∃ e₁ ∈ H.edges, e₁.image (fun v ↦ (⟨v, ⟨0, hn⟩⟩ : Σ _ : V, Fin n)) ∉ G.edges :=
    by_contra fun h ↦ by
      push Not at h; exact hfree ((hasTransversal_iff_exists_section hG).mpr ⟨fun _ ↦ ⟨0, hn⟩, h⟩)
  rcases hex with ⟨e₁, he₁, hf₁_not⟩
  let f₁ := e₁.image (fun v ↦ (⟨v, ⟨0, hn⟩⟩ : Σ _ : V, Fin n))
  have hf₁_img : f₁.image Sigma.fst = e₁ := by ext v; simp [f₁]
  have hf₁_comp : f₁ ∈ (uniformCompleteBlowUp H n).edges.filter (·.image Sigma.fst = e₁) :=
    mem_filter.mpr ⟨mem_uniformCompleteBlowUp_edges_iff.mpr ⟨(card_image_of_injective _
      fun _ _ h ↦ congrArg Sigma.fst h).trans (H.edge_card e₁ he₁),
      hf₁_img ▸ H.edge_card e₁ he₁, hf₁_img ▸ he₁⟩, hf₁_img⟩
  have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset_filter _
    (uniformCompleteBlowUp_def H n ▸ isBlowUp_iff.mp hG),
    fun hEq ↦ hf₁_not (mem_filter.mp (hEq ▸ hf₁_comp)).1⟩)
  rw [card_uniformCompleteBlowUp_filter_eq n he₁] at hlt
  have hed : edgeDensityAt H (fun _ ↦ Fin n) G e₁ * (n : ℝ) ^ k =
      (#(G.edges.filter (·.image Sigma.fst = e₁)) : ℝ) := by rw [edgeDensityAt_eq, prod_const,
    H.edge_card e₁ he₁, Fintype.card_fin, div_mul_cancel₀ _ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right (blowUpDensity_le_edgeDensityAt (A := fun _ ↦ Fin n)
    (G := G) he₁) (by positivity : 0 ≤ (n : ℝ) ^ k), (by exact_mod_cast hlt :
    (#(G.edges.filter (·.image Sigma.fst = e₁)) : ℝ) + 1 ≤ (n : ℝ) ^ k)]

/-- **First inequality of Theorem (`main:thm`)**: for every `k`-uniform hypergraph `H` (`2 ≤ k`)
on a finite nonempty vertex set, `d_crit(H) ≤ 1 - 1 / (α(k - 1, Δ₀(H)) * Δ(H))`. -/
theorem criticalEdgeDensity_le_of_algA {k : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (hk : 2 ≤ k) (H : UniformHypergraph k V) :
    criticalEdgeDensity H ≤ 1 - 1 / (algAConst k (maxDisjointDegree H) * (H.maxDegree : ℝ)) := by
  classical
  by_cases hne : H.edges.Nonempty; swap
  · rw [not_nonempty_iff_eq_empty] at hne
    have hΔ0 : H.maxDegree = 0 := Nat.eq_zero_of_le_zero (maxDegree_def H ▸ max'_le _ _ _
      fun d hd ↦ by rcases mem_image.mp hd with ⟨v, _, rfl⟩; simp [degree_def, incEdges_def, hne])
    rw [hΔ0, Nat.cast_zero, mul_zero, div_zero, sub_zero]; exact criticalEdgeDensity_le_one H
  obtain ⟨e₀, he₀⟩ := hne; obtain ⟨v₀, hv₀⟩ := card_pos.mp (by rw [H.edge_card e₀ he₀]; omega)
  have hΔ_ge : 1 ≤ H.maxDegree := (degree_def H v₀ ▸ card_pos.mpr
    ⟨e₀, mem_incEdges_iff.mpr ⟨he₀, hv₀⟩⟩).trans_le (H.degree_le_maxDegree v₀)
  have hΔ₀_ge : 1 ≤ maxDisjointDegree H := ((le_disjointDegree_iff_exists_fin hk).mpr
    ⟨fun _ ↦ e₀.erase v₀, fun _ ↦ mem_link_iff.mpr ⟨notMem_erase v₀ e₀, by
      rwa [insert_erase hv₀]⟩, fun a b hab ↦ absurd (Subsingleton.elim a b) hab⟩).trans
    (disjointDegree_le_maxDisjointDegree H v₀)
  have hk_le_h : k ≤ Fintype.card V := (H.edge_card e₀ he₀) ▸ card_le_univ e₀
  set Δ₀ := maxDisjointDegree H; set α := algAConst k Δ₀
  set Δ := H.maxDegree; set h := Fintype.card V
  have hα_one : 1 ≤ α := one_le_algAConst hk; have hαΔ_pos : 0 < α * (Δ : ℝ) := by positivity
  have hΔ_real : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ_ge
  rw [criticalEdgeDensity_def]
  set S := { d : ℝ | ∃ (a : V → ℕ), (∀ v, 0 < a v) ∧
    ∃ G : UniformHypergraph k (Σ v, Fin (a v)), IsBlowUp H (fun v ↦ Fin (a v)) G ∧
      ¬ HasTransversal H (fun v ↦ Fin (a v)) G ∧ d = blowUpDensity H (fun v ↦ Fin (a v)) G }
  by_cases hS : S.Nonempty; swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Real.sSup_empty]
    exact sub_nonneg.mpr (div_le_one_of_le₀ (by nlinarith) hαΔ_pos.le)
  refine csSup_le hS ?_; rintro _ ⟨a, ha, G₀, hG₀, hfree₀, rfl⟩
  by_cases hdeg2 : k = 2 ∧ Δ₀ ≤ 1
  · obtain ⟨rfl, hΔ₀_le⟩ := hdeg2
    have hΔ_one : H.maxDegree = 1 := by have := maxDisjointDegree_eq_maxDegree_of_two H; omega
    have hα_one' : α = 1 := by
      dsimp only [α]; rw [algAConst_def]
      exact ite_eq_left_iff.mpr fun hn ↦ absurd (Or.inr ⟨rfl, hΔ₀_le⟩) hn
    rw [hα_one', show (Δ : ℝ) = 1 by exact_mod_cast hΔ_one, mul_one, div_one, sub_self]
    exact blowUpDensity_le_zero_of_maxDegree_one hΔ_one ha hG₀ hfree₀
  have : ∀ v, Nonempty (Fin (a v)) := fun v ↦ ⟨⟨0, ha v⟩⟩
  obtain ⟨hn, G, hG, hfree, -, hdens⟩ :=
    exists_equitable_blowup_same_density H (fun v ↦ Fin (a v)) G₀ hG₀ hfree₀
  let n := ∏ v : V, Fintype.card (Fin (a v)); rw [← hdens]
  set d := blowUpDensity H (fun _ ↦ Fin n) G; by_contra hgt; rw [not_le] at hgt
  set M : ℝ := (Δ : ℝ) * (1 - d) * (n : ℝ) ^ k
  have hM_one : 1 ≤ M := by nlinarith [one_le_one_sub_density_mul_pow hn hG hfree]
  set q : ℝ := α * (Δ : ℝ) * (1 - d)
  have hq_nn : 0 ≤ q := mul_nonneg hαΔ_pos.le (sub_nonneg.mpr (blowUpDensity_le_one hG))
  have hq_lt : q < 1 := (mul_lt_mul_of_pos_left (by linarith : 1 - d < 1 / (α * (Δ : ℝ)))
    hαΔ_pos).trans_eq (mul_div_cancel₀ 1 hαΔ_pos.ne')
  have hα_eq : α = alphaConst (k - 1) Δ₀ := by
    dsimp only [α]; rw [algAConst_def]; exact ite_eq_right_iff.mpr fun hb ↦ by
      rcases hb with h0 | ⟨_, h1⟩ <;> [omega; exact absurd ⟨by omega, h1⟩ hdeg2]
  have hmax2 : 2 ≤ max Δ₀ (k - 1) := by omega
  let phi := (phiPoly (k - 1) Δ₀).eval (saddleTau (k - 1) Δ₀)
  have hphi_nn : 0 ≤ phi := by
    dsimp only [phi]; rw [eval_phiPoly]
    exact sum_nonneg fun _ _ ↦ pow_nonneg (saddleTau_pos (by omega) (by omega) hmax2).le _
  set Pval : ℝ := phi * α ^ (4 * h); set C : ℝ := (n + 1 : ℝ) ^ h * (h : ℝ) * Pval
  let Gf := fun s' l' ↦ genDyckFinset (k - 1) s' 0 l' (some (h - 1)) (some Δ₀)
  have hk_eq' : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  have hclosed : ∀ t' : ℕ, ((Gf (t' * k) 0).card : ℝ) ≤ phi * α ^ t' := fun t' ↦
    (Nat.cast_le (α := ℝ).mpr (card_le_card (t := genDyckFinset (k - 1) (t' * k) 0 0 none
      (some Δ₀)) fun _ hp ↦ mem_genDyckFinset_iff.mpr ⟨fun _ h' ↦ (by cases h'),
      (mem_genDyckFinset_iff.mp hp).2⟩)).trans ((congrArg (t' * ·) hk_eq').symm ▸ hα_eq.symm ▸
      card_genDyckFinset_closed_descent_le (by omega) (by omega) hmax2 t')
  have hbound : ∀ t : ℕ, 1 ≤ C * q ^ (t + 1) := fun t ↦ by
    have hcnt := algA_counting_ineq H hk hn G hG hfree ((t + 1) * k)
    have hterm : ∀ l ∈ range h, ((Gf ((t + 1) * k) l).card : ℝ) *
        M ^ (((t + 1) * k - l) / k) ≤ Pval * (α * M) ^ (t + 1) := fun l _ ↦ by
      have hM_pow : M ^ (((t + 1) * k - l) / k) ≤ M ^ (t + 1) := pow_le_pow_right₀ hM_one
        (Nat.div_le_of_le_mul (by rw [mul_comm k (t + 1)]; exact Nat.sub_le _ _))
      have hdyck : ((Gf ((t + 1) * k) l).card : ℝ) ≤ Pval * α ^ (t + 1) := by
        rcases Nat.eq_zero_or_pos l with rfl | hl_pos
        · dsimp [Pval]; nlinarith [hclosed (t + 1), one_le_pow₀ hα_one (n := 4 * h),
            pow_nonneg (zero_le_one.trans hα_one) (t + 1)]
        · obtain ⟨t', ht'_le, hcard_le⟩ := card_genDyckFinset_le_full (h := h - 1) (m := k - 1)
            (s := (t + 1) * k) (d := Δ₀) (l := l) (by omega) (by omega)
            (Nat.mul_pos (Nat.succ_pos t) (by omega)) (by omega) hl_pos hmax2
          have ht'_bound : t' ≤ 4 * h + (t + 1) := ht'_le.trans (Nat.div_le_of_le_mul (by
            have h4 : 4 * (h - 1) ≤ 4 * h * k := by nlinarith [hk, Nat.sub_le h 1]
            rw [Nat.sub_add_cancel (by omega)]; linarith))
          rw [← hk_eq'] at hcard_le; exact ((Nat.cast_le (α := ℝ).mpr hcard_le).trans
            (hclosed t')).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hα_one ht'_bound)
              hphi_nn).trans_eq (by dsimp only [Pval]; rw [pow_add]; ring))
      exact (mul_le_mul hdyck hM_pow (by positivity) (by positivity)).trans_eq
        (by dsimp only [M]; simp only [mul_pow]; ring)
    have hmul_le : (n : ℝ) ^ ((t + 1) * k) ≤ C * q ^ (t + 1) * (n : ℝ) ^ ((t + 1) * k) :=
      hcnt.trans ((mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by positivity)).trans_eq (by
        rw [sum_const, card_range, nsmul_eq_mul, show (α * M) ^ (t + 1) = q ^ (t + 1) *
          (n : ℝ) ^ ((t + 1) * k) by rw [show α * M = q * (n : ℝ) ^ k by dsimp [q, M]; ring,
          mul_pow, ← pow_mul, mul_comm k (t + 1)]]; dsimp [C]; ring))
    exact le_of_mul_le_mul_right (by simpa using hmul_le) (by positivity)
  have hC_pos : 0 < C := lt_of_not_ge fun hle ↦ by
    linarith [hbound 0, mul_nonpos_of_nonpos_of_nonneg hle (pow_nonneg hq_nn (0 + 1))]
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (div_pos one_pos hC_pos) hq_lt
  linarith [hbound t, (mul_le_mul_of_nonneg_left (pow_succ q t ▸
    mul_le_of_le_one_right (pow_nonneg hq_nn t) hq_lt.le) hC_pos.le).trans_lt
    ((mul_lt_mul_of_pos_left ht hC_pos).trans_eq (mul_div_cancel₀ 1 hC_pos.ne'))]

end Papers.arxiv_2108_13709

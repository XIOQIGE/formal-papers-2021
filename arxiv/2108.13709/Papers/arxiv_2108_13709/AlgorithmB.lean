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
public import Papers.arxiv_2108_13709.SkeletonTree

/-!
# Algorithm (B), Backward Reconstruction, and Generalized Dyck Projection (`arXiv:2108.13709`)

Formalization of Algorithm (B) (`algBStep`, `algBState`, `algBRecords`, `algBRun`), its invariant
and exact step specification (`algBState_invariant`, `algBState_succ_spec`), backward reconstruction
and injectivity (`algBRun_injective`), and projection onto height-bounded generalized `(k - 1)`-Dyck
paths (`toDyckStep`, `algBDyckPath`, `algBDyckPath_isHeightBounded`) from Section `proof:sec`
(lines 311–379) of Adam Sanitt and John Talbot, *"The density Turán problem for hypergraphs"*
(`arXiv:2108.13709`).

## Main declarations

- **Algorithm (B) state machine and execution**: `Papers.arxiv_2108_13709.algBStep`,
  `Papers.arxiv_2108_13709.algBState`, `Papers.arxiv_2108_13709.algBRecords`,
  `Papers.arxiv_2108_13709.algBRun`, `Papers.arxiv_2108_13709.algBState_invariant`,
  `Papers.arxiv_2108_13709.algBState_succ_spec`, `Papers.arxiv_2108_13709.algBRun_injective`.
- **Generalized Dyck path projection**: `Papers.arxiv_2108_13709.toDyckStep`,
  `Papers.arxiv_2108_13709.algBDyckPath`, `Papers.arxiv_2108_13709.steps_algBDyckPath`,
  `Papers.arxiv_2108_13709.algBDyckPath_isHeightBounded`,
  `Papers.arxiv_2108_13709.card_final_lt_card_verts`,
  `Papers.arxiv_2108_13709.fallCount_eq_sub_div`.

## Source correspondence

- `arxiv.tex`:
  - Section `proof:sec` (lines 314–340): `algBStep`, `algBState`, `algBRecords`, `algBRun`,
    `algBState_invariant`, `algBState_succ_spec`.
  - Section `proof:sec` (lines 343–379): `algBRun_injective`, `toDyckStep`, `algBDyckPath`,
    `algBDyckPath_isHeightBounded`, `card_final_lt_card_verts`, `fallCount_eq_sub_div`.

## Formalization Notes

- In `arxiv.tex` (line 368), the reverse-reconstruction formula
  when `r_t ≠ 1` reads `P_{t-1} = P_t ∪ r_t`. Because `r_t = P_t(e)` contains the inserted
  vertex `w_{z_t}^{i_t}`, the exact identity formalized in `algBRun_injective` is
  `P_{t-1} = (P_t ∪ r_t) \ {w_{z_t}^{i_t}}`.

Proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2108_13709

open Finset Function
open TauCeti (UniformHypergraph)
open TauCeti.UniformHypergraph

/-! ### Algorithm (B) execution and backward reconstruction -/

section Execution

variable {k : ℕ} {V : Type*} [LinearOrder V]

/-- One iteration of **Algorithm (B)** from state `(P, T)` consuming `z : Fin n`, returning the
updated partial transversal, updated skeleton tree, and record `r ∈ Option (Finset _)`. -/
noncomputable def algBStep (H : UniformHypergraph k V) {n : ℕ}
    (G : UniformHypergraph k (Σ _ : V, Fin n)) (P : Finset (Σ _ : V, Fin n))
    (T : SkeletonTree H) (z : Fin n) :
    Finset (Σ _ : V, Fin n) × SkeletonTree H × Option (Finset (Σ _ : V, Fin n)) :=
  let i := T.minLeaf
  let P' := insert ⟨i, z⟩ P
  @dite _ (IsPartialTransversal H G P') (Classical.propDecidable _)
    (fun _ ↦ (P', T.eraseLeaf i, none))
    (fun _ ↦
      @dite _ (∃ e ∈ H.edges, e ⊆ P'.image Sigma.fst ∧ P'.filter (·.1 ∈ e) ∉ G.edges)
        (Classical.propDecidable _)
        (fun hbad ↦
          let f := P'.filter (·.1 ∈ hbad.choose)
          (P' \ f, T.glueEdge i hbad.choose, some f))
        (fun _ ↦ (P', T.eraseLeaf i, none)))

/-- Definitional unfolding of `algBStep`. -/
lemma algBStep_def (H : UniformHypergraph k V) {n : ℕ}
    (G : UniformHypergraph k (Σ _ : V, Fin n)) (P : Finset (Σ _ : V, Fin n))
    (T : SkeletonTree H) (z : Fin n) :
    algBStep H G P T z =
      let i := T.minLeaf
      let P' := insert ⟨i, z⟩ P
      @dite _ (IsPartialTransversal H G P') (Classical.propDecidable _)
        (fun _ ↦ (P', T.eraseLeaf i, none))
        (fun _ ↦
          @dite _ (∃ e ∈ H.edges, e ⊆ P'.image Sigma.fst ∧ P'.filter (·.1 ∈ e) ∉ G.edges)
            (Classical.propDecidable _)
            (fun hbad ↦
              let f := P'.filter (·.1 ∈ hbad.choose)
              (P' \ f, T.glueEdge i hbad.choose, some f))
            (fun _ ↦ (P', T.eraseLeaf i, none))) := by rfl

private lemma algBStep_spec [Fintype V] {H : UniformHypergraph k V} {n : ℕ}
    {G : UniformHypergraph k (Σ _ : V, Fin n)} (hG : IsBlowUp H (fun _ ↦ Fin n) G)
    (hfree : ¬ HasTransversal H (fun _ ↦ Fin n) G) {top : V} (htop_max : ∀ v : V, v ≤ top)
    {P : Finset (Σ _ : V, Fin n)} {T : SkeletonTree H} (z : Fin n)
    (hP : IsPartialTransversal H G P) (htop : top ∈ T.verts)
    (hpart : P.image Sigma.fst = Finset.univ \ T.verts) :
    let res := algBStep H G P T z
    let i := T.minLeaf
    let P' := insert ⟨i, z⟩ P
    IsPartialTransversal H G res.1 ∧
    top ∈ res.2.1.verts ∧
    res.1.image Sigma.fst = Finset.univ \ res.2.1.verts ∧
    (res.2.2 = none →
      2 ≤ #T.verts ∧ res.1 = P' ∧ res.2.1 = T.eraseLeaf i ∧ #res.1 = #P + 1) ∧
    (∀ f, res.2.2 = some f →
      ∃ e ∈ H.edges,
        i ∈ e ∧ Disjoint (e.erase i) T.verts ∧ f = P'.filter (·.1 ∈ e) ∧
        f.image Sigma.fst = e ∧ #f = k ∧ f ∈ (uniformCompleteBlowUp H n).edges ∧
        f ∉ G.edges ∧ ⟨i, z⟩ ∈ f ∧ f ⊆ P' ∧
        res.1 = P' \ f ∧ res.2.1 = T.glueEdge i e ∧ #res.1 + k = #P + 1) := by
  intro res i P'
  have hiT : i ∈ T.verts := T.minLeaf_mem_verts
  have hi_notMem : i ∉ P.image Sigma.fst := fun h ↦ (hpart ▸ h |> Finset.mem_sdiff.mp).2 hiT
  have hxz_notMem : (⟨i, z⟩ : Σ _ : V, Fin n) ∉ P := fun hm ↦
    hi_notMem (Finset.mem_image.mpr ⟨⟨i, z⟩, hm, rfl⟩)
  have hcardP' : #P' = #P + 1 := Finset.card_insert_of_notMem hxz_notMem
  have hinjP' : Set.InjOn Sigma.fst (P' : Set (Σ _ : V, Fin n)) := by
    intro a ha b hb hab
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | haP <;>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hbP
    · rfl
    · exact False.elim (hi_notMem (Finset.mem_image.mpr ⟨b, hbP, hab.symm⟩))
    · exact False.elim (hi_notMem (Finset.mem_image.mpr ⟨a, haP, hab⟩))
    · exact (isPartialTransversal_iff_injOn.mp hP).1 haP hbP hab
  have himgP' : P'.image Sigma.fst = insert i (Finset.univ \ T.verts) := by
    rw [Finset.image_insert, hpart]
  by_cases hPT' : IsPartialTransversal H G P'
  · have hres : res = (P', T.eraseLeaf i, none) := by
      dsimp only [res]; rw [algBStep_def]; dsimp only
      exact dite_eq_left_of_eq_true (eq_true hPT')
    have h2 : 2 ≤ #T.verts := by
      by_contra hlt
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (Nat.le_antisymm (by omega) T.one_le_card_verts)
      have hTsing : T.verts = {i} := (Finset.mem_singleton.mp (hx ▸ hiT)) ▸ hx
      have huniv : P'.image Sigma.fst = Finset.univ := by
        ext v; simp only [himgP', Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and,
          hTsing, Finset.mem_singleton, iff_true]; exact em (v = i)
      exact image_fst_ne_univ_of_not_hasTransversal hG hfree hPT' huniv
    have hpart' : P'.image Sigma.fst = Finset.univ \ (T.eraseLeaf i).verts := by
      rw [T.eraseLeaf_verts_of_mem_leaves h2 T.minLeaf_mem_leaves, himgP']
      ext v
      simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hvi : v = i <;> simp [i, hvi]
    rw [hres]
    refine ⟨hPT', ?_, hpart', fun _ ↦ ⟨h2, rfl, rfl, hcardP'⟩, fun _ h ↦ False.elim (by simp at h)⟩
    exact T.mem_eraseLeaf_verts_of_ne htop (T.minLeaf_ne_top_of_two_le_card htop_max h2).symm
  · have hbad : ∃ e ∈ H.edges, e ⊆ P'.image Sigma.fst ∧ P'.filter (·.1 ∈ e) ∉ G.edges := by
      by_contra hno; push Not at hno
      exact hPT' (isPartialTransversal_iff_injOn.mpr ⟨hinjP', hno⟩)
    have hres : res = (P' \ P'.filter (·.1 ∈ hbad.choose),
        T.glueEdge i hbad.choose, some (P'.filter (·.1 ∈ hbad.choose))) := by
      dsimp only [res]; rw [algBStep_def]; dsimp only
      rw [dite_eq_right_of_eq_false (eq_false hPT'), dite_eq_left_of_eq_true (eq_true hbad)]
    set e := hbad.choose
    obtain ⟨heH, hesub, henotG⟩ := hbad.choose_spec
    set f := P'.filter (·.1 ∈ e)
    have hie : i ∈ e := by
      by_contra hi_not
      have hesubP : e ⊆ P.image Sigma.fst := fun v hv ↦ by
        rcases Finset.mem_image.mp (hesub hv) with ⟨x, hx, rfl⟩
        rcases Finset.mem_insert.mp hx with rfl | hxP
        · exact False.elim (hi_not hv)
        · exact Finset.mem_image.mpr ⟨x, hxP, rfl⟩
      have hfilt : f = P.filter (·.1 ∈ e) := by
        ext x; simp only [f, Finset.mem_filter, P', Finset.mem_insert]
        exact ⟨fun ⟨hx, hxe⟩ ↦ ⟨hx.resolve_left fun hEq ↦ hi_not (by simpa [hEq] using hxe), hxe⟩,
          fun ⟨hx, hxe⟩ ↦ ⟨Or.inr hx, hxe⟩⟩
      exact henotG (hfilt ▸ (isPartialTransversal_iff_injOn.mp hP).2 e heH hesubP)
    have hdisj : Disjoint (e.erase i) T.verts := Finset.disjoint_left.mpr fun w hwe hwT ↦ by
      rcases Finset.mem_erase.mp hwe with ⟨hwi, hwe'⟩
      have hwP' := hesub hwe'; rw [himgP', Finset.mem_insert, Finset.mem_sdiff] at hwP'
      exact hwP'.elim hwi fun h ↦ h.2 hwT
    have hf_img : f.image Sigma.fst = e := by
      ext v; simp only [f, Finset.mem_image, Finset.mem_filter]
      refine ⟨fun ⟨x, ⟨_, hxe⟩, hxv⟩ ↦ hxv ▸ hxe, fun hve ↦ ?_⟩
      obtain ⟨x, hxP', hx1⟩ := Finset.mem_image.mp (hesub hve)
      exact ⟨x, ⟨hxP', hx1 ▸ hve⟩, hx1⟩
    have hf_sub : f ⊆ P' := Finset.filter_subset _ _
    have hf_card : #f = k := by
      rw [← Finset.card_image_of_injOn (hinjP'.mono hf_sub), hf_img, H.edge_card e heH]
    have hf_comp : f ∈ (uniformCompleteBlowUp H n).edges := by
      rw [uniformCompleteBlowUp_def, mem_completeBlowUp_edges_iff, hf_card, hf_img,
        H.edge_card e heH]
      exact ⟨rfl, rfl, heH⟩
    have hxz_mem_f : (⟨i, z⟩ : Σ _ : V, Fin n) ∈ f :=
      Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hie⟩
    have hPT_next : IsPartialTransversal H G (P' \ f) := hP.subset fun x hx ↦ by
      rcases Finset.mem_sdiff.mp hx with ⟨hxP', hxf⟩
      exact (Finset.mem_insert.mp hxP').resolve_left fun hEq ↦ hxf (hEq ▸ hxz_mem_f)
    have hpart' : (P' \ f).image Sigma.fst = Finset.univ \ (T.glueEdge i e).verts := by
      rw [T.glueEdge_verts_eq hiT hie heH hdisj]
      ext v
      simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        not_or]
      constructor
      · rintro ⟨x, ⟨hxP', hxf⟩, rfl⟩
        have hx1_not : x.1 ∉ e := fun hxe ↦ hxf (Finset.mem_filter.mpr ⟨hxP', hxe⟩)
        have hx1' := Finset.mem_image_of_mem Sigma.fst hxP'
        rw [himgP', Finset.mem_insert, Finset.mem_sdiff] at hx1'
        exact ⟨hx1'.elim (fun h ↦ False.elim (hx1_not (h ▸ hie))) (fun h ↦ h.2), hx1_not⟩
      · rintro ⟨hvT, hve⟩
        obtain ⟨x, hxP', hx1⟩ := Finset.mem_image.mp (by
          rw [himgP', Finset.mem_insert, Finset.mem_sdiff]; exact Or.inr ⟨Finset.mem_univ v, hvT⟩)
        exact ⟨x, ⟨hxP', fun hxf ↦ hve (hx1 ▸ (Finset.mem_filter.mp hxf).2)⟩, hx1⟩
    have hcard_eq : #(P' \ f) + k = #P + 1 := by
      rw [← hf_card, Finset.card_sdiff_add_card_eq_card hf_sub, hcardP']
    rw [hres]
    refine ⟨hPT_next, T.verts_subset_glueEdge i e htop, hpart',
      fun h ↦ False.elim (by simp at h), fun f' hf' ↦ ?_⟩
    obtain rfl := Option.some.inj hf'
    exact ⟨e, heH, hie, hdisj, rfl, hf_img, hf_card, hf_comp, henotG, hxz_mem_f, hf_sub,
      rfl, rfl, hcard_eq⟩

/-- State `(P_t, T_t)` of **Algorithm (B)** after `t` steps on input sequence
`z : Fin s → Fin n`. -/
noncomputable def algBState (H : UniformHypergraph k V) {n : ℕ} (T₀ : SkeletonTree H)
    (G : UniformHypergraph k (Σ _ : V, Fin n)) {s : ℕ} (z : Fin s → Fin n) :
    ℕ → Finset (Σ _ : V, Fin n) × SkeletonTree H
  | 0 => (∅, T₀)
  | t + 1 =>
    if ht : t < s then
      let prev := algBState H T₀ G z t
      let step := algBStep H G prev.1 prev.2 (z ⟨t, ht⟩)
      (step.1, step.2.1)
    else algBState H T₀ G z t

/-- Initial state of Algorithm (B) at step `0`. -/
@[simp]
lemma algBState_zero (H : UniformHypergraph k V) {n : ℕ} (T₀ : SkeletonTree H)
    (G : UniformHypergraph k (Σ _ : V, Fin n)) {s : ℕ} (z : Fin s → Fin n) :
    algBState H T₀ G z 0 = (∅, T₀) := by rfl

/-- One-step recurrence for `algBState` at `t + 1`. -/
lemma algBState_succ (H : UniformHypergraph k V) {n : ℕ} (T₀ : SkeletonTree H)
    (G : UniformHypergraph k (Σ _ : V, Fin n)) {s : ℕ} (z : Fin s → Fin n) (t : ℕ) :
    algBState H T₀ G z (t + 1) =
      if ht : t < s then
        let prev := algBState H T₀ G z t
        let step := algBStep H G prev.1 prev.2 (z ⟨t, ht⟩)
        (step.1, step.2.1)
      else algBState H T₀ G z t := by rfl

/-- One-step reduction of `algBState` when `t < s`. -/
lemma algBState_succ_of_lt (H : UniformHypergraph k V) {n : ℕ} (T₀ : SkeletonTree H)
    (G : UniformHypergraph k (Σ _ : V, Fin n)) {s : ℕ} (z : Fin s → Fin n)
    {t : ℕ} (ht : t < s) :
    algBState H T₀ G z (t + 1) =
      let prev := algBState H T₀ G z t
      let step := algBStep H G prev.1 prev.2 (z ⟨t, ht⟩)
      (step.1, step.2.1) := by
  rw [algBState_succ, dite_eq_left_of_eq_true (eq_true ht)]

/-- Sequence of action records `(r_t)_{t=1}^s` produced by **Algorithm (B)**. -/
noncomputable def algBRecords (H : UniformHypergraph k V) {n : ℕ} (T₀ : SkeletonTree H)
    (G : UniformHypergraph k (Σ _ : V, Fin n)) {s : ℕ} (z : Fin s → Fin n) (t : Fin s) :
    Option (Finset (Σ _ : V, Fin n)) :=
  let prev := algBState H T₀ G z t.1
  (algBStep H G prev.1 prev.2 (z t)).2.2

/-- Definitional unfolding of `algBRecords`. -/
lemma algBRecords_def (H : UniformHypergraph k V) {n : ℕ} (T₀ : SkeletonTree H)
    (G : UniformHypergraph k (Σ _ : V, Fin n)) {s : ℕ} (z : Fin s → Fin n) (t : Fin s) :
    algBRecords H T₀ G z t =
      (algBStep H G (algBState H T₀ G z t.1).1 (algBState H T₀ G z t.1).2 (z t)).2.2 := by
  rfl

/-- Total observable output `(P_s, (r_t)_{t=1}^s)` of **Algorithm (B)** after `s` steps. -/
noncomputable def algBRun (H : UniformHypergraph k V) {n : ℕ} (T₀ : SkeletonTree H)
    (G : UniformHypergraph k (Σ _ : V, Fin n)) {s : ℕ} (z : Fin s → Fin n) :
    Finset (Σ _ : V, Fin n) × (Fin s → Option (Finset (Σ _ : V, Fin n))) :=
  ((algBState H T₀ G z s).1, algBRecords H T₀ G z)

/-- Definitional unfolding of `algBRun`. -/
lemma algBRun_def (H : UniformHypergraph k V) {n : ℕ} (T₀ : SkeletonTree H)
    (G : UniformHypergraph k (Σ _ : V, Fin n)) {s : ℕ} (z : Fin s → Fin n) :
    algBRun H T₀ G z = ((algBState H T₀ G z s).1, algBRecords H T₀ G z) := by rfl

/-- Loop invariant for Algorithm (B): at every step `t ≤ s`, `P_t` is a partial `H`-transversal,
`top ∈ T_t.verts`, and `P_t.image Sigma.fst = Finset.univ \ T_t.verts`. -/
theorem algBState_invariant [Fintype V] {H : UniformHypergraph k V} (hk : 1 ≤ k) {n : ℕ}
    {T₀ : SkeletonTree H} (hT₀ : T₀.verts = Finset.univ)
    {G : UniformHypergraph k (Σ _ : V, Fin n)} (hG : IsBlowUp H (fun _ ↦ Fin n) G)
    (hfree : ¬ HasTransversal H (fun _ ↦ Fin n) G) {top : V} (htop_max : ∀ v : V, v ≤ top)
    {s : ℕ} (z : Fin s → Fin n) (t : ℕ) (ht : t ≤ s) :
    IsPartialTransversal H G (algBState H T₀ G z t).1 ∧
    top ∈ (algBState H T₀ G z t).2.verts ∧
    (algBState H T₀ G z t).1.image Sigma.fst =
      Finset.univ \ (algBState H T₀ G z t).2.verts := by
  induction t with
  | zero =>
    rw [algBState_zero]
    refine ⟨isPartialTransversal_empty H G hk, ?_, ?_⟩
    · rw [hT₀]; exact Finset.mem_univ top
    · rw [hT₀, Finset.image_empty, Finset.sdiff_self]
  | succ t ih =>
    obtain ⟨hP, htop, hpart⟩ := ih (Nat.le_of_succ_le ht)
    have hsp := algBStep_spec hG hfree htop_max (z ⟨t, ht⟩) hP htop hpart
    rw [algBState_succ_of_lt H T₀ G z ht]
    exact ⟨hsp.1, hsp.2.1, hsp.2.2.1⟩

/-- Exact one-step state and record specification for Algorithm (B) at step `t < s`. -/
theorem algBState_succ_spec [Fintype V] {H : UniformHypergraph k V} (hk : 1 ≤ k) {n : ℕ}
    {T₀ : SkeletonTree H} (hT₀ : T₀.verts = Finset.univ)
    {G : UniformHypergraph k (Σ _ : V, Fin n)} (hG : IsBlowUp H (fun _ ↦ Fin n) G)
    (hfree : ¬ HasTransversal H (fun _ ↦ Fin n) G) {top : V} (htop_max : ∀ v : V, v ≤ top)
    {s : ℕ} (z : Fin s → Fin n) {t : ℕ} (ht : t < s) :
    let prev := algBState H T₀ G z t
    let next := algBState H T₀ G z (t + 1)
    let r := algBRecords H T₀ G z ⟨t, ht⟩
    let i := prev.2.minLeaf
    let P' := insert ⟨i, z ⟨t, ht⟩⟩ prev.1
    i ∉ prev.1.image Sigma.fst ∧
    (r = none →
      2 ≤ #prev.2.verts ∧ next.1 = P' ∧ next.2 = prev.2.eraseLeaf i ∧ #next.1 = #prev.1 + 1) ∧
    (∀ f, r = some f →
      ∃ e ∈ H.edges,
        i ∈ e ∧ Disjoint (e.erase i) prev.2.verts ∧ f = P'.filter (·.1 ∈ e) ∧
        f.image Sigma.fst = e ∧ #f = k ∧ f ∈ (uniformCompleteBlowUp H n).edges ∧
        f ∉ G.edges ∧ ⟨i, z ⟨t, ht⟩⟩ ∈ f ∧ f ⊆ P' ∧
        next.1 = P' \ f ∧ next.2 = prev.2.glueEdge i e ∧ #next.1 + k = #prev.1 + 1) := by
  obtain ⟨hP, htop, hpart⟩ := algBState_invariant hk hT₀ hG hfree htop_max z t ht.le
  have hsp := algBStep_spec hG hfree htop_max (z ⟨t, ht⟩) hP htop hpart
  have hi_not : (algBState H T₀ G z t).2.minLeaf ∉
      (algBState H T₀ G z t).1.image Sigma.fst := fun h ↦
    (hpart ▸ h |> Finset.mem_sdiff.mp).2 (algBState H T₀ G z t).2.minLeaf_mem_verts
  refine ⟨hi_not, fun hr ↦ ?_, fun f hf ↦ ?_⟩
  · rw [algBState_succ_of_lt H T₀ G z ht]
    rw [algBRecords_def] at hr
    exact hsp.2.2.2.1 hr
  · rw [algBState_succ_of_lt H T₀ G z ht]
    rw [algBRecords_def] at hf
    exact hsp.2.2.2.2 f hf

private lemma prev_eq_of_insert_eq {n : ℕ} {i : V} {a : Fin n}
    {P₁ P₂ : Finset (Σ _ : V, Fin n)} (h1 : i ∉ P₁.image Sigma.fst)
    (h2 : i ∉ P₂.image Sigma.fst) (hEq : insert ⟨i, a⟩ P₁ = insert ⟨i, a⟩ P₂) : P₁ = P₂ := by
  have hn1 : (⟨i, a⟩ : Σ _ : V, Fin n) ∉ P₁ := fun hm ↦ h1 (Finset.mem_image_of_mem Sigma.fst hm)
  have hn2 : (⟨i, a⟩ : Σ _ : V, Fin n) ∉ P₂ := fun hm ↦ h2 (Finset.mem_image_of_mem Sigma.fst hm)
  simpa [Finset.erase_insert hn1, Finset.erase_insert hn2] using
    congrArg (Finset.erase · ⟨i, a⟩) hEq

/-- **Injectivity of Algorithm (B) (`algBRun_injective`)**: from `(P_s, (r_t)_{t=1}^s)` and the
initial spanning tree `T₀`, the entire input sequence `(z_t)_{t=1}^s` is uniquely reconstructed
using `P_{t-1} = (P_t ∪ r_t) \ {⟨i_t, z_t⟩}` when `r_t ≠ none`. -/
theorem algBRun_injective [Fintype V] {H : UniformHypergraph k V} (hk : 1 ≤ k) {n : ℕ}
    {T₀ : SkeletonTree H} (hT₀ : T₀.verts = Finset.univ)
    {G : UniformHypergraph k (Σ _ : V, Fin n)} (hG : IsBlowUp H (fun _ ↦ Fin n) G)
    (hfree : ¬ HasTransversal H (fun _ ↦ Fin n) G) {top : V} (htop_max : ∀ v : V, v ≤ top)
    (s : ℕ) : Function.Injective (algBRun H T₀ G (s := s)) := by
  intro z₁ z₂ hEq
  rw [algBRun_def, algBRun_def] at hEq
  have hPs : (algBState H T₀ G z₁ s).1 = (algBState H T₀ G z₂ s).1 := (Prod.mk.inj hEq).1
  have hRec : algBRecords H T₀ G z₁ = algBRecords H T₀ G z₂ := (Prod.mk.inj hEq).2
  have hTree : ∀ t ≤ s, (algBState H T₀ G z₁ t).2 = (algBState H T₀ G z₂ t).2 := by
    intro t ht
    induction t with
    | zero => rw [algBState_zero, algBState_zero]
    | succ t ih =>
      have hTprev := ih (Nat.le_of_succ_le ht)
      have hsp₁ := algBState_succ_spec hk hT₀ hG hfree htop_max z₁ ht
      have hsp₂ := algBState_succ_spec hk hT₀ hG hfree htop_max z₂ ht
      have hr := congrFun hRec ⟨t, ht⟩
      cases hr₁ : algBRecords H T₀ G z₁ ⟨t, ht⟩ with
      | none =>
        rw [(hsp₁.2.1 hr₁).2.2.1, (hsp₂.2.1 (hr.symm.trans hr₁)).2.2.1, hTprev]
      | some f =>
        obtain ⟨e₁, -, -, -, -, himg₁, -, -, -, -, -, -, hT₁, -⟩ := hsp₁.2.2 f hr₁
        obtain ⟨e₂, -, -, -, -, himg₂, -, -, -, -, -, -, hT₂, -⟩ :=
          hsp₂.2.2 f (hr.symm.trans hr₁)
        rw [hT₁, hT₂, himg₁.symm.trans himg₂, hTprev]
  have hStepInv : ∀ {t} (ht : t < s),
      (algBState H T₀ G z₁ (t + 1)).1 = (algBState H T₀ G z₂ (t + 1)).1 →
      z₁ ⟨t, ht⟩ = z₂ ⟨t, ht⟩ ∧ (algBState H T₀ G z₁ t).1 = (algBState H T₀ G z₂ t).1 := by
    intro t ht hPsucc
    have hi : (algBState H T₀ G z₁ t).2.minLeaf = (algBState H T₀ G z₂ t).2.minLeaf :=
      congrArg SkeletonTree.minLeaf (hTree t ht.le)
    have hsp₁ := algBState_succ_spec hk hT₀ hG hfree htop_max z₁ ht
    have hsp₂ := algBState_succ_spec hk hT₀ hG hfree htop_max z₂ ht
    have hr := congrFun hRec ⟨t, ht⟩
    cases hr₁ : algBRecords H T₀ G z₁ ⟨t, ht⟩ with
    | none =>
      obtain ⟨-, hP1, -⟩ := hsp₁.2.1 hr₁
      obtain ⟨-, hP2, -⟩ := hsp₂.2.1 (hr.symm.trans hr₁)
      have hmem : (⟨(algBState H T₀ G z₁ t).2.minLeaf, z₁ ⟨t, ht⟩⟩ : Σ _ : V, Fin n) ∈
          insert ⟨(algBState H T₀ G z₂ t).2.minLeaf, z₂ ⟨t, ht⟩⟩
            (algBState H T₀ G z₂ t).1 := by
        rw [← hP2, ← hPsucc, hP1]; exact Finset.mem_insert_self _ _
      have hz : z₁ ⟨t, ht⟩ = z₂ ⟨t, ht⟩ := by
        rcases Finset.mem_insert.mp hmem with hEq' | hIn
        · exact eq_of_heq (Sigma.ext_iff.mp hEq').2
        · exact False.elim (hsp₂.1 (hi ▸ Finset.mem_image_of_mem Sigma.fst hIn))
      refine ⟨hz, prev_eq_of_insert_eq (a := z₁ ⟨t, ht⟩) hsp₁.1 (hi ▸ hsp₂.1) ?_⟩
      rw [← hP1, hPsucc, hP2, hi, hz]
    | some f =>
      obtain ⟨-, -, -, -, -, -, -, -, -, hxz₁, hfsub₁, hP1, -, -⟩ := hsp₁.2.2 f hr₁
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hfsub₂, hP2, -, -⟩ :=
        hsp₂.2.2 f (hr.symm.trans hr₁)
      have hz : z₁ ⟨t, ht⟩ = z₂ ⟨t, ht⟩ := by
        rcases Finset.mem_insert.mp (hfsub₂ hxz₁) with hEq' | hIn
        · exact eq_of_heq (Sigma.ext_iff.mp hEq').2
        · exact False.elim (hsp₂.1 (hi ▸ Finset.mem_image_of_mem Sigma.fst hIn))
      refine ⟨hz, prev_eq_of_insert_eq (a := z₁ ⟨t, ht⟩) hsp₁.1 (hi ▸ hsp₂.1) ?_⟩
      rw [← Finset.sdiff_union_of_subset hfsub₁, ← hP1, hPsucc, hP2,
        Finset.sdiff_union_of_subset hfsub₂, hi, hz]
  have hDiff : ∀ d ≤ s, (algBState H T₀ G z₁ (s - d)).1 = (algBState H T₀ G z₂ (s - d)).1 := by
    intro d hd
    induction d with
    | zero => simpa using hPs
    | succ d ih =>
      have ht_lt : s - (d + 1) < s := by omega
      have hsucc : s - (d + 1) + 1 = s - d := by omega
      exact (hStepInv ht_lt (hsucc ▸ ih (by omega))).2
  have hStateP : ∀ t ≤ s, (algBState H T₀ G z₁ t).1 = (algBState H T₀ G z₂ t).1 := fun t ht ↦ by
    simpa [Nat.sub_sub_self ht] using hDiff (s - t) (Nat.sub_le s t)
  funext ⟨t, ht⟩
  exact (hStepInv ht (hStateP (t + 1) ht)).1

end Execution

/-! ### Generalized Dyck path projection -/

section DyckProjection

open Combinatorics

variable {k : ℕ} {V : Type*}

/-- Projection of an Algorithm (B) step record to a generalized Dyck step (`none ↦ .rise`,
`some _ ↦ .fall`). -/
def toDyckStep {n : ℕ} : Option (Finset (Σ _ : V, Fin n)) → GenDyckStep
  | none => .rise
  | some _ => .fall

/-- Definitional unfolding of `toDyckStep`. -/
lemma toDyckStep_def {n : ℕ} (r : Option (Finset (Σ _ : V, Fin n))) :
    toDyckStep r = match r with | none => .rise | some _ => .fall := by rfl

/-- `toDyckStep none` evaluates to `.rise`. -/
@[simp, grind =]
theorem toDyckStep_none {n : ℕ} : toDyckStep (V := V) (n := n) none = .rise := by rfl

/-- `toDyckStep (some f)` evaluates to `.fall`. -/
@[simp, grind =]
theorem toDyckStep_some {n : ℕ} (f : Finset (Σ _ : V, Fin n)) :
    toDyckStep (some f) = .fall := by rfl

/-- For any `1 ≤ k` and `p : GenDyckPath (k - 1) s 0 l`, `k * p.fallCount + l = s` and
`p.fallCount = (s - l) / k`. -/
theorem fallCount_eq_sub_div {s l : ℕ} (hk : 1 ≤ k)
    (p : GenDyckPath (k - 1) s 0 l) :
    k * p.fallCount + l = s ∧ p.fallCount = (s - l) / k := by
  have hbal := p.intCast_riseCount_sub_mul_fallCount
  have htot := p.riseCount_add_fallCount
  have hmul : k * p.fallCount + l = s := by
    have h1 : p.riseCount = (k - 1) * p.fallCount + l := by omega
    rw [h1] at htot
    calc k * p.fallCount + l = ((k - 1) + 1) * p.fallCount + l := by rw [Nat.sub_add_cancel hk]
      _ = (k - 1) * p.fallCount + p.fallCount + l := by rw [Nat.add_one_mul]
      _ = (k - 1) * p.fallCount + l + p.fallCount := by omega
      _ = s := htot
  have hsub : s - l = k * p.fallCount := by omega
  exact ⟨hmul, by rw [hsub, Nat.mul_div_right _ hk]⟩

section PathConstruction

variable [Fintype V] [LinearOrder V]

private lemma sum_prefix_toDyckStep_eq {H : UniformHypergraph k V} (hk : 1 ≤ k) {n : ℕ}
    {T₀ : SkeletonTree H} (hT₀ : T₀.verts = Finset.univ)
    {G : UniformHypergraph k (Σ _ : V, Fin n)} (hG : IsBlowUp H (fun _ ↦ Fin n) G)
    (hfree : ¬ HasTransversal H (fun _ ↦ Fin n) G) {top : V} (htop_max : ∀ v : V, v ≤ top)
    {s : ℕ} (z : Fin s → Fin n) (t : ℕ) (ht : t ≤ s) :
    (∑ i : Fin s, if (i : ℕ) < t then
        stepDelta (k - 1) (toDyckStep (algBRecords H T₀ G z i)) else 0) =
      (#(algBState H T₀ G z t).1 : ℤ) := by
  induction t with
  | zero => simp [algBState_zero]
  | succ t ih =>
    have hsplit : (∑ i : Fin s, if (i : ℕ) < t + 1 then
          stepDelta (k - 1) (toDyckStep (algBRecords H T₀ G z i)) else 0) =
        (∑ i : Fin s, if (i : ℕ) < t then
          stepDelta (k - 1) (toDyckStep (algBRecords H T₀ G z i)) else 0) +
          stepDelta (k - 1) (toDyckStep (algBRecords H T₀ G z ⟨t, ht⟩)) := by
      have hite : ∀ i : Fin s,
          (if (i : ℕ) < t + 1 then
            stepDelta (k - 1) (toDyckStep (algBRecords H T₀ G z i)) else 0) =
          (if (i : ℕ) < t then
            stepDelta (k - 1) (toDyckStep (algBRecords H T₀ G z i)) else 0) +
          (if i = ⟨t, ht⟩ then
            stepDelta (k - 1) (toDyckStep (algBRecords H T₀ G z i)) else 0) := by
        intro i; rcases lt_trichotomy (i : ℕ) t with hlt | heq | hgt
        · simp [hlt, Nat.lt_succ_of_lt hlt, Fin.ext_iff, Nat.ne_of_lt hlt]
        · simp [heq, Fin.ext_iff]
        · simp [show ¬(i : ℕ) < t by omega, show ¬(i : ℕ) < t + 1 by omega, Fin.ext_iff,
            Nat.ne_of_gt hgt]
      simp_rw [hite, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsplit, ih (Nat.le_of_succ_le ht)]
    have hsp := algBState_succ_spec hk hT₀ hG hfree htop_max z ht
    cases hr : algBRecords H T₀ G z ⟨t, ht⟩ with
    | none =>
      rw [toDyckStep_none, stepDelta_rise, (hsp.2.1 hr).2.2.2]
      push_cast; rfl
    | some f =>
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hc⟩ := hsp.2.2 f hr
      rw [toDyckStep_some, stepDelta_fall]; omega

/-- The projected step sequence of an Algorithm (B) run forms a generalized `(k - 1)`-Dyck path
starting at `0` and ending at `#(algBState H T₀ G z s).1`. -/
noncomputable def algBDyckPath (H : UniformHypergraph k V) (hk : 1 ≤ k) {n : ℕ}
    {T₀ : SkeletonTree H} (hT₀ : T₀.verts = Finset.univ)
    {G : UniformHypergraph k (Σ _ : V, Fin n)} (hG : IsBlowUp H (fun _ ↦ Fin n) G)
    (hfree : ¬ HasTransversal H (fun _ ↦ Fin n) G) {top : V} (htop_max : ∀ v : V, v ≤ top)
    {s : ℕ} (z : Fin s → Fin n) :
    GenDyckPath (k - 1) s 0 #(algBState H T₀ G z s).1 where
  steps i := toDyckStep (algBRecords H T₀ G z i)
  prefix_nonneg t ht := by
    rw [Nat.cast_zero, zero_add,
      sum_prefix_toDyckStep_eq hk hT₀ hG hfree htop_max z t ht]
    exact Int.natCast_nonneg _
  final_eq := by
    rw [Nat.cast_zero, zero_add]
    have hsum := sum_prefix_toDyckStep_eq hk hT₀ hG hfree htop_max z s le_rfl
    have hcongr : (∑ i : Fin s, if (i : ℕ) < s then
        stepDelta (k - 1) (toDyckStep (algBRecords H T₀ G z i)) else 0) =
        ∑ i : Fin s, stepDelta (k - 1) (toDyckStep (algBRecords H T₀ G z i)) :=
      Finset.sum_congr rfl fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd i.isLt h
    exact hcongr ▸ hsum

/-- Step projection formula for `algBDyckPath`. -/
@[simp]
theorem steps_algBDyckPath (H : UniformHypergraph k V) (hk : 1 ≤ k) {n : ℕ}
    {T₀ : SkeletonTree H} (hT₀ : T₀.verts = Finset.univ)
    {G : UniformHypergraph k (Σ _ : V, Fin n)} (hG : IsBlowUp H (fun _ ↦ Fin n) G)
    (hfree : ¬ HasTransversal H (fun _ ↦ Fin n) G) {top : V} (htop_max : ∀ v : V, v ≤ top)
    {s : ℕ} (z : Fin s → Fin n) (i : Fin s) :
    (algBDyckPath H hk hT₀ hG hfree htop_max z).steps i =
      toDyckStep (algBRecords H T₀ G z i) := by rfl

/-- Every Algorithm (B) generalized Dyck path has height bounded by `|V| - 1`. -/
theorem algBDyckPath_isHeightBounded (H : UniformHypergraph k V) (hk : 1 ≤ k) {n : ℕ}
    {T₀ : SkeletonTree H} (hT₀ : T₀.verts = Finset.univ)
    {G : UniformHypergraph k (Σ _ : V, Fin n)} (hG : IsBlowUp H (fun _ ↦ Fin n) G)
    (hfree : ¬ HasTransversal H (fun _ ↦ Fin n) G) {top : V} (htop_max : ∀ v : V, v ≤ top)
    {s : ℕ} (z : Fin s → Fin n) :
    (algBDyckPath H hk hT₀ hG hfree htop_max z).IsHeightBounded (Fintype.card V - 1) := by
  intro t ht
  have hcast : ((algBDyckPath H hk hT₀ hG hfree htop_max z).height t : ℤ) =
      (#(algBState H T₀ G z t).1 : ℤ) := by
    rw [GenDyckPath.intCast_height, GenDyckPath.prefixSum_def, Nat.cast_zero, zero_add]
    exact sum_prefix_toDyckStep_eq hk hT₀ hG hfree htop_max z t ht
  have hcard : (algBDyckPath H hk hT₀ hG hfree htop_max z).height t =
      #(algBState H T₀ G z t).1 := Int.ofNat.inj hcast
  have hlt := card_lt_card_verts_of_isPartialTransversal hG hfree
    (algBState_invariant hk hT₀ hG hfree htop_max z t ht).1
  omega

/-- The final partial transversal `(algBState H T₀ G z s).1` has strictly fewer than `|V|`
vertices. -/
theorem card_final_lt_card_verts (H : UniformHypergraph k V) (hk : 1 ≤ k) {n : ℕ}
    {T₀ : SkeletonTree H} (hT₀ : T₀.verts = Finset.univ)
    {G : UniformHypergraph k (Σ _ : V, Fin n)} (hG : IsBlowUp H (fun _ ↦ Fin n) G)
    (hfree : ¬ HasTransversal H (fun _ ↦ Fin n) G) {top : V} (htop_max : ∀ v : V, v ≤ top)
    {s : ℕ} (z : Fin s → Fin n) :
    #(algBState H T₀ G z s).1 < Fintype.card V :=
  card_lt_card_verts_of_isPartialTransversal hG hfree
    (algBState_invariant hk hT₀ hG hfree htop_max z s le_rfl).1

end PathConstruction

end DyckProjection

end Papers.arxiv_2108_13709

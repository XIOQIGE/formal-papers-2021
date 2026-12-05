module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Sehrawat, Bikash Bhattacharjya, "RNA
   Number of Some Parity Signed Generalized Petersen Graphs", arXiv:2110.03264,
   https://arxiv.org/abs/2110.03264. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RnaCutCharacterization
public import PaperLib.Combinatorics.SimpleGraph.GeneralizedPetersen.Basic

/-!
# Preliminaries and Generalized Petersen Cut Decomposition (`arXiv:2110.03264`)

This module records the paper-level instantiations of Section 2 background evaluations from
`arXiv:2110.03264` and develops the outer/inner/spoke cut-size decomposition of
`SimpleGraph.generalizedPetersenGraph n k` on top of
`PaperLib.Combinatorics.SimpleGraph.CyclePower` and
`PaperLib.Combinatorics.SimpleGraph.RnaCutCharacterization`:

1. **Cited Section 2 baseline *rna* numbers**:
   - `Papers.arxiv_2110_03264.rnaOfPath`: path graphs `pathGraph n` (`2 ≤ n`).
   - `Papers.arxiv_2110_03264.rnaOfCycle`: cycle graphs `cycleGraph n` (`3 ≤ n`).
   - `Papers.arxiv_2110_03264.rnaOfStar`: star graphs `completeBipartiteGraph Unit (Fin n)`.
   - `Papers.arxiv_2110_03264.rnaOfWheel_repaired`: wheel graphs `wheelGraph (n - 1)` on `n`
     vertices (`4 ≤ n`), repaired from `⌈(n + 4) / 2⌉` to `⌊n / 2⌋ + 2 = ⌊(n + 4) / 2⌋`.
   - `Papers.arxiv_2110_03264.rnaOfComplete`: complete graphs `⊤ : SimpleGraph (Fin n)`.
2. **Outer, inner, and spoke cut decomposition of `P(n, k)`**:
   - `Papers.arxiv_2110_03264.gpOuterSet`, `Papers.arxiv_2110_03264.gpInnerSet`, and
     `Papers.arxiv_2110_03264.gpSpokeCrossFinset` with `@[simp]` membership and complement APIs.
   - `Papers.arxiv_2110_03264.card_edgeBoundaryFinset_generalizedPetersenGraph`: exact additive
     decomposition into `stepGraph n 1`, `stepGraph n k`, and crossing spokes.
   - Cardinality, parity, extremal-spoke, shift-invariance, and equicut upper-bound helpers.

## Main declarations

* `Papers.arxiv_2110_03264.rnaOfPath`, `Papers.arxiv_2110_03264.rnaOfCycle`,
  `Papers.arxiv_2110_03264.rnaOfStar`, `Papers.arxiv_2110_03264.rnaOfWheel_repaired`,
  `Papers.arxiv_2110_03264.rnaOfComplete`.
* `Papers.arxiv_2110_03264.gpOuterSet`, `Papers.arxiv_2110_03264.gpInnerSet`,
  `Papers.arxiv_2110_03264.gpSpokeCrossFinset`,
  `Papers.arxiv_2110_03264.card_edgeBoundaryFinset_generalizedPetersenGraph`,
  `Papers.arxiv_2110_03264.card_gpOuterSet_add_card_gpInnerSet`,
  `Papers.arxiv_2110_03264.card_gpSpokeCrossFinset_mod_two`,
  `Papers.arxiv_2110_03264.natAbs_sub_card_gpOuter_inner_le_spokes`,
  `Papers.arxiv_2110_03264.card_edgeBoundaryFinset_gp_map_gpShift`,
  `Papers.arxiv_2110_03264.rnaNumber_generalizedPetersenGraph_le_of_set`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.03264`):

* Section 2, Definitions (L120–132): canonical `SimpleGraph.paritySignature`,
  `SimpleGraph.IsParitySignature`, `SimpleGraph.rnaNumber`.
* `` (L138–140): `Papers.arxiv_2110_03264.rnaOfPath`.
* `` (L142–144): `Papers.arxiv_2110_03264.rnaOfCycle`.
* `` (L146–148): `Papers.arxiv_2110_03264.rnaOfStar`.
* `` (L150–154, repaired):
  `Papers.arxiv_2110_03264.rnaOfWheel_repaired`.
* `` (L156–158): `Papers.arxiv_2110_03264.rnaOfComplete`.
* Section 3 definitions (`P(n, k)`, outer/inner cycles, spokes, ``,
  L166–176): `SimpleGraph.generalizedPetersenGraph`, `SimpleGraph.induce`, and the cut
  decomposition declarations above.

## Formalization Notes

At `main.tex:150-154` (``), the paper defines `W_n` on `n` vertices and
states `\sigma^-(W_n) = \lceil (n + 4) / 2 \rceil`, which fails for every odd `n ≥ 5`; the sharp
value `⌊n / 2⌋ + 2 = ⌊(n + 4) / 2⌋` is given in `rnaOfWheel_repaired`, and the counterexample is
formalized in `Papers/arxiv_2110_03264/ErrataCounterexamples.lean`.
-/

public section

open SimpleGraph Finset

namespace Papers.arxiv_2110_03264

/-! ### 1. Section 2 Cited Baseline Evaluations -/

section CitedBaselines

/-- A finite path graph on `n ≥ 2` vertices has *rna* number `1`. -/
theorem rnaOfPath {n : ℕ} (hn : 2 ≤ n) : (pathGraph n).rnaNumber = 1 :=
  SimpleGraph.rnaNumber_pathGraph hn

/-- A finite cycle graph on `n ≥ 3` vertices has *rna* number `2`. -/
theorem rnaOfCycle {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).rnaNumber = 2 :=
  SimpleGraph.rnaNumber_cycleGraph hn

/-- The star graph `completeBipartiteGraph Unit (Fin n)` has *rna* number
`⌈n / 2⌉ = (n + 1) / 2`. -/
theorem rnaOfStar (n : ℕ) [DecidableRel (completeBipartiteGraph Unit (Fin n)).Adj] :
    (completeBipartiteGraph Unit (Fin n)).rnaNumber = (n + 1) / 2 :=
  SimpleGraph.rnaNumber_completeBipartite_unit n

/-- For `4 ≤ n`, the `n`-vertex wheel graph `wheelGraph (n - 1)` has *rna* number `n / 2 + 2`
(equivalently `(n + 4) / 2`). -/
theorem rnaOfWheel_repaired {n : ℕ} (hn : 4 ≤ n) : (wheelGraph (n - 1)).rnaNumber = n / 2 + 2 := by
  have h := SimpleGraph.rnaNumber_wheelGraph (m := n - 1) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at h

/-- The complete graph `⊤ : SimpleGraph (Fin n)` has *rna* number `(n / 2) * ((n + 1) / 2)`. -/
theorem rnaOfComplete (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).rnaNumber = (n / 2) * ((n + 1) / 2) := by
  rw [SimpleGraph.rnaNumber_top, Fintype.card_fin]

end CitedBaselines

/-! ### 2. Outer, Inner, and Spoke Decomposition of Generalized Petersen Cuts -/

section GeneralizedPetersenCuts

/-- The outer-cycle vertex indices `i : Fin n` whose outer vertex `.inl (ZMod.finEquiv n i)`
lies in `A`. -/
@[expose] def gpOuterSet (n : ℕ) [NeZero n] (A : Finset (ZMod n ⊕ ZMod n)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ Sum.inl (ZMod.finEquiv n i) ∈ A

/-- Definitional expansion of `gpOuterSet`. -/
theorem gpOuterSet_def (n : ℕ) [NeZero n] (A : Finset (ZMod n ⊕ ZMod n)) :
    gpOuterSet n A = Finset.univ.filter fun i ↦ Sum.inl (ZMod.finEquiv n i) ∈ A :=
  rfl

/-- Membership characterization for `gpOuterSet`. -/
@[simp, grind =]
theorem mem_gpOuterSet_iff {n : ℕ} [NeZero n] {A : Finset (ZMod n ⊕ ZMod n)} {i : Fin n} :
    i ∈ gpOuterSet n A ↔ Sum.inl (ZMod.finEquiv n i) ∈ A := by
  simp [gpOuterSet_def]

/-- Complement of `gpOuterSet`. -/
@[simp, grind =]
theorem gpOuterSet_compl {n : ℕ} [NeZero n] (A : Finset (ZMod n ⊕ ZMod n)) :
    gpOuterSet n Aᶜ = (gpOuterSet n A)ᶜ := by
  ext i; simp

/-- The inner-cycle vertex indices `i : Fin n` whose inner vertex `.inr (ZMod.finEquiv n i)`
lies in `A`. -/
@[expose] def gpInnerSet (n : ℕ) [NeZero n] (A : Finset (ZMod n ⊕ ZMod n)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ Sum.inr (ZMod.finEquiv n i) ∈ A

/-- Definitional expansion of `gpInnerSet`. -/
theorem gpInnerSet_def (n : ℕ) [NeZero n] (A : Finset (ZMod n ⊕ ZMod n)) :
    gpInnerSet n A = Finset.univ.filter fun i ↦ Sum.inr (ZMod.finEquiv n i) ∈ A :=
  rfl

/-- Membership characterization for `gpInnerSet`. -/
@[simp, grind =]
theorem mem_gpInnerSet_iff {n : ℕ} [NeZero n] {A : Finset (ZMod n ⊕ ZMod n)} {i : Fin n} :
    i ∈ gpInnerSet n A ↔ Sum.inr (ZMod.finEquiv n i) ∈ A := by
  simp [gpInnerSet_def]

/-- Complement of `gpInnerSet`. -/
@[simp, grind =]
theorem gpInnerSet_compl {n : ℕ} [NeZero n] (A : Finset (ZMod n ⊕ ZMod n)) :
    gpInnerSet n Aᶜ = (gpInnerSet n A)ᶜ := by
  ext i; simp

/-- The index set `i : ZMod n` of spokes `{.inl i, .inr i}` crossing between `A` and `Aᶜ`. -/
@[expose] def gpSpokeCrossFinset (n : ℕ) [NeZero n] (A : Finset (ZMod n ⊕ ZMod n)) :
    Finset (ZMod n) :=
  Finset.univ.filter fun i ↦
    (Sum.inl i ∈ A ∧ Sum.inr i ∉ A) ∨ (Sum.inr i ∈ A ∧ Sum.inl i ∉ A)

/-- Definitional expansion of `gpSpokeCrossFinset`. -/
theorem gpSpokeCrossFinset_def (n : ℕ) [NeZero n] (A : Finset (ZMod n ⊕ ZMod n)) :
    gpSpokeCrossFinset n A = Finset.univ.filter fun i ↦
      (Sum.inl i ∈ A ∧ Sum.inr i ∉ A) ∨ (Sum.inr i ∈ A ∧ Sum.inl i ∉ A) :=
  rfl

/-- Membership characterization for `gpSpokeCrossFinset`. -/
@[simp, grind =]
theorem mem_gpSpokeCrossFinset_iff {n : ℕ} [NeZero n] {A : Finset (ZMod n ⊕ ZMod n)}
    {i : ZMod n} :
    i ∈ gpSpokeCrossFinset n A ↔
      (Sum.inl i ∈ A ∧ Sum.inr i ∉ A) ∨ (Sum.inr i ∈ A ∧ Sum.inl i ∉ A) := by
  simp [gpSpokeCrossFinset_def]

/-- Complement invariance of `gpSpokeCrossFinset`. -/
@[simp, grind =]
theorem gpSpokeCrossFinset_compl {n : ℕ} [NeZero n] (A : Finset (ZMod n ⊕ ZMod n)) :
    gpSpokeCrossFinset n Aᶜ = gpSpokeCrossFinset n A := by
  ext i; simp only [mem_gpSpokeCrossFinset_iff, Finset.mem_compl]; tauto

private lemma zmod_finEquiv_mk {n j : ℕ} [NeZero n] (hj : j < n) :
    ZMod.finEquiv n ⟨j, hj⟩ = (j : ZMod n) := by
  apply ZMod.val_injective n
  rw [ZMod.val_natCast_of_lt hj]
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    change (Fin.mk j hj).val = j
    rfl

private lemma stepGraph_adj_iff_zmod_finEquiv {n j : ℕ} [NeZero n] (hj1 : 1 ≤ j)
    (hj2 : 2 * j < n) {a b : Fin n} :
    (stepGraph n j).Adj a b ↔
      ZMod.finEquiv n a ≠ ZMod.finEquiv n b ∧
        (ZMod.finEquiv n b = ZMod.finEquiv n a + (j : ZMod n) ∨
          ZMod.finEquiv n a = ZMod.finEquiv n b + (j : ZMod n)) := by
  rw [stepGraph_adj_iff]
  have heq_sub : ∀ x y : Fin n, (x - y).val = j ↔
      ZMod.finEquiv n x = ZMod.finEquiv n y + (j : ZMod n) := fun x y ↦ by
    have hj_lt : j < n := by omega
    constructor
    · intro h
      have hfin : x - y = ⟨j, hj_lt⟩ := Fin.ext h
      have hmap := congrArg (ZMod.finEquiv n) hfin
      rw [map_sub, zmod_finEquiv_mk hj_lt] at hmap
      exact sub_eq_iff_eq_add'.mp hmap
    · intro h
      have hmap : ZMod.finEquiv n (x - y) = ZMod.finEquiv n ⟨j, hj_lt⟩ := by
        rw [map_sub, zmod_finEquiv_mk hj_lt]
        exact sub_eq_iff_eq_add'.mpr h
      exact congrArg Fin.val ((ZMod.finEquiv n).injective hmap)
  constructor
  · rintro ⟨hne, h1 | h2⟩
    · exact ⟨(ZMod.finEquiv n).injective.ne hne, Or.inr ((heq_sub a b).mp h1)⟩
    · exact ⟨(ZMod.finEquiv n).injective.ne hne, Or.inl ((heq_sub b a).mp h2)⟩
  · rintro ⟨hne, h1 | h2⟩
    · exact ⟨fun h ↦ hne (congrArg (ZMod.finEquiv n) h), Or.inr ((heq_sub b a).mpr h1)⟩
    · exact ⟨fun h ↦ hne (congrArg (ZMod.finEquiv n) h), Or.inl ((heq_sub a b).mpr h2)⟩

private lemma sym2_map_sum_inl_inj (n : ℕ) [NeZero n] :
    Function.Injective (Sym2.map fun i : Fin n ↦ Sum.inl (ZMod.finEquiv n i) :
      Sym2 (Fin n) → Sym2 (ZMod n ⊕ ZMod n)) :=
  Sym2.map.injective (Sum.inl_injective.comp (EmbeddingLike.injective _))

private lemma sym2_map_sum_inr_inj (n : ℕ) [NeZero n] :
    Function.Injective (Sym2.map fun i : Fin n ↦ Sum.inr (ZMod.finEquiv n i) :
      Sym2 (Fin n) → Sym2 (ZMod n ⊕ ZMod n)) :=
  Sym2.map.injective (Sum.inr_injective.comp (EmbeddingLike.injective _))

private lemma sym2_spoke_inj (n : ℕ) :
    Function.Injective (fun i : ZMod n ↦ s(Sum.inl i, Sum.inr i) :
      ZMod n → Sym2 (ZMod n ⊕ ZMod n)) := fun i j hij ↦ by
  rcases Sym2.eq_iff.mp hij with ⟨hi, _⟩ | ⟨hns, _⟩
  · exact Sum.inl.inj hi
  · cases hns

/-- **Exact edge-boundary decomposition of `GP(n, k)`**: for `3 ≤ n`, `1 ≤ k`, and `2 * k < n`,
every vertex subset `A ⊆ V(GP(n, k))` splits `|(GP n k).edgeBoundaryFinset A|` into the outer-cycle
cut in `stepGraph n 1`, the inner-cycle cut in `stepGraph n k`, and the crossing spokes. -/
theorem card_edgeBoundaryFinset_generalizedPetersenGraph {n k : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hk : 1 ≤ k) (hnk : 2 * k < n) (A : Finset (ZMod n ⊕ ZMod n)) :
    ((generalizedPetersenGraph n k).edgeBoundaryFinset A).card =
      ((stepGraph n 1).edgeBoundaryFinset (gpOuterSet n A)).card +
        ((stepGraph n k).edgeBoundaryFinset (gpInnerSet n A)).card +
        (gpSpokeCrossFinset n A).card := by
  let fOut : Sym2 (Fin n) ↪ Sym2 (ZMod n ⊕ ZMod n) :=
    ⟨Sym2.map fun i ↦ Sum.inl (ZMod.finEquiv n i), sym2_map_sum_inl_inj n⟩
  let fIn : Sym2 (Fin n) ↪ Sym2 (ZMod n ⊕ ZMod n) :=
    ⟨Sym2.map fun i ↦ Sum.inr (ZMod.finEquiv n i), sym2_map_sum_inr_inj n⟩
  let fSp : ZMod n ↪ Sym2 (ZMod n ⊕ ZMod n) :=
    ⟨fun i ↦ s(Sum.inl i, Sum.inr i), sym2_spoke_inj n⟩
  let Eo := ((stepGraph n 1).edgeBoundaryFinset (gpOuterSet n A)).map fOut
  let Ei := ((stepGraph n k).edgeBoundaryFinset (gpInnerSet n A)).map fIn
  let Es := (gpSpokeCrossFinset n A).map fSp
  have hd_oi : Disjoint Eo Ei := by
    rw [Finset.disjoint_left]
    intro e heO heI
    obtain ⟨e1, -, rfl⟩ := Finset.mem_map.mp heO
    obtain ⟨e2, -, h2⟩ := Finset.mem_map.mp heI
    induction e1 using Sym2.inductionOn with
    | _ a b =>
      induction e2 using Sym2.inductionOn with
      | _ c d =>
        change s(Sum.inr (ZMod.finEquiv n c), Sum.inr (ZMod.finEquiv n d)) =
          s(Sum.inl (ZMod.finEquiv n a), Sum.inl (ZMod.finEquiv n b)) at h2
        simp at h2
  have hd_os : Disjoint Eo Es := by
    rw [Finset.disjoint_left]
    intro e heO heS
    obtain ⟨e1, -, rfl⟩ := Finset.mem_map.mp heO
    obtain ⟨i, -, h2⟩ := Finset.mem_map.mp heS
    induction e1 using Sym2.inductionOn with
    | _ a b =>
      change s(Sum.inl i, Sum.inr i) =
        s(Sum.inl (ZMod.finEquiv n a), Sum.inl (ZMod.finEquiv n b)) at h2
      simp at h2
  have hd_is : Disjoint Ei Es := by
    rw [Finset.disjoint_left]
    intro e heI heS
    obtain ⟨e1, -, rfl⟩ := Finset.mem_map.mp heI
    obtain ⟨i, -, h2⟩ := Finset.mem_map.mp heS
    induction e1 using Sym2.inductionOn with
    | _ a b =>
      change s(Sum.inl i, Sum.inr i) =
        s(Sum.inr (ZMod.finEquiv n a), Sum.inr (ZMod.finEquiv n b)) at h2
      simp at h2
  have hpart : (generalizedPetersenGraph n k).edgeBoundaryFinset A = Eo ∪ Ei ∪ Es := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [Finset.mem_union, Finset.mem_union, sym2_mem_edgeBoundaryFinset_iff]
      cases x with
      | inl i =>
        cases y with
        | inl j =>
          have hnotEi : s(Sum.inl i, Sum.inl j) ∉ Ei := by
            intro h
            obtain ⟨e', -, he'⟩ := Finset.mem_map.mp h
            induction e' using Sym2.inductionOn with
            | _ a b =>
              change s(Sum.inr (ZMod.finEquiv n a), Sum.inr (ZMod.finEquiv n b)) =
                s(Sum.inl i, Sum.inl j) at he'
              simp at he'
          have hnotEs : s(Sum.inl i, Sum.inl j) ∉ Es := by
            intro h
            obtain ⟨z, -, hz⟩ := Finset.mem_map.mp h
            change s(Sum.inl z, Sum.inr z) = s(Sum.inl i, Sum.inl j) at hz
            simp at hz
          have hmemEo : s(Sum.inl i, Sum.inl j) ∈ Eo ↔
              (generalizedPetersenGraph n k).Adj (.inl i) (.inl j) ∧
                ((.inl i ∈ A ∧ .inl j ∉ A) ∨ (.inl j ∈ A ∧ .inl i ∉ A)) := by
            let a := (ZMod.finEquiv n).symm i
            let b := (ZMod.finEquiv n).symm j
            have ha : ZMod.finEquiv n a = i := (ZMod.finEquiv n).apply_symm_apply i
            have hb : ZMod.finEquiv n b = j := (ZMod.finEquiv n).apply_symm_apply j
            simp only [Eo, Finset.mem_map, fOut, Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨e', he', heq⟩
              have he'_eq : e' = s(a, b) := by
                apply sym2_map_sum_inl_inj n
                simpa [ha, hb] using heq
              subst he'_eq
              obtain ⟨hadj, hside⟩ := sym2_mem_edgeBoundaryFinset_iff.mp he'
              have hadj' := (stepGraph_adj_iff_zmod_finEquiv (by omega) (by omega)).mp hadj
              rw [ha, hb] at hadj'
              refine ⟨by simpa [generalizedPetersenGraph_adj_inl_inl] using hadj', ?_⟩
              simpa [ha, hb] using hside
            · rintro ⟨hadj, hside⟩
              refine ⟨s(a, b), sym2_mem_edgeBoundaryFinset_iff.mpr ⟨?_, ?_⟩, by simp [ha, hb]⟩
              · rw [stepGraph_adj_iff_zmod_finEquiv (by omega) (by omega), ha, hb]
                simpa [generalizedPetersenGraph_adj_inl_inl] using hadj
              · simpa [ha, hb] using hside
          simp [hnotEi, hnotEs, hmemEo]
        | inr j =>
          have hnotEo : s(Sum.inl i, Sum.inr j) ∉ Eo := by
            intro h
            obtain ⟨e', -, he'⟩ := Finset.mem_map.mp h
            induction e' using Sym2.inductionOn with
            | _ a b =>
              change s(Sum.inl (ZMod.finEquiv n a), Sum.inl (ZMod.finEquiv n b)) =
                s(Sum.inl i, Sum.inr j) at he'
              simp at he'
          have hnotEi : s(Sum.inl i, Sum.inr j) ∉ Ei := by
            intro h
            obtain ⟨e', -, he'⟩ := Finset.mem_map.mp h
            induction e' using Sym2.inductionOn with
            | _ a b =>
              change s(Sum.inr (ZMod.finEquiv n a), Sum.inr (ZMod.finEquiv n b)) =
                s(Sum.inl i, Sum.inr j) at he'
              simp at he'
          have hmemEs : s(Sum.inl i, Sum.inr j) ∈ Es ↔
              i = j ∧ ((.inl i ∈ A ∧ .inr j ∉ A) ∨ (.inr j ∈ A ∧ .inl i ∉ A)) := by
            simp only [Es, Finset.mem_map, fSp, Function.Embedding.coeFn_mk,
              mem_gpSpokeCrossFinset_iff]
            constructor
            · rintro ⟨z, hz, hzeq⟩
              rcases Sym2.eq_iff.mp hzeq with ⟨hi, hj⟩ | ⟨hns, _⟩
              · have hzi := Sum.inl.inj hi
                have hzj := Sum.inr.inj hj
                subst hzi hzj
                exact ⟨rfl, hz⟩
              · cases hns
            · rintro ⟨rfl, hside⟩
              exact ⟨i, hside, rfl⟩
          simpa [hnotEo, hnotEi] using hmemEs.symm
      | inr i =>
        cases y with
        | inl j =>
          have hnotEo : s(Sum.inr i, Sum.inl j) ∉ Eo := by
            intro h
            obtain ⟨e', -, he'⟩ := Finset.mem_map.mp h
            induction e' using Sym2.inductionOn with
            | _ a b =>
              change s(Sum.inl (ZMod.finEquiv n a), Sum.inl (ZMod.finEquiv n b)) =
                s(Sum.inr i, Sum.inl j) at he'
              simp at he'
          have hnotEi : s(Sum.inr i, Sum.inl j) ∉ Ei := by
            intro h
            obtain ⟨e', -, he'⟩ := Finset.mem_map.mp h
            induction e' using Sym2.inductionOn with
            | _ a b =>
              change s(Sum.inr (ZMod.finEquiv n a), Sum.inr (ZMod.finEquiv n b)) =
                s(Sum.inr i, Sum.inl j) at he'
              simp at he'
          have hmemEs : s(Sum.inr i, Sum.inl j) ∈ Es ↔
              i = j ∧ ((.inr i ∈ A ∧ .inl j ∉ A) ∨ (.inl j ∈ A ∧ .inr i ∉ A)) := by
            rw [Sym2.eq_swap]
            simp only [Es, Finset.mem_map, fSp, Function.Embedding.coeFn_mk,
              mem_gpSpokeCrossFinset_iff]
            constructor
            · rintro ⟨z, hz, hzeq⟩
              rcases Sym2.eq_iff.mp hzeq with ⟨hj, hi⟩ | ⟨hns, _⟩
              · have hzj := Sum.inl.inj hj
                have hzi := Sum.inr.inj hi
                subst hzj hzi
                exact ⟨rfl, hz.symm⟩
              · cases hns
            · rintro ⟨rfl, hside⟩
              exact ⟨i, hside.symm, rfl⟩
          simpa [hnotEo, hnotEi] using hmemEs.symm
        | inr j =>
          have hnotEo : s(Sum.inr i, Sum.inr j) ∉ Eo := by
            intro h
            obtain ⟨e', -, he'⟩ := Finset.mem_map.mp h
            induction e' using Sym2.inductionOn with
            | _ a b =>
              change s(Sum.inl (ZMod.finEquiv n a), Sum.inl (ZMod.finEquiv n b)) =
                s(Sum.inr i, Sum.inr j) at he'
              simp at he'
          have hnotEs : s(Sum.inr i, Sum.inr j) ∉ Es := by
            intro h
            obtain ⟨z, -, hz⟩ := Finset.mem_map.mp h
            change s(Sum.inl z, Sum.inr z) = s(Sum.inr i, Sum.inr j) at hz
            simp at hz
          have hmemEi : s(Sum.inr i, Sum.inr j) ∈ Ei ↔
              (generalizedPetersenGraph n k).Adj (.inr i) (.inr j) ∧
                ((.inr i ∈ A ∧ .inr j ∉ A) ∨ (.inr j ∈ A ∧ .inr i ∉ A)) := by
            let a := (ZMod.finEquiv n).symm i
            let b := (ZMod.finEquiv n).symm j
            have ha : ZMod.finEquiv n a = i := (ZMod.finEquiv n).apply_symm_apply i
            have hb : ZMod.finEquiv n b = j := (ZMod.finEquiv n).apply_symm_apply j
            simp only [Ei, Finset.mem_map, fIn, Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨e', he', heq⟩
              have he'_eq : e' = s(a, b) := by
                apply sym2_map_sum_inr_inj n
                simpa [ha, hb] using heq
              subst he'_eq
              obtain ⟨hadj, hside⟩ := sym2_mem_edgeBoundaryFinset_iff.mp he'
              have hadj' := (stepGraph_adj_iff_zmod_finEquiv hk hnk).mp hadj
              rw [ha, hb] at hadj'
              refine ⟨by simpa [generalizedPetersenGraph_adj_inr_inr] using hadj', ?_⟩
              simpa [ha, hb] using hside
            · rintro ⟨hadj, hside⟩
              refine ⟨s(a, b), sym2_mem_edgeBoundaryFinset_iff.mpr ⟨?_, ?_⟩, by simp [ha, hb]⟩
              · rw [stepGraph_adj_iff_zmod_finEquiv hk hnk, ha, hb]
                simpa [generalizedPetersenGraph_adj_inr_inr] using hadj
              · simpa [ha, hb] using hside
          simp [hnotEo, hnotEs, hmemEi]
  rw [hpart, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_os, hd_is⟩),
    Finset.card_union_of_disjoint hd_oi]
  simp [Eo, Ei, Es]

/-- Sum of outer and inner vertex counts in `A`. -/
theorem card_gpOuterSet_add_card_gpInnerSet {n : ℕ} [NeZero n]
    (A : Finset (ZMod n ⊕ ZMod n)) :
    (gpOuterSet n A).card + (gpInnerSet n A).card = A.card := by
  let fL : Fin n ↪ ZMod n ⊕ ZMod n :=
    ⟨fun i ↦ .inl (ZMod.finEquiv n i), Sum.inl_injective.comp (EmbeddingLike.injective _)⟩
  let fR : Fin n ↪ ZMod n ⊕ ZMod n :=
    ⟨fun i ↦ .inr (ZMod.finEquiv n i), Sum.inr_injective.comp (EmbeddingLike.injective _)⟩
  have hdisj : Disjoint ((gpOuterSet n A).map fL) ((gpInnerSet n A).map fR) := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hxL
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hxR
    exact (by cases hb)
  have hunion : A = (gpOuterSet n A).map fL ∪ (gpInnerSet n A).map fR := by
    ext x
    cases x with
    | inl z =>
      simp only [Finset.mem_union, Finset.mem_map, fL, fR, Function.Embedding.coeFn_mk,
        mem_gpOuterSet_iff, reduceCtorEq, and_false, exists_false, or_false]
      refine ⟨fun h ↦ ⟨(ZMod.finEquiv n).symm z, ?_, ?_⟩,
        fun ⟨a, ha, hae⟩ ↦ ?_⟩
      · simpa using h
      · exact congrArg Sum.inl ((ZMod.finEquiv n).apply_symm_apply z)
      · exact (Sum.inl.inj hae) ▸ ha
    | inr z =>
      simp only [Finset.mem_union, Finset.mem_map, fL, fR, Function.Embedding.coeFn_mk,
        mem_gpInnerSet_iff, reduceCtorEq, and_false, exists_false, false_or]
      refine ⟨fun h ↦ ⟨(ZMod.finEquiv n).symm z, ?_, ?_⟩,
        fun ⟨a, ha, hae⟩ ↦ ?_⟩
      · simpa using h
      · exact congrArg Sum.inr ((ZMod.finEquiv n).apply_symm_apply z)
      · exact (Sum.inr.inj hae) ▸ ha
  conv_rhs => rw [hunion]
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

/-- Decomposition of `A.card` as `2 * (#common spokes) + #(crossing spokes)`, together with the
exact outer/inner size difference bound. -/
theorem card_gpSpokeCrossFinset_and_diff {n : ℕ} [NeZero n] (A : Finset (ZMod n ⊕ ZMod n)) :
    2 * (Finset.univ.filter fun i : ZMod n ↦ .inl i ∈ A ∧ .inr i ∈ A).card +
        (gpSpokeCrossFinset n A).card = A.card ∧
      Int.natAbs (((gpOuterSet n A).card : ℤ) - ((gpInnerSet n A).card : ℤ)) ≤
        (gpSpokeCrossFinset n A).card := by
  let Sboth : Finset (ZMod n) := Finset.univ.filter fun i ↦ .inl i ∈ A ∧ .inr i ∈ A
  let SonlyU : Finset (ZMod n) := Finset.univ.filter fun i ↦ .inl i ∈ A ∧ .inr i ∉ A
  let SonlyV : Finset (ZMod n) := Finset.univ.filter fun i ↦ .inr i ∈ A ∧ .inl i ∉ A
  have hd_bu : Disjoint Sboth SonlyU := by
    rw [Finset.disjoint_left]
    intro i hb hu
    exact (Finset.mem_filter.mp hu).2.2 (Finset.mem_filter.mp hb).2.2
  have hd_bv : Disjoint Sboth SonlyV := by
    rw [Finset.disjoint_left]
    intro i hb hv
    exact (Finset.mem_filter.mp hv).2.2 (Finset.mem_filter.mp hb).2.1
  have hd_uv : Disjoint SonlyU SonlyV := by
    rw [Finset.disjoint_left]
    intro i hu hv
    exact (Finset.mem_filter.mp hu).2.2 (Finset.mem_filter.mp hv).2.1
  have hsp : gpSpokeCrossFinset n A = SonlyU ∪ SonlyV := by
    ext i
    simp [SonlyU, SonlyV, or_and_left]
  have hout : (gpOuterSet n A).map (ZMod.finEquiv n).toEquiv.toEmbedding = Sboth ∪ SonlyU := by
    ext z
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_gpOuterSet_iff,
      Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Sboth, SonlyU]
    constructor
    · rintro ⟨a, ha, rfl⟩
      by_cases hr : .inr (ZMod.finEquiv n a) ∈ A
      · exact Or.inl ⟨ha, hr⟩
      · exact Or.inr ⟨ha, hr⟩
    · intro h
      refine ⟨(ZMod.finEquiv n).symm z, ?_, (ZMod.finEquiv n).apply_symm_apply z⟩
      rcases h with ⟨hl, _⟩ | ⟨hl, _⟩ <;> simpa using hl
  have hin : (gpInnerSet n A).map (ZMod.finEquiv n).toEquiv.toEmbedding = Sboth ∪ SonlyV := by
    ext z
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_gpInnerSet_iff,
      Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Sboth, SonlyV]
    constructor
    · rintro ⟨a, ha, rfl⟩
      by_cases hl : .inl (ZMod.finEquiv n a) ∈ A
      · exact Or.inl ⟨hl, ha⟩
      · exact Or.inr ⟨ha, hl⟩
    · intro h
      refine ⟨(ZMod.finEquiv n).symm z, ?_, (ZMod.finEquiv n).apply_symm_apply z⟩
      rcases h with ⟨_, hr⟩ | ⟨hr, _⟩ <;> simpa using hr
  have hcardU : (gpOuterSet n A).card = Sboth.card + SonlyU.card := by
    rw [← Finset.card_map (ZMod.finEquiv n).toEquiv.toEmbedding, hout,
      Finset.card_union_of_disjoint hd_bu]
  have hcardV : (gpInnerSet n A).card = Sboth.card + SonlyV.card := by
    rw [← Finset.card_map (ZMod.finEquiv n).toEquiv.toEmbedding, hin,
      Finset.card_union_of_disjoint hd_bv]
  have hcardSp : (gpSpokeCrossFinset n A).card = SonlyU.card + SonlyV.card := by
    rw [hsp, Finset.card_union_of_disjoint hd_uv]
  have hsum := card_gpOuterSet_add_card_gpInnerSet A
  change 2 * Sboth.card + (gpSpokeCrossFinset n A).card = A.card ∧ _
  rw [hcardU, hcardV] at hsum ⊢
  rw [hcardSp]
  refine ⟨by omega, ?_⟩
  omega

/-- Parity of crossing spokes matches parity of `A.card`. -/
theorem card_gpSpokeCrossFinset_mod_two {n : ℕ} [NeZero n] (A : Finset (ZMod n ⊕ ZMod n)) :
    (gpSpokeCrossFinset n A).card % 2 = A.card % 2 := by
  have h := (card_gpSpokeCrossFinset_and_diff A).1
  omega

/-- Absolute difference of outer and inner vertex counts is bounded by crossing spokes. -/
theorem natAbs_sub_card_gpOuter_inner_le_spokes {n : ℕ} [NeZero n]
    (A : Finset (ZMod n ⊕ ZMod n)) :
    Int.natAbs (((gpOuterSet n A).card : ℤ) - ((gpInnerSet n A).card : ℤ)) ≤
      (gpSpokeCrossFinset n A).card :=
  (card_gpSpokeCrossFinset_and_diff A).2

/-- If `A` has cardinality `n` and contains no outer vertices or all outer vertices, then all `n`
spokes cross `A`. -/
theorem card_gpSpokeCrossFinset_eq_of_outer_extremal {n : ℕ} [NeZero n]
    {A : Finset (ZMod n ⊕ ZMod n)} (hA : A.card = n)
    (hext : (gpOuterSet n A).card = 0 ∨ (gpOuterSet n A).card = n) :
    (gpSpokeCrossFinset n A).card = n := by
  have hsum := card_gpOuterSet_add_card_gpInnerSet A
  have hle : (gpSpokeCrossFinset n A).card ≤ n := by
    calc (gpSpokeCrossFinset n A).card ≤ (Finset.univ : Finset (ZMod n)).card :=
          Finset.card_le_univ _
      _ = n := ZMod.card n
  have hdiff := natAbs_sub_card_gpOuter_inner_le_spokes A
  omega

/-- If `A` has cardinality `n` and contains no inner vertices or all inner vertices, then all `n`
spokes cross `A`. -/
theorem card_gpSpokeCrossFinset_eq_of_inner_extremal {n : ℕ} [NeZero n]
    {A : Finset (ZMod n ⊕ ZMod n)} (hA : A.card = n)
    (hext : (gpInnerSet n A).card = 0 ∨ (gpInnerSet n A).card = n) :
    (gpSpokeCrossFinset n A).card = n := by
  have hsum := card_gpOuterSet_add_card_gpInnerSet A
  have hle : (gpSpokeCrossFinset n A).card ≤ n := by
    calc (gpSpokeCrossFinset n A).card ≤ (Finset.univ : Finset (ZMod n)).card :=
          Finset.card_le_univ _
      _ = n := ZMod.card n
  have hdiff := natAbs_sub_card_gpOuter_inner_le_spokes A
  omega

/-- If `A` has cardinality `n` and fewer than `n` spokes cross `A`, then both `gpOuterSet n A`
and `gpInnerSet n A` are proper nonempty subsets of `Fin n`. -/
theorem gpOuter_inner_proper_nonempty_of_spokes_lt {n : ℕ} [NeZero n]
    {A : Finset (ZMod n ⊕ ZMod n)} (hA : A.card = n)
    (hsp : (gpSpokeCrossFinset n A).card < n) :
    (gpOuterSet n A).Nonempty ∧ (gpOuterSet n A)ᶜ.Nonempty ∧
      (gpInnerSet n A).Nonempty ∧ (gpInnerSet n A)ᶜ.Nonempty := by
  have hcardU_lt : (gpOuterSet n A).card < n := by
    by_contra hge
    have hle : (gpOuterSet n A).card ≤ n :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have hsp' := card_gpSpokeCrossFinset_eq_of_outer_extremal hA (Or.inr (by omega))
    omega
  have hcardU_pos : 0 < (gpOuterSet n A).card := by
    by_contra h0
    have hsp' := card_gpSpokeCrossFinset_eq_of_outer_extremal hA (Or.inl (by omega))
    omega
  have hcardV_lt : (gpInnerSet n A).card < n := by
    by_contra hge
    have hle : (gpInnerSet n A).card ≤ n :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have hsp' := card_gpSpokeCrossFinset_eq_of_inner_extremal hA (Or.inr (by omega))
    omega
  have hcardV_pos : 0 < (gpInnerSet n A).card := by
    by_contra h0
    have hsp' := card_gpSpokeCrossFinset_eq_of_inner_extremal hA (Or.inl (by omega))
    omega
  refine ⟨Finset.card_pos.mp hcardU_pos, Finset.card_pos.mp ?_, Finset.card_pos.mp hcardV_pos,
    Finset.card_pos.mp ?_⟩
  · rw [Finset.card_compl, Fintype.card_fin]; omega
  · rw [Finset.card_compl, Fintype.card_fin]; omega

/-- Shifting a subset `A` by `gpShift n k a` preserves its edge-boundary cardinality in
`GP(n, k)`. -/
theorem card_edgeBoundaryFinset_gp_map_gpShift {n k : ℕ} [NeZero n] (a : ZMod n)
    (A : Finset (ZMod n ⊕ ZMod n)) :
    ((generalizedPetersenGraph n k).edgeBoundaryFinset
        (A.map (gpShift n k a).toEquiv.toEmbedding)).card =
      ((generalizedPetersenGraph n k).edgeBoundaryFinset A).card := by
  rw [card_edgeBoundaryFinset_eq_directedCutCard, card_edgeBoundaryFinset_eq_directedCutCard,
    directedCutCard_map_iso]

/-- Any `n`-element vertex subset `A ⊆ V(GP(n, k))` bounds
`(generalizedPetersenGraph n k).rnaNumber` above by its cut size. -/
theorem rnaNumber_generalizedPetersenGraph_le_of_set {n k : ℕ} [NeZero n]
    {A : Finset (ZMod n ⊕ ZMod n)} (hA : A.card = n) :
    (generalizedPetersenGraph n k).rnaNumber ≤
      ((generalizedPetersenGraph n k).edgeBoundaryFinset A).card := by
  refine SimpleGraph.rnaNumber_le_card_edgeBoundaryFinset (generalizedPetersenGraph n k) ?_
  rw [hA, Fintype.card_sum, ZMod.card n]
  omega

end GeneralizedPetersenCuts

end Papers.arxiv_2110_03264

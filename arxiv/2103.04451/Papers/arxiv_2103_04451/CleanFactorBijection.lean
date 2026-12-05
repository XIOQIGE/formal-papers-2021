module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Crespelle, Matthieu Latapy, Thi
   Ha Duong Phan, "On the Termination of Some Biclique Operators on Multipartite Graphs",
   arXiv:2103.04451v1, https://arxiv.org/abs/2103.04451v1, DOI:
   https://doi.org/10.1016/j.dam.2015.02.006. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04451.ChainBounds
public import Papers.arxiv_2103_04451.CleanFactorInductiveStepSurE

/-!
# Clean-Factor Bijection and Termination Theorems

Assembles the strong induction invariants from `CleanFactorInductiveStepSurE` into the
bijection theorem (`Theorem 1`), the graph termination theorem (`Theorem 2`), and the general
bipartite termination corollary (`Corollary 1`).

## Main declarations

- `isSome_cleanFactorSeries_iff_nonempty_strictMono`, `cleanCharSeqEquiv`, `cleanCharListEquiv`.
- `isSome_cleanFactorSeries_vertexCliqueIncidence_iff`, `cleanCharSeqVertexCliqueEquiv`,
  `cleanCharListVertexCliqueEquiv` (Theorem 1).
- `factorSeries_cleanFactorCandidates_vertexCliqueIncidence_eq_none`,
  `seriesTerminates_cleanFactorCandidates_vertexCliqueIncidence` (Theorem 2).
- `factorSeries_cleanFactorCandidates_eq_none_of_card_lt`,
  `seriesTerminates_cleanFactorCandidates` (Corollary 1).

## Source correspondence

- `Multipartie.tex` (`arXiv:2103.04451v1`):
  - Theorem 1 (lines 541–544): `cleanCharSeqVertexCliqueEquiv`,
    `cleanCharListVertexCliqueEquiv`, `cleanCharSeqEquiv`, `cleanCharListEquiv`.
  - Theorem 2 (lines 734–740):
    `factorSeries_cleanFactorCandidates_vertexCliqueIncidence_eq_none`,
    `seriesTerminates_cleanFactorCandidates_vertexCliqueIncidence`.
  - Corollary 1 (lines 745–752):
    `factorSeries_cleanFactorCandidates_eq_none_of_card_lt`,
    `seriesTerminates_cleanFactorCandidates`.

## Formalization notes

- `Corollary 1` (lines 750–752 and footnote 6 of `Multipartie.tex`): the statement
  itself is true and proved directly from `cleanCharSeqEquiv` and
  `length_le_card_sub_one_of_strictMono_nonSimpleFamilyInters` without auxiliary vertices, whereas
  the paper's proof sketch constructs an auxiliary graph `G'` whose maximal cliques do not match
  `H` for non-conformal Sperner families (for example, `crownBipartite 3` forces an extra maximal
  clique `{0, 1, 2}`; see `CrownParticularise.lean` and `Papers/arxiv-2103.04451/README.md`).
-/

public section

namespace Papers.arxiv_2103_04451

open SimpleGraph

universe u

section GeneralBijection

variable {W₀ : Type u} [Fintype W₀] (H : OrderedPartiteGraph W₀ 2)

/-- Step `k ≥ 2` of `factorSeries cleanFactorCandidates H` is `some` if and only if there exists
a strictly increasing `(k - 1)`-chain in `nonSimpleFamilyInters (baseFamily H)`. -/
theorem isSome_cleanFactorSeries_iff_nonempty_strictMono {k : ℕ} (hk : 2 ≤ k) :
    (factorSeries cleanFactorCandidates H k).isSome ↔
      Nonempty { O : Fin (k - 1) → Finset (PartZero H) //
        StrictMono O ∧ ∀ i, O i ∈ nonSimpleFamilyInters (baseFamily H) } := by
  obtain ⟨-, hHTar, -, hHSur, -⟩ := cleanFactor_invariants H k hk
  constructor
  · intro hs
    obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨x, hx⟩ := P.graph.part_nonempty ⟨k, Nat.lt_succ_self k⟩
    obtain ⟨hmem, hmono⟩ := (cleanHTar_iff H k).mp hHTar hP hx
    refine ⟨⟨fun i : Fin (k - 1) ↦ cleanCharO H P hP x (i.1 + 1), ?_, ?_⟩⟩
    · intro i j hij
      exact hmono (i.1 + 1) (j.1 + 1) (by omega) (by omega) (by omega)
    · intro i
      exact hmem (i.1 + 1) (by omega) (by omega)
  · rintro ⟨⟨O, hmono, hmem⟩⟩
    obtain ⟨P, hP, -, -, -⟩ := (cleanHSur_iff H k).mp hHSur O hmono hmem
    exact Option.isSome_iff_exists.mpr ⟨P, hP⟩

/-- For any `k ≥ 2` and `factorSeries cleanFactorCandidates H k = some P`, the characterising
sequence map `x ↦ (O₁(x), ..., O_{k-1}(x))` is a bijection from `V_k` to strictly increasing
`(k - 1)`-chains in `nonSimpleFamilyInters (baseFamily H)`. -/
noncomputable def cleanCharSeqEquiv {k : ℕ} (hk : 2 ≤ k) {P : PartiteGraphAt (k + 1)}
    (hP : factorSeries cleanFactorCandidates H k = some P) :
    { x : P.Vertex // x ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩ } ≃
      { O : Fin (k - 1) → Finset (PartZero H) //
        StrictMono O ∧ ∀ i, O i ∈ nonSimpleFamilyInters (baseFamily H) } where
  toFun x :=
    have htar := (cleanHTar_iff H k).mp (cleanFactor_invariants H k hk).2.1 hP x.2
    ⟨fun i : Fin (k - 1) ↦ cleanCharO H P hP x.1 (i.1 + 1),
      fun _ _ hij ↦ htar.2 _ _ (by omega) (by omega) (by omega),
      fun i ↦ htar.1 (i.1 + 1) (by omega) (by omega)⟩
  invFun O :=
    have hex : ∃ y : P.Vertex, y ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩ ∧
        ∀ i : Fin (k - 1), cleanCharO H P hP y (i.1 + 1) = O.1 i := by
      obtain ⟨P', hP', y, hy, hchar⟩ :=
        (cleanHSur_iff H k).mp (cleanFactor_invariants H k hk).2.2.2.1 O.1 O.2.1 O.2.2
      cases factorSeries_prev_unique hP' hP
      exact ⟨y, hy, hchar⟩
    ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
  left_inv x := by
    have hex : ∃ y : P.Vertex, y ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩ ∧
        ∀ i : Fin (k - 1), cleanCharO H P hP y (i.1 + 1) = cleanCharO H P hP x.1 (i.1 + 1) := by
      obtain ⟨P', hP', y, hy, hchar⟩ :=
        (cleanHSur_iff H k).mp (cleanFactor_invariants H k hk).2.2.2.1
          (fun i : Fin (k - 1) ↦ cleanCharO H P hP x.1 (i.1 + 1))
          (fun _ _ hij ↦
            ((cleanHTar_iff H k).mp (cleanFactor_invariants H k hk).2.1 hP x.2).2 _ _
              (by omega) (by omega) (by omega))
          (fun i ↦
            ((cleanHTar_iff H k).mp (cleanFactor_invariants H k hk).2.1 hP x.2).1
              (i.1 + 1) (by omega) (by omega))
      cases factorSeries_prev_unique hP' hP
      exact ⟨y, hy, hchar⟩
    apply Subtype.ext
    refine (cleanHInj_iff H k).mp (cleanFactor_invariants H k hk).2.2.1 hP
      (Classical.choose_spec hex).1 x.2 ?_
    simp only [cleanCharSeq_def]
    congr 1
    funext i
    exact (Classical.choose_spec hex).2 i
  right_inv O := by
    apply Subtype.ext
    funext i
    have hex : ∃ y : P.Vertex, y ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩ ∧
        ∀ j : Fin (k - 1), cleanCharO H P hP y (j.1 + 1) = O.1 j := by
      obtain ⟨P', hP', y, hy, hchar⟩ :=
        (cleanHSur_iff H k).mp (cleanFactor_invariants H k hk).2.2.2.1 O.1 O.2.1 O.2.2
      cases factorSeries_prev_unique hP' hP
      exact ⟨y, hy, hchar⟩
    exact (Classical.choose_spec hex).2 i

@[simp] theorem cleanCharSeqEquiv_apply_val {k : ℕ} (hk : 2 ≤ k) {P : PartiteGraphAt (k + 1)}
    (hP : factorSeries cleanFactorCandidates H k = some P)
    (x : { x : P.Vertex // x ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩ }) (i : Fin (k - 1)) :
    (cleanCharSeqEquiv H hk hP x).1 i = cleanCharO H P hP x.1 (i.1 + 1) := by rfl

private def finChainListEquiv {α : Type*} {n : ℕ} (S : Set (Finset α)) :
    { O : Fin n → Finset α // StrictMono O ∧ ∀ i, O i ∈ S } ≃
      { L : List (Finset α) // L.length = n ∧ L.IsChain (· ⊂ ·) ∧ ∀ A ∈ L, A ∈ S } where
  toFun O :=
    ⟨List.ofFn O.1, List.length_ofFn,
      List.isChain_iff_pairwise.mpr (List.pairwise_ofFn.mpr fun _ _ hij ↦ O.2.1 hij),
      fun _ hA ↦ let ⟨i, hi⟩ := List.mem_ofFn.mp hA; hi ▸ O.2.2 i⟩
  invFun L :=
    ⟨fun i : Fin n ↦ L.1[i.1]'(by omega),
      fun _ _ hij ↦ (List.isChain_iff_pairwise.mp L.2.2.1).rel_get_of_lt hij,
      fun i ↦ L.2.2.2 _ (List.getElem_mem _)⟩
  left_inv O := Subtype.ext (funext fun i ↦ by simp)
  right_inv L := Subtype.ext (List.ext_getElem (by simp [L.2.1]) fun i h1 h2 ↦ by simp)

/-- List-chain formulation of `cleanCharSeqEquiv`: `x ↦ cleanCharSeq H P hP k x` is a bijection
from `V_k` to strict `(· ⊂ ·)`-lists of length `k - 1` in
`nonSimpleFamilyInters (baseFamily H)`. -/
noncomputable def cleanCharListEquiv {k : ℕ} (hk : 2 ≤ k) {P : PartiteGraphAt (k + 1)}
    (hP : factorSeries cleanFactorCandidates H k = some P) :
    { x : P.Vertex // x ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩ } ≃
      { L : List (Finset (PartZero H)) //
        L.length = k - 1 ∧ L.IsChain (· ⊂ ·) ∧
          ∀ O ∈ L, O ∈ nonSimpleFamilyInters (baseFamily H) } :=
  (cleanCharSeqEquiv H hk hP).trans (finChainListEquiv _)

@[simp] theorem cleanCharListEquiv_apply_val {k : ℕ} (hk : 2 ≤ k) {P : PartiteGraphAt (k + 1)}
    (hP : factorSeries cleanFactorCandidates H k = some P)
    (x : { x : P.Vertex // x ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩ }) :
    (cleanCharListEquiv H hk hP x).1 = cleanCharSeq H P hP k x.1 := by rfl

end GeneralBijection

section GraphBijectionAndTermination

variable {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V)

/-- Theorem 1 (existence characterization): step `k ≥ 2` of the clean-factor
series of `G` is `some` if and only if `nonSimpleCliqueInters G` contains a strictly increasing
`(k - 1)`-chain. -/
theorem isSome_cleanFactorSeries_vertexCliqueIncidence_iff {k : ℕ} (hk : 2 ≤ k) :
    (factorSeries cleanFactorCandidates (vertexCliqueIncidence G) k).isSome ↔
      Nonempty { O : Fin (k - 1) → Finset V //
        StrictMono O ∧ ∀ i, O i ∈ nonSimpleCliqueInters G } :=
  (isSome_cleanFactorSeries_iff_nonempty_strictMono (vertexCliqueIncidence G) hk).trans
    (Equiv.nonempty_congr (strictMonoNonSimpleVertexCliqueEquiv G (k - 1)))

/-- Theorem 1 (Bijection theorem, tuple form): for any `k ≥ 2` and
`factorSeries cleanFactorCandidates (vertexCliqueIncidence G) k = some P`, `V_k` is in canonical
bijection with the strictly increasing `(k - 1)`-chains of non-simple maximal-clique
intersections of `G`. -/
noncomputable def cleanCharSeqVertexCliqueEquiv {k : ℕ} (hk : 2 ≤ k)
    {P : PartiteGraphAt (k + 1)}
    (hP : factorSeries cleanFactorCandidates (vertexCliqueIncidence G) k = some P) :
    { x : P.Vertex // x ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩ } ≃
      { O : Fin (k - 1) → Finset V // StrictMono O ∧ ∀ i, O i ∈ nonSimpleCliqueInters G } :=
  (cleanCharSeqEquiv (vertexCliqueIncidence G) hk hP).trans
    (strictMonoNonSimpleVertexCliqueEquiv G (k - 1))

@[simp] theorem cleanCharSeqVertexCliqueEquiv_apply_val {k : ℕ} (hk : 2 ≤ k)
    {P : PartiteGraphAt (k + 1)}
    (hP : factorSeries cleanFactorCandidates (vertexCliqueIncidence G) k = some P)
    (x : { x : P.Vertex // x ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩ }) (i : Fin (k - 1)) :
    (cleanCharSeqVertexCliqueEquiv G hk hP x).1 i =
      (cleanCharO (vertexCliqueIncidence G) P hP x.1 (i.1 + 1)).map
        (partZeroVertexCliqueEquiv G).toEmbedding := by rfl

/-- Theorem 1 (Bijection theorem, list form): for any `k ≥ 2` and
`factorSeries cleanFactorCandidates (vertexCliqueIncidence G) k = some P`, `V_k` is in canonical
bijection with strict `(· ⊂ ·)`-chains of length `k - 1` in `nonSimpleCliqueInters G`. -/
noncomputable def cleanCharListVertexCliqueEquiv {k : ℕ} (hk : 2 ≤ k)
    {P : PartiteGraphAt (k + 1)}
    (hP : factorSeries cleanFactorCandidates (vertexCliqueIncidence G) k = some P) :
    { x : P.Vertex // x ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩ } ≃
      { L : List (Finset V) //
        L.length = k - 1 ∧ L.IsChain (· ⊂ ·) ∧ ∀ O ∈ L, O ∈ nonSimpleCliqueInters G } :=
  (cleanCharSeqVertexCliqueEquiv G hk hP).trans (finChainListEquiv _)

@[simp] theorem cleanCharListVertexCliqueEquiv_apply_val {k : ℕ} (hk : 2 ≤ k)
    {P : PartiteGraphAt (k + 1)}
    (hP : factorSeries cleanFactorCandidates (vertexCliqueIncidence G) k = some P)
    (x : { x : P.Vertex // x ∈ P.graph.part ⟨k, Nat.lt_succ_self k⟩ }) :
    (cleanCharListVertexCliqueEquiv G hk hP x).1 =
      (cleanCharSeq (vertexCliqueIncidence G) P hP k x.1).map
        (Finset.map (partZeroVertexCliqueEquiv G).toEmbedding) := by
  simp only [cleanCharListVertexCliqueEquiv, finChainListEquiv, cleanCharSeq_def,
    Equiv.trans_apply, List.map_ofFn]
  exact List.ofFn_inj.mpr (funext fun i ↦ cleanCharSeqVertexCliqueEquiv_apply_val G hk hP x i)

/-- Level-index bound in Theorem 2: for a graph `G` on `n = Fintype.card V`
vertices, `factorSeries cleanFactorCandidates (vertexCliqueIncidence G) k = none` for every
`k > n` (so the terminal multipartite graph has upper level index at most `n`). -/
theorem factorSeries_cleanFactorCandidates_vertexCliqueIncidence_eq_none {k : ℕ}
    (hk : Fintype.card V < k) :
    factorSeries cleanFactorCandidates (vertexCliqueIncidence G) k = none := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hk2 : 2 ≤ k := by omega
  by_contra hne
  have hs : (factorSeries cleanFactorCandidates (vertexCliqueIncidence G) k).isSome :=
    Option.isSome_iff_ne_none.mpr hne
  obtain ⟨⟨O, hmono, hmem⟩⟩ :=
    (isSome_cleanFactorSeries_vertexCliqueIncidence_iff G hk2).mp hs
  have hlen := length_le_card_sub_one_of_strictMono_nonSimpleFamilyInters hmono
    fun i ↦ nonSimpleCliqueInters_def G ▸ hmem i
  omega

/-- Theorem 2 (Termination theorem): for any finite nonempty graph `G`, the
clean-factor series generated by `G` terminates. -/
theorem seriesTerminates_cleanFactorCandidates_vertexCliqueIncidence :
    SeriesTerminates cleanFactorCandidates (vertexCliqueIncidence G) := by
  refine ⟨max 1 (Fintype.card V), le_max_left 1 _, ?_⟩
  exact factorSeries_cleanFactorCandidates_vertexCliqueIncidence_eq_none G
    (Nat.lt_succ_of_le (le_max_right 1 _))

end GraphBijectionAndTermination

section BipartiteTermination

/-- Level-index bound in Corollary 1: for any finite ordered `2`-partite graph
`H`, `factorSeries cleanFactorCandidates H k = none` whenever `Fintype.card (PartZero H) < k`. -/
theorem factorSeries_cleanFactorCandidates_eq_none_of_card_lt {W₀ : Type u} [Fintype W₀]
    (H : OrderedPartiteGraph W₀ 2) {k : ℕ} (hk : Fintype.card (PartZero H) < k) :
    factorSeries cleanFactorCandidates H k = none := by
  have hpos : 0 < Fintype.card (PartZero H) := Fintype.card_pos
  have hk2 : 2 ≤ k := by omega
  by_contra hne
  have hs : (factorSeries cleanFactorCandidates H k).isSome :=
    Option.isSome_iff_ne_none.mpr hne
  obtain ⟨⟨O, hmono, hmem⟩⟩ :=
    (isSome_cleanFactorSeries_iff_nonempty_strictMono H hk2).mp hs
  have hlen := length_le_card_sub_one_of_strictMono_nonSimpleFamilyInters hmono hmem
  omega

/-- Corollary 1: for any finite ordered `2`-partite graph `H`, iteratively
applying the clean-factor operator starting from `H` terminates. -/
theorem seriesTerminates_cleanFactorCandidates {W₀ : Type u} [Fintype W₀]
    (H : OrderedPartiteGraph W₀ 2) :
    SeriesTerminates cleanFactorCandidates H := by
  refine ⟨max 1 (Fintype.card (PartZero H)), le_max_left 1 _, ?_⟩
  exact factorSeries_cleanFactorCandidates_eq_none_of_card_lt H
    (Nat.lt_succ_of_le (le_max_right 1 _))

end BipartiteTermination

end Papers.arxiv_2103_04451

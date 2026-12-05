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

public import Papers.arxiv_2103_04451.SeriesLifting

/-!
# Clean-Factor Level Structure, Characterising Sequences, and Lemma 2

Develops pulled-back base neighbourhoods `cleanNbr0`/`cleanNbr1`, characterising sequences
`cleanCharO`/`cleanCharSeq`, target sets `cleanWSet`, Lemma 2, and Remark 3.

## Main declarations

- `cleanNbr0`, `cleanNbr1`, `cleanCharO`, `cleanCharSeq`, `cleanWSet`.
- `cleanNbr1_eq_containing_cleanNbr0_of_mem_part_two`, `isSome_cleanFactorSeries_two_iff`,
  `levels012Equiv`, `cleanNbr0_eq_iInter`, `cleanNbr1_eq_iInter`,
  `cleanNbr0_mem_familyClosure_of_mem_part`, `cleanNbr1_mem_containingFamily_of_mem_part`,
  `cleanCharO_mem_familyClosure`, `containing_cleanCharO_pred_eq_cleanNbr1`.

## Source correspondence

- `Multipartie.tex` (`arXiv:2103.04451v1`):
  Lemma 2 (lines 478–492), Definition 10 (lines 505–514),
  Remark 3 (lines 519–526), and the target set `W_j(x)` (line 555).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_04451

open SimpleGraph

universe u

section CharSequences

/-! ### 3. Neighbourhood pullbacks, characterising sequences, and `W_j(x)` sets -/

section
variable {W₀ : Type u} [Fintype W₀] (H : OrderedPartiteGraph W₀ 2)

/-- The level-`0` neighbours of `x` in `P` pulled back along `cleanSeriesEmbedBase` to `PartZero H`.
-/
noncomputable def cleanNbr0 {k : ℕ} (P : PartiteGraphAt (k + 1))
    (hP : factorSeries cleanFactorCandidates H k = some P) (x : P.Vertex) :
    Finset (PartZero H) := by
  classical exact Finset.univ.filter fun u : PartZero H ↦
    cleanSeriesEmbedBase H hP u.1 ∈ P.graph.levelNbrFinset ⟨0, Nat.succ_pos k⟩ x

theorem cleanNbr0_def {k : ℕ} (P : PartiteGraphAt (k + 1))
    (hP : factorSeries cleanFactorCandidates H k = some P) (x : P.Vertex) [DecidablePred
      fun u : PartZero H ↦
        cleanSeriesEmbedBase H hP u.1 ∈ P.graph.levelNbrFinset ⟨0, Nat.succ_pos k⟩ x] :
    cleanNbr0 H P hP x = Finset.univ.filter fun u : PartZero H ↦
      cleanSeriesEmbedBase H hP u.1 ∈ P.graph.levelNbrFinset ⟨0, Nat.succ_pos k⟩ x := by
  classical rw [cleanNbr0]; ext u; simp

@[simp, grind =] theorem mem_cleanNbr0 {H : OrderedPartiteGraph W₀ 2} {k : ℕ}
    {P : PartiteGraphAt (k + 1)} {hP : factorSeries cleanFactorCandidates H k = some P}
    {x : P.Vertex} {u : PartZero H} :
    u ∈ cleanNbr0 H P hP x ↔ P.graph.graph.Adj x (cleanSeriesEmbedBase H hP u.1) := by
  classical rw [cleanNbr0_def, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, OrderedPartiteGraph.mem_levelNbrFinset]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (cleanSeriesEmbedBase_mem_part_zero_iff H hP u.1).mpr u.2⟩⟩

theorem cleanNbr0_map_embedBase {k : ℕ} (P : PartiteGraphAt (k + 1))
    (hP : factorSeries cleanFactorCandidates H k = some P) (x : P.Vertex) :
    (cleanNbr0 H P hP x).map ((⟨Subtype.val, Subtype.val_injective⟩ : PartZero H ↪ W₀).trans
        (cleanSeriesEmbedBase H hP)) = P.graph.levelNbrFinset ⟨0, Nat.succ_pos k⟩ x := by
  ext w; simp only [Finset.mem_map, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
    mem_cleanNbr0, OrderedPartiteGraph.mem_levelNbrFinset]
  exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ ⟨hu, (cleanSeriesEmbedBase_mem_part_zero_iff H hP u.1).mpr u.2⟩,
    fun ⟨ha, hp⟩ ↦ by
      obtain ⟨u, h⟩ := exists_cleanSeriesEmbedBase_of_mem_part_zero H hP hp; exact ⟨u, h ▸ ha, h⟩⟩

theorem card_cleanNbr0 {k : ℕ} (P : PartiteGraphAt (k + 1))
    (hP : factorSeries cleanFactorCandidates H k = some P) (x : P.Vertex) :
    (cleanNbr0 H P hP x).card = (P.graph.levelNbrFinset ⟨0, Nat.succ_pos k⟩ x).card := by
  rw [← cleanNbr0_map_embedBase H P hP x, Finset.card_map]

@[simp] theorem cleanNbr0_embedBase_one {k : ℕ} (P : PartiteGraphAt (k + 1))
    (hP : factorSeries cleanFactorCandidates H k = some P) (y : PartOne H) :
    cleanNbr0 H P hP (cleanSeriesEmbedBase H hP y.1) = baseFamily H y := by ext u; simp

/-- The level-`1` neighbours of `x` in `P` pulled back along `cleanSeriesEmbedBase` to `PartOne H`.
-/
noncomputable def cleanNbr1 {k : ℕ} (P : PartiteGraphAt (k + 1))
    (hP : factorSeries cleanFactorCandidates H k = some P) (x : P.Vertex) :
    Finset (PartOne H) := by
  classical
  have h1 : 1 < k + 1 := Nat.succ_lt_succ (one_le_of_factorSeries_eq_some hP)
  exact Finset.univ.filter fun y : PartOne H ↦
    cleanSeriesEmbedBase H hP y.1 ∈ P.graph.levelNbrFinset ⟨1, h1⟩ x

theorem cleanNbr1_def {k : ℕ} (P : PartiteGraphAt (k + 1))
    (hP : factorSeries cleanFactorCandidates H k = some P) (x : P.Vertex) {h1 : 1 < k + 1}
    [DecidablePred fun y : PartOne H ↦
      cleanSeriesEmbedBase H hP y.1 ∈ P.graph.levelNbrFinset ⟨1, h1⟩ x] :
    cleanNbr1 H P hP x = Finset.univ.filter fun y : PartOne H ↦
      cleanSeriesEmbedBase H hP y.1 ∈ P.graph.levelNbrFinset ⟨1, h1⟩ x := by
  classical rw [cleanNbr1]; ext y; simp

@[simp, grind =] theorem mem_cleanNbr1 {H : OrderedPartiteGraph W₀ 2} {k : ℕ}
    {P : PartiteGraphAt (k + 1)} {hP : factorSeries cleanFactorCandidates H k = some P}
    {x : P.Vertex} {y : PartOne H} :
    y ∈ cleanNbr1 H P hP x ↔ P.graph.graph.Adj x (cleanSeriesEmbedBase H hP y.1) := by
  classical
  have h1 : 1 < k + 1 := Nat.succ_lt_succ (one_le_of_factorSeries_eq_some hP)
  rw [cleanNbr1_def H P hP x (h1 := h1), Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, OrderedPartiteGraph.mem_levelNbrFinset]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (cleanSeriesEmbedBase_mem_part_one_iff H hP y.1).mpr y.2⟩⟩

theorem cleanNbr1_map_embedBase {k : ℕ} (P : PartiteGraphAt (k + 1))
    (hP : factorSeries cleanFactorCandidates H k = some P) {h1 : 1 < k + 1} (x : P.Vertex) :
    (cleanNbr1 H P hP x).map ((⟨Subtype.val, Subtype.val_injective⟩ : PartOne H ↪ W₀).trans
        (cleanSeriesEmbedBase H hP)) = P.graph.levelNbrFinset ⟨1, h1⟩ x := by
  ext w; simp only [Finset.mem_map, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
    mem_cleanNbr1, OrderedPartiteGraph.mem_levelNbrFinset]
  exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ ⟨hy, (cleanSeriesEmbedBase_mem_part_one_iff H hP y.1).mpr y.2⟩,
    fun ⟨ha, hp⟩ ↦ by
      obtain ⟨y, h⟩ := exists_cleanSeriesEmbedBase_of_mem_part_one H hP hp; exact ⟨y, h ▸ ha, h⟩⟩

theorem card_cleanNbr1 {k : ℕ} (P : PartiteGraphAt (k + 1))
    (hP : factorSeries cleanFactorCandidates H k = some P) {h1 : 1 < k + 1} (x : P.Vertex) :
    (cleanNbr1 H P hP x).card = (P.graph.levelNbrFinset ⟨1, h1⟩ x).card := by
  rw [← cleanNbr1_map_embedBase H P hP (h1 := h1) x, Finset.card_map]

/-- The `j`-th characterising subset `O_j(x) ⊆ PartZero H` associated to `x : P.Vertex`
(Definition 10), defined constructively without choice. -/
noncomputable def cleanCharO {k : ℕ} (P : PartiteGraphAt (k + 1))
    (hP : factorSeries cleanFactorCandidates H k = some P) (x : P.Vertex) (j : ℕ) :
    Finset (PartZero H) :=
  if j = 1 then cleanNbr0 H P hP x else if hj : 2 ≤ j ∧ j < k + 1 then
    finsetInter (baseFamily H)
      (finsetInter (cleanNbr1 H P hP) (P.graph.levelNbrFinset ⟨j, hj.2⟩ x)) else ∅

theorem cleanCharO_def {k : ℕ} (P : PartiteGraphAt (k + 1))
    (hP : factorSeries cleanFactorCandidates H k = some P) (x : P.Vertex) (j : ℕ) :
    cleanCharO H P hP x j =
      if j = 1 then cleanNbr0 H P hP x else if hj : 2 ≤ j ∧ j < k + 1 then
        finsetInter (baseFamily H)
          (finsetInter (cleanNbr1 H P hP) (P.graph.levelNbrFinset ⟨j, hj.2⟩ x)) else ∅ := rfl

@[simp] theorem cleanCharO_one {k : ℕ} (P : PartiteGraphAt (k + 1))
    (hP : factorSeries cleanFactorCandidates H k = some P) (x : P.Vertex) :
    cleanCharO H P hP x 1 = cleanNbr0 H P hP x := by simp [cleanCharO_def]

@[simp] theorem cleanCharO_zero {k : ℕ} (P : PartiteGraphAt (k + 1))
    (hP : factorSeries cleanFactorCandidates H k = some P) (x : P.Vertex) :
    cleanCharO H P hP x 0 = ∅ := by simp [cleanCharO_def]

theorem cleanCharO_of_two_le {k : ℕ} (P : PartiteGraphAt (k + 1))
    (hP : factorSeries cleanFactorCandidates H k = some P) (x : P.Vertex) {j : ℕ}
    (hj2 : 2 ≤ j) (hjk : j < k + 1) : cleanCharO H P hP x j =
      finsetInter (baseFamily H)
        (finsetInter (cleanNbr1 H P hP) (P.graph.levelNbrFinset ⟨j, hjk⟩ x)) := by
  have hj1 : j ≠ 1 := by omega
  simp [cleanCharO_def, hj1, hj2, hjk]

theorem cleanCharO_of_ge {k : ℕ} (P : PartiteGraphAt (k + 1))
    (hP : factorSeries cleanFactorCandidates H k = some P) (x : P.Vertex) {j : ℕ}
    (hjk : k + 1 ≤ j) : cleanCharO H P hP x j = ∅ := by
  have hk1 : 1 ≤ k := one_le_of_factorSeries_eq_some hP
  dsimp [cleanCharO]; split_ifs <;> first | rfl | omega

/-- The characterising sequence `S(x) = [O_1(x), ..., O_{m-1}(x)]` of length `m - 1` associated
to a vertex `x` at level `m`. -/
noncomputable def cleanCharSeq {k : ℕ} (P : PartiteGraphAt (k + 1))
    (hP : factorSeries cleanFactorCandidates H k = some P) (m : ℕ) (x : P.Vertex) :
    List (Finset (PartZero H)) := List.ofFn fun i : Fin (m - 1) ↦ cleanCharO H P hP x (i.1 + 1)

theorem cleanCharSeq_def {k : ℕ} (P : PartiteGraphAt (k + 1))
    (hP : factorSeries cleanFactorCandidates H k = some P) (m : ℕ) (x : P.Vertex) :
    cleanCharSeq H P hP m x = List.ofFn fun i : Fin (m - 1) ↦ cleanCharO H P hP x (i.1 + 1) := rfl

@[simp] theorem length_cleanCharSeq {k : ℕ} (P : PartiteGraphAt (k + 1))
    (hP : factorSeries cleanFactorCandidates H k = some P) (m : ℕ) (x : P.Vertex) :
    (cleanCharSeq H P hP m x).length = m - 1 := by simp [cleanCharSeq_def]

theorem getElem_cleanCharSeq {k : ℕ} (P : PartiteGraphAt (k + 1))
    (hP : factorSeries cleanFactorCandidates H k = some P) (m : ℕ) (x : P.Vertex)
    {i : ℕ} (hi : i < (cleanCharSeq H P hP m x).length) :
    (cleanCharSeq H P hP m x)[i] = cleanCharO H P hP x (i + 1) := by simp [cleanCharSeq_def]

theorem mem_cleanCharSeq_iff {k : ℕ} (P : PartiteGraphAt (k + 1))
    (hP : factorSeries cleanFactorCandidates H k = some P) (m : ℕ) (x : P.Vertex)
    {O : Finset (PartZero H)} :
    O ∈ cleanCharSeq H P hP m x ↔ ∃ i : Fin (m - 1), cleanCharO H P hP x (i.1 + 1) = O := by
  simp [cleanCharSeq_def]

theorem isChain_cleanCharSeq_iff_strictMono {k : ℕ} (P : PartiteGraphAt (k + 1))
    (hP : factorSeries cleanFactorCandidates H k = some P) (m : ℕ) (x : P.Vertex) :
    (cleanCharSeq H P hP m x).IsChain (· ⊂ ·) ↔
      StrictMono fun i : Fin (m - 1) ↦ cleanCharO H P hP x (i.1 + 1) := by
  rw [cleanCharSeq_def, List.isChain_iff_pairwise, List.pairwise_ofFn]
  exact ⟨fun h _ _ hij ↦ h hij, fun h _ _ hij ↦ h hij⟩

section StepInvariance

@[simp] theorem cleanNbr0_cleanSeriesLift {m k : ℕ} {P : PartiteGraphAt (m + 1)}
    {Q : PartiteGraphAt (k + 1)} (hmk : m ≤ k)
    (hP : factorSeries cleanFactorCandidates H m = some P)
    (hQ : factorSeries cleanFactorCandidates H k = some Q) (x : P.Vertex) :
    cleanNbr0 H Q hQ (cleanSeriesLift H hmk hP hQ x) = cleanNbr0 H P hP x := by
  ext u; rw [mem_cleanNbr0, mem_cleanNbr0, ← cleanSeriesLift_comp_embedBase H hmk hP hQ u.1,
    cleanSeriesLift_adj_iff]

@[simp] theorem cleanNbr1_cleanSeriesLift {m k : ℕ} {P : PartiteGraphAt (m + 1)}
    {Q : PartiteGraphAt (k + 1)} (hmk : m ≤ k)
    (hP : factorSeries cleanFactorCandidates H m = some P)
    (hQ : factorSeries cleanFactorCandidates H k = some Q) (x : P.Vertex) :
    cleanNbr1 H Q hQ (cleanSeriesLift H hmk hP hQ x) = cleanNbr1 H P hP x := by
  ext y; rw [mem_cleanNbr1, mem_cleanNbr1, ← cleanSeriesLift_comp_embedBase H hmk hP hQ y.1,
    cleanSeriesLift_adj_iff]

theorem cleanCharO_cleanSeriesLift {m k : ℕ} {P : PartiteGraphAt (m + 1)}
    {Q : PartiteGraphAt (k + 1)} (hmk : m ≤ k)
    (hP : factorSeries cleanFactorCandidates H m = some P)
    (hQ : factorSeries cleanFactorCandidates H k = some Q) (x : P.Vertex) {j : ℕ}
    (hj : j < m + 1) :
    cleanCharO H Q hQ (cleanSeriesLift H hmk hP hQ x) j = cleanCharO H P hP x j := by
  rcases Nat.lt_trichotomy j 1 with hj0 | rfl | hj2
  · obtain rfl : j = 0 := by omega
    simp
  · simp
  · rw [cleanCharO_of_two_le H Q hQ _ hj2 (by omega), cleanCharO_of_two_le H P hP x hj2 hj]
    congr 1; rw [cleanSeriesLift_map_levelNbrFinset H hmk hP hQ hj x]; ext y
    simp only [mem_finsetInter, Finset.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    exact forall₂_congr fun z _ ↦ by rw [cleanNbr1_cleanSeriesLift]

theorem cleanCharSeq_cleanSeriesLift {m k : ℕ} {P : PartiteGraphAt (m + 1)}
    {Q : PartiteGraphAt (k + 1)} (hmk : m ≤ k)
    (hP : factorSeries cleanFactorCandidates H m = some P)
    (hQ : factorSeries cleanFactorCandidates H k = some Q) {n : ℕ} (hn : n ≤ m + 1)
    (x : P.Vertex) :
    cleanCharSeq H Q hQ n (cleanSeriesLift H hmk hP hQ x) = cleanCharSeq H P hP n x := by
  simp only [cleanCharSeq_def]; congr 1; funext i
  exact cleanCharO_cleanSeriesLift H hmk hP hQ x (by omega)

end StepInvariance

/-- The candidate set `W_j(x)` of vertices at level `j` sharing the `(1 .. j - 2)` prefix of `S(x)`
and satisfying `O_{j-1}(x) ⊆ O_{j-1}(y) ⊆ O_j(x)`. -/
def cleanWSet {k : ℕ} (P : PartiteGraphAt (k + 1))
    (hP : factorSeries cleanFactorCandidates H k = some P) (x : P.Vertex) (j : ℕ) :
    Set P.Vertex :=
  { y : P.Vertex | (∃ hj : j < k + 1, y ∈ P.graph.part ⟨j, hj⟩) ∧
    (∀ q, 1 ≤ q → q ≤ j - 2 → cleanCharO H P hP y q = cleanCharO H P hP x q) ∧
    cleanCharO H P hP x (j - 1) ⊆ cleanCharO H P hP y (j - 1) ∧
    cleanCharO H P hP y (j - 1) ⊆ cleanCharO H P hP x j }

theorem cleanWSet_def {k : ℕ} (P : PartiteGraphAt (k + 1))
    (hP : factorSeries cleanFactorCandidates H k = some P) (x : P.Vertex) (j : ℕ) :
    cleanWSet H P hP x j = { y : P.Vertex | (∃ hj : j < k + 1, y ∈ P.graph.part ⟨j, hj⟩) ∧
      (∀ q, 1 ≤ q → q ≤ j - 2 → cleanCharO H P hP y q = cleanCharO H P hP x q) ∧
      cleanCharO H P hP x (j - 1) ⊆ cleanCharO H P hP y (j - 1) ∧
      cleanCharO H P hP y (j - 1) ⊆ cleanCharO H P hP x j } := rfl

@[simp, grind =] theorem mem_cleanWSet_iff {H : OrderedPartiteGraph W₀ 2} {k : ℕ}
    {P : PartiteGraphAt (k + 1)} {hP : factorSeries cleanFactorCandidates H k = some P}
    {x y : P.Vertex} {j : ℕ} :
    y ∈ cleanWSet H P hP x j ↔ (∃ hj : j < k + 1, y ∈ P.graph.part ⟨j, hj⟩) ∧
      (∀ q, 1 ≤ q → q ≤ j - 2 → cleanCharO H P hP y q = cleanCharO H P hP x q) ∧
      cleanCharO H P hP x (j - 1) ⊆ cleanCharO H P hP y (j - 1) ∧
      cleanCharO H P hP y (j - 1) ⊆ cleanCharO H P hP x j := Iff.rfl

theorem mem_cleanWSet_iff_of_lt {H : OrderedPartiteGraph W₀ 2} {k : ℕ}
    {P : PartiteGraphAt (k + 1)} {hP : factorSeries cleanFactorCandidates H k = some P}
    {x y : P.Vertex} {j : ℕ} (hj : j < k + 1) :
    y ∈ cleanWSet H P hP x j ↔ y ∈ P.graph.part ⟨j, hj⟩ ∧
      (∀ q, 1 ≤ q → q ≤ j - 2 → cleanCharO H P hP y q = cleanCharO H P hP x q) ∧
      cleanCharO H P hP x (j - 1) ⊆ cleanCharO H P hP y (j - 1) ∧
      cleanCharO H P hP y (j - 1) ⊆ cleanCharO H P hP x j := by
  rw [mem_cleanWSet_iff]; exact and_congr_left' ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hj, h⟩⟩

theorem cleanWSet_two_iff {H : OrderedPartiteGraph W₀ 2} {k : ℕ}
    {P : PartiteGraphAt (k + 1)} {hP : factorSeries cleanFactorCandidates H k = some P}
    {x y : P.Vertex} (h2 : 2 < k + 1) :
    y ∈ cleanWSet H P hP x 2 ↔ y ∈ P.graph.part ⟨2, h2⟩ ∧
      cleanNbr0 H P hP x ⊆ cleanNbr0 H P hP y ∧ cleanNbr0 H P hP y ⊆ cleanCharO H P hP x 2 := by
  rw [mem_cleanWSet_iff_of_lt h2]; simp only [Nat.reduceSub, cleanCharO_one]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨_, h1, h2'⟩ ↦ ⟨h1, h2'⟩, fun ⟨h1, h2'⟩ ↦ ⟨fun q hq1 hq0 ↦ by omega, h1, h2'⟩⟩

theorem cleanWSet_cleanSeriesLift {m k : ℕ} {P : PartiteGraphAt (m + 1)}
    {Q : PartiteGraphAt (k + 1)} (hmk : m ≤ k)
    (hP : factorSeries cleanFactorCandidates H m = some P)
    (hQ : factorSeries cleanFactorCandidates H k = some Q) (x : P.Vertex) {j : ℕ}
    (hj : j < m + 1) : cleanWSet H Q hQ (cleanSeriesLift H hmk hP hQ x) j =
      cleanSeriesLift H hmk hP hQ '' cleanWSet H P hP x j := by
  have hch {z : P.Vertex} {q : ℕ} (hq : q < m + 1) :=
    cleanCharO_cleanSeriesLift H hmk hP hQ z hq
  ext w; rw [mem_cleanWSet_iff_of_lt (j := j) (by omega)]; constructor
  · rintro ⟨hwpart, hq, hsub1, hsub2⟩
    obtain ⟨y, hypart, rfl⟩ := exists_cleanSeriesLift_of_mem_part H hmk hP hQ hj hwpart
    refine ⟨y, (mem_cleanWSet_iff_of_lt hj).mpr ⟨hypart, ?_, ?_, ?_⟩, rfl⟩
    · intro q hq1 hq2; have h := hq q hq1 hq2; rwa [hch (by omega), hch (by omega)] at h
    · rwa [hch (by omega), hch (by omega)] at hsub1
    · rwa [hch (by omega), hch hj] at hsub2
  · rintro ⟨y, hy, rfl⟩; rw [mem_cleanWSet_iff_of_lt hj] at hy
    refine ⟨(cleanSeriesLift_mem_part_iff H hmk hP hQ hj y).mpr hy.1, ?_, ?_, ?_⟩
    · intro q hq1 hq2; rw [hch (by omega), hch (by omega)]; exact hy.2.1 q hq1 hq2
    · rw [hch (by omega), hch (by omega)]; exact hy.2.2.1
    · rw [hch (by omega), hch hj]; exact hy.2.2.2

end

end CharSequences

section LevelsAndRemarkV1

/-! ### 4. Lemma 2, closure membership by induction, and Remark 3 -/

variable {W₀ : Type u} [Fintype W₀] (H : OrderedPartiteGraph W₀ 2)

private lemma commonNbrFinset_partOne_eq_map {S₁ : Finset (PartOne H)} (hSne : S₁.Nonempty) :
    H.commonNbrFinset (S₁.map ⟨Subtype.val, Subtype.val_injective⟩) =
      (finsetInter (baseFamily H) S₁).map ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext w; simp only [OrderedPartiteGraph.mem_commonNbrFinset, Finset.mem_map,
    Function.Embedding.coeFn_mk, mem_finsetInter, mem_baseFamily]; constructor
  · intro hw; obtain ⟨y₀, hy₀⟩ := hSne
    have hw0 : w ∈ H.part 0 := by
      obtain ⟨j, hj⟩ := H.exists_mem_part w; fin_cases j
      exacts [hj, absurd (hw y₀.1 ⟨y₀, hy₀, rfl⟩) (H.not_adj_of_mem_part y₀.2 hj)]
    exact ⟨⟨w, hw0⟩, fun y hy ↦ hw y.1 ⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩ w' ⟨y, hy, rfl⟩; exact hu y hy

theorem exists_cleanCand_two_of_mem_nonSimpleFamilyInters {O : Finset (PartZero H)}
    (hO : O ∈ nonSimpleFamilyInters (baseFamily H)) :
    ∃ X : Finset W₀, X ∈ maximalCandidates (cleanFactorCandidates H) ∧
      (∀ u : PartZero H, u.1 ∈ X ↔ u ∈ O) ∧
      (∀ y : PartOne H, y.1 ∈ X ↔ y ∈ containing (baseFamily H) O) := by
  classical
  obtain ⟨hOcl, hOcard, hKcard⟩ := mem_nonSimpleFamilyInters_iff.mp hO
  let S₁ := containing (baseFamily H) O
  let S := S₁.map ⟨Subtype.val, Subtype.val_injective⟩
  let O₀ := O.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS₁ne : S₁.Nonempty := Finset.card_pos.mp
    (by change 0 < (containing (baseFamily H) O).card; omega)
  have hSsub : (S : Set W₀) ⊆ H.part 1 := fun _ hw ↦
    let ⟨y, _, h⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hw); h ▸ y.2
  have hcom : H.commonNbrFinset S = O₀ := by
    rw [commonNbrFinset_partOne_eq_map H hS₁ne, finsetInter_containing_eq hOcl]
  have hdisj : Disjoint (H.part 0) (H.part 1) := H.part_disjoint (by decide)
  have hXmax : S ∪ O₀ ∈ maximalCandidates (cleanFactorCandidates H) := by
    rw [mem_maximalCandidates_iff]; refine ⟨?_, fun Y hY hXY ↦ ?_⟩
    · rw [mem_cleanFactorCandidates_two_iff, mem_weakFactorCandidates_iff (by omega)]
      exact ⟨S, hSsub, by simpa [S] using hKcard, by rw [hcom]; simpa [O₀] using hOcard,
        by rw [hcom, Finset.coe_union]⟩
    obtain ⟨S', hS'sub, hS'card, _, hYeq⟩ := (mem_weakFactorCandidates_iff (by omega)).mp
      (mem_cleanFactorCandidates_two_iff.mp hY)
    have hSsub_S' : S ⊆ S' := fun w hwS ↦ by
      have hwY : w ∈ (Y : Set W₀) := hXY (Finset.mem_union_left _ hwS); rw [hYeq] at hwY
      refine hwY.elim id fun hwcom ↦ ?_; obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hwS
      obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < S'.card)
      rw [Finset.mem_coe, OrderedPartiteGraph.mem_commonNbrFinset] at hwcom
      exact absurd (hwcom s hs) (H.not_adj_of_mem_part (hS'sub hs) y.2)
    have hOsub_com : O₀ ⊆ H.commonNbrFinset S' := fun w hwO ↦ by
      have hwY : w ∈ (Y : Set W₀) := hXY (Finset.mem_union_right _ hwO); rw [hYeq] at hwY
      refine hwY.elim (fun hwS' ↦ ?_) id; obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hwO
      exact absurd u.2 (Set.disjoint_right.mp hdisj (hS'sub hwS'))
    have hS'sub_S : S' ⊆ S := fun w hw' ↦ Finset.mem_map.mpr ⟨⟨w, hS'sub hw'⟩,
      mem_containing_iff.mpr fun u hu ↦ mem_baseFamily.mpr <| by
        have hc := hOsub_com (Finset.mem_map.mpr ⟨u, hu, rfl⟩)
        rw [OrderedPartiteGraph.mem_commonNbrFinset] at hc; exact hc w hw', rfl⟩
    rw [← Finset.coe_subset, hYeq, ← Finset.coe_union]
    exact Finset.coe_subset.mpr (Finset.union_subset (hS'sub_S.trans Finset.subset_union_left)
      (((H.commonNbrFinset_anti hSsub_S').trans hcom.subset).trans Finset.subset_union_right))
  refine ⟨S ∪ O₀, hXmax, fun u ↦ ?_, fun y ↦ ?_⟩
  · simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk, S, O₀]
    exact ⟨fun | .inl ⟨y, _, hyu⟩ => absurd (hyu ▸ y.2) (Set.disjoint_left.mp hdisj u.2)
               | .inr ⟨u', hu', huu'⟩ => Subtype.ext huu' ▸ hu', fun hu ↦ .inr ⟨u, hu, rfl⟩⟩
  · simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk, S, S₁, O₀]
    exact ⟨fun | .inl ⟨y', hy', hyy'⟩ => Subtype.ext hyy' ▸ hy'
               | .inr ⟨u, _, huy⟩ => absurd y.2 (Set.disjoint_left.mp hdisj (huy ▸ u.2)),
      fun hy ↦ .inl ⟨y, hy, rfl⟩⟩

private lemma cleanNbr_part_two_data {P₂ : PartiteGraphAt 3}
    (hP₂ : factorSeries cleanFactorCandidates H 2 = some P₂) {x : P₂.Vertex}
    (hx : x ∈ P₂.graph.part ⟨2, Nat.lt_succ_self 2⟩) :
    cleanNbr1 H P₂ hP₂ x = containing (baseFamily H) (cleanNbr0 H P₂ hP₂ x) ∧
      cleanNbr0 H P₂ hP₂ x ∈ nonSimpleFamilyInters (baseFamily H) := by
  classical
  obtain ⟨X, hX⟩ := exists_stepIso_inr_of_mem_part_last H factorSeries_one hP₂ hx; subst hX
  obtain ⟨S, hSsub, hScard, hcomcard, hXeq⟩ := (mem_weakFactorCandidates_iff (by omega)).mp
    (mem_cleanFactorCandidates_two_iff.mp (mem_maximalCandidates_iff.mp X.2).1)
  dsimp only at hSsub hScard hcomcard hXeq
  let S₁ : Finset (PartOne H) := Finset.univ.filter fun y : PartOne H ↦ y.1 ∈ S
  have hS₁map : S₁.map ⟨Subtype.val, Subtype.val_injective⟩ = S := by
    ext w; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, S₁]
    exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ hy, fun hw ↦ ⟨⟨w, hSsub hw⟩, hw, rfl⟩⟩
  have hS₁card : 2 ≤ S₁.card := by
    rw [← Finset.card_map (f := ⟨Subtype.val, Subtype.val_injective⟩), hS₁map]; exact hScard
  have hcommap : H.commonNbrFinset S =
      (finsetInter (baseFamily H) S₁).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    rw [← hS₁map, commonNbrFinset_partOne_eq_map H (Finset.card_pos.mp (by omega))]
  have hdisj : Disjoint (H.part 0) (H.part 1) := H.part_disjoint (by decide)
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  let x₂ := cleanSeriesStepIso H factorSeries_one hP₂ (Sum.inr X)
  have h0eq : cleanNbr0 H P₂ hP₂ x₂ = finsetInter (baseFamily H) S₁ := by
    ext u; rw [mem_cleanNbr0, cleanSeriesEmbedBase_step H factorSeries_one hP₂,
      cleanSeriesEmbedBase_one, stepIso_inr_adj_stepEmbed_iff]
    have huX : u.1 ∈ X.1 ↔ u.1 ∈ H.commonNbrFinset S := by
      rw [← Finset.mem_coe, hXeq]
      exact ⟨fun | .inl h => absurd (hSsub h) (Set.disjoint_left.mp hdisj u.2)
                 | .inr h => h, fun h ↦ .inr h⟩
    rw [huX, hcommap]; simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨u', hu', h⟩ ↦ Subtype.ext h ▸ hu', fun hu ↦ ⟨u, hu, rfl⟩⟩
  have h1eq : cleanNbr1 H P₂ hP₂ x₂ = S₁ := by
    ext y; rw [mem_cleanNbr1, cleanSeriesEmbedBase_step H factorSeries_one hP₂,
      cleanSeriesEmbedBase_one, stepIso_inr_adj_stepEmbed_iff]
    have hyX : y.1 ∈ X.1 ↔ y.1 ∈ S := by
      rw [← Finset.mem_coe, hXeq]
      refine ⟨fun | .inl h => h | .inr hc => ?_, fun h ↦ .inl h⟩
      obtain ⟨y₀, hy₀⟩ := hSne; rw [Finset.mem_coe, OrderedPartiteGraph.mem_commonNbrFinset] at hc
      exact absurd (hc y₀ hy₀) (H.not_adj_of_mem_part (hSsub hy₀) y.2)
    rw [hyX, ← hS₁map]; simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨y', hy', h⟩ ↦ Subtype.ext h ▸ hy', fun hy ↦ ⟨y, hy, rfl⟩⟩
  have hOcl : cleanNbr0 H P₂ hP₂ x₂ ∈ familyClosure (baseFamily H) :=
    mem_familyClosure_iff.mpr ⟨S₁, h0eq⟩
  have hKeq : containing (baseFamily H) (cleanNbr0 H P₂ hP₂ x₂) = S₁ := by
    refine Finset.Subset.antisymm ?_ (fun y hy ↦ mem_containing_iff.mpr fun u hu ↦ by
      rw [h0eq, mem_finsetInter] at hu; exact hu y hy)
    let K := containing (baseFamily H) (cleanNbr0 H P₂ hP₂ x₂)
    let SK := K.map ⟨Subtype.val, Subtype.val_injective⟩
    have hSsubK : S₁ ⊆ K := fun y hy ↦ mem_containing_iff.mpr fun u hu ↦ by
      rw [h0eq, mem_finsetInter] at hu; exact hu y hy
    have hcomK : H.commonNbrFinset SK = H.commonNbrFinset S := by
      rw [commonNbrFinset_partOne_eq_map H (Finset.card_pos.mp (by
        have := Finset.card_le_card hSsubK; omega)), hcommap]
      congr 1; rw [← h0eq, finsetInter_containing_eq hOcl]
    have hYsubX := (mem_maximalCandidates_iff.mp X.2).2 (SK ∪ H.commonNbrFinset SK) (by
      rw [mem_cleanFactorCandidates_two_iff, mem_weakFactorCandidates_iff (by omega)]
      have hSKc : 2 ≤ SK.card := by
        rw [Finset.card_map]; exact hS₁card.trans (Finset.card_le_card hSsubK)
      exact ⟨SK, fun _ hw ↦ let ⟨y, _, h⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hw); h ▸ y.2,
        hSKc, hcomK ▸ hcomcard, Finset.coe_union _ _⟩) (fun w hw ↦ by
      have hw' : w ∈ (X.1 : Set W₀) := hw; rw [hXeq] at hw'
      rcases hw' with hwS | hwcom
      · rw [← hS₁map] at hwS; obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hwS
        exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨y, hSsubK hy, rfl⟩)
      · exact Finset.mem_union_right _ (hcomK ▸ hwcom))
    intro y hy; have hyX : y.1 ∈ (X.1 : Set W₀) := hYsubX (Finset.mem_union_left _
      (Finset.mem_map.mpr ⟨y, hy, rfl⟩)); rw [hXeq] at hyX
    rcases hyX with hyS | hycom
    · rw [← hS₁map] at hyS; obtain ⟨y', hy', h⟩ := Finset.mem_map.mp hyS
      exact Subtype.ext h ▸ hy'
    · obtain ⟨y₀, hy₀⟩ := hSne
      rw [Finset.mem_coe, OrderedPartiteGraph.mem_commonNbrFinset] at hycom
      exact absurd (hycom y₀ hy₀) (H.not_adj_of_mem_part (hSsub hy₀) y.2)
  refine ⟨h1eq.trans hKeq.symm, mem_nonSimpleFamilyInters_iff.mpr
    ⟨hOcl, ?_, by rw [hKeq]; exact hS₁card⟩⟩
  rw [h0eq, ← Finset.card_map (f := ⟨Subtype.val, Subtype.val_injective⟩), ← hcommap]
  exact hcomcard

private lemma cleanNbr_part_two_data_ge {k : ℕ} (hk : 2 ≤ k) {P : PartiteGraphAt (k + 1)}
    (hP : factorSeries cleanFactorCandidates H k = some P) {x : P.Vertex}
    (hx : x ∈ P.graph.part ⟨2, by omega⟩) :
    cleanNbr1 H P hP x = containing (baseFamily H) (cleanNbr0 H P hP x) ∧
      cleanNbr0 H P hP x ∈ nonSimpleFamilyInters (baseFamily H) := by
  have hs := isSome_factorSeries_of_le (cand := cleanFactorCandidates) (H := H) (by omega) hk
    (by rw [hP]; rfl)
  obtain ⟨x₂, hx₂, rfl⟩ := exists_cleanSeriesLift_of_mem_part H hk (Option.some_get hs).symm hP
    (j := 2) (by omega) hx
  rw [cleanNbr1_cleanSeriesLift, cleanNbr0_cleanSeriesLift]; exact cleanNbr_part_two_data H _ hx₂

/-- Lemma 2 (second part): for every vertex `x ∈ V₂` at any step `k ≥ 2`,
`cleanNbr1 H P hP x = containing (baseFamily H) (cleanNbr0 H P hP x)`. -/
theorem cleanNbr1_eq_containing_cleanNbr0_of_mem_part_two {k : ℕ} (hk : 2 ≤ k)
    {P : PartiteGraphAt (k + 1)} (hP : factorSeries cleanFactorCandidates H k = some P)
    {x : P.Vertex} (hx : x ∈ P.graph.part ⟨2, by omega⟩) :
    cleanNbr1 H P hP x = containing (baseFamily H) (cleanNbr0 H P hP x) :=
  (cleanNbr_part_two_data_ge H hk hP hx).1

/-- Every vertex `x ∈ V₂` at any step `k ≥ 2` maps under `cleanNbr0` into
`nonSimpleFamilyInters (baseFamily H)`. -/
theorem cleanNbr0_mem_nonSimpleFamilyInters_of_mem_part_two {k : ℕ} (hk : 2 ≤ k)
    {P : PartiteGraphAt (k + 1)} (hP : factorSeries cleanFactorCandidates H k = some P)
    {x : P.Vertex} (hx : x ∈ P.graph.part ⟨2, by omega⟩) :
    cleanNbr0 H P hP x ∈ nonSimpleFamilyInters (baseFamily H) :=
  (cleanNbr_part_two_data_ge H hk hP hx).2

/-- Step `2` of the clean-factor series exists iff `nonSimpleFamilyInters (baseFamily H)` is
nonempty. -/
theorem isSome_cleanFactorSeries_two_iff : (factorSeries cleanFactorCandidates H 2).isSome ↔
    (nonSimpleFamilyInters (baseFamily H)).Nonempty := by
  classical constructor
  · intro hs; obtain ⟨P₂, hP₂⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨x, hx⟩ := P₂.graph.part_nonempty ⟨2, Nat.lt_succ_self 2⟩
    exact ⟨cleanNbr0 H P₂ hP₂ x,
      cleanNbr0_mem_nonSimpleFamilyInters_of_mem_part_two H le_rfl hP₂ hx⟩
  · rintro ⟨O, hO⟩; obtain ⟨X, hX, _⟩ := exists_cleanCand_two_of_mem_nonSimpleFamilyInters H hO
    have hne : (maximalCandidates (cleanFactorCandidates H)).Nonempty := ⟨X, hX⟩
    rw [factorSeries_succ_succ_of_nonempty
      (factorSeries_one (cand := cleanFactorCandidates) (H := H)) hne]; simp

/-- Lemma 2: canonical bijection between `V₂` (at step `2`) and
`nonSimpleFamilyInters (baseFamily H)`. -/
noncomputable def levels012Equiv (P : PartiteGraphAt 3)
    (hP : factorSeries cleanFactorCandidates H 2 = some P) :
    { x : P.Vertex // x ∈ P.graph.part ⟨2, Nat.lt_succ_self 2⟩ } ≃
      { O : Finset (PartZero H) // O ∈ nonSimpleFamilyInters (baseFamily H) } := by
  let toFun : { x : P.Vertex // x ∈ P.graph.part ⟨2, Nat.lt_succ_self 2⟩ } →
      { O : Finset (PartZero H) // O ∈ nonSimpleFamilyInters (baseFamily H) } := fun x ↦
    ⟨cleanNbr0 H P hP x.1, cleanNbr0_mem_nonSimpleFamilyInters_of_mem_part_two H le_rfl hP x.2⟩
  refine Equiv.ofBijective toFun ⟨fun x₁ x₂ heq ↦ ?_, fun ⟨O, hO⟩ ↦ ?_⟩
  · have h0 : cleanNbr0 H P hP x₁.1 = cleanNbr0 H P hP x₂.1 := congrArg Subtype.val heq
    have h1 : cleanNbr1 H P hP x₁.1 = cleanNbr1 H P hP x₂.1 := by
      rw [cleanNbr1_eq_containing_cleanNbr0_of_mem_part_two H le_rfl hP x₁.2,
        cleanNbr1_eq_containing_cleanNbr0_of_mem_part_two H le_rfl hP x₂.2, h0]
    obtain ⟨X₁, hX₁⟩ := exists_stepIso_inr_of_mem_part_last H factorSeries_one hP x₁.2
    obtain ⟨X₂, hX₂⟩ := exists_stepIso_inr_of_mem_part_last H factorSeries_one hP x₂.2
    have hXeq : X₁ = X₂ := Subtype.ext (by
      ext w; obtain ⟨j, hj⟩ := H.exists_mem_part w; fin_cases j
      · have hw0 : (⟨w, hj⟩ : PartZero H) ∈ cleanNbr0 H P hP x₁.1 ↔
            (⟨w, hj⟩ : PartZero H) ∈ cleanNbr0 H P hP x₂.1 := by rw [h0]
        rw [hX₁, hX₂, mem_cleanNbr0, mem_cleanNbr0, cleanSeriesEmbedBase_step H factorSeries_one hP,
          cleanSeriesEmbedBase_one, stepIso_inr_adj_stepEmbed_iff,
          stepIso_inr_adj_stepEmbed_iff] at hw0; exact hw0
      · have hw1 : (⟨w, hj⟩ : PartOne H) ∈ cleanNbr1 H P hP x₁.1 ↔
            (⟨w, hj⟩ : PartOne H) ∈ cleanNbr1 H P hP x₂.1 := by rw [h1]
        rw [hX₁, hX₂, mem_cleanNbr1, mem_cleanNbr1, cleanSeriesEmbedBase_step H factorSeries_one hP,
          cleanSeriesEmbedBase_one, stepIso_inr_adj_stepEmbed_iff,
          stepIso_inr_adj_stepEmbed_iff] at hw1; exact hw1)
    exact Subtype.ext (hX₁.trans (hXeq ▸ hX₂.symm))
  · obtain ⟨X, hXmax, hX0, _⟩ := exists_cleanCand_two_of_mem_nonSimpleFamilyInters H hO
    let e := cleanSeriesStepIso H factorSeries_one hP
    refine ⟨⟨e (Sum.inr ⟨X, hXmax⟩), by
      change e (Sum.inr ⟨X, hXmax⟩) ∈ P.graph.part (Fin.last 2)
      rw [e.map_part_iff, factorise_part_last]; exact Set.mem_range_self _⟩, Subtype.ext ?_⟩
    ext u
    rw [mem_cleanNbr0, cleanSeriesEmbedBase_step H factorSeries_one hP, cleanSeriesEmbedBase_one]
    change P.graph.graph.Adj (e (Sum.inr ⟨X, hXmax⟩))
      (cleanSeriesStepEmbed H factorSeries_one hP u.1) ↔ u ∈ O
    rw [stepIso_inr_adj_stepEmbed_iff]; exact hX0 u

@[simp] theorem levels012Equiv_apply (P : PartiteGraphAt 3)
    (hP : factorSeries cleanFactorCandidates H 2 = some P)
    (x : { x : P.Vertex // x ∈ P.graph.part ⟨2, Nat.lt_succ_self 2⟩ }) :
    (levels012Equiv H P hP x).1 = cleanNbr0 H P hP x.1 := rfl

private lemma cleanNbr_eq_iInter_of_mem_part_aux {i : ℕ} (hi : 2 ≤ i) {P : PartiteGraphAt (i + 2)}
    (hP : factorSeries cleanFactorCandidates H (i + 1) = some P) {x : P.Vertex}
    (hx : x ∈ P.graph.part ⟨i + 1, Nat.lt_succ_self (i + 1)⟩) :
    cleanNbr0 H P hP x =
        finsetInter (cleanNbr0 H P hP) (P.graph.levelNbrFinset ⟨i, by omega⟩ x) ∧
      cleanNbr1 H P hP x =
        finsetInter (cleanNbr1 H P hP) (P.graph.levelNbrFinset ⟨i, by omega⟩ x) := by
  have hs := isSome_factorSeries_of_succ_eq_some (by omega : 1 ≤ i) hP
  let P' : PartiteGraphAt (i + 1) := (factorSeries cleanFactorCandidates H i).get hs
  have hP' : factorSeries cleanFactorCandidates H i = some P' := (Option.some_get hs).symm
  obtain ⟨X, hX⟩ := exists_stepIso_inr_of_mem_part_last H hP' hP hx
  obtain ⟨S, hSsub, hScard, _, hXeq⟩ := (mem_weakFactorCandidates_iff (by omega)).mp
    (factorCandidates_subset_weakFactorCandidates P'.graph
      (cleanFactorCandidates_subset_factorCandidates P'.graph (mem_maximalCandidates_iff.mp X.2).1))
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hNprev : P.graph.levelNbrFinset ⟨i, by omega⟩ x = S.map (cleanSeriesStepEmbed H hP' hP) := by
    ext w; simp only [OrderedPartiteGraph.mem_levelNbrFinset, Finset.mem_map]; constructor
    · rintro ⟨hadj, hpart⟩
      obtain ⟨v, hv, rfl⟩ := exists_cleanSeriesStepEmbed_of_mem_part_of_lt H hP' hP
        (Nat.lt_succ_self i) hpart
      refine ⟨v, ?_, rfl⟩; rw [hX, stepIso_inr_adj_stepEmbed_iff] at hadj
      have hvX : v ∈ (X.1 : Set P'.Vertex) := hadj; rw [hXeq] at hvX
      refine hvX.elim id fun hc ↦ ?_; obtain ⟨s, hs'⟩ := hSne
      rw [Finset.mem_coe, OrderedPartiteGraph.mem_commonNbrFinset] at hc
      exact absurd (hc s hs') (P'.graph.not_adj_of_mem_part (hSsub hs') hv)
    · rintro ⟨v, hvS, rfl⟩
      refine ⟨?_, (cleanSeriesStepEmbed_mem_part_of_lt H hP' hP (Nat.lt_succ_self i) v).mpr
        (hSsub hvS)⟩
      rw [hX, stepIso_inr_adj_stepEmbed_iff, ← Finset.mem_coe, hXeq]; exact Or.inl hvS
  have hX_com : ∀ {w : P'.Vertex} {j : ℕ} (hj : j < i + 1), j ≠ i → w ∈ P'.graph.part ⟨j, hj⟩ →
      (w ∈ X.1 ↔ ∀ y ∈ S, P'.graph.graph.Adj y w) := fun {w} {j} _ hne hw ↦ by
    have hnot : w ∉ S := fun hm ↦
      hne (by have h := congrArg Fin.val (P'.graph.eq_of_mem_part hw (hSsub hm)); dsimp at h; omega)
    rw [← Finset.mem_coe, hXeq]
    exact ⟨fun | .inl h => absurd h hnot
               | .inr h => (OrderedPartiteGraph.mem_commonNbrFinset (G := P'.graph)).mp h,
      fun h ↦ .inr ((OrderedPartiteGraph.mem_commonNbrFinset (G := P'.graph)).mpr h)⟩
  have h0eq : cleanNbr0 H P hP x = finsetInter (cleanNbr0 H P' hP') S := by
    ext u; rw [mem_cleanNbr0, cleanSeriesEmbedBase_step H hP' hP, hX,
      stepIso_inr_adj_stepEmbed_iff, mem_finsetInter, hX_com (Nat.succ_pos i) (by omega)
      (show cleanSeriesEmbedBase H hP' u.1 ∈ P'.graph.part ⟨0, Nat.succ_pos i⟩ from
        (cleanSeriesEmbedBase_mem_part_zero_iff H hP' u.1).mpr u.2)]
    exact forall₂_congr fun y _ ↦ mem_cleanNbr0.symm
  have h1eq : cleanNbr1 H P hP x = finsetInter (cleanNbr1 H P' hP') S := by
    ext y; rw [mem_cleanNbr1, cleanSeriesEmbedBase_step H hP' hP, hX,
      stepIso_inr_adj_stepEmbed_iff, mem_finsetInter, hX_com (by omega) (by omega)
      ((cleanSeriesEmbedBase_mem_part_one_iff H hP' y.1).mpr y.2)]
    exact forall₂_congr fun z _ ↦ mem_cleanNbr1.symm
  refine ⟨?_, ?_⟩
  · rw [h0eq, hNprev]; ext u; simp only [mem_finsetInter, Finset.mem_map, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂]
    exact forall₂_congr fun z _ ↦ by rw [← cleanSeriesLift_succ H hP' hP, cleanNbr0_cleanSeriesLift]
  · rw [h1eq, hNprev]; ext y; simp only [mem_finsetInter, Finset.mem_map, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂]
    exact forall₂_congr fun z _ ↦ by rw [← cleanSeriesLift_succ H hP' hP, cleanNbr1_cleanSeriesLift]

private lemma cleanNbr_eq_iInter_pair {k i : ℕ} (hi : 3 ≤ i) (hik : i ≤ k)
    {P : PartiteGraphAt (k + 1)} (hP : factorSeries cleanFactorCandidates H k = some P)
    {x : P.Vertex} (hx : x ∈ P.graph.part ⟨i, by omega⟩) :
    cleanNbr0 H P hP x =
        finsetInter (cleanNbr0 H P hP) (P.graph.levelNbrFinset ⟨i - 1, by omega⟩ x) ∧
      cleanNbr1 H P hP x =
        finsetInter (cleanNbr1 H P hP) (P.graph.levelNbrFinset ⟨i - 1, by omega⟩ x) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hs := isSome_factorSeries_of_le (cand := cleanFactorCandidates) (H := H)
    (by omega) hik (by rw [hP]; rfl)
  obtain ⟨x_i, hx_i, rfl⟩ := exists_cleanSeriesLift_of_mem_part H hik (Option.some_get hs).symm hP
    (j := j + 1) (by omega) hx
  have hpair := cleanNbr_eq_iInter_of_mem_part_aux H (by omega) (Option.some_get hs).symm hx_i
  simp only [Nat.add_sub_cancel]
  rw [cleanNbr0_cleanSeriesLift, cleanNbr1_cleanSeriesLift,
    cleanSeriesLift_map_levelNbrFinset H hik (Option.some_get hs).symm hP (j := j) (by omega) x_i,
    hpair.1, hpair.2]
  constructor
  · ext u; simp only [mem_finsetInter, Finset.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    exact forall₂_congr fun y _ ↦ by rw [cleanNbr0_cleanSeriesLift]
  · ext y; simp only [mem_finsetInter, Finset.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    exact forall₂_congr fun z _ ↦ by rw [cleanNbr1_cleanSeriesLift]

/-- For any `3 ≤ i ≤ k` and `x ∈ V_i`, `cleanNbr0 x` is the intersection of `cleanNbr0 y` over
`y ∈ N_{i-1}(x)`. -/
theorem cleanNbr0_eq_iInter {k i : ℕ} (hi : 3 ≤ i) (hik : i ≤ k) {P : PartiteGraphAt (k + 1)}
    (hP : factorSeries cleanFactorCandidates H k = some P) {x : P.Vertex}
    (hx : x ∈ P.graph.part ⟨i, by omega⟩) : cleanNbr0 H P hP x =
      finsetInter (cleanNbr0 H P hP) (P.graph.levelNbrFinset ⟨i - 1, by omega⟩ x) :=
  (cleanNbr_eq_iInter_pair H hi hik hP hx).1

/-- For any `3 ≤ i ≤ k` and `x ∈ V_i`, `cleanNbr1 x` is the intersection of `cleanNbr1 y` over
`y ∈ N_{i-1}(x)`. -/
theorem cleanNbr1_eq_iInter {k i : ℕ} (hi : 3 ≤ i) (hik : i ≤ k) {P : PartiteGraphAt (k + 1)}
    (hP : factorSeries cleanFactorCandidates H k = some P) {x : P.Vertex}
    (hx : x ∈ P.graph.part ⟨i, by omega⟩) : cleanNbr1 H P hP x =
      finsetInter (cleanNbr1 H P hP) (P.graph.levelNbrFinset ⟨i - 1, by omega⟩ x) :=
  (cleanNbr_eq_iInter_pair H hi hik hP hx).2

private theorem cleanNbr0_and_cleanNbr1_closure_aux :
    ∀ (i : ℕ), 2 ≤ i → ∀ {k : ℕ} (hik : i ≤ k) {P : PartiteGraphAt (k + 1)}
      (hP : factorSeries cleanFactorCandidates H k = some P) {x : P.Vertex},
      x ∈ P.graph.part ⟨i, by omega⟩ → cleanNbr0 H P hP x ∈ familyClosure (baseFamily H) ∧
        cleanNbr1 H P hP x ∈ containingFamily (baseFamily H)
  | 0, hi, _, _, _, _, _, _ => by omega
  | 1, hi, _, _, _, _, _, _ => by omega
  | 2, _, k, hik, P, hP, x, hx =>
    let h0 := (mem_nonSimpleFamilyInters_iff.mp
      (cleanNbr0_mem_nonSimpleFamilyInters_of_mem_part_two H hik hP hx)).1
    ⟨h0, (cleanNbr1_eq_containing_cleanNbr0_of_mem_part_two H hik hP hx) ▸
      mem_containingFamily_iff.mpr ⟨_, h0, rfl⟩⟩
  | i + 3, _, k, hik, P, hP, x, hx => by
    have ih : ∀ y ∈ P.graph.levelNbrFinset ⟨(i + 3) - 1, by omega⟩ x,
        cleanNbr0 H P hP y ∈ familyClosure (baseFamily H) ∧
        cleanNbr1 H P hP y ∈ containingFamily (baseFamily H) := fun y hy ↦ by
      rw [OrderedPartiteGraph.mem_levelNbrFinset] at hy
      exact cleanNbr0_and_cleanNbr1_closure_aux (i + 2) (by omega) (by omega) hP hy.2
    refine ⟨?_, ?_⟩
    · rw [cleanNbr0_eq_iInter H (i := i + 3) (by omega) hik hP hx]
      exact iInter_mem_familyClosure fun y hy ↦ (ih y hy).1
    · rw [cleanNbr1_eq_iInter H (i := i + 3) (by omega) hik hP hx]
      exact iInter_mem_containingFamily fun y hy ↦ (ih y hy).2

/-- For every `2 ≤ i ≤ k` and `x ∈ V_i`, `cleanNbr0 H P hP x ∈ familyClosure (baseFamily H)`. -/
theorem cleanNbr0_mem_familyClosure_of_mem_part {k i : ℕ} (hi : 2 ≤ i) (hik : i ≤ k)
    {P : PartiteGraphAt (k + 1)} (hP : factorSeries cleanFactorCandidates H k = some P)
    {x : P.Vertex} (hx : x ∈ P.graph.part ⟨i, by omega⟩) :
    cleanNbr0 H P hP x ∈ familyClosure (baseFamily H) :=
  (cleanNbr0_and_cleanNbr1_closure_aux H i hi hik hP hx).1

/-- For every `2 ≤ i ≤ k` and `x ∈ V_i`, `cleanNbr1 H P hP x ∈ containingFamily (baseFamily H)`. -/
theorem cleanNbr1_mem_containingFamily_of_mem_part {k i : ℕ} (hi : 2 ≤ i) (hik : i ≤ k)
    {P : PartiteGraphAt (k + 1)} (hP : factorSeries cleanFactorCandidates H k = some P)
    {x : P.Vertex} (hx : x ∈ P.graph.part ⟨i, by omega⟩) :
    cleanNbr1 H P hP x ∈ containingFamily (baseFamily H) :=
  (cleanNbr0_and_cleanNbr1_closure_aux H i hi hik hP hx).2

/-- Every entry `cleanCharO H P hP x j` (`1 ≤ j < k + 1`) of a vertex `x ∈ V_m` (`2 ≤ m`) lies in
`familyClosure (baseFamily H)`. -/
theorem cleanCharO_mem_familyClosure {k m j : ℕ} (hj1 : 1 ≤ j) (hjk : j < k + 1) (hm2 : 2 ≤ m)
    (hm : m < k + 1) {P : PartiteGraphAt (k + 1)}
    (hP : factorSeries cleanFactorCandidates H k = some P) {x : P.Vertex}
    (hx : x ∈ P.graph.part ⟨m, hm⟩) : cleanCharO H P hP x j ∈ familyClosure (baseFamily H) := by
  by_cases hj : j = 1
  · subst hj; rw [cleanCharO_one]
    exact cleanNbr0_mem_familyClosure_of_mem_part H hm2 (by omega) hP hx
  · rw [cleanCharO_of_two_le H P hP x (by omega) hjk]; exact mem_familyClosure_iff.mpr ⟨_, rfl⟩

/-- For `2 ≤ j < k + 1` and any `x : P.Vertex`, `containing (baseFamily H) (cleanCharO H P hP x j)`
equals `⋂ y ∈ N_j(x), cleanNbr1 y`. -/
theorem containing_cleanCharO_eq_iInter {k j : ℕ} (hj2 : 2 ≤ j) (hjk : j < k + 1)
    {P : PartiteGraphAt (k + 1)} (hP : factorSeries cleanFactorCandidates H k = some P)
    (x : P.Vertex) : containing (baseFamily H) (cleanCharO H P hP x j) =
      finsetInter (cleanNbr1 H P hP) (P.graph.levelNbrFinset ⟨j, hjk⟩ x) := by
  rw [cleanCharO_of_two_le H P hP x hj2 hjk]
  refine containing_finsetInter_eq_of_mem_containingFamily
    (iInter_mem_containingFamily fun y hy ↦ ?_)
  rw [OrderedPartiteGraph.mem_levelNbrFinset] at hy
  exact cleanNbr1_mem_containingFamily_of_mem_part H hj2 (by omega) hP hy.2

/-- Remark 3: for every `2 ≤ m ≤ k` and `x ∈ V_m`,
`containing (baseFamily H) (cleanCharO H P hP x (m - 1)) = cleanNbr1 H P hP x`. -/
theorem containing_cleanCharO_pred_eq_cleanNbr1 {k m : ℕ} (hm2 : 2 ≤ m) (hmk : m ≤ k)
    {P : PartiteGraphAt (k + 1)} (hP : factorSeries cleanFactorCandidates H k = some P)
    {x : P.Vertex} (hx : x ∈ P.graph.part ⟨m, by omega⟩) :
    containing (baseFamily H) (cleanCharO H P hP x (m - 1)) = cleanNbr1 H P hP x := by
  by_cases hm : m = 2
  · subst hm; simp only [Nat.reduceSub, cleanCharO_one]
    exact (cleanNbr1_eq_containing_cleanNbr0_of_mem_part_two H hmk hP hx).symm
  · rw [containing_cleanCharO_eq_iInter H (by omega) (by omega) hP x]
    exact (cleanNbr1_eq_iInter H (by omega) hmk hP hx).symm

end LevelsAndRemarkV1


end Papers.arxiv_2103_04451

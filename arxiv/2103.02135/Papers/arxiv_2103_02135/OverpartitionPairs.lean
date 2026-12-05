module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert X.J. Hao, "Combinatorial proofs of
   the Ramanujan type congruences modulo 3", arXiv:2103.02135, https://arxiv.org/abs/2103.02135,
   DOI: https://doi.org/10.1016/j.disc.2022.112809. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Overpartition.Basic
public import Papers.arxiv_2103_02135.TwoCoreStaircase
public import Papers.arxiv_2103_02135.VRRank
public import Papers.arxiv_2103_02135.WrightBijection

/-!
# Overpartition Pairs Mod 3 (`arXiv:2103.02135`)

Lean 4 (`v4.36.0-rc2`, `module` system) formalization under standard Lean axioms of the
$\overline{\mathcal{P}}_{-2}$ portion of Section 5 (congruence `\eqref{o-3}` and `\eqref{V14-o}`)
of Robert X. J. Hao, *Combinatorial proofs of the Ramanujan type congruences modulo 3*, Discrete
Mathematics (2022), `arXiv:2103.02135` (`main.tex`).

## Main declarations

- **Overpartition pairs ($\overline{\mathcal{P}}_{-2}^n$), staircase bridge, and $\Lambda_o$**:
  - `Papers.arxiv_2103_02135.OverpartitionPair`: overpartition pairs in
    `Nat.Partition.overpartitions` summing to `n`.
  - `Papers.arxiv_2103_02135.isStaircase_iff_exists_ofPartition_eq_staircase`: equivalence
    between `IsStaircase p` and `∃ m, YoungDiagram.ofPartition p = YoungDiagram.staircase m`
    bridging `V14Tail` and `StaircasePartition`.
  - `Papers.arxiv_2103_02135.partitionEquivMultiplePartsOne`,
    `Papers.arxiv_2103_02135.v14TailEquivChoose`,
    `Papers.arxiv_2103_02135.ovReindexEquiv`, `Papers.arxiv_2103_02135.ovPreEquiv`,
    `Papers.arxiv_2103_02135.ovMidToV`, `Papers.arxiv_2103_02135.lambdaOverpartitionEquiv`:
    canonical bijection $\Lambda_o : \overline{\mathcal{P}}_{-2}^n \to V_{1,4}^n$ into
    `VElement 1 1 V14Tail n` via `Nat.Partition.overpartitionsEquiv` and `standardWrightEquiv`.
- **Orbit decomposition, congruence $\eqref{o-3}$, and equidistribution**:
  - `Papers.arxiv_2103_02135.overpartition_pair_orbits_mod_three`,
    `Papers.arxiv_2103_02135.overpartition_pair_congruence_mod_three`,
    `Papers.arxiv_2103_02135.overpartition_pair_congruence_mod_three_mod`,
    `Papers.arxiv_2103_02135.overpartition_pair_equidistribution_mod_three`: $3$-element orbit
    decomposition, congruence $\overline{p}_{-2}(3n + 2) \equiv 0 \pmod{3}$, and $V_R$-rank
    equidistribution.
  - `Papers.arxiv_2103_02135.card_overpartitionPair`,
    `Papers.arxiv_2103_02135.overpartition_pair_card_two`,
    `Papers.arxiv_2103_02135.overpartition_pair_nonvacuous_two`: exact count
    $\overline{p}_{-2}(2) = 12 = 4 \cdot 3$ and non-vacuous $n = 2$ equidistribution witness.

## Source correspondence

Corresponds to `main.tex`, Sections 1–3 & Section 5:
- 2-core staircase bridge (Section 3, lines 423–432):
  `isStaircase_iff_exists_ofPartition_eq_staircase`.
- `\overline{\mathcal{P}}_{-2}`, `\eqref{V14-o}`, and congruence `\eqref{o-3}` (lines 149–150,
  161, 274–278, 840): `OverpartitionPair`, `lambdaOverpartitionEquiv`,
  `overpartition_pair_orbits_mod_three`, `overpartition_pair_congruence_mod_three`,
  `overpartition_pair_congruence_mod_three_mod`, `overpartition_pair_equidistribution_mod_three`,
  `card_overpartitionPair`, `overpartition_pair_card_two`, `overpartition_pair_nonvacuous_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_02135

/-! ### Overpartition Pairs ($\overline{\mathcal{P}}_{-2}^n$) and $\Lambda_o$ -/

/-- Pairs of overpartitions summing to `n` ($\overline{\mathcal{P}}_{-2}^n$). -/
abbrev OverpartitionPair (n : ℕ) : Type :=
  Σ k : Fin (n + 1),
    { x // x ∈ Nat.Partition.overpartitions k.1 } ×
      { y // y ∈ Nat.Partition.overpartitions (n - k.1) }

/-- Equivalence between `Nat.Partition w` and `MultipleParts 1 w`. -/
def partitionEquivMultiplePartsOne (w : ℕ) : Nat.Partition w ≃ MultipleParts 1 w where
  toFun p := ⟨p, fun a _ ↦ one_dvd a⟩
  invFun p := p.1
  left_inv _ := Nat.Partition.ext rfl
  right_inv _ := MultipleParts.ext_parts rfl

/-- Underlying part multiset of `partitionEquivMultiplePartsOne`. -/
@[simp, grind =]
theorem partitionEquivMultiplePartsOne_parts (w : ℕ) (p : Nat.Partition w) :
    (partitionEquivMultiplePartsOne w p).1.parts = p.parts := by
  rfl

private theorem sum_range_map_succ (m : ℕ) :
    ((List.range m).map (· + 1)).sum = (m + 1).choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, ih, show m + 1 + 1 = m + 2 from rfl,
      Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right,
      show Nat.succ 1 = 2 from rfl]
    omega

private theorem count_range_map_succ (m k : ℕ) :
    ((List.range m).map (· + 1) : Multiset ℕ).count k = if 0 < k ∧ k ≤ m then 1 else 0 := by
  have hnd : ((List.range m).map (· + 1) : Multiset ℕ).Nodup :=
    Multiset.coe_nodup.mpr (List.nodup_range.map fun _ _ h ↦ by omega)
  split_ifs with hk
  · have hmem : k ∈ ((List.range m).map (· + 1) : Multiset ℕ) :=
      Multiset.mem_coe.mpr (List.mem_map.mpr ⟨k - 1, List.mem_range.mpr (by omega), by omega⟩)
    exact Multiset.count_eq_one_of_mem hnd hmem
  · have hnot : k ∉ ((List.range m).map (· + 1) : Multiset ℕ) := by
      intro hmem
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hmem)
      rw [List.mem_range] at hi
      omega
    exact Multiset.count_eq_zero_of_notMem hnot

/-- Characterization of `IsStaircase p` in terms of `YoungDiagram.ofPartition` and
`YoungDiagram.staircase`, bridging `V14Tail` and `StaircasePartition`. -/
theorem isStaircase_iff_exists_ofPartition_eq_staircase {n : ℕ} (p : Nat.Partition n) :
    IsStaircase p ↔ ∃ m : ℕ, YoungDiagram.ofPartition p = YoungDiagram.staircase m := by
  rw [isStaircase_iff]
  refine exists_congr fun m ↦ ?_
  rw [Multiset.ext, YoungDiagram.eq_iff_forall_rowMult]
  refine forall_congr' fun k ↦ ?_
  rw [YoungDiagram.rowMult_ofPartition, YoungDiagram.rowMult_staircase, count_range_map_succ]

/-- Canonical equivalence between the $V_{1,4}$ staircase tail fiber `V14Tail 0 w` and
`{ m : ℕ // (m + 1).choose 2 = w }`. -/
def v14TailEquivChoose (w : ℕ) :
    V14Tail 0 w ≃ { m : ℕ // (m + 1).choose 2 = w } where
  toFun p :=
    ⟨p.1.parts.card, by
      obtain ⟨k, hk⟩ := (isStaircase_iff _).mp p.2
      have hcard : p.1.parts.card = k := by
        rw [hk, Multiset.coe_card, List.length_map, List.length_range]
      rw [hcard, ← sum_range_map_succ k, ← Multiset.sum_coe, ← hk, p.1.parts_sum]⟩
  invFun m :=
    ⟨{ parts := ((List.range m.1).map (· + 1) : Multiset ℕ)
       parts_pos := fun ha ↦ by
         obtain ⟨i, _, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp ha); omega
       parts_sum := by rw [Multiset.sum_coe, sum_range_map_succ, m.2] },
     (isStaircase_iff _).mpr ⟨m.1, rfl⟩⟩
  left_inv p := by
    obtain ⟨p, hp⟩ := p
    obtain ⟨k, hk⟩ := (isStaircase_iff p).mp hp
    have hcard : p.parts.card = k := by
      rw [hk, Multiset.coe_card, List.length_map, List.length_range]
    refine Subtype.ext (Nat.Partition.ext ?_)
    dsimp only
    rw [hcard, ← hk]
  right_inv m := Subtype.ext (by
    dsimp only
    rw [Multiset.coe_card, List.length_map, List.length_range])

private theorem ovReindex_lhs_ext {n : ℕ}
    {k₁ k₂ : Fin (n + 1)} (hk : k₁.1 = k₂.1)
    {r₁₁ : Fin (k₁.1 + 1)} {r₁₂ : Fin (k₂.1 + 1)} (hr₁ : r₁₁.1 = r₁₂.1)
    {d₁₁ : { p // p ∈ Nat.Partition.distincts r₁₁.1 }}
    {d₁₂ : { p // p ∈ Nat.Partition.distincts r₁₂.1 }}
    (hd₁ : d₁₁.1.parts = d₁₂.1.parts)
    {p₁₁ : Nat.Partition (k₁.1 - r₁₁.1)} {p₁₂ : Nat.Partition (k₂.1 - r₁₂.1)}
    (hp₁ : p₁₁.parts = p₁₂.parts)
    {r₂₁ : Fin (n - k₁.1 + 1)} {r₂₂ : Fin (n - k₂.1 + 1)} (hr₂ : r₂₁.1 = r₂₂.1)
    {d₂₁ : { p // p ∈ Nat.Partition.distincts r₂₁.1 }}
    {d₂₂ : { p // p ∈ Nat.Partition.distincts r₂₂.1 }}
    (hd₂ : d₂₁.1.parts = d₂₂.1.parts)
    {p₂₁ : Nat.Partition (n - k₁.1 - r₂₁.1)} {p₂₂ : Nat.Partition (n - k₂.1 - r₂₂.1)}
    (hp₂ : p₂₁.parts = p₂₂.parts) :
    (⟨k₁, (⟨r₁₁, (d₁₁, p₁₁)⟩, ⟨r₂₁, (d₂₁, p₂₁)⟩)⟩ :
      Σ k : Fin (n + 1),
        (Σ r : Fin (k.1 + 1),
          { d // d ∈ Nat.Partition.distincts r.1 } × Nat.Partition (k.1 - r.1)) ×
        (Σ r : Fin (n - k.1 + 1),
          { d // d ∈ Nat.Partition.distincts r.1 } × Nat.Partition (n - k.1 - r.1))) =
      ⟨k₂, (⟨r₁₂, (d₁₂, p₁₂)⟩, ⟨r₂₂, (d₂₂, p₂₂)⟩)⟩ := by
  obtain rfl : k₁ = k₂ := Fin.ext hk
  obtain rfl : r₁₁ = r₁₂ := Fin.ext hr₁
  obtain rfl : r₂₁ = r₂₂ := Fin.ext hr₂
  congr 1
  exact Prod.ext (congrArg (Sigma.mk r₁₁) (Prod.ext (Subtype.ext (Nat.Partition.ext hd₁))
    (Nat.Partition.ext hp₁))) (congrArg (Sigma.mk r₂₁)
      (Prod.ext (Subtype.ext (Nat.Partition.ext hd₂)) (Nat.Partition.ext hp₂)))

private theorem ovReindex_rhs_ext {n : ℕ}
    {w₁₁ w₁₂ : Fin (n + 1)} (hw₁ : w₁₁.1 = w₁₂.1)
    {p₁₁ : Nat.Partition w₁₁.1} {p₁₂ : Nat.Partition w₁₂.1}
    (hp₁ : p₁₁.parts = p₁₂.parts)
    {w₂₁ : Fin (n - w₁₁.1 + 1)} {w₂₂ : Fin (n - w₁₂.1 + 1)} (hw₂ : w₂₁.1 = w₂₂.1)
    {p₂₁ : Nat.Partition w₂₁.1} {p₂₂ : Nat.Partition w₂₂.1}
    (hp₂ : p₂₁.parts = p₂₂.parts)
    {r₁ : Fin (n - w₁₁.1 - w₂₁.1 + 1)} {r₂ : Fin (n - w₁₂.1 - w₂₂.1 + 1)} (hr : r₁.1 = r₂.1)
    {d₁₁ : { p // p ∈ Nat.Partition.distincts r₁.1 }}
    {d₁₂ : { p // p ∈ Nat.Partition.distincts r₂.1 }}
    (hd₁ : d₁₁.1.parts = d₁₂.1.parts)
    {d₂₁ : { p // p ∈ Nat.Partition.distincts (n - w₁₁.1 - w₂₁.1 - r₁.1) }}
    {d₂₂ : { p // p ∈ Nat.Partition.distincts (n - w₁₂.1 - w₂₂.1 - r₂.1) }}
    (hd₂ : d₂₁.1.parts = d₂₂.1.parts) :
    (⟨w₁₁, (p₁₁, ⟨w₂₁, (p₂₁, ⟨r₁, (d₁₁, d₂₁)⟩)⟩)⟩ :
      Σ w₁ : Fin (n + 1), Nat.Partition w₁.1 ×
        Σ w₂ : Fin (n - w₁.1 + 1), Nat.Partition w₂.1 ×
          (Σ r : Fin (n - w₁.1 - w₂.1 + 1),
            { d₁ // d₁ ∈ Nat.Partition.distincts r.1 } ×
              { d₂ // d₂ ∈ Nat.Partition.distincts (n - w₁.1 - w₂.1 - r.1) })) =
      ⟨w₁₂, (p₁₂, ⟨w₂₂, (p₂₂, ⟨r₂, (d₁₂, d₂₂)⟩)⟩)⟩ := by
  obtain rfl : w₁₁ = w₁₂ := Fin.ext hw₁
  obtain rfl : w₂₁ = w₂₂ := Fin.ext hw₂
  obtain rfl : r₁ = r₂ := Fin.ext hr
  congr 1
  exact Prod.ext (Nat.Partition.ext hp₁) (congrArg (Sigma.mk w₂₁)
    (Prod.ext (Nat.Partition.ext hp₂) (congrArg (Sigma.mk r₁)
      (Prod.ext (Subtype.ext (Nat.Partition.ext hd₁)) (Subtype.ext (Nat.Partition.ext hd₂))))))

/-- Weight-cast helper on `{ p // p ∈ Nat.Partition.distincts a }`. -/
def castDistincts {a b : ℕ} (h : a = b) (d : { p // p ∈ Nat.Partition.distincts a }) :
    { p // p ∈ Nat.Partition.distincts b } := by
  subst h; exact d

/-- Weight-cast helper on `Nat.Partition a`. -/
def castPartition {a b : ℕ} (h : a = b) (p : Nat.Partition a) : Nat.Partition b :=
  ⟨p.parts, p.parts_pos, p.parts_sum.trans h⟩

/-- Reindexing equivalence separating the non-overlined ordinary parts `(w₁, w₂)` from the
overlined distinct-part bipartition `(d₁, d₂)` in `OverpartitionPair n`. -/
def ovReindexEquiv (n : ℕ) :
    (Σ k : Fin (n + 1),
      (Σ r : Fin (k.1 + 1),
        { d // d ∈ Nat.Partition.distincts r.1 } × Nat.Partition (k.1 - r.1)) ×
      (Σ r : Fin (n - k.1 + 1),
        { d // d ∈ Nat.Partition.distincts r.1 } × Nat.Partition (n - k.1 - r.1))) ≃
    (Σ w₁ : Fin (n + 1), Nat.Partition w₁.1 ×
      Σ w₂ : Fin (n - w₁.1 + 1), Nat.Partition w₂.1 ×
        (Σ r : Fin (n - w₁.1 - w₂.1 + 1),
          { d₁ // d₁ ∈ Nat.Partition.distincts r.1 } ×
            { d₂ // d₂ ∈ Nat.Partition.distincts (n - w₁.1 - w₂.1 - r.1) })) where
  toFun s :=
    let k := s.1.1; let r₁ := s.2.1.1.1; let r₂ := s.2.2.1.1
    let hk := Nat.lt_succ_iff.mp s.1.2
    let hr₁ := Nat.lt_succ_iff.mp s.2.1.1.2
    let hr₂ := Nat.lt_succ_iff.mp s.2.2.1.2
    let w₁ : Fin (n + 1) := ⟨k - r₁, by omega⟩
    have hw₁ : w₁.1 = k - r₁ := rfl
    let w₂ : Fin (n - w₁.1 + 1) := ⟨n - k - r₂, by rw [hw₁]; omega⟩
    have hw₂ : w₂.1 = n - k - r₂ := rfl
    let r₁' : Fin (n - w₁.1 - w₂.1 + 1) := ⟨r₁, by rw [hw₂, hw₁]; omega⟩
    ⟨w₁, (s.2.1.2.2, ⟨w₂, (s.2.2.2.2, ⟨r₁',
      (s.2.1.2.1, castDistincts (by dsimp only [r₁']; rw [hw₂, hw₁]; omega) s.2.2.2.1)⟩)⟩)⟩
  invFun t :=
    let w₁ := t.1.1; let w₂ := t.2.2.1.1; let r₁ := t.2.2.2.2.1.1
    let hw₁ := Nat.lt_succ_iff.mp t.1.2
    let hw₂ := Nat.lt_succ_iff.mp t.2.2.1.2
    let hr₁ := Nat.lt_succ_iff.mp t.2.2.2.2.1.2
    let k : Fin (n + 1) := ⟨w₁ + r₁, by omega⟩
    have hk : k.1 = w₁ + r₁ := rfl
    let r₁' : Fin (k.1 + 1) := ⟨r₁, by rw [hk]; omega⟩
    let r₂' : Fin (n - k.1 + 1) := ⟨n - w₁ - w₂ - r₁, by rw [hk]; omega⟩
    ⟨k,
      (⟨r₁', (t.2.2.2.2.2.1, castPartition (by dsimp only [r₁']; rw [hk]; omega) t.2.1)⟩,
       ⟨r₂', (t.2.2.2.2.2.2, castPartition (by dsimp only [r₂']; rw [hk]; omega) t.2.2.2.1)⟩)⟩
  left_inv s := by
    rcases s with ⟨k, ⟨r₁, d₁, p₁⟩, ⟨r₂, d₂, p₂⟩⟩
    have hk := Nat.lt_succ_iff.mp k.2
    have hr₁ := Nat.lt_succ_iff.mp r₁.2
    have hr₂ := Nat.lt_succ_iff.mp r₂.2
    dsimp only
    refine ovReindex_lhs_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · dsimp only; omega
    · rfl
    · rfl
    · rfl
    · dsimp only; omega
    · have hs : ∀ {a b : ℕ} (h : a = b) (d : { p // p ∈ Nat.Partition.distincts a }),
          (castDistincts h d).1.parts = d.1.parts := fun h d ↦ by subst h; rfl
      exact hs _ d₂
    · rfl
  right_inv t := by
    rcases t with ⟨w₁, p₁, w₂, p₂, r₁, d₁, d₂⟩
    have hw₁ := Nat.lt_succ_iff.mp w₁.2
    have hw₂ := Nat.lt_succ_iff.mp w₂.2
    have hr₁ := Nat.lt_succ_iff.mp r₁.2
    dsimp only
    refine ovReindex_rhs_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · dsimp only; omega
    · rfl
    · dsimp only; omega
    · rfl
    · rfl
    · rfl
    · have hs : ∀ {a b : ℕ} (h : a = b) (d : { p // p ∈ Nat.Partition.distincts a }),
          (castDistincts h d).1.parts = d.1.parts := fun h d ↦ by subst h; rfl
      exact hs _ d₂

private def castV14Tail {a b : ℕ} (h : a = b) (x : V14Tail 0 a) : V14Tail 0 b := by
  subst h; exact x

private theorem castV14Tail_parts {a b : ℕ} (h : a = b) (x : V14Tail 0 a) :
    (castV14Tail h x).1.parts = x.1.parts := by
  subst h; rfl

private theorem castV14Tail_heq {a b : ℕ} (h : a = b) (x : V14Tail 0 a) :
    HEq (castV14Tail h x) x := by
  subst h; rfl

private theorem stdWrightRhs_sigma_eq {r : ℕ}
    {w₁ w₂ : Fin (r + 1)} (hw : w₁.1 = w₂.1)
    {p₁ : Nat.Partition w₁.1} {p₂ : Nat.Partition w₂.1} (hp : p₁.parts = p₂.parts)
    {m₁ : { m : ℕ // (m + 1).choose 2 = r - w₁.1 }}
    {m₂ : { m : ℕ // (m + 1).choose 2 = r - w₂.1 }} (hm : m₁.1 = m₂.1) :
    (⟨w₁, (p₁, m₁)⟩ :
      Σ w : Fin (r + 1), Nat.Partition w.1 × { m : ℕ // (m + 1).choose 2 = r - w.1 }) =
      ⟨w₂, (p₂, m₂)⟩ := by
  obtain rfl : w₁ = w₂ := Fin.ext hw
  exact congrArg (Sigma.mk w₁) (Prod.ext (Nat.Partition.ext hp) (Subtype.ext hm))

/-- Splitting equivalence separating `OverpartitionPair n` into the two non-overlined ordinary
partitions `(λ⁽¹⁾, λ⁽²⁾)` and the remaining bipartition into distinct parts. -/
def ovPreEquiv (n : ℕ) :
    OverpartitionPair n ≃
      (Σ w₁ : Fin (n + 1), Nat.Partition w₁.1 ×
        Σ w₂ : Fin (n - w₁.1 + 1), Nat.Partition w₂.1 ×
          (Σ r : Fin (n - w₁.1 - w₂.1 + 1),
            { d₁ // d₁ ∈ Nat.Partition.distincts r.1 } ×
              { d₂ // d₂ ∈ Nat.Partition.distincts (n - w₁.1 - w₂.1 - r.1) })) :=
  (Equiv.sigmaCongrRight fun k : Fin (n + 1) ↦
    Equiv.prodCongr (Nat.Partition.overpartitionsEquiv k.1)
      (Nat.Partition.overpartitionsEquiv (n - k.1))).trans
    (ovReindexEquiv n)

private abbrev StdWrightFun := ∀ r : ℕ,
  (Σ o : Fin (r + 1),
    { d₁ // d₁ ∈ Nat.Partition.distincts o.1 } ×
      { d₂ // d₂ ∈ Nat.Partition.distincts (r - o.1) }) ≃
    (Σ u : Fin (r + 1), Nat.Partition u.1 × { m : ℕ // (m + 1).choose 2 = r - u.1 })

private abbrev OvPreTarget (n : ℕ) :=
  Σ w₁ : Fin (n + 1), Nat.Partition w₁.1 ×
    Σ w₂ : Fin (n - w₁.1 + 1), Nat.Partition w₂.1 ×
      (Σ r : Fin (n - w₁.1 - w₂.1 + 1),
        { d₁ // d₁ ∈ Nat.Partition.distincts r.1 } ×
          { d₂ // d₂ ∈ Nat.Partition.distincts (n - w₁.1 - w₂.1 - r.1) })

private theorem ovMid_left_aux {r : ℕ}
    (f : (Σ o : Fin (r + 1),
        { d₁ // d₁ ∈ Nat.Partition.distincts o.1 } ×
          { d₂ // d₂ ∈ Nat.Partition.distincts (r - o.1) }) ≃
      (Σ u : Fin (r + 1), Nat.Partition u.1 × { m : ℕ // (m + 1).choose 2 = r - u.1 }))
    (q : Σ o : Fin (r + 1),
      { d₁ // d₁ ∈ Nat.Partition.distincts o.1 } ×
        { d₂ // d₂ ∈ Nat.Partition.distincts (r - o.1) })
    (hcast : r - (f q).1.1 = r - (f q).1.1) :
    f.symm ⟨⟨(f q).1.1, (f q).1.2⟩,
      ((partitionEquivMultiplePartsOne (f q).1.1).symm
          (partitionEquivMultiplePartsOne (f q).1.1 (f q).2.1),
        v14TailEquivChoose (r - (f q).1.1)
          (castV14Tail hcast ((v14TailEquivChoose (r - (f q).1.1)).symm (f q).2.2)))⟩ = q := by
  have h1 : (⟨⟨(f q).1.1, (f q).1.2⟩,
      ((partitionEquivMultiplePartsOne (f q).1.1).symm
          (partitionEquivMultiplePartsOne (f q).1.1 (f q).2.1),
        v14TailEquivChoose (r - (f q).1.1)
          (castV14Tail hcast ((v14TailEquivChoose (r - (f q).1.1)).symm (f q).2.2)))⟩ :
      Σ u : Fin (r + 1), Nat.Partition u.1 × { m : ℕ // (m + 1).choose 2 = r - u.1 }) = f q := by
    refine stdWrightRhs_sigma_eq rfl ?_ ?_
    · exact congrArg Nat.Partition.parts
        ((partitionEquivMultiplePartsOne (f q).1.1).left_inv (f q).2.1)
    · change (castV14Tail hcast
          ((v14TailEquivChoose (r - (f q).1.1)).symm (f q).2.2)).1.parts.card = (f q).2.2.1
      rw [castV14Tail_parts]
      exact congrArg Subtype.val ((v14TailEquivChoose (r - (f q).1.1)).apply_symm_apply (f q).2.2)
  exact (congrArg f.symm h1).trans (f.left_inv q)

private theorem ovMid_sigma_ext {n : ℕ}
    {w₁₁ w₁₂ : Fin (n + 1)} (hw₁ : w₁₁.1 = w₁₂.1)
    {p₁₁ : Nat.Partition w₁₁.1} {p₁₂ : Nat.Partition w₁₂.1} (hp₁ : p₁₁.parts = p₁₂.parts)
    {w₂₁ : Fin (n - w₁₁.1 + 1)} {w₂₂ : Fin (n - w₁₂.1 + 1)} (hw₂ : w₂₁.1 = w₂₂.1)
    {p₂₁ : Nat.Partition w₂₁.1} {p₂₂ : Nat.Partition w₂₂.1} (hp₂ : p₂₁.parts = p₂₂.parts)
    {q₁ : Σ r : Fin (n - w₁₁.1 - w₂₁.1 + 1),
      { d₁ // d₁ ∈ Nat.Partition.distincts r.1 } ×
        { d₂ // d₂ ∈ Nat.Partition.distincts (n - w₁₁.1 - w₂₁.1 - r.1) }}
    {q₂ : Σ r : Fin (n - w₁₂.1 - w₂₂.1 + 1),
      { d₁ // d₁ ∈ Nat.Partition.distincts r.1 } ×
        { d₂ // d₂ ∈ Nat.Partition.distincts (n - w₁₂.1 - w₂₂.1 - r.1) }}
    (hq : HEq q₁ q₂) :
    (⟨w₁₁, (p₁₁, ⟨w₂₁, (p₂₁, q₁)⟩)⟩ : OvPreTarget n) = ⟨w₁₂, (p₁₂, ⟨w₂₂, (p₂₂, q₂)⟩)⟩ := by
  obtain rfl : w₁₁ = w₁₂ := Fin.ext hw₁
  obtain rfl : w₂₁ = w₂₂ := Fin.ext hw₂
  exact congrArg (Sigma.mk w₁₁) (Prod.ext (Nat.Partition.ext hp₁)
    (congrArg (Sigma.mk w₂₁) (Prod.ext (Nat.Partition.ext hp₂) (eq_of_heq hq))))

private theorem ovTailFun_heq {tw₁ tw₂ : Fin 1 → ℕ} (htw : tw₁ = tw₂)
    (f₁ : ∀ i : Fin 1, V14Tail i (tw₁ i)) (f₂ : ∀ i : Fin 1, V14Tail i (tw₂ i))
    (hf : HEq (f₁ 0) (f₂ 0)) : HEq f₁ f₂ := by
  subst htw
  exact heq_of_eq (funext fun i ↦ by obtain rfl : i = 0 := Fin.eq_zero i; exact eq_of_heq hf)

private noncomputable def ovToFun (n : ℕ) (f : StdWrightFun) (s : OvPreTarget n) :
    VElement 1 1 V14Tail n :=
  let w₁ := s.1.1; let w₂ := s.2.2.1.1
  let w := f (n - w₁ - w₂) s.2.2.2.2
  let w₃ := w.1.1
  { headWeights
      | 0 => w₁
      | 1 => w₂
      | 2 => w₃
    tailWeights := fun _ ↦ n - w₁ - w₂ - w₃
    sum_weights := by
      have h1 := Nat.lt_succ_iff.mp s.1.2
      have h2 := Nat.lt_succ_iff.mp s.2.2.1.2
      have h3 := Nat.lt_succ_iff.mp w.1.2
      rw [Fin.sum_univ_three, Fin.sum_univ_one]; dsimp only; omega
    head
      | ⟨0, _⟩ => partitionEquivMultiplePartsOne w₁ s.2.1
      | ⟨1, _⟩ => partitionEquivMultiplePartsOne w₂ s.2.2.2.1
      | ⟨2, _⟩ => partitionEquivMultiplePartsOne w₃ w.2.1
    tail := fun _ ↦ (v14TailEquivChoose (n - w₁ - w₂ - w₃)).symm w.2.2 }

private noncomputable def ovInvFun (n : ℕ) (f : StdWrightFun) (v : VElement 1 1 V14Tail n) :
    OvPreTarget n :=
  have hsum : v.headWeights 0 + v.headWeights 1 + v.headWeights 2 + v.tailWeights 0 = n := by
    have hw := v.sum_weights; rw [Fin.sum_univ_three, Fin.sum_univ_one] at hw; exact hw
  let w₁ : Fin (n + 1) := ⟨v.headWeights 0, by omega⟩
  let w₂ : Fin (n - w₁.1 + 1) := ⟨v.headWeights 1, by dsimp only [w₁]; omega⟩
  let r := n - w₁.1 - w₂.1
  let w₃ : Fin (r + 1) := ⟨v.headWeights 2, by dsimp only [r, w₁, w₂]; omega⟩
  let t : V14Tail 0 (r - w₃.1) :=
    castV14Tail (by dsimp only [r, w₁, w₂, w₃]; omega) (v.tail 0)
  let u := (f r).symm
    ⟨w₃, ((partitionEquivMultiplePartsOne w₃.1).symm (v.head 2), v14TailEquivChoose _ t)⟩
  ⟨w₁, ((partitionEquivMultiplePartsOne w₁.1).symm (v.head 0),
    ⟨w₂, ((partitionEquivMultiplePartsOne w₂.1).symm (v.head 1), u)⟩)⟩

private theorem ovToFun_head_zero (n : ℕ) (f : StdWrightFun) (s : OvPreTarget n) :
    ((ovToFun n f s).head 0).1.parts = s.2.1.parts := rfl

private theorem ovToFun_head_one (n : ℕ) (f : StdWrightFun) (s : OvPreTarget n) :
    ((ovToFun n f s).head 1).1.parts = s.2.2.2.1.parts := rfl

private theorem ovLeft (n : ℕ) (f : StdWrightFun) (s : OvPreTarget n) :
    ovInvFun n f (ovToFun n f s) = s := by
  rcases s with ⟨w₁, p₁, w₂, p₂, q⟩
  refine ovMid_sigma_ext ?_ ?_ ?_ ?_ ?_
  · rfl
  · exact Nat.Partition.ext_iff.mp ((partitionEquivMultiplePartsOne w₁.1).left_inv p₁)
  · rfl
  · exact Nat.Partition.ext_iff.mp ((partitionEquivMultiplePartsOne w₂.1).left_inv p₂)
  · exact heq_of_eq (ovMid_left_aux (f (n - w₁.1 - w₂.1)) q rfl)

private theorem ovRight (n : ℕ) (f : StdWrightFun) (v : VElement 1 1 V14Tail n) :
    ovToFun n f (ovInvFun n f v) = v := by
  have hsum : v.headWeights 0 + v.headWeights 1 + v.headWeights 2 + v.tailWeights 0 = n := by
    have hw := v.sum_weights; rw [Fin.sum_univ_three, Fin.sum_univ_one] at hw; exact hw
  let w₁ : Fin (n + 1) := ⟨v.headWeights 0, by omega⟩
  let w₂ : Fin (n - w₁.1 + 1) := ⟨v.headWeights 1, by dsimp only [w₁]; omega⟩
  let r := n - w₁.1 - w₂.1
  let w₃ : Fin (r + 1) := ⟨v.headWeights 2, by dsimp only [r, w₁, w₂]; omega⟩
  let t : V14Tail 0 (r - w₃.1) :=
    castV14Tail (by dsimp only [r, w₁, w₂, w₃]; omega) (v.tail 0)
  let rhs : Σ u : Fin (r + 1), Nat.Partition u.1 × { m : ℕ // (m + 1).choose 2 = r - u.1 } :=
    ⟨w₃, ((partitionEquivMultiplePartsOne w₃.1).symm (v.head 2), v14TailEquivChoose _ t)⟩
  let w := f r ((f r).symm rhs)
  have happ : w = rhs := (f r).apply_symm_apply rhs
  have hhw : w.1.1 = v.headWeights 2 := congrArg (fun z ↦ z.1.1) happ
  have htw_eq : r - v.headWeights 2 = v.tailWeights 0 := by dsimp only [r, w₁, w₂]; omega
  refine VElement.eq_of_head_parts_eq (fun i ↦ ?_) ?_ ?_
  · rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h | h | h
    · obtain rfl : i = 0 := Fin.ext h
      change (partitionEquivMultiplePartsOne (v.headWeights 0)
        ((partitionEquivMultiplePartsOne (v.headWeights 0)).symm (v.head 0))).1.parts =
          (v.head 0).1.parts
      exact congrArg (fun p : MultipleParts 1 (v.headWeights 0) ↦ p.1.parts)
        ((partitionEquivMultiplePartsOne (v.headWeights 0)).apply_symm_apply (v.head 0))
    · obtain rfl : i = 1 := Fin.ext h
      change (partitionEquivMultiplePartsOne (v.headWeights 1)
        ((partitionEquivMultiplePartsOne (v.headWeights 1)).symm (v.head 1))).1.parts =
          (v.head 1).1.parts
      exact congrArg (fun p : MultipleParts 1 (v.headWeights 1) ↦ p.1.parts)
        ((partitionEquivMultiplePartsOne (v.headWeights 1)).apply_symm_apply (v.head 1))
    · obtain rfl : i = 2 := Fin.ext h
      change (partitionEquivMultiplePartsOne w.1.1 w.2.1).1.parts = (v.head 2).1.parts
      rw [partitionEquivMultiplePartsOne_parts]
      have hgen : ∀ z, z = rhs → z.2.1.parts = (v.head 2).1.parts := fun z hz ↦ by
        subst hz
        exact congrArg (fun p : MultipleParts 1 w₃.1 ↦ p.1.parts)
          ((partitionEquivMultiplePartsOne w₃.1).apply_symm_apply (v.head 2))
      exact hgen w happ
  · funext i; obtain rfl : i = 0 := Fin.eq_zero i
    change n - w₁.1 - w₂.1 - w.1.1 = v.tailWeights 0
    rw [hhw]; exact htw_eq
  · have htw : (fun _ : Fin 1 ↦ n - w₁.1 - w₂.1 - w.1.1) = v.tailWeights := funext fun i ↦ by
      obtain rfl : i = 0 := Fin.eq_zero i; rw [hhw]; exact htw_eq
    have hgen : ∀ z (hz : z = rhs),
        HEq ((v14TailEquivChoose _).symm z.2.2) (v.tail 0) := fun z hz ↦ by
      subst hz; dsimp only [rhs]; rw [(v14TailEquivChoose _).symm_apply_apply t]
      exact castV14Tail_heq (by dsimp only [r, w₁, w₂, w₃]; omega) (v.tail 0)
    exact ovTailFun_heq htw _ v.tail (hgen w happ)

/-- Equivalence applying `standardWrightEquiv` on the distinct-part bipartition and assembling into
`VElement 1 1 V14Tail n`. -/
noncomputable def ovMidToV (n : ℕ) :
    (Σ w₁ : Fin (n + 1), Nat.Partition w₁.1 ×
      Σ w₂ : Fin (n - w₁.1 + 1), Nat.Partition w₂.1 ×
        (Σ r : Fin (n - w₁.1 - w₂.1 + 1),
          { d₁ // d₁ ∈ Nat.Partition.distincts r.1 } ×
            { d₂ // d₂ ∈ Nat.Partition.distincts (n - w₁.1 - w₂.1 - r.1) })) ≃
      VElement 1 1 V14Tail n where
  toFun := ovToFun n standardWrightEquiv
  invFun := ovInvFun n standardWrightEquiv
  left_inv := ovLeft n standardWrightEquiv
  right_inv := ovRight n standardWrightEquiv

private theorem ovMidToV_head_zero (n : ℕ) (s : OvPreTarget n) :
    ((ovMidToV n s).head 0).1.parts = s.2.1.parts :=
  ovToFun_head_zero n standardWrightEquiv s

private theorem ovMidToV_head_one (n : ℕ) (s : OvPreTarget n) :
    ((ovMidToV n s).head 1).1.parts = s.2.2.2.1.parts :=
  ovToFun_head_one n standardWrightEquiv s

/-- The bijection $\Lambda_o : \overline{\mathcal{P}}_{-2}^n \to V_{1,4}^n$ into `VElement 1 1
V14Tail n`: each overpartition yields its non-overlined ordinary partition ($\lambda^{(1)}$ and
$\lambda^{(2)}$), while the two overlined distinct-part components transform via the standard
Wright bijection `standardWrightEquiv` into an ordinary partition $\lambda^{(3)}$ and a staircase
partition $\lambda^{(4)}$. -/
noncomputable def lambdaOverpartitionEquiv (n : ℕ) :
    OverpartitionPair n ≃ VElement 1 1 V14Tail n :=
  (ovPreEquiv n).trans (ovMidToV n)

/-- First head-partition parts under `lambdaOverpartitionEquiv`. -/
@[simp, grind =]
theorem lambdaOverpartitionEquiv_head_zero_parts (n : ℕ) (x : OverpartitionPair n) :
    ((lambdaOverpartitionEquiv n x).head 0).1.parts = x.2.1.1.1.parts - x.2.1.1.2.val := by
  rw [lambdaOverpartitionEquiv, Equiv.trans_apply, ovMidToV_head_zero]
  dsimp only [ovPreEquiv, Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Equiv.prodCongr_apply,
    Prod.map_apply, ovReindexEquiv, Equiv.coe_fn_mk]
  exact Nat.Partition.overpartitionsEquiv_apply_snd_snd_parts x.1.1 x.2.1

/-- Second head-partition parts under `lambdaOverpartitionEquiv`. -/
@[simp, grind =]
theorem lambdaOverpartitionEquiv_head_one_parts (n : ℕ) (x : OverpartitionPair n) :
    ((lambdaOverpartitionEquiv n x).head 1).1.parts = x.2.2.1.1.parts - x.2.2.1.2.val := by
  rw [lambdaOverpartitionEquiv, Equiv.trans_apply, ovMidToV_head_one]
  dsimp only [ovPreEquiv, Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Equiv.prodCongr_apply,
    Prod.map_apply, ovReindexEquiv, Equiv.coe_fn_mk]
  exact Nat.Partition.overpartitionsEquiv_apply_snd_snd_parts (n - x.1.1) x.2.2

/-- Orbit decomposition of $\overline{\mathcal{P}}_{-2}^{3n+2}$ into `3`-element orbits with
pairwise distinct $V_R$-ranks modulo `3`. -/
theorem overpartition_pair_orbits_mod_three (n : ℕ) :
    ∃ P : Finpartition (Finset.univ : Finset (OverpartitionPair (3 * n + 2))),
      ∃ T : OverpartitionPair (3 * n + 2) ≃ OverpartitionPair (3 * n + 2),
        (∀ x, T (T (T x)) = x) ∧
        P.parts.card = Fintype.card (OverpartitionPair (3 * n + 2)) / 3 ∧
        ∀ O ∈ P.parts, O.card = 3 ∧
          (O.image (fun x ↦ (vrRank (lambdaOverpartitionEquiv (3 * n + 2)) x : ZMod 3))).card =
            3 ∧
          ∀ x ∈ O, O = {x, T x, T (T x)} :=
  hlw_zz_orbits (lambdaOverpartitionEquiv (3 * n + 2)) staircase_sum_mod_three_ne_two

/-- Ramanujan-type congruence $\overline{p}_{-2}(3n + 2) \equiv 0 \pmod{3}$. -/
theorem overpartition_pair_congruence_mod_three (n : ℕ) :
    3 ∣ Fintype.card (OverpartitionPair (3 * n + 2)) :=
  hlw_zz_congruence (lambdaOverpartitionEquiv (3 * n + 2)) staircase_sum_mod_three_ne_two

/-- Residue form of `overpartition_pair_congruence_mod_three`. -/
theorem overpartition_pair_congruence_mod_three_mod (n : ℕ) :
    Fintype.card (OverpartitionPair (3 * n + 2)) % 3 = 0 :=
  hlw_zz_congruence_mod (lambdaOverpartitionEquiv (3 * n + 2)) staircase_sum_mod_three_ne_two

/-- Equidistribution of the $V_R$-rank modulo `3` on $\overline{\mathcal{P}}_{-2}^{3n+2}$. -/
theorem overpartition_pair_equidistribution_mod_three (n : ℕ) (c : ZMod 3) :
    Fintype.card { x : OverpartitionPair (3 * n + 2) //
        (vrRank (lambdaOverpartitionEquiv (3 * n + 2)) x : ZMod 3) = c } =
      Fintype.card (OverpartitionPair (3 * n + 2)) / 3 :=
  hlw_zz_equidistribution (lambdaOverpartitionEquiv (3 * n + 2)) staircase_sum_mod_three_ne_two c

/-- Convolution cardinality formula for `Fintype.card (OverpartitionPair n)` via
`Nat.Partition.overpartitionCount`. -/
theorem card_overpartitionPair (n : ℕ) :
    Fintype.card (OverpartitionPair n) =
      ∑ k ∈ Finset.range (n + 1),
        Nat.Partition.overpartitionCount k * Nat.Partition.overpartitionCount (n - k) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_coe, ← Nat.Partition.overpartitionCount_def]
  exact Fin.sum_univ_eq_sum_range
    (fun k ↦ Nat.Partition.overpartitionCount k * Nat.Partition.overpartitionCount (n - k))
    (n + 1)

/-- Exact count of $\overline{\mathcal{P}}_{-2}^2$: $\overline{p}_{-2}(2) = 12$. -/
theorem overpartition_pair_card_two : Fintype.card (OverpartitionPair 2) = 12 := by
  rw [card_overpartitionPair, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [Nat.Partition.overpartitionCount_zero, Nat.Partition.overpartitionCount_one,
    Nat.Partition.overpartitionCount_two]

/-- Non-vacuous intended-domain witness for $\overline{\mathcal{P}}_{-2}^2$ ($3 \cdot 0 + 2 = 2$):
nonempty with `12 = 4 * 3` elements, and each residue class of $r_V \pmod{3}$ has size `4`. -/
theorem overpartition_pair_nonvacuous_two (c : ZMod 3) :
    0 < Fintype.card (OverpartitionPair 2) ∧
      Fintype.card (OverpartitionPair 2) = 4 * 3 ∧
      Fintype.card { x : OverpartitionPair 2 //
        (vrRank (lambdaOverpartitionEquiv 2) x : ZMod 3) = c } = 4 := by
  have h12 : Fintype.card (OverpartitionPair 2) = 12 := overpartition_pair_card_two
  have heq := overpartition_pair_equidistribution_mod_three 0 c
  rw [show 3 * 0 + 2 = 2 from rfl, h12] at heq
  exact ⟨by omega, by omega, heq⟩

end Papers.arxiv_2103_02135

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianrui Xie, "On Symmetric Invertible
   Binary Pairing Functions", arXiv:2105.10752 (v1, 2021-05-22),
   https://arxiv.org/abs/2105.10752. Original paper copyright (c) 2021 Jianrui Xie, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode; Section 5). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2105_10752.Defs

/-!
# Canonical Enumeration of the Ordered Pair Sector `S_O`

This module formalizes Definition 4 (the canonical ordered sector
`S_O = {(x, y) ∈ ℕ+ × ℕ+ | y ≤ x}`),
the order-iso characterization of Definition 5 (`IsBinaryStrictlyMonotone`), and the symmetric
sector partition `S_U = S_O ∪ S-S_O` from Definition 6 of Jianrui Xie,
*On Symmetric Invertible Binary Pairing Functions* (`arXiv:2105.10752v1`, 2021-05-22).

## Main declarations

* `Papers.arxiv_2105_10752.diagSlice_subset_orderedPairSet`,
  `Papers.arxiv_2105_10752.diagSliceOrderedSubset`,
  `Papers.arxiv_2105_10752.diagSliceOrderEmbedding`,
  `Papers.arxiv_2105_10752.mem_orderedPairSet_iff_mem_diagSlice`: order-compatible embedding of
  each antidiagonal slice `S_i` into `S_O`.
* `Papers.arxiv_2105_10752.orderedPairNext`, `Papers.arxiv_2105_10752.orderedPairEnum`,
  `Papers.arxiv_2105_10752.orderedPairOrderIso`,
  `Papers.arxiv_2105_10752.orderedPairOrderIso_cond3`,
  `Papers.arxiv_2105_10752.orderedPairOrderIso_cond4`,
  `Papers.arxiv_2105_10752.orderedPairOrderIso_unique`,
  `Papers.arxiv_2105_10752.orderedPairSet_infinite`: canonical 1-based successor-step
  enumeration of `S_O`, slice and cross-slice monotonicity, uniqueness, and infinitude.
* `Papers.arxiv_2105_10752.isBinaryStrictlyMonotone_iff_orderIso`: order-isomorphism form of
  `IsBinaryStrictlyMonotone`.
* `Papers.arxiv_2105_10752.orderedPairSet_union_symmetricSet`,
  `Papers.arxiv_2105_10752.orderedPairSwapEquiv`: partition `S_U = S_O ∪ S-S_O` and coordinate
  swap bijection `S_O ≃ S-S_O`.

## Source correspondence

* `20210522.tex` (`arXiv:2105.10752v1`):
  - Section 2, ``: `diagSlice_subset_orderedPairSet`,
    `diagSliceOrderedSubset`, `diagSliceOrderEmbedding`, `mem_orderedPairSet_iff_mem_diagSlice`,
    `orderedPairNext`, `orderedPairEnum`, `orderedPairOrderIso`, `orderedPairOrderIso_cond3`,
    `orderedPairOrderIso_cond4`, `orderedPairOrderIso_unique`, `orderedPairSet_infinite`
  - Section 2, ``: `isBinaryStrictlyMonotone_iff_orderIso`
  - Section 2, ``: `orderedPairSet_union_symmetricSet`, `orderedPairSwapEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_10752

open Function

/-! ### Slice embeddings and canonical enumeration of `S_O` -/

/-- Every antidiagonal slice `diagSlice i` is contained in `orderedPairSet`. -/
theorem diagSlice_subset_orderedPairSet (i : ℕ+) : diagSlice i ⊆ orderedPairSet :=
  fun _ hp ↦ hp.2

/-- Antidiagonal slice `diagSlice i` packaged as an ordered subset of `orderedPairSet`. -/
@[expose]
def diagSliceOrderedSubset (i : ℕ+) : OrderedSubset orderedPairSet where
  carrier := diagSlice i
  subset_mem := diagSlice_subset_orderedPairSet i
  order := instLinearOrderLexDiagSlice i

@[simp]
theorem diagSliceOrderedSubset_carrier (i : ℕ+) :
    (diagSliceOrderedSubset i).carrier = diagSlice i := by
  rfl

/-- Order field of `diagSliceOrderedSubset i`. -/
theorem diagSliceOrderedSubset_order (i : ℕ+) :
    (diagSliceOrderedSubset i).order = instLinearOrderLexDiagSlice i := by
  rfl

/-- Order-preserving inclusion `Lex (diagSlice i) ↪o Lex orderedPairSet`. -/
def diagSliceOrderEmbedding (i : ℕ+) : Lex (diagSlice i) ↪o Lex orderedPairSet where
  toFun p := toLex ⟨(ofLex p).1, (ofLex p).2.2⟩
  inj' _ _ h :=
    toLex.injective (Subtype.ext (congrArg (fun x : Lex orderedPairSet ↦ (ofLex x).1) h))
  map_rel_iff' {p q} := by
    change toLex (⟨(ofLex p).1, (ofLex p).2.2⟩ : orderedPairSet) ≤
        toLex ⟨(ofLex q).1, (ofLex q).2.2⟩ ↔ p ≤ q
    rw [orderedPairSet_le_iff, diagSlice_le_iff]
    dsimp
    rw [(ofLex p).2.1, (ofLex q).2.1]
    simp

/-- Evaluation of `diagSliceOrderEmbedding i`. -/
@[simp, grind =]
theorem coe_diagSliceOrderEmbedding_apply (i : ℕ+) (p : Lex (diagSlice i)) :
    (ofLex (diagSliceOrderEmbedding i p)).1 = (ofLex p).1 := by
  rfl

/-- Membership in `orderedPairSet` is equivalent to membership in the slice
`diagSlice (p.1 + p.2)`. -/
theorem mem_orderedPairSet_iff_mem_diagSlice {p : ℕ+ × ℕ+} :
    p ∈ orderedPairSet ↔ p ∈ diagSlice (p.1 + p.2) :=
  ⟨fun h ↦ ⟨rfl, h⟩, fun h ↦ h.2⟩

/-- Immediate successor step on `Lex orderedPairSet` along the diagonal ordering: advances within
`S_{x+y}` via `(x, y) ↦ (x - 1, y + 1)` when `y + 2 ≤ x`, and otherwise jumps to `(x + y, 1)`
at the start of `S_{x+y+1}`. -/
def orderedPairNext (p : Lex orderedPairSet) : Lex orderedPairSet :=
  if h : ((ofLex p).1.2 : ℕ) + 2 ≤ (ofLex p).1.1 then
    toLex ⟨((⟨((ofLex p).1.1 : ℕ) - 1, by omega⟩ : ℕ+), (ofLex p).1.2 + 1),
      (PNat.coe_le_coe _ _).mp (by
        change ((ofLex p).1.2 : ℕ) + 1 ≤ ((ofLex p).1.1 : ℕ) - 1
        omega)⟩
  else
    toLex ⟨((ofLex p).1.1 + (ofLex p).1.2, 1), mem_orderedPairSet.mpr one_le⟩

/-- Within-slice step formula for `orderedPairNext` when `y + 2 ≤ x`. -/
theorem orderedPairNext_of_le {p : Lex orderedPairSet}
    (h : ((ofLex p).1.2 : ℕ) + 2 ≤ (ofLex p).1.1) :
    orderedPairNext p =
      toLex ⟨((⟨((ofLex p).1.1 : ℕ) - 1, by omega⟩ : ℕ+), (ofLex p).1.2 + 1),
        (PNat.coe_le_coe _ _).mp (by
          change ((ofLex p).1.2 : ℕ) + 1 ≤ ((ofLex p).1.1 : ℕ) - 1
          omega)⟩ := by
  simp [orderedPairNext, h]

/-- Cross-slice step formula for `orderedPairNext` at the end of `S_{x+y}`. -/
theorem orderedPairNext_of_not_le {p : Lex orderedPairSet}
    (h : ¬ ((ofLex p).1.2 : ℕ) + 2 ≤ (ofLex p).1.1) :
    orderedPairNext p =
      toLex ⟨((ofLex p).1.1 + (ofLex p).1.2, 1), mem_orderedPairSet.mpr one_le⟩ := by
  simp [orderedPairNext, h]

/-- `orderedPairNext p` strictly succeeds `p` in `Lex orderedPairSet`. -/
theorem lt_orderedPairNext (p : Lex orderedPairSet) : p < orderedPairNext p := by
  rw [orderedPairSet_lt_iff]
  dsimp [orderedPairNext]
  split_ifs with h
  · right
    refine ⟨PNat.eq ?_, (PNat.coe_lt_coe _ _).mp ?_⟩
    · change ((ofLex p).1.1 : ℕ) + (ofLex p).1.2 = (((ofLex p).1.1 : ℕ) - 1) + ((ofLex p).1.2 + 1)
      omega
    · change ((ofLex p).1.2 : ℕ) < ((ofLex p).1.2 : ℕ) + 1
      omega
  · left
    refine (PNat.coe_lt_coe _ _).mp ?_
    change ((ofLex p).1.1 : ℕ) + (ofLex p).1.2 < ((ofLex p).1.1 : ℕ) + (ofLex p).1.2 + 1
    omega

/-- Zero-based iteration of `orderedPairNext` starting from `(1, 1)`. -/
def orderedPairStepNat : ℕ → Lex orderedPairSet
  | 0 => toLex ⟨(1, 1), show (1 : ℕ+) ≤ 1 from le_rfl⟩
  | n + 1 => orderedPairNext (orderedPairStepNat n)

/-- Canonical 1-based enumeration `ℕ+ → Lex orderedPairSet` obtained by iterating `orderedPairNext`
starting from `(1, 1)`. -/
def orderedPairEnum (k : ℕ+) : Lex orderedPairSet :=
  orderedPairStepNat ((k : ℕ) - 1)

@[simp, grind =]
theorem orderedPairEnum_one :
    orderedPairEnum 1 = toLex ⟨(1, 1), show (1 : ℕ+) ≤ 1 from le_rfl⟩ := by
  rfl

/-- Successor recurrence `orderedPairEnum (k + 1) = orderedPairNext (orderedPairEnum k)`. -/
theorem orderedPairEnum_succ (k : ℕ+) :
    orderedPairEnum (k + 1) = orderedPairNext (orderedPairEnum k) := by
  have hk : 1 ≤ (k : ℕ) := k.pos
  have h : ((k + 1 : ℕ+) : ℕ) - 1 = ((k : ℕ) - 1) + 1 := by
    rw [PNat.add_coe, PNat.one_coe]
    omega
  simp only [orderedPairEnum, h]
  rfl

private theorem orderedPairStepNat_strictMono : StrictMono orderedPairStepNat := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  exact lt_orderedPairNext (orderedPairStepNat n)

/-- `orderedPairEnum` is strictly monotone on `ℕ+`. -/
theorem strictMono_orderedPairEnum : StrictMono orderedPairEnum := by
  intro a b hab
  have ha : 1 ≤ (a : ℕ) := a.pos
  have hb : 1 ≤ (b : ℕ) := b.pos
  have hcoe : (a : ℕ) < b := (PNat.coe_lt_coe a b).mpr hab
  exact orderedPairStepNat_strictMono (by omega)

private theorem orderedPairStepNat_surjective : Surjective orderedPairStepNat := by
  have hwell : ∀ bound (p : Lex orderedPairSet),
      ((ofLex p).1.1 : ℕ) + (ofLex p).1.2 ≤ bound → ∃ n, orderedPairStepNat n = p := by
    intro bound
    induction bound with
    | zero =>
      intro p hp
      have hx : 1 ≤ ((ofLex p).1.1 : ℕ) := (ofLex p).1.1.pos
      have hy : 1 ≤ ((ofLex p).1.2 : ℕ) := (ofLex p).1.2.pos
      omega
    | succ s ih =>
      intro p hsum
      have hy_ind : ∀ y_bound (q : Lex orderedPairSet),
          ((ofLex q).1.1 : ℕ) + (ofLex q).1.2 = s + 1 → ((ofLex q).1.2 : ℕ) ≤ y_bound →
          ∃ n, orderedPairStepNat n = q := by
        intro y_bound
        induction y_bound with
        | zero =>
          intro q _ hy
          have hq : 1 ≤ ((ofLex q).1.2 : ℕ) := (ofLex q).1.2.pos
          omega
        | succ y ihy =>
          intro q hqsum hqy
          rcases eq_or_lt_of_le hqy with hqeq | hqlt
          · rcases Nat.eq_or_lt_of_le (ofLex q).1.2.pos with hy1 | hy1
            · rw [← hy1] at hqeq
              have hq1 : ((ofLex q).1.1 : ℕ) = s := by omega
              rcases Nat.lt_or_ge s 2 with hs2 | hs2
              · have hs1 : s = 1 := by
                  have := (ofLex q).1.1.pos
                  omega
                refine ⟨0, ofLex.injective (Subtype.ext (Prod.ext (PNat.eq ?_) (PNat.eq ?_)))⟩
                · change 1 = ((ofLex q).1.1 : ℕ)
                  omega
                · change 1 = ((ofLex q).1.2 : ℕ)
                  omega
              · let prev : Lex orderedPairSet :=
                  toLex ⟨((⟨s - s / 2, by omega⟩ : ℕ+), (⟨s / 2, by omega⟩ : ℕ+)),
                    (PNat.coe_le_coe _ _).mp (by change s / 2 ≤ s - s / 2; omega)⟩
                obtain ⟨n, hn⟩ := ih prev (by
                  change (s - s / 2) + (s / 2) ≤ s
                  omega)
                refine ⟨n + 1, ?_⟩
                change orderedPairNext (orderedPairStepNat n) = q
                rw [hn]
                have hneg : ¬ (((ofLex prev).1.2 : ℕ) + 2 ≤ (ofLex prev).1.1) := by
                  change ¬ (s / 2 + 2 ≤ s - s / 2)
                  omega
                rw [orderedPairNext_of_not_le hneg]
                apply ofLex.injective
                apply Subtype.ext
                apply Prod.ext <;> apply PNat.eq
                · change (s - s / 2) + (s / 2) = ((ofLex q).1.1 : ℕ)
                  omega
                · change 1 = ((ofLex q).1.2 : ℕ)
                  omega
            · let prev : Lex orderedPairSet :=
                toLex ⟨((ofLex q).1.1 + 1, (⟨((ofLex q).1.2 : ℕ) - 1, by omega⟩ : ℕ+)),
                  (PNat.coe_le_coe _ _).mp (by
                    have hqle : ((ofLex q).1.2 : ℕ) ≤ (ofLex q).1.1 :=
                      (PNat.coe_le_coe _ _).mpr (ofLex q).2
                    change ((ofLex q).1.2 : ℕ) - 1 ≤ ((ofLex q).1.1 : ℕ) + 1
                    omega)⟩
              obtain ⟨n, hn⟩ := ihy prev
                (by
                  change ((ofLex q).1.1 : ℕ) + 1 + (((ofLex q).1.2 : ℕ) - 1) = s + 1
                  omega)
                (by
                  change ((ofLex q).1.2 : ℕ) - 1 ≤ y
                  omega)
              refine ⟨n + 1, ?_⟩
              change orderedPairNext (orderedPairStepNat n) = q
              rw [hn]
              have hpos_cond : ((ofLex prev).1.2 : ℕ) + 2 ≤ (ofLex prev).1.1 := by
                have hqle : ((ofLex q).1.2 : ℕ) ≤ (ofLex q).1.1 :=
                  (PNat.coe_le_coe _ _).mpr (ofLex q).2
                change (((ofLex q).1.2 : ℕ) - 1) + 2 ≤ ((ofLex q).1.1 : ℕ) + 1
                omega
              rw [orderedPairNext_of_le hpos_cond]
              apply ofLex.injective
              apply Subtype.ext
              apply Prod.ext <;> apply PNat.eq
              · change ((ofLex q).1.1 : ℕ) + 1 - 1 = ((ofLex q).1.1 : ℕ)
                omega
              · change (((ofLex q).1.2 : ℕ) - 1) + 1 = ((ofLex q).1.2 : ℕ)
                omega
          · exact ihy q hqsum (by omega)
      rcases lt_or_eq_of_le hsum with hlt | heq
      · exact ih p (by omega)
      · exact hy_ind ((ofLex p).1.2 : ℕ) p heq le_rfl
  intro p
  exact hwell (((ofLex p).1.1 : ℕ) + (ofLex p).1.2) p le_rfl

/-- `orderedPairEnum : ℕ+ → Lex orderedPairSet` is surjective. -/
theorem surjective_orderedPairEnum : Surjective orderedPairEnum := by
  intro p
  obtain ⟨n, hn⟩ := orderedPairStepNat_surjective p
  exact ⟨⟨n + 1, Nat.succ_pos _⟩, by simpa [orderedPairEnum] using hn⟩

/-- `orderedPairEnum` as an order isomorphism `ℕ+ ≃o Lex orderedPairSet`. -/
noncomputable def orderedPairOrderIso : ℕ+ ≃o Lex orderedPairSet :=
  strictMono_orderedPairEnum.orderIsoOfSurjective orderedPairEnum surjective_orderedPairEnum

@[simp, grind =]
theorem orderedPairOrderIso_apply (k : ℕ+) : orderedPairOrderIso k = orderedPairEnum k := by
  rfl

/-- Within-slice monotonicity of `orderedPairOrderIso`: for pairs in the same antidiagonal slice
`diagSlice a`, increasing second coordinate implies increasing enumeration index. -/
theorem orderedPairOrderIso_cond3 {a : ℕ+} {p₁ p₂ : ℕ+ × ℕ+}
    (h₁ : p₁ ∈ diagSlice a) (h₂ : p₂ ∈ diagSlice a) {m n : ℕ+}
    (hm : (ofLex (orderedPairOrderIso m)).1 = p₁) (hn : (ofLex (orderedPairOrderIso n)).1 = p₂)
    (hy : p₁.2 < p₂.2) :
    m < n := by
  rw [← orderedPairOrderIso.lt_iff_lt, orderedPairSet_lt_iff, hm, hn]
  exact Or.inr ⟨h₁.1.trans h₂.1.symm, hy⟩

/-- Cross-slice monotonicity of `orderedPairOrderIso`: pairs in `diagSlice a` precede pairs in
`diagSlice b` whenever `a < b`. -/
theorem orderedPairOrderIso_cond4 {a b : ℕ+} {p₁ p₂ : ℕ+ × ℕ+}
    (h₁ : p₁ ∈ diagSlice a) (h₂ : p₂ ∈ diagSlice b) {m n : ℕ+}
    (hm : (ofLex (orderedPairOrderIso m)).1 = p₁) (hn : (ofLex (orderedPairOrderIso n)).1 = p₂)
    (hab : a < b) :
    m < n := by
  rw [← orderedPairOrderIso.lt_iff_lt, orderedPairSet_lt_iff, hm, hn]
  exact Or.inl (by rw [h₁.1, h₂.1]; exact hab)

/-- Order-theoretic uniqueness of `S_O`: any bijection `e : ℕ+ ≃ Lex orderedPairSet` preserving
within-slice second-coordinate order and cross-slice antidiagonal order equals
`orderedPairOrderIso.toEquiv`. -/
theorem orderedPairOrderIso_unique (e : ℕ+ ≃ Lex orderedPairSet)
    (h3 : ∀ {a : ℕ+} {p₁ p₂ : ℕ+ × ℕ+},
      p₁ ∈ diagSlice a → p₂ ∈ diagSlice a → ∀ {m n : ℕ+},
        (ofLex (e m)).1 = p₁ → (ofLex (e n)).1 = p₂ → p₁.2 < p₂.2 → m < n)
    (h4 : ∀ {a b : ℕ+} {p₁ p₂ : ℕ+ × ℕ+},
      p₁ ∈ diagSlice a → p₂ ∈ diagSlice b → ∀ {m n : ℕ+},
        (ofLex (e m)).1 = p₁ → (ofLex (e n)).1 = p₂ → a < b → m < n) :
    e = orderedPairOrderIso.toEquiv := by
  have he_lt_of_lt : ∀ {m n : ℕ+}, e m < e n → m < n := by
    intro m n hmn
    rw [orderedPairSet_lt_iff] at hmn
    rcases hmn with hsum | ⟨hsum, hy⟩
    · exact h4 (mem_orderedPairSet_iff_mem_diagSlice.mp (ofLex (e m)).2)
        (mem_orderedPairSet_iff_mem_diagSlice.mp (ofLex (e n)).2) rfl rfl hsum
    · exact h3 (mem_orderedPairSet_iff_mem_diagSlice.mp (ofLex (e m)).2)
        (hsum ▸ mem_orderedPairSet_iff_mem_diagSlice.mp (ofLex (e n)).2) rfl rfl hy
  have he_mono : StrictMono e := by
    intro m n hmn
    rcases lt_trichotomy (e m) (e n) with hlt | heq | hgt
    · exact hlt
    · exact absurd (e.injective heq) hmn.ne
    · exact absurd (he_lt_of_lt hgt) (lt_asymm hmn)
  let f : ℕ → ℕ := fun k ↦ (orderedPairOrderIso.symm (e ⟨k + 1, Nat.succ_pos _⟩) : ℕ) - 1
  have hf_mono : StrictMono f := by
    intro x y hxy
    have hlt : orderedPairOrderIso.symm (e ⟨x + 1, Nat.succ_pos _⟩) <
        orderedPairOrderIso.symm (e ⟨y + 1, Nat.succ_pos _⟩) :=
      orderedPairOrderIso.symm.strictMono (he_mono ((PNat.coe_lt_coe _ _).mp (by dsimp; omega)))
    have h1 := (orderedPairOrderIso.symm (e ⟨x + 1, Nat.succ_pos _⟩)).pos
    exact Nat.sub_lt_sub_right h1 ((PNat.coe_lt_coe _ _).mpr hlt)
  have hf_surj : Surjective f := by
    intro y
    let target : ℕ+ := ⟨y + 1, Nat.succ_pos _⟩
    obtain ⟨m, hm⟩ := e.surjective (orderedPairOrderIso target)
    refine ⟨(m : ℕ) - 1, ?_⟩
    dsimp [f]
    have hm1 : 1 ≤ (m : ℕ) := m.pos
    have hm' : (⟨(m : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = m := PNat.eq (by dsimp; omega)
    rw [hm', hm, orderedPairOrderIso.symm_apply_apply]
    simp [target]
  have hf_id : f = id :=
    (hf_mono.range_inj_of_wellFoundedLT strictMono_id).mp (hf_surj.range_eq.trans Set.range_id.symm)
  ext k
  have hk := congrFun hf_id ((k : ℕ) - 1)
  have hk1 : 1 ≤ (k : ℕ) := k.pos
  have hk' : (⟨(k : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = k := PNat.eq (by dsimp; omega)
  dsimp [f] at hk
  rw [hk'] at hk
  have hpos := (orderedPairOrderIso.symm (e k)).pos
  have hcoe : orderedPairOrderIso.symm (e k) = k := PNat.eq (by omega)
  exact (OrderIso.symm_apply_eq orderedPairOrderIso).mp hcoe

/-- `orderedPairSet` (`S_O`) is infinite. -/
theorem orderedPairSet_infinite : orderedPairSet.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun x : ℕ ↦ (⟨x + 1, Nat.succ_pos _⟩, 1))
    ?_ ?_
  · intro x₁ x₂ h
    have hx := congrArg (fun p : ℕ+ × ℕ+ ↦ (p.1 : ℕ)) h
    dsimp at hx
    omega
  · intro x
    exact (one_le : (1 : ℕ+) ≤ _)

/-! ### Monotonicity on ordered domains and symmetric sector partition -/

/-- Equivalence between `IsBinaryStrictlyMonotone D F` and strict monotonicity or antitonicity
along any order-preserving indexing `enum : ι ≃o Lex D`. -/
theorem isBinaryStrictlyMonotone_iff_orderIso {β ι : Type*} [LT β] [Preorder ι]
    (D : Set (ℕ+ × ℕ+)) [LinearOrder (Lex D)] (enum : ι ≃o Lex D) (F : ℕ+ → ℕ+ → β) :
    IsBinaryStrictlyMonotone D F ↔
      (∀ ⦃i j : ι⦄, i < j →
        F (ofLex (enum i)).1.1 (ofLex (enum i)).1.2 <
          F (ofLex (enum j)).1.1 (ofLex (enum j)).1.2) ∨
        (∀ ⦃i j : ι⦄, i < j →
          F (ofLex (enum j)).1.1 (ofLex (enum j)).1.2 <
            F (ofLex (enum i)).1.1 (ofLex (enum i)).1.2) := by
  rw [isBinaryStrictlyMonotone_def]
  constructor
  · rintro (h | h)
    · exact Or.inl fun i j hij ↦ h (enum.strictMono hij)
    · exact Or.inr fun i j hij ↦ h (enum.strictMono hij)
  · rintro (h | h)
    · refine Or.inl fun p q hpq ↦ ?_
      simpa using h (enum.symm.strictMono hpq)
    · refine Or.inr fun p q hpq ↦ ?_
      simpa using h (enum.symm.strictMono hpq)

/-- Decomposition `S_U = S_O ∪ S-S_O`. -/
theorem orderedPairSet_union_symmetricSet :
    orderedPairSet ∪ symmetricSet orderedPairSet = pairUniv := by
  ext ⟨x, y⟩
  simp only [Set.mem_union, mem_orderedPairSet, mem_symmetricSet, mem_pairUniv, iff_true]
  exact le_total y x

/-- Explicit coordinate-swap bijection between `orderedPairSet` (`S_O`) and
`symmetricSet orderedPairSet` (`S-S_O`). -/
def orderedPairSwapEquiv : orderedPairSet ≃ symmetricSet orderedPairSet where
  toFun p := ⟨(p.1.2, p.1.1), p.2⟩
  invFun p := ⟨(p.1.2, p.1.1), p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem coe_orderedPairSwapEquiv_apply (p : orderedPairSet) :
    (orderedPairSwapEquiv p).1 = (p.1.2, p.1.1) := by
  rfl

@[simp, grind =]
theorem coe_orderedPairSwapEquiv_symm_apply (p : symmetricSet orderedPairSet) :
    (orderedPairSwapEquiv.symm p).1 = (p.1.2, p.1.1) := by
  rfl

end Papers.arxiv_2105_10752

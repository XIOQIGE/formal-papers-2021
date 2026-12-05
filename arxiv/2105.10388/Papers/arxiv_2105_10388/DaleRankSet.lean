module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Domagalski, Jinting Liang, Quinn
   Minnich, Bruce E. Sagan, Jamie Schmidt, Alexander Sietsema, "Pinnacle set properties",
   arXiv:2105.10388, https://arxiv.org/abs/2105.10388, DOI:
   https://doi.org/10.1016/j.disc.2022.112882. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10388.CyclicPerm

/-!
# Master Dale Rank Sets and Cyclic Dale Rank Sets

Master dale rank set `D` with its canonical linear order, ordered sub-ranks `r_j`, tail counts
`b_i`, and cyclic dale rank sets `D_[τ]` under standard Lean axioms:

- `DaleSide` and `DaleElem d` (`|DaleElem d| = 2 * d`) with canonical linear order
  `1_l < 1_r < ⋯ < d_l < d_r` (`DaleElem.orderIsoFin`).
- Ordered sub-ranks `daleSubRank B j` (`r_j`) and tail counts `daleCountGe B i` (`b_i`) for
  subsets `B ⊆ D`.
- Cyclic dale rank sets `daleRankSet τ` (`D_[τ]`) of `τ : CyclicPerm (d + 1)`, satisfying
  `|daleRankSet τ| = d + 1` and `{1_l, 1_r} ⊆ daleRankSet τ` for `1 ≤ d`.

## Main declarations

- `Papers.arxiv_2105_10388.DaleSide`, `Papers.arxiv_2105_10388.DaleElem`,
  `Papers.arxiv_2105_10388.card_daleElem`, `Papers.arxiv_2105_10388.DaleElem.orderIsoFin`.
- `Papers.arxiv_2105_10388.daleSubRank`, `Papers.arxiv_2105_10388.daleCountGe`,
  `Papers.arxiv_2105_10388.daleSubRank_benchmark_four`,
  `Papers.arxiv_2105_10388.daleCountGe_benchmark_four`.
- `Papers.arxiv_2105_10388.permDaleGap`, `Papers.arxiv_2105_10388.daleRankSet`,
  `Papers.arxiv_2105_10388.card_daleRankSet`,
  `Papers.arxiv_2105_10388.one_left_mem_daleRankSet`,
  `Papers.arxiv_2105_10388.one_right_mem_daleRankSet`,
  `Papers.arxiv_2105_10388.daleRankSet_figure_two`.

## Source correspondence

`main.tex` (``):
- Master dale rank set `D`, ordered ranks `r_j`, and tail counts `b_i` (Section 4, lines
  1017–1039): `DaleSide`, `DaleElem`, `daleSubRank`, `daleCountGe`, `daleSubRank_benchmark_four`,
  and `daleCountGe_benchmark_four`.
- Cyclic dale rank sets `D_[τ]` and `` (lines 1094–1166): `daleRankSet`,
  `card_daleRankSet`, `one_left_mem_daleRankSet`, `one_right_mem_daleRankSet`, and
  `daleRankSet_figure_two`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2105_10388

section DaleSet

/-- Left or right side of a pinnacle in the master dale rank set `D`. -/
inductive DaleSide : Type
  /-- Dale immediately to the left of the pinnacle. -/
  | left
  /-- Dale immediately to the right of the pinnacle. -/
  | right
  deriving DecidableEq, Repr

/-- Numerical bit encoding `left ↦ 0`, `right ↦ 1` for `DaleSide`. -/
def DaleSide.toBit : DaleSide → ℕ
  | .left => 0
  | .right => 1

@[simp, grind =] theorem DaleSide.toBit_left : DaleSide.left.toBit = 0 := rfl
@[simp, grind =] theorem DaleSide.toBit_right : DaleSide.right.toBit = 1 := rfl

/-- Every `DaleSide` bit is strictly less than `2`. -/
theorem DaleSide.toBit_lt_two (s : DaleSide) : s.toBit < 2 := by
  cases s <;> decide

/-- `DaleSide.toBit` is injective. -/
theorem DaleSide.toBit_injective : Function.Injective DaleSide.toBit := by
  rintro (_ | _) (_ | _) <;> simp

/-- Computable `Fintype` instance on `DaleSide`. -/
instance instFintypeDaleSide : Fintype DaleSide where
  elems := {.left, .right}
  complete := by rintro (_ | _) <;> simp

@[simp, grind =]
theorem card_daleSide : Fintype.card DaleSide = 2 := rfl

/-- Canonical linear order `left < right` on `DaleSide`. -/
instance instLinearOrderDaleSide : LinearOrder DaleSide where
  le a b := a.toBit ≤ b.toBit
  lt a b := a.toBit < b.toBit
  le_refl _ := Nat.le_refl _
  le_trans _ _ _ := Nat.le_trans
  le_antisymm _ _ h₁ h₂ := DaleSide.toBit_injective (Nat.le_antisymm h₁ h₂)
  le_total _ _ := Nat.le_total _ _
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  toDecidableLE a b := inferInstanceAs (Decidable (a.toBit ≤ b.toBit))
  toDecidableLT a b := inferInstanceAs (Decidable (a.toBit < b.toBit))
  toDecidableEq := inferInstance

@[simp] theorem DaleSide.left_lt_right : DaleSide.left < DaleSide.right := by decide
@[simp] theorem DaleSide.left_le (s : DaleSide) : DaleSide.left ≤ s := by cases s <;> decide
@[simp] theorem DaleSide.le_right (s : DaleSide) : s ≤ DaleSide.right := by cases s <;> decide

/-- An element of the master dale rank set `D = {1_l, 1_r, …, d_l, d_r}`, represented by its
0-based `rank : Fin d` (corresponding to 1-based rank `rank.val + 1`) and `side : DaleSide`. -/
@[ext]
structure DaleElem (d : ℕ) : Type where
  /-- 0-based dale rank (`rank.val + 1 ∈ {1, …, d}`). -/
  rank : Fin d
  /-- Side relative to the smaller bounding pinnacle (`left` or `right`). -/
  side : DaleSide
  deriving DecidableEq, Repr

/-- Encoding of `DaleElem d` into `Fin (2 * d)` via `(r, s) ↦ 2 * r + s.toBit`. -/
def DaleElem.toIndex {d : ℕ} (x : DaleElem d) : Fin (2 * d) :=
  ⟨2 * x.rank.val + x.side.toBit, by have := x.rank.isLt; have := x.side.toBit_lt_two; omega⟩

@[simp, grind =]
theorem DaleElem.val_toIndex {d : ℕ} (x : DaleElem d) :
    (x.toIndex).val = 2 * x.rank.val + x.side.toBit := rfl

/-- Equivalence `DaleElem d ≃ Fin (2 * d)` sending `(r, s)` to `2 * r + s.toBit`. -/
def DaleElem.equivFin (d : ℕ) : DaleElem d ≃ Fin (2 * d) where
  toFun := DaleElem.toIndex
  invFun k := ⟨⟨k.val / 2, by omega⟩, if k.val % 2 = 0 then .left else .right⟩
  left_inv x := by
    ext
    · simp only [DaleElem.val_toIndex]
      have hb := x.side.toBit_lt_two
      omega
    · cases hs : x.side <;> simp [hs]
  right_inv k := by
    ext
    simp only [DaleElem.val_toIndex]
    split_ifs with h <;> simp <;> omega

/-- Computable `Fintype` instance on `DaleElem d`. -/
instance instFintypeDaleElem (d : ℕ) : Fintype (DaleElem d) :=
  Fintype.ofEquiv (Fin (2 * d)) (DaleElem.equivFin d).symm

/-- The master dale rank set `DaleElem d` has cardinality `2 * d`. -/
@[simp, grind =]
theorem card_daleElem (d : ℕ) : Fintype.card (DaleElem d) = 2 * d := by
  rw [Fintype.card_congr (DaleElem.equivFin d), Fintype.card_fin]

/-- Canonical linear order `1_l < 1_r < 2_l < 2_r < … < d_l < d_r` on `DaleElem d`. -/
instance instLinearOrderDaleElem (d : ℕ) : LinearOrder (DaleElem d) where
  le x y := x.toIndex ≤ y.toIndex
  lt x y := x.toIndex < y.toIndex
  le_refl _ := le_refl _
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := (DaleElem.equivFin d).injective (le_antisymm h₁ h₂)
  le_total _ _ := le_total _ _
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  toDecidableLE x y := inferInstanceAs (Decidable (x.toIndex ≤ y.toIndex))
  toDecidableLT x y := inferInstanceAs (Decidable (x.toIndex < y.toIndex))
  toDecidableEq := inferInstance

/-- Order isomorphism `DaleElem d ≃o Fin (2 * d)`. -/
def DaleElem.orderIsoFin (d : ℕ) : DaleElem d ≃o Fin (2 * d) where
  toEquiv := DaleElem.equivFin d
  map_rel_iff' := Iff.rfl

@[simp, grind =]
theorem DaleElem.orderIsoFin_apply {d : ℕ} (x : DaleElem d) :
    DaleElem.orderIsoFin d x = x.toIndex := rfl

theorem DaleElem.le_iff_toIndex {d : ℕ} (x y : DaleElem d) :
    x ≤ y ↔ 2 * x.rank.val + x.side.toBit ≤ 2 * y.rank.val + y.side.toBit := Iff.rfl

theorem DaleElem.lt_iff_toIndex {d : ℕ} (x y : DaleElem d) :
    x < y ↔ 2 * x.rank.val + x.side.toBit < 2 * y.rank.val + y.side.toBit := Iff.rfl

/-- `DaleElem.rank` is monotone with respect to the canonical linear order on `DaleElem d`. -/
theorem DaleElem.rank_mono {d : ℕ} : Monotone (DaleElem.rank (d := d)) := by
  intro x y hxy
  rw [DaleElem.le_iff_toIndex] at hxy
  have hx := x.side.toBit_lt_two
  have hy := y.side.toBit_lt_two
  exact Fin.le_iff_val_le_val.mpr (by omega)

/-- Strict rank inequality implies strict inequality in `DaleElem d`. -/
theorem DaleElem.lt_of_rank_lt {d : ℕ} {x y : DaleElem d} (h : x.rank < y.rank) : x < y := by
  rw [DaleElem.lt_iff_toIndex]
  have hx := x.side.toBit_lt_two
  have hy := y.side.toBit_lt_two
  have hr : x.rank.val < y.rank.val := h
  omega

@[simp]
theorem DaleElem.le_mk_right_iff {d : ℕ} (x : DaleElem d) (r : Fin d) :
    x ≤ ⟨r, .right⟩ ↔ x.rank ≤ r := by
  rw [DaleElem.le_iff_toIndex, Fin.le_iff_val_le_val]
  have hx := x.side.toBit_lt_two
  simp only [DaleSide.toBit_right]
  omega

/-- The 1-based rank `r_j` of the `j`-th smallest element of `B ⊆ D` for `1 ≤ j ≤ |B|`, and `0`
outside that range. -/
def daleSubRank {d : ℕ} (B : Finset (DaleElem d)) (j : ℕ) : ℕ :=
  if h : 1 ≤ j ∧ j ≤ B.card then
    ((B.orderEmbOfFin rfl ⟨j - 1, by omega⟩).rank).val + 1
  else 0

theorem daleSubRank_def {d : ℕ} (B : Finset (DaleElem d)) (j : ℕ) :
    daleSubRank B j =
      if h : 1 ≤ j ∧ j ≤ B.card then
        ((B.orderEmbOfFin rfl ⟨j - 1, by omega⟩).rank).val + 1
      else 0 := rfl

@[simp, grind =]
theorem daleSubRank_zero {d : ℕ} (B : Finset (DaleElem d)) : daleSubRank B 0 = 0 := by
  simp [daleSubRank_def]

/-- Monotonicity of `daleSubRank B` on `1 ≤ j₁ ≤ j₂ ≤ B.card`. -/
theorem daleSubRank_mono {d : ℕ} (B : Finset (DaleElem d)) {j₁ j₂ : ℕ}
    (hj₁ : 1 ≤ j₁) (h₁₂ : j₁ ≤ j₂) (hj₂ : j₂ ≤ B.card) :
    daleSubRank B j₁ ≤ daleSubRank B j₂ := by
  have hj₁B : j₁ ≤ B.card := le_trans h₁₂ hj₂
  have hj₂1 : 1 ≤ j₂ := le_trans hj₁ h₁₂
  simp only [daleSubRank_def, hj₁, hj₁B, hj₂1, hj₂, and_self, ↓reduceDIte]
  have hle : (⟨j₁ - 1, by omega⟩ : Fin B.card) ≤ ⟨j₂ - 1, by omega⟩ :=
    Fin.le_iff_val_le_val.mpr (by dsimp; omega)
  have hrank := DaleElem.rank_mono ((B.orderEmbOfFin rfl).monotone hle)
  exact Nat.add_le_add_right (Fin.le_iff_val_le_val.mp hrank) 1

/-- For `1 ≤ j ≤ B.card`, the ordered rank `daleSubRank B j` lies in `[1, d]`. -/
theorem daleSubRank_bounds {d : ℕ} (B : Finset (DaleElem d)) {j : ℕ}
    (hj₁ : 1 ≤ j) (hj₂ : j ≤ B.card) :
    1 ≤ daleSubRank B j ∧ daleSubRank B j ≤ d := by
  simp only [daleSubRank_def, hj₁, hj₂, and_self, ↓reduceDIte]
  have hlt := ((B.orderEmbOfFin rfl ⟨j - 1, by omega⟩).rank).isLt
  omega

/-- Evaluation of `daleSubRank B (i + 1)` along a strictly monotone enumeration of `B`. -/
theorem daleSubRank_of_strictMono {d n : ℕ} {B : Finset (DaleElem d)}
    (hcard : B.card = n) {f : Fin n → DaleElem d} (hmem : ∀ i, f i ∈ B) (hmono : StrictMono f)
    (i : Fin n) :
    daleSubRank B (i.val + 1) = (f i).rank.val + 1 := by
  have hi₁ : 1 ≤ i.val + 1 := by omega
  have hi₂ : i.val + 1 ≤ B.card := by omega
  simp only [daleSubRank_def, hi₁, hi₂, and_self, ↓reduceDIte]
  have hf := congrFun (Finset.orderEmbOfFin_unique hcard hmem hmono) i
  have heq : B.orderEmbOfFin rfl ⟨i.val + 1 - 1, by omega⟩ = B.orderEmbOfFin hcard i :=
    Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
  rw [heq, ← hf]

/-- Number `b_i` of elements in `B ⊆ D` whose 1-based rank is at least `i`. -/
def daleCountGe {d : ℕ} (B : Finset (DaleElem d)) (i : ℕ) : ℕ :=
  #{x ∈ B | i ≤ x.rank.val + 1}

theorem daleCountGe_def {d : ℕ} (B : Finset (DaleElem d)) (i : ℕ) :
    daleCountGe B i = #{x ∈ B | i ≤ x.rank.val + 1} := rfl

@[simp, grind =]
theorem daleCountGe_zero {d : ℕ} (B : Finset (DaleElem d)) : daleCountGe B 0 = B.card := by
  simp [daleCountGe_def]

@[simp, grind =]
theorem daleCountGe_one {d : ℕ} (B : Finset (DaleElem d)) : daleCountGe B 1 = B.card := by
  rw [daleCountGe_def, Finset.filter_true_of_mem]
  intro x _
  omega

@[simp, grind =]
theorem daleCountGe_add_one {d : ℕ} (B : Finset (DaleElem d)) : daleCountGe B (d + 1) = 0 := by
  rw [daleCountGe_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _
  have := x.rank.isLt
  omega

/-- Every tail count `daleCountGe B i` is bounded above by `B.card`. -/
theorem daleCountGe_le_card {d : ℕ} (B : Finset (DaleElem d)) (i : ℕ) :
    daleCountGe B i ≤ B.card :=
  Finset.card_filter_le B _

/-- Concrete benchmark for `daleSubRank` at `d = 4` and `B = {1_l, 3_l, 3_r, 4_r}`:
`[r_1, r_2, r_3, r_4] = [1, 3, 3, 4]`. -/
theorem daleSubRank_benchmark_four :
    let B : Finset (DaleElem 4) := {⟨0, .left⟩, ⟨2, .left⟩, ⟨2, .right⟩, ⟨3, .right⟩}
    [1, 2, 3, 4].map (daleSubRank B) = [1, 3, 3, 4] := by
  intro B
  let f : Fin 4 → DaleElem 4 := ![⟨0, .left⟩, ⟨2, .left⟩, ⟨2, .right⟩, ⟨3, .right⟩]
  have h := daleSubRank_of_strictMono (B := B) (by decide) (f := f) (by decide) (by decide)
  exact congrArg₂ List.cons (h 0) (congrArg₂ List.cons (h 1)
    (congrArg₂ List.cons (h 2) (congrArg₂ List.cons (h 3) rfl)))

/-- Concrete benchmark for `daleCountGe` at `d = 4` and `B = {1_l, 3_l, 3_r, 4_r}`:
`[b_1, b_2, b_3, b_4, b_5] = [4, 3, 3, 1, 0]`. -/
theorem daleCountGe_benchmark_four :
    let B : Finset (DaleElem 4) := {⟨0, .left⟩, ⟨2, .left⟩, ⟨2, .right⟩, ⟨3, .right⟩}
    [1, 2, 3, 4, 5].map (daleCountGe B) = [4, 3, 3, 1, 0] := by
  decide

/-- The dale element in `DaleElem d` (for `1 ≤ d`) determined by the cyclic gap `(k, cyclicNext k)`
of a pinnacle-index permutation `σ : Equiv.Perm (Fin (d + 1))`. -/
def permDaleGap {d : ℕ} (hd : 1 ≤ d) (σ : Equiv.Perm (Fin (d + 1))) (k : Fin (d + 1)) :
    DaleElem d :=
  if h : σ k < σ (cyclicNext k) then
    ⟨⟨(σ k).val, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ (σ (cyclicNext k)).isLt)⟩, .right⟩
  else
    have hne : σ k ≠ σ (cyclicNext k) := fun heq ↦
      cyclicNext_ne_self (by omega) k (σ.injective heq).symm
    have hlt : σ (cyclicNext k) < σ k := lt_of_le_of_ne (le_of_not_gt h) hne.symm
    ⟨⟨(σ (cyclicNext k)).val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ (σ k).isLt)⟩, .left⟩

/-- Right-side formula for `permDaleGap` when `σ k < σ (cyclicNext k)`. -/
theorem permDaleGap_of_lt {d : ℕ} (hd : 1 ≤ d) (σ : Equiv.Perm (Fin (d + 1))) (k : Fin (d + 1))
    (h : σ k < σ (cyclicNext k)) :
    permDaleGap hd σ k =
      ⟨⟨(σ k).val, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ (σ (cyclicNext k)).isLt)⟩, .right⟩ := by
  simp [permDaleGap, h]

/-- Left-side formula for `permDaleGap` when `σ (cyclicNext k) < σ k`. -/
theorem permDaleGap_of_gt {d : ℕ} (hd : 1 ≤ d) (σ : Equiv.Perm (Fin (d + 1))) (k : Fin (d + 1))
    (h : σ (cyclicNext k) < σ k) :
    permDaleGap hd σ k =
      ⟨⟨(σ (cyclicNext k)).val, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ (σ k).isLt)⟩, .left⟩ := by
  simp [permDaleGap, not_lt_of_gt h]

/-- The 0-based rank of the dale at gap `k` is `min (σ k).val (σ (cyclicNext k)).val`. -/
theorem rank_permDaleGap {d : ℕ} (hd : 1 ≤ d) (σ : Equiv.Perm (Fin (d + 1))) (k : Fin (d + 1)) :
    (permDaleGap hd σ k).rank.val = min (σ k).val (σ (cyclicNext k)).val := by
  by_cases h : σ k < σ (cyclicNext k)
  · rw [permDaleGap_of_lt hd σ k h]
    exact (Nat.min_eq_left (le_of_lt h)).symm
  · have hne : σ k ≠ σ (cyclicNext k) := fun heq ↦
      cyclicNext_ne_self (by omega) k (σ.injective heq).symm
    have hlt : σ (cyclicNext k) < σ k := lt_of_le_of_ne (le_of_not_gt h) hne.symm
    rw [permDaleGap_of_gt hd σ k hlt]
    exact (Nat.min_eq_right (le_of_lt hlt)).symm

/-- For `1 ≤ d`, the `d + 1` cyclic gaps of `σ` produce pairwise distinct dale elements. -/
theorem permDaleGap_injective {d : ℕ} (hd : 1 ≤ d) (σ : Equiv.Perm (Fin (d + 1))) :
    Function.Injective (permDaleGap hd σ) := by
  intro k₁ k₂ heq
  unfold permDaleGap at heq
  split_ifs at heq with h₁ h₂ h₂
  · have hv : (σ k₁).val = (σ k₂).val := congrArg (fun x ↦ x.rank.val) heq
    exact σ.injective (Fin.ext hv)
  · exact absurd (congrArg DaleElem.side heq) (by simp)
  · exact absurd (congrArg DaleElem.side heq) (by simp)
  · have hv : (σ (cyclicNext k₁)).val = (σ (cyclicNext k₂)).val :=
      congrArg (fun x ↦ x.rank.val) heq
    exact cyclicNext_injective (σ.injective (Fin.ext hv))

private lemma permDaleGap_of_shift {d : ℕ} (hd : 1 ≤ d) {σ₁ σ₂ : Equiv.Perm (Fin (d + 1))}
    {m : ℕ} (hm : ∀ i : Fin (d + 1), σ₂ i = σ₁ (cyclicShift m i)) (k : Fin (d + 1)) :
    permDaleGap hd σ₂ k = permDaleGap hd σ₁ (cyclicShift m k) := by
  have hnext : σ₂ (cyclicNext k) = σ₁ (cyclicNext (cyclicShift m k)) := by
    rw [hm, cyclicNext_cyclicShift]
  by_cases h : σ₁ (cyclicShift m k) < σ₁ (cyclicNext (cyclicShift m k))
  · have h' : σ₂ k < σ₂ (cyclicNext k) := by rwa [hm, hnext]
    rw [permDaleGap_of_lt hd σ₂ k h', permDaleGap_of_lt hd σ₁ _ h]
    ext <;> simp [hm]
  · have h' : ¬ σ₂ k < σ₂ (cyclicNext k) := by rwa [hm, hnext]
    simp only [permDaleGap, h', h, ↓reduceDIte]
    ext <;> simp [hnext]

/-- The dale rank set `D_[τ] ⊆ D` of a cyclic ordering `τ : CyclicPerm (d + 1)`, empty when
`d = 0` and consisting of the `d + 1` cyclic gap dales when `1 ≤ d`. -/
def daleRankSet {d : ℕ} (τ : CyclicPerm (d + 1)) : Finset (DaleElem d) :=
  if hd : 1 ≤ d then
    CyclicPerm.lift
      (fun σ ↦ Finset.univ.image (permDaleGap hd σ))
      (fun σ₁ σ₂ ⟨m, hm⟩ ↦ by
        ext e
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨fun ⟨k, hk⟩ ↦ ⟨(cyclicShiftPerm m).symm k, ?_⟩,
          fun ⟨k, hk⟩ ↦ ⟨cyclicShift m k, ?_⟩⟩
        · rwa [permDaleGap_of_shift hd hm, ← cyclicShiftPerm_apply, Equiv.apply_symm_apply]
        · rwa [permDaleGap_of_shift hd hm] at hk)
      τ
  else ∅

@[simp, grind =]
theorem daleRankSet_zero (τ : CyclicPerm 1) : daleRankSet (d := 0) τ = ∅ := by
  simp [daleRankSet]

/-- Formula for `daleRankSet (CyclicPerm.mk σ)` as the image of `permDaleGap` when `1 ≤ d`. -/
theorem daleRankSet_mk_of_pos {d : ℕ} (hd : 1 ≤ d) (σ : Equiv.Perm (Fin (d + 1))) :
    daleRankSet (CyclicPerm.mk σ) = Finset.univ.image (permDaleGap hd σ) := by
  simp [daleRankSet, hd]

/-- Membership of `r_l` in `daleRankSet (CyclicPerm.mk σ)`: the element immediately to the left
of `r.castSucc` in `σ` is larger than `r.castSucc`. -/
theorem left_mem_daleRankSet_mk_iff {d : ℕ} (σ : Equiv.Perm (Fin (d + 1))) (r : Fin d) :
    (⟨r, .left⟩ : DaleElem d) ∈ daleRankSet (CyclicPerm.mk σ) ↔
      r.castSucc < σ (cyclicPrev (σ.symm r.castSucc)) := by
  have hd : 1 ≤ d := Nat.succ_le_of_lt (Nat.zero_lt_of_lt r.isLt)
  rw [daleRankSet_mk_of_pos hd]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk⟩
    by_cases hlt : σ k < σ (cyclicNext k)
    · rw [permDaleGap_of_lt hd σ k hlt] at hk
      exact absurd (congrArg DaleElem.side hk) (by simp)
    · have hne : σ k ≠ σ (cyclicNext k) := fun heq ↦
        cyclicNext_ne_self (by omega) k (σ.injective heq).symm
      have hgt : σ (cyclicNext k) < σ k := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
      rw [permDaleGap_of_gt hd σ k hgt] at hk
      have hval : (σ (cyclicNext k)).val = r.val := congrArg (fun x ↦ x.rank.val) hk
      have hnext : σ (cyclicNext k) = r.castSucc := Fin.ext hval
      have hk_eq : k = cyclicPrev (σ.symm r.castSucc) := by
        rw [← hnext, σ.symm_apply_apply, cyclicPrev_cyclicNext]
      rwa [hnext, hk_eq] at hgt
  · intro hgt
    let k := cyclicPrev (σ.symm r.castSucc)
    have hnext : σ (cyclicNext k) = r.castSucc := by
      simp [k, cyclicNext_cyclicPrev]
    have hlt' : σ (cyclicNext k) < σ k := by rwa [hnext]
    refine ⟨k, ?_⟩
    rw [permDaleGap_of_gt hd σ k hlt']
    ext <;> simp [hnext]

/-- Membership of `r_r` in `daleRankSet (CyclicPerm.mk σ)`: the element immediately to the right
of `r.castSucc` in `σ` is larger than `r.castSucc`. -/
theorem right_mem_daleRankSet_mk_iff {d : ℕ} (σ : Equiv.Perm (Fin (d + 1))) (r : Fin d) :
    (⟨r, .right⟩ : DaleElem d) ∈ daleRankSet (CyclicPerm.mk σ) ↔
      r.castSucc < σ (cyclicNext (σ.symm r.castSucc)) := by
  have hd : 1 ≤ d := Nat.succ_le_of_lt (Nat.zero_lt_of_lt r.isLt)
  rw [daleRankSet_mk_of_pos hd]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk⟩
    by_cases hlt : σ k < σ (cyclicNext k)
    · rw [permDaleGap_of_lt hd σ k hlt] at hk
      have hval : (σ k).val = r.val := congrArg (fun x ↦ x.rank.val) hk
      have hcur : σ k = r.castSucc := Fin.ext hval
      have hk_eq : k = σ.symm r.castSucc := by rw [← hcur, σ.symm_apply_apply]
      rwa [hcur, hk_eq] at hlt
    · have hne : σ k ≠ σ (cyclicNext k) := fun heq ↦
        cyclicNext_ne_self (by omega) k (σ.injective heq).symm
      have hgt : σ (cyclicNext k) < σ k := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
      rw [permDaleGap_of_gt hd σ k hgt] at hk
      exact absurd (congrArg DaleElem.side hk) (by simp)
  · intro hlt
    let k := σ.symm r.castSucc
    have hcur : σ k = r.castSucc := σ.apply_symm_apply _
    have hlt' : σ k < σ (cyclicNext k) := by rwa [hcur]
    refine ⟨k, ?_⟩
    rw [permDaleGap_of_lt hd σ k hlt']
    ext <;> simp [hcur]

/-- For `1 ≤ d`, `daleRankSet τ` has cardinality `d + 1`. -/
theorem card_daleRankSet {d : ℕ} (hd : 1 ≤ d) (τ : CyclicPerm (d + 1)) :
    (daleRankSet τ).card = d + 1 := by
  induction τ using CyclicPerm.ind with
  | h σ =>
    rw [daleRankSet_mk_of_pos hd, Finset.card_image_of_injective _ (permDaleGap_injective hd σ),
      Finset.card_univ, Fintype.card_fin]

/-- For `1 ≤ d`, `1_l = ⟨⟨0, hd⟩, .left⟩` always belongs to `daleRankSet τ`. -/
theorem one_left_mem_daleRankSet {d : ℕ} (hd : 1 ≤ d) (τ : CyclicPerm (d + 1)) :
    (⟨⟨0, hd⟩, .left⟩ : DaleElem d) ∈ daleRankSet τ := by
  induction τ using CyclicPerm.ind with
  | h σ =>
    rw [left_mem_daleRankSet_mk_iff]
    have hne : σ (cyclicPrev (σ.symm ⟨0, by omega⟩)) ≠ ⟨0, by omega⟩ := fun h ↦
      cyclicPrev_ne_self (by omega) _ (σ.injective (h.trans (σ.apply_symm_apply _).symm))
    exact Fin.pos_iff_ne_zero.mpr hne

/-- For `1 ≤ d`, `1_r = ⟨⟨0, hd⟩, .right⟩` always belongs to `daleRankSet τ`. -/
theorem one_right_mem_daleRankSet {d : ℕ} (hd : 1 ≤ d) (τ : CyclicPerm (d + 1)) :
    (⟨⟨0, hd⟩, .right⟩ : DaleElem d) ∈ daleRankSet τ := by
  induction τ using CyclicPerm.ind with
  | h σ =>
    rw [right_mem_daleRankSet_mk_iff]
    have hne : σ (cyclicNext (σ.symm ⟨0, by omega⟩)) ≠ ⟨0, by omega⟩ := fun h ↦
      cyclicNext_ne_self (by omega) _ (σ.injective (h.trans (σ.apply_symm_apply _).symm))
    exact Fin.pos_iff_ne_zero.mpr hne

/-- Concrete benchmark: for `[τ] = [7, 6, 1, 2, 3, 5, 4]`,
`D_[τ] = {1_l, 1_r, 2_r, 3_r, 4_l, 4_r, 6_l}`. -/
theorem daleRankSet_figure_two :
    daleRankSet
      (CyclicPerm.mk (Equiv.Perm.ofWord ([6, 5, 0, 1, 2, 4, 3] : List (Fin 7)) (by decide))) =
      {⟨0, .left⟩, ⟨0, .right⟩, ⟨1, .right⟩, ⟨2, .right⟩, ⟨3, .left⟩, ⟨3, .right⟩,
        ⟨5, .left⟩} := by
  decide

end DaleSet

end Papers.arxiv_2105_10388

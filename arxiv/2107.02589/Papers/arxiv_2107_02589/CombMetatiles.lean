module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, Kenneth Edwards,
   "Connections between two classes of generalized Fibonacci numbers squared and permanents of
   (0,1) Toeplitz matrices", arXiv:2107.02589, https://arxiv.org/abs/2107.02589, DOI:
   https://doi.org/10.1080/03081087.2022.2107979. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02589.CombTiling

/-!
# Half-Cell Comb Tilings, Metatiles, and Lemma 2.3

This module continues the formalization of Section 2 of Michael A. Allen and
Kenneth Edwards, *Connections between two classes of generalized Fibonacci numbers squared and
permanents of (0,1) Toeplitz matrices* (`arXiv:2107.02589`,
`GenFibSqr_04.tex`). Non-mixed metatile classification and the
last-metatile decomposition are formalized in `Papers.arxiv-2107.02589.CombDecomposition`.

## Main declarations

* `IsTwoCombTiling`, `twoCombTilings`, `twoCombTilingsEquivColored`, `card_twoCombTilings`:
  half-cell `(1/2, 1/2; m_1)`- and `(1/2, 1/2; m_2)`-comb tilings of an `n`-board
  (`Finset.range (2 * n)`) with total count `(genFibPair m₁ m₂ n)^2`.
* `IsSplittableAt`, `IsCombMetatile`, `combMetatiles`, `IsMixedCombMetatile`,
  `mixedCombMetatiles`, `mixedCombMetatileCount`: metatile predicates and mixed metatile count
  `\mu_l^{(m_1, m_2)}`.
* `slotSwap`, `slotSwapPartition`, `slotSwapPartition_ne_of_isMixedCombMetatile`,
  `even_mixedCombMetatileCount`: Lemma 2.3 showing that mixed metatiles
  occur in fixed-point-free slot-swapped pairs.

## Source correspondence

From `GenFibSqr_04.tex` (`arXiv:2107.02589`):
* Section 2 (mixed metatile count `\mu_l^{(m_1, m_2)}`): `IsCombMetatile`, `IsMixedCombMetatile`,
  `mixedCombMetatileCount`.
* Lemma 2.3: `slotSwapPartition`,
  `slotSwapPartition_ne_of_isMixedCombMetatile`, `even_mixedCombMetatileCount`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_02589

open Finset

/-! ### Half-Cell `(1/2, 1/2; m_1)`- and `(1/2, 1/2; m_2)`-Comb Tilings and Metatiles -/

section HalfCellCombsAndMetatiles

/-- A half-cell tiling `T` of an `l`-board (`Finset.range (2 * l)`) with `(1/2, 1/2; m₁)`- and
`(1/2, 1/2; m₂)`-combs. -/
@[expose] def IsTwoCombTiling (m₁ m₂ l : ℕ) (T : Finpartition (Finset.range (2 * l))) : Prop :=
  ∀ I ∈ T.parts, ∃ a : ℕ, I = combCells 2 a m₁ ∨ I = combCells 2 a m₂

theorem isTwoCombTiling_def (m₁ m₂ l : ℕ) (T : Finpartition (Finset.range (2 * l))) :
    IsTwoCombTiling m₁ m₂ l T =
      ∀ I ∈ T.parts, ∃ a : ℕ, I = combCells 2 a m₁ ∨ I = combCells 2 a m₂ := rfl

@[simp, grind =]
theorem isTwoCombTiling_iff {m₁ m₂ l : ℕ} {T : Finpartition (Finset.range (2 * l))} :
    IsTwoCombTiling m₁ m₂ l T ↔
      ∀ I ∈ T.parts, ∃ a : ℕ, I = combCells 2 a m₁ ∨ I = combCells 2 a m₂ := Iff.rfl

/-- The finite set of all `(1/2, 1/2; m₁)`- and `(1/2, 1/2; m₂)`-comb tilings of an `l`-board. -/
@[expose] noncomputable def twoCombTilings (m₁ m₂ l : ℕ) :
    Finset (Finpartition (Finset.range (2 * l))) := by
  classical exact Finset.univ.filter fun T ↦ IsTwoCombTiling m₁ m₂ l T

theorem twoCombTilings_def (m₁ m₂ l : ℕ)
    [DecidablePred fun T : Finpartition (Finset.range (2 * l)) ↦ IsTwoCombTiling m₁ m₂ l T] :
    twoCombTilings m₁ m₂ l =
      Finset.univ.filter fun T : Finpartition (Finset.range (2 * l)) ↦
        IsTwoCombTiling m₁ m₂ l T := by
  classical ext T; simp [twoCombTilings]

@[simp, grind =]
theorem mem_twoCombTilings {m₁ m₂ l : ℕ} {T : Finpartition (Finset.range (2 * l))} :
    T ∈ twoCombTilings m₁ m₂ l ↔ IsTwoCombTiling m₁ m₂ l T := by
  classical simp [twoCombTilings]

@[simp]
theorem twoCombTilings_zero (m₁ m₂ : ℕ) : twoCombTilings m₁ m₂ 0 = {⊥} := by
  ext T
  simp only [mem_twoCombTilings, Finset.mem_singleton]
  refine ⟨fun _ ↦ Finpartition.ext ?_, fun h ↦ ?_⟩
  · rw [T.parts_eq_empty_iff.mpr (by simp),
      (⊥ : Finpartition (Finset.range (2 * 0))).parts_eq_empty_iff.mpr (by simp)]
  · subst h
    intro I hI
    rw [(⊥ : Finpartition (Finset.range (2 * 0))).parts_eq_empty_iff.mp (by simp)] at hI
    exact (Finset.notMem_empty I hI).elim

/-- Equivalence between `twoCombTilings m₁ m₂ n` (`0 < m₁ < m₂`) and
`ColoredCombTiling 2 ![1, 1] ![m₁, m₂] (2 * n)`. -/
noncomputable def twoCombTilingsEquivColored {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₁₂ : m₁ < m₂)
    (n : ℕ) :
    { T : Finpartition (Finset.range (2 * n)) // IsTwoCombTiling m₁ m₂ n T } ≃
      ColoredCombTiling 2 ![1, 1] ![m₁, m₂] (2 * n) := by
  have hm : ∀ i : Fin 2, 0 < ![m₁, m₂] i := fun i ↦ by
    fin_cases i
    · exact hm₁
    · exact lt_trans hm₁ hm₁₂
  have hsm : StrictMono ![m₁, m₂] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hset : Set.range ![m₁, m₂] = {m₁, m₂} := by
    ext x
    simp
    tauto
  have hcongr : { T : Finpartition (Finset.range (2 * n)) // IsTwoCombTiling m₁ m₂ n T } ≃
      { T : Finpartition (Finset.range (2 * n)) // IsCombTiling 2 (Set.range ![m₁, m₂]) T } :=
    Equiv.subtypeEquivRight fun T ↦ by
      simp only [isTwoCombTiling_iff, isCombTiling_iff, hset, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · intro h I hI
        rcases h I hI with ⟨a, h1 | h2⟩
        · exact ⟨a, m₁, Or.inl rfl, h1⟩
        · exact ⟨a, m₂, Or.inr rfl, h2⟩
      · intro h I hI
        rcases h I hI with ⟨a, m, rfl | rfl, hIa⟩
        · exact ⟨a, Or.inl hIa⟩
        · exact ⟨a, Or.inr hIa⟩
  have hunit : ColoredCombTiling 2 (fun _ ↦ 1) ![m₁, m₂] (2 * n) ≃
      ColoredCombTiling 2 ![1, 1] ![m₁, m₂] (2 * n) :=
    { toFun := fun T ↦
        { tiles := T.tiles
          pos_length := T.pos_length
          subset_range := T.subset_range
          color_lt := fun t ht ↦ by
            have hlt := T.color_lt t ht
            rcases t with ⟨a, i, c⟩
            fin_cases i <;> simpa using hlt
          existsUnique_mem := T.existsUnique_mem }
      invFun := fun T ↦
        { tiles := T.tiles
          pos_length := T.pos_length
          subset_range := T.subset_range
          color_lt := fun t ht ↦ by
            have hlt := T.color_lt t ht
            rcases t with ⟨a, i, c⟩
            fin_cases i <;> simpa using hlt
          existsUnique_mem := T.existsUnique_mem }
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact hcongr.trans
    ((coloredCombTilingsUnitEquivFinpartition (by omega) hm hsm (2 * n)).symm.trans hunit)

/-- Enumeration of half-cell `(m₁, m₂)`-comb tilings:
`#(twoCombTilings m₁ m₂ n) = (genFibPair m₁ m₂ n)^2`. -/
theorem card_twoCombTilings {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₁₂ : m₁ < m₂) (n : ℕ) :
    #(twoCombTilings m₁ m₂ n) = (genFibPair m₁ m₂ n) ^ 2 := by
  have hm : ∀ i : Fin 2, 0 < ![m₁, m₂] i := fun i ↦ by
    fin_cases i
    · exact hm₁
    · exact lt_trans hm₁ hm₁₂
  let e : ↥(twoCombTilings m₁ m₂ n) ≃ ColoredCombTiling 2 ![1, 1] ![m₁, m₂] (2 * n) :=
    (Equiv.subtypeEquivRight fun _ ↦ mem_twoCombTilings).trans
      (twoCombTilingsEquivColored hm₁ hm₁₂ n)
  rw [← Fintype.card_coe (twoCombTilings m₁ m₂ n), Fintype.card_congr e,
    card_coloredCombTilings_mul ![1, 1] ![m₁, m₂] (by omega) hm n,
    genFibPair_eq_genFibSeq hm₁ (by omega) (by omega) n]

/-- A half-cell tiling `T` of an `l`-board is splittable at cell boundary `j` (`0 < j < l`) if no
part crosses `2 * j`. -/
@[expose] def IsSplittableAt {l : ℕ} (T : Finpartition (Finset.range (2 * l))) (j : ℕ) : Prop :=
  0 < j ∧ j < l ∧ ∀ I ∈ T.parts, (∀ x ∈ I, x < 2 * j) ∨ (∀ x ∈ I, 2 * j ≤ x)

theorem isSplittableAt_def {l : ℕ} (T : Finpartition (Finset.range (2 * l))) (j : ℕ) :
    IsSplittableAt T j =
      (0 < j ∧ j < l ∧ ∀ I ∈ T.parts, (∀ x ∈ I, x < 2 * j) ∨ (∀ x ∈ I, 2 * j ≤ x)) := rfl

@[simp, grind =]
theorem isSplittableAt_iff {l : ℕ} {T : Finpartition (Finset.range (2 * l))} {j : ℕ} :
    IsSplittableAt T j ↔
      0 < j ∧ j < l ∧ ∀ I ∈ T.parts, (∀ x ∈ I, x < 2 * j) ∨ (∀ x ∈ I, 2 * j ≤ x) := Iff.rfl

/-- A `(1/2, 1/2; m₁)`- and `(1/2, 1/2; m₂)`-comb metatile of positive integer length `l`: a
two-comb tiling of `Finset.range (2 * l)` that cannot be split at any interior cell boundary. -/
@[expose] def IsCombMetatile (m₁ m₂ l : ℕ) (T : Finpartition (Finset.range (2 * l))) : Prop :=
  0 < l ∧ IsTwoCombTiling m₁ m₂ l T ∧ ∀ j : ℕ, ¬ IsSplittableAt T j

theorem isCombMetatile_def (m₁ m₂ l : ℕ) (T : Finpartition (Finset.range (2 * l))) :
    IsCombMetatile m₁ m₂ l T =
      (0 < l ∧ IsTwoCombTiling m₁ m₂ l T ∧ ∀ j : ℕ, ¬ IsSplittableAt T j) := rfl

@[simp, grind =]
theorem isCombMetatile_iff {m₁ m₂ l : ℕ} {T : Finpartition (Finset.range (2 * l))} :
    IsCombMetatile m₁ m₂ l T ↔
      0 < l ∧ IsTwoCombTiling m₁ m₂ l T ∧ ∀ j : ℕ, ¬ IsSplittableAt T j := Iff.rfl

/-- The finite set of all `(m₁, m₂)`-comb metatiles of length `l`. -/
@[expose] noncomputable def combMetatiles (m₁ m₂ l : ℕ) :
    Finset (Finpartition (Finset.range (2 * l))) := by
  classical exact Finset.univ.filter fun T ↦ IsCombMetatile m₁ m₂ l T

theorem combMetatiles_def (m₁ m₂ l : ℕ)
    [DecidablePred fun T : Finpartition (Finset.range (2 * l)) ↦ IsCombMetatile m₁ m₂ l T] :
    combMetatiles m₁ m₂ l =
      Finset.univ.filter fun T : Finpartition (Finset.range (2 * l)) ↦
        IsCombMetatile m₁ m₂ l T := by
  classical ext T; simp [combMetatiles]

@[simp, grind =]
theorem mem_combMetatiles {m₁ m₂ l : ℕ} {T : Finpartition (Finset.range (2 * l))} :
    T ∈ combMetatiles m₁ m₂ l ↔ IsCombMetatile m₁ m₂ l T := by
  classical simp [combMetatiles]

@[simp]
theorem combMetatiles_zero (m₁ m₂ : ℕ) : combMetatiles m₁ m₂ 0 = ∅ := by
  ext T
  simp only [mem_combMetatiles, isCombMetatile_iff, Nat.lt_irrefl, false_and,
    Finset.notMem_empty]

/-- A mixed metatile is a metatile containing at least one `m₁`-comb and at least one `m₂`-comb. -/
@[expose] def IsMixedCombMetatile (m₁ m₂ l : ℕ)
    (T : Finpartition (Finset.range (2 * l))) : Prop :=
  IsCombMetatile m₁ m₂ l T ∧
    (∃ I ∈ T.parts, ∃ a : ℕ, I = combCells 2 a m₁) ∧
    (∃ I ∈ T.parts, ∃ a : ℕ, I = combCells 2 a m₂)

theorem isMixedCombMetatile_def (m₁ m₂ l : ℕ) (T : Finpartition (Finset.range (2 * l))) :
    IsMixedCombMetatile m₁ m₂ l T =
      (IsCombMetatile m₁ m₂ l T ∧
        (∃ I ∈ T.parts, ∃ a : ℕ, I = combCells 2 a m₁) ∧
        (∃ I ∈ T.parts, ∃ a : ℕ, I = combCells 2 a m₂)) := rfl

@[simp, grind =]
theorem isMixedCombMetatile_iff {m₁ m₂ l : ℕ} {T : Finpartition (Finset.range (2 * l))} :
    IsMixedCombMetatile m₁ m₂ l T ↔
      IsCombMetatile m₁ m₂ l T ∧
        (∃ I ∈ T.parts, ∃ a : ℕ, I = combCells 2 a m₁) ∧
        (∃ I ∈ T.parts, ∃ a : ℕ, I = combCells 2 a m₂) := Iff.rfl

/-- The finite set of all mixed `(m₁, m₂)`-comb metatiles of length `l`. -/
@[expose] noncomputable def mixedCombMetatiles (m₁ m₂ l : ℕ) :
    Finset (Finpartition (Finset.range (2 * l))) := by
  classical exact Finset.univ.filter fun T ↦ IsMixedCombMetatile m₁ m₂ l T

theorem mixedCombMetatiles_def (m₁ m₂ l : ℕ)
    [DecidablePred fun T : Finpartition (Finset.range (2 * l)) ↦ IsMixedCombMetatile m₁ m₂ l T] :
    mixedCombMetatiles m₁ m₂ l =
      Finset.univ.filter fun T : Finpartition (Finset.range (2 * l)) ↦
        IsMixedCombMetatile m₁ m₂ l T := by
  classical ext T; simp [mixedCombMetatiles]

@[simp, grind =]
theorem mem_mixedCombMetatiles {m₁ m₂ l : ℕ} {T : Finpartition (Finset.range (2 * l))} :
    T ∈ mixedCombMetatiles m₁ m₂ l ↔ IsMixedCombMetatile m₁ m₂ l T := by
  classical simp [mixedCombMetatiles]

/-- The mixed metatile count `\mu_l^{(m_1, m_2)}`. -/
@[expose] noncomputable def mixedCombMetatileCount (m₁ m₂ l : ℕ) : ℕ :=
  #(mixedCombMetatiles m₁ m₂ l)

theorem mixedCombMetatileCount_def (m₁ m₂ l : ℕ) :
    mixedCombMetatileCount m₁ m₂ l = #(mixedCombMetatiles m₁ m₂ l) := rfl

/-! ### Slot-Swap Involution and Lemma 2.3 -/

/-- Interchanging the left and right slots in every cell: `a ↦ a ^^^ 1`. -/
@[expose] def slotSwap (a : ℕ) : ℕ := a ^^^ 1

theorem slotSwap_def (a : ℕ) : slotSwap a = a ^^^ 1 := rfl

theorem slotSwap_eq_ite (a : ℕ) :
    slotSwap a = if a % 2 = 0 then a + 1 else a - 1 := by
  rw [slotSwap]
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [Nat.testBit_xor]
  rcases i with _ | j
  · simp only [Nat.testBit_zero, Nat.one_mod, decide_true]
    split_ifs with h
    · simp [h, show (a + 1) % 2 = 1 by omega]
    · simp [show a % 2 = 1 by omega, show (a - 1) % 2 = 0 by omega]
  · have h1j : (1 : ℕ).testBit (j + 1) = false := by
      rw [Nat.testBit_succ]
      simp
    rw [h1j]
    change (a.testBit (j + 1) ^^ false) = _
    rw [Bool.xor_false]
    simp only [Nat.testBit_succ]
    split_ifs with h
    · congr 1; omega
    · congr 1; omega

@[simp]
theorem slotSwap_slotSwap (a : ℕ) : slotSwap (slotSwap a) = a := by
  simp [slotSwap_eq_ite]; split_ifs <;> omega

theorem slotSwap_ne (a : ℕ) : slotSwap a ≠ a := by
  rw [slotSwap_eq_ite]; split_ifs <;> omega

theorem slotSwap_inj : Function.Injective slotSwap := fun a b h ↦ by
  have := congrArg slotSwap h
  simpa using this

theorem slotSwap_add_two_mul (a k : ℕ) : slotSwap (a + 2 * k) = slotSwap a + 2 * k := by
  simp only [slotSwap_eq_ite, Nat.add_mul_mod_self_left]
  split_ifs <;> omega

theorem slotSwap_lt_two_mul_iff {a l : ℕ} : slotSwap a < 2 * l ↔ a < 2 * l := by
  simp only [slotSwap_eq_ite]
  split_ifs <;> omega

theorem image_slotSwap_combCells (a m : ℕ) :
    (combCells 2 a m).image slotSwap = combCells 2 (slotSwap a) m := by
  ext x
  simp only [Finset.mem_image, mem_combCells_iff]
  constructor
  · rintro ⟨y, ⟨k, hk, rfl⟩, rfl⟩
    refine ⟨k, hk, ?_⟩
    rw [mul_comm k 2, slotSwap_add_two_mul, mul_comm 2 k]
  · rintro ⟨k, hk, rfl⟩
    refine ⟨a + k * 2, ⟨k, hk, rfl⟩, ?_⟩
    rw [mul_comm k 2, slotSwap_add_two_mul, mul_comm 2 k]

/-- The slot-swap involution on `Finpartition (Finset.range (2 * l))`, mapping each tile `I` to
`I.image slotSwap`. -/
noncomputable def slotSwapPartition {l : ℕ} (T : Finpartition (Finset.range (2 * l))) :
    Finpartition (Finset.range (2 * l)) :=
  Finpartition.ofExistsUnique
    (T.parts.image fun I ↦ I.image slotSwap)
    (fun J hJ x hx ↦ by
      rcases Finset.mem_image.mp hJ with ⟨I, hI, rfl⟩
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      rw [Finset.mem_range, slotSwap_lt_two_mul_iff]
      exact Finset.mem_range.mp (T.subset hI hy))
    (fun x hx ↦ by
      have hx' : slotSwap x ∈ Finset.range (2 * l) := by
        rw [Finset.mem_range, slotSwap_lt_two_mul_iff]
        exact Finset.mem_range.mp hx
      refine ⟨(T.part (slotSwap x)).image slotSwap,
        ⟨Finset.mem_image_of_mem _ (T.part_mem.mpr hx'),
          Finset.mem_image.mpr ⟨slotSwap x, T.mem_part hx', slotSwap_slotSwap x⟩⟩, ?_⟩
      rintro J ⟨hJ, hxJ⟩
      rcases Finset.mem_image.mp hJ with ⟨I, hI, rfl⟩
      rcases Finset.mem_image.mp hxJ with ⟨y, hyI, hyx⟩
      have hy_eq : y = slotSwap x := by
        rw [← hyx, slotSwap_slotSwap]
      subst hy_eq
      rw [T.eq_of_mem_parts hI (T.part_mem.mpr hx') hyI (T.mem_part hx')])
    (fun h ↦ by
      rcases Finset.mem_image.mp h with ⟨I, hI, hIe⟩
      exact (T.nonempty_of_mem_parts hI).image slotSwap |>.ne_empty hIe)

@[simp]
theorem parts_slotSwapPartition {l : ℕ} (T : Finpartition (Finset.range (2 * l))) :
    (slotSwapPartition T).parts = T.parts.image (fun I ↦ I.image slotSwap) :=
  Finpartition.ofExistsUnique_parts _ _ _ _

@[simp]
theorem slotSwapPartition_slotSwapPartition {l : ℕ}
    (T : Finpartition (Finset.range (2 * l))) :
    slotSwapPartition (slotSwapPartition T) = T := by
  ext J
  simp only [parts_slotSwapPartition, Finset.mem_image]
  constructor
  · rintro ⟨K, ⟨I, hI, rfl⟩, rfl⟩
    have hinv : (I.image slotSwap).image slotSwap = I := by
      ext x
      simp only [Finset.mem_image]
      exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ ↦ by rw [← hx, ← hy, slotSwap_slotSwap]; exact hz,
        fun hx ↦ ⟨slotSwap x, ⟨x, hx, rfl⟩, slotSwap_slotSwap x⟩⟩
    rwa [hinv]
  · intro hJ
    refine ⟨J.image slotSwap, ⟨J, hJ, rfl⟩, ?_⟩
    ext x
    simp only [Finset.mem_image]
    exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ ↦ by rw [← hx, ← hy, slotSwap_slotSwap]; exact hz,
      fun hx ↦ ⟨slotSwap x, ⟨x, hx, rfl⟩, slotSwap_slotSwap x⟩⟩

theorem isTwoCombTiling_slotSwapPartition_iff {m₁ m₂ l : ℕ}
    {T : Finpartition (Finset.range (2 * l))} :
    IsTwoCombTiling m₁ m₂ l (slotSwapPartition T) ↔ IsTwoCombTiling m₁ m₂ l T := by
  have himg : ∀ T' : Finpartition (Finset.range (2 * l)),
      IsTwoCombTiling m₁ m₂ l T' → IsTwoCombTiling m₁ m₂ l (slotSwapPartition T') := by
    intro T' hT' J hJ
    rw [parts_slotSwapPartition] at hJ
    rcases Finset.mem_image.mp hJ with ⟨I, hI, rfl⟩
    rcases hT' I hI with ⟨a, rfl | rfl⟩
    · exact ⟨slotSwap a, Or.inl (image_slotSwap_combCells a m₁)⟩
    · exact ⟨slotSwap a, Or.inr (image_slotSwap_combCells a m₂)⟩
  refine ⟨fun h ↦ ?_, himg T⟩
  simpa using himg (slotSwapPartition T) h

theorem isSplittableAt_slotSwapPartition_iff {l : ℕ}
    {T : Finpartition (Finset.range (2 * l))} {j : ℕ} :
    IsSplittableAt (slotSwapPartition T) j ↔ IsSplittableAt T j := by
  have himg : ∀ T' : Finpartition (Finset.range (2 * l)),
      IsSplittableAt T' j → IsSplittableAt (slotSwapPartition T') j := by
    intro T' ⟨hj0, hjl, hsplit⟩
    refine ⟨hj0, hjl, fun J hJ ↦ ?_⟩
    rw [parts_slotSwapPartition] at hJ
    rcases Finset.mem_image.mp hJ with ⟨I, hI, rfl⟩
    rcases hsplit I hI with hlt | hge
    · refine Or.inl fun x hx ↦ ?_
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      exact slotSwap_lt_two_mul_iff.mpr (hlt y hy)
    · refine Or.inr fun x hx ↦ ?_
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      by_contra hlt'
      have hlt2 : y < 2 * j := slotSwap_lt_two_mul_iff.mp (Nat.lt_of_not_le hlt')
      have := hge y hy
      omega
  refine ⟨fun h ↦ ?_, himg T⟩
  simpa using himg (slotSwapPartition T) h

theorem isCombMetatile_slotSwapPartition_iff {m₁ m₂ l : ℕ}
    {T : Finpartition (Finset.range (2 * l))} :
    IsCombMetatile m₁ m₂ l (slotSwapPartition T) ↔ IsCombMetatile m₁ m₂ l T := by
  simp only [isCombMetatile_iff, isTwoCombTiling_slotSwapPartition_iff,
    isSplittableAt_slotSwapPartition_iff]

theorem isMixedCombMetatile_slotSwapPartition_iff {m₁ m₂ l : ℕ}
    {T : Finpartition (Finset.range (2 * l))} :
    IsMixedCombMetatile m₁ m₂ l (slotSwapPartition T) ↔ IsMixedCombMetatile m₁ m₂ l T := by
  have himg : ∀ T' : Finpartition (Finset.range (2 * l)),
      IsMixedCombMetatile m₁ m₂ l T' → IsMixedCombMetatile m₁ m₂ l (slotSwapPartition T') := by
    rintro T' ⟨hmt, ⟨I₁, hI₁, a₁, rfl⟩, ⟨I₂, hI₂, a₂, rfl⟩⟩
    refine ⟨isCombMetatile_slotSwapPartition_iff.mpr hmt, ?_, ?_⟩
    · refine ⟨(combCells 2 a₁ m₁).image slotSwap, ?_, slotSwap a₁,
        image_slotSwap_combCells a₁ m₁⟩
      rw [parts_slotSwapPartition]
      exact Finset.mem_image_of_mem _ hI₁
    · refine ⟨(combCells 2 a₂ m₂).image slotSwap, ?_, slotSwap a₂,
        image_slotSwap_combCells a₂ m₂⟩
      rw [parts_slotSwapPartition]
      exact Finset.mem_image_of_mem _ hI₂
  refine ⟨fun h ↦ ?_, himg T⟩
  simpa using himg (slotSwapPartition T) h

private lemma combCells_two_zero_union_one (m : ℕ) :
    combCells 2 0 m ∪ combCells 2 1 m = Finset.range (2 * m) := by
  ext x
  simp only [Finset.mem_union, mem_combCells_iff, Finset.mem_range]
  constructor
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
  · intro hx
    rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
    · exact Or.inl ⟨k, by omega, by omega⟩
    · exact Or.inr ⟨k, by omega, by omega⟩

private lemma start_eq_zero_of_zero_mem_combCells {p a m : ℕ}
    (h : 0 ∈ combCells p a m) : a = 0 := by
  rcases mem_combCells_iff.mp h with ⟨k, _, hk⟩
  omega

/-- Lemma 2.3, fixed-point-freeness: slot-swapping any mixed
`(m₁, m₂)`-comb metatile (`0 < m₁ < m₂`) produces a distinct mixed metatile. -/
theorem slotSwapPartition_ne_of_isMixedCombMetatile {m₁ m₂ l : ℕ} (hm₁ : 0 < m₁) (hm₁₂ : m₁ < m₂)
    {T : Finpartition (Finset.range (2 * l))} (hT : IsMixedCombMetatile m₁ m₂ l T) :
    slotSwapPartition T ≠ T := by
  intro heq
  rcases hT with ⟨⟨hl, htwo, hnosplit⟩, h1, h2⟩
  have h0_mem : 0 ∈ Finset.range (2 * l) := Finset.mem_range.mpr (by omega)
  let I₀ := T.part 0
  have hI₀_mem : I₀ ∈ T.parts := T.part_mem.mpr h0_mem
  have h0I₀ : 0 ∈ I₀ := T.mem_part h0_mem
  rcases htwo I₀ hI₀_mem with ⟨a, ha | ha⟩
  · have ha0 : a = 0 := start_eq_zero_of_zero_mem_combCells (ha ▸ h0I₀)
    subst ha0
    have hI₀_swap : I₀.image slotSwap ∈ T.parts := by
      rw [← heq, parts_slotSwapPartition]
      exact Finset.mem_image_of_mem _ hI₀_mem
    have hsub : I₀ ⊆ Finset.range (2 * l) := T.subset hI₀_mem
    rw [ha, combCells_subset_range_iff hm₁] at hsub
    have hm₁_le : m₁ ≤ l := by omega
    have hunion : I₀ ∪ I₀.image slotSwap = Finset.range (2 * m₁) := by
      rw [ha, image_slotSwap_combCells, show slotSwap 0 = 1 by decide,
        combCells_two_zero_union_one]
    rcases lt_or_eq_of_le hm₁_le with hm₁_lt | rfl
    · refine hnosplit m₁ ⟨hm₁, hm₁_lt, fun J hJ ↦ ?_⟩
      by_cases hJ0 : J = I₀
      · refine Or.inl fun x hx ↦ Finset.mem_range.mp ?_
        rw [← hunion]
        exact Finset.mem_union_left _ (hJ0 ▸ hx)
      · by_cases hJ1 : J = I₀.image slotSwap
        · refine Or.inl fun x hx ↦ Finset.mem_range.mp ?_
          rw [← hunion]
          exact Finset.mem_union_right _ (hJ1 ▸ hx)
        · refine Or.inr fun x hx ↦ ?_
          by_contra hxlt
          have hxr : x ∈ I₀ ∪ I₀.image slotSwap := hunion.symm ▸ Finset.mem_range.mpr (by omega)
          rcases Finset.mem_union.mp hxr with hx0 | hx1
          · exact hJ0 (T.eq_of_mem_parts hJ hI₀_mem hx hx0)
          · exact hJ1 (T.eq_of_mem_parts hJ hI₀_swap hx hx1)
    · rcases h2 with ⟨J, hJ, b, rfl⟩
      rcases (T.nonempty_of_mem_parts hJ) with ⟨x, hxJ⟩
      have hxr : x ∈ I₀ ∪ I₀.image slotSwap := hunion.symm ▸ T.subset hJ hxJ
      have hJeq : combCells 2 b m₂ = I₀ ∨ combCells 2 b m₂ = I₀.image slotSwap := by
        rcases Finset.mem_union.mp hxr with hx0 | hx1
        · exact Or.inl (T.eq_of_mem_parts hJ hI₀_mem hxJ hx0)
        · exact Or.inr (T.eq_of_mem_parts hJ hI₀_swap hxJ hx1)
      rcases hJeq with hJeq | hJeq
      · have hc := congrArg Finset.card hJeq
        rw [ha, card_combCells (by omega), card_combCells (by omega)] at hc
        omega
      · have hc := congrArg Finset.card hJeq
        rw [ha, image_slotSwap_combCells, card_combCells (by omega),
          card_combCells (by omega)] at hc
        omega
  · have ha0 : a = 0 := start_eq_zero_of_zero_mem_combCells (ha ▸ h0I₀)
    subst ha0
    have hI₀_swap : I₀.image slotSwap ∈ T.parts := by
      rw [← heq, parts_slotSwapPartition]
      exact Finset.mem_image_of_mem _ hI₀_mem
    have hsub : I₀ ⊆ Finset.range (2 * l) := T.subset hI₀_mem
    rw [ha, combCells_subset_range_iff (by omega)] at hsub
    have hm₂_le : m₂ ≤ l := by omega
    have hunion : I₀ ∪ I₀.image slotSwap = Finset.range (2 * m₂) := by
      rw [ha, image_slotSwap_combCells, show slotSwap 0 = 1 by decide,
        combCells_two_zero_union_one]
    rcases lt_or_eq_of_le hm₂_le with hm₂_lt | rfl
    · refine hnosplit m₂ ⟨by omega, hm₂_lt, fun J hJ ↦ ?_⟩
      by_cases hJ0 : J = I₀
      · refine Or.inl fun x hx ↦ Finset.mem_range.mp ?_
        rw [← hunion]
        exact Finset.mem_union_left _ (hJ0 ▸ hx)
      · by_cases hJ1 : J = I₀.image slotSwap
        · refine Or.inl fun x hx ↦ Finset.mem_range.mp ?_
          rw [← hunion]
          exact Finset.mem_union_right _ (hJ1 ▸ hx)
        · refine Or.inr fun x hx ↦ ?_
          by_contra hxlt
          have hxr : x ∈ I₀ ∪ I₀.image slotSwap := hunion.symm ▸ Finset.mem_range.mpr (by omega)
          rcases Finset.mem_union.mp hxr with hx0 | hx1
          · exact hJ0 (T.eq_of_mem_parts hJ hI₀_mem hx hx0)
          · exact hJ1 (T.eq_of_mem_parts hJ hI₀_swap hx hx1)
    · rcases h1 with ⟨J, hJ, b, rfl⟩
      rcases (T.nonempty_of_mem_parts hJ) with ⟨x, hxJ⟩
      have hxr : x ∈ I₀ ∪ I₀.image slotSwap := hunion.symm ▸ T.subset hJ hxJ
      have hJeq : combCells 2 b m₁ = I₀ ∨ combCells 2 b m₁ = I₀.image slotSwap := by
        rcases Finset.mem_union.mp hxr with hx0 | hx1
        · exact Or.inl (T.eq_of_mem_parts hJ hI₀_mem hxJ hx0)
        · exact Or.inr (T.eq_of_mem_parts hJ hI₀_swap hxJ hx1)
      rcases hJeq with hJeq | hJeq
      · have hc := congrArg Finset.card hJeq
        rw [ha, card_combCells (by omega), card_combCells (by omega)] at hc
        omega
      · have hc := congrArg Finset.card hJeq
        rw [ha, image_slotSwap_combCells, card_combCells (by omega),
          card_combCells (by omega)] at hc
        omega

private lemma even_card_of_involution {α : Type*} (s : Finset α) (f : α → α)
    (hf_mem : ∀ x ∈ s, f x ∈ s) (hf_invol : ∀ x ∈ s, f (f x) = x)
    (hf_ne : ∀ x ∈ s, f x ≠ x) : Even #s := by
  classical
  have hstrong : ∀ n : ℕ, ∀ t : Finset α, #t = n →
      (∀ x ∈ t, f x ∈ t) → (∀ x ∈ t, f (f x) = x) → (∀ x ∈ t, f x ≠ x) → Even #t := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro t ht_card ht_mem ht_invol ht_ne
      rcases t.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp
      · let t' := (t.erase x).erase (f x)
        have hfx : f x ∈ t.erase x := Finset.mem_erase.mpr ⟨ht_ne x hx, ht_mem x hx⟩
        have hcard : #t' = n - 2 := by
          have h1 : #(t.erase x) + 1 = #t := Finset.card_erase_add_one hx
          have h2 : #t' + 1 = #(t.erase x) := Finset.card_erase_add_one hfx
          omega
        have heven : Even #t' := by
          refine ih (n - 2) (by
            have hpos := Finset.card_pos.mpr ⟨x, hx⟩
            rw [← ht_card]
            omega) t' hcard ?_ ?_ ?_
          · intro y hy
            rcases Finset.mem_erase.mp hy with ⟨hy_ne_fx, hy_er⟩
            rcases Finset.mem_erase.mp hy_er with ⟨hy_ne_x, hy_t⟩
            refine Finset.mem_erase.mpr ⟨fun hfy ↦ hy_ne_x ?_, Finset.mem_erase.mpr
              ⟨fun hfy ↦ hy_ne_fx ?_, ht_mem y hy_t⟩⟩
            · rw [← ht_invol y hy_t, hfy, ht_invol x hx]
            · rw [← ht_invol y hy_t, hfy]
          · intro y hy
            exact ht_invol y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
          · intro y hy
            exact ht_ne y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
        have hcard_eq : #t = #t' + 2 := by
          have h1 : #(t.erase x) + 1 = #t := Finset.card_erase_add_one hx
          have h2 : #t' + 1 = #(t.erase x) := Finset.card_erase_add_one hfx
          omega
        rw [hcard_eq]
        exact heven.add (by decide)
  exact hstrong #s s rfl hf_mem hf_invol hf_ne

/-- Lemma 2.3: for `0 < m₁ < m₂`, mixed `(m₁, m₂)`-comb metatiles of
length `l` occur in slot-swapped pairs, so `mixedCombMetatiles m₁ m₂ l` has even cardinality. -/
theorem even_card_mixedCombMetatiles {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₁₂ : m₁ < m₂) (l : ℕ) :
    Even #(mixedCombMetatiles m₁ m₂ l) :=
  even_card_of_involution (mixedCombMetatiles m₁ m₂ l) slotSwapPartition
    (fun _ hT ↦ mem_mixedCombMetatiles.mpr
      (isMixedCombMetatile_slotSwapPartition_iff.mpr (mem_mixedCombMetatiles.mp hT)))
    (fun T _ ↦ slotSwapPartition_slotSwapPartition T)
    (fun _ hT ↦ slotSwapPartition_ne_of_isMixedCombMetatile hm₁ hm₁₂
      (mem_mixedCombMetatiles.mp hT))

/-- Lemma 2.3: `Even (mixedCombMetatileCount m₁ m₂ l)` for `0 < m₁ < m₂`. -/
theorem even_mixedCombMetatileCount {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₁₂ : m₁ < m₂) (l : ℕ) :
    Even (mixedCombMetatileCount m₁ m₂ l) :=
  even_card_mixedCombMetatiles hm₁ hm₁₂ l

end HalfCellCombsAndMetatiles

end Papers.arxiv_2107_02589

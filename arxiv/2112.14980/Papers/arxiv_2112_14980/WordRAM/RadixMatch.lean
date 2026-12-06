module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aya Bernstine, Yehonatan Mizrahi,
   "Efficiently Enumerating Scaled Copies of Point Set Patterns", arXiv:2112.14980v1,
   https://arxiv.org/abs/2112.14980. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14980.WordRAM.Primitives

import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Tactic.Realize

/-!
# Certified Multi-Key Radix Sort and Linear Sweep-Line Query Matching

This module implements and certifies (`RealizesBounded .exact`) zero-allocation Word-RAM
subroutines built on `countingSortProg` and `copyRangeProg`:

## Main definitions

* `ModifiesThreeRanges`: fixed-frontier memory framing predicate over three ranges.
* `LexLtFrom`, `KeyEqFrom`: suffix lexicographic order and equality on `d`-tuple keys.
* `radixSortMultiProg`: `d`-pass stable base-`B` lexicographic radix sort in `O(d · (m + B))`
  operations and zero dynamic allocation.
* `eqTupleProg`: `d`-coordinate tuple equality test in `3 · d` memory operations.
* `sweepMatchProg`: single linear scan over a stably radix-sorted permutation of `n` input points
  (`0 .. n - 1`) and `q` query points (`n .. n + q - 1`), recording in `matchOut[k]` either
  `p + 1` for a matching input index `p < n` or `0` if unmatched, in `O(d · (n + q))` operations.

## Main results

* `wellFormed_clientState`: any admissible `Memory.Prog` execution preserves `Memory.WellFormed`.
* `radixSortMultiProg_spec`, `radixSortMultiProg_realizesBounded`: permutation, lexicographic
  sortedness, and stability across all `d` key coordinates.
* `eqTupleProg_spec`, `eqTupleProg_realizesBounded`: exact tuple equality check.
* `sweepMatchProg_spec`, `sweepMatchProg_realizesBounded`: exact soundness, completeness, and
  uniqueness under injective input tuples.
* `clientResult_iterate_succ`: result-unfolding helper for `iterate` reused across downstream
  Word-RAM loop proofs.
-/

public section

namespace Papers.arxiv_2112_14980

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Memory Well-Formedness Preservation and Three-Range Framing -/

/-- Any single admissible `Memory.Op` preserves `Memory.WellFormed w`. -/
private theorem wellFormed_step {w : ℕ} {s : Memory.State} {o : Memory.Op}
    (hwf : Memory.WellFormed w s) (hv : (Memory.spec w).valid s o) :
    Memory.WellFormed w (Memory.step s o).1 := by
  cases o with
  | read a => exact hwf
  | write a v =>
    refine ⟨hwf.1, fun x ↦ ?_⟩
    by_cases hx : x = a
    · subst hx; simpa [Memory.step] using hv.2
    · simpa [Memory.step, Function.update_of_ne hx] using hwf.2 x
  | alloc k =>
    refine ⟨hv, fun x ↦ ?_⟩
    by_cases hown : Block.Owns ⟨s.frontier, k⟩ x
    · have hzero : clear s.mem s.frontier k x = 0 := by
        have hlo : s.frontier ≤ x := hown.1
        have hhi : x < s.frontier + k := hown.2
        have hsub : x = s.frontier + (x - s.frontier) := by omega
        rw [hsub]
        exact Block.realizes_clear s.mem s.frontier k ⟨x - s.frontier, by dsimp only; omega⟩
      change Fits w (clear s.mem s.frontier k x)
      rw [hzero]
      exact fits_zero w
    · change Fits w (clear s.mem s.frontier k x)
      rw [clear_of_not_owns hown]
      exact hwf.2 x
  | allocDirty k =>
    exact ⟨hv, hwf.2⟩

/-- Any admissible `Memory.Prog` execution preserves `Memory.WellFormed w`. -/
theorem wellFormed_clientState {w : ℕ} {α : Type} (p : Memory.Prog α) {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hv : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p)) :
    Memory.WellFormed w ((Memory.spec 0).clientState s p) := by
  induction p generalizing s with
  | pure a => exact hwf
  | liftBind o cont ih =>
    simp only [StateTransitionSpec.clientHistory, StateTransitionSpec.runClient] at hv
    obtain ⟨hvo, hvrest⟩ := hv
    have hwf1 := wellFormed_step hwf hvo
    have hrest : (Memory.spec w).ValidHistory (Memory.step s o).1
        ((Memory.spec w).clientHistory (Memory.step s o).1 (cont (Memory.step s o).2)) := hvrest
    exact ih (Memory.step s o).2 hwf1 hrest

/-- Unfold one step of `iterate` under `(Memory.spec 0).clientResult`. -/
theorem clientResult_iterate_succ {δ α : Type} (step : δ × α → Memory.Prog α)
    (d : δ) (k : ℕ) (a : α) (s : Memory.State) :
    (Memory.spec 0).clientResult s (iterate step d (k + 1) a) =
      (Memory.spec 0).clientResult ((Memory.spec 0).clientState s (step (d, a)))
        (iterate step d k ((Memory.spec 0).clientResult s (step (d, a)))) :=
  StateTransitionSpec.clientResult_bind (D := Memory.spec 0) (step (d, a)) (iterate step d k) s

/-- `s₁` preserves `s₀.frontier` and agrees with `s₀` outside the union of three ranges. -/
@[expose] def ModifiesThreeRanges (b₁ l₁ b₂ l₂ b₃ l₃ : ℕ) (s₀ s₁ : Memory.State) : Prop :=
  s₁.frontier = s₀.frontier ∧
  ∀ a, (a < b₁ ∨ b₁ + l₁ ≤ a) → (a < b₂ ∨ b₂ + l₂ ≤ a) → (a < b₃ ∨ b₃ + l₃ ≤ a) →
    s₁.mem a = s₀.mem a

theorem ModifiesThreeRanges.refl (b₁ l₁ b₂ l₂ b₃ l₃ : ℕ) (s : Memory.State) :
    ModifiesThreeRanges b₁ l₁ b₂ l₂ b₃ l₃ s s :=
  ⟨rfl, fun _ _ _ _ ↦ rfl⟩

theorem ModifiesThreeRanges.trans {b₁ l₁ b₂ l₂ b₃ l₃ : ℕ} {s₀ s₁ s₂ : Memory.State}
    (h₁ : ModifiesThreeRanges b₁ l₁ b₂ l₂ b₃ l₃ s₀ s₁)
    (h₂ : ModifiesThreeRanges b₁ l₁ b₂ l₂ b₃ l₃ s₁ s₂) :
    ModifiesThreeRanges b₁ l₁ b₂ l₂ b₃ l₃ s₀ s₂ :=
  ⟨h₂.1.trans h₁.1, fun a h1 h2 h3 ↦ (h₂.2 a h1 h2 h3).trans (h₁.2 a h1 h2 h3)⟩

theorem ModifiesRange.toThreeFirst {b₁ l₁ b₂ l₂ b₃ l₃ : ℕ} {s₀ s₁ : Memory.State}
    (h : ModifiesRange b₁ l₁ s₀ s₁) : ModifiesThreeRanges b₁ l₁ b₂ l₂ b₃ l₃ s₀ s₁ :=
  ⟨h.1, fun a h1 _ _ ↦ h.2 a h1⟩

theorem ModifiesTwoRanges.toThreeLast {b₁ l₁ b₂ l₂ b₃ l₃ : ℕ} {s₀ s₁ : Memory.State}
    (h : ModifiesTwoRanges b₂ l₂ b₃ l₃ s₀ s₁) : ModifiesThreeRanges b₁ l₁ b₂ l₂ b₃ l₃ s₀ s₁ :=
  ⟨h.1, fun a _ h2 h3 ↦ h.2 a h2 h3⟩

/-! ### Suffix Lexicographic Order on Key Tuples -/

/-- Tuple equality on coordinates `c ≤ j < d`. -/
@[expose] def KeyEqFrom (key : ℕ → ℕ → ℕ) (d c : ℕ) (x y : ℕ) : Prop :=
  ∀ j, c ≤ j → j < d → key j x = key j y

/-- Strict lexicographic order on coordinates `c ≤ j < d`. -/
@[expose] def LexLtFrom (key : ℕ → ℕ → ℕ) (d c : ℕ) (x y : ℕ) : Prop :=
  ∃ j, c ≤ j ∧ j < d ∧ (∀ t, c ≤ t → t < j → key t x = key t y) ∧ key j x < key j y

theorem keyEqFrom_refl (key : ℕ → ℕ → ℕ) (d c x : ℕ) : KeyEqFrom key d c x x :=
  fun _ _ _ ↦ rfl

theorem keyEqFrom_symm {key : ℕ → ℕ → ℕ} {d c x y : ℕ} (h : KeyEqFrom key d c x y) :
    KeyEqFrom key d c y x :=
  fun j h1 h2 ↦ (h j h1 h2).symm

theorem keyEqFrom_trans {key : ℕ → ℕ → ℕ} {d c x y z : ℕ}
    (h₁ : KeyEqFrom key d c x y) (h₂ : KeyEqFrom key d c y z) : KeyEqFrom key d c x z :=
  fun j h1 h2 ↦ (h₁ j h1 h2).trans (h₂ j h1 h2)

theorem keyEqFrom_iff {key : ℕ → ℕ → ℕ} {d c x y : ℕ} :
    KeyEqFrom key d c x y ↔ ∀ j, c ≤ j → j < d → key j x = key j y :=
  Iff.rfl

theorem not_lexLtFrom_of_keyEqFrom {key : ℕ → ℕ → ℕ} {d c x y : ℕ}
    (heq : KeyEqFrom key d c x y) : ¬ LexLtFrom key d c x y := by
  rintro ⟨j, hcj, hjd, _, hlt⟩
  have := heq j hcj hjd
  omega

theorem lexLtFrom_asymm {key : ℕ → ℕ → ℕ} {d c x y : ℕ}
    (h₁ : LexLtFrom key d c x y) (h₂ : LexLtFrom key d c y x) : False := by
  rcases h₁ with ⟨j₁, hc1, hd1, heq1, hlt1⟩
  rcases h₂ with ⟨j₂, hc2, hd2, heq2, hlt2⟩
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · have := heq2 j₁ hc1 hlt; omega
  · omega
  · have := heq1 j₂ hc2 hgt; omega

theorem lexLtFrom_step {key : ℕ → ℕ → ℕ} {d c x y : ℕ} (hc : c < d) :
    LexLtFrom key d c x y ↔
      key c x < key c y ∨ (key c x = key c y ∧ LexLtFrom key d (c + 1) x y) := by
  constructor
  · rintro ⟨j, hcj, hjd, heq, hlt⟩
    rcases eq_or_lt_of_le hcj with rfl | hlt_c
    · exact Or.inl hlt
    · exact Or.inr ⟨heq c le_rfl hlt_c, j, by omega, hjd, fun t h1 h2 ↦ heq t (by omega) h2, hlt⟩
  · rintro (hlt | ⟨heqc, j, hc1, hjd, heq, hlt⟩)
    · exact ⟨c, le_rfl, hc, fun _ h1 h2 ↦ by omega, hlt⟩
    · refine ⟨j, by omega, hjd, fun t h1 h2 ↦ ?_, hlt⟩
      rcases eq_or_lt_of_le h1 with rfl | hgt
      · exact heqc
      · exact heq t (by omega) h2

theorem keyEqFrom_step {key : ℕ → ℕ → ℕ} {d c x y : ℕ} (hc : c < d) :
    KeyEqFrom key d c x y ↔ key c x = key c y ∧ KeyEqFrom key d (c + 1) x y := by
  constructor
  · intro h
    exact ⟨h c le_rfl hc, fun j h1 h2 ↦ h j (by omega) h2⟩
  · rintro ⟨heqc, hrest⟩ j h1 h2
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact heqc
    · exact hrest j (by omega) h2

theorem lexLtFrom_trans_keyEqFrom {key : ℕ → ℕ → ℕ} {d c x y z : ℕ}
    (h₁ : LexLtFrom key d c x y) (h₂ : KeyEqFrom key d c y z) : LexLtFrom key d c x z := by
  rcases h₁ with ⟨j, hcj, hjd, heq, hlt⟩
  exact ⟨j, hcj, hjd, fun t h1 h2 ↦ (heq t h1 h2).trans (h₂ t h1 (by omega)),
    by rw [← h₂ j hcj hjd]; exact hlt⟩

theorem keyEqFrom_trans_lexLtFrom {key : ℕ → ℕ → ℕ} {d c x y z : ℕ}
    (h₁ : KeyEqFrom key d c x y) (h₂ : LexLtFrom key d c y z) : LexLtFrom key d c x z := by
  rcases h₂ with ⟨j, hcj, hjd, heq, hlt⟩
  exact ⟨j, hcj, hjd, fun t h1 h2 ↦ (h₁ t h1 (by omega)).trans (heq t h1 h2),
    by rw [h₁ j hcj hjd]; exact hlt⟩

theorem lexLtFrom_trans {key : ℕ → ℕ → ℕ} {d c x y z : ℕ}
    (h₁ : LexLtFrom key d c x y) (h₂ : LexLtFrom key d c y z) : LexLtFrom key d c x z := by
  rcases h₁ with ⟨j₁, hc1, hd1, heq1, hlt1⟩
  rcases h₂ with ⟨j₂, hc2, hd2, heq2, hlt2⟩
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · refine ⟨j₁, hc1, hd1, fun t h1 h2 ↦ (heq1 t h1 h2).trans (heq2 t h1 (by omega)), ?_⟩
    rw [← heq2 j₁ hc1 hlt]; exact hlt1
  · refine ⟨j₁, hc1, hd1, fun t h1 h2 ↦ (heq1 t h1 h2).trans (heq2 t h1 h2), by omega⟩
  · refine ⟨j₂, hc2, hd2, fun t h1 h2 ↦ (heq1 t h1 (by omega)).trans (heq2 t h1 h2), ?_⟩
    rw [heq1 j₂ hc2 hgt]; exact hlt2

/-! ### Multi-Pass Stable Base-`B` Radix Sort (`radixSortMultiProg`) -/

/-- Arguments for `d`-pass stable base-`B` radix sort of `arr[0..m)` using scratch `tmp[0..m)`
and `cnt[0..B)` and key-pointer table `keyPtrs[0..d)`. Coordinate `0` is most significant. -/
structure RadixSortArgs where
  /-- Input/output item array base address (length `m`). -/
  arr : ℕ
  /-- Scratch item array base address (length `m`). -/
  tmp : ℕ
  /-- Scratch bucket-count array base address (length `B`). -/
  cnt : ℕ
  /-- Array of `d` base pointers `keyPtrs[0..d)` to key lookup tables. -/
  keyPtrs : ℕ
  /-- Number of key coordinates `d`. -/
  d : ℕ
  /-- Number of items `m`. -/
  m : ℕ
  /-- Bucket bound `B`. -/
  B : ℕ

/-- Register tuple equivalence for `RadixSortArgs`. -/
@[expose] def RadixSortArgs.equiv :
    RadixSortArgs ≃ (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ where
  toFun a := ((((((a.arr, a.tmp), a.cnt), a.keyPtrs), a.d), a.m), a.B)
  invFun := fun ((((((a, t), c), k), d), m), b) ↦ ⟨a, t, c, k, d, m, b⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding RadixSortArgs := .ofEquiv RadixSortArgs.equiv

private def radixPassStep (env : RadixSortArgs × ℕ) : Memory.Prog ℕ := do
  let c := env.2 - 1
  let kPtr ← Memory.read (env.1.keyPtrs + c)
  countingSortProg ⟨env.1.arr, env.1.tmp, kPtr, env.1.cnt, env.1.m, env.1.B⟩
  copyRangeProg ⟨env.1.tmp, env.1.arr, env.1.m⟩
  pure c

/-- Stably sort `args.arr[0..args.m)` lexicographically by the `args.d` key tables pointed to by
`args.keyPtrs[0..args.d)`, from least significant (`d - 1`) to most significant (`0`). -/
def radixSortMultiProg (args : RadixSortArgs) : Memory.Prog Unit := do
  let _ ← iterate radixPassStep args args.d args.d
  pure ()

/-- Entry preconditions for `radixSortMultiProg`: bounds, pairwise disjointness of working arrays,
and key-table ranges below `args.B`. -/
@[expose] def RadixSortValid (args : RadixSortArgs) (s : Memory.State) : Prop :=
  args.arr + args.m ≤ s.frontier ∧
  args.tmp + args.m ≤ s.frontier ∧
  args.cnt + args.B ≤ s.frontier ∧
  args.keyPtrs + args.d ≤ s.frontier ∧
  (args.arr + args.m ≤ args.tmp ∨ args.tmp + args.m ≤ args.arr) ∧
  (args.arr + args.m ≤ args.cnt ∨ args.cnt + args.B ≤ args.arr) ∧
  (args.tmp + args.m ≤ args.cnt ∨ args.cnt + args.B ≤ args.tmp) ∧
  (args.keyPtrs + args.d ≤ args.arr ∨ args.arr + args.m ≤ args.keyPtrs) ∧
  (args.keyPtrs + args.d ≤ args.tmp ∨ args.tmp + args.m ≤ args.keyPtrs) ∧
  (args.keyPtrs + args.d ≤ args.cnt ∨ args.cnt + args.B ≤ args.keyPtrs) ∧
  (∀ c < args.d, ∀ i < args.m,
    s.mem (args.keyPtrs + c) + s.mem (args.arr + i) < s.frontier) ∧
  (∀ c < args.d, ∀ i < args.m,
    s.mem (args.keyPtrs + c) + s.mem (args.arr + i) < args.arr ∨
    args.arr + args.m ≤ s.mem (args.keyPtrs + c) + s.mem (args.arr + i)) ∧
  (∀ c < args.d, ∀ i < args.m,
    s.mem (args.keyPtrs + c) + s.mem (args.arr + i) < args.tmp ∨
    args.tmp + args.m ≤ s.mem (args.keyPtrs + c) + s.mem (args.arr + i)) ∧
  (∀ c < args.d, ∀ i < args.m,
    s.mem (args.keyPtrs + c) + s.mem (args.arr + i) < args.cnt ∨
    args.cnt + args.B ≤ s.mem (args.keyPtrs + c) + s.mem (args.arr + i)) ∧
  (∀ c < args.d, ∀ i < args.m,
    s.mem (s.mem (args.keyPtrs + c) + s.mem (args.arr + i)) < args.B)

private theorem countingSort_pos_order (keyFn : ℕ → ℕ) {m i₁ i₂ : ℕ}
    (hi₁ : i₁ < m) (hi₂ : i₂ < m)
    (hlt : Cslib.Algorithms.CountingSort.position keyFn m i₁ <
      Cslib.Algorithms.CountingSort.position keyFn m i₂) :
    keyFn i₁ < keyFn i₂ ∨ (keyFn i₁ = keyFn i₂ ∧ i₁ < i₂) := by
  rcases lt_trichotomy (keyFn i₁) (keyFn i₂) with h | h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
    · omega
    · have := Cslib.Algorithms.CountingSort.position_lt_same keyFn m hgt h.symm
      omega
  · have := Cslib.Algorithms.CountingSort.position_lt_key keyFn hi₂ h
    omega

/-- One step of `radixPassStep`: executes a stable counting-sort pass on coordinate `k` and
copies the result back to `args.arr`. -/
private theorem radixPassStep_spec {w : ℕ} (args : RadixSortArgs) {s t : Memory.State}
    (hv : RadixSortValid args s) (hm_fit : Fits w args.m)
    {k : ℕ} (hk : k < args.d) (hwf_t : Memory.WellFormed w t)
    (hmod : ModifiesThreeRanges args.arr args.m args.cnt args.B args.tmp args.m s t)
    {σ : Equiv.Perm (Fin args.m)}
    (hσ_eq : ∀ i : Fin args.m, t.mem (args.arr + i.1) = s.mem (args.arr + (σ i).1)) :
    let keyFn : ℕ → ℕ := fun i ↦ s.mem (s.mem (args.keyPtrs + k) + t.mem (args.arr + i))
    let t' := (Memory.spec 0).clientState t (radixPassStep (args, k + 1))
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (radixPassStep (args, k + 1))) ∧
    (Memory.spec 0).clientResult t (radixPassStep (args, k + 1)) = k ∧
    ModifiesThreeRanges args.arr args.m args.cnt args.B args.tmp args.m s t' ∧
    Memory.WellFormed w t' ∧
    (∀ i < args.m,
      t'.mem (args.arr + Cslib.Algorithms.CountingSort.position keyFn args.m i) =
        t.mem (args.arr + i)) ∧
    memoryCost (radixPassStep (args, k + 1)) t ≤ 3 * args.B + 11 * args.m + 1 := by
  intro keyFn
  obtain ⟨harr_fr, htmp_fr, hcnt_fr, hkptrs_fr, hat, hac, htc, hka, hkt, hkc,
    hk_fr, hk_da, hk_dt, hk_dc, hk_lt⟩ := hv
  have hkptr_eq : t.mem (args.keyPtrs + k) = s.mem (args.keyPtrs + k) :=
    hmod.2 (args.keyPtrs + k) (by omega) (by omega) (by omega)
  let kPtr := s.mem (args.keyPtrs + k)
  have hkey_fr_t : ∀ i < args.m, kPtr + t.mem (args.arr + i) < t.frontier := by
    intro i hi
    rw [hmod.1, hσ_eq ⟨i, hi⟩]
    exact hk_fr k hk (σ ⟨i, hi⟩).1 (σ ⟨i, hi⟩).2
  have hkey_dc_t : ∀ i < args.m,
      kPtr + t.mem (args.arr + i) < args.cnt ∨ args.cnt + args.B ≤ kPtr + t.mem (args.arr + i) := by
    intro i hi
    rw [hσ_eq ⟨i, hi⟩]
    exact hk_dc k hk (σ ⟨i, hi⟩).1 (σ ⟨i, hi⟩).2
  have hkey_dt_t : ∀ i < args.m,
      kPtr + t.mem (args.arr + i) < args.tmp ∨ args.tmp + args.m ≤ kPtr + t.mem (args.arr + i) := by
    intro i hi
    rw [hσ_eq ⟨i, hi⟩]
    exact hk_dt k hk (σ ⟨i, hi⟩).1 (σ ⟨i, hi⟩).2
  have hkey_mem_t : ∀ i < args.m, t.mem (kPtr + t.mem (args.arr + i)) = keyFn i := by
    intro i hi
    have hda := hk_da k hk (σ ⟨i, hi⟩).1 (σ ⟨i, hi⟩).2
    have hdt := hk_dt k hk (σ ⟨i, hi⟩).1 (σ ⟨i, hi⟩).2
    have hdc := hk_dc k hk (σ ⟨i, hi⟩).1 (σ ⟨i, hi⟩).2
    dsimp only [keyFn, kPtr]
    rw [hσ_eq ⟨i, hi⟩]
    exact hmod.2 _ hda hdc hdt
  have hkey_lt_t : ∀ i < args.m, t.mem (kPtr + t.mem (args.arr + i)) < args.B := by
    intro i hi
    rw [hkey_mem_t i hi]
    dsimp only [keyFn]
    rw [hσ_eq ⟨i, hi⟩]
    exact hk_lt k hk (σ ⟨i, hi⟩).1 (σ ⟨i, hi⟩).2
  have hcs := countingSortProg_spec (w := w)
    ⟨args.arr, args.tmp, kPtr, args.cnt, args.m, args.B⟩ (s := t)
    (by rw [hmod.1]; exact harr_fr) (by rw [hmod.1]; exact htmp_fr) (by rw [hmod.1]; exact hcnt_fr)
    hac hat htc hkey_fr_t hkey_dc_t hkey_dt_t hkey_lt_t hwf_t hm_fit
  obtain ⟨hv_cs, hmod_cs, hdst_cs, hcost_cs⟩ := hcs
  let t₁ := (Memory.spec 0).clientState t
    (countingSortProg ⟨args.arr, args.tmp, kPtr, args.cnt, args.m, args.B⟩)
  have hwf_t₁ : Memory.WellFormed w t₁ := wellFormed_clientState _ hwf_t hv_cs
  have hcp := copyRangeProg_spec (w := w) ⟨args.tmp, args.arr, args.m⟩ (s := t₁)
    (by rw [hmod_cs.1, hmod.1]; exact htmp_fr)
    (by rw [hmod_cs.1, hmod.1]; exact harr_fr) (Or.symm hat) hwf_t₁
  obtain ⟨hv_cp, hmod_cp, hdst_cp, hcost_cp⟩ := hcp
  have hsub_k : k + 1 - 1 = k := by omega
  have hval : (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (radixPassStep (args, k + 1))) := by
    unfold radixPassStep
    dsimp only
    rw [hsub_k]
    refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
    rw [hkptr_eq]
    refine validHistory_bind_step hv_cs ?_
    rw [clientState_width]
    exact validHistory_bind_step hv_cp (validHistory_pure w _ _)
  have hst : (Memory.spec 0).clientState t (radixPassStep (args, k + 1)) =
      (Memory.spec 0).clientState t₁ (copyRangeProg ⟨args.tmp, args.arr, args.m⟩) := by
    unfold radixPassStep
    rw [clientState_bind_read, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
    dsimp only
    rw [hsub_k, hkptr_eq]
  have hres : (Memory.spec 0).clientResult t (radixPassStep (args, k + 1)) = k := by
    unfold radixPassStep
    rw [clientResult_bind_read, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
    dsimp only
    omega
  have hmod' : ModifiesThreeRanges args.arr args.m args.cnt args.B args.tmp args.m s
      ((Memory.spec 0).clientState t (radixPassStep (args, k + 1))) := by
    rw [hst]
    exact (hmod.trans hmod_cs.toThreeLast).trans hmod_cp.toThreeFirst
  have hwf' : Memory.WellFormed w ((Memory.spec 0).clientState t (radixPassStep (args, k + 1))) :=
    wellFormed_clientState _ hwf_t hval
  have hpos_eq : ∀ i < args.m,
      Cslib.Algorithms.CountingSort.position
        (fun j ↦ t.mem (kPtr + t.mem (args.arr + j))) args.m i =
      Cslib.Algorithms.CountingSort.position keyFn args.m i := by
    intro i hi
    unfold Cslib.Algorithms.CountingSort.position
    have heq_f : ∀ j < args.m, t.mem (kPtr + t.mem (args.arr + j)) = keyFn j := hkey_mem_t
    have h1 : Nat.count (fun j ↦ t.mem (kPtr + t.mem (args.arr + j)) <
        t.mem (kPtr + t.mem (args.arr + i))) args.m =
        Nat.count (fun j ↦ keyFn j < keyFn i) args.m := by
      simp only [Nat.count_eq_card_filter_range]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor <;> rintro ⟨hj, hlt⟩ <;> exact ⟨hj, by simpa [heq_f j hj, heq_f i hi] using hlt⟩
    have h2 : Nat.count (fun j ↦ t.mem (kPtr + t.mem (args.arr + j)) =
        t.mem (kPtr + t.mem (args.arr + i))) i =
        Nat.count (fun j ↦ keyFn j = keyFn i) i := by
      simp only [Nat.count_eq_card_filter_range]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor <;> rintro ⟨hj, heq⟩ <;>
        exact ⟨hj, by simpa [heq_f j (lt_trans hj hi), heq_f i hi] using heq⟩
    rw [h1, h2]
  have hdst' : ∀ i < args.m,
      ((Memory.spec 0).clientState t (radixPassStep (args, k + 1))).mem
        (args.arr + Cslib.Algorithms.CountingSort.position keyFn args.m i) =
      t.mem (args.arr + i) := by
    intro i hi
    rw [hst]
    have hlt := Cslib.Algorithms.CountingSort.position_lt keyFn hi
    rw [hdst_cp _ hlt, ← hpos_eq i hi]
    exact hdst_cs i hi
  have hcost : memoryCost (radixPassStep (args, k + 1)) t ≤ 3 * args.B + 11 * args.m + 1 := by
    unfold radixPassStep
    dsimp only
    rw [hsub_k, memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hkptr_eq,
      memoryCost_bind', memoryCost_bind', memoryCost_pure]
    change 1 +
      (memoryCost (countingSortProg ⟨args.arr, args.tmp, kPtr, args.cnt, args.m, args.B⟩) t +
        (memoryCost (copyRangeProg ⟨args.tmp, args.arr, args.m⟩) t₁ + 0)) ≤
      3 * args.B + 11 * args.m + 1
    dsimp only at hcost_cs hcost_cp
    omega
  exact ⟨hval, hres, hmod', hwf', hdst', hcost⟩

/-- Exact correctness, lexicographic stability, framing, and `O(d · (m + B))` memory cost of
`radixSortMultiProg`. -/
theorem radixSortMultiProg_spec {w : ℕ} (args : RadixSortArgs) {s : Memory.State}
    (hv : RadixSortValid args s) (hwf : Memory.WellFormed w s) (hm_fit : Fits w args.m) :
    let key : ℕ → ℕ → ℕ := fun c v ↦ s.mem (s.mem (args.keyPtrs + c) + v)
    let s' := (Memory.spec 0).clientState s (radixSortMultiProg args)
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (radixSortMultiProg args)) ∧
    ModifiesThreeRanges args.arr args.m args.cnt args.B args.tmp args.m s s' ∧
    (∃ σ : Equiv.Perm (Fin args.m),
      (∀ i : Fin args.m, s'.mem (args.arr + i.1) = s.mem (args.arr + (σ i).1)) ∧
      (∀ p q : Fin args.m, p.1 < q.1 →
        LexLtFrom key args.d 0 (s'.mem (args.arr + p.1)) (s'.mem (args.arr + q.1)) ∨
        (KeyEqFrom key args.d 0 (s'.mem (args.arr + p.1)) (s'.mem (args.arr + q.1)) ∧
          (σ p).1 < (σ q).1))) ∧
    memoryCost (radixSortMultiProg args) s ≤ args.d * (3 * args.B + 11 * args.m + 1) := by
  intro key
  have hloop : ∀ k t, k ≤ args.d → Memory.WellFormed w t →
      ModifiesThreeRanges args.arr args.m args.cnt args.B args.tmp args.m s t →
      (∃ σ : Equiv.Perm (Fin args.m),
        (∀ i : Fin args.m, t.mem (args.arr + i.1) = s.mem (args.arr + (σ i).1)) ∧
        (∀ p q : Fin args.m, p.1 < q.1 →
          LexLtFrom key args.d k (t.mem (args.arr + p.1)) (t.mem (args.arr + q.1)) ∨
          (KeyEqFrom key args.d k (t.mem (args.arr + p.1)) (t.mem (args.arr + q.1)) ∧
            (σ p).1 < (σ q).1))) →
      let t' := (Memory.spec 0).clientState t (iterate radixPassStep args k k)
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate radixPassStep args k k)) ∧
      ModifiesThreeRanges args.arr args.m args.cnt args.B args.tmp args.m s t' ∧
      (∃ σ' : Equiv.Perm (Fin args.m),
        (∀ i : Fin args.m, t'.mem (args.arr + i.1) = s.mem (args.arr + (σ' i).1)) ∧
        (∀ p q : Fin args.m, p.1 < q.1 →
          LexLtFrom key args.d 0 (t'.mem (args.arr + p.1)) (t'.mem (args.arr + q.1)) ∨
          (KeyEqFrom key args.d 0 (t'.mem (args.arr + p.1)) (t'.mem (args.arr + q.1)) ∧
            (σ' p).1 < (σ' q).1))) ∧
      memoryCost (iterate radixPassStep args k k) t ≤ k * (3 * args.B + 11 * args.m + 1) := by
    intro k
    induction k with
    | zero =>
      intro t _ _ hmod hperm
      exact ⟨validHistory_pure w t _, hmod, hperm, by simp [iterate]⟩
    | succ k ih =>
      intro t hk_le hwf_t hmod ⟨σ, hσ_eq, hσ_sort⟩
      have hk : k < args.d := by omega
      obtain ⟨hv1, hres1, hmod1, hwf1, hdst1, hcost1⟩ :=
        radixPassStep_spec (w := w) args hv hm_fit hk hwf_t hmod hσ_eq
      let keyFn : ℕ → ℕ := fun i ↦ key k (t.mem (args.arr + i))
      let t₁ := (Memory.spec 0).clientState t (radixPassStep (args, k + 1))
      let posEquiv : Equiv.Perm (Fin args.m) :=
        Equiv.ofBijective
          (fun i : Fin args.m ↦ ⟨Cslib.Algorithms.CountingSort.position keyFn args.m i.1,
            Cslib.Algorithms.CountingSort.position_lt keyFn i.2⟩)
          (Cslib.Algorithms.CountingSort.position_bijective keyFn args.m)
      let σ₁ : Equiv.Perm (Fin args.m) := posEquiv.symm.trans σ
      have hσ₁_eq : ∀ i : Fin args.m, t₁.mem (args.arr + i.1) = s.mem (args.arr + (σ₁ i).1) := by
        intro i
        have hpos_inv : posEquiv (posEquiv.symm i) = i := posEquiv.apply_symm_apply i
        have hval_inv : Cslib.Algorithms.CountingSort.position keyFn args.m (posEquiv.symm i).1 =
            i.1 := congrArg Fin.val hpos_inv
        calc t₁.mem (args.arr + i.1)
            = t₁.mem (args.arr +
                Cslib.Algorithms.CountingSort.position keyFn args.m (posEquiv.symm i).1) := by
              rw [hval_inv]
          _ = t.mem (args.arr + (posEquiv.symm i).1) := hdst1 _ (posEquiv.symm i).2
          _ = s.mem (args.arr + (σ₁ i).1) := hσ_eq (posEquiv.symm i)
      have hσ₁_sort : ∀ p q : Fin args.m, p.1 < q.1 →
          LexLtFrom key args.d k (t₁.mem (args.arr + p.1)) (t₁.mem (args.arr + q.1)) ∨
          (KeyEqFrom key args.d k (t₁.mem (args.arr + p.1)) (t₁.mem (args.arr + q.1)) ∧
            (σ₁ p).1 < (σ₁ q).1) := by
        intro p q hpq
        let i₁ := posEquiv.symm p
        let i₂ := posEquiv.symm q
        have hpos₁ : Cslib.Algorithms.CountingSort.position keyFn args.m i₁.1 = p.1 :=
          congrArg Fin.val (posEquiv.apply_symm_apply p)
        have hpos₂ : Cslib.Algorithms.CountingSort.position keyFn args.m i₂.1 = q.1 :=
          congrArg Fin.val (posEquiv.apply_symm_apply q)
        have hp_eq : t₁.mem (args.arr + p.1) = t.mem (args.arr + i₁.1) := by
          rw [hσ₁_eq p]; exact (hσ_eq i₁).symm
        have hq_eq : t₁.mem (args.arr + q.1) = t.mem (args.arr + i₂.1) := by
          rw [hσ₁_eq q]; exact (hσ_eq i₂).symm
        rw [hp_eq, hq_eq]
        rcases countingSort_pos_order keyFn i₁.2 i₂.2 (by omega) with hlt_k | ⟨heq_k, hi_lt⟩
        · exact Or.inl ((lexLtFrom_step hk).mpr (Or.inl hlt_k))
        · rcases hσ_sort i₁ i₂ hi_lt with hlex | ⟨heq_rest, hσ_lt⟩
          · exact Or.inl ((lexLtFrom_step hk).mpr (Or.inr ⟨heq_k, hlex⟩))
          · exact Or.inr ⟨(keyEqFrom_step hk).mpr ⟨heq_k, heq_rest⟩, hσ_lt⟩
      obtain ⟨hv2, hmod2, hperm2, hcost2⟩ := ih t₁ (by omega) hwf1 hmod1 ⟨σ₁, hσ₁_eq, hσ₁_sort⟩
      refine ⟨(validHistory_bind w _ _ t).mpr
          ⟨hv1, by rw [clientResult_width, clientState_width, hres1]; exact hv2⟩,
        by rw [clientState_iterate_succ, hres1]; exact hmod2,
        by rw [clientState_iterate_succ, hres1]; exact hperm2, ?_⟩
      rw [show iterate radixPassStep args (k + 1) (k + 1) =
          (radixPassStep (args, k + 1)).bind (iterate radixPassStep args k) from rfl,
        memoryCost_bind, hres1]
      have hmul : (k + 1) * (3 * args.B + 11 * args.m + 1) =
          k * (3 * args.B + 11 * args.m + 1) + (3 * args.B + 11 * args.m + 1) := by ring
      dsimp only [t₁] at hcost2
      omega
  have hinit_perm : ∃ σ : Equiv.Perm (Fin args.m),
      (∀ i : Fin args.m, s.mem (args.arr + i.1) = s.mem (args.arr + (σ i).1)) ∧
      (∀ p q : Fin args.m, p.1 < q.1 →
        LexLtFrom key args.d args.d (s.mem (args.arr + p.1)) (s.mem (args.arr + q.1)) ∨
        (KeyEqFrom key args.d args.d (s.mem (args.arr + p.1)) (s.mem (args.arr + q.1)) ∧
          (σ p).1 < (σ q).1)) :=
    ⟨Equiv.refl _, fun _ ↦ rfl, fun _ _ hpq ↦ Or.inr ⟨fun _ h1 h2 ↦ by omega, hpq⟩⟩
  obtain ⟨hv_all, hmod_all, hperm_all, hcost_all⟩ :=
    hloop args.d s le_rfl hwf (ModifiesThreeRanges.refl _ _ _ _ _ _ _) hinit_perm
  unfold radixSortMultiProg
  refine ⟨validHistory_bind_step hv_all (validHistory_pure w _ _),
    by rw [StateTransitionSpec.clientState_bind]; exact hmod_all,
    by rw [StateTransitionSpec.clientState_bind]; exact hperm_all,
    by rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]; exact hcost_all⟩

/-- Frontier-bounded Word-RAM realization certificate for `radixSortMultiProg`. -/
theorem radixSortMultiProg_realizesBounded :
    RealizesBounded .exact radixSortMultiProg WordEncoding.encode WordEncoding.encode
      (fun w args s ↦
        Fits w 1 ∧
        Fits w (args.arr + args.m) ∧
        Fits w (args.tmp + args.m) ∧
        Fits w (args.cnt + args.B) ∧
        Fits w (args.keyPtrs + args.d) ∧
        Fits w args.m ∧
        RadixSortValid args s)
      (fun _ _ ↦ 0) := by
  have hcs := countingSortProg_realizesBounded
  have hcp := copyRangeProg_realizesBounded
  unfold radixSortMultiProg
  realize
  obtain ⟨h1, harrF, htmpF, hcntF, hkptrsF, hmF, hrv⟩ := h
  have ⟨harr_fr, htmp_fr, hcnt_fr, hkptrs_fr, hat, hac, htc, hka, hkt, hkc,
    hk_fr, hk_da, hk_dt, hk_dc, hk_lt⟩ := hrv
  refine iterationSafe_of_stepInv _ _ w _
    (fun j c t ↦ c = j ∧ c ≤ d.d ∧ Memory.WellFormed w t ∧
      ModifiesThreeRanges d.arr d.m d.cnt d.B d.tmp d.m s t ∧
      ∃ σ : Equiv.Perm (Fin d.m), ∀ i : Fin d.m, t.mem (d.arr + i.1) = s.mem (d.arr + (σ i).1))
    (fun j c t ⟨hcj, hcle, hwf_t, hmod, σ, hσ_eq⟩ ↦ ?_)
    ⟨rfl, le_rfl, hmem, ModifiesThreeRanges.refl _ _ _ _ _ _ _, Equiv.refl _, fun _ ↦ rfl⟩
  subst hcj
  have hj_lt : j < d.d := by omega
  have hsub : j + 1 - 1 = j := by omega
  have hkptr_eq : t.mem (d.keyPtrs + j) = s.mem (d.keyPtrs + j) :=
    hmod.2 _ (by omega) (by omega) (by omega)
  have hkey_fr_t : ∀ i < d.m, t.mem (d.keyPtrs + j) + t.mem (d.arr + i) < t.frontier := by
    intro i hi; rw [hkptr_eq, hmod.1, hσ_eq ⟨i, hi⟩]
    exact hk_fr j hj_lt (σ ⟨i, hi⟩).1 (σ ⟨i, hi⟩).2
  have hkey_dc_t : ∀ i < d.m,
      t.mem (d.keyPtrs + j) + t.mem (d.arr + i) < d.cnt ∨
      d.cnt + d.B ≤ t.mem (d.keyPtrs + j) + t.mem (d.arr + i) := by
    intro i hi; rw [hkptr_eq, hσ_eq ⟨i, hi⟩]
    exact hk_dc j hj_lt (σ ⟨i, hi⟩).1 (σ ⟨i, hi⟩).2
  have hkey_dt_t : ∀ i < d.m,
      t.mem (d.keyPtrs + j) + t.mem (d.arr + i) < d.tmp ∨
      d.tmp + d.m ≤ t.mem (d.keyPtrs + j) + t.mem (d.arr + i) := by
    intro i hi; rw [hkptr_eq, hσ_eq ⟨i, hi⟩]
    exact hk_dt j hj_lt (σ ⟨i, hi⟩).1 (σ ⟨i, hi⟩).2
  have hkey_lt_t : ∀ i < d.m, t.mem (t.mem (d.keyPtrs + j) + t.mem (d.arr + i)) < d.B := by
    intro i hi
    have hda := hk_da j hj_lt (σ ⟨i, hi⟩).1 (σ ⟨i, hi⟩).2
    have hdt := hk_dt j hj_lt (σ ⟨i, hi⟩).1 (σ ⟨i, hi⟩).2
    have hdc := hk_dc j hj_lt (σ ⟨i, hi⟩).1 (σ ⟨i, hi⟩).2
    rw [hkptr_eq, hσ_eq ⟨i, hi⟩, hmod.2 _ hda hdc hdt]
    exact hk_lt j hj_lt (σ ⟨i, hi⟩).1 (σ ⟨i, hi⟩).2
  obtain ⟨hv_step, hres_step, hmod_step, hwf_step, hdst_step, _⟩ :=
    radixPassStep_spec (w := w) d hrv hmF hj_lt hwf_t hmod hσ_eq
  let keyFn : ℕ → ℕ := fun i ↦ s.mem (s.mem (d.keyPtrs + j) + t.mem (d.arr + i))
  let posEquiv : Equiv.Perm (Fin d.m) :=
    Equiv.ofBijective
      (fun i : Fin d.m ↦ ⟨Cslib.Algorithms.CountingSort.position keyFn d.m i.1,
        Cslib.Algorithms.CountingSort.position_lt keyFn i.2⟩)
      (Cslib.Algorithms.CountingSort.position_bijective keyFn d.m)
  refine ⟨?_, hres_step, by rw [hres_step]; omega, hwf_step, hmod_step, posEquiv.symm.trans σ, ?_⟩
  · dsimp only [radixPassStep]
    refine ⟨⟨by omega, hkptrsF.of_le (by omega)⟩,
      ⟨h1, harrF, htmpF, hcntF, hmF, by rw [hmod.1]; exact harr_fr, by rw [hmod.1]; exact htmp_fr,
        by rw [hmod.1]; exact hcnt_fr, hac, hat, htc,
        by simpa only [hsub] using hkey_fr_t, by simpa only [hsub] using hkey_dc_t,
        by simpa only [hsub] using hkey_dt_t, by simpa only [hsub] using hkey_lt_t⟩,
      ⟨htmpF, harrF, h1⟩, by omega⟩
  · intro i
    have hval_inv : Cslib.Algorithms.CountingSort.position keyFn d.m (posEquiv.symm i).1 = i.1 :=
      congrArg Fin.val (posEquiv.apply_symm_apply i)
    calc ((Memory.spec 0).clientState t (radixPassStep (d, j + 1))).mem (d.arr + i.1)
        = ((Memory.spec 0).clientState t (radixPassStep (d, j + 1))).mem
            (d.arr + Cslib.Algorithms.CountingSort.position keyFn d.m (posEquiv.symm i).1) := by
          rw [hval_inv]
      _ = t.mem (d.arr + (posEquiv.symm i).1) := hdst_step _ (posEquiv.symm i).2
      _ = s.mem (d.arr + ((posEquiv.symm.trans σ) i).1) := hσ_eq (posEquiv.symm i)

/-! ### `d`-Tuple Equality Check (`eqTupleProg`) -/

/-- Arguments `(keyPtrs, d, u, v)` for comparing `d`-key tuples of items `u` and `v`. -/
structure EqTupleArgs where
  /-- Base address of `d` key-table pointers. -/
  keyPtrs : ℕ
  /-- Number of coordinates `d`. -/
  d : ℕ
  /-- First item index `u`. -/
  u : ℕ
  /-- Second item index `v`. -/
  v : ℕ

/-- Register tuple equivalence for `EqTupleArgs`. -/
@[expose] def EqTupleArgs.equiv : EqTupleArgs ≃ ((ℕ × ℕ) × ℕ) × ℕ where
  toFun a := (((a.keyPtrs, a.d), a.u), a.v)
  invFun := fun (((kp, d), u), v) ↦ ⟨kp, d, u, v⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding EqTupleArgs := .ofEquiv EqTupleArgs.equiv

private def eqTupleStep (env : EqTupleArgs × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let c := env.2.1
  let eq := env.2.2
  let kPtr ← Memory.read (env.1.keyPtrs + c)
  let a ← Memory.read (kPtr + env.1.u)
  let b ← Memory.read (kPtr + env.1.v)
  if a = b then pure (c + 1, eq) else pure (c + 1, 0)

/-- Compare the `args.d`-coordinate key tuples of `args.u` and `args.v`, returning `1` if equal
and `0` otherwise, in `3 * args.d` memory operations and zero writes. -/
def eqTupleProg (args : EqTupleArgs) : Memory.Prog ℕ := do
  let res ← iterate eqTupleStep args args.d (0, 1)
  pure res.2

/-- Exact specification of `eqTupleProg`. -/
theorem eqTupleProg_spec {w : ℕ} (args : EqTupleArgs) {s : Memory.State}
    (hkp_fr : args.keyPtrs + args.d ≤ s.frontier)
    (hu_fr : ∀ c < args.d, s.mem (args.keyPtrs + c) + args.u < s.frontier)
    (hv_fr : ∀ c < args.d, s.mem (args.keyPtrs + c) + args.v < s.frontier) :
    let key : ℕ → ℕ → ℕ := fun c x ↦ s.mem (s.mem (args.keyPtrs + c) + x)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (eqTupleProg args)) ∧
    (Memory.spec 0).clientState s (eqTupleProg args) = s ∧
    ((Memory.spec 0).clientResult s (eqTupleProg args) = 1 ↔ KeyEqFrom key args.d 0 args.u args.v) ∧
    ((Memory.spec 0).clientResult s (eqTupleProg args) = 0 ∨
      (Memory.spec 0).clientResult s (eqTupleProg args) = 1) ∧
    memoryCost (eqTupleProg args) s ≤ 3 * args.d := by
  intro key
  have hloop : ∀ k c₀ eq₀, c₀ + k = args.d → (eq₀ = 0 ∨ eq₀ = 1) →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (iterate eqTupleStep args k (c₀, eq₀))) ∧
      (Memory.spec 0).clientState s (iterate eqTupleStep args k (c₀, eq₀)) = s ∧
      (((Memory.spec 0).clientResult s (iterate eqTupleStep args k (c₀, eq₀))).2 = 1 ↔
        eq₀ = 1 ∧ KeyEqFrom key args.d c₀ args.u args.v) ∧
      (((Memory.spec 0).clientResult s (iterate eqTupleStep args k (c₀, eq₀))).2 = 0 ∨
        ((Memory.spec 0).clientResult s (iterate eqTupleStep args k (c₀, eq₀))).2 = 1) ∧
      memoryCost (iterate eqTupleStep args k (c₀, eq₀)) s ≤ 3 * k := by
    intro k
    induction k with
    | zero =>
      intro c₀ eq₀ hck heq0
      refine ⟨validHistory_pure w s _, rfl, ?_, heq0, by simp [iterate]⟩
      constructor
      · intro h1; exact ⟨h1, fun _ h1' h2' ↦ by omega⟩
      · exact fun h ↦ h.1
    | succ k ih =>
      intro c₀ eq₀ hck heq0
      have hc₀ : c₀ < args.d := by omega
      have hstep_val : (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (eqTupleStep (args, (c₀, eq₀)))) := by
        unfold eqTupleStep
        refine validHistory_read_bind (by dsimp only; omega)
          (validHistory_read_bind (hu_fr c₀ hc₀)
            (validHistory_read_bind (hv_fr c₀ hc₀) ?_))
        split_ifs <;> exact validHistory_pure w s _
      have hstep_st : (Memory.spec 0).clientState s (eqTupleStep (args, (c₀, eq₀))) = s := by
        unfold eqTupleStep
        rw [clientState_bind_read, clientState_bind_read, clientState_bind_read]
        split_ifs <;> rfl
      have hstep_res : (Memory.spec 0).clientResult s (eqTupleStep (args, (c₀, eq₀))) =
          (c₀ + 1, if key c₀ args.u = key c₀ args.v then eq₀ else 0) := by
        unfold eqTupleStep
        rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read]
        split_ifs <;> rfl
      have hnext01 : (if key c₀ args.u = key c₀ args.v then eq₀ else 0) = 0 ∨
          (if key c₀ args.u = key c₀ args.v then eq₀ else 0) = 1 := by
        split_ifs
        · exact heq0
        · exact Or.inl rfl
      obtain ⟨hv2, hs2, hr2, h01, hc2⟩ := ih (c₀ + 1) _ (by omega) hnext01
      refine ⟨(validHistory_bind w _ _ s).mpr
          ⟨hstep_val, by
            rw [clientResult_width, clientState_width, hstep_res, hstep_st]; exact hv2⟩,
        by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hs2, ?_, ?_, ?_⟩
      · rw [clientResult_iterate_succ, hstep_res, hstep_st, hr2, keyEqFrom_step hc₀]
        by_cases hkuv : key c₀ args.u = key c₀ args.v
        · simp only [hkuv, ↓reduceIte, true_and]
        · simp only [hkuv, ↓reduceIte, zero_ne_one, false_and, and_false]
      · rw [clientResult_iterate_succ, hstep_res, hstep_st]
        exact h01
      · rw [show iterate eqTupleStep args (k + 1) (c₀, eq₀) =
            (eqTupleStep (args, (c₀, eq₀))).bind (iterate eqTupleStep args k) from rfl,
          memoryCost_bind, hstep_res, hstep_st]
        have hcw : memoryCost (eqTupleStep (args, (c₀, eq₀))) s = 3 := by
          unfold eqTupleStep
          rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
            memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
            memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
          dsimp only
          split_ifs <;> rfl
        omega
  obtain ⟨hv, hst, hres, h01, hcost⟩ := hloop args.d 0 1 (by omega) (Or.inr rfl)
  unfold eqTupleProg
  refine ⟨validHistory_bind_step hv (validHistory_pure w _ _),
    by rw [StateTransitionSpec.clientState_bind, hst]; rfl,
    by rw [StateTransitionSpec.clientResult_bind, hst, StateTransitionSpec.clientResult_pure]
       exact hres.trans (by simp),
    by rw [StateTransitionSpec.clientResult_bind, hst, StateTransitionSpec.clientResult_pure]
       exact h01,
    by rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]; exact hcost⟩

/-- Frontier-bounded Word-RAM realization certificate for `eqTupleProg`. -/
theorem eqTupleProg_realizesBounded :
    RealizesBounded .exact eqTupleProg WordEncoding.encode WordEncoding.encode
      (fun w args s ↦
        Fits w 1 ∧
        Fits w (args.keyPtrs + args.d) ∧
        (∀ c < args.d, Fits w (s.mem (args.keyPtrs + c) + args.u)) ∧
        (∀ c < args.d, Fits w (s.mem (args.keyPtrs + c) + args.v)))
      (fun _ _ ↦ 0) := by
  unfold eqTupleProg
  realize
  · exact h.1
  · obtain ⟨h1, hkpF, huF, hvF⟩ := h
    refine iterationSafe_of_stepInv _ _ w _
      (fun j st t ↦ st.1 + j = d.d ∧ t = s)
      (fun j st t ⟨hj, hts⟩ ↦ ?_) ⟨by omega, rfl⟩
    subst hts
    have hc : st.1 < d.d := by omega
    dsimp only [eqTupleStep]
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨hkpF.of_le (by omega), huF st.1 hc, hvF st.1 hc, ?_⟩
      split_ifs <;> exact hkpF.of_le (by omega)
    · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read]
      split_ifs <;> simp only [StateTransitionSpec.clientResult_pure] <;> omega
    · rw [clientState_bind_read, clientState_bind_read, clientState_bind_read]
      split_ifs <;> rfl

/-! ### Linear Sweep-Line Query Matching (`sweepMatchProg`) -/

/-- Arguments for `sweepMatchProg`: scans a stably sorted permutation `arr[0 .. n + q - 1]` of
input items `0 .. n - 1` and query items `n .. n + q - 1`, writing to `matchOut[0 .. q - 1]`. -/
structure SweepMatchArgs where
  /-- Sorted item array base address (length `n + q`). -/
  arr : ℕ
  /-- Key-pointer array base address (length `d`). -/
  keyPtrs : ℕ
  /-- Output match array base address (length `q`). -/
  matchOut : ℕ
  /-- Number of key coordinates `d`. -/
  d : ℕ
  /-- Number of input points `n` (items `< n`). -/
  n : ℕ
  /-- Number of query points `q` (items `n .. n + q - 1`). -/
  q : ℕ

/-- Register tuple equivalence for `SweepMatchArgs`. -/
@[expose] def SweepMatchArgs.equiv :
    SweepMatchArgs ≃ ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ where
  toFun a := (((((a.arr, a.keyPtrs), a.matchOut), a.d), a.n), a.q)
  invFun := fun (((((a, k), m), d), n), q) ↦ ⟨a, k, m, d, n, q⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding SweepMatchArgs := .ofEquiv SweepMatchArgs.equiv

private def sweepMatchStep (env : SweepMatchArgs × (ℕ × (ℕ × ℕ))) :
    Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let i := env.2.1
  let hasLast := env.2.2.1
  let lastIdx := env.2.2.2
  let v ← Memory.read (env.1.arr + i)
  if v < env.1.n then
    pure (i + 1, (1, v))
  else
    if hasLast = 0 then
      Memory.write (env.1.matchOut + (v - env.1.n)) 0
      pure (i + 1, (hasLast, lastIdx))
    else
      let eq ← eqTupleProg ⟨env.1.keyPtrs, env.1.d, v, lastIdx⟩
      if eq = 1 then
        Memory.write (env.1.matchOut + (v - env.1.n)) (lastIdx + 1)
        pure (i + 1, (hasLast, lastIdx))
      else
        Memory.write (env.1.matchOut + (v - env.1.n)) 0
        pure (i + 1, (hasLast, lastIdx))

/-- Sweep through `args.arr[0 .. args.n + args.q)` and record for each query `k < args.q`
in `args.matchOut[k]` either `p + 1` for a matching input index `p < args.n` or `0`. -/
def sweepMatchProg (args : SweepMatchArgs) : Memory.Prog Unit := do
  let _ ← iterate sweepMatchStep args (args.n + args.q) (0, (0, 0))
  pure ()

/-- Entry preconditions for `sweepMatchProg`: array bounds, disjointness from `matchOut`,
valid key addresses for all items `< n + q`, and `arr` holds a stably sorted permutation of
`0 .. n + q - 1`. -/
@[expose] def SweepMatchValid (args : SweepMatchArgs) (s : Memory.State) : Prop :=
  args.arr + (args.n + args.q) ≤ s.frontier ∧
  args.keyPtrs + args.d ≤ s.frontier ∧
  args.matchOut + args.q ≤ s.frontier ∧
  (args.arr + (args.n + args.q) ≤ args.matchOut ∨ args.matchOut + args.q ≤ args.arr) ∧
  (args.keyPtrs + args.d ≤ args.matchOut ∨ args.matchOut + args.q ≤ args.keyPtrs) ∧
  (∀ c < args.d, ∀ v < args.n + args.q, s.mem (args.keyPtrs + c) + v < s.frontier) ∧
  (∀ c < args.d, ∀ v < args.n + args.q,
    s.mem (args.keyPtrs + c) + v < args.matchOut ∨
    args.matchOut + args.q ≤ s.mem (args.keyPtrs + c) + v) ∧
  (∃ σ : Equiv.Perm (Fin (args.n + args.q)),
    (∀ i : Fin (args.n + args.q), s.mem (args.arr + i.1) = (σ i).1) ∧
    (∀ p q' : Fin (args.n + args.q), p.1 < q'.1 →
      LexLtFrom (fun c x ↦ s.mem (s.mem (args.keyPtrs + c) + x)) args.d 0 (σ p).1 (σ q').1 ∨
      (KeyEqFrom (fun c x ↦ s.mem (s.mem (args.keyPtrs + c) + x)) args.d 0 (σ p).1 (σ q').1 ∧
        (σ p).1 < (σ q').1)))

/-- Exact soundness, completeness, framing, and `O(d · (n + q))` cost of `sweepMatchProg`. -/
theorem sweepMatchProg_spec {w : ℕ} (args : SweepMatchArgs) {s : Memory.State}
    (hv : SweepMatchValid args s) (hn_fit : Fits w args.n) :
    let key : ℕ → ℕ → ℕ := fun c x ↦ s.mem (s.mem (args.keyPtrs + c) + x)
    let s' := (Memory.spec 0).clientState s (sweepMatchProg args)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (sweepMatchProg args)) ∧
    ModifiesRange args.matchOut args.q s s' ∧
    (∀ k < args.q,
      (s'.mem (args.matchOut + k) = 0 → ∀ p < args.n, ¬ KeyEqFrom key args.d 0 (args.n + k) p) ∧
      (∀ p, s'.mem (args.matchOut + k) = p + 1 →
        p < args.n ∧ KeyEqFrom key args.d 0 (args.n + k) p)) ∧
    memoryCost (sweepMatchProg args) s ≤ (args.n + args.q) * (3 * args.d + 2) := by
  intro key
  obtain ⟨harr_fr, hkp_fr, hm_fr, ham, hkm, hk_fr, hk_dm, σ, hσ_eq, hσ_sort⟩ := hv
  let m := args.n + args.q
  -- Helper: if some input `< n` has the same key tuple as `σ i` (a query), then the most recent
  -- input seen before `i` has that exact same key tuple.
  have hlast_matches : ∀ (i : Fin m) (hasL lastIdx : ℕ),
      (hasL = 0 → ∀ j < i.1, ∀ hj : j < m, args.n ≤ (σ ⟨j, hj⟩).1) →
      (hasL = 1 → lastIdx < args.n ∧
        ∃ j₀ : Fin m, j₀.1 < i.1 ∧ (σ j₀).1 = lastIdx ∧
          ∀ j, j₀.1 < j → j < i.1 → ∀ hj : j < m, args.n ≤ (σ ⟨j, hj⟩).1) →
      (hasL = 0 ∨ hasL = 1) →
      args.n ≤ (σ i).1 →
      ∀ p < args.n, KeyEqFrom key args.d 0 (σ i).1 p →
        hasL = 1 ∧ KeyEqFrom key args.d 0 (σ i).1 lastIdx := by
    intro i hasL lastIdx h0 h1 h01 hi_ge p hp hkey_ip
    let ip : Fin m := σ.symm ⟨p, by omega⟩
    have hσ_ip : (σ ip).1 = p := congrArg Fin.val (σ.apply_symm_apply ⟨p, by omega⟩)
    have hip_lt : ip.1 < i.1 := by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
      · have : ip = i := Fin.ext heq.symm; rw [this] at hσ_ip; omega
      · rcases hσ_sort i ip hlt with hlex | ⟨_, hval_lt⟩
        · rw [hσ_ip] at hlex
          exact not_lexLtFrom_of_keyEqFrom hkey_ip hlex
        · rw [hσ_ip] at hval_lt; omega
    have hhas1 : hasL = 1 := by
      rcases h01 with rfl | rfl
      · have hge_ip := h0 rfl ip.1 hip_lt ip.2
        rw [Fin.eta, hσ_ip] at hge_ip
        omega
      · rfl
    refine ⟨hhas1, ?_⟩
    obtain ⟨_, j₀, hj₀_lt, hσ_j₀, hj₀_last⟩ := h1 hhas1
    have hip_le_j₀ : ip.1 ≤ j₀.1 := by
      by_contra hgt
      have hge_ip := hj₀_last ip.1 (not_le.mp hgt) hip_lt ip.2
      rw [Fin.eta, hσ_ip] at hge_ip
      omega
    have hkey_j₀_i : KeyEqFrom key args.d 0 (σ j₀).1 (σ i).1 := by
      rcases eq_or_lt_of_le hip_le_j₀ with heq | hlt_ip_j₀
      · have : ip = j₀ := Fin.ext heq
        rw [← this, hσ_ip]; exact keyEqFrom_symm hkey_ip
      · rcases hσ_sort ip j₀ hlt_ip_j₀ with hlex1 | ⟨heq1, _⟩
        · rcases hσ_sort j₀ i hj₀_lt with hlex2 | ⟨heq2, _⟩
          · have hlex3 := lexLtFrom_trans hlex1 hlex2
            rw [hσ_ip] at hlex3
            exact (not_lexLtFrom_of_keyEqFrom (keyEqFrom_symm hkey_ip) hlex3).elim
          · have hlex3 := lexLtFrom_trans_keyEqFrom hlex1 heq2
            rw [hσ_ip] at hlex3
            exact (not_lexLtFrom_of_keyEqFrom (keyEqFrom_symm hkey_ip) hlex3).elim
        · rw [hσ_ip] at heq1
          rcases hσ_sort j₀ i hj₀_lt with hlex2 | ⟨heq2, _⟩
          · have hlex3 := keyEqFrom_trans_lexLtFrom heq1 hlex2
            exact (not_lexLtFrom_of_keyEqFrom (keyEqFrom_symm hkey_ip) hlex3).elim
          · exact heq2
    rw [hσ_j₀] at hkey_j₀_i
    exact keyEqFrom_symm hkey_j₀_i
  -- Main loop invariant.
  have hloop : ∀ k i₀ hasL lastIdx t, i₀ + k = m →
      ModifiesRange args.matchOut args.q s t →
      (hasL = 0 ∨ hasL = 1) →
      (hasL = 0 → ∀ j < i₀, ∀ hj : j < m, args.n ≤ (σ ⟨j, hj⟩).1) →
      (hasL = 1 → lastIdx < args.n ∧
        ∃ j₀ : Fin m, j₀.1 < i₀ ∧ (σ j₀).1 = lastIdx ∧
          ∀ j, j₀.1 < j → j < i₀ → ∀ hj : j < m, args.n ≤ (σ ⟨j, hj⟩).1) →
      (∀ j < i₀, ∀ hj : j < m, args.n ≤ (σ ⟨j, hj⟩).1 →
        let qk := (σ ⟨j, hj⟩).1 - args.n
        (t.mem (args.matchOut + qk) = 0 →
          ∀ p < args.n, ¬ KeyEqFrom key args.d 0 (args.n + qk) p) ∧
        (∀ p, t.mem (args.matchOut + qk) = p + 1 →
          p < args.n ∧ KeyEqFrom key args.d 0 (args.n + qk) p)) →
      let t' := (Memory.spec 0).clientState t (iterate sweepMatchStep args k (i₀, (hasL, lastIdx)))
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate sweepMatchStep args k (i₀, (hasL, lastIdx)))) ∧
      ModifiesRange args.matchOut args.q s t' ∧
      (∀ j < m, ∀ hj : j < m, args.n ≤ (σ ⟨j, hj⟩).1 →
        let qk := (σ ⟨j, hj⟩).1 - args.n
        (t'.mem (args.matchOut + qk) = 0 →
          ∀ p < args.n, ¬ KeyEqFrom key args.d 0 (args.n + qk) p) ∧
        (∀ p, t'.mem (args.matchOut + qk) = p + 1 →
          p < args.n ∧ KeyEqFrom key args.d 0 (args.n + qk) p)) ∧
      memoryCost (iterate sweepMatchStep args k (i₀, (hasL, lastIdx))) t ≤
        k * (3 * args.d + 2) := by
    intro k
    induction k with
    | zero =>
      intro i₀ hasL lastIdx t hik hmod _ _ _ hdone
      refine ⟨validHistory_pure w t _, hmod, fun j hj _ hge ↦ hdone j (by omega) hj hge,
        by simp [iterate]⟩
    | succ k ih =>
      intro i₀ hasL lastIdx t hik hmod h01 h0 h1 hdone
      have hi₀ : i₀ < m := by omega
      let v := (σ ⟨i₀, hi₀⟩).1
      have hv_lt_m : v < m := (σ ⟨i₀, hi₀⟩).2
      have hv_eq : t.mem (args.arr + i₀) = v := by
        rw [hmod.2 _ (by omega)]; exact hσ_eq ⟨i₀, hi₀⟩
      by_cases hvn : v < args.n
      · -- Input point case.
        have hstep_val : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (sweepMatchStep (args, (i₀, (hasL, lastIdx))))) := by
          unfold sweepMatchStep
          refine validHistory_read_bind (by dsimp only; rw [hmod.1]; omega) ?_
          dsimp only; rw [hv_eq]; simp only [hvn, ↓reduceIte]
          exact validHistory_pure w t _
        have hstep_st : (Memory.spec 0).clientState t
            (sweepMatchStep (args, (i₀, (hasL, lastIdx)))) = t := by
          unfold sweepMatchStep
          rw [clientState_bind_read]
          dsimp only; rw [hv_eq]; simp only [hvn, ↓reduceIte]; rfl
        have hstep_res : (Memory.spec 0).clientResult t
            (sweepMatchStep (args, (i₀, (hasL, lastIdx)))) = (i₀ + 1, (1, v)) := by
          unfold sweepMatchStep
          rw [clientResult_bind_read]
          dsimp only; rw [hv_eq]; simp only [hvn, ↓reduceIte]; rfl
        have h1' : (1 : ℕ) = 1 → v < args.n ∧
            ∃ j₀ : Fin m, j₀.1 < i₀ + 1 ∧ (σ j₀).1 = v ∧
              ∀ j, j₀.1 < j → j < i₀ + 1 → ∀ hj : j < m, args.n ≤ (σ ⟨j, hj⟩).1 :=
          fun _ ↦ ⟨hvn, ⟨i₀, hi₀⟩, by dsimp only; omega, rfl,
            fun _ hgt hlt _ ↦ by dsimp only at hgt; omega⟩
        have hdone' : ∀ j < i₀ + 1, ∀ hj : j < m, args.n ≤ (σ ⟨j, hj⟩).1 →
            let qk := (σ ⟨j, hj⟩).1 - args.n
            (t.mem (args.matchOut + qk) = 0 →
              ∀ p < args.n, ¬ KeyEqFrom key args.d 0 (args.n + qk) p) ∧
            (∀ p, t.mem (args.matchOut + qk) = p + 1 →
              p < args.n ∧ KeyEqFrom key args.d 0 (args.n + qk) p) := by
          intro j hj hj_m hge
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact hdone j hlt hj_m hge
          · omega
        obtain ⟨hv2, hm2, hd2, hc2⟩ :=
          ih (i₀ + 1) 1 v t (by omega) hmod (Or.inr rfl) (fun h ↦ by omega) h1' hdone'
        refine ⟨(validHistory_bind w _ _ t).mpr
            ⟨hstep_val, by
              rw [clientResult_width, clientState_width, hstep_res, hstep_st]; exact hv2⟩,
          by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hm2,
          by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hd2, ?_⟩
        rw [show iterate sweepMatchStep args (k + 1) (i₀, (hasL, lastIdx)) =
            (sweepMatchStep (args, (i₀, (hasL, lastIdx)))).bind (iterate sweepMatchStep args k)
            from rfl,
          memoryCost_bind, hstep_res, hstep_st]
        have hcw : memoryCost (sweepMatchStep (args, (i₀, (hasL, lastIdx)))) t = 1 := by
          unfold sweepMatchStep
          rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
          dsimp only; rw [hv_eq]; simp only [hvn, ↓reduceIte, memoryCost_pure]
        have hmul : (k + 1) * (3 * args.d + 2) = k * (3 * args.d + 2) + (3 * args.d + 2) := by ring
        omega
      · -- Query point case (`args.n ≤ v`).
        have hv_ge : args.n ≤ v := not_lt.mp hvn
        have hqk_lt : v - args.n < args.q := by omega
        have hadd_qk : args.n + (v - args.n) = v := by omega
        have hdistinct_qk : ∀ j < i₀, ∀ hj : j < m, args.n ≤ (σ ⟨j, hj⟩).1 →
            (σ ⟨j, hj⟩).1 - args.n ≠ v - args.n := by
          intro j hj hj_m hge heq
          have hveq : (σ ⟨j, hj_m⟩).1 = (σ ⟨i₀, hi₀⟩).1 := by omega
          have hfin : (⟨j, hj_m⟩ : Fin m) = ⟨i₀, hi₀⟩ := σ.injective (Fin.ext hveq)
          have : j = i₀ := congrArg Fin.val hfin
          omega
        by_cases hhas0 : hasL = 0
        · -- No input seen yet: write 0.
          let t₁ : Memory.State :=
            ⟨Function.update t.mem (args.matchOut + (v - args.n)) 0, t.frontier⟩
          have hstep_val : (Memory.spec w).ValidHistory t
              ((Memory.spec w).clientHistory t (sweepMatchStep (args, (i₀, (hasL, lastIdx))))) := by
            unfold sweepMatchStep
            refine validHistory_read_bind (by dsimp only; rw [hmod.1]; omega) ?_
            dsimp only; rw [hv_eq]; simp only [hvn, hhas0, ↓reduceIte]
            exact validHistory_write_bind (by rw [hmod.1]; omega) (fits_zero w)
              (validHistory_pure w _ _)
          have hstep_st : (Memory.spec 0).clientState t
              (sweepMatchStep (args, (i₀, (hasL, lastIdx)))) = t₁ := by
            unfold sweepMatchStep
            rw [clientState_bind_read]
            dsimp only; rw [hv_eq]; simp only [hvn, hhas0, ↓reduceIte]
            rw [clientState_bind_write]; rfl
          have hstep_res : (Memory.spec 0).clientResult t
              (sweepMatchStep (args, (i₀, (hasL, lastIdx)))) = (i₀ + 1, (hasL, lastIdx)) := by
            unfold sweepMatchStep
            rw [clientResult_bind_read]
            dsimp only; rw [hv_eq]; simp only [hvn, hhas0, ↓reduceIte]
            rw [clientResult_bind_write]; rfl
          have hmod1 : ModifiesRange args.matchOut args.q s t₁ :=
            hmod.trans (ModifiesRange.write (by omega) (by omega))
          have h0' : hasL = 0 → ∀ j < i₀ + 1, ∀ hj : j < m, args.n ≤ (σ ⟨j, hj⟩).1 := by
            intro hh j hj hj_m
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact h0 hh j hlt hj_m
            · exact hv_ge
          have hdone' : ∀ j < i₀ + 1, ∀ hj : j < m, args.n ≤ (σ ⟨j, hj⟩).1 →
              let qk := (σ ⟨j, hj⟩).1 - args.n
              (t₁.mem (args.matchOut + qk) = 0 →
                ∀ p < args.n, ¬ KeyEqFrom key args.d 0 (args.n + qk) p) ∧
              (∀ p, t₁.mem (args.matchOut + qk) = p + 1 →
                p < args.n ∧ KeyEqFrom key args.d 0 (args.n + qk) p) := by
            intro j hj hj_m hge
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · have hne : args.matchOut + ((σ ⟨j, hj_m⟩).1 - args.n) ≠
                  args.matchOut + (v - args.n) := by
                have := hdistinct_qk j hlt hj_m hge; omega
              simp only [t₁, Function.update_of_ne hne]
              exact hdone j hlt hj_m hge
            · simp only [t₁, v, Function.update_self]
              refine ⟨fun _ p hp hkp ↦ ?_, fun _ h ↦ by omega⟩
              rw [hadd_qk] at hkp
              have ⟨h1eq, _⟩ := hlast_matches ⟨j, hj_m⟩ hasL lastIdx h0 h1 h01 hv_ge p hp hkp
              omega
          obtain ⟨hv2, hm2, hd2, hc2⟩ :=
            ih (i₀ + 1) hasL lastIdx t₁ (by omega) hmod1 h01 h0' (fun hh ↦ by omega) hdone'
          refine ⟨(validHistory_bind w _ _ t).mpr
              ⟨hstep_val, by
                rw [clientResult_width, clientState_width, hstep_res, hstep_st]; exact hv2⟩,
            by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hm2,
            by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hd2, ?_⟩
          rw [show iterate sweepMatchStep args (k + 1) (i₀, (hasL, lastIdx)) =
              (sweepMatchStep (args, (i₀, (hasL, lastIdx)))).bind (iterate sweepMatchStep args k)
              from rfl,
            memoryCost_bind, hstep_res, hstep_st]
          have hcw : memoryCost (sweepMatchStep (args, (i₀, (hasL, lastIdx)))) t = 2 := by
            unfold sweepMatchStep
            rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
            dsimp only; rw [hv_eq]; simp only [hvn, hhas0, ↓reduceIte]
            rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
          have hmul : (k + 1) * (3 * args.d + 2) = k * (3 * args.d + 2) + (3 * args.d + 2) := by
            ring
          omega
        · -- `hasL = 1`: compare tuple of `v` with `lastIdx`.
          have hhas1 : hasL = 1 := by omega
          obtain ⟨hlast_lt, j₀, hj₀_lt, hσ_j₀, hj₀_last⟩ := h1 hhas1
          have hkey_t_eq : ∀ c < args.d, ∀ x < m,
              t.mem (t.mem (args.keyPtrs + c) + x) = key c x := by
            intro c hc x hx
            have hkp : t.mem (args.keyPtrs + c) = s.mem (args.keyPtrs + c) :=
              hmod.2 _ (by omega)
            rw [hkp]
            exact hmod.2 _ (hk_dm c hc x hx)
          have hkp_t_eq : ∀ c < args.d, t.mem (args.keyPtrs + c) = s.mem (args.keyPtrs + c) :=
            fun c hc ↦ hmod.2 _ (by omega)
          have heq_spec := eqTupleProg_spec (w := w) ⟨args.keyPtrs, args.d, v, lastIdx⟩ (s := t)
            (by rw [hmod.1]; exact hkp_fr)
            (fun c hc ↦ by rw [hmod.1, hkp_t_eq c hc]; exact hk_fr c hc v hv_lt_m)
            (fun c hc ↦ by rw [hmod.1, hkp_t_eq c hc]; exact hk_fr c hc lastIdx (by omega))
          obtain ⟨hv_eqp, hst_eqp, hres_eqp, h01_eqp, hcost_eqp⟩ := heq_spec
          have hkey_iff : KeyEqFrom (fun c x ↦ t.mem (t.mem (args.keyPtrs + c) + x))
              args.d 0 v lastIdx ↔ KeyEqFrom key args.d 0 v lastIdx := by
            constructor <;> intro hk_e c _ hc <;>
              simpa only [hkey_t_eq c hc v hv_lt_m, hkey_t_eq c hc lastIdx (by omega)] using
                hk_e c (Nat.zero_le _) hc
          let eqVal :=
            (Memory.spec 0).clientResult t (eqTupleProg ⟨args.keyPtrs, args.d, v, lastIdx⟩)
          let outVal := if eqVal = 1 then lastIdx + 1 else 0
          let t₁ : Memory.State :=
            ⟨Function.update t.mem (args.matchOut + (v - args.n)) outVal, t.frontier⟩
          have hout_fit : Fits w outVal := by
            dsimp only [outVal]
            split_ifs
            · exact hn_fit.of_le (by omega)
            · exact fits_zero w
          have hstep_val : (Memory.spec w).ValidHistory t
              ((Memory.spec w).clientHistory t (sweepMatchStep (args, (i₀, (hasL, lastIdx))))) := by
            unfold sweepMatchStep
            refine validHistory_read_bind (by dsimp only; rw [hmod.1]; omega) ?_
            dsimp only; rw [hv_eq]; simp only [hvn, hhas0, ↓reduceIte]
            refine validHistory_bind_step hv_eqp ?_
            rw [clientState_width, hst_eqp, clientResult_width]
            split_ifs with heq1
            · exact validHistory_write_bind (by rw [hmod.1]; omega) (hn_fit.of_le (by omega))
                (validHistory_pure w _ _)
            · exact validHistory_write_bind (by rw [hmod.1]; omega) (fits_zero w)
                (validHistory_pure w _ _)
          have hstep_st : (Memory.spec 0).clientState t
              (sweepMatchStep (args, (i₀, (hasL, lastIdx)))) = t₁ := by
            unfold sweepMatchStep
            rw [clientState_bind_read]
            dsimp only; rw [hv_eq]; simp only [hvn, hhas0, ↓reduceIte]
            rw [StateTransitionSpec.clientState_bind, hst_eqp]
            change (Memory.spec 0).clientState t
              (if eqVal = 1 then
                (Memory.write (args.matchOut + (v - args.n)) (lastIdx + 1) >>= fun _ ↦
                  pure (i₀ + 1, (hasL, lastIdx)))
              else
                (Memory.write (args.matchOut + (v - args.n)) 0 >>= fun _ ↦
                  pure (i₀ + 1, (hasL, lastIdx)))) = t₁
            split_ifs with heq1
            · rw [clientState_bind_write, StateTransitionSpec.clientState_pure]
              simp [t₁, outVal, heq1]
            · rw [clientState_bind_write, StateTransitionSpec.clientState_pure]
              simp [t₁, outVal, heq1]
          have hstep_res : (Memory.spec 0).clientResult t
              (sweepMatchStep (args, (i₀, (hasL, lastIdx)))) = (i₀ + 1, (hasL, lastIdx)) := by
            unfold sweepMatchStep
            rw [clientResult_bind_read]
            dsimp only; rw [hv_eq]; simp only [hvn, hhas0, ↓reduceIte]
            rw [StateTransitionSpec.clientResult_bind, hst_eqp]
            split_ifs <;> rw [clientResult_bind_write] <;> rfl
          have hmod1 : ModifiesRange args.matchOut args.q s t₁ :=
            hmod.trans (ModifiesRange.write (by omega) (by omega))
          have h1' : hasL = 1 → lastIdx < args.n ∧
              ∃ j₀ : Fin m, j₀.1 < i₀ + 1 ∧ (σ j₀).1 = lastIdx ∧
                ∀ j, j₀.1 < j → j < i₀ + 1 → ∀ hj : j < m, args.n ≤ (σ ⟨j, hj⟩).1 := by
            intro _
            refine ⟨hlast_lt, j₀, by omega, hσ_j₀, fun j hgt hlt hj_m ↦ ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
            · exact hj₀_last j hgt hlt' hj_m
            · exact hv_ge
          have hdone' : ∀ j < i₀ + 1, ∀ hj : j < m, args.n ≤ (σ ⟨j, hj⟩).1 →
              let qk := (σ ⟨j, hj⟩).1 - args.n
              (t₁.mem (args.matchOut + qk) = 0 →
                ∀ p < args.n, ¬ KeyEqFrom key args.d 0 (args.n + qk) p) ∧
              (∀ p, t₁.mem (args.matchOut + qk) = p + 1 →
                p < args.n ∧ KeyEqFrom key args.d 0 (args.n + qk) p) := by
            intro j hj hj_m hge
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · have hne : args.matchOut + ((σ ⟨j, hj_m⟩).1 - args.n) ≠
                  args.matchOut + (v - args.n) := by
                have := hdistinct_qk j hlt hj_m hge; omega
              simp only [t₁, Function.update_of_ne hne]
              exact hdone j hlt hj_m hge
            · have ht1_self : t₁.mem (args.matchOut + ((σ ⟨j, hj_m⟩).1 - args.n)) = outVal :=
                Function.update_self _ _ _
              have hadd_j : args.n + ((σ ⟨j, hj_m⟩).1 - args.n) = v := hadd_qk
              dsimp only
              rw [ht1_self, hadd_j]
              dsimp only [outVal]
              by_cases heq1 : eqVal = 1
              · simp only [heq1, ↓reduceIte]
                refine ⟨fun h ↦ by omega, fun p hp ↦ ?_⟩
                have hp_eq : p = lastIdx := by omega
                subst hp_eq
                exact ⟨hlast_lt, hkey_iff.mp (hres_eqp.mp heq1)⟩
              · simp only [heq1, ↓reduceIte]
                refine ⟨fun _ p hp hkp ↦ ?_, fun _ h ↦ by omega⟩
                have ⟨_, hkm_last⟩ :=
                  hlast_matches ⟨j, hj_m⟩ hasL lastIdx h0 h1 h01 hv_ge p hp hkp
                exact heq1 (hres_eqp.mpr (hkey_iff.mpr hkm_last))
          obtain ⟨hv2, hm2, hd2, hc2⟩ :=
            ih (i₀ + 1) hasL lastIdx t₁ (by omega) hmod1 h01 (fun hh ↦ by omega) h1' hdone'
          refine ⟨(validHistory_bind w _ _ t).mpr
              ⟨hstep_val, by
                rw [clientResult_width, clientState_width, hstep_res, hstep_st]; exact hv2⟩,
            by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hm2,
            by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hd2, ?_⟩
          rw [show iterate sweepMatchStep args (k + 1) (i₀, (hasL, lastIdx)) =
              (sweepMatchStep (args, (i₀, (hasL, lastIdx)))).bind (iterate sweepMatchStep args k)
              from rfl,
            memoryCost_bind, hstep_res, hstep_st]
          have hcw : memoryCost (sweepMatchStep (args, (i₀, (hasL, lastIdx)))) t ≤
              3 * args.d + 2 := by
            unfold sweepMatchStep
            rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
            dsimp only; rw [hv_eq]; simp only [hvn, hhas0, ↓reduceIte]
            rw [memoryCost_bind', hst_eqp]
            have hif : memoryCost
                (if eqVal = 1 then
                  (Memory.write (args.matchOut + (v - args.n)) (lastIdx + 1) >>= fun _ ↦
                    pure (i₀ + 1, (hasL, lastIdx)))
                else
                  (Memory.write (args.matchOut + (v - args.n)) 0 >>= fun _ ↦
                    pure (i₀ + 1, (hasL, lastIdx)))) t = 1 := by
              split_ifs <;> rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
            change 1 + (memoryCost (eqTupleProg ⟨args.keyPtrs, args.d, v, lastIdx⟩) t +
              memoryCost (if eqVal = 1 then
                  (Memory.write (args.matchOut + (v - args.n)) (lastIdx + 1) >>= fun _ ↦
                    pure (i₀ + 1, (hasL, lastIdx)))
                else
                  (Memory.write (args.matchOut + (v - args.n)) 0 >>= fun _ ↦
                    pure (i₀ + 1, (hasL, lastIdx)))) t) ≤ 3 * args.d + 2
            rw [hif]
            dsimp only at hcost_eqp
            omega
          have hmul : (k + 1) * (3 * args.d + 2) = k * (3 * args.d + 2) + (3 * args.d + 2) := by
            ring
          omega
  obtain ⟨hv_all, hmod_all, hdone_all, hcost_all⟩ :=
    hloop m 0 0 0 s (by omega) (ModifiesRange.refl _ _ _) (Or.inl rfl)
      (fun _ _ hlt _ ↦ by omega) (fun h ↦ by omega) (fun _ hlt _ _ ↦ by omega)
  unfold sweepMatchProg
  refine ⟨validHistory_bind_step hv_all (validHistory_pure w _ _),
    by rw [StateTransitionSpec.clientState_bind]; exact hmod_all, ?_,
    by rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]; exact hcost_all⟩
  intro k hk
  rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
  let iq : Fin m := σ.symm ⟨args.n + k, by omega⟩
  have hσ_iq : (σ iq).1 = args.n + k := congrArg Fin.val (σ.apply_symm_apply ⟨args.n + k, by omega⟩)
  have hspec_iq := hdone_all iq.1 iq.2 iq.2 (by rw [Fin.eta, hσ_iq]; omega)
  rw [Fin.eta] at hspec_iq
  have hsub_iq : (σ iq).1 - args.n = k := by omega
  simpa only [hsub_iq, m] using hspec_iq

/-- Frontier-bounded Word-RAM realization certificate for `sweepMatchProg`. -/
theorem sweepMatchProg_realizesBounded :
    RealizesBounded .exact sweepMatchProg WordEncoding.encode WordEncoding.encode
      (fun w args s ↦
        Fits w 1 ∧
        Fits w (args.arr + (args.n + args.q)) ∧
        Fits w (args.matchOut + args.q) ∧
        Fits w (args.keyPtrs + args.d) ∧
        Fits w args.n ∧
        SweepMatchValid args s)
      (fun _ _ ↦ 0) := by
  have heq := eqTupleProg_realizesBounded
  unfold sweepMatchProg
  realize
  · exact h.2.1.of_le (by omega)
  · obtain ⟨h1, harrF, hmF, hkpF, hnF, hsv⟩ := h
    obtain ⟨harr_fr, hkp_fr, hm_fr, ham, hkm, hk_fr, hk_dm, σ, hσ_eq, _⟩ := hsv
    refine iterationSafe_of_stepInv _ _ w _
      (fun j st t ↦ st.1 + j = d.n + d.q ∧ ModifiesRange d.matchOut d.q s t ∧
        (st.2.1 = 0 ∨ st.2.1 = 1) ∧ (st.2.1 = 1 → st.2.2 < d.n))
      (fun j st t ⟨hj, hmod, h01, hlast⟩ ↦ ?_)
      ⟨by omega, ModifiesRange.refl _ _ _, Or.inl rfl, fun h ↦ by dsimp only at h; omega⟩
    have hi : st.1 < d.n + d.q := by omega
    have hv_eq : t.mem (d.arr + st.1) = (σ ⟨st.1, hi⟩).1 := by
      rw [hmod.2 _ (by omega)]; exact hσ_eq ⟨st.1, hi⟩
    have hv_lt : t.mem (d.arr + st.1) < d.n + d.q := by rw [hv_eq]; exact (σ ⟨st.1, hi⟩).2
    have hkp_eq : ∀ c < d.d, t.mem (d.keyPtrs + c) = s.mem (d.keyPtrs + c) :=
      fun c hc ↦ hmod.2 _ (by omega)
    dsimp only [sweepMatchStep]
    refine ⟨?_, ?_⟩
    · refine ⟨harrF.of_le (by omega), ?_⟩
      split_ifs with hvn hhas0 heq1
      · exact ⟨harrF.of_le (by omega), h1⟩
      · exact ⟨⟨by omega, hmF.of_le (by omega)⟩, harrF.of_le (by omega)⟩
      · have hlast_lt : st.2.2 < d.n := hlast (by omega)
        have hkuF : ∀ c < d.d, Fits w (t.mem (d.keyPtrs + c) + t.mem (d.arr + st.1)) := by
          intro c hc
          rw [hkp_eq c hc]
          exact hmem.1.of_le (le_of_lt (hk_fr c hc _ hv_lt))
        have hkvF : ∀ c < d.d, Fits w (t.mem (d.keyPtrs + c) + st.2.2) := by
          intro c hc
          rw [hkp_eq c hc]
          exact hmem.1.of_le (le_of_lt (hk_fr c hc _ (by omega)))
        exact ⟨⟨h1, hkpF, hkuF, hkvF⟩, h1,
          ⟨⟨by omega, hmF.of_le (by omega)⟩, hnF.of_le (by omega)⟩, harrF.of_le (by omega)⟩
      · have hlast_lt : st.2.2 < d.n := hlast (by omega)
        have hkuF : ∀ c < d.d, Fits w (t.mem (d.keyPtrs + c) + t.mem (d.arr + st.1)) := by
          intro c hc
          rw [hkp_eq c hc]
          exact hmem.1.of_le (le_of_lt (hk_fr c hc _ hv_lt))
        have hkvF : ∀ c < d.d, Fits w (t.mem (d.keyPtrs + c) + st.2.2) := by
          intro c hc
          rw [hkp_eq c hc]
          exact hmem.1.of_le (le_of_lt (hk_fr c hc _ (by omega)))
        exact ⟨⟨h1, hkpF, hkuF, hkvF⟩, h1,
          ⟨by omega, hmF.of_le (by omega)⟩, harrF.of_le (by omega)⟩
    · by_cases hvn : t.mem (d.arr + st.1) < d.n
      · rw [clientResult_bind_read, clientState_bind_read]
        simp only [hvn, ↓reduceIte, StateTransitionSpec.clientResult_pure]
        exact ⟨by omega, hmod, Or.inr trivial, fun _ ↦ trivial⟩
      · by_cases hhas0 : st.2.1 = 0
        · rw [clientResult_bind_read, clientState_bind_read]
          simp only [hvn, hhas0, ↓reduceIte]
          rw [clientResult_bind_write, clientState_bind_write,
            StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_pure]
          exact ⟨by omega, hmod.trans (ModifiesRange.write (by omega) (by omega)),
            Or.inl rfl, fun h ↦ by dsimp only at h; omega⟩
        · have hlast_lt : st.2.2 < d.n := hlast (by omega)
          have heq_st := (eqTupleProg_spec (w := w) ⟨d.keyPtrs, d.d, t.mem (d.arr + st.1), st.2.2⟩
            (s := t) (by rw [hmod.1]; exact hkp_fr)
            (fun c hc ↦ by dsimp only at hc ⊢; rw [hmod.1, hkp_eq c hc]; exact hk_fr c hc _ hv_lt)
            (fun c hc ↦ by
              dsimp only at hc ⊢; rw [hmod.1, hkp_eq c hc]; exact hk_fr c hc _ (by omega))).2.1
          rw [clientResult_bind_read, clientState_bind_read]
          simp only [hvn, hhas0, ↓reduceIte]
          rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind, heq_st]
          split_ifs <;>
            rw [clientResult_bind_write, clientState_bind_write,
              StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_pure] <;>
            exact ⟨by omega, hmod.trans (ModifiesRange.write (by omega) (by omega)), h01, hlast⟩

end Papers.arxiv_2112_14980

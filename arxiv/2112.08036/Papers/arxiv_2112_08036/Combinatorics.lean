module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarjick Bakshi, "Smooth torus quotients of
   Richardson varieties in the Grassmannian", arXiv:2112.08036,
   https://arxiv.org/abs/2112.08036, DOI: https://doi.org/10.1142/s0219498825501245. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Hom.PowersetCard

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases

/-!
# Combinatorics of Grassmannian Schubert and Richardson Varieties

Combinatorial infrastructure on `I(k, n) = Set.powersetCard (Fin n) k`: strictly increasing
enumerations, Bruhat partial order, longest-element duality, Young diagrams, Lakshmibai–Weyman
hook removals, tangent-pair dimension formula at `T`-fixed points, minimal semistable indices
`w_{k,n}` and `v_{k,n}`, smoothness criteria, and balanced column-major chains.

## Main declarations

- `idxFin`, `idxVal`, `ofStrictMono`: 0-indexed and 1-indexed enumerations of
  `Set.powersetCard (Fin n) k`.
- `bruhatLE`, `bruhatBot`, `bruhatTop`, `dualIdx`: Bruhat order, extrema, and longest-element
  involution.
- `boldSeq`, `schubertDim`, `replaceIdx`, `exists_bruhat_step`: Young diagrams, Schubert dimension,
  single-entry replacement, and Bruhat covers.
- `IsSchubertJump`, `lwHookComponent`, `schubertSingSet`, `oppSchubertSingSet`, `maxReach`,
  `schubertTangentPairs`, `card_schubertTangentPairs_eq_sum_boldSeq_maxReach`,
  `card_schubertTangentPairs_eq_schubertDim_iff`: Lakshmibai–Weyman singular components and exact
  tangent-pair dimension formula.
- `aSeq`, `minSemistableUpper`, `minSemistableLower`: minimal semistable indices `w_{k,n}` and
  `v_{k,n}`.
- `schubertSmoothCombCond`, `oppSchubertSmoothCombCond`,
  `forall_not_bruhatLE_schubertSingSet_iff`, `forall_not_bruhatLE_oppSchubertSingSet_iff`,
  `paperUneditedOppCond`, `counterexample_paperUneditedOppCond_k3_n8`,
  `counterexample_paperUneditedOppCond_k7_n10`: combinatorial smoothness equivalences and
  counterexamples to the unedited opposite-Schubert condition.
- `semistableChain`, `card_filter_mem_semistableChain_eq_k`, `bruhatLE_of_balanced_family`:
  balanced column-major chain in `[v_{k,n}, w_{k,n}]` and pigeonhole necessity.

## Source correspondence

- Sarjick Bakshi, *Smooth torus quotients of Richardson varieties in the Grassmannian*
  (`arXiv:2112.08036`):
  - Section 3: `boldSeq`, `dualIdx`, `IsSchubertJump`, `lwHookComponent`,
    `schubertSingSet`, `oppSchubertSingSet`, `bruhatLE_lwHookComponent_iff`,
    `card_schubertTangentPairs_eq_schubertDim_iff`.
  - Section 4 (): `aSeq`, `minSemistableUpper`,
    `minSemistableLower`, `semistableChain`, `bruhatLE_of_balanced_family`.
  - Section 5 (): `schubertSmoothCombCond`,
    `oppSchubertSmoothCombCond`, `forall_not_bruhatLE_schubertSingSet_iff`,
    `forall_not_bruhatLE_oppSchubertSingSet_iff`.

## Formalization Notes

In `arXiv:2112.08036`, the opposite-Schubert branch of condition `(3)` in
states `a_{j-1} ≤ c_j + 1` whenever `c_j ≥ c_{j-1} + 2` (`paperUneditedOppCond`). The sharp
condition equivalent to `(2)` is `oppSchubertSmoothCombCond`, requiring
`(v_{k,n})_{j-1} + 1 ≤ c_j`. Both directions of the unedited equivalence fail:
`counterexample_paperUneditedOppCond_k3_n8` (`k = 3, n = 8, v = (1, 2, 4)`) satisfies `(2)` while
violating `paperUneditedOppCond`, and `counterexample_paperUneditedOppCond_k7_n10`
(`k = 7, n = 10, v = (1, 2, 3, 4, 5, 6, 8)`) satisfies `paperUneditedOppCond` while violating `(2)`.
In Section 3, `v'_i = n + 1 - v_{k - i}` omits the `+ 1` subscript shift; `dualIdx` implements
`n + 1 - v_{k + 1 - i}`.
-/

public section

namespace Papers.arxiv_2112_08036

section IndexEnumeration

variable {k n : ℕ}

/-- The `j`-th element (0-indexed in `Fin n`) of `I : Set.powersetCard (Fin n) k` in increasing
order. -/
noncomputable def idxFin (I : Set.powersetCard (Fin n) k) (j : Fin k) : Fin n :=
  Set.powersetCard.ofFinEmbEquiv.symm I j

theorem idxFin_def (I : Set.powersetCard (Fin n) k) (j : Fin k) :
    idxFin I j = Set.powersetCard.ofFinEmbEquiv.symm I j := by rw [idxFin]

/-- The `j`-th element of `I : Set.powersetCard (Fin n) k` in 1-indexed notation `{1, ..., n}`. -/
noncomputable def idxVal (I : Set.powersetCard (Fin n) k) (j : Fin k) : ℕ := (idxFin I j).val + 1

theorem idxVal_def (I : Set.powersetCard (Fin n) k) (j : Fin k) :
    idxVal I j = (idxFin I j).val + 1 := by rw [idxVal]

/-- The 0-indexed enumeration `idxFin I` is strictly monotone. -/
theorem idxFin_strictMono (I : Set.powersetCard (Fin n) k) : StrictMono (idxFin I) :=
  (Set.powersetCard.ofFinEmbEquiv.symm I).strictMono

@[simp, grind =]
theorem idxFin_le_idxFin_iff (I : Set.powersetCard (Fin n) k) (i j : Fin k) :
    idxFin I i ≤ idxFin I j ↔ i ≤ j := (idxFin_strictMono I).le_iff_le

@[simp, grind =]
theorem idxFin_lt_idxFin_iff (I : Set.powersetCard (Fin n) k) (i j : Fin k) :
    idxFin I i < idxFin I j ↔ i < j := (idxFin_strictMono I).lt_iff_lt

@[simp, grind =]
theorem idxFin_eq_idxFin_iff (I : Set.powersetCard (Fin n) k) (i j : Fin k) :
    idxFin I i = idxFin I j ↔ i = j := (idxFin_strictMono I).injective.eq_iff

/-- The 1-indexed enumeration `idxVal I` is strictly monotone. -/
theorem idxVal_strictMono (I : Set.powersetCard (Fin n) k) : StrictMono (idxVal I) :=
  fun _ _ hij ↦ Nat.add_lt_add_right (idxFin_strictMono I hij) 1

/-- Every 1-indexed entry satisfies `idxVal I j ≤ n`. -/
theorem idxVal_le_n (I : Set.powersetCard (Fin n) k) (j : Fin k) : idxVal I j ≤ n :=
  (idxFin I j).isLt

/-- Every `idxFin I j` belongs to the underlying finset of `I`. -/
theorem idxFin_mem (I : Set.powersetCard (Fin n) k) (j : Fin k) :
    idxFin I j ∈ (I : Finset (Fin n)) :=
  Set.powersetCard.mem_coe_iff.mpr <|
    (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I (idxFin I j)).mp ⟨j, rfl⟩

/-- Membership in `I` is equivalent to lying in the range of `idxFin I`. -/
theorem mem_iff_exists_idxFin (I : Set.powersetCard (Fin n) k) (x : Fin n) :
    x ∈ (I : Finset (Fin n)) ↔ ∃ j : Fin k, idxFin I j = x := by
  rw [Set.powersetCard.mem_coe_iff, ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]; rfl

/-- Extensionality via `idxFin`. -/
theorem ext_idxFin {v w : Set.powersetCard (Fin n) k}
    (h : ∀ j : Fin k, idxFin v j = idxFin w j) : v = w :=
  Set.powersetCard.ofFinEmbEquiv.symm.injective (DFunLike.ext _ _ h)

/-- Extensionality via `idxVal`. -/
theorem ext_idxVal {v w : Set.powersetCard (Fin n) k}
    (h : ∀ j : Fin k, idxVal v j = idxVal w j) : v = w :=
  ext_idxFin fun j ↦ Fin.ext (Nat.succ.inj (h j))

/-- Construct an element of `Set.powersetCard (Fin n) k` from a strictly monotone function. -/
noncomputable def ofStrictMono {f : Fin k → Fin n} (hf : StrictMono f) :
    Set.powersetCard (Fin n) k :=
  Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono f hf)

theorem ofStrictMono_def {f : Fin k → Fin n} (hf : StrictMono f) :
    ofStrictMono hf = Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono f hf) := by
  rw [ofStrictMono]

@[simp, grind =]
theorem idxFin_ofStrictMono {f : Fin k → Fin n} (hf : StrictMono f) (j : Fin k) :
    idxFin (ofStrictMono hf) j = f j := by
  rw [idxFin_def, ofStrictMono_def, Equiv.symm_apply_apply]; rfl

@[simp, grind =]
theorem idxVal_ofStrictMono {f : Fin k → Fin n} (hf : StrictMono f) (j : Fin k) :
    idxVal (ofStrictMono hf) j = (f j).val + 1 := by rw [idxVal_def, idxFin_ofStrictMono]

@[simp, grind =]
theorem mem_ofStrictMono_iff {f : Fin k → Fin n} (hf : StrictMono f) (x : Fin n) :
    x ∈ (ofStrictMono hf : Finset (Fin n)) ↔ ∃ j : Fin k, f j = x := by
  simp [mem_iff_exists_idxFin]

@[simp, grind =]
theorem ofStrictMono_idxFin (I : Set.powersetCard (Fin n) k) :
    ofStrictMono (idxFin_strictMono I) = I :=
  ext_idxFin fun j ↦ idxFin_ofStrictMono (idxFin_strictMono I) j

/-- Monotonicity gap inequality `(idxFin I a).val + (b.val - a.val) ≤ (idxFin I b).val`. -/
theorem idxFin_val_add_sub_le (I : Set.powersetCard (Fin n) k) {a b : Fin k} (hab : a ≤ b) :
    (idxFin I a).val + (b.val - a.val) ≤ (idxFin I b).val := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
  induction d generalizing b with
  | zero => obtain rfl : b = a := Fin.ext (by omega); simp
  | succ d ih =>
    let b' : Fin k := ⟨a.val + d, by omega⟩
    have hb' : b'.val = a.val + d := rfl
    have h1 := ih (b := b') (Fin.le_def.mpr (by omega)) hb'
    have h2 : (idxFin I b').val < (idxFin I b).val :=
      idxFin_strictMono I (Fin.lt_def.mpr (by omega))
    omega

/-- Lower bound `j.val ≤ (idxFin I j).val`. -/
theorem val_le_idxFin_val (I : Set.powersetCard (Fin n) k) (j : Fin k) :
    j.val ≤ (idxFin I j).val := by
  have h := idxFin_val_add_sub_le I (a := ⟨0, Nat.zero_lt_of_lt j.isLt⟩) (b := j)
    (Fin.le_def.mpr (Nat.zero_le _))
  dsimp at h; omega

/-- Upper bound `(idxFin I j).val + k ≤ n + j.val`. -/
theorem idxFin_val_add_k_le (I : Set.powersetCard (Fin n) k) (j : Fin k) :
    (idxFin I j).val + k ≤ n + j.val := by
  have hk := j.isLt; let last : Fin k := ⟨k - 1, by omega⟩
  have h := idxFin_val_add_sub_le I (a := j) (b := last) (Fin.le_def.mpr (by dsimp [last]; omega))
  have := (idxFin I last).isLt; dsimp [last] at h; omega

/-- Threshold counting: at least `j + 1` elements of `I` are `≤ x` iff `idxFin I j ≤ x`. -/
theorem card_filter_le_iff_idxFin_le (I : Set.powersetCard (Fin n) k) (j : Fin k) (x : Fin n) :
    j.val + 1 ≤ ((I : Finset (Fin n)).filter (· ≤ x)).card ↔ idxFin I j ≤ x := by
  rw [show (I : Finset (Fin n)).filter (· ≤ x) =
      (Finset.univ.filter fun i : Fin k ↦ idxFin I i ≤ x).image (idxFin I) by
    ext y; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      mem_iff_exists_idxFin]
    exact ⟨fun ⟨⟨i, hi⟩, hy⟩ ↦ ⟨i, hi.symm ▸ hy, hi⟩, fun ⟨i, hi, hy⟩ ↦ ⟨⟨i, hy⟩, hy ▸ hi⟩⟩,
    Finset.card_image_of_injective _ (idxFin_strictMono I).injective]
  refine ⟨fun hcard ↦ by_contra fun hlt ↦ ?_, fun hjx ↦ ?_⟩
  · have hsub : (Finset.univ.filter fun i : Fin k ↦ idxFin I i ≤ x) ⊆ Finset.Iio j := fun i hi ↦
      Finset.mem_Iio.mpr <| (idxFin_lt_idxFin_iff I i j).mp <|
        lt_of_le_of_lt (Finset.mem_filter.mp hi).2 (not_le.mp hlt)
    have := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio j); omega
  · have hsub : Finset.Iic j ⊆ Finset.univ.filter fun i : Fin k ↦ idxFin I i ≤ x := fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        le_trans ((idxFin_le_idxFin_iff I i j).mpr (Finset.mem_Iic.mp hi)) hjx⟩
    have := (Fin.card_Iic j).symm.trans_le (Finset.card_le_card hsub); omega

end IndexEnumeration

/-! ### Bruhat partial order, extrema, and longest-element duality -/

section BruhatOrder

variable {k n : ℕ}

/-- Bruhat partial order on `Set.powersetCard (Fin n) k`. -/
def bruhatLE (v w : Set.powersetCard (Fin n) k) : Prop := ∀ j : Fin k, idxFin v j ≤ idxFin w j

theorem bruhatLE_def (v w : Set.powersetCard (Fin n) k) :
    bruhatLE v w ↔ ∀ j : Fin k, idxFin v j ≤ idxFin w j := Iff.rfl

/-- Decidability of `bruhatLE`. -/
noncomputable instance instDecidableBruhatLE (v w : Set.powersetCard (Fin n) k) :
    Decidable (bruhatLE v w) :=
  decidable_of_iff (∀ j : Fin k, idxFin v j ≤ idxFin w j) (bruhatLE_def v w).symm

@[simp]
theorem bruhatLE_refl (v : Set.powersetCard (Fin n) k) : bruhatLE v v := fun _ ↦ le_rfl

/-- Transitivity of `bruhatLE`. -/
theorem bruhatLE_trans {u v w : Set.powersetCard (Fin n) k}
    (huv : bruhatLE u v) (hvw : bruhatLE v w) : bruhatLE u w := fun j ↦ le_trans (huv j) (hvw j)

/-- Antisymmetry of `bruhatLE`. -/
theorem bruhatLE_antisymm {v w : Set.powersetCard (Fin n) k}
    (hvw : bruhatLE v w) (hwv : bruhatLE w v) : v = w :=
  ext_idxFin fun j ↦ le_antisymm (hvw j) (hwv j)

/-- Bruhat order in terms of 1-indexed values `idxVal`. -/
theorem bruhatLE_iff_idxVal (v w : Set.powersetCard (Fin n) k) :
    bruhatLE v w ↔ ∀ j : Fin k, idxVal v j ≤ idxVal w j :=
  forall_congr' fun _ ↦ by rw [idxVal_def, idxVal_def, Nat.add_le_add_iff_right]; rfl

/-- Counting characterization of `bruhatLE`. -/
theorem bruhatLE_iff_card_filter_le (v w : Set.powersetCard (Fin n) k) :
    bruhatLE v w ↔ ∀ x : Fin n, ((w : Finset (Fin n)).filter (· ≤ x)).card ≤
      ((v : Finset (Fin n)).filter (· ≤ x)).card := by
  refine ⟨fun hvw x ↦ ?_, fun h j ↦ (card_filter_le_iff_idxFin_le v j (idxFin w j)).mp <|
    ((card_filter_le_iff_idxFin_le w j (idxFin w j)).mpr le_rfl).trans (h (idxFin w j))⟩
  set c := ((w : Finset (Fin n)).filter (· ≤ x)).card
  rcases Nat.eq_zero_or_pos c with hc | hc
  · omega
  · have hck : c ≤ k := (Finset.card_filter_le _ _).trans_eq (Set.powersetCard.card_eq w)
    let j : Fin k := ⟨c - 1, by omega⟩
    have := (card_filter_le_iff_idxFin_le v j x).mpr <|
      le_trans (hvw j) ((card_filter_le_iff_idxFin_le w j x).mp (by dsimp [j]; omega))
    dsimp [j] at this; omega

/-- Bottom element `(1, 2, ..., k)` of `Set.powersetCard (Fin n) k` in Bruhat order. -/
noncomputable def bruhatBot (k n : ℕ) (h : k ≤ n) : Set.powersetCard (Fin n) k :=
  ofStrictMono (show StrictMono (fun j : Fin k ↦ (⟨j.val, lt_of_lt_of_le j.isLt h⟩ : Fin n)) from
    fun _ _ hij ↦ hij)

@[simp, grind =]
theorem idxFin_bruhatBot (h : k ≤ n) (j : Fin k) :
    idxFin (bruhatBot k n h) j = ⟨j.val, lt_of_lt_of_le j.isLt h⟩ := by
  rw [bruhatBot, idxFin_ofStrictMono]

@[simp, grind =]
theorem idxVal_bruhatBot (h : k ≤ n) (j : Fin k) : idxVal (bruhatBot k n h) j = j.val + 1 := by
  rw [idxVal_def, idxFin_bruhatBot]

/-- Every element dominates `bruhatBot k n h`. -/
theorem bruhatBot_le (h : k ≤ n) (w : Set.powersetCard (Fin n) k) :
    bruhatLE (bruhatBot k n h) w := fun j ↦ by rw [idxFin_bruhatBot]; exact val_le_idxFin_val w j

/-- Top element `(n - k + 1, ..., n)` of `Set.powersetCard (Fin n) k` in Bruhat order. -/
noncomputable def bruhatTop (k n : ℕ) (h : k ≤ n) : Set.powersetCard (Fin n) k :=
  ofStrictMono (show StrictMono (fun j : Fin k ↦ (⟨n - k + j.val, by omega⟩ : Fin n)) from
    fun _ _ hij ↦ Nat.add_lt_add_left hij _)

@[simp, grind =]
theorem idxFin_bruhatTop (h : k ≤ n) (j : Fin k) :
    idxFin (bruhatTop k n h) j = ⟨n - k + j.val, by omega⟩ := by
  rw [bruhatTop, idxFin_ofStrictMono]

@[simp, grind =]
theorem idxVal_bruhatTop (h : k ≤ n) (j : Fin k) :
    idxVal (bruhatTop k n h) j = n - k + j.val + 1 := by rw [idxVal_def, idxFin_bruhatTop]

/-- Every element is bounded above by `bruhatTop k n h`. -/
theorem le_bruhatTop (h : k ≤ n) (w : Set.powersetCard (Fin n) k) :
    bruhatLE w (bruhatTop k n h) := fun j ↦ by
  rw [idxFin_bruhatTop]; have := idxFin_val_add_k_le w j
  change (idxFin w j).val ≤ n - k + j.val; omega

/-- Longest-element duality involution sending `v` to `{Fin.rev x | x ∈ v}`. -/
def dualIdx (v : Set.powersetCard (Fin n) k) : Set.powersetCard (Fin n) k :=
  Set.powersetCard.map k Fin.revPerm.toEmbedding v

theorem dualIdx_def (v : Set.powersetCard (Fin n) k) :
    dualIdx v = Set.powersetCard.map k Fin.revPerm.toEmbedding v := by rw [dualIdx]

@[simp, grind =]
theorem mem_dualIdx_iff (v : Set.powersetCard (Fin n) k) (x : Fin n) :
    x ∈ (dualIdx v : Finset (Fin n)) ↔ x.rev ∈ (v : Finset (Fin n)) := by
  rw [dualIdx_def, Set.powersetCard.val_map, Finset.mem_map]
  exact ⟨fun ⟨y, hy, h⟩ ↦ by simpa [Fin.revPerm, ← h] using hy,
    fun hx ↦ ⟨x.rev, hx, by simp [Fin.revPerm]⟩⟩

@[simp, grind =]
theorem dualIdx_dualIdx (v : Set.powersetCard (Fin n) k) : dualIdx (dualIdx v) = v :=
  Subtype.ext <| Finset.ext fun _ ↦ by simp

@[simp, grind =]
theorem idxFin_dualIdx (v : Set.powersetCard (Fin n) k) (j : Fin k) :
    idxFin (dualIdx v) j = (idxFin v j.rev).rev := by
  have hmono : StrictMono (fun i : Fin k ↦ (idxFin v i.rev).rev) :=
    fun _ _ hab ↦ Fin.rev_lt_rev.mpr (idxFin_strictMono v (Fin.rev_lt_rev.mpr hab))
  rw [show dualIdx v = ofStrictMono hmono from Subtype.ext <| Finset.ext fun x ↦ by
    rw [mem_dualIdx_iff, mem_ofStrictMono_iff, mem_iff_exists_idxFin]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.rev, by simp [hi]⟩, fun ⟨i, hi⟩ ↦ ⟨i.rev, by rw [← hi, Fin.rev_rev]⟩⟩,
    idxFin_ofStrictMono]

@[simp, grind =]
theorem idxVal_dualIdx (v : Set.powersetCard (Fin n) k) (j : Fin k) :
    idxVal (dualIdx v) j = n + 1 - idxVal v j.rev := by
  rw [idxVal_def, idxFin_dualIdx, idxVal_def, Fin.val_rev]
  have := (idxFin v j.rev).isLt; omega

@[simp, grind =]
theorem bruhatLE_dualIdx_iff (v w : Set.powersetCard (Fin n) k) :
    bruhatLE (dualIdx w) (dualIdx v) ↔ bruhatLE v w :=
  ⟨fun h j ↦ by simpa [idxFin_dualIdx] using h j.rev,
   fun h j ↦ by simpa [idxFin_dualIdx] using h j.rev⟩

end BruhatOrder

/-! ### Young diagrams, Schubert dimension, replacement, and Bruhat covers -/

section YoungDiagramAndReplace

variable {k n : ℕ}

/-- Weakly increasing Young diagram row lengths `boldSeq w j = (idxFin w j).val - j.val`. -/
noncomputable def boldSeq (w : Set.powersetCard (Fin n) k) (j : Fin k) : ℕ :=
  (idxFin w j).val - j.val

theorem boldSeq_def (w : Set.powersetCard (Fin n) k) (j : Fin k) :
    boldSeq w j = (idxFin w j).val - j.val := by rw [boldSeq]

@[simp, grind =]
theorem boldSeq_add_val (w : Set.powersetCard (Fin n) k) (j : Fin k) :
    boldSeq w j + j.val = (idxFin w j).val := by
  rw [boldSeq_def]; have := val_le_idxFin_val w j; omega

/-- Young diagram row lengths `boldSeq w` are weakly increasing. -/
theorem boldSeq_mono (w : Set.powersetCard (Fin n) k) : Monotone (boldSeq w) := fun a b hab ↦ by
  have := idxFin_val_add_sub_le w hab; have := val_le_idxFin_val w a; have := val_le_idxFin_val w b
  have : a.val ≤ b.val := hab; rw [boldSeq_def, boldSeq_def]; omega

/-- Every Young diagram row length is bounded above by `n - k`. -/
theorem boldSeq_le (w : Set.powersetCard (Fin n) k) (j : Fin k) : boldSeq w j ≤ n - k := by
  have := idxFin_val_add_k_le w j; rw [boldSeq_def]; omega

/-- Complementary Young diagram identity under `dualIdx`. -/
theorem boldSeq_dualIdx (w : Set.powersetCard (Fin n) k) (j : Fin k) :
    boldSeq (dualIdx w) j + boldSeq w j.rev = n - k := by
  rw [boldSeq_def, boldSeq_def, idxFin_dualIdx, Fin.val_rev, Fin.val_rev]
  have h1 := val_le_idxFin_val w j.rev; have h2 := idxFin_val_add_k_le w j.rev
  rw [Fin.val_rev] at h1 h2; omega

/-- Bruhat order in terms of `boldSeq`. -/
theorem bruhatLE_iff_boldSeq (v w : Set.powersetCard (Fin n) k) :
    bruhatLE v w ↔ ∀ j : Fin k, boldSeq v j ≤ boldSeq w j :=
  forall_congr' fun j ↦ by
    have := boldSeq_add_val v j; have := boldSeq_add_val w j
    change (idxFin v j).val ≤ (idxFin w j).val ↔ _; omega

/-- Dimension of the Schubert variety `X(w)`: `∑ j : Fin k, boldSeq w j`. -/
noncomputable def schubertDim (w : Set.powersetCard (Fin n) k) : ℕ := ∑ j : Fin k, boldSeq w j

theorem schubertDim_def (w : Set.powersetCard (Fin n) k) :
    schubertDim w = ∑ j : Fin k, boldSeq w j := by rw [schubertDim]

/-- Complementary dimension identity `schubertDim (dualIdx w) + schubertDim w = k * (n - k)`. -/
theorem schubertDim_dualIdx (w : Set.powersetCard (Fin n) k) :
    schubertDim (dualIdx w) + schubertDim w = k * (n - k) := by
  rw [schubertDim_def, schubertDim_def, (Equiv.sum_comp Fin.revPerm (boldSeq w)).symm,
    ← Finset.sum_add_distrib]
  simp [boldSeq_dualIdx]

/-- Monotonicity of `schubertDim` with respect to Bruhat order. -/
theorem schubertDim_mono {v w : Set.powersetCard (Fin n) k} (h : bruhatLE v w) :
    schubertDim v ≤ schubertDim w :=
  Finset.sum_le_sum fun j _ ↦ (bruhatLE_iff_boldSeq v w).mp h j

/-- Strict monotonicity of `schubertDim` for distinct Bruhat-comparable indices. -/
theorem schubertDim_lt_of_ne {v w : Set.powersetCard (Fin n) k}
    (h : bruhatLE v w) (hne : v ≠ w) : schubertDim v < schubertDim w := by
  have ⟨j₀, hj₀⟩ : ∃ j : Fin k, idxFin v j ≠ idxFin w j := by
    by_contra hall; push Not at hall; exact hne (ext_idxFin hall)
  refine Finset.sum_lt_sum (fun j _ ↦ (bruhatLE_iff_boldSeq v w).mp h j) ⟨j₀, Finset.mem_univ _, ?_⟩
  have hle : (idxFin v j₀).val ≤ (idxFin w j₀).val := h j₀
  have hneq : (idxFin v j₀).val ≠ (idxFin w j₀).val := fun e ↦ hj₀ (Fin.ext e)
  have := boldSeq_add_val v j₀; have := boldSeq_add_val w j₀; omega

/-- Single-entry replacement: replace `idxFin τ s` in `τ` by `q ∉ τ`. -/
noncomputable def replaceIdx (τ : Set.powersetCard (Fin n) k) (s : Fin k) (q : Fin n)
    (hq : q ∉ (τ : Finset (Fin n))) : Set.powersetCard (Fin n) k :=
  ⟨insert q ((τ : Finset (Fin n)).erase (idxFin τ s)), by
    rw [Set.powersetCard.mem_iff,
      Finset.card_insert_of_notMem (fun h ↦ hq (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem (idxFin_mem τ s), Set.powersetCard.card_eq τ]
    have := s.isLt; omega⟩

theorem coe_replaceIdx (τ : Set.powersetCard (Fin n) k) (s : Fin k) (q : Fin n)
    (hq : q ∉ (τ : Finset (Fin n))) :
    (replaceIdx τ s q hq : Finset (Fin n)) =
      insert q ((τ : Finset (Fin n)).erase (idxFin τ s)) := by rw [replaceIdx]

@[simp, grind =]
theorem mem_replaceIdx_iff (τ : Set.powersetCard (Fin n) k) (s : Fin k) (q : Fin n)
    (hq : q ∉ (τ : Finset (Fin n))) (x : Fin n) :
    x ∈ (replaceIdx τ s q hq : Finset (Fin n)) ↔
      x = q ∨ (x ∈ (τ : Finset (Fin n)) ∧ x ≠ idxFin τ s) := by
  rw [coe_replaceIdx, Finset.mem_insert, Finset.mem_erase, and_comm]

/-- The replaced element `idxFin τ s` does not belong to `replaceIdx τ s q hq`. -/
theorem idxFin_notMem_replaceIdx (τ : Set.powersetCard (Fin n) k) (s : Fin k) (q : Fin n)
    (hq : q ∉ (τ : Finset (Fin n))) :
    idxFin τ s ∉ (replaceIdx τ s q hq : Finset (Fin n)) := by
  rw [mem_replaceIdx_iff]; rintro (heq | ⟨_, hne⟩)
  · exact hq (heq ▸ idxFin_mem τ s)
  · exact hne rfl

/-- Replacing `q` back by `idxFin τ s` recovers `τ`. -/
theorem replaceIdx_self (τ : Set.powersetCard (Fin n) k) (s t : Fin k) (q : Fin n)
    (hq : q ∉ (τ : Finset (Fin n))) (ht : idxFin (replaceIdx τ s q hq) t = q) :
    replaceIdx (replaceIdx τ s q hq) t (idxFin τ s) (idxFin_notMem_replaceIdx τ s q hq) = τ := by
  apply Subtype.ext; ext x; rw [mem_replaceIdx_iff, ht, mem_replaceIdx_iff]
  constructor
  · rintro (rfl | ⟨(rfl | ⟨hx, _⟩), hne⟩)
    · exact idxFin_mem τ s
    · exact absurd rfl hne
    · exact hx
  · intro hx; by_cases hxs : x = idxFin τ s
    · exact Or.inl hxs
    · exact Or.inr ⟨Or.inr ⟨hx, hxs⟩, fun hxq ↦ hq (hxq ▸ hx)⟩

private theorem card_filter_le_replaceIdx (τ : Set.powersetCard (Fin n) k) (s : Fin k) (q : Fin n)
    (hq : q ∉ (τ : Finset (Fin n))) (x : Fin n) :
    ((replaceIdx τ s q hq : Finset (Fin n)).filter (· ≤ x)).card +
        (if idxFin τ s ≤ x then 1 else 0) =
      ((τ : Finset (Fin n)).filter (· ≤ x)).card + (if q ≤ x then 1 else 0) := by
  set F := (τ : Finset (Fin n)).filter (· ≤ x)
  rw [coe_replaceIdx, Finset.filter_insert,
    show ((τ : Finset (Fin n)).erase (idxFin τ s)).filter (· ≤ x) = F.erase (idxFin τ s) by
      ext y; simp only [F, Finset.mem_filter, Finset.mem_erase]; tauto]
  have hnot : q ∉ F.erase (idxFin τ s) := fun h ↦
    hq (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
  have hins : (if q ≤ x then insert q (F.erase (idxFin τ s)) else F.erase (idxFin τ s)).card =
      (F.erase (idxFin τ s)).card + (if q ≤ x then 1 else 0) := by
    split_ifs with hqx
    · exact Finset.card_insert_of_notMem hnot
    · simp
  rw [hins]
  by_cases hsx : idxFin τ s ≤ x
  · have hmem : idxFin τ s ∈ F := Finset.mem_filter.mpr ⟨idxFin_mem τ s, hsx⟩
    have := Finset.card_erase_add_one hmem
    dsimp [F] at this ⊢; simp only [hsx, ↓reduceIte]; omega
  · rw [Finset.erase_eq_of_notMem (show idxFin τ s ∉ F from fun h ↦ hsx (Finset.mem_filter.mp h).2)]
    dsimp [F]; simp [hsx]

/-- Replacing `idxFin τ s` with `q < idxFin τ s` decreases `τ` in Bruhat order. -/
theorem replaceIdx_bruhatLE_of_lt (τ : Set.powersetCard (Fin n) k) (s : Fin k) (q : Fin n)
    (hq : q ∉ (τ : Finset (Fin n))) (hlt : q < idxFin τ s) :
    bruhatLE (replaceIdx τ s q hq) τ := by
  rw [bruhatLE_iff_card_filter_le]; intro x
  have h := card_filter_le_replaceIdx τ s q hq x
  by_cases hsx : idxFin τ s ≤ x
  · simp only [hsx, le_trans hlt.le hsx, ↓reduceIte] at h; omega
  · simp only [hsx, ↓reduceIte] at h; omega

/-- Replacing `idxFin τ s` with `idxFin τ s < q` increases `τ` in Bruhat order. -/
theorem bruhatLE_replaceIdx_of_gt (τ : Set.powersetCard (Fin n) k) (s : Fin k) (q : Fin n)
    (hq : q ∉ (τ : Finset (Fin n))) (hgt : idxFin τ s < q) :
    bruhatLE τ (replaceIdx τ s q hq) := by
  rw [bruhatLE_iff_card_filter_le]; intro x
  have h := card_filter_le_replaceIdx τ s q hq x
  by_cases hqx : q ≤ x
  · simp only [le_trans hgt.le hqx, hqx, ↓reduceIte] at h; omega
  · simp only [hqx, ↓reduceIte] at h; omega

private theorem schubertDim_add_sum_val (I : Set.powersetCard (Fin n) k) :
    schubertDim I + ∑ j : Fin k, j.val = ∑ x ∈ (I : Finset (Fin n)), x.val := by
  rw [schubertDim_def, ← Finset.sum_add_distrib]
  simp_rw [boldSeq_add_val]
  rw [show (I : Finset (Fin n)) = Finset.univ.image (idxFin I) by
      ext x; simp [mem_iff_exists_idxFin],
    Finset.sum_image (fun _ _ _ _ h ↦ (idxFin_strictMono I).injective h)]

/-- Single-step Bruhat cover lemma: if `bruhatLE v w` and `v ≠ w`, incrementing some `idxFin v s`
by `1` yields `v' = replaceIdx v s q hq` in `[v, w]` with `schubertDim v' = schubertDim v + 1`. -/
theorem exists_bruhat_step {v w : Set.powersetCard (Fin n) k}
    (hvw : bruhatLE v w) (hne : v ≠ w) :
    ∃ (s : Fin k) (q : Fin n) (hq : q ∉ (v : Finset (Fin n))),
      q.val = (idxFin v s).val + 1 ∧ bruhatLE v (replaceIdx v s q hq) ∧
      bruhatLE (replaceIdx v s q hq) w ∧ schubertDim (replaceIdx v s q hq) = schubertDim v + 1 := by
  let S : Finset (Fin k) := Finset.univ.filter fun j ↦ idxFin v j < idxFin w j
  have hS : S.Nonempty := by_contra fun hemp ↦ hne <| ext_idxFin fun j ↦ le_antisymm (hvw j) <|
    by_contra fun hlt ↦ hemp ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩⟩
  let s : Fin k := S.max' hS
  have hs_lt : idxFin v s < idxFin w s := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  let q : Fin n := ⟨(idxFin v s).val + 1, lt_of_le_of_lt hs_lt (idxFin w s).isLt⟩
  have hq : q ∉ (v : Finset (Fin n)) := by
    rw [mem_iff_exists_idxFin]; rintro ⟨j, hj⟩
    have hjs : s < j := (idxFin_lt_idxFin_iff v s j).mp (hj ▸ Fin.lt_def.mpr (by simp [q]))
    have hjeq : idxFin v j = idxFin w j := le_antisymm (hvw j) <| by_contra fun hlt ↦
      absurd (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩))
        (not_le_of_gt hjs)
    have hwlt : idxFin w s < q := by rw [← hj, hjeq]; exact idxFin_strictMono w hjs
    have h1 : (idxFin v s).val < (idxFin w s).val := hs_lt
    have h2 : (idxFin w s).val < (idxFin v s).val + 1 := hwlt; omega
  refine ⟨s, q, hq, rfl, bruhatLE_replaceIdx_of_gt v s q hq (Fin.lt_def.mpr (by simp [q])), ?_, ?_⟩
  · rw [bruhatLE_iff_card_filter_le]; intro x
    have hcard := card_filter_le_replaceIdx v s q hq x
    have hvw_x := (bruhatLE_iff_card_filter_le v w).mp hvw x
    by_cases hcond : idxFin v s ≤ x ∧ ¬ q ≤ x
    · obtain rfl : x = idxFin v s := Fin.ext (by
        have h1 : (idxFin v s).val ≤ x.val := hcond.1
        have h2 : ¬ (idxFin v s).val + 1 ≤ x.val := hcond.2; omega)
      have hv_ge := (card_filter_le_iff_idxFin_le v s (idxFin v s)).mpr le_rfl
      have hw_lt : ¬ s.val + 1 ≤ ((w : Finset (Fin n)).filter (· ≤ idxFin v s)).card := fun h ↦
        not_lt_of_ge ((card_filter_le_iff_idxFin_le w s (idxFin v s)).mp h) hs_lt
      simp only [hcond.1, hcond.2, ↓reduceIte] at hcard; omega
    · by_cases hsx : idxFin v s ≤ x
      · have hqx : q ≤ x := by tauto
        simp only [hsx, hqx, ↓reduceIte] at hcard; omega
      · simp only [hsx, ↓reduceIte] at hcard; omega
  · have h1 := schubertDim_add_sum_val v; have h2 := schubertDim_add_sum_val (replaceIdx v s q hq)
    rw [coe_replaceIdx, Finset.sum_insert (fun h ↦ hq (Finset.mem_of_mem_erase h))] at h2
    have h3 := Finset.add_sum_erase (v : Finset (Fin n)) Fin.val (idxFin_mem v s)
    have hq_val : q.val = (idxFin v s).val + 1 := rfl
    omega

end YoungDiagramAndReplace

/-! ### Lakshmibai–Weyman hook components and tangent-pair dimension formula -/

section SingularLocusAndTangent

variable {k n : ℕ}

/-- A jump index `j : Fin k` in the Young diagram of `w`, marking a Lakshmibai–Weyman hook
removal in the singular locus of `X(w)`. -/
def IsSchubertJump (w : Set.powersetCard (Fin n) k) (j : Fin k) : Prop :=
  ∃ hj : 0 < j.val,
    0 < boldSeq w ⟨j.val - 1, by omega⟩ ∧ boldSeq w ⟨j.val - 1, by omega⟩ < boldSeq w j

theorem isSchubertJump_iff (w : Set.powersetCard (Fin n) k) (j : Fin k) :
    IsSchubertJump w j ↔
      ∃ hj : 0 < j.val,
        0 < boldSeq w ⟨j.val - 1, by omega⟩ ∧ boldSeq w ⟨j.val - 1, by omega⟩ < boldSeq w j :=
  Iff.rfl

/-- Decidability of `IsSchubertJump`. -/
noncomputable instance instDecidableIsSchubertJump (w : Set.powersetCard (Fin n) k) (j : Fin k) :
    Decidable (IsSchubertJump w j) :=
  if hj : 0 < j.val then
    decidable_of_iff
      (0 < boldSeq w ⟨j.val - 1, by omega⟩ ∧ boldSeq w ⟨j.val - 1, by omega⟩ < boldSeq w j)
      ⟨fun h ↦ (isSchubertJump_iff w j).mpr ⟨hj, h⟩, fun h ↦ ((isSchubertJump_iff w j).mp h).2⟩
  else isFalse fun h ↦ hj ((isSchubertJump_iff w j).mp h).1

private noncomputable def lwHookBold (w : Set.powersetCard (Fin n) k) (j : Fin k)
    (hj : IsSchubertJump w j) (t : Fin k) : ℕ :=
  if t ≤ j then min (boldSeq w t) (boldSeq w ⟨j.val - 1, by have := hj.1; omega⟩ - 1)
  else boldSeq w t

private theorem lwHookFn_strictMono (w : Set.powersetCard (Fin n) k) (j : Fin k)
    (hj : IsSchubertJump w j) :
    StrictMono (fun t : Fin k ↦
      (⟨lwHookBold w j hj t + t.val, by
        have hle : lwHookBold w j hj t ≤ boldSeq w t := by
          rw [lwHookBold]; split_ifs
          · exact min_le_left _ _
          · exact le_rfl
        have := boldSeq_add_val w t; have := (idxFin w t).isLt; omega⟩ : Fin n)) := fun a b hab ↦ by
  have hmono : lwHookBold w j hj a ≤ lwHookBold w j hj b := by
    rw [lwHookBold, lwHookBold]
    split_ifs with ha hb hb
    · exact min_le_min (boldSeq_mono w hab.le) le_rfl
    · exact (min_le_left _ _).trans (boldSeq_mono w hab.le)
    · exact absurd (hab.le.trans hb) ha
    · exact boldSeq_mono w hab.le
  exact Fin.lt_def.mpr (by dsimp; omega)

/-- Lakshmibai–Weyman hook-removal singular component of `X(w)` at jump index `j`. -/
noncomputable def lwHookComponent (w : Set.powersetCard (Fin n) k) (j : Fin k)
    (hj : IsSchubertJump w j) : Set.powersetCard (Fin n) k :=
  ofStrictMono (lwHookFn_strictMono w j hj)

/-- Young diagram row lengths of `lwHookComponent w j hj`. -/
theorem boldSeq_lwHookComponent (w : Set.powersetCard (Fin n) k) (j : Fin k)
    (hj : IsSchubertJump w j) (t : Fin k) :
    boldSeq (lwHookComponent w j hj) t =
      if t ≤ j then min (boldSeq w t) (boldSeq w ⟨j.val - 1, by have := hj.1; omega⟩ - 1)
      else boldSeq w t := by
  unfold lwHookComponent; rw [boldSeq_def, idxFin_ofStrictMono]; dsimp [lwHookBold]; omega

@[simp, grind =]
theorem idxFin_lwHookComponent_self (w : Set.powersetCard (Fin n) k) (j : Fin k)
    (hj : IsSchubertJump w j) :
    idxFin (lwHookComponent w j hj) j = idxFin w ⟨j.val - 1, by have := hj.1; omega⟩ := by
  obtain ⟨h0, hp_pos, hlt⟩ := hj
  apply Fin.ext; unfold lwHookComponent; rw [idxFin_ofStrictMono]
  have hadd := boldSeq_add_val w ⟨j.val - 1, by omega⟩
  dsimp [lwHookBold] at hadd ⊢; simp only [le_rfl, ↓reduceIte]; omega

/-- Every Lakshmibai–Weyman hook component lies strictly below `w` in Bruhat order. -/
theorem lwHookComponent_bruhatLE (w : Set.powersetCard (Fin n) k) (j : Fin k)
    (hj : IsSchubertJump w j) : bruhatLE (lwHookComponent w j hj) w := by
  rw [bruhatLE_iff_boldSeq]; intro t; rw [boldSeq_lwHookComponent]
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

/-- Every Lakshmibai–Weyman hook component is distinct from `w`. -/
theorem lwHookComponent_ne (w : Set.powersetCard (Fin n) k) (j : Fin k)
    (hj : IsSchubertJump w j) : lwHookComponent w j hj ≠ w := fun heq ↦ by
  have h := congrArg (fun u ↦ boldSeq u j) heq
  rw [boldSeq_lwHookComponent] at h; simp only [le_rfl, ↓reduceIte] at h
  obtain ⟨_, _, hlt⟩ := hj; omega

/-- Key Bruhat characterization of a Lakshmibai–Weyman hook component: for `τ ≤ w`,
`bruhatLE τ (lwHookComponent w j hj) ↔ idxFin τ j ≤ idxFin w (j - 1)`. -/
theorem bruhatLE_lwHookComponent_iff {τ w : Set.powersetCard (Fin n) k} (hτ : bruhatLE τ w)
    (j : Fin k) (hj : IsSchubertJump w j) :
    bruhatLE τ (lwHookComponent w j hj) ↔
      idxFin τ j ≤ idxFin w ⟨j.val - 1, by have := hj.1; omega⟩ := by
  refine ⟨fun h ↦ by simpa only [idxFin_lwHookComponent_self] using h j, fun hle t ↦ ?_⟩
  have hadd_w' := boldSeq_add_val (lwHookComponent w j hj) t
  have hadd_w := boldSeq_add_val w t
  have hadd_p := boldSeq_add_val w ⟨j.val - 1, by have := hj.1; omega⟩
  rw [boldSeq_lwHookComponent] at hadd_w'
  change (idxFin τ t).val ≤ (idxFin (lwHookComponent w j hj) t).val
  have hτt : (idxFin τ t).val ≤ (idxFin w t).val := hτ t
  split_ifs at hadd_w' with ht
  · have hgap := idxFin_val_add_sub_le τ ht
    have hτj : (idxFin τ j).val ≤ (idxFin w ⟨j.val - 1, by have := hj.1; omega⟩).val := hle
    obtain ⟨h0, hp_pos, _⟩ := hj; dsimp at hadd_p; omega
  · omega

/-- Finite set of Lakshmibai–Weyman singular-locus components of `X(w)`. -/
noncomputable def schubertSingSet (w : Set.powersetCard (Fin n) k) :
    Finset (Set.powersetCard (Fin n) k) :=
  (Finset.univ.filter (IsSchubertJump w)).attach.image fun j ↦
    lwHookComponent w j.1 (Finset.mem_filter.mp j.2).2

theorem schubertSingSet_def (w : Set.powersetCard (Fin n) k) :
    schubertSingSet w =
      (Finset.univ.filter (IsSchubertJump w)).attach.image fun j ↦
        lwHookComponent w j.1 (Finset.mem_filter.mp j.2).2 := by rw [schubertSingSet]

@[simp, grind =]
theorem mem_schubertSingSet_iff (w w' : Set.powersetCard (Fin n) k) :
    w' ∈ schubertSingSet w ↔
      ∃ (j : Fin k) (hj : IsSchubertJump w j), w' = lwHookComponent w j hj := by
  rw [schubertSingSet_def, Finset.mem_image]
  exact ⟨fun ⟨⟨j, hj⟩, _, h⟩ ↦ ⟨j, (Finset.mem_filter.mp hj).2, h.symm⟩,
    fun ⟨j, hj, h⟩ ↦ ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩,
      Finset.mem_attach _ _, h.symm⟩⟩

/-- Finite set of singular-locus components of `X^v`, obtained by dualizing `schubertSingSet`. -/
noncomputable def oppSchubertSingSet (v : Set.powersetCard (Fin n) k) :
    Finset (Set.powersetCard (Fin n) k) :=
  (schubertSingSet (dualIdx v)).image dualIdx

theorem oppSchubertSingSet_def (v : Set.powersetCard (Fin n) k) :
    oppSchubertSingSet v = (schubertSingSet (dualIdx v)).image dualIdx := by rw [oppSchubertSingSet]

@[simp, grind =]
theorem mem_oppSchubertSingSet_iff (v v' : Set.powersetCard (Fin n) k) :
    v' ∈ oppSchubertSingSet v ↔ dualIdx v' ∈ schubertSingSet (dualIdx v) := by
  rw [oppSchubertSingSet_def, Finset.mem_image]
  exact ⟨fun ⟨w', hw', h⟩ ↦ by simpa [← h] using hw', fun h ↦ ⟨dualIdx v', h, dualIdx_dualIdx v'⟩⟩

/-- For `τ ≤ w`, `τ` lies below a Lakshmibai–Weyman component of `w` iff some gap
`idxVal w (j - 1) + 2 ≤ idxVal w j` satisfies `idxFin τ j ≤ idxFin w (j - 1)`. -/
theorem exists_mem_schubertSingSet_bruhatLE_iff {τ w : Set.powersetCard (Fin n) k}
    (hτ : bruhatLE τ w) :
    (∃ w' ∈ schubertSingSet w, bruhatLE τ w') ↔
      ∃ (j : Fin k) (hj : 0 < j.val),
        idxVal w ⟨j.val - 1, by omega⟩ + 2 ≤ idxVal w j ∧
          idxFin τ j ≤ idxFin w ⟨j.val - 1, by omega⟩ := by
  constructor
  · rintro ⟨w', hw', hτw'⟩
    obtain ⟨j, hj, rfl⟩ := (mem_schubertSingSet_iff w w').mp hw'
    have hle := (bruhatLE_lwHookComponent_iff hτ j hj).mp hτw'
    obtain ⟨h0, _, hlt⟩ := hj
    have h1 := boldSeq_add_val w ⟨j.val - 1, by omega⟩; have h2 := boldSeq_add_val w j
    refine ⟨j, h0, ?_, hle⟩; rw [idxVal_def, idxVal_def]; dsimp at h1; omega
  · rintro ⟨j, h0, hgap, hle⟩
    have hp_pos : 0 < boldSeq w ⟨j.val - 1, by omega⟩ := by
      have := val_le_idxFin_val τ j
      have : (idxFin τ j).val ≤ (idxFin w ⟨j.val - 1, by omega⟩).val := hle
      rw [boldSeq_def]; dsimp; omega
    have hlt : boldSeq w ⟨j.val - 1, by omega⟩ < boldSeq w j := by
      have h1 := boldSeq_add_val w ⟨j.val - 1, by omega⟩; have h2 := boldSeq_add_val w j
      rw [idxVal_def, idxVal_def] at hgap; dsimp at h1 hgap; omega
    have hj : IsSchubertJump w j := ⟨h0, hp_pos, hlt⟩
    exact ⟨lwHookComponent w j hj, (mem_schubertSingSet_iff w _).mpr ⟨j, hj, rfl⟩,
      (bruhatLE_lwHookComponent_iff hτ j hj).mpr hle⟩

/-- Dual characterization for `oppSchubertSingSet`: for `v ≤ τ`, some component of `X^v` lies
below `τ` iff some gap `idxVal v (j - 1) + 2 ≤ idxVal v j` has `idxFin v j ≤ idxFin τ (j - 1)`. -/
theorem exists_mem_oppSchubertSingSet_bruhatLE_iff {v τ : Set.powersetCard (Fin n) k}
    (hv : bruhatLE v τ) :
    (∃ v' ∈ oppSchubertSingSet v, bruhatLE v' τ) ↔
      ∃ (j : Fin k) (hj : 0 < j.val),
        idxVal v ⟨j.val - 1, by omega⟩ + 2 ≤ idxVal v j ∧
          idxFin v j ≤ idxFin τ ⟨j.val - 1, by omega⟩ := by
  rw [show (∃ v' ∈ oppSchubertSingSet v, bruhatLE v' τ) ↔
      ∃ w' ∈ schubertSingSet (dualIdx v), bruhatLE (dualIdx τ) w' from
    ⟨fun ⟨v', hv', h⟩ ↦ ⟨dualIdx v', (mem_oppSchubertSingSet_iff v v').mp hv',
      (bruhatLE_dualIdx_iff v' τ).mpr h⟩,
     fun ⟨w', hw', h⟩ ↦ ⟨dualIdx w', by simpa using hw',
      by rwa [← bruhatLE_dualIdx_iff, dualIdx_dualIdx]⟩⟩,
    exists_mem_schubertSingSet_bruhatLE_iff ((bruhatLE_dualIdx_iff v τ).mpr hv)]
  constructor
  · rintro ⟨i, hi0, hgap, hle⟩
    let j : Fin k := ⟨k - i.val, by omega⟩
    have hri : i.rev = ⟨j.val - 1, by dsimp [j]; omega⟩ := Fin.ext (by simp [j, Fin.val_rev]; omega)
    have hrp : (⟨i.val - 1, by omega⟩ : Fin k).rev = j := Fin.ext (by simp [j, Fin.val_rev]; omega)
    rw [idxVal_dualIdx, idxVal_dualIdx, hri, hrp] at hgap
    rw [idxFin_dualIdx, idxFin_dualIdx, hri, hrp, Fin.rev_le_rev] at hle
    have := idxVal_le_n v ⟨j.val - 1, by dsimp [j]; omega⟩; have := idxVal_le_n v j
    exact ⟨j, by dsimp [j]; omega, by omega, hle⟩
  · rintro ⟨j, hj0, hgap, hle⟩
    let i : Fin k := ⟨k - j.val, by omega⟩
    have hri : i.rev = ⟨j.val - 1, by omega⟩ := Fin.ext (by simp [i, Fin.val_rev]; omega)
    have hrp : (⟨i.val - 1, by dsimp [i]; omega⟩ : Fin k).rev = j :=
      Fin.ext (by simp [i, Fin.val_rev]; omega)
    refine ⟨i, by dsimp [i]; omega, ?_, ?_⟩
    · rw [idxVal_dualIdx, idxVal_dualIdx, hri, hrp]
      have := idxVal_le_n v ⟨j.val - 1, by omega⟩; have := idxVal_le_n v j; omega
    · rw [idxFin_dualIdx, idxFin_dualIdx, hri, hrp, Fin.rev_le_rev]; exact hle

/-- Maximum reach `maxReach τ w s : Fin k`: the largest `m ≥ s` such that
`idxFin τ (j + 1) ≤ idxFin w j` for all `s ≤ j < m`. -/
noncomputable def maxReach (τ w : Set.powersetCard (Fin n) k) (s : Fin k) : Fin k :=
  (Finset.univ.filter fun m : Fin k ↦
    s ≤ m ∧ ∀ j : Fin k, s ≤ j → (hjm : j < m) →
      idxFin τ ⟨j.val + 1, lt_of_le_of_lt hjm m.isLt⟩ ≤ idxFin w j).max'
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, fun _ hj hlt ↦
      absurd (lt_of_le_of_lt hj hlt) (lt_irrefl _)⟩⟩

theorem maxReach_def (τ w : Set.powersetCard (Fin n) k) (s : Fin k) :
    maxReach τ w s =
      (Finset.univ.filter fun m : Fin k ↦
        s ≤ m ∧ ∀ j : Fin k, s ≤ j → (hjm : j < m) →
          idxFin τ ⟨j.val + 1, lt_of_le_of_lt hjm m.isLt⟩ ≤ idxFin w j).max'
        ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, fun _ hj hlt ↦
          absurd (lt_of_le_of_lt hj hlt) (lt_irrefl _)⟩⟩ := by rw [maxReach]

private theorem maxReach_mem_filter (τ w : Set.powersetCard (Fin n) k) (s : Fin k) :
    maxReach τ w s ∈ Finset.univ.filter fun m : Fin k ↦
      s ≤ m ∧ ∀ j : Fin k, s ≤ j → (hjm : j < m) →
        idxFin τ ⟨j.val + 1, lt_of_le_of_lt hjm m.isLt⟩ ≤ idxFin w j := by
  rw [maxReach_def]; exact Finset.max'_mem _ _

/-- `maxReach τ w s` is at least `s`. -/
theorem le_maxReach (τ w : Set.powersetCard (Fin n) k) (s : Fin k) : s ≤ maxReach τ w s :=
  (Finset.mem_filter.mp (maxReach_mem_filter τ w s)).2.1

/-- Defining step property of `maxReach τ w s`. -/
theorem maxReach_spec (τ w : Set.powersetCard (Fin n) k) (s j : Fin k)
    (hsj : s ≤ j) (hjm : j < maxReach τ w s) :
    idxFin τ ⟨j.val + 1, lt_of_le_of_lt hjm (maxReach τ w s).isLt⟩ ≤ idxFin w j :=
  (Finset.mem_filter.mp (maxReach_mem_filter τ w s)).2.2 j hsj hjm

/-- Maximality of `maxReach τ w s`. -/
theorem le_maxReach_of_forall (τ w : Set.powersetCard (Fin n) k) (s m : Fin k) (hsm : s ≤ m)
    (h : ∀ j : Fin k, s ≤ j → (hjm : j < m) →
      idxFin τ ⟨j.val + 1, lt_of_le_of_lt hjm m.isLt⟩ ≤ idxFin w j) :
    m ≤ maxReach τ w s := by
  rw [maxReach_def]; exact Finset.le_max' _ m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsm, h⟩)

private theorem card_filter_le_idxFin_maxReach {τ w : Set.powersetCard (Fin n) k}
    (hτw : bruhatLE τ w) (s : Fin k) :
    ((τ : Finset (Fin n)).filter (· ≤ idxFin w (maxReach τ w s))).card =
      (maxReach τ w s).val + 1 := by
  set m := maxReach τ w s
  rw [show (τ : Finset (Fin n)).filter (· ≤ idxFin w m) = (Finset.Iic m).image (idxFin τ) by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iic, mem_iff_exists_idxFin]
    refine ⟨fun ⟨⟨j, hj⟩, hjx⟩ ↦ hj ▸ ⟨j, by_contra fun hlt ↦ ?_, rfl⟩,
      fun ⟨j, hjm, hj⟩ ↦ hj ▸ ⟨⟨j, rfl⟩, le_trans (hτw j) ((idxFin_le_idxFin_iff w j m).mpr hjm)⟩⟩
    push Not at hlt
    have hsucc : m.val + 1 < k := lt_of_le_of_lt hlt j.isLt
    have hm'_le : (⟨m.val + 1, hsucc⟩ : Fin k) ≤ m := le_maxReach_of_forall τ w s _
      (le_trans (le_maxReach τ w s) (Fin.le_def.mpr (Nat.le_succ m.val))) fun i hsi him' ↦ by
        by_cases him : i < m
        · exact maxReach_spec τ w s i hsi him
        · obtain rfl : i = m := Fin.ext (by
            have h1 : i.val < m.val + 1 := him'; have h2 : ¬ i.val < m.val := him; omega)
          exact le_trans ((idxFin_le_idxFin_iff τ _ _).mpr (Fin.le_def.mpr hlt)) (hj ▸ hjx)
    have : m.val + 1 ≤ m.val := hm'_le; omega,
    Finset.card_image_of_injective _ (idxFin_strictMono τ).injective, Fin.card_Iic]

/-- Exact criterion for a single-entry replacement of `τ ≤ w` to remain `≤ w`. -/
theorem bruhatLE_replaceIdx_iff_le_maxReach {τ w : Set.powersetCard (Fin n) k}
    (hτw : bruhatLE τ w) (s : Fin k) (q : Fin n) (hq : q ∉ (τ : Finset (Fin n))) :
    bruhatLE (replaceIdx τ s q hq) w ↔ q ≤ idxFin w (maxReach τ w s) := by
  set m := maxReach τ w s; rw [bruhatLE_iff_card_filter_le]
  refine ⟨fun h ↦ by_contra fun hlt ↦ ?_, fun hqm x ↦ ?_⟩
  · push Not at hlt; set x := idxFin w m
    have hcard := card_filter_le_replaceIdx τ s q hq x
    have hsx : idxFin τ s ≤ x :=
      le_trans (hτw s) ((idxFin_le_idxFin_iff w s m).mpr (le_maxReach τ w s))
    have hτx : ((τ : Finset (Fin n)).filter (· ≤ x)).card = m.val + 1 :=
      card_filter_le_idxFin_maxReach hτw s
    have hwx := (card_filter_le_iff_idxFin_le w m x).mpr le_rfl
    have hrep := h x; simp only [hsx, not_le_of_gt hlt, ↓reduceIte] at hcard; omega
  · have hcard := card_filter_le_replaceIdx τ s q hq x
    have hτw_x := (bruhatLE_iff_card_filter_le τ w).mp hτw x
    by_cases hcond : idxFin τ s ≤ x ∧ ¬ q ≤ x
    · rcases hcond with ⟨hsx, hnotqx⟩; simp only [hsx, hnotqx, ↓reduceIte] at hcard
      set c := ((w : Finset (Fin n)).filter (· ≤ x)).card
      rcases Nat.eq_zero_or_pos c with hc | hc
      · have : 0 < ((τ : Finset (Fin n)).filter (· ≤ x)).card :=
          Finset.card_pos.mpr ⟨idxFin τ s, Finset.mem_filter.mpr ⟨idxFin_mem τ s, hsx⟩⟩
        omega
      · have hck : c ≤ k := (Finset.card_filter_le _ _).trans_eq (Set.powersetCard.card_eq w)
        let j : Fin k := ⟨c - 1, by omega⟩
        have hjw : idxFin w j ≤ x := (card_filter_le_iff_idxFin_le w j x).mp (by dsimp [j]; omega)
        have hjm : j < m := (idxFin_lt_idxFin_iff w j m).mp
          (lt_of_lt_of_le (lt_of_le_of_lt hjw (lt_of_not_ge hnotqx)) hqm)
        have hj1 : j.val + 1 < k := lt_of_le_of_lt hjm m.isLt
        have hstep : idxFin τ ⟨j.val + 1, hj1⟩ ≤ x := by
          by_cases hjs : j < s
          · exact le_trans ((idxFin_le_idxFin_iff τ _ _).mpr (Fin.le_def.mpr hjs)) hsx
          · exact le_trans (maxReach_spec τ w s j (not_lt.mp hjs) hjm) hjw
        have hge := (card_filter_le_iff_idxFin_le τ ⟨j.val + 1, hj1⟩ x).mpr hstep
        dsimp [j] at hge; omega
    · by_cases hsx : idxFin τ s ≤ x
      · have hqx : q ≤ x := by tauto
        simp only [hsx, hqx, ↓reduceIte] at hcard; omega
      · simp only [hsx, ↓reduceIte] at hcard; omega

/-- Tangent-space coordinate pairs `(s, q)` at the `T`-fixed point `e_τ` of `X(w)`. -/
noncomputable def schubertTangentPairs (τ w : Set.powersetCard (Fin n) k) :
    Finset (Fin k × {q : Fin n // q ∉ (τ : Finset (Fin n))}) :=
  Finset.univ.filter fun p ↦ bruhatLE (replaceIdx τ p.1 p.2.1 p.2.2) w

theorem schubertTangentPairs_def (τ w : Set.powersetCard (Fin n) k) :
    schubertTangentPairs τ w =
      Finset.univ.filter fun p ↦ bruhatLE (replaceIdx τ p.1 p.2.1 p.2.2) w := by
  rw [schubertTangentPairs]

@[simp, grind =]
theorem mem_schubertTangentPairs_iff (τ w : Set.powersetCard (Fin n) k)
    (p : Fin k × {q : Fin n // q ∉ (τ : Finset (Fin n))}) :
    p ∈ schubertTangentPairs τ w ↔ bruhatLE (replaceIdx τ p.1 p.2.1 p.2.2) w := by
  simp [schubertTangentPairs_def]

/-- Exact tangent-pair dimension formula at `e_τ ∈ X(w)`. -/
theorem card_schubertTangentPairs_eq_sum_boldSeq_maxReach {τ w : Set.powersetCard (Fin n) k}
    (hτw : bruhatLE τ w) :
    (schubertTangentPairs τ w).card = ∑ s : Fin k, boldSeq w (maxReach τ w s) := by
  rw [schubertTangentPairs_def, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  set m := maxReach τ w s; set x := idxFin w m
  rw [← Finset.card_filter,
    show (Finset.univ.filter fun q : {q : Fin n // q ∉ (τ : Finset (Fin n))} ↦
        bruhatLE (replaceIdx τ s q.1 q.2) w).card =
      ((Finset.Iic x).filter (· ∉ (τ : Finset (Fin n)))).card by
      rw [show (Finset.Iic x).filter (· ∉ (τ : Finset (Fin n))) =
        (Finset.univ.filter fun q : {q : Fin n // q ∉ (τ : Finset (Fin n))} ↦
          bruhatLE (replaceIdx τ s q.1 q.2) w).image Subtype.val by
        ext y; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_image, Finset.mem_univ,
          true_and, Subtype.exists, bruhatLE_replaceIdx_iff_le_maxReach hτw s]
        exact ⟨fun ⟨hyx, hyτ⟩ ↦ ⟨y, hyτ, hyx, rfl⟩, fun ⟨_, hyτ, hyx, e⟩ ↦ e ▸ ⟨hyx, hyτ⟩⟩,
        Finset.card_image_of_injective _ Subtype.val_injective]]
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.Iic x)
    (p := fun y : Fin n ↦ y ∈ (τ : Finset (Fin n)))
  have hmem : ((Finset.Iic x).filter (· ∈ (τ : Finset (Fin n)))).card = m.val + 1 := by
    rw [show (Finset.Iic x).filter (· ∈ (τ : Finset (Fin n))) =
        (τ : Finset (Fin n)).filter (· ≤ x) by ext y; simp [and_comm]]
    exact card_filter_le_idxFin_maxReach hτw s
  rw [Fin.card_Iic] at hsplit; rw [boldSeq_def]; omega

/-- Lower bound `schubertDim w ≤ (schubertTangentPairs τ w).card` for `τ ≤ w`. -/
theorem schubertDim_le_card_schubertTangentPairs {τ w : Set.powersetCard (Fin n) k}
    (hτw : bruhatLE τ w) : schubertDim w ≤ (schubertTangentPairs τ w).card := by
  rw [card_schubertTangentPairs_eq_sum_boldSeq_maxReach hτw, schubertDim_def]
  exact Finset.sum_le_sum fun s _ ↦ boldSeq_mono w (le_maxReach τ w s)

private theorem exists_step_lt_of_boldSeq_lt (w : Set.powersetCard (Fin n) k) {s m : Fin k}
    (hsm : s ≤ m) (hlt : boldSeq w s < boldSeq w m) :
    ∃ (j : Fin k) (h0 : 0 < j.val), s < j ∧ j ≤ m ∧
      boldSeq w ⟨j.val - 1, by omega⟩ < boldSeq w j := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hsm)
  induction d generalizing m with
  | zero => obtain rfl : m = s := Fin.ext (by omega); exact absurd hlt (lt_irrefl _)
  | succ d ih =>
    let m' : Fin k := ⟨m.val - 1, by omega⟩
    by_cases hstep : boldSeq w m' < boldSeq w m
    · exact ⟨m, by omega, Fin.lt_def.mpr (by omega), le_rfl, hstep⟩
    · obtain ⟨j, h0, hsj, hjm', hjlt⟩ := ih (m := m') (Fin.le_def.mpr (by dsimp [m']; omega))
        (by omega) (by dsimp [m']; omega)
      exact ⟨j, h0, hsj, le_trans hjm' (Fin.le_def.mpr (by dsimp [m']; omega)), hjlt⟩

/-- Smoothness criterion at `e_τ ∈ X(w)`: the tangent-pair count equals `schubertDim w` iff `τ`
lies below no Lakshmibai–Weyman singular component of `w`. -/
theorem card_schubertTangentPairs_eq_schubertDim_iff {τ w : Set.powersetCard (Fin n) k}
    (hτw : bruhatLE τ w) :
    (schubertTangentPairs τ w).card = schubertDim w ↔
      ∀ w' ∈ schubertSingSet w, ¬ bruhatLE τ w' := by
  rw [card_schubertTangentPairs_eq_sum_boldSeq_maxReach hτw, schubertDim_def,
    show (∑ s : Fin k, boldSeq w (maxReach τ w s) = ∑ s : Fin k, boldSeq w s) ↔
        ∀ s : Fin k, boldSeq w (maxReach τ w s) = boldSeq w s from
      ⟨fun h s ↦ ((Finset.sum_eq_sum_iff_of_le fun s _ ↦
          boldSeq_mono w (le_maxReach τ w s)).mp h.symm s (Finset.mem_univ s)).symm,
       fun h ↦ Finset.sum_congr rfl fun s _ ↦ h s⟩]
  constructor
  · intro hall w' hw' hτw'
    obtain ⟨j, hj, rfl⟩ := (mem_schubertSingSet_iff w w').mp hw'
    have hτj := (bruhatLE_lwHookComponent_iff hτw j hj).mp hτw'
    obtain ⟨h0, _, hlt⟩ := hj; let s : Fin k := ⟨j.val - 1, by omega⟩
    have hs : s.val = j.val - 1 := rfl
    have hj_le_m : j ≤ maxReach τ w s :=
      le_maxReach_of_forall τ w s j (Fin.le_def.mpr (by omega)) fun i hsi hij ↦ by
        obtain rfl : i = s := Fin.ext (by
          have h1 : s.val ≤ i.val := hsi; have h2 : i.val < j.val := hij; omega)
        convert hτj using 2; ext; dsimp [s]; omega
    exact absurd (lt_of_lt_of_le hlt (boldSeq_mono w hj_le_m)) (by rw [hall s]; exact lt_irrefl _)
  · intro hno s
    refine le_antisymm (by_contra fun hgt ↦ ?_) (boldSeq_mono w (le_maxReach τ w s))
    obtain ⟨j, h0, hsj, hjm, hjlt⟩ :=
      exists_step_lt_of_boldSeq_lt w (le_maxReach τ w s) (not_le.mp hgt)
    let jPrev : Fin k := ⟨j.val - 1, by omega⟩
    have hjp : jPrev.val = j.val - 1 := rfl
    have hjpm : jPrev < maxReach τ w s := lt_of_lt_of_le (Fin.lt_def.mpr (by omega)) hjm
    have hτj : idxFin τ j ≤ idxFin w jPrev := by
      have hspec :=
        maxReach_spec τ w s jPrev (Fin.le_def.mpr (by have : s.val < j.val := hsj; omega)) hjpm
      convert hspec using 2; ext; dsimp [jPrev]; omega
    have hp_pos : 0 < boldSeq w jPrev := by
      have := val_le_idxFin_val τ j; have : (idxFin τ j).val ≤ (idxFin w jPrev).val := hτj
      rw [boldSeq_def]; omega
    have hj_jump : IsSchubertJump w j := ⟨h0, hp_pos, hjlt⟩
    exact hno (lwHookComponent w j hj_jump)
      ((mem_schubertSingSet_iff w _).mpr ⟨j, hj_jump, rfl⟩)
      ((bruhatLE_lwHookComponent_iff hτw j hj_jump).mpr hτj)

end SingularLocusAndTangent

/-! ### Minimal semistable indices `w_{k,n}` and `v_{k,n}` -/

section MinimalSemistable

/-- The ceiling sequence `aSeq k n i = (i * n + k - 1) / k`. -/
def aSeq (k n i : ℕ) : ℕ := (i * n + k - 1) / k

theorem aSeq_def (k n i : ℕ) : aSeq k n i = (i * n + k - 1) / k := by rw [aSeq]

/-- Ceiling characterization: for `0 < k`, `aSeq k n i ≤ x ↔ i * n ≤ x * k`. -/
theorem aSeq_le_iff {k n i x : ℕ} (hk : 0 < k) : aSeq k n i ≤ x ↔ i * n ≤ x * k := by
  rw [aSeq_def, Nat.div_le_iff_le_mul_add_pred hk, Nat.mul_comm k x]; omega

/-- For `1 ≤ k < n`, `aSeq k n` is strictly increasing. -/
theorem aSeq_strictMono {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) : StrictMono (aSeq k n) :=
  fun i j hij ↦ lt_of_not_ge fun hle ↦ by
    have := (aSeq_le_iff (by omega)).mp hle
    have : aSeq k n i * k ≤ i * n + k - 1 := by rw [aSeq_def]; exact Nat.div_mul_le_self _ _
    have := (Nat.succ_mul i n).symm.trans_le (Nat.mul_le_mul_right n hij); omega

/-- Lower bound `2 ≤ aSeq k n 1` for `1 ≤ k < n`. -/
theorem two_le_aSeq_one {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) : 2 ≤ aSeq k n 1 := by
  rw [aSeq_def, one_mul]; exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)

@[simp, grind =]
theorem aSeq_self {k n : ℕ} (hk : 1 ≤ k) : aSeq k n k = n := by
  refine le_antisymm ((aSeq_le_iff (by omega)).mpr (by rw [Nat.mul_comm])) (by_contra fun hlt ↦ ?_)
  have := (aSeq_le_iff (by omega)).mp (show aSeq k n k ≤ n - 1 by omega)
  have : (n - 1) * k + k = k * n := by
    rw [Nat.mul_comm k n, ← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
  omega

private theorem aSeq_eq_div_add_one {k n i : ℕ} (hcop : Nat.Coprime k n) (hi1 : 1 ≤ i)
    (hik : i < k) : aSeq k n i = i * n / k + 1 := by
  have hk : 0 < k := by omega
  have hrem_pos : 0 < i * n % k := Nat.pos_of_ne_zero fun h ↦
    not_le_of_gt hik <| Nat.le_of_dvd (by omega) <|
      hcop.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h)
  have hrem_lt : i * n % k < k := Nat.mod_lt _ hk
  have hdm := Nat.div_add_mod (i * n) k
  rw [aSeq_def, show i * n + k - 1 = k * (i * n / k + 1) + (i * n % k - 1) by
    rw [Nat.mul_add, mul_one]; omega,
    Nat.mul_add_div hk, Nat.div_eq_of_lt (a := i * n % k - 1) (by omega), add_zero]

/-- Coprime duality symmetry `n + 1 - aSeq k n (k - i) = aSeq k n i` for `1 ≤ i < k`. -/
theorem aSeq_dual {k n i : ℕ} (hcop : Nat.Coprime k n) (hi1 : 1 ≤ i) (hik : i < k) :
    n + 1 - aSeq k n (k - i) = aSeq k n i := by
  have hk : 0 < k := by omega
  have hrem_pos : 0 < i * n % k := Nat.pos_of_ne_zero fun h ↦
    not_le_of_gt hik <| Nat.le_of_dvd (by omega) <|
      hcop.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h)
  have hrem_lt : i * n % k < k := Nat.mod_lt _ hk
  have hdm := Nat.div_add_mod (i * n) k
  have hn_pos : 0 < n := by_contra fun h0 ↦ by
    have hn : n = 0 := by omega
    rw [hn, Nat.coprime_zero_right] at hcop; omega
  have hq_lt : i * n / k < n := by
    rw [Nat.div_lt_iff_lt_mul hk, Nat.mul_comm n k]; exact Nat.mul_lt_mul_of_pos_right hik hn_pos
  have hcomp : (k - i) * n = k * (n - 1 - i * n / k) + (k - i * n % k) := by
    have h1 : (k - i) * n + i * n = k * n := by rw [← Nat.add_mul, Nat.sub_add_cancel hik.le]
    have h2 : k * (n - 1 - i * n / k) + k + k * (i * n / k) = k * n := by
      rw [show k * (n - 1 - i * n / k) + k + k * (i * n / k) =
          k * (n - 1 - i * n / k + 1 + i * n / k) by rw [Nat.mul_add, Nat.mul_add, mul_one],
        show n - 1 - i * n / k + 1 + i * n / k = n by omega]
    omega
  rw [aSeq_eq_div_add_one hcop hi1 hik, aSeq_eq_div_add_one hcop (by omega) (by omega), hcomp,
    Nat.mul_add_div hk, Nat.div_eq_of_lt (a := k - i * n % k) (by omega), add_zero]
  generalize i * n / k = q at hq_lt ⊢; omega

/-- Minimal semistable upper index `w_{k,n} = (a_1, ..., a_k)` in `Set.powersetCard (Fin n) k`. -/
noncomputable def minSemistableUpper (k n : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    Set.powersetCard (Fin n) k :=
  ofStrictMono (show StrictMono (fun j : Fin k ↦
      (⟨aSeq k n (j.val + 1) - 1, by
        have := (two_le_aSeq_one hk hkn).trans
          ((aSeq_strictMono hk hkn).monotone (show 1 ≤ j.val + 1 by omega))
        have := ((aSeq_strictMono hk hkn).monotone (show j.val + 1 ≤ k by omega)).trans_eq
          (aSeq_self hk)
        omega⟩ : Fin n))
    from fun a b hab ↦ by
      have := aSeq_strictMono hk hkn (Nat.add_lt_add_right hab 1)
      have := (two_le_aSeq_one hk hkn).trans
        ((aSeq_strictMono hk hkn).monotone (show 1 ≤ a.val + 1 by omega))
      exact Fin.lt_def.mpr (by dsimp; omega))

@[simp, grind =]
theorem idxVal_minSemistableUpper (k n : ℕ) (hk : 1 ≤ k) (hkn : k < n) (j : Fin k) :
    idxVal (minSemistableUpper k n hk hkn) j = aSeq k n (j.val + 1) := by
  rw [minSemistableUpper, idxVal_ofStrictMono]
  have := (two_le_aSeq_one hk hkn).trans
    ((aSeq_strictMono hk hkn).monotone (show 1 ≤ j.val + 1 by omega))
  dsimp; omega

/-- Minimal semistable lower index `v_{k,n} = (1, a_1, ..., a_{k-1})` in
`Set.powersetCard (Fin n) k`. -/
noncomputable def minSemistableLower (k n : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    Set.powersetCard (Fin n) k :=
  ofStrictMono (show StrictMono (fun j : Fin k ↦
      (if h0 : j.val = 0 then ⟨0, by omega⟩
       else ⟨aSeq k n j.val - 1, by
        have := (two_le_aSeq_one hk hkn).trans ((aSeq_strictMono hk hkn).monotone (by omega))
        have := (aSeq_strictMono hk hkn j.isLt).trans_eq (aSeq_self hk); omega⟩ : Fin n))
    from fun a b hab ↦ by
      have hmono := aSeq_strictMono hk hkn; have htwo := two_le_aSeq_one hk hkn
      have hb : b.val ≠ 0 := by have : a.val < b.val := hab; omega
      by_cases ha : a.val = 0
      · have := htwo.trans (hmono.monotone (show 1 ≤ b.val by omega))
        simp only [ha, hb, ↓reduceDIte]; exact Fin.lt_def.mpr (by dsimp; omega)
      · have := htwo.trans (hmono.monotone (show 1 ≤ a.val by omega))
        have := hmono hab; simp only [ha, hb, ↓reduceDIte]; exact Fin.lt_def.mpr (by dsimp; omega))

@[simp, grind =]
theorem idxVal_minSemistableLower (k n : ℕ) (hk : 1 ≤ k) (hkn : k < n) (j : Fin k) :
    idxVal (minSemistableLower k n hk hkn) j = if j.val = 0 then 1 else aSeq k n j.val := by
  rw [minSemistableLower, idxVal_ofStrictMono]
  split_ifs with h0
  · rfl
  · have := (two_le_aSeq_one hk hkn).trans
      ((aSeq_strictMono hk hkn).monotone (show 1 ≤ j.val by omega))
    dsimp; omega

/-- Longest-element duality sends `v_{k,n}` to `w_{k,n}` when `Nat.Coprime k n`. -/
@[grind =]
theorem dualIdx_minSemistableLower (k n : ℕ) (hk : 1 ≤ k) (hkn : k < n) (hcop : Nat.Coprime k n) :
    dualIdx (minSemistableLower k n hk hkn) = minSemistableUpper k n hk hkn := by
  refine ext_idxVal fun j ↦ ?_
  rw [idxVal_dualIdx, idxVal_minSemistableLower, idxVal_minSemistableUpper, Fin.val_rev]
  split_ifs with h0
  · rw [show j.val + 1 = k by omega, aSeq_self hk]; omega
  · exact aSeq_dual hcop (by omega) (by omega)

/-- Longest-element duality sends `w_{k,n}` to `v_{k,n}` when `Nat.Coprime k n`. -/
@[grind =]
theorem dualIdx_minSemistableUpper (k n : ℕ) (hk : 1 ≤ k) (hkn : k < n) (hcop : Nat.Coprime k n) :
    dualIdx (minSemistableUpper k n hk hkn) = minSemistableLower k n hk hkn := by
  rw [← dualIdx_minSemistableLower k n hk hkn hcop, dualIdx_dualIdx]

/-- The minimal semistable pair satisfies `bruhatLE v_{k,n} w_{k,n}`. -/
theorem bruhatLE_minSemistableLower_upper (k n : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    bruhatLE (minSemistableLower k n hk hkn) (minSemistableUpper k n hk hkn) := by
  rw [bruhatLE_iff_idxVal]; intro j; rw [idxVal_minSemistableLower, idxVal_minSemistableUpper]
  split_ifs with h0
  · simp only [h0, zero_add]; exact le_trans (by omega) (two_le_aSeq_one hk hkn)
  · exact (aSeq_strictMono hk hkn (Nat.lt_succ_self j.val)).le

end MinimalSemistable

/-! ### Combinatorial smoothness equivalences and counterexamples to unedited `(3)` -/

section SmoothnessEquivalences

/-- Combinatorial smoothness condition on `w` for the torus quotient of `X(w)`. -/
def schubertSmoothCombCond (k n : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    (w : Set.powersetCard (Fin n) k) : Prop :=
  ∀ (j : Fin k) (hj : 0 < j.val),
    idxVal w ⟨j.val - 1, by omega⟩ + 2 ≤ idxVal w j →
      idxVal w ⟨j.val - 1, by omega⟩ + 1 ≤ idxVal (minSemistableUpper k n hk hkn) j

theorem schubertSmoothCombCond_def (k n : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    (w : Set.powersetCard (Fin n) k) :
    schubertSmoothCombCond k n hk hkn w ↔
      ∀ (j : Fin k) (hj : 0 < j.val),
        idxVal w ⟨j.val - 1, by omega⟩ + 2 ≤ idxVal w j →
          idxVal w ⟨j.val - 1, by omega⟩ + 1 ≤ aSeq k n (j.val + 1) := by
  simp only [schubertSmoothCombCond, idxVal_minSemistableUpper]

/-- Sharp combinatorial smoothness condition on `v` for the torus quotient of `X^v`. -/
def oppSchubertSmoothCombCond (k n : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    (v : Set.powersetCard (Fin n) k) : Prop :=
  ∀ (j : Fin k) (hj : 0 < j.val),
    idxVal v ⟨j.val - 1, by omega⟩ + 2 ≤ idxVal v j →
      idxVal (minSemistableLower k n hk hkn) ⟨j.val - 1, by omega⟩ + 1 ≤ idxVal v j

theorem oppSchubertSmoothCombCond_def (k n : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    (v : Set.powersetCard (Fin n) k) :
    oppSchubertSmoothCombCond k n hk hkn v ↔
      ∀ (j : Fin k) (hj : 0 < j.val),
        idxVal v ⟨j.val - 1, by omega⟩ + 2 ≤ idxVal v j →
          idxVal (minSemistableLower k n hk hkn) ⟨j.val - 1, by omega⟩ + 1 ≤ idxVal v j := Iff.rfl

/-- Combinatorial equivalence `(2) ↔ (3)` for Schubert varieties `X(w)` with `w_{k,n} ≤ w`. -/
theorem forall_not_bruhatLE_schubertSingSet_iff {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    {w : Set.powersetCard (Fin n) k} (hw : bruhatLE (minSemistableUpper k n hk hkn) w) :
    (∀ w' ∈ schubertSingSet w, ¬ bruhatLE (minSemistableUpper k n hk hkn) w') ↔
      schubertSmoothCombCond k n hk hkn w := by
  rw [show (∀ w' ∈ schubertSingSet w, ¬ bruhatLE (minSemistableUpper k n hk hkn) w') ↔
      ¬ ∃ w' ∈ schubertSingSet w, bruhatLE (minSemistableUpper k n hk hkn) w' by push Not; rfl,
    exists_mem_schubertSingSet_bruhatLE_iff hw, schubertSmoothCombCond]
  push Not
  refine forall_congr' fun j ↦ forall_congr' fun hj ↦ imp_congr_right fun _ ↦ ?_
  rw [idxVal_def, idxVal_def]
  change (idxFin w ⟨j.val - 1, by omega⟩).val < (idxFin (minSemistableUpper k n hk hkn) j).val ↔ _
  omega

/-- Combinatorial equivalence `(2) ↔ (3)` for opposite Schubert varieties `X^v` with
`v ≤ v_{k,n}`. -/
theorem forall_not_bruhatLE_oppSchubertSingSet_iff {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    {v : Set.powersetCard (Fin n) k} (hv : bruhatLE v (minSemistableLower k n hk hkn)) :
    (∀ v' ∈ oppSchubertSingSet v, ¬ bruhatLE v' (minSemistableLower k n hk hkn)) ↔
      oppSchubertSmoothCombCond k n hk hkn v := by
  rw [show (∀ v' ∈ oppSchubertSingSet v, ¬ bruhatLE v' (minSemistableLower k n hk hkn)) ↔
      ¬ ∃ v' ∈ oppSchubertSingSet v, bruhatLE v' (minSemistableLower k n hk hkn) by push Not; rfl,
    exists_mem_oppSchubertSingSet_bruhatLE_iff hv, oppSchubertSmoothCombCond]
  push Not
  refine forall_congr' fun j ↦ forall_congr' fun hj ↦ imp_congr_right fun _ ↦ ?_
  rw [idxVal_def, idxVal_def]
  change (idxFin (minSemistableLower k n hk hkn) ⟨j.val - 1, by omega⟩).val < (idxFin v j).val ↔ _
  omega

/-- The literal unedited opposite-Schubert condition `a_{j-1} ≤ c_j + 1` whenever
`c_j ≥ c_{j-1} + 2` from the source paper. -/
def paperUneditedOppCond (k n : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    (v : Set.powersetCard (Fin n) k) : Prop :=
  ∀ (j : Fin k) (hj : 0 < j.val),
    idxVal v ⟨j.val - 1, by omega⟩ + 2 ≤ idxVal v j →
      idxVal (minSemistableLower k n hk hkn) j ≤ idxVal v j + 1

theorem paperUneditedOppCond_def (k n : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    (v : Set.powersetCard (Fin n) k) :
    paperUneditedOppCond k n hk hkn v ↔
      ∀ (j : Fin k) (hj : 0 < j.val),
        idxVal v ⟨j.val - 1, by omega⟩ + 2 ≤ idxVal v j →
          idxVal (minSemistableLower k n hk hkn) j ≤ idxVal v j + 1 := Iff.rfl

/-- Counterexample in `Gr(3, 8)` (`v = (1, 2, 4)`): `v ≤ v_{3,8}` and `(2)` holds, yet
`paperUneditedOppCond` fails. -/
theorem counterexample_paperUneditedOppCond_k3_n8 :
    ∃ (hk : 1 ≤ 3) (hkn : 3 < 8) (v : Set.powersetCard (Fin 8) 3),
      Nat.Coprime 3 8 ∧ bruhatLE v (minSemistableLower 3 8 hk hkn) ∧
      (∀ v' ∈ oppSchubertSingSet v, ¬ bruhatLE v' (minSemistableLower 3 8 hk hkn)) ∧
      oppSchubertSmoothCombCond 3 8 hk hkn v ∧ ¬ paperUneditedOppCond 3 8 hk hkn v := by
  let f : Fin 3 → Fin 8 := ![0, 1, 3]
  let v : Set.powersetCard (Fin 8) 3 := ofStrictMono (show StrictMono f by decide)
  have hk : 1 ≤ 3 := by omega
  have hkn : 3 < 8 := by omega
  have hv : bruhatLE v (minSemistableLower 3 8 hk hkn) :=
    (bruhatLE_iff_idxVal _ _).mpr fun j ↦ by fin_cases j <;> simp [v, f, aSeq]
  have hcomb : oppSchubertSmoothCombCond 3 8 hk hkn v := fun j hj hgap ↦ by
    fin_cases j <;> simp [v, f, aSeq] at hj hgap ⊢
  refine ⟨hk, hkn, v, by decide, hv,
    (forall_not_bruhatLE_oppSchubertSingSet_iff hk hkn hv).mpr hcomb, hcomb, fun hbad ↦ ?_⟩
  have h := hbad ⟨2, by omega⟩ (by decide) (by simp [v, f]); simp [v, f, aSeq] at h

/-- Counterexample in `Gr(7, 10)` (`v = (1, 2, 3, 4, 5, 6, 8)`): `v ≤ v_{7,10}` and
`paperUneditedOppCond` holds, yet `(2)` fails. -/
theorem counterexample_paperUneditedOppCond_k7_n10 :
    ∃ (hk : 1 ≤ 7) (hkn : 7 < 10) (v : Set.powersetCard (Fin 10) 7),
      Nat.Coprime 7 10 ∧ bruhatLE v (minSemistableLower 7 10 hk hkn) ∧
      paperUneditedOppCond 7 10 hk hkn v ∧
      ¬ (∀ v' ∈ oppSchubertSingSet v, ¬ bruhatLE v' (minSemistableLower 7 10 hk hkn)) ∧
      ¬ oppSchubertSmoothCombCond 7 10 hk hkn v := by
  let f : Fin 7 → Fin 10 := ![0, 1, 2, 3, 4, 5, 7]
  let v : Set.powersetCard (Fin 10) 7 := ofStrictMono (show StrictMono f by decide)
  have hk : 1 ≤ 7 := by omega
  have hkn : 7 < 10 := by omega
  have hv : bruhatLE v (minSemistableLower 7 10 hk hkn) :=
    (bruhatLE_iff_idxVal _ _).mpr fun j ↦ by fin_cases j <;> simp [v, f, aSeq]
  have hpaper : paperUneditedOppCond 7 10 hk hkn v := fun j hj hgap ↦ by
    fin_cases j <;> simp [v, f, aSeq] at hj hgap ⊢
  have hnot : ¬ oppSchubertSmoothCombCond 7 10 hk hkn v := fun hcomb ↦ by
    have h := hcomb ⟨6, by omega⟩ (by decide) (by simp [v, f]); simp [v, f, aSeq] at h
  refine ⟨hk, hkn, v, by decide, hv, hpaper, ?_, hnot⟩
  rw [forall_not_bruhatLE_oppSchubertSingSet_iff hk hkn hv]; exact hnot

end SmoothnessEquivalences

/-! ### Balanced column-major chain and pigeonhole necessity -/

section BalancedChain

/-- The `r`-th element of the balanced column-major Bruhat chain in `Set.powersetCard (Fin n) k`,
with `j`-th 0-indexed entry `(j * n + r) / k`. -/
noncomputable def semistableChain (k n : ℕ) (hk : 1 ≤ k) (hkn : k < n) (r : Fin n) :
    Set.powersetCard (Fin n) k :=
  ofStrictMono (show StrictMono (fun j : Fin k ↦
      (⟨(j.val * n + r.val) / k, by
        rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm n k]
        have hjn := Nat.mul_le_mul_right n j.isLt; rw [Nat.succ_mul] at hjn; omega⟩ :
      Fin n)) from fun a b hab ↦ Fin.lt_def.mpr <| by
        have := (Nat.succ_mul a.val n).symm.trans_le (Nat.mul_le_mul_right n hab)
        dsimp; rw [Nat.lt_iff_add_one_le, ← Nat.add_div_right _ (by omega)]
        exact Nat.div_le_div_right (by omega))

@[simp, grind =]
theorem idxFin_semistableChain (k n : ℕ) (hk : 1 ≤ k) (hkn : k < n) (r : Fin n) (j : Fin k) :
    (idxFin (semistableChain k n hk hkn r) j).val = (j.val * n + r.val) / k := by
  rw [semistableChain, idxFin_ofStrictMono]

/-- The initial term `r = 0` of `semistableChain` equals `v_{k,n}` when `Nat.Coprime k n`. -/
theorem semistableChain_zero (k n : ℕ) (hk : 1 ≤ k) (hkn : k < n) (hcop : Nat.Coprime k n) :
    semistableChain k n hk hkn ⟨0, by omega⟩ = minSemistableLower k n hk hkn := by
  refine ext_idxVal fun j ↦ ?_
  rw [idxVal_def, idxFin_semistableChain, idxVal_minSemistableLower]; dsimp
  split_ifs with h0
  · simp [h0]
  · exact (aSeq_eq_div_add_one hcop (by omega) j.isLt).symm

/-- The final term `r = n - 1` of `semistableChain` equals `w_{k,n}`. -/
theorem semistableChain_last (k n : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    semistableChain k n hk hkn ⟨n - 1, by omega⟩ = minSemistableUpper k n hk hkn := by
  refine ext_idxVal fun j ↦ ?_
  rw [idxVal_def, idxFin_semistableChain, idxVal_minSemistableUpper, aSeq_def]; dsimp
  rw [show (j.val + 1) * n + k - 1 = (j.val * n + (n - 1)) + k by rw [Nat.add_mul, one_mul]; omega,
    Nat.add_div_right _ (by omega)]

/-- Every term of `semistableChain` lies in `[v_{k,n}, w_{k,n}]` when `Nat.Coprime k n`. -/
theorem semistableChain_mem_interval (k n : ℕ) (hk : 1 ≤ k) (hkn : k < n) (hcop : Nat.Coprime k n)
    (r : Fin n) :
    bruhatLE (minSemistableLower k n hk hkn) (semistableChain k n hk hkn r) ∧
      bruhatLE (semistableChain k n hk hkn r) (minSemistableUpper k n hk hkn) := by
  have hmono : ∀ r₁ r₂ : Fin n, r₁ ≤ r₂ →
      bruhatLE (semistableChain k n hk hkn r₁) (semistableChain k n hk hkn r₂) :=
    fun r₁ r₂ hr j ↦ by
      change (idxFin _ j).val ≤ (idxFin _ j).val
      rw [idxFin_semistableChain, idxFin_semistableChain]
      exact Nat.div_le_div_right (Nat.add_le_add_left hr _)
  exact ⟨by rw [← semistableChain_zero k n hk hkn hcop]
            exact hmono _ _ (Fin.le_def.mpr (Nat.zero_le _)),
         by rw [← semistableChain_last k n hk hkn]
            exact hmono _ _ (Fin.le_def.mpr (by dsimp; omega))⟩

/-- Balancedness of the column-major chain: every `x : Fin n` appears in exactly `k` terms. -/
theorem card_filter_mem_semistableChain_eq_k (k n : ℕ) (hk : 1 ≤ k) (hkn : k < n) (x : Fin n) :
    (Finset.univ.filter fun r : Fin n ↦
      x ∈ (semistableChain k n hk hkn r : Finset (Fin n))).card = k := by
  let g : Fin k → Fin n := fun t ↦ ⟨(x.val * k + t.val) % n, Nat.mod_lt _ (by omega)⟩
  have hg_inj : Function.Injective g := fun t₁ t₂ heq ↦ by
    have hm : (x.val * k + t₁.val) % n = (x.val * k + t₂.val) % n := congrArg Fin.val heq
    have haux : ∀ a b : Fin k, a.val ≤ b.val →
        (x.val * k + a.val) % n = (x.val * k + b.val) % n → a = b := fun a b hab h ↦ by
      have := Nat.div_add_mod (x.val * k + a.val) n; have := Nat.div_add_mod (x.val * k + b.val) n
      have hdiff : b.val - a.val = n * ((x.val * k + b.val) / n - (x.val * k + a.val) / n) := by
        rw [Nat.mul_sub]; omega
      have := Nat.eq_zero_of_dvd_of_lt ⟨_, hdiff⟩
        (lt_of_le_of_lt (Nat.sub_le _ _) (lt_trans b.isLt hkn))
      exact Fin.ext (by omega)
    rcases le_total t₁.val t₂.val with h | h
    · exact haux t₁ t₂ h hm
    · exact (haux t₂ t₁ h hm.symm).symm
  rw [show (Finset.univ.filter fun r : Fin n ↦
      x ∈ (semistableChain k n hk hkn r : Finset (Fin n))) = Finset.univ.image g by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      mem_iff_exists_idxFin]
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ht ▸ ?_⟩
    · have hdiv : (j.val * n + r.val) / k = x.val := by
        rw [← idxFin_semistableChain k n hk hkn r j, hj]
      refine ⟨⟨(j.val * n + r.val) % k, Nat.mod_lt _ (by omega)⟩, Fin.ext ?_⟩
      have hdm := Nat.div_add_mod (j.val * n + r.val) k
      rw [hdiv, Nat.mul_comm k x.val] at hdm; dsimp [g]
      rw [hdm, Nat.mul_comm j.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    · have hlt_kn : x.val * k + t.val < n * k := by
        have hx := Nat.mul_le_mul_right k x.isLt; rw [Nat.succ_mul] at hx; omega
      let j : Fin k := ⟨(x.val * k + t.val) / n, by
        rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm k n]; exact hlt_kn⟩
      refine ⟨j, Fin.ext ?_⟩; rw [idxFin_semistableChain]
      have hdm := Nat.div_add_mod (x.val * k + t.val) n; dsimp [g, j]
      rw [Nat.mul_comm ((x.val * k + t.val) / n) n, hdm, Nat.mul_comm x.val k,
        Nat.mul_add_div (by omega), Nat.div_eq_of_lt t.isLt, add_zero],
    Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]

private theorem minSemistableUpper_le_of_balanced {k n d : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hd : 1 ≤ d) {w : Set.powersetCard (Fin n) k}
    (f : Fin (d * n) → Set.powersetCard (Fin n) k)
    (hbal : ∀ x : Fin n, (Finset.univ.filter fun r : Fin (d * n) ↦
      x ∈ (f r : Finset (Fin n))).card = d * k)
    (hle : ∀ r : Fin (d * n), bruhatLE (f r) w) :
    bruhatLE (minSemistableUpper k n hk hkn) w := by
  rw [bruhatLE_iff_idxVal]; intro j; set x := idxFin w j
  have hdouble : ∑ r : Fin (d * n), ((f r : Finset (Fin n)).filter (· ≤ x)).card =
      (Finset.Iic x).card * (d * k) := by
    have h1 : ∀ r, ((f r : Finset (Fin n)).filter (· ≤ x)).card =
        ∑ y ∈ Finset.Iic x, if y ∈ (f r : Finset (Fin n)) then 1 else 0 := fun r ↦ by
      rw [← Finset.card_filter]; congr 1; ext y; simp [and_comm]
    simp_rw [h1]; rw [Finset.sum_comm]
    simp_rw [← Finset.card_filter, hbal, Finset.sum_const, smul_eq_mul]
  have hsum : (d * n) * (j.val + 1) ≤ (x.val + 1) * (d * k) := by
    rw [← Fin.card_Iic x, ← hdouble]
    calc (d * n) * (j.val + 1) = ∑ _r : Fin (d * n), (j.val + 1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun r _ ↦ (card_filter_le_iff_idxFin_le (f r) j x).mpr (hle r j)
  rw [idxVal_minSemistableUpper, idxVal_def, aSeq_le_iff (by omega)]
  exact Nat.le_of_mul_le_mul_left (by
    calc d * ((j.val + 1) * n) = (d * n) * (j.val + 1) := by
          rw [Nat.mul_comm (j.val + 1) n, Nat.mul_assoc]
      _ ≤ (x.val + 1) * (d * k) := hsum
      _ = d * ((x.val + 1) * k) := by rw [Nat.mul_left_comm]) (by omega)

/-- Pigeonhole necessity for balanced families: if `f : Fin (d * n) → Set.powersetCard (Fin n) k`
(`1 ≤ d`, `1 ≤ k < n`, `Nat.Coprime k n`) covers every `x : Fin n` exactly `d * k` times and lies
inside `[v, w]`, then `bruhatLE v v_{k,n}` and `bruhatLE w_{k,n} w`. -/
theorem bruhatLE_of_balanced_family {k n d : ℕ} (hk : 1 ≤ k) (hkn : k < n) (hcop : Nat.Coprime k n)
    (hd : 1 ≤ d) {v w : Set.powersetCard (Fin n) k}
    (f : Fin (d * n) → Set.powersetCard (Fin n) k)
    (hbal : ∀ x : Fin n, (Finset.univ.filter fun r : Fin (d * n) ↦
      x ∈ (f r : Finset (Fin n))).card = d * k)
    (hint : ∀ r : Fin (d * n), bruhatLE v (f r) ∧ bruhatLE (f r) w) :
    bruhatLE v (minSemistableLower k n hk hkn) ∧ bruhatLE (minSemistableUpper k n hk hkn) w := by
  refine ⟨?_, minSemistableUpper_le_of_balanced hk hkn hd f hbal fun r ↦ (hint r).2⟩
  have hdual := minSemistableUpper_le_of_balanced hk hkn hd (w := dualIdx v) (fun r ↦ dualIdx (f r))
    (fun x ↦ by simpa only [mem_dualIdx_iff] using hbal x.rev)
    (fun r ↦ (bruhatLE_dualIdx_iff v (f r)).mpr (hint r).1)
  rw [← bruhatLE_dualIdx_iff, dualIdx_minSemistableLower k n hk hkn hcop]
  exact hdual

end BalancedChain

end Papers.arxiv_2112_08036

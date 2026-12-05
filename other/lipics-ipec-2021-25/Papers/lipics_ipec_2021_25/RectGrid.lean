module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Razgon, "Classification of OBDD Size for
   Monotone 2-CNFs", lipics-ipec-2021-25, DOI: https://doi.org/10.4230/LIPIcs.IPEC.2021.25.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_ipec_2021_25.Separations

import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rectangular and Square Grid Families (`Section 5`, Lower-Bound Tightness)

This module formalizes the rectangular grid `G_{p, c}` (`rectGridGraph p c`) and square grid
`G_{2r, 2r}` constructions used in Section 5 (Theorem 22) to show that the `2^lu(G)` lower bound
of Theorem 14 cannot be improved to `n^Ω(lu(G))`:

* `rectGridGraph_traces_le_and_luMimWidth_le`: under the row-major ordering `rectGridPerm`, every
  prefix has at most `2^(c + 1)` traces and `lu(G_{p, c}) ≤ c + 1`.
* `rectGridGraph_obddSize_le`: `obddSize (φ(G_{p, c})) ≤ p * c * 2^(c + 1) + 2`.
* `le_luMimWidth_rectGridGraph`: `min (p / 2) (c / 2) ≤ lu(G_{p, c})`.
* `not_exists_const_obddSize_bound_rectGridGraph`: counterexample witnessing that for fixed `r ≥ 1`,
  `obddSize (φ(G_{p, 2r})) ≥ 2 * p * r` grows linearly with `n` (so no `2^O(r)` bound independent
  of `n` holds as `p → ∞`).
* `squareGrid_luMimWidth_and_obddSize`: for square grids `G_{2r, 2r}` with growing `r`,
  `r ≤ lu(G) ≤ 2r + 1` and `obddSize (φ(G)) ≤ 2^(6 * r)`.
-/

public section

namespace Papers.lipics_ipec_2021_25

section RectangularGridFamily

/-- The `p × c` rectangular grid graph on `Fin p × Fin c`. -/
def rectGridGraph (p c : ℕ) : SimpleGraph (Fin p × Fin c) where
  Adj u v :=
    (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) ∨
    (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val))
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h2, h1 | h1⟩ | ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨h2.symm, Or.inr h1⟩
    · exact Or.inl ⟨h2.symm, Or.inl h1⟩
    · exact Or.inr ⟨h1.symm, Or.inr h2⟩
    · exact Or.inr ⟨h1.symm, Or.inl h2⟩⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨_, h1 | h1⟩ | ⟨_, h2 | h2⟩ <;> omega⟩

private def rectGridEnc {p c : ℕ} (u : Fin p × Fin c) : Fin (p * c) :=
  ⟨u.1.val * c + u.2.val, by
    calc
      u.1.val * c + u.2.val < u.1.val * c + c := Nat.add_lt_add_left u.2.isLt _
      _ = (u.1.val + 1) * c := by ring
      _ ≤ p * c := Nat.mul_le_mul_right c u.1.isLt⟩

private def rectGridDec (p c : ℕ) (hc : 0 < c) (k : Fin (p * c)) : Fin p × Fin c :=
  (⟨k.val / c, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (Nat.mul_comm p c))⟩,
   ⟨k.val % c, Nat.mod_lt k.val hc⟩)

/-- Row-major enumeration `Fin (p * c) ≃ Fin p × Fin c`. -/
def rectGridPerm (p c : ℕ) (hc : 0 < c) : Fin (Fintype.card (Fin p × Fin c)) ≃ Fin p × Fin c :=
  let eCard : Fin (Fintype.card (Fin p × Fin c)) ≃ Fin (p * c) :=
    (Fin.castOrderIso (by simp [Fintype.card_prod])).toEquiv
  eCard.trans
    { toFun := rectGridDec p c hc
      invFun := rectGridEnc
      left_inv := fun k => by
        ext
        simp only [rectGridDec, rectGridEnc]
        have := Nat.div_add_mod k.val c
        linarith
      right_inv := fun u => by
        ext
        · simp only [rectGridDec, rectGridEnc]
          rw [Nat.mul_comm u.1.val c, Nat.mul_add_div hc]
          simp [Nat.div_eq_of_lt u.2.isLt]
        · simp only [rectGridDec, rectGridEnc]
          rw [Nat.mul_add_mod']
          exact Nat.mod_eq_of_lt u.2.isLt }

theorem rectGridPerm_symm_val (p c : ℕ) (hc : 0 < c) (u : Fin p × Fin c) :
    ((rectGridPerm p c hc).symm u).val = u.1.val * c + u.2.val := by
  simp [rectGridPerm, rectGridEnc]

theorem rectGridPerm_mem_prefixSet (p c : ℕ) (hc : 0 < c) (k : ℕ) (u : Fin p × Fin c) :
    u ∈ prefixSet (rectGridPerm p c hc) k ↔ u.1.val * c + u.2.val < k := by
  rw [mem_prefixSet, rectGridPerm_symm_val]

/-- On the row-major ordering of `rectGridGraph p c`, every prefix has active boundary size at
most `c + 1`, giving `|TRACES(U_k)| ≤ 2^(c + 1)` and `lu(rectGridGraph p c) ≤ c + 1`. -/
theorem rectGridGraph_traces_le_and_luMimWidth_le (p c : ℕ) (hc : 0 < c) :
    (∀ k ≤ Fintype.card (Fin p × Fin c),
      (traces (rectGridGraph p c) (prefixSet (rectGridPerm p c hc) k)).card ≤ 2 ^ (c + 1)) ∧
    luMimWidth (rectGridGraph p c) ≤ c + 1 := by
  classical
  let π := rectGridPerm p c hc
  have hmem := rectGridPerm_mem_prefixSet p c hc
  let B (k : ℕ) : Finset (Fin p × Fin c) :=
    (prefixSet π k).filter fun u => ∃ v, v ∉ prefixSet π k ∧ (rectGridGraph p c).Adj u v
  have hB_card : ∀ k : ℕ, (B k).card ≤ c + 1 := by
    intro k
    let horiz : Finset (Fin p × Fin c) :=
      Finset.univ.filter fun u => u.1.val * c + u.2.val + 1 = k
    have hhoriz_card : horiz.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro u hu v hv
      simp only [horiz, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      have huv : u.1.val * c + u.2.val = v.1.val * c + v.2.val := by omega
      have henc : rectGridEnc u = rectGridEnc v := Fin.ext huv
      exact π.symm.injective (by
        simp only [π, rectGridPerm, Equiv.symm_trans_apply]
        exact congrArg _ henc)
    let vert : Finset (Fin p × Fin c) :=
      (B k).filter fun u => u.1.val * c + u.2.val + 1 ≠ k
    have hvis_inj : Set.InjOn (fun u : Fin p × Fin c => u.2) (vert : Set (Fin p × Fin c)) := by
      intro u hu v hv hj
      simp only [vert, Finset.mem_coe, Finset.mem_filter, B] at hu hv
      rcases hu with ⟨⟨hu_lt, w, hw_out, hadj⟩, hu_ne⟩
      rcases hv with ⟨⟨hv_lt, w', hw'_out, hadj'⟩, hv_ne⟩
      rw [hmem] at hu_lt hv_lt hw_out hw'_out
      have hwu : k ≤ (u.1.val + 1) * c + u.2.val := by
        rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h1, h2 | h2⟩
        · have : w.1.val * c + w.2.val = (u.1.val + 1) * c + u.2.val := by
            rw [← h1, ← h2]
          omega
        · have : w.1.val * c + w.2.val ≤ u.1.val * c + u.2.val := by
            have := Nat.mul_le_mul_right c (show w.1.val ≤ u.1.val by omega)
            rw [← h2]; omega
          omega
        · have : w.1.val * c + w.2.val = u.1.val * c + u.2.val + 1 := by
            rw [← h1, ← h2]; omega
          omega
        · have : w.1.val * c + w.2.val < u.1.val * c + u.2.val := by
            rw [← h1, ← h2]; omega
          omega
      have hw'v : k ≤ (v.1.val + 1) * c + v.2.val := by
        rcases hadj' with ⟨h2, h1 | h1⟩ | ⟨h1, h2 | h2⟩
        · have : w'.1.val * c + w'.2.val = (v.1.val + 1) * c + v.2.val := by
            rw [← h1, ← h2]
          omega
        · have : w'.1.val * c + w'.2.val ≤ v.1.val * c + v.2.val := by
            have := Nat.mul_le_mul_right c (show w'.1.val ≤ v.1.val by omega)
            rw [← h2]; omega
          omega
        · have : w'.1.val * c + w'.2.val = v.1.val * c + v.2.val + 1 := by
            rw [← h1, ← h2]; omega
          omega
        · have : w'.1.val * c + w'.2.val < v.1.val * c + v.2.val := by
            rw [← h1, ← h2]; omega
          omega
      have hj' : u.2.val = v.2.val := congrArg Fin.val hj
      have hi_eq : u.1.val = v.1.val := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hmul : (u.1.val + 1) * c ≤ v.1.val * c := Nat.mul_le_mul_right c hlt
          omega
        · have hmul : (v.1.val + 1) * c ≤ u.1.val * c := Nat.mul_le_mul_right c hgt
          omega
      exact Prod.ext (Fin.ext hi_eq) hj
    have hvert_card : vert.card ≤ c := by
      calc
        vert.card = (vert.image Prod.snd).card := (Finset.card_image_of_injOn hvis_inj).symm
        _ ≤ (Finset.univ : Finset (Fin c)).card := Finset.card_le_univ _
        _ = c := Fintype.card_fin c
    have hsubB : B k ⊆ vert ∪ horiz := by
      intro u hu
      rw [Finset.mem_union]
      by_cases h : u.1.val * c + u.2.val + 1 = k
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨hu, h⟩)
    calc
      (B k).card ≤ (vert ∪ horiz).card := Finset.card_le_card hsubB
      _ ≤ vert.card + horiz.card := Finset.card_union_le _ _
      _ ≤ c + 1 := Nat.add_le_add hvert_card hhoriz_card
  constructor
  · intro k _
    have hsub : traces (rectGridGraph p c) (prefixSet π k) ⊆
        (B k).powerset.image (trace (rectGridGraph p c) (prefixSet π k)) := by
      intro T hT
      obtain ⟨S, hS, rfl⟩ := mem_traces.mp hT
      refine Finset.mem_image.mpr ⟨S ∩ B k, Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
      ext v
      simp only [mem_trace, Finset.mem_inter, B, Finset.mem_filter]
      constructor
      · rintro ⟨hv_out, u, ⟨huS, -, _⟩, hadj⟩
        exact ⟨hv_out, u, huS, hadj⟩
      · rintro ⟨hv_out, u, huS, hadj⟩
        exact ⟨hv_out, u, ⟨huS, (mem_isets.mp hS).1 huS, v, hv_out, hadj⟩, hadj⟩
    calc
      (traces (rectGridGraph p c) (prefixSet π k)).card
          ≤ ((B k).powerset.image (trace (rectGridGraph p c) (prefixSet π k))).card :=
            Finset.card_le_card hsub
      _ ≤ (B k).powerset.card := Finset.card_image_le
      _ = 2 ^ (B k).card := Finset.card_powerset _
      _ ≤ 2 ^ (c + 1) := Nat.pow_le_pow_right (by omega) (hB_card k)
  · refine (luMimWidth_le_permWidth (rectGridGraph p c) π).trans ?_
    rw [permWidth_le_iff]
    intro i _
    rw [maxCutInducedMatching_le_iff]
    intro M hM
    have hsub_left : matchingLeftEnds (prefixSet π i) M ⊆ B i := by
      intro u hu
      obtain ⟨huU, e, heM, hue⟩ := mem_matchingLeftEnds.mp hu
      obtain ⟨a, haU, b, hbU, rfl⟩ := hM.2 e heM
      have hua : u = a := by
        rcases Sym2.mem_iff.mp hue with rfl | rfl
        · rfl
        · exact absurd huU hbU
      subst hua
      exact Finset.mem_filter.mpr ⟨huU, b, hbU, (hM.1.1 s(u, b) heM).1⟩
    calc
      M.card = (matchingLeftEnds (prefixSet π i) M).card := (card_matchingLeftEnds hM).symm
      _ ≤ (B i).card := Finset.card_le_card hsub_left
      _ ≤ c + 1 := hB_card i

/-- OBDD upper bound for `p × c` grids: `obddSize (φ(G_{p, c})) ≤ p * c * 2^(c + 1) + 2`. -/
theorem rectGridGraph_obddSize_le (p c : ℕ) (hc : 0 < c) :
    obddSize (monotoneTwoCNFFn (rectGridGraph p c)) ≤ p * c * 2 ^ (c + 1) + 2 := by
  have h := obddSize_le_of_exists_perm
    ⟨rectGridPerm p c hc, fun k hk => by
      rw [card_satResiduals_eq_card_traces]
      exact (rectGridGraph_traces_le_and_luMimWidth_le p c hc).1 k hk⟩
  simpa [Fintype.card_prod] using h

/-- Lower bound `min (p / 2) (c / 2) ≤ lu(rectGridGraph p c)` for `2 ≤ p, 2 ≤ c`. -/
theorem le_luMimWidth_rectGridGraph (p c : ℕ) (hp : 2 ≤ p) (hc : 2 ≤ c) :
    min (p / 2) (c / 2) ≤ luMimWidth (rectGridGraph p c) := by
  classical
  refine le_luMimWidth_of_forall_perm fun π => ?_
  let hasFullRow (k : ℕ) : Prop := ∃ i : Fin p, ∀ j : Fin c, (i, j) ∈ prefixSet π k
  have hfull_n : hasFullRow (Fintype.card (Fin p × Fin c)) :=
    ⟨⟨0, by omega⟩, fun j => by rw [prefixSet_card]; exact Finset.mem_univ _⟩
  let k0 := Nat.find (⟨Fintype.card (Fin p × Fin c), hfull_n⟩ : ∃ k, hasFullRow k)
  have hk0_spec : hasFullRow k0 := Nat.find_spec _
  have hk0_le : k0 ≤ Fintype.card (Fin p × Fin c) := Nat.find_min' _ hfull_n
  have hk0_pos : 0 < k0 := by
    by_contra h0
    have hk00 : k0 = 0 := by omega
    rw [hk00] at hk0_spec
    obtain ⟨i, hi⟩ := hk0_spec
    have := hi ⟨0, by omega⟩
    rw [prefixSet_zero] at this
    exact Finset.notMem_empty _ this
  by_cases hempty : ∃ i₀ : Fin p, ∀ j : Fin c, (i₀, j) ∉ prefixSet π k0
  · obtain ⟨i₁, hi₁⟩ := hk0_spec
    obtain ⟨i₀, hi₀⟩ := hempty
    let U := prefixSet π k0
    have hedge : ∀ t : Fin (c / 2), ∃ a b : Fin p,
        (a.val + 1 = b.val ∨ b.val + 1 = a.val) ∧
        (a, ⟨2 * t.val, by omega⟩) ∈ U ∧ (b, ⟨2 * t.val, by omega⟩) ∉ U := fun t =>
      exists_adj_transition (fun i : Fin p => (i, ⟨2 * t.val, by omega⟩) ∈ U)
        (hi₁ ⟨2 * t.val, by omega⟩) (hi₀ ⟨2 * t.val, by omega⟩)
    let aOf : Fin (c / 2) → Fin p := fun t => (hedge t).choose
    let bOf : Fin (c / 2) → Fin p := fun t => (hedge t).choose_spec.choose
    have hsp : ∀ t : Fin (c / 2),
        ((aOf t).val + 1 = (bOf t).val ∨ (bOf t).val + 1 = (aOf t).val) ∧
        (aOf t, ⟨2 * t.val, by omega⟩) ∈ U ∧ (bOf t, ⟨2 * t.val, by omega⟩) ∉ U :=
      fun t => (hedge t).choose_spec.choose_spec
    let edgeOf : Fin (c / 2) → Sym2 (Fin p × Fin c) := fun t =>
      s((aOf t, ⟨2 * t.val, by omega⟩), (bOf t, ⟨2 * t.val, by omega⟩))
    let M : Finset (Sym2 (Fin p × Fin c)) := Finset.univ.image edgeOf
    have hinj : Function.Injective edgeOf := by
      intro t₁ t₂ heq
      have hmem : (aOf t₁, ⟨2 * t₁.val, by omega⟩) ∈ edgeOf t₂ := heq ▸ by simp [edgeOf]
      rcases Sym2.mem_iff.mp hmem with h | h <;>
        exact Fin.ext (by
          have := congrArg (fun x : Fin p × Fin c => x.2.val) h
          dsimp at this
          omega)
    have hM_card : M.card = c / 2 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hM : IsCutInducedMatching (upperSubgraph (rectGridGraph p c) U) U M := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro e he
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
        exact ⟨Or.inl ⟨rfl, (hsp t).1⟩, Or.inl (hsp t).2.1⟩
      · intro e₁ he₁ e₂ he₂ hne x hx y hy
        obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp he₁
        obtain ⟨t₂, _, rfl⟩ := Finset.mem_image.mp he₂
        have ht_ne : t₁ ≠ t₂ := fun h => hne (by subst h; rfl)
        have hx2 : x.2.val = 2 * t₁.val := by
          rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rfl
        have hy2 : y.2.val = 2 * t₂.val := by
          rcases Sym2.mem_iff.mp hy with rfl | rfl <;> rfl
        have hxy : x ≠ y := fun h => ht_ne (Fin.ext (by
          have := congrArg (fun z : Fin p × Fin c => z.2.val) h; omega))
        refine ⟨hxy, fun hadj => ?_⟩
        rcases hadj.1 with ⟨h2, _⟩ | ⟨_, h2 | h2⟩
        · exact ht_ne (Fin.ext (by have := congrArg Fin.val h2; omega))
        · omega
        · omega
      · intro e he
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
        exact ⟨(aOf t, ⟨2 * t.val, by omega⟩), (hsp t).2.1,
          (bOf t, ⟨2 * t.val, by omega⟩), (hsp t).2.2, rfl⟩
    calc
      min (p / 2) (c / 2) ≤ c / 2 := min_le_right _ _
      _ = M.card := hM_card.symm
      _ ≤ maxCutInducedMatching (upperSubgraph (rectGridGraph p c) U) U :=
        le_maxCutInducedMatching_of_matching hM
      _ ≤ permWidth (upperSubgraph (rectGridGraph p c)) π :=
        permWidth_le_iff.mp (le_refl _) k0 hk0_le
  · push Not at hempty
    let k1 := k0 - 1
    have hk1_le : k1 ≤ Fintype.card (Fin p × Fin c) := by omega
    let U1 := prefixSet π k1
    have hnotFull : ¬ hasFullRow k1 := Nat.find_min _ (by omega : k1 < k0)
    let lastV : Fin p × Fin c := π ⟨k1, by omega⟩
    have hdiff : ∀ x : Fin p × Fin c, x ∈ prefixSet π k0 ↔ x ∈ U1 ∨ x = lastV := by
      intro x
      simp only [U1, mem_prefixSet, lastV]
      have hk0_eq : k0 = k1 + 1 := by omega
      rw [hk0_eq, Nat.lt_succ_iff, Nat.le_iff_lt_or_eq]
      constructor
      · rintro (hlt | heq)
        · exact Or.inl hlt
        · right; rw [← π.apply_symm_apply x]; congr 1; exact Fin.ext heq
      · rintro (hlt | rfl)
        · exact Or.inl hlt
        · exact Or.inr (by simp)
    obtain ⟨i₁, hi₁⟩ := hk0_spec
    have hlast_row : lastV.1 = i₁ := by
      by_contra hne
      apply hnotFull
      refine ⟨i₁, fun j => ?_⟩
      rcases (hdiff (i₁, j)).mp (hi₁ j) with h | heq
      · exact h
      · exact absurd (congrArg Prod.fst heq).symm hne
    have hedge : ∀ t : Fin (p / 2), ∃ a b : Fin c,
        (a.val + 1 = b.val ∨ b.val + 1 = a.val) ∧
        (⟨2 * t.val, by omega⟩, a) ∈ U1 ∧ (⟨2 * t.val, by omega⟩, b) ∉ U1 := by
      intro t
      let row : Fin p := ⟨2 * t.val, by omega⟩
      have hin : ∃ j : Fin c, (row, j) ∈ U1 := by
        by_cases hrow : row = i₁
        · have hex : ∃ j : Fin c, j ≠ lastV.2 := by
            by_cases h0 : lastV.2.val = 0
            · exact ⟨⟨1, by omega⟩, fun h => by
                have := congrArg Fin.val h; dsimp at this; omega⟩
            · exact ⟨⟨0, by omega⟩, fun h => by
                have := congrArg Fin.val h; dsimp at this; omega⟩
          obtain ⟨j, hj⟩ := hex
          refine ⟨j, ?_⟩
          rw [hrow]
          rcases (hdiff (i₁, j)).mp (hi₁ j) with h | heq
          · exact h
          · exact absurd (congrArg Prod.snd heq) hj
        · obtain ⟨j, hj⟩ := hempty row
          refine ⟨j, ?_⟩
          rcases (hdiff (row, j)).mp hj with h | heq
          · exact h
          · exact absurd (congrArg Prod.fst heq |>.trans hlast_row) hrow
      have hout : ∃ j : Fin c, (row, j) ∉ U1 := by
        by_contra hall
        push Not at hall
        exact hnotFull ⟨row, hall⟩
      obtain ⟨j₁, hj₁⟩ := hin
      obtain ⟨j₂, hj₂⟩ := hout
      exact exists_adj_transition (fun j : Fin c => (row, j) ∈ U1) hj₁ hj₂
    let aOf : Fin (p / 2) → Fin c := fun t => (hedge t).choose
    let bOf : Fin (p / 2) → Fin c := fun t => (hedge t).choose_spec.choose
    have hsp : ∀ t : Fin (p / 2),
        ((aOf t).val + 1 = (bOf t).val ∨ (bOf t).val + 1 = (aOf t).val) ∧
        (⟨2 * t.val, by omega⟩, aOf t) ∈ U1 ∧ (⟨2 * t.val, by omega⟩, bOf t) ∉ U1 :=
      fun t => (hedge t).choose_spec.choose_spec
    let edgeOf : Fin (p / 2) → Sym2 (Fin p × Fin c) := fun t =>
      s((⟨2 * t.val, by omega⟩, aOf t), (⟨2 * t.val, by omega⟩, bOf t))
    let M : Finset (Sym2 (Fin p × Fin c)) := Finset.univ.image edgeOf
    have hinj : Function.Injective edgeOf := by
      intro t₁ t₂ heq
      have hmem : (⟨2 * t₁.val, by omega⟩, aOf t₁) ∈ edgeOf t₂ := heq ▸ by simp [edgeOf]
      rcases Sym2.mem_iff.mp hmem with h | h <;>
        exact Fin.ext (by
          have := congrArg (fun x : Fin p × Fin c => x.1.val) h
          dsimp at this
          omega)
    have hM_card : M.card = p / 2 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hM : IsCutInducedMatching (upperSubgraph (rectGridGraph p c) U1) U1 M := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro e he
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
        exact ⟨Or.inr ⟨rfl, (hsp t).1⟩, Or.inl (hsp t).2.1⟩
      · intro e₁ he₁ e₂ he₂ hne x hx y hy
        obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp he₁
        obtain ⟨t₂, _, rfl⟩ := Finset.mem_image.mp he₂
        have ht_ne : t₁ ≠ t₂ := fun h => hne (by subst h; rfl)
        have hx1 : x.1.val = 2 * t₁.val := by
          rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rfl
        have hy1 : y.1.val = 2 * t₂.val := by
          rcases Sym2.mem_iff.mp hy with rfl | rfl <;> rfl
        have hxy : x ≠ y := fun h => ht_ne (Fin.ext (by
          have := congrArg (fun z : Fin p × Fin c => z.1.val) h; omega))
        refine ⟨hxy, fun hadj => ?_⟩
        rcases hadj.1 with ⟨_, h1 | h1⟩ | ⟨h1, _⟩
        · omega
        · omega
        · exact ht_ne (Fin.ext (by have := congrArg Fin.val h1; omega))
      · intro e he
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
        exact ⟨(⟨2 * t.val, by omega⟩, aOf t), (hsp t).2.1,
          (⟨2 * t.val, by omega⟩, bOf t), (hsp t).2.2, rfl⟩
    calc
      min (p / 2) (c / 2) ≤ p / 2 := min_le_left _ _
      _ = M.card := hM_card.symm
      _ ≤ maxCutInducedMatching (upperSubgraph (rectGridGraph p c) U1) U1 :=
        le_maxCutInducedMatching_of_matching hM
      _ ≤ permWidth (upperSubgraph (rectGridGraph p c)) π :=
        permWidth_le_iff.mp (le_refl _) k1 hk1_le

/-- Counterexample to the literal fixed-`r` constant bound `obddSize (φ(G)) ≤ 2^(O(r))` for the
infinite family of `p × (2r)` grids: because every vertex is non-isolated,
`obddSize (φ(G_{p, 2r})) ≥ 2 * p * r`, which exceeds any constant `C` once `p > C`. -/
theorem not_exists_const_obddSize_bound_rectGridGraph (r : ℕ) (hr : 1 ≤ r) (C : ℕ) :
    ∃ p ≥ 2 * r, C < obddSize (monotoneTwoCNFFn (rectGridGraph p (2 * r))) := by
  refine ⟨max (2 * r) (C + 1), le_max_left _ _, ?_⟩
  have hno : ∀ u : Fin (max (2 * r) (C + 1)) × Fin (2 * r),
      ∃ v, (rectGridGraph (max (2 * r) (C + 1)) (2 * r)).Adj u v := by
    intro u
    by_cases h0 : u.2.val = 0
    · refine ⟨(u.1, ⟨1, by omega⟩), Or.inr ⟨rfl, Or.inl (by dsimp; omega)⟩⟩
    · refine ⟨(u.1, ⟨u.2.val - 1, by omega⟩), Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩⟩
  have hlb := card_le_obddSize_of_no_isolated hno
  have hcard : Fintype.card (Fin (max (2 * r) (C + 1)) × Fin (2 * r)) =
      max (2 * r) (C + 1) * (2 * r) := by
    simp [Fintype.card_prod]
  rw [hcard] at hlb
  have h1 : C + 1 ≤ max (2 * r) (C + 1) := le_max_right _ _
  have h2 : C + 1 ≤ max (2 * r) (C + 1) * (2 * r) := by nlinarith
  omega

private theorem four_sq_add_one_le_eight_pow : ∀ r : ℕ, 1 ≤ r → 4 * r ^ 2 + 1 ≤ 2 ^ (3 * r) := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_or_lt_of_le (show 1 ≤ r + 1 from hr) with h1 | hgt
    · have hr0 : r = 0 := by omega
      subst hr0
      decide
    · have hih := ih (by omega)
      have hstep : 4 * (r + 1) ^ 2 + 1 ≤ 8 * (4 * r ^ 2 + 1) := by nlinarith
      calc
        4 * (r + 1) ^ 2 + 1 ≤ 8 * (4 * r ^ 2 + 1) := hstep
        _ ≤ 8 * 2 ^ (3 * r) := Nat.mul_le_mul_left 8 hih
        _ = 2 ^ (3 * (r + 1)) := by
          have : 8 = 2 ^ 3 := by decide
          rw [this, ← pow_add]
          congr 1
          omega

/-- Square grids `G_{2r, 2r}` (`r ≥ 1`) satisfy `r ≤ lu(G) ≤ 2r + 1` and
`obddSize (φ(G)) ≤ 2^(6 * r) ≤ 2^(6 * lu(G))`, realizing the `2^O(lu(G))` tightness bound. -/
theorem squareGrid_luMimWidth_and_obddSize (r : ℕ) (hr : 1 ≤ r) :
    r ≤ luMimWidth (rectGridGraph (2 * r) (2 * r)) ∧
    luMimWidth (rectGridGraph (2 * r) (2 * r)) ≤ 2 * r + 1 ∧
    obddSize (monotoneTwoCNFFn (rectGridGraph (2 * r) (2 * r))) ≤ 2 ^ (6 * r) := by
  have hlo : r ≤ luMimWidth (rectGridGraph (2 * r) (2 * r)) := by
    have h := le_luMimWidth_rectGridGraph (2 * r) (2 * r) (by omega) (by omega)
    simpa [Nat.mul_div_right r (by omega : 0 < 2)] using h
  have hhi : luMimWidth (rectGridGraph (2 * r) (2 * r)) ≤ 2 * r + 1 :=
    (rectGridGraph_traces_le_and_luMimWidth_le (2 * r) (2 * r) (by omega)).2
  have hobdd : obddSize (monotoneTwoCNFFn (rectGridGraph (2 * r) (2 * r))) ≤ 2 ^ (6 * r) := by
    have h1 := rectGridGraph_obddSize_le (2 * r) (2 * r) (by omega)
    have h2 : 2 ≤ 2 ^ (2 * r + 1) := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 1 ≤ 2 * r + 1 by omega)
      simpa using this
    have h3 : 2 * r * (2 * r) * 2 ^ (2 * r + 1) + 2 ≤ (4 * r ^ 2 + 1) * 2 ^ (2 * r + 1) := by
      have : 2 * r * (2 * r) = 4 * r ^ 2 := by ring
      rw [this, Nat.add_mul, one_mul]
      omega
    calc
      obddSize (monotoneTwoCNFFn (rectGridGraph (2 * r) (2 * r)))
          ≤ 2 * r * (2 * r) * 2 ^ (2 * r + 1) + 2 := h1
      _ ≤ (4 * r ^ 2 + 1) * 2 ^ (2 * r + 1) := h3
      _ ≤ 2 ^ (3 * r) * 2 ^ (2 * r + 1) :=
        Nat.mul_le_mul_right _ (four_sq_add_one_le_eight_pow r hr)
      _ = 2 ^ (3 * r + (2 * r + 1)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (6 * r) := Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨hlo, hhi, hobdd⟩

end RectangularGridFamily

end Papers.lipics_ipec_2021_25
